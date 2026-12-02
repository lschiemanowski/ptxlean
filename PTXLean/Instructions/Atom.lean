module

public import PTXLean.Instructions.Address

/-!
# `atom`: atomic operations on a location (PTX ISA 9.7.15.5)

"Atomically loads the original value at location a into destination register d, performs
a reduction operation with operand b and the value in location a, and stores the result
of the specified operation at location a, overwriting the original value."

## What is here

```
atom{.sem}{.scope}.global.add.type d, [a], b;
  .sem   = { .relaxed, .acquire, .release, .acq_rel }
  .scope = { .gpu, .sys }
  .type  = { .u32, .s32, .u64 }
```

Integer addition on a location in global memory. The other operations, the
floating-point and vector forms, `.shared` memory, a generic address, the scopes `.cta`
and `.cluster`, and `.L2::cache_hint` are not defined.

## Atomic

The program loads the old value, stores the sum and writes the old value to the
destination. It is atomic because an instruction is one step of its thread: no step of
another thread comes between the load and the store (`docs/design.md`, 8.5). Both
accesses say that they are the two halves of one atomic operation, with its `.sem` and
`.scope` (`Access.atomic`); the kernel does not look at that, and it is in the record of a
run for whatever relates the memory operations of an execution to each other. "If the
`.sem` qualifier is absent, `.relaxed` is assumed by default", and "if the `.scope`
qualifier is absent, `.gpu` scope is assumed by default".

**Which scopes.** "Two atomic operations (`atom` or `red`) are performed atomically with
respect to each other only if each operation specifies a scope that includes the other.
When this condition is not met, each operation observes the other operation being
performed as if it were split into a read followed by a dependent write." A launch is on
one GPU, so with `.gpu` and `.sys` every thread of it is in the scope of every operation,
and one step is what the spec says. With `.cta` a thread of another CTA is not, and with
`.cluster` a thread of another cluster: there the spec allows an addition to be lost, and
one step would promise that none is. So these two scopes are not defined.

The sum is taken in the bits of the type: it wraps. The source is read before the
location is accessed, and the destination is written last.

## Operands

As `ptxas` of CUDA 13.2 has them: the destination is a register that goes with the type,
the source such a register or a constant, the address as for `st`. The modifiers come in
any order. Not defined: the bit bucket or a component of a vector register as
destination.

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`). On
an RTX 5090 (`scripts/probes/atom.py`): up to 1024 threads add to one word, and what they
get back and what the word holds at the end are what one order of the additions gives.
That every order gives the same word in the model is proved
(`Tests/Instructions/AtomLaw.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Atom

/-- `atom{.sem}{.scope}.global.add.t dst, [addr], src`. -/
structure Form where
  /-- The `.sem` and the `.scope` of the operation. -/
  atomic : Atomic
  t      : DataType
  dst    : LAtom
  addr   : Addr
  src    : LAtom
  /-- What the way the instruction is written needs to be available, beyond its type. -/
  needs  : List Feature
deriving DecidableEq, Repr

/-- The operands can be read and written with the type, and the address computed. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.src && f.addr.typed

def orders : List (String × MemOrder) :=
  [("relaxed", .relaxed), ("acquire", .acquire), ("release", .release), ("acq_rel", .acqRel)]

def scopes : List (String × MemScope) :=
  [("cta", .cta), ("cluster", .cluster), ("gpu", .gpu), ("sys", .sys)]

/-- The state spaces `atom` goes with, as it names them. -/
def spaces : List String := ["global", "shared", "shared::cta", "shared::cluster"]

def ops : List String := ["and", "or", "xor", "add", "inc", "dec", "min", "max", "cas", "exch"]

/-- The types an `atom` names, of all its operations. -/
def typeNames : List String :=
  ["b16", "b32", "b64", "b128", "u32", "u64", "s32", "s64", "f32", "f64", "f16", "f16x2", "bf16",
   "bf16x2"]

/-- The types of `.add` (Table 41): the integers that are defined here, and the
floating-point ones. -/
def addIntegers : List DataType := [.u32, .s32, .u64]
def addFloats : List String := ["f32", "f64", "f16", "f16x2", "bf16", "bf16x2"]

/-- The half-precision types, which `.add` has with `.noftz` only. -/
def halves : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- What else an `atom` can be written with. -/
def others : List String := ["noftz", "L2::cache_hint", "v2", "v4", "v8"]

/-- "32-bit `atom.global` introduced in PTX ISA version 1.1"; "`atom.global` requires
`sm_11` or higher". -/
def feature : Feature := ⟨"atom.global"⟩

/-- "64-bit `atom.global.{add,cas,exch}` introduced in PTX ISA 1.2", and they "require
`sm_12` or higher". -/
def wideFeature : Feature := ⟨"64-bit atom.global"⟩

/-- "`.scope` qualifier introduced in PTX ISA 5.0"; it "requires `sm_60` or higher". -/
def scopeFeature : Feature := ⟨"atom with a scope"⟩

/-- "`.sem` qualifier introduced in PTX ISA version 6.0"; it "requires `sm_70` or
higher". -/
def semFeature : Feature := ⟨"atom with .sem"⟩

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction of the defined kind invalid is tested before anything that makes it not
defined; a form with another operation is not looked at further. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let pick (names : List String) : List String := i.mods.filter (names.contains ·)
  let known := orders.map (·.1) ++ scopes.map (·.1) ++ spaces ++ ops ++ typeNames ++ others
  if i.mods.any fun m => !known.contains m then
    if i.mods.any (["local", "param", "const", "param::entry", "param::func"].contains ·) then
      invalid "atom: a state space the instruction does not go with"
    else invalid "atom: a modifier or a type the instruction does not have"
  else if (pick (orders.map (·.1))).length > 1 || (pick (scopes.map (·.1))).length > 1 ||
      (pick spaces).length > 1 then
    invalid "atom: a modifier twice"
  else
    match pick ops, pick typeNames with
    | [op], [name] =>
      if op != "add" then unsupported "atom: an operation other than .add"
      else if addFloats.contains name then
        -- `.noftz` goes with the half-precision types, which need it; a vector is of
        -- floating-point elements (9.7.15.5).
        if halves.contains name != i.mods.contains "noftz" then
          invalid "atom.add: .noftz goes with the half-precision types, and they need it"
        else unsupported "atom.add with a floating-point type"
      else if (pick others).any (· != "L2::cache_hint") then
        invalid "atom.add: .noftz or a vector with an integer type"
      else
        match DataType.ofName? name with
        | none   => invalid "atom: not a type"
        | some t =>
          if !addIntegers.contains t then invalid "atom.add: a type the operation does not have"
          else
            let hint := (pick others).contains "L2::cache_hint"
            match i.operands with
            | .atom dst :: a :: .atom src :: rest =>
              if rest.length != (if hint then 1 else 0) then
                invalid "atom: a destination, an address and a source are expected, and a cache \
                  policy with .L2::cache_hint"
              else
                (Addr.of a).bind fun p =>
                  let space := (pick spaces).head?.bind (Instructions.spaceNames.lookup ·)
                  if !p.goesWith space then
                    invalid "atom: the state space does not go with the address"
                  else if !(dst == .bucket || (isRegister dst && Sem.canWrite t dst)) then
                    invalid "atom: the destination is not a register of the type"
                  else if !(isValue src && Sem.canRead t src) then
                    invalid "atom: the source is not a register of the type or a constant"
                  else if hint then unsupported "atom: .L2::cache_hint"
                  else if i.mods.contains "cta" || i.mods.contains "cluster" then
                    unsupported "atom: a scope that does not include every thread of the \
                      launch"
                  else if space != some .global then
                    unsupported "atom: .shared memory, or a generic address"
                  else if dst == .bucket then unsupported "atom: the bit bucket as destination"
                  else if !Sem.guardSafe dst then
                    unsupported "atom: a component of a vector register as destination"
                  else if cfg.addressSize != .a64 then unsupported "atom: 32-bit addressing"
                  else
                    let order := (pick (orders.map (·.1))).head?.bind (orders.lookup ·)
                    let scope := (pick (scopes.map (·.1))).head?.bind (scopes.lookup ·)
                    p.get.map fun addr =>
                      ⟨{ order := order.getD .relaxed, scope := scope.getD .gpu }, t, dst, addr,
                       src,
                       (if order.isSome then [semFeature] else []) ++
                         (if scope.isSome then [scopeFeature] else [])⟩
            | _ => invalid "atom: a destination, an address and a source are expected"
    | [], _ => invalid "atom: an operation is expected"
    | _, [] => invalid "atom: a type is expected"
    | _, _  => invalid "atom: more than one operation, or more than one type"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ [feature] ++ (if f.t.width == 64 then [wideFeature] else []) ++
    f.needs

/-- The access of the operation: as the address says, and atomic. -/
def access (f : Form) (acc : Access) : Access := { acc with atomic := some f.atomic }

/-- What the instruction does: the value at the location becomes its sum with the source,
and the destination gets the value that was there. -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.src).bind fun b =>
    (f.addr.eval (some .global)).bind fun r =>
      (Sem.load (access f r.1) f.t r.2).bind fun old =>
        (Sem.store (access f r.1) f.t r.2 (old + b)).bind fun _ =>
          (Sem.write f.t f.dst old).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## What the program does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `atom.add` does.** If the source reads as `b`, the address evaluates to an
access and an address, the old value `old` is loaded there and a value can be stored
there, and the destination can be written afterwards: the sum is stored, the destination
is set to the old value, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {acc : Access} {a : Nat} {b old : BitVec f.t.width}
    (hb : Interp.Reads d id f.t f.src s b)
    (he : Addr.EvalsTo d id (some .global) false f.addr s acc a)
    (hl : Interp.Loads d id (access f acc) f.t a s old)
    (hs : Interp.Stores d id (access f acc) f.t a s)
    (hw : Interp.Writes d id f.t f.dst (Interp.storeAt id (access f acc) f.t a (old + b) s)) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst old
        (Interp.storeAt id (access f acc) f.t a (old + b) s))) := by
  unfold exec
  rw [hb.behaves_bind, he.behaves_bind, hl.behaves_bind, hs.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Laws

end Atom

end Instructions

end PTX
