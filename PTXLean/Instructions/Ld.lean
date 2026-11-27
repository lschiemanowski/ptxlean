module

public import PTXLean.Instructions.Address

/-!
# `ld` (9.7.10.8)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `ld{.weak}{.ss}.type d, [a]` for the fifteen types of the spec, in every state space or with a generic address; `a` a variable or a 64-bit register, with an optional offset; `ld.param` of a variable | the other synchronizations and their scopes; cache operators, hints and a cache policy; the vector forms; `.shared::cluster`, `.param::func`; `ld.param` through a register; a constant address, an array element; 32-bit addressing (`Instructions/Address.lean`) |

The destination register may be wider than the type: the value is extended, with the
sign for a signed integer type and with zeros otherwise (9.4.1, Table 27).

Where the bytes are is the kernel's to say (`Eff.load`). A load that faults is undefined
behaviour: bytes that are not allocated, or an address that is not a multiple of the size
(6.4.1).

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination; an instruction without a state space does not take a `.const` variable.

Not defined because the toolchain does not do what the spec says (`docs/deviations.md`):

* A10: a component of a vector register as destination. `ptxas` crashes on a 32-bit load
  from shared memory into a component, so no such load is defined, from any state space,
  guarded or not;
* D3: a load of type `.s8`, `.s16` or `.s32` into a `.b128` register. Table 28 says the
  value is sign-extended; the device extends it to 64 bits and leaves the upper half
  zero.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Ld.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Ld

/-- `ld.space.t dst, [addr]`; without `space` the address is generic. -/
structure Form where
  space : Option StateSpace
  /-- Written as `.param::entry`: the address must be that of a kernel parameter. -/
  entry : Bool
  t     : DataType
  dst   : LAtom
  addr  : Addr
  /-- What the way the instruction is written needs to be available, beyond its type. -/
  needs : List Feature
deriving DecidableEq, Repr

/-- The destination can be written with the type, and the address computed. -/
def Form.typed (f : Form) : Bool := Sem.canWrite f.t f.dst .wide && f.addr.typed

/-- A signed integer type of less than 64 bits. -/
def narrowSigned (t : DataType) : Bool := t.elem.isSignedInt && t.width < 64

/-- A register of 128 bits. -/
def is128 : LAtom → Bool
  | .reg r none => r.type.width == 128
  | _           => false

/-- The data operand of a vector form: a list in braces, or a whole vector register. -/
def isVectorOperand : LOperand → Bool
  | .braces _ => true
  | .atom a   => isVector a
  | _         => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (Quals.of false i.mods).bind fun q =>
    let policy := i.operands.length == 3 && i.mods.contains "L2::cache_hint"
    if !(i.operands.length == 2 || policy) then
      invalid "ld: a destination and an address are expected"
    else
      match i.operands with
      | d :: a :: _ =>
        (Addr.of a).bind fun addr =>
          if !addr.goesWith q.space then
            invalid "ld: the state space does not go with the address"
          else if q.vector then
            if isVectorOperand d then unsupported "ld: the vector forms"
            else invalid "ld: a vector is expected as destination"
          else
            match d with
            | .atom dst =>
              if !isRegister dst then invalid "ld: the destination is not a register"
              else if !Sem.canWrite q.type dst .wide then
                invalid "ld: the destination does not fit the type"
              else if q.entry && !(addr matches .var _ _) then
                invalid "ld.param::entry: the name of a kernel parameter is expected"
              else if policy then unsupported "ld: a cache policy"
              else if let some why := q.other then unsupported ("ld: " ++ why)
              else if cfg.addressSize != .a64 then unsupported "ld: 32-bit addressing"
              else if q.space == some .param && !(addr matches .var _ _) then
                unsupported "ld.param through a register"
              else if !Sem.guardSafe dst then
                unsupported "ld: a component of a vector register as destination"
              else if narrowSigned q.type && is128 dst then
                unsupported "ld: a signed type of less than 64 bits into a 128-bit register"
              else .ok ⟨q.space, q.entry, q.type, dst, addr, q.needs⟩
            | _ => invalid "ld: the destination is not a register"
      | _ => invalid "ld: a destination and an address are expected"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- What the form needs to be available: its type, and what its spelling needs. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ f.needs

def exec (f : Form) : Prog Eff Control := do
  let (acc, a) ← f.addr.eval f.space f.entry
  let v ← Sem.load acc f.t a
  Sem.write f.t f.dst v .wide
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does -/

section Laws

variable {β : Type} {d : Decls} {id id' : ThreadId}

/-- **What `ld` does.** If the address evaluates to an access and an address, the value
`v` is loaded from there, and the destination can be written, the program has one
behaviour: the destination is set to `v`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (he : Addr.EvalsTo d id f.space f.entry f.addr s acc a)
    (hl : Interp.Loads d id acc f.t a s v) (hw : Interp.Writes d id f.t f.dst s .wide) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst v s)) := by
  show Interp.Behaves d id ((f.addr.eval f.space f.entry).bind fun r =>
    (Sem.load r.1 f.t r.2).bind fun v => (Sem.write f.t f.dst v .wide).bind fun _ =>
      Prog.pure Control.next) s _
  rw [he.behaves_bind, hl.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Laws

end Ld

end Instructions

end PTX
