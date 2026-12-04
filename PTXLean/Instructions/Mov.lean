module

public import PTXLean.Instructions.Common

/-!
# `mov` (9.7.10.3)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `mov.type d, a` for the types of the spec, with `a` a register, a component of a vector register, a special register, or a constant; `mov.u64`, `.s64`, `.b64` with the name of a function, which gives its address | the address of a variable or of an array element; the address of a function with another type; the vector forms: `mov.vN.type` (6.4.3), and packing and unpacking (9.7.10.4), with `.b128` |

**The vector forms** are not defined, and the decoder says which of them are PTX.

* `mov.vN.type d, a` moves a vector of `N` elements, 2 or 4, to another: each side is a
  vector register of `N` elements, a list of `N` registers in braces, or as source a
  special register that is a vector; the registers fit the type. The form is in the spec
  only as an example (6.4.3). `ptxas` also takes one value as the source and a type that
  does not fit the registers; the decoder does not.
* `mov.type d, a` with a bit type packs a vector into one value or unpacks one value into
  a vector: one side is a vector of two or four elements that together are as wide as the
  type, the other one register or constant of the type. In a destination list the bit
  bucket can stand for an element, though not for all. The registers of a list have types
  that go together two by two, as in a vector load. `ptxas` also takes a list of one
  element, a special register in a destination list and an address as the value; the
  decoder does not.

**An address** takes an integer or bit type; `ptxas` rejects the others. A label is not an
operand of `mov` (6.4.4). Whether a `.param` variable is a parameter, whose address can be
taken, the decoder does not see.

**The address of a function** is the one the launch gives the function (`Ctx.funcs`); it
is what an indirect call looks up (`Instructions/Call.lean`). `ptxas` takes a function
name with every type of `mov`, `.pred` and `.f32` too, and the spec does not say what a
type narrower than an address gives; those forms are not defined.

A special register may be read with the narrower type it had in early versions of PTX
(`Fit.legacy`; chapter 10).

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination.

Not defined because the device does not do what the spec says
(`docs/deviations.md`, D1): a `mov` under a guard whose destination is a component of a
vector register.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Mov.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mov

/-- `mov.t dst, src` -/
structure Form where
  t   : DataType
  dst : LAtom
  src : LAtom
deriving DecidableEq, Repr

/-- The types of `mov.type d, a`. -/
def types : List DataType :=
  [.pred, .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64]

/-- The types of the forms that pack and unpack a vector (9.7.10.4). -/
def packTypes : List DataType := [.b16, .b32, .b64, .b128]

/-- The vector sizes of `mov.vN.type`. `ptxas` does not know `.v3` here. -/
def vectorSizes : List (String × Nat) := [("v2", 2), ("v4", 4)]

/-- The types with which the address of a function is defined: "when moving address of a
kernel or a device function, only `.u32` or `.u64` instruction types are allowed", and a
signed type is taken with a warning (9.7.10.3); of those, the ones of 64 bits, which an
address has here. Not `.b64`, which `ptxas` takes too (found in a review). -/
def addrTypes : List DataType := [.u64, .s64]

/-- The operands of the form can be read and written with its type. A function as source
is read as its address. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst &&
    match f.src with
    | .func _ => addrTypes.contains f.t
    | a       => Sem.canRead f.t a .legacy

/-- The type of a register or of a component of a vector register. -/
def regType : LAtom → Option DataType
  | .reg r _ => some r.type.base
  | _        => none

/-- The registers of a list have types that go together two by two (5.2.1), as in a vector
load: `.u32` with `.s32` or `.b32`, and not `.u32` with `.f32`. -/
def similar (as : List LAtom) : Bool :=
  (as.filterMap regType).all fun a => (as.filterMap regType).all a.compatible

/-- A vector operand: a whole vector register, a special register that is a vector, or a
list in braces. -/
def isVecOperand : LOperand → Bool
  | .atom a   => isVector a
  | .braces _ => true
  | _         => false

/-- How many elements a vector operand has. -/
def count : LOperand → Nat
  | .atom (.reg r none)  => r.type.len
  | .atom (.sreg r none) => r.type.len
  | .braces as           => as.length
  | _                    => 0

/-- A vector of `n` elements that can be read with type `t`: a vector register, a special
register that is a vector, or a list of registers and constants. -/
def vecSource (t : DataType) (n : Nat) (fit : Fit) : LOperand → Bool
  | .atom (.reg r none)  => r.type.len == n && Fit.exact.accepts t r.type.base
  | .atom (.sreg r none) => r.type.len == n && fit.acceptsSreg t r
  | .braces as           => as.length == n && as.all (Sem.canRead t · fit) && similar as
  | _                    => false

/-- A vector of `n` elements that can be written with type `t`: a vector register, or a
list of registers, in which the bit bucket can stand for an element, though not for all
("provided that at least one element is a scalar register", 9.7.10.4). -/
def vecDest (t : DataType) (n : Nat) : LOperand → Bool
  | .atom (.reg r none) => r.type.len == n && Fit.exact.accepts t r.type.base
  | .braces as          =>
    as.length == n && !as.all (· == .bucket) && similar as &&
      as.all fun a => a == .bucket || (isRegister a && Sem.canWrite t a)
  | _                   => false

/-- The vector operand has two or four elements that together are as wide as the type:
"both the overall size of the vector and the size of the scalar must match the size of the
instruction type" (9.7.10.4). The elements are taken as bits. -/
def packs (t : DataType) (source : Bool) (o : LOperand) : Bool :=
  let n := count o
  let e := DataType.scalar (.bits (t.width / n))
  (n == 2 || n == 4) && t.width / n ≥ 8 &&
    (if source then vecSource e n .exact o else vecDest e n o)

/-- An index of an array element: "a constant integer, a register variable, or a simple
register with constant offset expression" (6.4.2). -/
def isIndex : LAtom → Bool
  | .imm c      => c.int?.isSome
  | .reg r none => r.type.len == 1 && (r.type.base.elem.isInt || r.type.base.elem.isBits)
  | .regOff r c =>
    r.type.len == 1 && (r.type.base.elem.isInt || r.type.base.elem.isBits) && c.int?.isSome
  | _           => false

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let sizes := i.mods.filterMap (vectorSizes.lookup ·)
  match i.mods.filter (fun m => (vectorSizes.lookup m).isNone), i.operands with
  | [name], [d, s] =>
    match DataType.ofName? name with
    | none   => invalid "mov: not a type"
    | some t =>
      match sizes with
      | _ :: _ :: _ => invalid "mov: more than one vector size"
      | [n] =>
        -- `mov.vN.type`, a vector to a vector (6.4.3). `ptxas` also takes one value as
        -- the source, which the spec does not have.
        if !types.contains t || t == .pred then
          invalid "mov: a type that does not go with a vector"
        else if vecDest t n d && vecSource t n .legacy s then unsupported "mov: the vector forms"
        else invalid "mov: two vectors of that many elements of the type are expected"
      | [] =>
        if isVecOperand d || isVecOperand s then
          -- Packing and unpacking (9.7.10.4): a vector on one side, one value on the other.
          if !packTypes.contains t then
            invalid "mov: a vector operand with a type that does not pack"
          else
            match d, s with
            | .atom dst, s =>
              if isVecOperand (.atom dst) then
                match s with
                | .atom src =>
                  if !(isValue src && Sem.canRead t src) then
                    invalid "mov: the source does not fit the type"
                  else if !packs t false d then
                    invalid "mov: the vector is not as wide as the type"
                  else unsupported "mov: the vector forms"
                | _ => invalid "mov: a vector on both sides"
              else if !(isRegister dst && Sem.canWrite t dst) then
                invalid "mov: the destination does not fit the type"
              else if !packs t true s then invalid "mov: the vector is not as wide as the type"
              else unsupported "mov: the vector forms"
            | d, .atom src =>
              if !(isValue src && Sem.canRead t src) then
                invalid "mov: the source does not fit the type"
              else if !packs t false d then invalid "mov: the vector is not as wide as the type"
              else unsupported "mov: the vector forms"
            | _, _ => invalid "mov: a vector on both sides"
        else
          match d, s with
          | .atom dst, .atom src =>
            if !(isRegister dst && Sem.canWrite t dst) then
              invalid "mov: the destination does not fit the type"
            else if t == .b128 then
              if Sem.canRead t src then unsupported "mov.b128"
              else invalid "mov: the source does not fit the type"
            else if !types.contains t then invalid "mov: a type the instruction does not have"
            else
              match src with
              | .func _ =>
                if !addrTypes.contains t then
                  unsupported "mov: the address of a function with a type that is not 64 bits wide"
                else if i.guarded && !Sem.guardSafe dst then
                  unsupported "mov: a guarded write to a component of a vector register"
                else .ok ⟨t, dst, src⟩
              | .var _ _ =>
                -- `ptxas` takes an integer or bit type for an address, and no other.
                if t.elem.isInt || t.elem.isBits then unsupported "mov: the address of a name"
                else invalid "mov: an address with a type that is not an integer or bit type"
              -- "Labels and function names can be used only in `bra`/`brx.idx` and `call`
              -- instructions respectively" (6.4.4).
              | .label _ => invalid "mov: a label is not an operand of mov"
              -- `ptxas` takes `mov.pred p, !q`; the syntax of the spec has `!` only on the
              -- third source of `set` and `setp`.
              | .notReg _ => invalid "mov: the complement of a predicate is not an operand of mov"
              | _ =>
                if !Sem.canRead t src .legacy then invalid "mov: the source does not fit the type"
                else if i.guarded && !Sem.guardSafe dst then
                  unsupported "mov: a guarded write to a component of a vector register"
                else .ok ⟨t, dst, src⟩
          | .atom dst, .index (.var _ off) idx =>
            -- The address of an array element (6.4.2; "`mov.u32 ptr, A[5]`").
            if !(isRegister dst && Sem.canWrite t dst) then
              invalid "mov: the destination does not fit the type"
            else if !(types.contains t && (t.elem.isInt || t.elem.isBits)) then
              invalid "mov: an address with a type that is not an integer or bit type"
            else if !(off == .s64 0 && isIndex idx) then
              invalid "mov: the index of an array element is an integer or a register"
            else unsupported "mov: the address of a name"
          | _, _ => invalid "mov: each operand is a register or a value"
  | _, _ => invalid "mov: one type and two operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The value of the source: what the operand reads as, or for a function its address. -/
def source (f : Form) : Prog Eff (BitVec f.t.width) :=
  match f.src with
  | .func fn => do
    let ctx ← Sem.ctx
    match ctx.funcs[fn]? with
    | some a => pure (BitVec.ofNat _ a)
    | none   => Sem.unsupported "the address of a function the launch does not place"
  | a => Sem.read f.t a .legacy

/-- Move the value, and with it the exact value the source holds besides its bits, if it
holds one: the product of a multiplication without a rounding modifier, which a later
addition may be fused with (`Instructions/Floats.lean`). `ptxas` follows a product through
a `mov`, also through one of a bit type. -/
def exec (f : Form) : Prog Eff Control :=
  (source f).bind fun v => (Sem.exactAt f.src).bind fun e =>
    (Sem.write f.t f.dst v).bind fun _ => (Sem.keep f.dst e).bind fun _ =>
      Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The source of a form whose operand reads as `x` is `x`. -/
theorem behaves_source {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s x .legacy) :
    Interp.Behaves d id (source f) s (.ok (x, s)) := by
  have hnf : ∀ fn, f.src ≠ .func fn := by
    intro fn h
    have hrun : Interp.run d id (Sem.read f.t f.src .legacy) s = .ok (x, s) := hr
    rw [h] at hrun
    unfold Sem.read Sem.unsupported at hrun
    rw [Interp.run_fail] at hrun
    cases hrun
  have hs : source f = Sem.read f.t f.src .legacy := by
    unfold source
    split
    · next fn h => exact absurd h (hnf fn)
    · rfl
  rw [hs]
  exact hr.behaves

/-- The source of a form that names a function is the address the launch gives it. -/
theorem behaves_source_func {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {fn a : Nat}
    (hsrc : f.src = .func fn) (ha : s.machine.launch.layout.funcs[fn]? = some a) :
    Interp.Behaves d id (source f) s (.ok (BitVec.ofNat _ a, s)) := by
  unfold source
  rw [hsrc]
  show Interp.Behaves d id (Sem.ctx.bind fun ctx =>
    match ctx.funcs[fn]? with
    | some a => Prog.pure (BitVec.ofNat f.t.width a)
    | none   => Sem.unsupported "the address of a function the launch does not place") s _
  rw [Interp.behaves_ctx_bind]
  simp only [ha]
  exact Interp.behaves_pure _ _

/-- **What `mov` does.** If the source reads as `x` and holds `e` besides its bits, and
the destination can be written, the program has one behaviour: the destination is set to
`x` and holds `e`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec_exact {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x : BitVec f.t.width} {e : Option Exact}
    (hr : Interp.Reads d id f.t f.src s x .legacy) (he : Interp.Holds d id f.src s e)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.keepIn id f.dst e (Interp.setDest id f.t f.dst x s))) := by
  unfold exec
  rw [Interp.behaves_bind_of_ok (behaves_source f hr), he.behaves_bind, hw.behaves_bind,
    (hw.keeps _).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `mov` does, for a source that holds no exact value.** If the source reads as
`x` and the destination can be written, the program has one behaviour: the destination is
set to `x`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s x .legacy) (he : Interp.Holds d id f.src s none)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst x s)) := by
  have := behaves_exec_exact f hr he hw
  rwa [Interp.keepIn_none] at this

/-- **What `mov` of a function name does**: the destination is set to the address of the
function. -/
theorem behaves_exec_func {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {fn a : Nat}
    (hsrc : f.src = .func fn) (ha : s.machine.launch.layout.funcs[fn]? = some a)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ a) s)) := by
  have he : Interp.Holds d id f.src s none := by rw [hsrc]; rfl
  unfold exec
  rw [Interp.behaves_bind_of_ok (behaves_source_func f hsrc ha), he.behaves_bind,
    hw.behaves_bind, (hw.keeps _).behaves_bind, Interp.keepIn_none]
  exact Interp.behaves_pure _ _

end Mov

end Instructions

end PTX
