module

public import PTXLean.Instructions.Common

/-!
# `mov` (9.7.10.3)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `mov.type d, a` for the types of the spec, with `a` a register, a component of a vector register, a special register, or a constant | the address of a variable, function or label; the vector forms (9.7.10.4), with `.b128` |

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

def vectorSizes : List String := ["v2", "v3", "v4"]

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := Sem.canWrite f.t f.dst && Sem.canRead f.t f.src .legacy

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods.filter (!vectorSizes.contains ·), i.operands with
  | [name], [.atom dst, .atom src] =>
    match DataType.ofName? name with
    | none   => invalid "mov: not a type"
    | some t =>
      if i.mods.length == 2 then
        -- `mov.vN.type`: whole vectors.
        if isVector dst then unsupported "mov: the vector forms"
        else invalid "mov: a vector register is expected"
      else if i.mods.length != 1 then invalid "mov: one type is expected"
      else if isVector dst || isVector src then
        -- Packing and unpacking.
        if packTypes.contains t then unsupported "mov: the vector forms"
        else invalid "mov: a vector register with a type that does not pack"
      else if !(isRegister dst && Sem.canWrite t dst) then
        invalid "mov: the destination does not fit the type"
      else if t == .b128 then
        if Sem.canRead t src then unsupported "mov.b128" else invalid "mov: the source does not fit the type"
      else if !types.contains t then invalid "mov: a type the instruction does not have"
      else
        match src with
        | .var _ _ | .func _ | .label _ => unsupported "mov: the address of a name"
        -- `ptxas` takes `mov.pred p, !q`; the syntax of the spec has `!` only on the third
        -- source of `set` and `setp`.
        | .notReg _ => invalid "mov: the complement of a predicate is not an operand of mov"
        | _ =>
          if !Sem.canRead t src .legacy then invalid "mov: the source does not fit the type"
          else if i.guarded && !Sem.guardSafe dst then
            unsupported "mov: a guarded write to a component of a vector register"
          else .ok ⟨t, dst, src⟩
  | [name], [.braces _, .atom _] | [name], [.atom _, .braces _] =>
    match DataType.ofName? name with
    | some t =>
      if i.mods.length == 1 && packTypes.contains t then unsupported "mov: the vector forms"
      else invalid "mov: a vector operand with a type that does not pack"
    | none => invalid "mov: not a type"
  | _, _ => invalid "mov: one type and two operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. -/
def features (f : Form) : List Feature := f.t.feature?.toList

def exec (f : Form) : Prog Eff Control := do
  let v ← Sem.read f.t f.src .legacy
  Sem.write f.t f.dst v
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `mov` does.** If the source reads as `x` and the destination can be written,
the program has one behaviour: the destination is set to `x`, nothing else changes, and
control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (hr : Interp.Reads d id f.t f.src s x .legacy) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst x s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.src .legacy).bind fun v =>
    (Sem.write f.t f.dst v).bind fun _ => Prog.pure Control.next) s _
  rw [hr.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Mov

end Instructions

end PTX
