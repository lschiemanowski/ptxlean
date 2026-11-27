module

public import PTXLean.Instructions.Common

/-!
# `add`, integer (9.7.1.1)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| the types `.u16` `.u32` `.u64` `.s16` `.s32` `.s64`, and `.sat` with `.s32` | `add.sat.u32` and the packed types (from PTX 8.0 and 9.2, with target rules); floating-point `add` (9.7.3.1) and `add.cc` (9.7.2.1), which are instructions of their own |

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination, a special register is not a source, and `.sat` goes only with `.s32` (and
`.u32` under its target rule).

Not defined because the device does not do what the spec says (`docs/deviations.md`):

* D1: an `add` under a guard whose destination is a component of a vector register;
* D2: `add.sat.s32` with a component of a vector register as destination.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Add.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Add

/-- `add.t dst, a, b`, with `.sat` if `sat` -/
structure Form where
  t   : DataType
  sat : Bool
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The integer types of `add`, without the packed ones. -/
def types : List DataType := [.u16, .u32, .u64, .s16, .s32, .s64]

/-- The packed types of `add`. -/
def packed : List String := ["u16x2", "s16x2", "u8x4", "s8x4"]

/-- The types of floating-point `add` (9.7.3.1, 9.7.4.1). -/
def floats : List String := ["f16", "f16x2", "bf16", "bf16x2", "f32", "f32x2", "f64"]

/-- The types of `add.cc` (9.7.2.1). -/
def carryTypes : List DataType := [.u32, .s32, .u64, .s64]

def rounding : List String := ["rn", "rz", "rm", "rp"]

def modifiers : List String := rounding ++ ["ftz", "sat", "cc"]

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rounded := i.mods.any (rounding.contains ·)
  let ftz := i.mods.contains "ftz"
  let cc := i.mods.contains "cc"
  let sat := i.mods.contains "sat"
  let typeMods := i.mods.filter (!modifiers.contains ·)
  if i.mods.length != typeMods.length + (i.mods.filter (modifiers.contains ·)).eraseDups.length ||
      (i.mods.filter (rounding.contains ·)).length > 1 then
    invalid "add: a modifier twice, or two rounding modes"
  else
    match typeMods, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      if packed.contains name then
        if rounded || ftz || cc then invalid "add: a modifier that does not go with a packed type"
        else unsupported "add: the packed types"
      else if floats.contains name then
        if cc || (name == "f64" && (ftz || sat)) then
          invalid "add: a modifier that does not go with this floating-point type"
        else unsupported "add: floating-point addition"
      else
        match DataType.ofName? name with
        | none   => invalid "add: not a type"
        | some t =>
          if !types.contains t then invalid "add: a type the instruction does not have"
          else if rounded || ftz then
            invalid "add: a floating-point modifier with an integer type"
          else if cc then
            if !sat && carryTypes.contains t then unsupported "add.cc"
            else invalid "add: .cc does not go with this type or with .sat"
          else if sat && t == .u32 then unsupported "add.sat.u32"
          else if sat && t != .s32 then invalid "add: .sat does not apply to this type"
          else if !(isRegister dst && isValue a && isValue b &&
              Sem.canWrite t dst && Sem.canRead t a && Sem.canRead t b) then
            invalid "add: an operand does not fit the type"
          else if i.guarded && !Sem.guardSafe dst then
            unsupported "add: a guarded write to a component of a vector register"
          else if sat && !Sem.guardSafe dst then
            unsupported "add.sat: a component of a vector register as destination"
          else .ok ⟨t, sat, dst, a, b⟩
    | [wide, narrow], some [_, _, _] =>
      -- Mixed precision (9.7.5.1).
      if wide == "f32" && (narrow == "f16" || narrow == "bf16") && !cc then
        unsupported "add: mixed-precision addition"
      else invalid "add: two types that do not go together"
    | _, _ => invalid "add: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The sum of two signed numbers of `w` bits, limited to the range of the type (`.sat`). -/
def satAdd {w : Nat} (x y : BitVec w) : BitVec w :=
  let lo : Int := -(2 ^ (w - 1))
  let hi : Int := 2 ^ (w - 1) - 1
  BitVec.ofInt w (max lo (min hi (x.toInt + y.toInt)))

/-- The result of the form for two operands: the sum, cut to the width of the type, or
with `.sat` limited to its range. -/
def value (f : Form) (x y : BitVec f.t.width) : BitVec f.t.width :=
  if f.sat then satAdd x y else x + y

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  Sem.write f.t f.dst (value f x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `add` does.** If the sources read as `x` and `y` and the destination can be
written, the program has one behaviour: the destination is set to `value f x y`, nothing
else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.write f.t f.dst (value f x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Add

end Instructions

end PTX
