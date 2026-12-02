module

public import PTXLean.Instructions.Common

/-!
# `cvt`, between integer types (9.7.10.24, 6.5.1)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `cvt{.sat}.dtype.atype d, a` with both types among `.u8` `.u16` `.u32` `.u64` `.s8` `.s16` `.s32` `.s64` | every conversion from or to a floating-point type, with its rounding and saturation modifiers; the packed forms |

"Convert between different types and sizes." Between two integer types Table 15 says how:
a source of a signed type is sign-extended to a wider type, one of an unsigned type is
zero-extended, and to a narrower type the value is chopped, "keep only low bits that fit".
Between types of one size the bits stay as they are. All of these are one function here:
the number the source is, as its type reads it, cut to the width of the destination
(`convert`).

**`.sat`** "limits the result to MININT..MAXINT for the size of the operation. Note that
saturation applies to both signed and unsigned integer types. The saturation modifier is
allowed only in cases where the destination type's value range is not a superset of the
source type's value range". With it the number the source is, as its type reads it, is
limited to the range of the destination type.

**Operands** (9.4.1). A register may be wider than the type it is used with
(`Fit.wide`). "When a source operand has a size that exceeds the instruction-type size,
the source data is truncated (chopped)", and "if the destination register is wider than
the destination format, the result is extended to the destination register width after
chopping. The type of extension (sign or zero) is based on the destination format. For
example, `cvt.s16.u32` targeting a 32-bit register first chops to 16-bit, then
sign-extends to 32-bit." A special register is a source, as for `mov`.

The integer and floating-point rounding modifiers and `.ftz` do not go with a conversion
between two integer types: "integer rounding is illegal in all other instances", and so is
floating-point rounding; `.ftz` "can only be specified when either `.dtype` or `.atype` is
`.f32`".

The forms with a floating-point type are recognized by their types and the number of
their operands, and by the rounding mode a conversion between an integer and a
floating-point type must have ("required", and `ptxas` asks for it, though the spec's own
examples `cvt.f32.s32 f,i` and `cvt.s32.f64 j,r` are without one). Which other modifiers
go with which of them is not checked, so the decoder may call one of them not defined
that `ptxas` rejects.

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination.

Not defined because the device does not do what the spec says (`docs/deviations.md`;
`scripts/probes/cvt.py`):

* D1: a `cvt` under a guard whose destination is a component of a vector register;
* D2: `cvt.sat` with a component of a vector register as destination. The device does
  not limit the result of `cvt.sat.u32.u64` and `cvt.sat.u32.s64` there, and the form is
  not defined for any types;
* D3: a 128-bit register as destination. The device extends a result of a signed type
  of less than 64 bits by its sign to 64 bits and by zeros from there, as a load does,
  and in one random program the upper half came out differently for a reason that was
  not found. The form is not defined for any type. A 128-bit register as source is.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Cvt.lean`); the program against an RTX 5090 on
random programs (`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Cvt

/-- `cvt.d.a dst, src`, with `.sat` if `sat` -/
structure Form where
  d   : DataType
  a   : DataType
  sat : Bool
  dst : LAtom
  src : LAtom
deriving DecidableEq, Repr

/-- The integer types of `cvt`. -/
def ints : List DataType := [.u8, .u16, .u32, .u64, .s8, .s16, .s32, .s64]

/-- The floating-point types of the forms with two operands. -/
def floats : List String := ["bf16", "f16", "f32", "f64", "tf32"]

/-- The types of the packed forms. -/
def packed : List String :=
  ["f16x2", "bf16x2", "e4m3x2", "e5m2x2", "e2m1x2", "e2m3x2", "e3m2x2", "e2m1x4", "e4m3x4",
   "e5m2x4", "e2m3x4", "e3m2x4", "ue8m0x2", "s2f6x2", "ue5m3x2"]

def intRounding : List String := ["rni", "rzi", "rmi", "rpi"]

def floatRounding : List String := ["rn", "rz", "rm", "rp", "rna", "rs"]

/-- The modifiers that are not types. -/
def modifiers : List String :=
  intRounding ++ floatRounding ++
    ["ftz", "sat", "relu", "satfinite", "pzo", "scaled::n1::ue8m0", "scaled::n2::ue8m0"]

/-- The numbers a value of type `d` can be include those a value of type `a` can be: then
nothing is limited, and `.sat` is not allowed. -/
def covers (d a : DataType) : Bool :=
  if a.elem.isSignedInt then d.elem.isSignedInt && a.width ≤ d.width
  else if d.elem.isSignedInt then a.width < d.width
  else a.width ≤ d.width

/-- A register of 128 bits. -/
def is128 : LAtom → Bool
  | .reg r none => r.type.width == 128
  | _           => false

/-- The operands of the form can be read and written with its types, a register being as
wide as the type or wider. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.d f.dst .wide && Sem.canRead f.a f.src .wide

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let typeMods := i.mods.filter (!modifiers.contains ·)
  let rounded := i.mods.any fun m => intRounding.contains m || floatRounding.contains m
  let sat := i.mods.contains "sat"
  if i.mods.length != typeMods.length + (i.mods.filter (modifiers.contains ·)).eraseDups.length then
    invalid "cvt: a modifier twice"
  else
    match typeMods with
    | [dn, an] =>
      if packed.contains dn || packed.contains an then
        if 2 ≤ i.operands.length && i.operands.length ≤ 4 then unsupported "cvt: the packed forms"
        else invalid "cvt: a destination and one to three sources are expected"
      else if floats.contains dn || floats.contains an then
        if !((floats.contains dn || (DataType.ofName? dn).any (ints.contains ·)) &&
            (floats.contains an || (DataType.ofName? an).any (ints.contains ·))) then
          invalid "cvt: a type the instruction does not have"
        else if i.operands.length != 2 then invalid "cvt: two operands are expected"
        -- `ptxas` asks for the rounding the spec calls required; the spec's own examples
        -- `cvt.f32.s32` and `cvt.s32.f64` are without it.
        else if floats.contains dn && !floats.contains an &&
            !i.mods.any (floatRounding.contains ·) then
          invalid "cvt: from an integer to a floating-point type without a rounding mode"
        else if !floats.contains dn && floats.contains an &&
            !i.mods.any (intRounding.contains ·) then
          invalid "cvt: from a floating-point type to an integer without an integer rounding mode"
        else unsupported "cvt: conversions from or to a floating-point type"
      else
        match DataType.ofName? dn, DataType.ofName? an, i.operands.mapM atom? with
        | some d, some a, some [dst, src] =>
          if !(ints.contains d && ints.contains a) then
            invalid "cvt: a type the instruction does not have"
          else if rounded then invalid "cvt: rounding between two integer types"
          else if i.mods.any (fun m => modifiers.contains m && m != "sat") then
            invalid "cvt: a floating-point modifier between two integer types"
          else if sat && covers d a then
            invalid "cvt: .sat where nothing can be limited"
          else if !(isRegister dst && Sem.canWrite d dst .wide && Sem.canRead a src .wide) then
            invalid "cvt: an operand does not fit the type"
          else if is128 dst then unsupported "cvt: a 128-bit register as destination"
          else if i.guarded && !Sem.guardSafe dst then
            unsupported "cvt: a guarded write to a component of a vector register"
          else if sat && !Sem.guardSafe dst then
            unsupported "cvt.sat: a component of a vector register as destination"
          else .ok ⟨d, a, sat, dst, src⟩
        | some _, some _, _ => invalid "cvt: two operands, a register and a value, are expected"
        | _, _, _ => invalid "cvt: not a type"
    | _ => invalid "cvt: two types are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its types. -/
def features (f : Form) : List Feature := f.d.feature?.toList ++ f.a.feature?.toList

/-- The number a value of type `a` is: signed or unsigned as the type is. -/
def number (a : DataType) (x : BitVec a.width) : Int :=
  if a.elem.isSignedInt then x.toInt else x.toNat

/-- **The conversion.** The number the source is, cut to the width of the destination:
sign extension from a signed type, zero extension from an unsigned one, and the low bits
for a narrower destination. With `.sat` the number is first limited to the range of the
destination type. -/
def convert (d a : DataType) (sat : Bool) (x : BitVec a.width) : BitVec d.width :=
  let n := number a x
  if sat then
    let lo : Int := if d.elem.isSignedInt then -(2 ^ (d.width - 1)) else 0
    let hi : Int := if d.elem.isSignedInt then 2 ^ (d.width - 1) - 1 else 2 ^ d.width - 1
    BitVec.ofInt d.width (max lo (min hi n))
  else BitVec.ofInt d.width n

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.a f.src .wide
  Sem.write f.d f.dst (convert f.d f.a f.sat x) .wide
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `cvt` does.** If the source reads as `x` and the destination can be written,
the program has one behaviour: the destination is set to `convert f.d f.a f.sat x`,
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.a.width}
    (ha : Interp.Reads d id f.a f.src s x .wide) (hw : Interp.Writes d id f.d f.dst s .wide) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.d f.dst (convert f.d f.a f.sat x) s)) := by
  show Interp.Behaves d id ((Sem.read f.a f.src .wide).bind fun x =>
    (Sem.write f.d f.dst (convert f.d f.a f.sat x) .wide).bind fun _ =>
      Prog.pure Control.next) s _
  rw [ha.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- From an unsigned type, without `.sat`, the result is the bits of the number the
source is, cut to the width of the destination. (It is that number where the destination
type holds it: `convert .s32 .u32 false 0xffffffff` is `0xffffffff`, which as `.s32` is
-1.) -/
theorem convert_unsigned (d a : DataType) (x : BitVec a.width)
    (ha : a.elem.isSignedInt = false) :
    convert d a false x = BitVec.ofNat d.width x.toNat := by
  simp [convert, number, ha]

end Cvt

end Instructions

end PTX
