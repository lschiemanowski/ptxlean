module

public import PTXLean.Instructions.Common

/-!
# `add`, integer (9.7.1.1)

```
add.type1        d, a, b;      .type1 = { .u16, .u64, .s16, .s64 }
add{.sat}.type2  d, a, b;      .type2 = { .u32, .u16x2, .u8x4, .s32, .s16x2, .s8x4 }
```

"Performs addition and writes the resulting value into a destination register": `d = a +
b`, and for `.u16x2` and `.s16x2` the two half words, for `.u8x4` and `.s8x4` the four
quarter words, of `a` and `b` are added "in parallel", `d[i] = iA[i] + iB[i]`. `.sat`
"limits result to MININT..MAXINT (no overflow) for the size and signedness of the
operation. Applies only to `.u32`, `.s32`, `.u16x2`, `.s16x2`, `.u8x4`, `.s8x4` types."

| Form | | Checked |
|---|---|---|
| `add.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64` | defined: the sum, cut to the type | the device: random programs, and the edges of each type in the probe |
| `add.sat.s32` | defined: the sum of the two signed numbers, limited to the signed range | the device: random programs; the probe at the ends of the range, with registers and with a constant as either source |
| `add.sat.s32` with two constants as sources | **refused** (`unsupported`): assembled without the optimizer, the device does not give the limited sum where the first constant is `-2^31` (`docs/deviations.md`, D14). It is refused for any two constants: what the assembler does with them was seen on some pairs only | the probe records what the device does, for 45 pairs of constants (`WARP_SZ` among them, and the 13 pairs of constants of `scripts/probes/add-sat-constants.py`, which found D14); it gives another value than the limited sum for 11 of the 12 whose first constant is `-2^31` or 2147483648 (not with 0 as the second) |
| `add.sat.u32` | defined: the sum of the two unsigned numbers, limited to `2^32 - 1`; with two constants too | the device, with the target `sm_120f`: the probe |
| `add.u16x2`, `add.s16x2` | defined: each half word the sum of the two, cut to 16 bits, with no carry from one into the next | the device: random programs, and the probe |
| `add.sat.u16x2`, `add.sat.s16x2` | defined: each half word the sum, limited to 0..0xffff, or to -0x8000..0x7fff for the signed type | the device, with the target `sm_120f`: the probe |
| `add.u8x4`, `add.s8x4` | defined: each quarter word the sum of the two, cut to 8 bits, with no carry from one into the next | the device, with the target `sm_120f`: the probe |
| `add.sat.u8x4`, `add.sat.s8x4` | defined: each quarter word the sum, limited to 0..0xff, or to -0x80..0x7f for the signed type | the device, with the target `sm_120f`: the probe |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `add`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component, for all sixteen forms |
| any form with `.sat`, with a component of a vector register as destination | **refused** (`unsupported`): without a guard the device does not limit the sum (`docs/deviations.md`, D2). Seen for the first and the second component of a `.v2` register, for all six forms with `.sat`: the sum, or that of each element, is cut to its width as without `.sat`. Under a guard that holds, the same instructions give the limited sum; under a guard they are refused for D1 all the same | the probe records what the device does, without a guard and under a guard that holds and one that does not |

The probe is `scripts/probes/add.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the
model. What the device gives for the cases whose form the model defines (3,886 pairs of
sources; not the cases under a guard that is false, and not the refused forms) is written
by `scripts/probes/add-int-vectors.py` into `Tests/Instructions/AddIntVectors.lean`, where
`value` is checked against every row; `Tests/Instructions/Add.lean` has examples chosen by
hand. Random programs are those of `lake exe instrfuzz`, which has the six scalar types,
`.u16x2`, `.s16x2` and `add.sat.s32`; the other forms with `.sat` and the packed types of
four quarter words need a family-specific target, which the fuzzer's module does not have.
A source in a `.b32` or `.b64` register that a floating-point instruction wrote is read as
its bits, which the probe shows for each form (for `shl.b64` the assembler converts such a
register, `docs/deviations.md`, D17).

**Versions and targets.** The instruction "Introduced in PTX ISA version 1.0", "Supported
on all target architectures"; "add.u16x2 and add.s16x2 introduced in PTX ISA version 8.0",
"require sm_90 or higher"; "add{.sat}.u8x4, add{.sat}.s8x4, add.sat.u16x2, add.sat.s16x2
and add.sat.u32 introduced in PTX ISA version 9.2" and "supported on following
family-specific architectures: sm_107f or higher in the same family, sm_120f or higher in
the same family". A form names the feature `add.u16x2`, `add.s16x2`, `add.u8x4` or
`add.s8x4` for a packed type, `add.sat.u16x2` or `add.sat.s16x2` for `.sat` with one of two
half words, and `add.sat.u32` for that form, for the feature table
(`Instructions/Features.lean`). `ptxas` gives the same verdict as the section on each of
these forms under the sixteen pairs of version and target the probe asks, from PTX 7.8 with
`sm_90` to PTX 9.2 with `sm_121f`; `sm_107f` it does not know, so that clause is from the
spec only.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination, and an operand of a packed type is a register and not a
constant (the section says only that it has the type `.b32`). A special register is not a
source either, which the spec says itself: special registers are "accessed through mov or
cvt instructions" (chapter 10). That `.sat` goes with the types of `.type2` only is the
section's, in its syntax and in its notes, and `ptxas` has it so too.

**Where this follows the spec, and `ptxas` takes more**: `.sat` twice; `.pred` as a
modifier; the name of a device function or of the kernel, or a variable with an offset, as
a source; and an `.f16x2` register as an operand of a packed type, where the section has
`.b32`. Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`, or a mark of
the sweep (`units/9.7.1.1.marks`). What `ptxas` makes of these forms was not looked at.

**The other instructions with this opcode.** `add.cc` (9.7.2.1) is decoded by
`Instructions/Addc.lean`; floating-point `add` (9.7.3.3), half-precision `add` (9.7.4.1)
and mixed-precision `add` (9.7.5.1) by `Instructions/AddFloat.lean`,
`Instructions/AddHalf.lean` and `Instructions/AddMixed.lean`: the instruction set sends an
`add` with `.cc`, with a floating-point type, or with more than one type, there first
(`Instructions/Set.lean`). What this decoder still says of such forms is not reached
through the instruction set.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). With the
optimizer on, `ptxas` merges an `add` of a constant into an `add.sat` with a constant that
follows it, and the result is limited where the spec does not limit it, or the other way
round (`docs/deviations.md`, D10); and it gives the limited sum of two constants where
`ptxas -O0` does not (D14).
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

/-- The types of half-precision `add` (9.7.4.1), which `Instructions/AddHalf.lean`
decodes. -/
def halves : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The types of floating-point `add` (9.7.3.3), which `Instructions/AddFloat.lean`
decodes. -/
def floats : List String := ["f32", "f32x2", "f64"]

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
        -- The packed integer types, whose operands are `.b32` registers.
        match DataType.ofName? name with
        | none   => invalid "add: not a type"
        | some t =>
          if rounded || ftz || cc then
            invalid "add: a modifier that does not go with a packed type"
          else if !([dst, a, b].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
              Sem.canRead t b) then
            -- "Operands d, a and b have type `.b32`": registers, as `ptxas` has it.
            invalid "add: an operand does not fit the type"
          else if i.guarded && !Sem.guardSafe dst then
            unsupported "add: a guarded write to a component of a vector register"
          else if sat && !Sem.guardSafe dst then
            unsupported "add.sat: a component of a vector register as destination"
          else .ok ⟨t, sat, dst, a, b⟩
      else if halves.contains name then
        -- Half precision (9.7.4.1), which `Instructions/AddHalf.lean` decodes.
        unsupported "add: half-precision addition"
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
          else if cc && (sat || !carryTypes.contains t) then
            invalid "add: .cc does not go with this type or with .sat"
          else if sat && !(t == .s32 || t == .u32) then
            invalid "add: .sat does not apply to this type"
          else if !(isRegister dst && isValue a && isValue b &&
              Sem.canWrite t dst && Sem.canRead t a && Sem.canRead t b) then
            invalid "add: an operand does not fit the type"
          else if cc then unsupported "add.cc"
          else if i.guarded && !Sem.guardSafe dst then
            unsupported "add: a guarded write to a component of a vector register"
          else if sat && !Sem.guardSafe dst then
            unsupported "add.sat: a component of a vector register as destination"
          else if sat && t == .s32 && isConstant a && isConstant b then
            unsupported "add.sat.s32 of two constants"
          else .ok ⟨t, sat, dst, a, b⟩
    | [wide, narrow], some [_, _, _] =>
      -- Mixed precision (9.7.5.1), which `Instructions/AddMixed.lean` decodes.
      if wide == "f32" && (narrow == "f16" || narrow == "bf16") && !cc then
        unsupported "add: mixed-precision addition"
      else invalid "add: two types that do not go together"
    | _, _ => invalid "add: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `add.sat.u32` (PTX 9.2; `sm_107f` and `sm_120f` and higher in their
families). -/
def satU32Feature : Feature := ⟨"add.sat.u32"⟩

/-- The packed types of `add`, as types. -/
def packedTypes : List DataType := [.u16x2, .s16x2, .u8x4, .s8x4]

/-- The feature of a packed type, with `.sat` or without: `add.u16x2` and `add.s16x2` ("PTX
ISA version 8.0", "require `sm_90` or higher"), `add.u8x4` and `add.s8x4` (`add{.sat}.u8x4`
and `add{.sat}.s8x4`: PTX 9.2, `sm_107f` and `sm_120f` and higher in their families). -/
def packedFeature (t : DataType) : Feature := ⟨"add." ++ (t.name?.getD "")⟩

/-- The feature of `.sat` with a packed type of two half words: `add.sat.u16x2` and
`add.sat.s16x2` (PTX 9.2, `sm_107f` and `sm_120f` and higher in their families). -/
def satPackedFeature (t : DataType) : Feature := ⟨"add.sat." ++ (t.name?.getD "")⟩

/-- What the form needs to be available: its type; for `add.sat.u32` that form; for a packed
type that type with the opcode, and for `.sat` with `.u16x2` or `.s16x2` that form too. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.sat && f.t == .u32 then [satU32Feature] else []) ++
    (if packedTypes.contains f.t then [packedFeature f.t] else []) ++
    (if f.sat && (f.t == .u16x2 || f.t == .s16x2) then [satPackedFeature f.t] else [])

/-- The sum of two signed numbers of `w` bits, limited to the range of the type (`.sat`). -/
def satAdd {w : Nat} (x y : BitVec w) : BitVec w :=
  let lo : Int := -(2 ^ (w - 1))
  let hi : Int := 2 ^ (w - 1) - 1
  BitVec.ofInt w (max lo (min hi (x.toInt + y.toInt)))

/-- The sum of two unsigned numbers of `w` bits, limited to the largest (`.sat`). -/
def satAddU {w : Nat} (x y : BitVec w) : BitVec w :=
  BitVec.ofNat w (min (2 ^ w - 1) (x.toNat + y.toNat))

/-- The sum of two numbers of `w` bits: cut to `w` bits, or with `.sat` limited to the range
of `w` bits, signed or unsigned. -/
def sum (signed sat : Bool) {w : Nat} (x y : BitVec w) : BitVec w :=
  if sat then (if signed then satAdd x y else satAddU x y) else x + y

/-- The result of the form for two operands: the sum, cut to the width of the type, or
with `.sat` limited to its range, signed or unsigned as the type is; for a packed type the
sum of each pair of elements, with no carry from one element into the next. -/
def value (f : Form) (x y : BitVec f.t.width) : BitVec f.t.width :=
  if f.t.isScalar then sum f.t.elem.isSignedInt f.sat x y
  else f.t.pack fun k => sum f.t.elem.isSignedInt f.sat (f.t.lane x k) (f.t.lane y k)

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
