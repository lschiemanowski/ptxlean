module

public import PTXLean.Instructions.Floats

/-!
# `cvt` (9.7.10.24, 6.5.1): the first two lines of the syntax

```
cvt{.irnd}{.ftz}{.sat}.dtype.atype         d, a;  // integer rounding
cvt{.frnd}{.ftz}{.sat}.dtype.atype         d, a;  // fp rounding

.irnd   = { .rni, .rzi, .rmi, .rpi };
.frnd   = { .rn,  .rz,  .rm,  .rp  };
.dtype = .atype = { .u8, .u16, .u32, .u64, .s8, .s16, .s32, .s64, .bf16, .f16, .f32, .f64 };
```

**Closes in part.** The lines of the syntax from the third on (`.f16x2`, `.bf16x2`, `.tf32`,
`.rs`, `.relu`, `.satfinite`, `.pzo`, the 8-, 6- and 4-bit formats, `.ue8m0x2`, `.s2f6x2`,
`.ue5m3x2`, `.scaled`) are left for a later unit (`docs/instructions.md`). A well-formed
instruction of those lines decodes as `unsupported`, with a reason that says so; one that is
not well formed as `invalid` (`laterWellFormed`, by the line it belongs to: `laterLines` has
one entry for each line, with its types, its rounding modifiers, the modifiers it requires and
allows, and its operands). The order of the modifiers and the types of the registers are not
checked there. `.f16.f32` and `.bf16.f32` with `.relu`, `.satfinite` or `.pzo` are of those
lines too.

| Form | | How it was checked |
|---|---|---|
| between two integer types: `cvt{.sat}.dtype.atype` (the pilot, `Form`, `convert`) | defined, unchanged | against an RTX 5090: `scripts/probes/cvt.py`; random programs |
| a floating-point number to an integer: `cvt.irnd{.ftz}{.sat}.int.float` (288 forms) | defined (`FloatForm`, `intResult`) | against an RTX 5090: `scripts/probes/cvt-float.py` runs every form against the section (below); random programs; recorded results in `Tests/Instructions/CvtToIntVectors.lean` |
| an integer to a floating-point number: `cvt.frnd{.ftz}{.sat}.float.int` (288 forms) | defined (`value`) | the same; `Tests/Instructions/CvtFromIntVectors.lean` |
| between floating-point types: a widening and the same type without a rounding modifier, a narrowing and between `.f16` and `.bf16` with `.frnd`, the same type with `.irnd` (118 forms) | defined (`value`) | the same; `Tests/Instructions/CvtFloatVectors.lean` |
| `cvt.rp.ftz{.sat}.f16.f32` with a positive subnormal source, `cvt.rm.ftz.f16.f32` with a negative one | **refused** at execution (`refused`, `unsupported`): the device does not flush the source and gives the smallest subnormal `.f16` number of that sign, where the section gives a zero (`docs/deviations.md`, D23). Every other source of these forms is defined | the probe: on all its sources the three forms give what the form without `.ftz` gives, which differs from the section on exactly the refused ones; kernel-checked examples on both sides in `Tests/Instructions/Cvt.lean` |
| sources: registers of the type, of the bit-size type of its size and wider (not with `.bf16`), components of a vector register, `.b128` registers, constants (`0f`, `0d`, decimal, and integers for an integer type) | defined | the probe (a `.b128` source in three forms); random programs |
| destinations: registers of the type, of the bit-size type and wider (not with `.bf16`), a component of a vector register without a guard; with `.sat` only from a floating-point to an integer type | defined | the probe, at each end of the range and with a NaN: a conversion from a floating-point to an integer type into a component is limited as the section says, with `.sat` (eight forms) and without (five), so D2 is about `.sat` between integer types and `.sat` to a floating-point type; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused**: the device writes the first component into the others where the guard does not hold (D1) | the probe, 23 forms |
| `.sat` to a floating-point type with a component as destination | **refused**: the device does not limit the result (D2) | the probe, four forms (`... to .y of a .v2` and the like, without a guard) |
| a `.b128` register as destination, from a floating-point type to a signed integer type of less than 64 bits | **refused** (`narrowSigned`): the result is extended by its sign only to 64 bits and by zeros from there (D3) | the probe, `cvt.rzi.s32.f32` and `cvt.rni.s16.f32` of -2.5 |
| a `.b128` register as destination otherwise: to `.s64`, to an unsigned type, to a floating-point type | defined: the result extended by its sign (`.s64`) or by zeros to 128 bits, as the section says (`Sem.write`) | the probe, ten forms (`... to a .b128 register`); random programs; a kernel-checked example |
| the modifiers that do not go with the types (`misfit`, below) | invalid | `ptxas`, on every pair of types and every class of modifiers (`scripts/probes/instructions.sh`, the sweep) |
| the modifiers in another order than the syntax's; `.sat` twice; `.pred` as a modifier; `g+4`, the name of a function, a `0f` constant for `.f64` as the source; `.bf16.f16` and `.f16.bf16` without `.frnd`; `.frnd` in `.f32.bf16` and `.f64.bf16` | invalid (`STRICTER`) | `ptxas` accepts them (`units/9.7.10.24.marks`) |
| where `ptxas` is narrower than the text: a wider register with `.bf16` on either side, `.sat` with `.bf16`, `.irnd` between `.f16` and `.bf16`, a special register as the source, `.ftz` with a 64-bit type and a `.b128` register, `cvt.{rz,rm,rp}.ftz.f32.f64` into a register of more than 32 bits | invalid | `ptxas` rejects them (`docs/deviations.md`, section 4) |
| a constant as the source of `.f16` or `.bf16` (`0f`, `0d`, decimal or integer) | invalid: the core reads no constant as `.f16` or `.bf16` (`Const.toBits?`) | `ptxas` rejects each (`cvt-f16-constant`, `cvt-f16-decimal-constant`, `cvt-f16-integer-constant`, `cvt-f16-double-constant`, `cvt-bf16-decimal-constant`) |
| the bit bucket as destination | invalid | `ptxas` rejects it |

**Which modifiers a pair of types takes** (`misfit`). From the Notes of the section, and
where `ptxas` is narrower than the text, from `ptxas`. `scripts/probes/cvt-classes.py`, which
the gate runs, asks `ptxas` and the decoder about each of the 144 pairs of types with each of
40 combinations of modifiers (none, each `.irnd`, each `.frnd`, `.rna`, each with and without
`.ftz` and `.sat`), 5,760 instructions, with registers of the types. The verdicts are
compared apart: what `ptxas` takes the decoder defines (none is refused by name), what it
rejects is invalid, on 5,746; on the other 14 the model is stricter on purpose
(`.f16`/`.bf16` without rounding, `.frnd` from `.bf16` to `.f32` and `.f64`). And for every
pair with a floating-point type the decoder defines exactly the forms the device probe runs:

* *to an integer from a floating-point type*: an integer rounding modifier is "required
  for float-to-integer conversions"; floating-point rounding is "illegal" there.
* *from an integer to a floating-point type*: "Floating-point rounding is required ... for
  integer-to-float conversions", and integer rounding "illegal in all other instances".
  The spec's own examples `cvt.f32.s32 f,i` and `cvt.s32.f64 j,r` have none, and `ptxas`
  rejects them ("Rounding modifier required"): the examples are wrong, and the model
  follows the Notes and `ptxas`.
* *between floating-point types*: floating-point rounding "is required for float-to-float
  conversions that result in loss of precision" and "illegal in all other instances": a
  narrowing needs one, a widening and the same type take none; between `.f16` and `.bf16`
  precision is lost either way (fraction bits one way, exponent bits the other), so one is
  required (`ptxas` takes them without: `STRICTER`). Integer rounding is for "same-size
  float-to-float conversions where the value is rounded to an integer": `ptxas` takes it
  between a type and itself and not between `.f16` and `.bf16`, and the model follows it.
  `ptxas` takes `.frnd` from `.bf16` to `.f32` and `.f64`, where nothing is lost; the model
  follows the Notes (`STRICTER`; the spec's example `cvt.f64.bf16.rp` has one).
* `.ftz` "can only be specified when either .dtype or .atype is .f32".
* `.sat`: to an integer type it is allowed and redundant ("clamped to the destination range
  by default"); to a floating-point type it "Applies to .f16, .f32, and .f64 types". With
  `.bf16` on either side `ptxas` rejects it, also from `.bf16` to an integer type, which
  the Integer Notes would allow; the model follows `ptxas`.
* `.rna` and `.rs` are of the later lines (`.tf32`, the packed types) and do not go with
  these types; neither do `.relu`, `.satfinite` and `.pzo` but with `.f16.f32` and
  `.bf16.f32` (later lines, `unsupported`).

The modifiers are taken in the order of the syntax (rounding, `.ftz`, `.sat`, the types),
as the project does for every instruction; `ptxas` takes any order, and the spec's own
examples `cvt.f64.bf16.rp`, `cvt.bf16.f16.rz` and `cvt.s8.bf16.rpi` have the rounding
modifier last. So does the pilot between two integer types now: `.sat` stands before the
types (`cvt.u8.u32.sat`, which `ptxas` takes, is invalid, `STRICTER`).

**What a conversion gives.** One exact function for each direction, on the core's values,
rounded once:

* *to an integer* (`intResult`, `toInteger`): the value rounded to an integer in the mode
  of `.irnd` (`IntRounding.round` of the core: `.rni` to nearest, a tie to even; `.rzi`
  toward zero; `.rmi` down; `.rpi` up), limited to the range of the destination type, an
  infinity the end of the range on its side, a zero 0. A NaN is "Zero if source is not .f64
  and destination is not .s64, .u64. Otherwise 1 << (BitWidth(dst) - 1)", for a signed and an
  unsigned type alike.
* *to a floating-point type* (`value`, `floatValue`): the value of the source (the integer,
  or what the encoding stands for) rounded once to the format in the mode of `.frnd`
  (`roundFtz` of `Floats.lean`, the core's `FloatFormat.round`: overflow to an infinity or
  the largest number as the mode says, subnormal results, ties), or rounded to an integer by
  `.irnd` and kept in the format, a zero with the sign of the source (`toIntegral`: "The
  result is an integral value, stored in floating-point format"; IEEE 754 roundToIntegral),
  or without a rounding modifier the value itself, which the format holds. An integer zero
  is `+0`; zeros and infinities keep their sign. A NaN result is any NaN the oracle picks:
  the section gives no encoding ("For cvt.f32.bf16, NaN input yields unspecified NaN" and
  nothing for the others). The device gives `0x7fff` or `0x7fffffff` from a source of 16
  or 32 bits, keeps the payload (made quiet) from and to `.f64`, and passes the bits of a
  `.bf16` NaN to `.f32` unchanged, a signalling one too (without `.ftz`); the probe prints
  them.
* `.ftz` "applies only to single precision (.f32) inputs and results": a subnormal `.f32`
  source is a zero of its sign (`sourceValue`), and an `.f32` result that is below the
  smallest normal number after rounding to 24 bits without a lower bound on the exponent is
  a zero of its sign, the rule of the other single-precision instructions (`roundFtz`). An
  `.f16` or `.bf16` result is not flushed, nor an `.f16` source; a subnormal `.bf16` number
  converted to `.f32` is a subnormal `.f32` result, which is.
* `.sat` to a floating-point type: "limits the result to the range [0.0, 1.0]. NaN results
  are flushed to positive zero" (`saturate`, which makes `-0` a `+0` too).
* A destination register wider than the type: "sign-extended to the destination register
  width for signed integers, and is zero-extended ... for unsigned, bit-size, and
  floating-point types"; a wider source register: its low bits. Both are the core's
  `Fit.wide` (`Sem.read`, `Sem.write`); with `.bf16` the registers fit exactly
  (`fitOf`).

**D23: `.ftz` with `.rm` and `.rp` to `.f16`.** In `cvt.rm.ftz.f16.f32`,
`cvt.rp.ftz.f16.f32` and `cvt.rp.ftz.sat.f16.f32` the device does not flush a subnormal
`.f32` source: on every source of the probe each gives what the form without `.ftz` gives.
That shows only where rounding takes the source away from zero: under `.rp` a positive
subnormal number gives `0x0001`, the smallest subnormal `.f16` number, where the section
gives `+0`, and under `.rm` a negative one gives `0x8001` for `-0`. Those sources are refused
at execution (`refused`, the probe's 23 positive or negative of its 46 subnormal sources per
form); every other source is defined. A negative subnormal number under `.rp` and a positive
one under `.rm` give a zero of the sign whether flushed or not; `.rn` and `.rz` do too, a
subnormal `.f32` number being far below half the smallest `.f16` number (`2^-25`); and in
`cvt.rm.ftz.sat.f16.f32` `.sat` makes the negative result `+0` either way. With `.ftz` in the
directed modes the other conversions from `.f32` flush as the section says, the probe's
cases of `cvt.rp.ftz.bf16.f32`, `cvt.rm.ftz.bf16.f32`, `cvt.ftz.f64.f32`,
`cvt.rpi.ftz.s32.f32` (1 unflushed, 0 flushed) and `cvt.rmi.ftz.s32.f32` among them, on the
same subnormal sources; and so does `.ftz` on an `.f32` result (`cvt.rnd.ftz.f32.f64`).

**The forms compiled kernels use** (`nvcc -ptx`, as the merger found in ten sample kernels):
`cvt.sat.f32.f32` (the library's `expf`: the same type with `.sat` and no rounding modifier,
which the Floating Point Notes allow, ".sat ... Applies to .f16, .f32, and .f64 types";
1.5 is 1, `-0`, a NaN and minus infinity are `+0`, infinity is 1), `cvt.rn.f32.u32` and
`cvt.rn.f32.s32` with `.b32` registers, `cvt.rn.f16.f32` from a `.b32` into a `.b16`
register and `cvt.f32.f16` from a `.b16` into a `.b32` register: all defined, and run on the
device in these spellings (the probe; `cvt.sat.f32.f32` among its densest forms).

The probe checked the reading of every rule on the device: every result of 491,865
conversions of the 694 forms but the refused sources of D23 is the section's (`scripts/probes/cvt-float.py`,
whose reference is written from the text with Python's exact fractions and shares no code
with the model), the NaN only asked to be a NaN. The reference shares one reading with the
model, where the section does not decide: when `.ftz` flushes an `.f32` result, after
rounding to 24 bits without a lower bound on the exponent (`roundFtz`). The device decides
it: `cvt.rn.ftz.f32.f64` of `0x380fffffe0000000` (`2^-126 - 2^-150`), which rounded in the
format is `0x00800000`, the smallest normal number, gives `+0` on the device, and so in the
four modes with either sign (the probe's cases of that source).

**What the device ran.** Every form of the table that is defined: `scripts/probes/cvt-float.py`
on the operands of its source type (zeros, infinities, quiet and signalling NaNs with
payloads, subnormal and extreme numbers, ties of every rounding to an integer and beside
them, each end of each integer range and beyond, `2^63` and `2^64` and their neighbours,
integers with more bits than each format holds, ties of every narrowing and beside them,
overflow and underflow of each narrowing, a double-rounding trap of `.f64` to `.f16` and
`.bf16`, pseudo-random bits), denser for `cvt.rn.f32.{s8,u8,s32,u32}`, `cvt.rzi.s32.f32`,
`cvt.rni.s32.f32`, `cvt.f32.f16`, `cvt.rn.f16.f32`, `cvt.f64.f32`, `cvt.rn.f32.f64`
(every operand of 8 and 16 bits, and tens of thousands at the boundaries), and operand
kinds on 637 cases; at `-O0`, the toolchain the model is of. A choice of 10,739 of these
results is recorded (`scripts/probes/cvt-float-vectors.py`), and the kernel of Lean checks
that the model has each. Random programs (`lake exe instrfuzz`, `genCvt`) have every
direction, each rounding modifier, `.ftz`, `.sat`, guards, `0f` and `0d` and integer
constants, components and bit-size registers; they compare the registers and memory at the
end of a program, and the harness answers a NaN as the device gives it (`cvtNaN`). Nothing
of the section was left to the spec alone but the versions and targets before `sm_120`.

**Versions and targets** (`Instructions/Features.lean`; `scripts/probes/gating.py` compared
them with `ptxas` on 18 versions and 9 targets). "Introduced in PTX ISA version 1.0", and
"cvt to or from .f64 requires sm_13 or higher", which the type `.f64` asks. `.bf16` as a
destination "introduced in PTX ISA version 7.0", requiring `sm_80`: `bf16FromF32Feature`
(`cvt.bf16.f32`); "cvt.f32.bf16 introduced in PTX ISA version 7.1", `sm_80`:
`f32FromBf16Feature`; "cvt.bf16.{u8/s8/u16/s16/u32/s32/u64/s64/f16/f64/bf16},
cvt.{u8/s8/u16/s16/u32/s32/u64/s64/f16/f64}.bf16 ... introduced in PTX ISA version 7.8",
`sm_90`: `bf16Feature`; ".ftz qualifier for cvt.f32.bf16 introduced in PTX ISA version 7.8",
`sm_90`: `ftzBf16Feature`. The rest names its types only. The notes on `sm_1x` and PTX 1.4
and earlier are below the floor of the model.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Cvt.lean`) and by the sweep
(`scripts/sweep.py`, `units/9.7.10.24.marks`).

## Between integer types (the pilot)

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
  not found. Between two integer types the form is not defined for any type (with a
  floating-point type, only for a signed type of less than 64 bits, above). A 128-bit
  register as source is.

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

/-! ### The lines from the third on: which instructions are well formed

The forms of these lines are left for a later unit and decode as `unsupported`. Only an
instruction that is well formed by one of the lines does (`laterLines`, one entry for each
line of the syntax, with the type lists it names written out): its two types are those of
the line, its rounding modifier one of the line's, it has the modifiers the line requires
(`.satfinite` with the 8-, 6- and 4-bit formats and `.s2f6x2`, `.scaled::n1::ue8m0` in two
lines of `.ue5m3x2`) and no other than those the line allows, and the operands the line
asks for: a register as destination, values as sources, a list of four in braces for the
types of four elements, a register as `rbits`, and a scale factor where the line has one
(only with `.scaled`, where it is optional). Not checked: the order of the modifiers, and
the types of the registers, which are for the unit of these lines to settle. -/

/-- A line of the syntax from the third on: destination and source types, rounding
modifiers, required and optional modifiers, the operands without a scale factor, whether a
scale factor is optional (1) or required (2), whether the second operand is a list of four,
and whether the last is `rbits`. -/
structure Line where
  dsts     : List String
  srcs     : List String
  rnds     : List String
  required : List String := []
  optional : List String := []
  base     : Nat
  scale    : Nat := 0
  list     : Bool := false
  rbits    : Bool := false

/-- The lines from the third on, as the syntax block gives them. -/
def laterLines : List Line :=
  let frnd2 := ["rn", "rz"]
  let x2 := ["e4m3x2", "e5m2x2", "e2m1x2", "e2m3x2", "e3m2x2"]
  let x4 := ["e4m3x4", "e5m2x4", "e2m1x4", "e2m3x4", "e3m2x4"]
  let h2 := ["f16x2", "bf16x2"]
  let n1 := "scaled::n1::ue8m0"
  let n2 := "scaled::n2::ue8m0"
  [ ⟨["f16", "bf16"], ["f32"], frnd2, [], ["relu", "satfinite", "pzo"], 2, 0, false, false⟩,
    ⟨h2, ["f32"], frnd2, [], ["relu", "satfinite", "pzo"], 3, 0, false, false⟩,
    ⟨h2, ["f32"], ["rs"], [], ["relu", "satfinite"], 4, 0, false, true⟩,
    ⟨["tf32"], ["f32"], ["rna"], [], ["satfinite"], 2, 0, false, false⟩,
    ⟨["tf32"], ["f32"], frnd2, [], ["satfinite", "relu", "pzo"], 2, 0, false, false⟩,
    ⟨x2, ["f32"], frnd2, ["satfinite"], ["relu", "pzo", n1], 3, 1, false, false⟩,
    ⟨x2, h2, frnd2, ["satfinite"], ["relu", "pzo", n1], 2, 1, false, false⟩,
    ⟨["f16x2"], x2, ["rn"], [], ["relu"], 2, 0, false, false⟩,
    ⟨["bf16x2"], x2, ["rn"], [], ["relu", "satfinite", n2], 2, 1, false, false⟩,
    ⟨x4, ["f32"], ["rs"], ["satfinite"], ["relu"], 3, 0, true, true⟩,
    ⟨["ue8m0x2"], ["f32"], ["rz", "rp"], [], ["satfinite"], 3, 0, false, false⟩,
    ⟨["ue8m0x2"], ["bf16x2"], ["rz", "rp"], [], ["satfinite"], 2, 0, false, false⟩,
    ⟨["bf16x2"], ["ue8m0x2"], ["rn"], [], [], 2, 0, false, false⟩,
    ⟨["s2f6x2"], ["f32"], frnd2, ["satfinite"], ["relu", n2], 3, 1, false, false⟩,
    ⟨["s2f6x2"], ["bf16x2"], frnd2, ["satfinite"], ["relu", n2], 2, 1, false, false⟩,
    ⟨["bf16x2"], ["s2f6x2"], ["rn"], [], ["satfinite", "relu", n2], 2, 1, false, false⟩,
    ⟨["ue5m3x2"], ["f32"], ["rn", "rz", "rp"], [], ["satfinite"], 3, 0, false, false⟩,
    ⟨["ue5m3x2"], ["f32"], frnd2, [n1], ["satfinite"], 3, 2, false, false⟩,
    ⟨["ue5m3x2"], h2, ["rn", "rz", "rp"], [], ["satfinite"], 2, 0, false, false⟩,
    ⟨["ue5m3x2"], h2, frnd2, [n1], ["satfinite"], 2, 2, false, false⟩,
    ⟨["f16x2"], ["ue5m3x2"], ["rn"], [], [], 2, 0, false, false⟩,
    ⟨["bf16x2"], ["ue5m3x2"], ["rn"], [], ["satfinite", n2], 2, 1, false, false⟩ ]

/-- The operands are those of the line: a register as destination, values as sources, a list
of four in braces as the second where the line has one, a register as `rbits`. -/
def Line.operandsFit (l : Line) (ops : List LOperand) : Bool :=
  match ops with
  | .atom d :: rest =>
    isRegister d && (rest.zipIdx.all fun (o, k) =>
      match o with
      | .atom a    =>
        !(l.list && k == 0) && (if l.rbits && k + 2 == ops.length then isRegister a else isValue a)
      | .braces as => l.list && k == 0 && as.length == 4 && as.all isValue
      | _          => false)
  | _ => false

/-- The instruction, with the types `dn` and `an`, is well formed by the line. -/
def Line.takes (l : Line) (i : LInstr) (dn an : String) : Bool :=
  let mods := i.mods.filter fun m => m != dn && m != an
  let rnds := mods.filter (l.rnds.contains ·)
  let flags := mods.filter (!l.rnds.contains ·)
  let scaled := flags.any fun m => m == "scaled::n1::ue8m0" || m == "scaled::n2::ue8m0"
  let n := i.operands.length
  l.dsts.contains dn && l.srcs.contains an && rnds.length == 1 &&
    l.required.all (flags.contains ·) &&
    flags.all (fun m => l.required.contains m || l.optional.contains m) &&
    (if l.scale == 2 then n == l.base + 1
     else if l.scale == 1 then n == l.base || (scaled && n == l.base + 1)
     else n == l.base) &&
    l.operandsFit i.operands

/-- The instruction is well formed by one of the lines from the third on. -/
def laterWellFormed (i : LInstr) (dn an : String) : Bool :=
  laterLines.any fun l => l.takes i dn an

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
        if laterWellFormed i dn an then
          unsupported "cvt: the packed forms, left for a later unit (the lines of 9.7.10.24 from the third on)"
        else invalid "cvt: not a well-formed instruction of the lines with the packed types"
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
        else if laterWellFormed i dn an then
          unsupported "cvt: .tf32, left for a later unit (the lines of 9.7.10.24 from the third on)"
        else invalid "cvt: not a well-formed instruction of the lines with .tf32"
      else
        match DataType.ofName? dn, DataType.ofName? an, i.operands.mapM atom? with
        | some d, some a, some [dst, src] =>
          if !(ints.contains d && ints.contains a) then
            invalid "cvt: a type the instruction does not have"
          else if rounded then invalid "cvt: rounding between two integer types"
          else if i.mods.any (fun m => modifiers.contains m && m != "sat") then
            invalid "cvt: a floating-point modifier between two integer types"
          else if sat && i.mods.head? != some "sat" then
            invalid "cvt: the modifiers are not in the order of the syntax: .sat, then the types"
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


/-! ## With a floating-point type

The first two lines of the syntax with `.bf16`, `.f16`, `.f32` or `.f64` among the types:
a floating-point number to an integer, an integer to a floating-point number, and between
two floating-point types. -/

/-- The floating-point types of the first two lines. -/
def floatTypes : List DataType := [.bf16, .f16, .f32, .f64]

/-- The types of the first two lines, by name. -/
def scalarNames : List String :=
  ["u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64", "bf16", "f16", "f32", "f64"]

def intRoundings : List (String × IntRounding) :=
  [("rni", .rni), ("rzi", .rzi), ("rmi", .rmi), ("rpi", .rpi)]

def floatRoundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The rounding modifier of a conversion: none, one of `.irnd` or one of `.frnd`. -/
inductive Rounding where
  | none
  | int (m : IntRounding)
  | float (m : RoundingMode)
deriving DecidableEq, Repr

/-- `cvt{.rnd}{.ftz}{.sat}.d.a dst, src` with a floating-point type among `d` and `a`. -/
structure FloatForm where
  d   : DataType
  a   : DataType
  rnd : Rounding
  ftz : Bool
  sat : Bool
  dst : LAtom
  src : LAtom
deriving DecidableEq, Repr

/-- How the registers may relate to the types: wider (9.4.1), except where `.bf16` is one of
the types. Then neither register may be wider: the Notes say so of the operand of `.bf16`,
and `ptxas` of the other one too. -/
def fitOf (d a : DataType) : Fit := if d == .bf16 || a == .bf16 then .exact else .wide

def FloatForm.fit (f : FloatForm) : Fit := fitOf f.d f.a

/-- The operands of the form can be read and written with its types. -/
def FloatForm.typed (f : FloatForm) : Bool :=
  Sem.canWrite f.d f.dst f.fit && Sem.canRead f.a f.src f.fit

/-- The forms of the third syntax line on that have the types of the first two: `.f16` and
`.bf16` from `.f32` with `.relu`, `.satfinite` or `.pzo`. -/
def laterPairs : List (DataType × DataType) := [(.f16, .f32), (.bf16, .f32)]

/-- The modifiers of the lines from the third on. -/
def laterModifiers : List String := ["relu", "satfinite", "pzo"]

/-- The place of a modifier in the syntax `cvt{.irnd|.frnd}{.ftz}{.sat}.dtype.atype`. -/
def rank (m : String) : Nat :=
  if (intRoundings.lookup m).isSome || (floatRoundings.lookup m).isSome then 0
  else if m == "ftz" then 1 else if m == "sat" then 2 else 3

/-- The modifiers are in the order of the syntax: the rounding modifier, `.ftz`, `.sat`, and
then the two types. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- The instruction is one of the first two lines with a floating-point type: it names two
of the types of those lines, one of them floating point, and no packed type or `.tf32`. -/
def claimsFloat (i : LInstr) : Bool :=
  let ts := i.mods.filter (scalarNames.contains ·)
  ts.length == 2 && ts.any (fun t => ["bf16", "f16", "f32", "f64"].contains t) &&
    !i.mods.any (fun m => packed.contains m || m == "tf32")

/-- Why the rounding modifier, `.ftz` and `.sat` do not go with the types, if they do not.
The rules of the Integer and Floating Point Notes, and where `ptxas` is narrower than the
text, `ptxas` (the header says which). -/
def misfit (d a : DataType) (rnd : Rounding) (ftz sat : Bool) : Option String :=
  let dInt := ints.contains d
  let aInt := ints.contains a
  let isInt : Rounding → Bool := fun | .int _ => true | _ => false
  let isFloat : Rounding → Bool := fun | .float _ => true | _ => false
  if ftz && d != .f32 && a != .f32 then some "cvt: .ftz where neither type is .f32"
  else if sat && (d == .bf16 || a == .bf16) then some "cvt: .sat with .bf16"
  else if dInt then
    if !isInt rnd then some "cvt: to an integer an integer rounding modifier is required"
    else none
  else if aInt then
    if !isFloat rnd then some "cvt: from an integer a floating-point rounding modifier is required"
    else none
  else if d == a then
    if isFloat rnd then some "cvt: floating-point rounding where nothing is lost"
    else none
  else if d.width == a.width then
    if !isFloat rnd then
      some "cvt: between .f16 and .bf16 a floating-point rounding modifier is required"
    else none
  else if d.width < a.width then
    if !isFloat rnd then some "cvt: a narrowing requires a floating-point rounding modifier"
    else none
  else if rnd != .none then some "cvt: rounding in a widening, where nothing is lost"
  else none

/-- The forms in which the device does not flush a subnormal `.f32` source with `.ftz`, in a
way that shows (`docs/deviations.md`, D23): `cvt.rm.ftz.f16.f32`, `cvt.rp.ftz.f16.f32` and
`cvt.rp.ftz.sat.f16.f32`. The device gives what the form without `.ftz` gives. With `.rn`
and `.rz` a subnormal `.f32` number, far below the smallest `.f16` number, becomes a zero of
its sign either way; so does a negative one under `.rp` and a positive one under `.rm`; and
under `.rm` with `.sat` a negative result is `+0` either way. -/
def unflushed (d a : DataType) (rnd : Rounding) (ftz sat : Bool) : Bool :=
  d == .f16 && a == .f32 && ftz &&
    (rnd == .float .rp || (rnd == .float .rm && !sat))

/-- A signed integer type of less than 64 bits: a result of it in a `.b128` register is
extended by its sign to 64 bits only (`docs/deviations.md`, D3). -/
def narrowSigned (d : DataType) : Bool := ints.contains d && d.elem.isSignedInt && d.width < 64

/-- The width of the register an operand is, or of the elements of the vector register a
component is of; 0 for another operand. -/
def regWidth : LAtom → Nat
  | .reg r _ => r.type.base.width
  | _        => 0

/-- Where `ptxas` fails on a form with `.ftz` from a floating-point type, with registers of
these widths ("Arguments mismatch for instruction 'mov'"): a `.b128` register as either
operand where one of the types has 64 bits, and `cvt.{rz,rm,rp}.ftz{.sat}.f32.f64` with a
destination register wider than 32 bits (`.rn` it takes). The text allows wider registers;
the model follows `ptxas` (`docs/deviations.md`, section 4). -/
def assemblerFails (d a : DataType) (rnd : Rounding) (ftz : Bool) (dstWidth srcWidth : Nat) :
    Bool :=
  ftz && floatTypes.contains a &&
    (((d.width == 64 || a.width == 64) && (dstWidth == 128 || srcWidth == 128)) ||
     (d == .f32 && a == .f64 && rnd != .float .rn && dstWidth > 32))

/-- Which form an instruction with a floating-point type is, if it is one that is defined.
Everything that makes it invalid is tested before what makes it not defined. -/
def parseFloat (i : LInstr) : Except DecodeError FloatForm :=
  let known (m : String) : Bool :=
    scalarNames.contains m || (intRoundings.lookup m).isSome ||
      (floatRoundings.lookup m).isSome || ["ftz", "sat"].contains m ||
      laterModifiers.contains m
  let rnds := i.mods.filter fun m => (intRoundings.lookup m).isSome ||
    (floatRoundings.lookup m).isSome
  let others := i.mods.filter (!scalarNames.contains ·)
  if others.length != others.eraseDups.length then invalid "cvt: a modifier twice"
  else if i.mods.any (fun m => m == "rna" || m == "rs") then
    invalid "cvt: .rna and .rs are for .tf32 and the packed types"
  else if !i.mods.all known then invalid "cvt: a modifier the instruction does not have"
  else
    match (i.mods.filter (scalarNames.contains ·)).map DataType.ofName? with
    | [some d, some a] =>
      if i.mods.any (laterModifiers.contains ·) then
        if laterPairs.contains (d, a) && laterWellFormed i (d.name?.getD "") (a.name?.getD "") then
          unsupported "cvt: .relu, .satfinite and .pzo, left for a later unit (the lines of 9.7.10.24 from the third on)"
        else if laterPairs.contains (d, a) then
          invalid "cvt: not a well-formed instruction of the lines with .relu, .satfinite or .pzo"
        else invalid "cvt: .relu, .satfinite and .pzo go with .f16 and .bf16 from .f32"
      else if rnds.length > 1 then invalid "cvt: more than one rounding modifier"
      else if !inOrder i.mods then
        invalid "cvt: the modifiers are not in the order of the syntax: the rounding modifier, .ftz, .sat, the types"
      else
        let rnd : Rounding :=
          match rnds with
          | [m] =>
            match intRoundings.lookup m, floatRoundings.lookup m with
            | some r, _ => .int r
            | _, some r => .float r
            | _, _ => .none
          | _ => .none
        let ftz := i.mods.contains "ftz"
        let sat := i.mods.contains "sat"
        match misfit d a rnd ftz sat with
        | some why => invalid why
        | none =>
          match i.operands.mapM atom? with
          | some [dst, src] =>
            if !(isRegister dst && Sem.canWrite d dst (fitOf d a) && isValue src &&
                Sem.canRead a src (fitOf d a)) then
              invalid "cvt: an operand does not fit the type"
            else if assemblerFails d a rnd ftz (regWidth dst) (regWidth src) then
              invalid "cvt.ftz: ptxas fails on these registers (\"Arguments mismatch for instruction 'mov'\")"
            else if is128 dst && narrowSigned d then
              unsupported "cvt: a signed result of less than 64 bits into a 128-bit register"
            else if i.guarded && !Sem.guardSafe dst then
              unsupported "cvt: a guarded write to a component of a vector register"
            else if sat && !ints.contains d && !Sem.guardSafe dst then
              unsupported "cvt.sat: a component of a vector register as destination"
            else .ok ⟨d, a, rnd, ftz, sat, dst, src⟩
          | _ => invalid "cvt: two operands, a register and a value, are expected"
    | _ => invalid "cvt: two types are expected"

def decodeFloat (i : LInstr) : Except DecodeError FloatForm :=
  (parseFloat i).bind (checked FloatForm.typed)

/-- The feature of `cvt` to `.bf16` from `.f32`: "`{.f16x2, .bf16, .bf16x2, .tf32}`
destination formats introduced in PTX ISA version 7.0", "require `sm_80` or higher". -/
def bf16FromF32Feature : Feature := ⟨"cvt.bf16.f32"⟩

/-- The feature of `cvt.f32.bf16`: "introduced in PTX ISA version 7.1", "requires `sm_80` or
higher". -/
def f32FromBf16Feature : Feature := ⟨"cvt.f32.bf16"⟩

/-- The feature of the other conversions with `.bf16`:
"`cvt.bf16.{u8/s8/u16/s16/u32/s32/u64/s64/f16/f64/bf16}`,
`cvt.{u8/s8/u16/s16/u32/s32/u64/s64/f16/f64}.bf16` ... introduced in PTX ISA version 7.8",
"require `sm_90` or higher". -/
def bf16Feature : Feature := ⟨"cvt with .bf16 and a type other than .f32"⟩

/-- The feature of `cvt.ftz.f32.bf16`: "`.ftz` qualifier for `cvt.f32.bf16` introduced in PTX
ISA version 7.8", "requires `sm_90` or higher". -/
def ftzBf16Feature : Feature := ⟨"cvt.ftz.f32.bf16"⟩

/-- What a form needs to be available: its types, and what the notes say of `.bf16`. -/
def featuresFloat (f : FloatForm) : List Feature :=
  f.d.feature?.toList ++ f.a.feature?.toList ++
    (if f.d == .bf16 && f.a == .f32 then [bf16FromF32Feature]
     else if f.d == .f32 && f.a == .bf16 then
       [f32FromBf16Feature] ++ (if f.ftz then [ftzBf16Feature] else [])
     else if f.d == .bf16 || f.a == .bf16 then [bf16Feature]
     else [])

/-- The value of the source: the integer it is, or what its encoding stands for. With `.ftz`
a subnormal `.f32` source is a zero of its sign. -/
def sourceValue (a : DataType) (ftz : Bool) (x : BitVec a.width) : FVal :=
  match formatOf a with
  | some fmt => if ftz && a == .f32 then flush fmt (fmt.decode x) else fmt.decode x
  | none     => FVal.ofRat (number a x)

/-- **A floating-point value to an integer type.** Rounded to an integer in the mode of
`.irnd` and "clamped to the destination range by default"; an infinity is the end of the
range on its side. A NaN is 0, or `1 << (BitWidth(dst) - 1)` where `wideNaN` (the source is
`.f64` or the destination `.s64` or `.u64`). -/
def toInteger (d : DataType) (wideNaN : Bool) (m : IntRounding) (v : FVal) : BitVec d.width :=
  let lo : Int := if d.elem.isSignedInt then -(2 ^ (d.width - 1)) else 0
  let hi : Int := if d.elem.isSignedInt then 2 ^ (d.width - 1) - 1 else 2 ^ d.width - 1
  match v with
  | .nan      => if wideNaN then BitVec.ofNat _ (2 ^ (d.width - 1)) else 0
  | .inf neg  => BitVec.ofInt _ (if neg then lo else hi)
  | .zero _   => 0
  | .finite q => BitVec.ofInt _ (max lo (min hi (m.round q)))

/-- A value rounded to an integer, in the format it came in: a zero keeps the sign of the
value, and an infinity, a zero and a NaN are themselves. -/
def toIntegral (m : IntRounding) : FVal → FVal
  | .finite q => FVal.ofRat (m.round q) (decide (q < 0))
  | v         => v

/-- **The value of a conversion to a floating-point type** `d`, of the value `v` of the
source: rounded once in the mode of `.frnd` (`.ftz` on an `.f32` result after rounding, as
in `roundFtz`), rounded to an integer with `.irnd`, or itself without a rounding modifier;
then `.ftz` on an `.f32` result and `.sat`. -/
def floatValue (fmt : FloatFormat) (d : DataType) (rnd : Rounding) (ftz sat : Bool) (v : FVal) :
    FVal :=
  let ftz32 := ftz && d == .f32
  let r := match rnd with
    | .float m => roundFtz fmt m ftz32 v
    | .int m   => toIntegral m v
    | .none    => v
  let r := if ftz32 then flush fmt r else r
  if sat then saturate r else r

/-- The value of the result of a form with a floating-point destination, for the bits of its
source; a NaN stands for whichever NaN the oracle chooses. -/
def value (f : FloatForm) (x : BitVec f.a.width) : FVal :=
  match formatOf f.d with
  | some fmt => floatValue fmt f.d f.rnd f.ftz f.sat (sourceValue f.a f.ftz x)
  | none     => .nan

/-- The bits of the result of a form with an integer destination, for the bits of its
source. -/
def intResult (f : FloatForm) (x : BitVec f.a.width) : BitVec f.d.width :=
  let m := match f.rnd with
    | .int m => m
    | _      => .rzi
  toInteger f.d (f.a == .f64 || f.d.width == 64) m (sourceValue f.a f.ftz x)

/-- Write a floating-point result to the destination, with the registers the form allows:
its encoding, or for a NaN an encoding the oracle chooses among the NaNs of the type. -/
def writeValue (f : FloatForm) (v : FVal) : Prog Eff Unit :=
  match v, formatOf f.d with
  | .nan, some _ =>
    (Sem.choose (.bits f.d.width) fun bits => isNaNBits f.d bits = true).bind fun bits =>
      Sem.write f.d f.dst bits f.fit
  | v, some fmt =>
    match fmt.encode? v with
    | some n => Sem.write f.d f.dst (BitVec.ofNat _ n) f.fit
    | none   => Sem.unsupported "a floating-point result the format cannot hold"
  | _, none => Sem.unsupported "a type that is not a floating-point format"

/-- The source is one on which the device does not do what the section says (D23): in
`cvt.rp.ftz{.sat}.f16.f32` a positive subnormal number, which the device rounds up to the
smallest subnormal `.f16` number instead of flushing it to `+0`, and in `cvt.rm.ftz.f16.f32`
a negative one, which it rounds down to the negative one instead of `-0`. Every other
source of these forms is defined, as the section says. -/
def refused (f : FloatForm) (x : BitVec f.a.width) : Bool :=
  unflushed f.d f.a f.rnd f.ftz f.sat &&
    match formatOf f.a with
    | some fmt =>
      let v := fmt.decode x
      isTiny fmt v && (if f.rnd == .float .rp then !v.isNeg else v.isNeg)
    | none => false

/-- Write the result for the bits of the source; a source the device converts otherwise
than the section says (`refused`) is not defined. -/
def resultFloat (f : FloatForm) (x : BitVec f.a.width) : Prog Eff Unit :=
  if refused f x then
    Sem.unsupported "cvt.{rm,rp}.ftz.f16.f32: the device does not flush this subnormal source"
  else if ints.contains f.d then Sem.write f.d f.dst (intResult f x) f.fit
  else writeValue f (value f x)

def execFloat (f : FloatForm) : Prog Eff Control :=
  (Sem.read f.a f.src f.fit).bind fun x => (resultFloat f x).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decodeFloat {i : LInstr} {f : FloatForm} (h : decodeFloat i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h


/-! ### What executing a form with a floating-point type does

To an integer type the destination is set to `intResult`; to a floating-point type to the
encoding of `value`, or for a NaN to the answer of the oracle, if it is a NaN; each for a
source that is not `refused` (D23). On a refused source the program stops as
`unsupported` (the examples in `Tests/Instructions/Cvt.lean` show both sides). -/

section FloatLaws

variable {d : Decls} {id : ThreadId}

/-- **A conversion to an integer type.** If the source reads as `x` and the destination can
be written, the program has one behaviour: the destination is set to `intResult f x`,
nothing else changes, and control goes on. -/
theorem behaves_execFloat_int {s : Exec} (f : FloatForm) {x : BitVec f.a.width}
    (hi : ints.contains f.d = true) (hr : refused f x = false)
    (ha : Interp.Reads d id f.a f.src s x f.fit) (hw : Interp.Writes d id f.d f.dst s f.fit) :
    Interp.Behaves d id (execFloat f) s
      (.ok (.next, Interp.setDest id f.d f.dst (intResult f x) s)) := by
  unfold execFloat
  rw [ha.behaves_bind]
  unfold resultFloat
  simp only [hr, hi, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **A conversion to a floating-point type, with a result that is not a NaN.** If the
source reads as `x`, the destination can be written, and the value has the encoding `n`, the
destination is set to `n`, and control goes on. -/
theorem behaves_execFloat_value {s : Exec} (f : FloatForm) {fmt : FloatFormat}
    {x : BitVec f.a.width} {n : Nat} (hi : ints.contains f.d = false)
    (hr : refused f x = false)
    (hf : formatOf f.d = some fmt) (ha : Interp.Reads d id f.a f.src s x f.fit)
    (hw : Interp.Writes d id f.d f.dst s f.fit) (hv : value f x ≠ .nan)
    (hn : fmt.encode? (value f x) = some n) :
    Interp.Behaves d id (execFloat f) s
      (.ok (.next, Interp.setDest id f.d f.dst (BitVec.ofNat _ n) s)) := by
  unfold execFloat
  rw [ha.behaves_bind]
  unfold resultFloat
  simp only [hr, hi, Bool.false_eq_true, ↓reduceIte]
  have : writeValue f (value f x) = Sem.write f.d f.dst (BitVec.ofNat _ n) f.fit := by
    unfold writeValue
    cases hval : value f x <;> simp_all
  rw [this, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **A conversion to a floating-point type with a NaN as result.** The oracle is asked for
the bits; if its answer is a NaN of the type, the destination is set to it, the answer is
used up, and control goes on. -/
theorem behaves_execFloat_nan {s s' : Exec} (f : FloatForm) {fmt : FloatFormat}
    {x : BitVec f.a.width} {bits : BitVec f.d.width} (hi : ints.contains f.d = false)
    (hr : refused f x = false) (hf : formatOf f.d = some fmt) (ha : Interp.Reads d id f.a f.src s x f.fit)
    (hw : Interp.Writes d id f.d f.dst s f.fit) (hv : value f x = .nan)
    (hask : Interp.ask (.bits f.d.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.d bits = true) :
    Interp.Behaves d id (execFloat f) s (.ok (.next, Interp.setDest id f.d f.dst bits s')) := by
  unfold execFloat
  rw [ha.behaves_bind]
  unfold resultFloat
  simp only [hr, hi, Bool.false_eq_true, ↓reduceIte]
  rw [hv]
  simp only [writeValue, hf]
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask hnan,
    (hw.of_ask hask).behaves_bind bits _ _]
  exact Interp.behaves_pure _ _

end FloatLaws

end Cvt

end Instructions

end PTX
