module

public import PTXLean.Instructions.MinMaxFloat

/-!
# `min`, floating point (9.7.3.11)

```
min{.ftz}{.NaN}{.xorsign.abs}.f32  d, a, b;
min{.ftz}{.NaN}{.abs}.f32          d, a, b, c;
min.f64                            d, a, b;
```

"Store the minimum of a, b and optionally c in d." Everything but this header is in
`Instructions/MinMaxFloat.lean`, written for `min` and `max` together with the direction of
the comparison as a parameter (with `max`, `Instructions/MaxFloat.lean`): this file names
`MinMax.Dir.min`. The shared file needed nothing for `min` that `max` did not: its
direction `.min` was there (`MinMaxFloat.firstF`, the features of each direction), and is
used here for the first time.

| Form | | How it was checked |
|---|---|---|
| `min{.ftz}{.NaN}{.xorsign.abs}.f32 d, a, b`: eight forms | defined | against an RTX 5090: each form on every pair of 22 values (`scripts/probes/min-float.py`), the results recorded in `Tests/Instructions/MinFloatVectors.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `min{.ftz}{.NaN}{.abs}.f32 d, a, b, c`: eight forms (PTX 8.8, `sm_100`) | defined | the same: every triple of 12 values, and each of the 22 values in each place against four pairs; the RTX 5090 is `sm_120` |
| `min.f64 d, a, b` | defined | the same, on every pair of 22 double-precision values |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants (`0f`, `0d`, decimal; for `.f64` `0d` and decimal) | defined | the probe, for six forms (decimal constants there only); random programs (`0f` and `0d` constants) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4 .f32` register, also with a NaN result; random programs |
| a guard, with a register as destination, also the first source (the section's `@p min.ftz.f32 z,z,x;`) | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for eight forms, each component starting with a value of its own |
| `.abs` without `.xorsign` with two sources, `.xorsign` without `.abs`, `.xorsign` with three sources, a modifier with `.f64`, three sources with `.f64`, `.ftz`, `.xorsign` or `.abs` twice, a rounding modifier, `.sat`, `.relu`, an integer constant, the bit bucket as destination | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type; `.NaN` twice; `.pred` as a modifier; a single-precision constant (`0f`) for `.f64`; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not (`units/9.7.3.11.marks`). The device reads such a constant in `min.f64` as its 32 bits extended with zeros (the probe) |
| a special register as a source | invalid | special registers are read by `mov` or `cvt` (chapter 10); `ptxas` rejects it |

**The section of `min`, read for itself.** Its text is that of `max` (9.7.3.12) with
"minimum" for "maximum", `min_num` and `min_nan` for `max_num` and `max_nan`, and the
comparison turned round; it differs from it in wording only: "If .NaN modifier is
specified, then the result ..."; the magnitude is "the minimum of absolute values of both
input arguments" (also with three sources, where the block takes `|c|` as well, and the
block is followed); "the XOR of the sign bits of both inputs a and b"; the last condition of
the block has the `&&` that the block of `max` lacks (`!isPresent(c) && !isNaN(d)`); and the
first example is `@p min.ftz.f32 z,z,x;`, with a guard and the destination as a source,
where `max` has `max.ftz.f32 f0,f1,f2;`. None of these changes a result.

**The value** (`MinMaxFloat.valueOf .min`) is the semantics block. Each source is flushed with
`.ftz` and made non-negative with `.abs`; then `min_num` of the first two, and for three
sources of that and the third (`MinMaxFloat.two`): of two NaNs a NaN, of a NaN and a number
the number, of two numbers the lesser, where "-0.0 < +0.0 here" (the block). The Notes say
the same order: "If values of both inputs are 0.0, then +0.0 > -0.0". So `min` of `+0` and
`-0`, in either order, is `-0` (`MinMaxFloat.firstF .min`); the spec fixes it, and the device
gives it. With `.NaN`, `min_nan`: a NaN where any source is one. With `.xorsign`, two sources
and a result that is not a NaN, the result gets the exclusive or of the sign bits of `a` and
`b` as its sign, read from the encodings before `.abs` and `.ftz`, also of a NaN source ("If
the result of min is NaN then the .xorsign and .abs modifiers will be ignored"). So
`min.xorsign.abs` of `-3` and `2` is `-2`: the lesser magnitude with the sign of the product.
A NaN result is a NaN exactly where the section says (`MinMaxFloat.valueOf_isNaN`): with
`.NaN` where some source is a NaN, without where every one is. A signalling NaN counts as a
NaN as a quiet one does: the number beside it is the result.

**Which NaN.** With `.NaN` "the result is canonical NaN if any of the inputs is NaN". The spec
gives no encoding of a single-precision canonical NaN, and "Single-precision instructions
return an unspecified NaN" (9.7.3); so a NaN result, with `.NaN` or without (where the block
says only "NaN"), is a NaN the oracle chooses, asked anew at each instruction, as for `max`
(`MinMaxFloat.lean` says why). The model admits more than one fixed NaN; a statement proved
of it holds whatever the NaN is.

What the device gives is an observation, not the model. On the RTX 5090, with the module
assembled by `ptxas -O0`: with `.NaN` always `0x7fffffff`; without `.NaN`, `0x7fffffff` in
single precision, and in double precision the second source made quiet, in each of the 65
cases of the probe where both sources of `min.f64` are NaNs (the 64 pairs of NaNs of its grid
and its one case with a NaN result to a component).

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a source below the
smallest normal number is a zero of its sign before it is compared. So `min.ftz` of the
negative subnormal number `0x80000001` and `+0` is `-0`, where `min` without `.ftz` gives the
number; and `min.ftz` of `0x00400000` and `0x80000001` (the section's `@p min.ftz.f32 z,z,x;`
on two subnormal numbers) is `-0`, where `min` gives `0x80000001`. The result is one of the
flushed sources, and has nothing left to flush. Without `.ftz` subnormal numbers are
compared as they are: "By default, subnormal numbers are supported" (`sm_20` and later; the
`sm_1x` rule is below the floor of the model's semantics).

**What the probe ran.** `scripts/probes/min-float.py` is the probe of `max`
(`scripts/probes/max-float.py`) with the opcode `min`, and compares the device with the section
as read in Python, not with the model. Its 20,023 cases: for each of the eight forms with two
sources, every pair of the 22 values both zeros, the smallest and the largest subnormal
number, the smallest normal number, 1, the largest number and infinity, each of either
sign, and quiet and signalling NaNs of either sign with payloads (`0x7fc00000`,
`0x7fd23456`, `0x7f800001`, `0x7f8abcde`, and each with the sign bit set); for `.f64` the
same values of double precision; for each of the eight forms with three sources, every
triple of 12 of them (both zeros, two subnormal numbers, 1, -1, the largest number, the
smallest normal number, both infinities, a quiet and a negative signalling NaN), and each of
the 22 values in each place against the pairs `(+0, -0)`, `(1, -1)`, two NaNs, and a NaN and
the smallest subnormal number. For six forms (`min.f32`, `min.ftz.NaN.xorsign.abs.f32`,
`min.NaN.f32`, the three-source `min.ftz.abs.f32` and `min.NaN.f32`, and `min.f64`): constants
as each source and as all (`0f`, `0d` and decimal), registers of the bit-size type,
components of vector registers as sources, guards that hold and that do not, the destination
as a source (also under a guard), one register twice, and components as destination without
a guard and under one, also with a NaN result. Then the four examples of the section; the
first of them, `@p min.ftz.f32 z,z,x;`, on six pairs of sources with no guard, a guard that
holds and one that does not; and `min.ftz.f32` and `min.ftz.NaN.f32` to `.x` and `.y` of a
`.v2` register and to `.z` and `.w` of a `.v4` register (not its `.x` and `.y`), under a guard
that holds and one that does not. Where the
destination is a component, it starts with `0x0d0c0b0a` and each other component with a
value of its own (`.x` `0x11111111`, `.y` `0x22222222`, `.z` `0x33333333`, `.w`
`0x44444444`); so D1 shows which component the device copies: the first. Five more cases
run a single-precision constant in `min.f64` (`STRICTER`, above). The device gives what the
section says for every case but the 22 of D1.

Before it runs, the probe checks that for every form, with its number of sources, its cases
have results that the same form of `max` would not give, and that the form with each of
its modifiers left out or put in would not give; a NaN and another NaN count as the same
result there, since the definition leaves both to the oracle.

**With the optimizer on** (`min-float.py -O3`, run by hand on 2026-12-09; the model is not of
it) every case is as the section says too, with D1 as before, and with `.NaN` the NaN is
`0x7fffffff` as with `-O0`. Where the section leaves the NaN open without `.NaN`, the device
then gives other NaNs in one kind of case, as for `max`: plain `min.f32` and `min.f64` whose
two sources hold the same NaN return that NaN as it is, unquieted, signalling ones among them
(`0x7f800001`, `0x7ff0000000000001`): 9 cases of single precision (the 8 NaNs of the grid
and the case with a NaN result to a component) and 4 of double precision (its 4 signalling
NaNs; a quiet one is the same either way). Every other NaN of either precision is what
`-O0` gives. The model allows all of these (any NaN).

`scripts/probes/min-float-vectors.py` writes the results at `-O0` of the cases in which the
instruction is executed and whose form the model defines (not those under a guard that does
not hold, and not those with a component as destination under a guard) into
`Tests/Instructions/MinFloatVectors.lean`, where the model's value is checked against every
row: equal bits where the result is a number, and a NaN where it is a NaN, with `.NaN` and
without.

**Random programs** are those of `lake exe instrfuzz` (`genMinFloat`, the generator of `max`
with the opcode `min`): `.f32` and `.f64`, each of the seventeen forms, guards (also with
three sources), constants as sources (`0f` and `0d` with `.f32`, `0d` with `.f64`), registers
of the type and of the bit-size type, and components of the `.v4 .b32` register as sources
and as destination (`.f32`, without a guard). Where the model leaves a NaN to the oracle the
harness answers with the device's: `0x7fffffff` in single precision; a double-precision NaN
result is replaced at once by one fixed NaN, so its bits never show. The manifest
(`units/9.7.3.11.unit`) has a pattern for each of these.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. Random programs have `min` under a guard; a program does not record whether a guard
held.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
1.0"; "`min.f64` requires `sm_13` or higher", the type's feature; "`min.NaN` introduced in PTX
ISA version 7.0", "requires `sm_80` or higher" (`MinMaxFloat.nanFeature .min`);
"`min.xorsign.abs` introduced in PTX ISA version 7.2", "requires `sm_86` or higher"
(`xorsignFeature .min`); "`min` with three input arguments introduced in PTX ISA version
8.8", "requires `sm_100` or higher" (`threeFeature .min`). The probe asks `ptxas` (`gating`,
each time it runs) for `min.NaN`, `min.xorsign.abs`, three sources, and `.f32` and `.f64`
alone, under the versions 6.4, 7.0, 7.1, 7.2, 7.8, 8.0, 8.6, 8.7, 8.8 and 9.2 and the targets
`sm_75`, `sm_80`, `sm_86`, `sm_89`, `sm_90`, `sm_100` and `sm_120`: on the 46 pairs of these
the version knows, `ptxas` agrees with the notes for each form, also at the boundaries PTX
7.1 and 7.2 and `sm_80` and `sm_86`. "`min.f64` requires `sm_13` or higher" is from the spec
only: `ptxas` takes no target below `sm_75`, and none of these grids has one. On the grid
of `scripts/probes/gating.py`, which has neither PTX 7.2 nor `sm_86`, the model agrees with
`ptxas` too (`min-nan`, `min-xorsign`, `min-three`). The sweep asks PTX 9.2 and `sm_120`,
which has all three.

**The other instructions with this opcode.** Integer `min` (9.7.1.13, `Instructions/MinInt.lean`)
is a `min` that names an integer type or no floating-point type; this file has a `min` that
names `.f32` or `.f64` and no integer type (`MinMaxFloat.claims`), and its line in the table
of the decoder stands after that of integer `min` (and of integer `max`, before
floating-point `max`). Integer `min` decodes as before. Half-precision `min` (9.7.4.7), a
`min` that names `.f16`, `.f16x2`, `.bf16` or `.bf16x2` and neither `.f32` nor `.f64`, no file
defines yet: the instruction set says "not defined yet" of it (examples in
`Tests/Instructions/MinFloat.lean`).

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1); nothing of
`min` is fused or rounded.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MinFloat

/-- `min{.ftz}{.NaN}{.xorsign.abs}.t d, a, b` or `min{.ftz}{.NaN}{.abs}.f32 d, a, b, c`. -/
abbrev Form := MinMaxFloat.Form

/-- The instruction is floating-point `min`: a `min` that names `.f32` or `.f64` and no
integer type. -/
def claims (i : LInstr) : Bool := MinMaxFloat.claims .min i

def decode (i : LInstr) : Except DecodeError Form := MinMaxFloat.decode .min i

/-- What the form needs to be available: its type, and `min.NaN`, `min.xorsign.abs` and
`min with three input arguments` where it has them. -/
def features (f : Form) : List Feature := MinMaxFloat.features .min f

/-- The value for the bits of the sources, in order; a NaN, with `.NaN` or without, is
written as the NaN the oracle chooses. -/
def value (f : Form) (xs : List (BitVec f.t.width)) : FVal := MinMaxFloat.value .min f xs

def exec (f : Form) : Prog Eff Control := MinMaxFloat.exec .min f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  MinMaxFloat.typed_of_decode h

end MinFloat

end Instructions

end PTX
