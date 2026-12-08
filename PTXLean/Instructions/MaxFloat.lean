module

public import PTXLean.Instructions.MinMaxFloat

/-!
# `max`, floating point (9.7.3.12)

```
max{.ftz}{.NaN}{.xorsign.abs}.f32  d, a, b;
max{.ftz}{.NaN}{.abs}.f32          d, a, b, c;
max.f64                            d, a, b;
```

"Store the maximum of a, b and optionally c in d." Everything but this header is in
`Instructions/MinMaxFloat.lean`, written here for `min` and `max` together, with the
direction of the comparison as a parameter: this file names `MinMax.Dir.max`.

| Form | | How it was checked |
|---|---|---|
| `max{.ftz}{.NaN}{.xorsign.abs}.f32 d, a, b`: eight forms | defined | against an RTX 5090: each form on every pair of 22 values (`scripts/probes/max-float.py`), the results recorded in `Tests/Instructions/MaxFloatVectors.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `max{.ftz}{.NaN}{.abs}.f32 d, a, b, c`: eight forms (PTX 8.8, `sm_100`) | defined | the same: every triple of 12 values, and each of the 22 values in each place against four pairs; the RTX 5090 is `sm_120` |
| `max.f64 d, a, b` | defined | the same, on every pair of 22 double-precision values |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants (`0f`, `0d`, decimal; for `.f64` `0d` and decimal) | defined | the probe, for six forms; random programs |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4 .f32` register, also with a NaN result; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for six forms, each component starting with a value of its own |
| `.abs` without `.xorsign` with two sources, `.xorsign` without `.abs`, `.xorsign` with three sources, a modifier with `.f64`, three sources with `.f64`, `.ftz` or `.abs` twice, a rounding modifier, `.sat`, `.relu`, an integer constant, the bit bucket as destination | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type; `.NaN` twice; `.pred` as a modifier; a single-precision constant (`0f`) for `.f64`; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not (`units/9.7.3.12.marks`). The device reads such a constant in `max.f64` as its 32 bits extended with zeros (the probe) |
| a special register as a source | invalid | special registers are read by `mov` or `cvt` (chapter 10); `ptxas` rejects it |

**The value** (`MinMaxFloat.valueOf`) is the semantics block of the section. Each source is
flushed with `.ftz` and made non-negative with `.abs`; then `max_num` of the first two, and
for three sources of that and the third (`MinMaxFloat.two`): of two NaNs a NaN, of a NaN and a
number the number, of two numbers the greater, where "+0.0 > -0.0" (the block, and the
Notes: "If values of both inputs are 0.0, then +0.0 > -0.0"). So `max` of `+0` and `-0`, in
either order, is `+0`: the spec fixes it, and the model has no choice there. With `.NaN`,
`max_nan`: a NaN where either is one. With `.xorsign`, two sources and a result that is not a
NaN, the result gets the exclusive or of the sign bits of `a` and `b` as its sign, read from
the encodings before `.abs` and `.ftz`, also of a NaN source ("If the result of max is NaN
then the .xorsign and .abs modifiers will be ignored"). A NaN result is NaN exactly where the
section says (`MinMaxFloat.valueOf_isNaN`): with `.NaN` where some source is a NaN, without
where every one is. A signalling NaN counts as a NaN as a quiet one does (`isNaN`): the
number beside it is the result.

**Which NaN.** With `.NaN` "the result is canonical NaN if any of the inputs is NaN".
"Canonical" would mean one NaN, the same every time; but the spec names no encoding of a
single-precision canonical NaN (it gives `0x7fffffff00000000` for the double-precision
`rcp.approx.ftz.f64` and `rsqrt.approx.ftz.f64` only), and "Single-precision instructions
return an unspecified NaN ... PTX programs should not rely on the specific single-precision
NaNs being generated" (9.7.3). So the model fixes no bits: a NaN result with `.NaN` is a NaN
the oracle chooses, asked anew at each instruction, as without `.NaN`, where the block says
only "NaN" (review round 1, finding 1). That admits more than one fixed NaN; a statement
proved of the model holds whatever the NaN is. Which values are NaNs the model says as the
block does (`MinMaxFloat.valueOf_isNaN`).

What the device gives is an observation, not the model. On the RTX 5090, with the module
assembled by `ptxas -O0`: with `.NaN` always `0x7fffffff`; without `.NaN`, `0x7fffffff` in
single precision, and in double precision the second source made quiet, in each of the 64
pairs of the probe's grid of pairs where both are NaNs (and in its one case with a NaN
result to a component).

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a source below the
smallest normal number is a zero of its sign before it is compared, so `max.ftz` of the
smallest subnormal number and `-0` is `+0`. The result is one of the flushed sources, and
has nothing left to flush. Without `.ftz` subnormal numbers are compared as they are: "By
default, subnormal numbers are supported" (`sm_20` and later; the `sm_1x` rule is below the
floor of the model's semantics).

**What the probe ran.** `scripts/probes/max-float.py`, on an RTX 5090 with the module
assembled by `ptxas -O0` for `sm_120`, compares the device with the section as read in
Python, not with the model. It has, for each of the eight forms with two sources, every pair
of the 22 values both zeros, the smallest and the largest subnormal number, the smallest
normal number, 1, the largest number and infinity, each of either sign, and quiet and
signalling NaNs of either sign with payloads (`0x7fc00000`, `0x7fd23456`, `0x7f800001`,
`0x7f8abcde`, and each with the sign bit set); for `.f64` the same values of double
precision; for each of the eight forms with three sources, every triple of 12 of them (both
zeros, two subnormal numbers, 1, -1, the largest number, the smallest normal number, both
infinities, a quiet and a negative signalling NaN), and each of the 22 values in each place
against the pairs `(+0, -0)`, `(1, -1)`, two NaNs, and a NaN and the smallest subnormal
number. For six forms (`max.f32`, `max.ftz.NaN.xorsign.abs.f32`, `max.NaN.f32`, the three-
source `max.ftz.abs.f32` and `max.NaN.f32`, and `max.f64`), constants as each source and as
all, registers of the bit-size type, components of vector registers as sources, guards, the
destination as a source, one register twice, and components as destination; and the four
examples of the section. Before it runs, the probe checks that for every form its cases have
results that the same form of `min` would not give, and that the form with each of its
modifiers left out or put in would not give; this is checked for each form with its
number of sources; a NaN and another NaN count as the same result there, as the definition
leaves both to the oracle, so that only a number against a NaN or against another number
tells two forms apart. Where the destination is a component of a vector register, it starts
with `0x0d0c0b0a` (as a register destination does) and each other component with a value of
its own (`COMP`: `.x` `0x11111111`, `.y` `0x22222222`, `.z` `0x33333333`, `.w`
`0x44444444`), so that D1 shows which component the device copies: the first. The device gives
what the section says for every case but those of D1. The probe also asks `ptxas` for the
versions and targets (below).

**With the optimizer on** (`max-float.py -O3`, run by hand; the model is not of it) every
case is as the section says too, with D1 as before, and with `.NaN` the NaN is `0x7fffffff`
as with `-O0`. Where the section leaves the NaN open without `.NaN`, the device then gives
other NaNs in one kind of case: plain `max.f32` and `max.f64` whose two sources hold the same
NaN return that NaN as it is, unquieted, signalling ones among them (`0x7f800001`,
`0x7ff0000000000001`): 9 cases of single and 4 of double precision; the assembler seems to
take `max(x, x)` for `x`. With `.ftz`, `.xorsign.abs` or three sources the same sources give
`0x7fffffff`, and every other NaN of either precision is what `-O0` gives. The model allows
all of these (any NaN); a program that relies on the NaN of `-O0` does not hold with `-O3`.

`scripts/probes/max-float-vectors.py` writes the results at `-O0` (the model's toolchain) of
the cases in which the instruction is executed and whose form the model defines (not those
under a guard that does not hold, and not those with a component as destination under a
guard) into `Tests/Instructions/MaxFloatVectors.lean`, where the model's value is checked
against every row: equal bits where the result is a number, and a NaN where it is a NaN,
with `.NaN` and without.

**Random programs** are those of `lake exe instrfuzz` (`genMaxFloat`): `.f32` and `.f64`,
each of the seventeen forms, guards (also with three sources), constants as sources (`0f` and
`0d` with `.f32`, `0d` with `.f64`), registers of the type and of the bit-size type, and
components of the `.v4 .b32` register as sources and as destination (`.f32`, without a
guard). Where the model leaves a NaN to the oracle the harness answers with the device's:
`0x7fffffff` in single precision; a double-precision NaN result is replaced at once by one
fixed NaN, so its bits never show. The manifest (`units/9.7.3.12.unit`) has a pattern for
each of these.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. Random programs have `max` under a guard; a program does not record whether a guard
held.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
1.0"; "`max.f64` requires `sm_13` or higher", the type's feature; "`max.NaN` introduced in PTX
ISA version 7.0", "requires `sm_80` or higher" (`MinMaxFloat.nanFeature .max`);
"`max.xorsign.abs` introduced in PTX ISA version 7.2", "requires `sm_86` or higher"
(`xorsignFeature`); "`max` with three input arguments introduced in PTX ISA version 8.8",
"requires `sm_100` or higher" (`threeFeature`). The probe asks `ptxas` (`gating` in
`scripts/probes/max-float.py`, each time it runs) for `.NaN`, `.xorsign.abs`, three sources,
and `.f32` and `.f64` alone, under the versions 6.4, 7.0, 7.1, 7.2, 7.8, 8.0, 8.6, 8.7, 8.8
and 9.2 and the targets `sm_75`, `sm_80`, `sm_86`, `sm_89`, `sm_90`, `sm_100` and `sm_120`:
on the 46 pairs of these the version knows, `ptxas` agrees with the notes for each form,
also at the boundaries PTX 7.1 and 7.2 and `sm_80` and `sm_86`. "`max.f64` requires `sm_13`
or higher" is from the spec only: `ptxas` takes no target below `sm_75`. On the grid of
`scripts/probes/gating.py`, which has neither PTX 7.2 nor `sm_86`, the model agrees with
`ptxas` too (`max-nan`, `max-xorsign`, `max-three`). The sweep asks PTX 9.2 and `sm_120`,
which has all three.

**The other instructions with this opcode.** Integer `max` (9.7.1.14, `Instructions/MaxInt.lean`)
is a `max` that names an integer type or no floating-point type; this file has a `max` that
names `.f32` or `.f64` and no integer type (`MinMaxFloat.claims`), and its line in the table
of the decoder stands after that of integer `max`. Half-precision `max` (9.7.4.8), a `max`
that names `.f16`, `.f16x2`, `.bf16` or `.bf16x2` and neither `.f32` nor `.f64`, no file
defines yet: the instruction set says "not defined yet" of it (examples in
`Tests/Instructions/MaxFloat.lean`).

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1); nothing of
`max` is fused or rounded.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MaxFloat

/-- `max{.ftz}{.NaN}{.xorsign.abs}.t d, a, b` or `max{.ftz}{.NaN}{.abs}.f32 d, a, b, c`. -/
abbrev Form := MinMaxFloat.Form

/-- The instruction is floating-point `max`: a `max` that names `.f32` or `.f64` and no
integer type. -/
def claims (i : LInstr) : Bool := MinMaxFloat.claims .max i

def decode (i : LInstr) : Except DecodeError Form := MinMaxFloat.decode .max i

/-- What the form needs to be available: its type, and `max.NaN`, `max.xorsign.abs` and
`max with three input arguments` where it has them. -/
def features (f : Form) : List Feature := MinMaxFloat.features .max f

/-- The value for the bits of the sources, in order; a NaN, with `.NaN` or without, is
written as the NaN the oracle chooses. -/
def value (f : Form) (xs : List (BitVec f.t.width)) : FVal := MinMaxFloat.value .max f xs

def exec (f : Form) : Prog Eff Control := MinMaxFloat.exec .max f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  MinMaxFloat.typed_of_decode h

end MaxFloat

end Instructions

end PTX
