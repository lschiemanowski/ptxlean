module

public import PTXLean.Instructions.MinMaxHalf

/-!
# `max`, half precision (9.7.4.8)

```
max{.ftz}{.NaN}{.xorsign.abs}.f16      d, a, b;
max{.ftz}{.NaN}{.xorsign.abs}.f16x2    d, a, b;
max{.NaN}{.xorsign.abs}.bf16           d, a, b;
max{.NaN}{.xorsign.abs}.bf16x2         d, a, b;
```

"Store the maximum of a and b in d", for `.f16x2` and `.bf16x2` element by element. Everything
but this header is in `Instructions/MinMaxHalf.lean`, written by the unit of half-precision
`min` (9.7.4.7) for `min` and `max` together with the direction of the comparison as a
parameter: this file names `MinMax.Dir.max`.

| Form | | How it was checked |
|---|---|---|
| `max{.ftz}{.NaN}{.xorsign.abs}.f16`: eight forms | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on every one of the 2^32 pairs of operands, against a reference in C (`scripts/probes/max-half-exhaustive.c`, run by hand); each form on every pair of 20 kinds of element and in the cases of `scripts/probes/max-half.py`, the results recorded in `Tests/Instructions/MaxHalfVectors.lean` and checked there by the kernel; random programs (`lake exe instrfuzz`) |
| `max{.ftz}{.NaN}{.xorsign.abs}.f16x2`: eight forms | defined | the same: in the exhaustive run every pair in element 0 and in element 1, each beside another pair in the other element; in the probe every pair of the 20 kinds in element 0 beside each of two fixed pairs in element 1, and the same the other way round |
| `max{.NaN}{.xorsign.abs}.bf16`, `.bf16x2`: eight forms | defined | the same, in the format with 8 exponent bits |
| operands: registers of the types the section lists (`.f16` and `.b16` for `.f16`; `.f16x2` and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the 24 forms: every combination of those register types for `d`, `a` and `b`, each component of a `.v2` and of a `.v4` register of each of those types as `a` and as `b`, one register as both sources, the destination the register of `a` and of `b`; random programs (the registers of the fuzzer's pool that the type takes, and the components of its vector register for the packed types) |
| a component of a vector register as destination, without a guard | defined | the probe, for each of the 24 forms: each component (`.x`, `.y` of a `.v2`, `.x` to `.w` of a `.v4`) of a register of each type the section lists; random programs (the packed types) |
| a guard, with a register as destination, also the register of a source | defined (the guard is the core's) | the probe, a guard that holds and one that does not, for each form; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it for each of the 24 forms, each component and each register type (320 cases where the device differs from the section, besides the `.x` cases and those under a guard that holds) |
| `.ftz` with `.bf16` or `.bf16x2`; `.xorsign` without `.abs` or `.abs` without `.xorsign`; `.ftz`, `.xorsign` or `.abs` twice; `.rn`, `.sat`, `.relu`, `.cc`; two types; a constant as a source (a hexadecimal, a `0f` and a decimal one for each of the four types, and one as `a`); a register or a component of a type the section does not list; the bit bucket as destination; a special register as a source; two or four operands; the complement of a predicate | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `maxh-`; `maxh-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as `d`, as `a` and as `b`, 144 cases: `ptxas` takes exactly what the section lists, also for `b`) |
| the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type; `.NaN` twice; `.pred` as a modifier; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section has each modifier once and in its order, and its operands are registers (`units/9.7.4.8.marks`) |

**The section read against half-precision `min` (9.7.4.7), line by line.** Beyond `min` and
`max`, "minimum" and "maximum", and `(a < b)` and `(a > b)`, they differ in these places:

* **The packed block's line of `.xorsign`.** The block for `.f16x2` and `.bf16x2` sets the sign
  `if (.xorsign && !isNaN(fA[i]))`, where the block for `.f16` and `.bf16` of the same section,
  and both blocks of 9.7.4.7, have `!isNaN(d)` (`!isNaN(d[i])`). The two differ in one case:
  `fA[i]` a NaN (after `.abs`) and `fB[i]` a number, without `.NaN`. Then `d[i] = fB[i]`, a
  number; by the literal packed line it keeps the sign `.abs` gave it, `+`, and by the scalar
  block and by the text ("If the result of max is NaN then the .xorsign and .abs modifiers will
  be ignored", which says nothing of a result that is a number, and "the sign bit of
  destination d is equal to the XOR of the sign bits of both the inputs") it gets the sign of
  `.xorsign`. (Where `fA[i]` is a number and `d[i]` a NaN, under `.NaN`, the literal line sets
  the sign of a NaN, which is a NaN either way.) The model follows the text and the scalar
  block, as `min` does: `max.xorsign.abs.f16x2` with a negative NaN and `1` in an element gives
  `-1` there, not `+1`. The two readings give the same bits, `+|fB[i]|`, where the sign bits
  of `fA[i]` and `fB[i]` are equal, and differ where they differ. The device does as the
  Description says: every such element of the exhaustive run agrees with the reference, which
  takes the Description's reading, and none is as the literal packed line only
  (`max-half-exhaustive.c` counts them), and so in the 3,168 elements of the sweeps of
  `max-half.py`, 384 of which tell the readings apart. So the device does not
  differ from the section here, which is not consistent with itself, and nothing is refused.
* The PTX ISA notes say "`max.xorsign.abs` introduced in PTX ISA version 7.2", where 9.7.4.7
  says "`min.xorsign`"; the same feature (`MinMaxFloat.xorsignFeature`), from PTX 7.2 on
  `sm_86`, as the target notes of both say.
* The examples: 9.7.4.8 has `max.xorsign.abs.f16 Rd, Ra, Rb;` and `max.xorsign.abs.bf16x2 Rd,
  Ra, Rb;` where 9.7.4.7 has `min.xorsign.abs.bf16 Rd, Ra, Rb;`; the comment "scalar bf16 max
  and NaN" stands above `max.NaN.bf16x2`, a packed form. Each is one of the 24 forms.
* "If .NaN modifier is specified, the result is canonical NaN" where 9.7.4.7 has "then the
  result": wording.

The rest is the same, word for word with `max` for `min`: the syntax, the sentence on the
operand types ("For .f16 instruction type, operands d and a have .f16 or .b16 type. ...",
which names `d` and `a`; read for `b` as well, as `min` reads it, and `ptxas` takes for `b`
exactly what it takes for `a`, `maxh-m-*-b`), "Modifiers .abs and .xorsign must be specified
together", the target notes, and the notes on subnormal numbers, with "If values of both
inputs are 0.0, then +0.0 > -0.0". So `max` is defined as `min` is, with `MinMax.Dir.max`.
What the header of `MinHalf.lean` says of the section against single-precision `min` holds of
this section against single-precision `max` (9.7.3.12), whose text on these points is that of
9.7.3.11 with `max` (it differs in wording and in its examples): two sources only; "canonical NaN if either of the inputs is NaN"; `.abs`
and `.xorsign` each needing the other; the first line of the block without `else`, which
gives a NaN either way.

**Zeros.** "If values of both inputs are 0.0, then +0.0 > -0.0": `max` of `+0` and `-0`, in
either order, is `+0` (`MinMaxFloat.firstF .max`), as in single-precision `max`, whose device
gives the same. With `.xorsign.abs` both are made `+0` and the result gets the exclusive or of
the signs: of `+0` and `-0`, in either order, `-0`; of two zeros of one sign `+0`. The device
gives each of these: the exhaustive run has every pair, and the grid of the probe has both
zeros as each operand in every form.

**The value** of an element is `MinMaxFloat.valueOf .max` with two sources, in binary16 for
the `.f16` types and in the format with 8 exponent bits for the `.bf16` types: a NaN where
both sources are NaNs, or with `.NaN` where either is; otherwise the number of the two, or the
greater, a source flushed under `.ftz`, made non-negative under `.abs` and given the sign of
`.xorsign`. So `max.xorsign.abs.f16` of `-3` and `2` is `-3`, and of a negative NaN and `1` it
is `-1`; `max.ftz.f16` of `0x0001` and `-0` is `+0`, where `max.f16` gives `0x0001`. A
signalling NaN counts as a NaN as a quiet one does. Nothing is rounded.

**Which NaN.** As for `min`: a NaN element, with `.NaN` ("canonical NaN", of which the spec
gives no encoding in either 16-bit format) or without, is a NaN the oracle chooses, asked anew
at each instruction. What the device gives is an observation: on the RTX 5090, with
`ptxas -O0`, `0x7fff` in both formats, in every NaN element of the exhaustive run and of the
probe, whether both sources were NaNs or one was, under `.NaN` (`max-half-exhaustive.c`
counts them).

**What the device ran.** `scripts/probes/max-half-exhaustive.c`, run by hand on 2026-12-10
(3 min 6 s): each of the 24 forms on all 2^32 pairs, each element of the packed forms seeing
every pair; every result allowed by its reference; NaN elements, all `0x7fff`: 4,186,116 of two
NaNs for each `.f16` form (8,372,232 for each `.f16x2` form, both elements), and with `.NaN`
259,801,080 more of one NaN (519,602,160); for `.bf16` 64,516 and 33,163,256 (`.bf16x2`
129,032 and 66,326,512). Of the elements where the packed line and the scalar block differ
(`fA[i]` a NaN, `fB[i]` a number, `.xorsign.abs` without `.NaN`): 259,801,080 in each of
`max.xorsign.abs.f16x2` and `max.ftz.xorsign.abs.f16x2`, 33,163,256 in
`max.xorsign.abs.bf16x2`, every one as the Description's reading (the reference) and none as
the literal packed line only. `scripts/probes/max-half.py`: 24,000 pairs
of operands in its sweeps and 3,104 cases, all as the section says but the 320 cases of D1,
which are as recorded; in the sweeps 3,168 elements of the packed line's case, each as the
Description's reading and none as the literal line only, 384 of them telling the readings
apart; `ptxas` asked of each type alone, with `.NaN` and with `.xorsign.abs`,
under the PTX versions 6.4, 7.0, 7.1, 7.2, 7.8, 8.0, 8.6, 8.7, 8.8 and 9.2 and the targets
`sm_75`, `sm_80`, `sm_86`, `sm_89`, `sm_90`, `sm_100` and `sm_120`: on the 46 pairs the version
knows it agrees with the notes for each, also at PTX 7.1 and 7.2 and `sm_80` and `sm_86`.
`scripts/probes/gating.py` has four cases (`maxh-*`) on its grid of 18 versions and 9 targets,
where the model and `ptxas` agree. `scripts/probes/max-half-vectors.py` writes the results at
`-O0` of the sweeps and of the cases in which the instruction is executed and whose form the
model defines (not those under a guard that does not hold, and not those with a component as
destination under a guard) into `Tests/Instructions/MaxHalfVectors.lean`: 24,060 rows, where
the model's value is checked against every row, element by element.

**Random programs** are those of `lake exe instrfuzz` (`genMaxHalf`): the four types, each
modifier, guards, registers of the pool that the type takes, one register as both sources,
and components of the `.v4 .b32` register as sources and as destination (the packed types,
without a guard). Where an element is a NaN the harness answers the oracle with the device's
NaN, `0x7fff`. The manifest (`units/9.7.4.8.unit`) has a pattern for each of these.

**The other instructions with this opcode.** Integer `max` (9.7.1.14) claims a `max` that
names an integer type or no floating-point type, and single-precision `max` (9.7.3.12) one
that names `.f32` or `.f64` and no integer type; their lines stand before this one, which
claims a `max` that names a half-precision type (`MinMaxHalf.claims`). So `max.f16.s16` is
refused by integer `max` and `max.f16.f32` by single-precision `max`, as before.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1); nothing of
`max` is fused or rounded.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MaxHalf

/-- `max{.ftz}{.NaN}{.xorsign.abs}.t d, a, b`. -/
abbrev Form := MinMaxHalf.Form

/-- The instruction is half-precision `max`: a `max` that names a half-precision type (the
lines of integer and single-precision `max` stand before it). -/
def claims (i : LInstr) : Bool := MinMaxHalf.claims .max i

def decode (i : LInstr) : Except DecodeError Form := MinMaxHalf.decode .max i

/-- What the form needs to be available: `max.f16 or max.f16x2`, `max.bf16` or
`max.bf16x2`, and `max.NaN` and `max.xorsign.abs` where it has them. -/
def features (f : Form) : List Feature := MinMaxHalf.features .max f

/-- The values for the bits of the two sources, one for each element; a NaN, with `.NaN` or
without, is written as a NaN the oracle chooses. -/
def values (f : Form) (a b : BitVec f.t.width) : List FVal := MinMaxHalf.values .max f a b

def exec (f : Form) : Prog Eff Control := MinMaxHalf.exec .max f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  MinMaxHalf.typed_of_decode h

end MaxHalf

end Instructions

end PTX
