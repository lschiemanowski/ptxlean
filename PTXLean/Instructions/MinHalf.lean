module

public import PTXLean.Instructions.MinMaxHalf

/-!
# `min`, half precision (9.7.4.7)

```
min{.ftz}{.NaN}{.xorsign.abs}.f16      d, a, b;
min{.ftz}{.NaN}{.xorsign.abs}.f16x2    d, a, b;
min{.NaN}{.xorsign.abs}.bf16           d, a, b;
min{.NaN}{.xorsign.abs}.bf16x2         d, a, b;
```

"Store the minimum of a and b in d", for `.f16x2` and `.bf16x2` element by element. Everything
but this header is in `Instructions/MinMaxHalf.lean`, written by this unit for `min` and `max`
(9.7.4.8) together with the direction of the comparison as a parameter: this file names
`MinMax.Dir.min`.

| Form | | How it was checked |
|---|---|---|
| `min{.ftz}{.NaN}{.xorsign.abs}.f16`: eight forms | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on every one of the 2^32 pairs of operands, against a reference in C (`scripts/probes/min-half-exhaustive.c`, run by hand); each form on every pair of 20 kinds of element and in the cases of `scripts/probes/min-half.py`, the results recorded in `Tests/Instructions/MinHalfVectors.lean` and checked there by the kernel; random programs (`lake exe instrfuzz`) |
| `min{.ftz}{.NaN}{.xorsign.abs}.f16x2`: eight forms | defined | the same: in the exhaustive run every pair in element 0 and in element 1, each beside another pair in the other element; in the probe every pair of the 20 kinds in element 0 beside each of two fixed pairs in element 1, and the same the other way round |
| `min{.NaN}{.xorsign.abs}.bf16`, `.bf16x2`: eight forms | defined | the same, in the format with 8 exponent bits |
| operands: registers of the types the section lists (`.f16` and `.b16` for `.f16`; `.f16x2` and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the 24 forms: every combination of those register types for `d`, `a` and `b`, each component of a `.v2` and of a `.v4` register of each of those types as `a` and as `b`, one register as both sources, the destination the register of `a` and of `b`; random programs (the registers of the fuzzer's pool that the type takes, and the components of its vector register for the packed types) |
| a component of a vector register as destination, without a guard | defined | the probe, for each of the 24 forms: each component (`.x`, `.y` of a `.v2`, `.x` to `.w` of a `.v4`) of a register of each type the section lists; random programs (the packed types) |
| a guard, with a register as destination, also the register of a source | defined (the guard is the core's) | the probe, a guard that holds and one that does not, for each form; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it for each of the 24 forms, each component and each register type (320 cases where the device differs from the section, besides the `.x` cases and those under a guard that holds) |
| `.ftz` with `.bf16` or `.bf16x2`; `.xorsign` without `.abs` or `.abs` without `.xorsign`; `.ftz`, `.xorsign` or `.abs` twice; `.rn`, `.sat`, `.relu`, `.cc`; two types; a constant as a source (a hexadecimal, a `0f` and a decimal one for each of the four types, and one as `a`); a register or a component of a type the section does not list; the bit bucket as destination; a special register as a source; two or four operands; the complement of a predicate | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `minh-`; `minh-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as `d`, as `a` and as `b`, 144 cases: `ptxas` takes exactly what the section lists, also for `b`) |
| the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type; `.NaN` twice; `.pred` as a modifier; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section has each modifier once and in its order, and its operands are registers (`units/9.7.4.7.marks`) |

**The section read against single-precision `min` (9.7.3.11), line by line.** Where they
differ:

* The types, and the operands. "For `.f16` instruction type, operands `d` and `a` have `.f16`
  or `.b16` type. For `.f16x2` instruction type, operands `d` and `a` have `.f16x2` or `.b32`
  type. For `.bf16` instruction type, operands `d` and `a` have `.b16` type. For `.bf16x2`
  instruction type, operands `d` and `a` have `.b32` type." The sentence names `d` and `a`
  only, as the one of `abs` (9.7.4.6), which has no `b`; `b` is an operand of the same type
  of the same instruction, processed as `a` is in the semantics block, and is read as having
  the same types. `ptxas` takes for `b` exactly what it takes for `a` (`minh-m-*-b`). The
  list is that of `abs`, `Half.operandTypesAbs` (added to `Half.lean` by the unit of `abs`,
  which is in the merge queue; this unit adds the same block, unchanged, so that the two
  merge as one), with `.f16x2` beside `.b32`, which `add`, `sub` and `mul` do not have. No
  constant: the section says "operands have ... type" of registers, and `ptxas` rejects
  every constant.
* Two sources only, so none of the three-source text of 9.7.3.11.
* ".NaN ... the result is canonical NaN if either of the inputs is NaN" where 9.7.3.11 says
  "any". With two inputs the same.
* "Modifiers .abs and .xorsign must be specified together" where 9.7.3.11 says "Qualifier
  .xorsign requires qualifier .abs"; there `.abs` alone goes with three sources. Here each
  needs the other, and `ptxas` says so of each ("Modifier '.abs' requires modifier
  '.xorsign'").
* The block sets `a = |a|` and `b = |b|` inside `if (.xorsign)`, where 9.7.3.11 has
  `if (.abs)` on its own; as the two come together, the same.
* The block has no `else` after its first line, `if (isNaN(a) && isNaN(b)) d = NaN;`. Read
  as written, two NaNs without `.NaN` go on to `else if (isNaN(a)) d = b;`, which is `b`,
  a NaN. Either way the result is a NaN whose bits the section does not fix: "NaN" in the
  first line, "Half-precision instructions return an unspecified NaN" (9.7.4). The model
  gives a NaN (`MinMaxFloat.two`), any NaN.
* The block compares `(a < b) ? a : b` without the comment "-0.0 < +0.0 here" of 9.7.3.11;
  the Notes have "If values of both inputs are 0.0, then +0.0 > -0.0", as in 9.7.3.11. So
  `min` of `+0` and `-0`, in either order, is `-0` (`MinMaxFloat.firstF .min`).
* Versions and targets: the instruction from PTX 7.0 and `sm_80`, `.xorsign` from PTX 7.2
  and `sm_86` ("`min.xorsign.abs` support requires `sm_86`"); 9.7.3.11 has `.NaN` from 7.0
  and `sm_80` as a note of its own.

The rest is the same: `.ftz` "flushes subnormal inputs and results to sign-preserving zero"
(of `.f16` and `.f16x2` only: the syntax has no `.ftz` with the `.bf16` types); "By default,
subnormal numbers are supported"; with `.abs` "the magnitude of destination operand d is the
minimum of absolute values of both the input arguments"; with `.xorsign` "the sign bit of
destination d is equal to the XOR of the sign bits of both the inputs", taken "before
applying .abs operation", so also of a NaN source; "If the result of min is NaN then the
.xorsign and .abs modifiers will be ignored".

**The value** of an element is `MinMaxFloat.valueOf .min` with two sources, in binary16 for
the `.f16` types and in the format with 8 exponent bits for the `.bf16` types: a NaN where
both sources are NaNs, or with `.NaN` where either is; otherwise the number of the two, or the
lesser, a source flushed under `.ftz`, made non-negative under `.abs` and given the sign of
`.xorsign`. So `min.xorsign.abs.f16` of `-3` and `2` is `-2`, and of a negative NaN and `1` it
is `-1`; `min.ftz.f16` of `0x8001` and `+0` is `-0`, where `min.f16` gives `0x8001`. A
signalling NaN counts as a NaN as a quiet one does. Nothing is rounded.

**Which NaN.** "Canonical NaN" with `.NaN`: the spec gives no encoding of a canonical NaN in
either 16-bit format, so a NaN element, with `.NaN` or without, is a NaN the oracle chooses,
asked anew at each instruction, as for every NaN of the group and of single-precision `min`.
The model admits more than one fixed NaN; a statement proved of it holds whatever the NaN is.
What the device gives is an observation: on the RTX 5090, with `ptxas -O0`, `0x7fff` in both
formats, in every NaN element of the exhaustive run and of the probe, whether both sources
were NaNs or one was, under `.NaN` (`min-half-exhaustive.c` counts them).

**What the device ran.** `scripts/probes/min-half-exhaustive.c`, run by hand on 2026-12-10
(2 min 52 s): each of the 24 forms on all 2^32 pairs, each element of the packed forms seeing
every pair; every result allowed by its reference; NaN elements, all `0x7fff`: 4,186,116 of two
NaNs for each `.f16` form (8,372,232 for each `.f16x2` form, both elements), and with `.NaN`
259,801,080 more of one NaN (519,602,160); for `.bf16` 64,516 and 33,163,256 (`.bf16x2`
129,032 and 66,326,512). `scripts/probes/min-half.py`: 24,000 pairs of operands in its sweeps
and 3,104 cases, all as the section says but the 320 cases of D1, which are as recorded;
`ptxas` asked of each type alone, with `.NaN` and with `.xorsign.abs`, under the PTX versions
6.4, 7.0, 7.1, 7.2, 7.8, 8.0, 8.6, 8.7, 8.8 and 9.2 and the targets `sm_75`, `sm_80`, `sm_86`,
`sm_89`, `sm_90`, `sm_100` and `sm_120`: on the 46 pairs the version knows it agrees with the
notes for each, also at PTX 7.1 and 7.2 and `sm_80` and `sm_86`. `scripts/probes/gating.py`
has four cases (`minh-*`) on its grid of 18 versions and 9 targets, where the model and
`ptxas` agree. `scripts/probes/min-half-vectors.py` writes the results at `-O0` of the sweeps
and of the cases in which the instruction is executed and whose form the model defines (not
those under a guard that does not hold, and not those with a component as destination under
a guard) into `Tests/Instructions/MinHalfVectors.lean`: 24,060 rows, where the model's value is
checked against every row, element by element.

**Random programs** are those of `lake exe instrfuzz` (`genMinHalf`): the four types, each
modifier, guards, registers of the pool that the type takes, one register as both sources,
and components of the `.v4 .b32` register as sources and as destination (the packed types,
without a guard). Where an element is a NaN the harness answers the oracle with the device's
NaN, `0x7fff`. The manifest (`units/9.7.4.7.unit`) has a pattern for each of these.

**The other instructions with this opcode.** Integer `min` (9.7.1.13) claims a `min` that
names an integer type or no floating-point type, and single-precision `min` (9.7.3.11) one
that names `.f32` or `.f64` and no integer type; their lines stand before this one, which
claims a `min` that names a half-precision type (`MinMaxHalf.claims`). So `min.f16.s16` is
refused by integer `min` and `min.f16.f32` by single-precision `min`, as before.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1); nothing of
`min` is fused or rounded.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MinHalf

/-- `min{.ftz}{.NaN}{.xorsign.abs}.t d, a, b`. -/
abbrev Form := MinMaxHalf.Form

/-- The instruction is half-precision `min`: a `min` that names a half-precision type (the
lines of integer and single-precision `min` stand before it). -/
def claims (i : LInstr) : Bool := MinMaxHalf.claims .min i

def decode (i : LInstr) : Except DecodeError Form := MinMaxHalf.decode .min i

/-- What the form needs to be available: `min.f16 or min.f16x2`, `min.bf16` or
`min.bf16x2`, and `min.NaN` and `min.xorsign.abs` where it has them. -/
def features (f : Form) : List Feature := MinMaxHalf.features .min f

/-- The values for the bits of the two sources, one for each element; a NaN, with `.NaN` or
without, is written as a NaN the oracle chooses. -/
def values (f : Form) (a b : BitVec f.t.width) : List FVal := MinMaxHalf.values .min f a b

def exec (f : Form) : Prog Eff Control := MinMaxHalf.exec .min f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  MinMaxHalf.typed_of_decode h

end MinHalf

end Instructions

end PTX
