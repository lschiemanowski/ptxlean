# The instructions: the work list

What is left to do on the instruction set, one row for each unit of work. The loop that
completes the instruction set takes its units from here, and it is finished when no row
is `open` or `part`.

## 1. The unit

**A unit is one instruction as the spec has it: one section of chapter 9.7 that describes
an instruction** (decided 2026-12-05; `docs/design.md`, decision log). `add` is four
units: integer (9.7.1.1), floating point (9.7.3.3), half precision (9.7.4.1) and mixed
precision (9.7.5.1).

Not a row of `docs/coverage.md`: a row groups instructions by what they need of the core,
and the first one has 25. Not a form (one spelling the assembler accepts, of which
`scripts/probes/instructions.sh` has some thousands): the forms of an instruction share one
definition.

What a unit delivers, how it is checked and who does what is in `docs/protocol.md`. Its
gate is `scripts/gate.py SECTION`, and the files it claims are in its manifest,
`units/SECTION.unit`.

Three rules around that:

* **The sections that describe and do not instruct belong to the units that read them.**
  The matrix fragments of 9.7.16.5.1 to 13 are read by the unit of `mma`; the phases of an
  `mbarrier` by the units of its operations. Section 3 lists them.
* **A unit may close in part.** Where a section is too large for one unit (`ld`, `st`,
  `cvt`, `mma`), the unit names the part it defines, refuses the rest by name, and adds a
  row here for what is left.
* **The first unit of a group writes what the group shares**, as `Floats.lean` is shared by
  the floating-point instructions, and runs alone. The others of the group follow, and
  can run beside each other.

## 2. How to read the tables

| State | |
|---|---|
| `open` | No definition. The core has what the instruction needs. |
| `part` | A file defines a part of it (a pilot). The header of the file says which. Whether every form of the section is defined or refused by name is what its unit establishes. |
| `done` | Every form of the section is defined or refused by name, and the unit has passed its gate. The row then says how it was checked: against the device, or from the spec only. |
| `later` | Outside this version: the instruction needs something the locked core does not have (`docs/design.md`, 11; `docs/coverage.md`, 4 and 5a). Refused by name until the core is opened for it. |
| `outside` | Outside what the machine of the model is (another device, the host, a debugger; `docs/coverage.md`, 5). Refused by name, with no plan to change that. |

A note "forms outside" on an `open` or `part` row: some forms of the section are outside
this version and are refused by name; the rest is the unit.

The test device is the RTX 5090 with CUDA 13.2, whose `ptxas` takes PTX up to 9.2. "Not
on the test device" marks what it cannot run, so that a definition can be checked from
the spec only.

State on 2026-12-05: 221 units, of which 110 were `open`, 53 `part`, 34 `later` and 24
`outside`, so 163 are the work of the loop. `scripts/gate.py --status` counts the rows as
they are now; a unit changes its own row and no count.

## 3. Sections of chapter 9.7 that are not units

| Sections | What they are | Read by |
|---|---|---|
| 9.7.10.28, 9.7.10.28.3 to 6, 9.7.11.5, 9.7.15.16, 9.7.16.4 to 6, 9.7.17.5 to 7, 9.7.18.7 to 12, 9.7.20.1, 9.7.20.2 | headings of groups | |
| 9.7.10.1, 9.7.10.2 | cache operators and eviction hints | `ld`, `st`, `prefetch`, `createpolicy` |
| 9.7.10.28.1, 9.7.10.28.2 | completion mechanisms of asynchronous copies, the async proxy | the copies; `Core/Trace` |
| 9.7.10.28.5.1, 9.7.10.28.5.2 | restrictions and overrides of tensor copies | the tensor copies |
| 9.7.11.1 to 9.7.11.4 | fabric handles and completion | the fabric operations |
| 9.7.12.1, 9.7.12.2 | texturing modes, mipmaps | the texture instructions |
| 9.7.14.1, 9.7.14.2 | `{}` and `@`: blocks and guards | the core (`Syntax`, `Step`) |
| 9.7.15.16.1 to 11 | the `mbarrier` object | the `mbarrier` operations; `Core/Memory/Mbarrier.lean` |
| 9.7.16.1 to 9.7.16.3, 9.7.16.4.1, 9.7.16.4.2, 9.7.16.5.1 to 13, 9.7.16.6.1, 9.7.16.6.2 | shapes, types, block scaling, fragments and storage of the matrices | `wmma`, `mma`, `mma.sp` |
| 9.7.17.1 to 9.7.17.4, 9.7.17.5.1, 9.7.17.6.1, 9.7.17.6.2 | warpgroups, fragments, layouts and descriptors | `wgmma` |
| 9.7.18.1 to 9.7.18.6, 9.7.18.8.1, 9.7.18.8.2, 9.7.18.9.1, 9.7.18.10.1 to 9 | Tensor Memory, shapes, descriptors, the consistency model, layouts | `tcgen05` |

## 4. The units

### 9.7.1 Integer arithmetic

Shared: nothing yet beyond `Common.lean`. Needs registers only; `div` and `rem` by zero
give "an unspecified, machine-specific value", an answer of the oracle.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.1.1 | `add` | `Add.lean` | done | Every form is defined: the six scalar types, `add.sat.s32` and `add.sat.u32`, and `.u16x2`, `.s16x2`, `.u8x4` and `.s8x4` with `.sat` and without. Against the device: random programs for the scalar types, `add.sat.s32`, `.u16x2` and `.s16x2`; `scripts/probes/add.py` at the edges of every type and element, for every form, those from PTX 9.2 with the target `sm_120f`; recorded in `Tests/Instructions/AddIntVectors.lean`. From the spec only: the forms from PTX 9.2 on `sm_107f`. Refused: a component of a vector register as destination under a guard (D1) or with `.sat` (D2), and `add.sat.s32` of two constants (D14) |
| 9.7.1.2 | `sub` | `Sub.lean` | done | Every form is defined: the six scalar types, `sub.sat.s32`, and `.u8x4` and `.s8x4` with `.sat` and without. Against the device: random programs for the scalar types and `sub.sat.s32`; `scripts/probes/sub.py` at the edges of every type, for `.sat` with two constants, and for the packed types with the target `sm_120f`; recorded in `Tests/Instructions/SubVectors.lean`. From the spec only: the packed types on `sm_107f`. Refused: a component of a vector register as destination under a guard (D1) or with `.sat` (D2) |
| 9.7.1.3 | `mul` | `MulInt.lean` | done | Every form is defined: `.hi` and `.lo` with the six types, `.wide` with `.u16`, `.u32`, `.s16` and `.s32` (with `.u64` and `.s64` it is not PTX). Against the device: random programs for the sixteen forms; `scripts/probes/mul.py` for each form at every pair of sixteen edge values, with constants within and outside the type, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote, guards and components; recorded in `Tests/Instructions/MulIntVectors.lean`. What the group shares is in `IntArith.lean`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.4 | `mad` | `MadInt.lean` | done | Every form is defined: `.hi` and `.lo` with the six types, `.wide` with `.u16`, `.u32`, `.s16` and `.s32` (with `.u64` and `.s64` it is not PTX), and `mad.hi.sat.s32`, whose sum of the high half and `c` is limited to the range of `.s32`. Against the device: random programs for the seventeen forms; `scripts/probes/mad.py` for each form at every pair of sixteen edge values with `c` going round the edges (every triple for `.sat`), the carry of the sum out of the destination, constants within and outside the type as each source, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote as each source, guards, components, and the destination as each source; recorded in `Tests/Instructions/MadIntVectors.lean`. `IntArith.lean` has the rule for `c` (`operandsAdding`). Refused: a component of a vector register as destination under a guard (D1), and as destination of `mad.hi.sat.s32` (D2). A `mad` with `.cc` is left to `mad.cc` (9.7.2.5) |
| 9.7.1.5 | `clmad` | | open | |
| 9.7.1.6 | `mul24` | | open | |
| 9.7.1.7 | `mad24` | | open | |
| 9.7.1.8 | `sad` | | open | |
| 9.7.1.9 | `div` | `DivInt.lean` | done | Every form is defined: the six types; the quotient, and for a signed type, where the quotient rounded toward zero (the `/` of C) and the quotient rounded toward negative infinity differ, one of the two that the oracle chooses (the Notes of `rem`, 9.7.1.10, say the machine decides how divide rounds; `div` is read with them by a decision of the user of 2026-12-08, in a follow-up of the unit); by zero the oracle is asked for a value of the type; the smallest signed number divided by -1 has no defined behaviour (the `/` of C, 9.6). Against the device: random programs for the six forms, with divisors of zero, with candidates for signed divisions whose two roundings differ (also made on purpose; the gate counts the lines it makes, and such a line may still divide exactly, as 5 by -5, where the oracle is not asked), the harness answering the oracle as the device does (all ones by zero, the quotient of C otherwise), and without the undefined pair; `scripts/probes/div.py` for each form at every pair of sixteen edge values, every combination of signs, constants within and outside the type and a constant divisor of zero, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote as dividend and divisor, guards and components, at `-O0` and `-O3`, checking that the device gives a quotient the section so read allows, with what it gives by zero, for the undefined pair and which quotient where two are allowed (rounded toward zero, for every combination of signs) recorded as observations: it is the probe, with 380 inexact divisions of operands of opposite signs, that confirms on the device the cases where two quotients are allowed; recorded in `Tests/Instructions/DivIntVectors.lean` where the oracle is not asked for any value of the type, checked to be one of the model's quotients. What `div` and `rem` share is in `DivRem.lean`. Invalid, following `ptxas`: a component of a vector register as an operand with `.u64` and `.s64`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.10 | `rem` | `RemInt.lean` | done | Every form is defined: the six types; the remainder, and for a signed type, where the remainder of the quotient rounded toward zero (the `%` of C, the sign of the dividend) and that of the quotient rounded toward negative infinity (the sign of the divisor) differ, one of the two that the oracle chooses ("the behavior for negative numbers is machine-dependent"); by zero the oracle is asked for a value of the type; the smallest signed number by -1 has no defined behaviour (the `%` of C, 9.6; a decision of the merger, both remainders being 0 there). Against the device: random programs for the six forms, with divisors of zero, with remainders whose two readings differ (also made on purpose), the harness answering the oracle as the device does (all ones by zero, the remainder of C otherwise), and without the undefined pair; `scripts/probes/rem.py` for each form at every pair of sixteen edge values, every combination of signs, constants within and outside the type and a constant divisor of zero, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote as dividend and divisor, guards and components, the example of the section, at `-O0` and `-O3`, checking that the device gives a remainder the section allows, with what it gives by zero, for the undefined pair and which remainder where two are allowed recorded as observations; recorded in `Tests/Instructions/RemIntVectors.lean` where the oracle is not asked for any value of the type, checked to be one of the model's remainders. Adds to `DivRem.lean` the program of an operation with two candidate results (`execEither`), which `rem` uses with the two remainders and a follow-up unit of `div` is to use with the two quotients; nothing `div` uses changed. Invalid, following `ptxas`: a component of a vector register as an operand with `.u64` and `.s64`; a floating-point type (there is no floating-point `rem`). Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.11 | `abs` | `AbsInt.lean` | done | Every form is defined: `.s16`, `.s32`, `.s64`; of the smallest number of the type the result is the smallest number (its low bits, a reading of the group's merger: `-a` that does not fit gives its low bits). Against the device: random programs for the three types; `scripts/probes/abs.py` for each form at the edges of the type, the smallest number from a register, from constants, as its own destination, under a guard and from a register a floating-point instruction wrote, constants within and outside the type, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote, guards and components, at `-O0` and `-O3`; the cases in which the instruction is executed and whose form the model defines (not those under a guard that does not hold, and not a component as destination under a guard) are recorded in `Tests/Instructions/AbsIntVectors.lean`. Floating-point and half-precision `abs` (9.7.3.9, 9.7.4.6) are left to their units. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.12 | `neg` | `Neg.lean` | done | Every form is defined: `.s16`, `.s32`, `.s64` and `.s8x4`; the negation of the smallest number of the type, or of an element, is that number (the low bits of the result, as for `add`, `sub` and `mul`; a reading decided by the merger for the group). The form with one source of `LogicShift.lean` (`Unary`) as it is. Against the device: random programs for the three scalar types; `scripts/probes/neg.py` for each of the four forms at the edges of the type and of every element (no borrow between the elements of `.s8x4`), with constants within and outside the type, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote, guards, components and the destination as the source, `.s8x4` with the target `sm_120f`, at `-O0` and `-O3`; the cases in which the instruction is executed and whose form the model defines are recorded in `Tests/Instructions/NegVectors.lean`. From the spec only: `.s8x4` on `sm_107f`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.13 | `min` | `MinInt.lean` | done | Every form is defined: the six scalar types, `.u16x2`, `.s16x2`, `.u8x4` and `.s8x4`, and `.relu` with `.s16x2`, `.s32` and `.s8x4`, before the type or after it. Against the device: random programs for the scalar types, `.u16x2`, `.s16x2`, `min.relu.s32` and `min.relu.s16x2`; `scripts/probes/min.py` for each of the thirteen forms at every pair of edge values (each element of the packed types), with constants within and outside the type, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote, guards and components, the packed types of four quarter words with the target `sm_120f`; the cases in which the instruction is executed and whose form the model defines (not those under a guard that does not hold, and not a component as destination under a guard) are recorded in `Tests/Instructions/MinIntVectors.lean`. From the spec only: the packed types of four quarter words on `sm_107f`. What `min` and `max` share is in `MinMax.lean`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.14 | `max` | `MaxInt.lean` | done | Every form is defined: the six scalar types, `.u16x2`, `.s16x2`, `.u8x4` and `.s8x4`, and `.relu` with `.s16x2`, `.s32` and `.s8x4`, before the type. `.relu` after the type (`max.s32.relu`) is not PTX for the decoder, as the syntax and the example of the section have it before the type only; `ptxas` takes it (`STRICTER`). Against the device: random programs for the scalar types, `.u16x2`, `.s16x2`, `max.relu.s32` and `max.relu.s16x2`; `scripts/probes/max.py` for each of the thirteen forms at every pair of edge values (each element of the packed types), with constants within and outside the type, registers of the integer and bit-size types of the size, registers a floating-point instruction wrote, guards and components, the examples of the section, the packed types of four quarter words with the target `sm_120f`; the cases in which the instruction is executed and whose form the model defines (not those under a guard that does not hold, and not a component as destination under a guard) are recorded in `Tests/Instructions/MaxIntVectors.lean`. From the spec only: the packed types of four quarter words on `sm_107f`. What `min` and `max` share is in `MinMax.lean`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.15 | `popc` | `Popc.lean` | done | Both forms are defined: `.b32` and `.b64`, the number of one bits of `a` to a `.u32` destination; the definition is a count over the bits (`BitVec.cpopNatRec`), and `Popc.block_eq` proves it equal to the loop of the section run for the width or more passes. Against the device: random programs for both forms; `scripts/probes/popc.py` for each form at every single bit, every word with all bits but one, the words of the `k` low and high bits, and patterns, with integer constants within the type and outside it, registers of every type of the size as `a` and of `.u32`, `.s32` and `.b32` as `d`, registers a floating-point instruction wrote, guards, and a component of a `.v2` register of `.u32`, `.s32` and `.b32` as `d`, first and second, with a guard and without; with `.b32` also the floating-point constants `0f...` and the destination as `a`, with `.b64` the constants `0d...` and decimal ones (the other combinations are not PTX); recorded in `Tests/Instructions/PopcVectors.lean`. Feature row `popc`: PTX 2.0, `sm_20`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.16 | `clz` | `Clz.lean` | done | Every form is defined: `.b32` and `.b64`, with a destination of type `.u32`. The count is `BitVec.clz` of the library, with lemmas that it is the count of the semantics block; the loop of the block as written is checked against it and against the device. Against the device: random programs for both forms; `scripts/probes/clz.py` for the highest set bit at every position with the bits below it set and clear, and zero, with constants within and outside the type, floating-point constants of the size and decimal ones with `.b64`, registers of the integer, bit-size and floating-point types of the size (and `.f16x2` with `.b32`) as the source, registers a floating-point instruction wrote, `.u32`, `.s32` and `.b32` destinations, guards, components, and the destination as the source; recorded in `Tests/Instructions/ClzVectors.lean`. Feature row: PTX 2.0, `sm_20`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.1.17 | `bfind` | | open | |
| 9.7.1.18 | `fns` | | open | |
| 9.7.1.19 | `brev` | | open | |
| 9.7.1.20 | `bfe` | `Bfe.lean` | done | Every type is defined: the semantics block bit by bit, with registers, components and constants as `b` and `c`. Against the device: random programs for the four types; `scripts/probes/bfe.py` for each type at every start from 0 to two beyond the most significant bit and six more to 255, each with fourteen to seventeen lengths, with a value and its complement, `b` and `c` from registers and as constants; `b` and `c` with bits above the low 8, in other registers and in every component of `.v2` and `.v4` registers, written by `ld.global.f32` and `add.f32`; `a` written by a floating-point instruction, constants, registers of the integer and bit-size types of the size, guards, components, and the destination as each source. What the device gives where the instruction is executed and the model defines the form is recorded in `Tests/Instructions/BfeVectors.lean` (15,198 rows of distinct sources, the 64-bit register cases within 0..255 among them); a guard that does not hold is defined too (nothing is written), and those cases are compared with the spec by the probe only. From the spec only: PTX 2.0 and `sm_20` (a feature row). Not defined: `.u64` and `.s64` where `b` or `c` is above 255, which the device reads with all 32 bits: the program stops as unsupported at run time (D18); `.u32` and `.s32` with `b` in a component of a vector register other than the first, which the device reads as 0, refused by the decoder (D20); a component of a vector register as destination under a guard (D1). `bfe.s32` with a constant start beyond the most significant bit is wrong with the optimizer on only (D19, outside the model) |
| 9.7.1.21 | `bfi` | | open | |
| 9.7.1.22 | `szext` | `Szext.lean` | part | |
| 9.7.1.23 | `bmsk` | | open | |
| 9.7.1.24 | `dp4a` | | open | |
| 9.7.1.25 | `dp2a` | | open | |

### 9.7.2 Extended-precision integer arithmetic

Needs registers and the carry flag.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.2.1 | `add.cc` | `Addc.lean` | part | one file with `addc` |
| 9.7.2.2 | `addc` | `Addc.lean` | part | |
| 9.7.2.3 | `sub.cc` | `Subc.lean` | part | one file with `subc` |
| 9.7.2.4 | `subc` | `Subc.lean` | part | |
| 9.7.2.5 | `mad.cc` | | open | |
| 9.7.2.6 | `madc` | | open | |

### 9.7.3 Floating point

Shared: `Floats.lean` (`.ftz`, `.sat`, a NaN as a choice of the oracle, an approximate
result within a bound, fusion).

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.3.1 | `testp` | `Testp.lean` | done | Every form is defined without a guard: each of the six tests with `.f32` and `.f64` (twelve forms), exact, a function of the bits of the operand. `.normal` is a finite value that is not subnormal, the zeros among them ("positive and negative zero are considered normal numbers"); `.subnormal` an exponent field of zero with a fraction that is not zero; the words "(not NaN, not infinity)" are read as a reminder, not as a further condition. The laws of the six tests are proved (`.number` is the negation of `.notanumber`, `.finite` is `.normal` or `.subnormal`, exactly one of `.normal`, `.subnormal`, `.infinite`, `.notanumber` holds). Against the device (`sm_120`): every one of the 2^32 single-precision operands and 4,128,768 double-precision ones through each test, compared with the classes of the host's `fpclassify` (`scripts/probes/testp-exhaustive.c`, run by the probe); `scripts/probes/testp.py`, 2,364 cases: each form on 65 values of its type (zeros, subnormal and normal edges, infinities, quiet and signalling NaNs with payloads, of either sign, and values at random), bit-size registers, components of vector registers, `0f`, `0d`, decimal constants and constant expressions (doubles that `.f32` rounds to a zero, a subnormal number, the smallest normal, the largest number and infinity), guards, and the examples of the section; 1,176 rows recorded in `Tests/Instructions/TestpVectors.lean`; random programs for each form, with constants, bit-size registers and components (`.f32`), without guards. Refused: every guarded `testp` (`unsupported`): `ptxas` drops the guard, and the device writes the result also where the guard does not hold (`docs/deviations.md`, D22). Invalid (`STRICTER`, `ptxas` takes them): no test (the device then leaves `p` as it was, false or true), the type before the test, `0f` with `.f64` (the device's results agree with its bits extended with zeros, which they do not establish), a function name as the source. |
| 9.7.3.2 | `copysign` | `CopySign.lean` | done | Every form is defined: `copysign.f32` and `copysign.f64`, on the bits, as the section reads: the sign bit of `a` and every other bit of `b`, for a NaN too (quiet or signalling, with its payload), a subnormal `b` as it is; the oracle is never asked. The device takes the sign from `a`, as the text says, not from `b` as C's `copysign` does. Against the device (`sm_120`): random programs for both types, guards, constants (`0f`, `0d`), bit-size registers, components (`.f32`), the same register as both sources and the destination as `a`; `scripts/probes/copysign.py` for each form on every pair of 29 operands (zeros, subnormal and normal numbers, the largest numbers, infinities, 13 quiet and signalling NaNs of either sign with payloads) and 64 random pairs, constants (also decimal) as `a`, as `b` and as both, registers a `mov` of a constant wrote, bit-size registers, components as sources and as destination, guards, the destination as `a` and as `b`, at `-O0` (and once by hand with `-O3`: the same), and `ptxas` on eight pairs of version and target; recorded in `Tests/Instructions/CopySignVectors.lean` and checked there bit for bit. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.3.3 | `add` | `AddFloat.lean` | done | Every form is defined: `.f32` with each rounding modifier or none, `.ftz` and `.sat` (twenty forms), `.f64` (five), and `.f32x2` (PTX 8.6, `sm_100`; ten forms, `Pair`). Without a rounding modifier the assembler may fuse it with a product (`Floats.lean`); the model is of `ptxas -O0`, where nothing is fused. Against the device (`sm_120`): random programs for the three types, with and without rounding modifiers, `.ftz`, `.sat`, guards, constants and components (`.f32`); `scripts/probes/add-float.py` for each form at the ties of the four modes and beside them, zero sums, overflow, subnormal sums and operands, infinities, NaNs with payloads, `.sat` at its edges, and for some forms constants, bit-size registers, guards and components; recorded in `Tests/Instructions/AddFloatVectors.lean`. Refused: a component of a vector register as destination under a guard (D1), and `add.sat.f32` with a component as destination (D2) |
| 9.7.3.4 | `sub` | `SubFloat.lean` | done | Every form is defined: `.f32` with each rounding modifier or none, `.ftz` and `.sat` (twenty forms), `.f64` (five), and `.f32x2` (PTX 8.6, `sm_100`; ten forms, `Pair`). Without a rounding modifier the assembler may fuse it with a product on either side, `a * b - c` and `c - a * b` (`fusedDiff`, added to `Floats.lean`); the model is of `ptxas -O0`, where nothing is fused. Against the device (`sm_120`): random programs for the three types, with and without rounding modifiers, `.ftz`, `.sat`, guards, constants, components (`.f32`) and `x - x`, and pairs of a `mul` and a `sub` that may be fused; `scripts/probes/sub-float.py` for each form on every pair of the probe of `add` (its random ones from the same seed) and on those of a difference (`x - x` in each mode, nearly equal numbers, infinities of one sign, NaNs on either side), and `x - (-y)` against `x + y` with the same modifiers for every pair in each of the 35 forms, at `-O0` and `-O3`; recorded in `Tests/Instructions/SubFloatVectors.lean`. A `sub` with a floating-point type of the section and another type that is not half precision (`sub.f32.s32`) is invalid; half-precision and mixed-precision `sub` are left to their units. Refused: a component of a vector register as destination under a guard (D1), and `sub.sat.f32` with a component as destination (D2) |
| 9.7.3.5 | `mul` | `Mul.lean` | done | Every form is defined: `.f32` with each rounding modifier or none, `.ftz` and `.sat` (twenty forms), `.f64` (five), and `.f32x2` (PTX 8.6, `sm_100`; ten forms, `Pair`). Without a rounding modifier and `.sat` the exact product stays with the destination for an `add` the assembler may fuse (`Floats.lean`), also in a component and for each element of `.f32x2`; the model is of `ptxas -O0`, where nothing is fused. Against the device (`sm_120`): random programs for the three types, with and without rounding modifiers, `.ftz`, `.sat`, guards, constants and components (`.f32`); `scripts/probes/mul-float.py` for each form at ties of the four modes and beside them, exact products, overflow, subnormal products and underflow in each mode, the boundary of `.ftz`, subnormal operands, zero times infinity, signs of zeros, NaNs with payloads, `.sat` at its edges, and for some forms constants, bit-size registers, guards and components, and `mul` and `add` pairs for `.f32x2` and a component (with `-O3`: fused as the model allows, both elements of `.f32x2` or neither); recorded in `Tests/Instructions/MulFloatVectors.lean`. A `mul` with two types, one of them `.f32`, `.f64` or `.f32x2`, is invalid. Refused: a component of a vector register as destination under a guard (D1), and `mul.sat.f32` with a component as destination (D2) |
| 9.7.3.6 | `fma` | `Fma.lean` | done | Every form is defined: `.f32` with each rounding modifier, `.ftz` and `.sat` (sixteen forms), `.f64` (four), and `.f32x2` (PTX 8.6, `sm_100`; eight forms, `Pair`); a rounding modifier is required, as the spec and `ptxas` have it. The value is the exact `a * b + c` rounded once, as in the pilot; the modifiers are taken only in the order of the syntax (`STRICTER` where `ptxas` takes others). Against the device (`sm_120`): random programs for the three types, with each rounding modifier, `.ftz`, `.sat`, guards, constants, bit-size registers and components (`.f32`); `scripts/probes/fma.py` for each form on 297 triples (results a product rounded first would not give, ties of the four modes and beside them, zero results and their signs, overflow, subnormal results and the boundary of `.ftz`, subnormal operands, zero times infinity, infinities, NaNs in each position, `.sat` at its edges), and for some forms constants, bit-size registers, guards and components, at `-O0` and `-O3`; recorded in `Tests/Instructions/FmaResults.lean`. Half-precision, mixed-precision and alternate-format `fma` (9.7.4.4, 9.7.5.3, 9.7.6.4) are left to their units. Refused: a component of a vector register as destination under a guard (D1), and `fma.sat.f32` with a component as destination (D2) |
| 9.7.3.7 | `mad` | `MadFloat.lean` | done | Every form of `sm_20` and higher is defined: `mad.rnd{.ftz}{.sat}.f32` (sixteen forms) and `mad.rnd.f64` (four) as the `fma` with the same modifiers and operands (`Form.toFma`; the program is `fma`'s, `exec_eq_fma`), and, from the text and outside the range of the project, `mad.f64` without a rounding modifier before PTX 1.4 as `mad.rn.f64`. The decoder asks the version and the target. Refused: `mad{.ftz}{.sat}.f32` without a rounding modifier on a target below `sm_20` (the syntax line of `sm_1x`), whose result the text does not fix for every operand (the product "truncated to 23 bits" and `c` added in a rounding it does not name; "JIT-compiled for SM 2.0 devices" `fma.rn.ftz.f32`); a component of a vector register as destination under a guard (D1); `mad.sat.f32` with a component as destination (D2). Invalid: those forms on `sm_20` and higher ("a rounding modifier is required", PTX 2.0 on), `mad.f64` without a rounding modifier from PTX 1.4, and `.ftz` before PTX 1.4 after `ptxas`; `mad.rnd.f32` needs `sm_20` (a feature row). Against the device (`sm_120`): random programs for the twenty forms, with guards, constants, bit-size registers and components (`.f32`); `scripts/probes/mad-float.py` for each form on the 297 triples of the probe of `fma` in each type (ties of the four modes and beside them, results a rounded product would not give, zero results and their signs, overflow, subnormal results and operands with `.ftz` and without, zeros, infinities, `0 * Inf + c`, `Inf - Inf`, quiet and signalling NaNs, `.sat` at its edges), constants, bit-size registers, components as sources with every rounding modifier, guards and components as destination, each case also run as `fma` (the same bits in all 6,490 cases, NaNs included), with `-O0` (by hand with `-O3`, and `--levels`: the same bits at both levels in all 15,694 cases); the `sm_1x` forms in modules of `.target sm_10` and `sm_13`, which the device runs as `fma.rn.ftz.f32` (an observation); `ptxas` on 224 cases of PTX 7.0 to 9.2 and targets from `sm_10` to `sm_120` (and 96 before PTX 7.0, from the text); the `-O0` results recorded in `Tests/Instructions/MadFloatVectors.lean`. Invalid, `STRICTER`: other orders of the modifiers, `.sat` twice, a function name as a source, a `0f` constant for `.f64`; and `.f64` below `sm_13` (without `map_f64_to_f32`), which `ptxas` takes |
| 9.7.3.8 | `div` | `DivFloat.lean` | done | Every form is defined: `div.rnd{.ftz}.f32` and `div.rnd.f64` (twelve forms) as the exact quotient rounded once, with the rules of IEEE 754 for zeros and infinities; `div.approx{.ftz}.f32` and `div.full{.ftz}.f32` as a set of results the oracle chooses from (within 2 units in the last place where the Notes bound it, for `div.approx` of the sign of the quotient; the stated values for `div.approx` above `2^126`, and `a * (1/b)` by IEEE 754 for a zero, infinite or NaN divisor; for `div.full` the infinity where the quotient is infinite by IEEE 754 and any NaN where it is no number; any value, not subnormal with `.ftz` and a NaN for a NaN dividend, only for `div.approx` by a subnormal divisor, where the text says nothing). Against the device (`sm_120`): random programs for the sixteen forms, the approximate ones with the device's result tested against the set; `scripts/probes/div-float.py` on 527 pairs of each type (zeros, infinities and NaNs in every combination, overflow, subnormal quotients and operands, ties among subnormal quotients, quotients beside a tie), 460 more at the edges of the range of `div.approx`, pairs drawn on the device (8,192 for each approximate form and range, 1,024 for each rounded one), constants, bit-size registers, guards and components; largest error seen where the Notes bound it 1.82 units; the state at the end of a random program and each result of the probe compared, any NaN where a NaN is due; recorded in `Tests/Instructions/DivFloatVectors.lean`. Refused: a component of a vector register as destination under a guard (D1). Invalid, after `ptxas`: a component as an operand with `.rz`, `.rm`, `.rp` |
| 9.7.3.9 | `abs` | `AbsFloat.lean` | done | Every form is defined: `abs.f32`, `abs.ftz.f32` and `abs.f64`, for a number, a zero or an infinity the operand with its sign cleared, whose value is the absolute value of the operand's (`AbsFloat.decode_value`), with `.ftz` `+0` for a subnormal operand of either sign; `abs.f32` of a NaN is some NaN, the oracle's choice; `abs.f64` of a positive quiet NaN is that NaN unchanged, as the section says. Against the device (`sm_120`): random programs for the three forms, with guards, `0f` and `0d` constants, bit-size registers, components (`.f32`, as destination without a guard and as source with and without one) and the destination the source, `abs.f64` with no NaN; `scripts/probes/abs-float.py` for each form on 52 operands (both zeros, the smallest and the largest subnormal number and the smallest normal number of either sign, one, minus one, the largest number of either sign, both infinities, quiet and signalling NaNs of either sign with payloads, random bits), and for each form constants (decimal ones among them, and the smallest subnormal numbers), bit-size registers, registers a `mov` of a constant wrote, guards, the destination the source, components as source with and without a guard, and components as destination with and without a guard, at `-O0` and `-O3` (423 cases; `-O3` by hand); recorded in `Tests/Instructions/AbsFloatVectors.lean`. Half-precision `abs` (9.7.4.6) is left to its unit. Refused: `abs.f64` of a negative NaN or of a signalling NaN, at run time (D21: the device makes a signalling NaN quiet, and clears the sign where the assembler knows the operand; the section passes it through unchanged), and a component of a vector register as destination under a guard (D1) |
| 9.7.3.10 | `neg` | `NegFloat.lean` | done | Every form is defined: `neg.f32`, `neg.ftz.f32` and `neg.f64`, the value of the operand with its sign changed (`FVal.neg`), with `.ftz` the operand flushed first; nothing is rounded. A NaN operand gives a NaN the oracle chooses, for both types: the section says "unspecified NaN", and 9.7.3 "NaN payloads are supported" for double precision without a rule. Against the device (`sm_120`): random programs for the three forms, with guards, constants, bit-size registers, the destination as the source and components (`.f32`), a NaN from a register answered as the device gives it; `scripts/probes/neg-float.py` for each form on both zeros, the smallest and largest subnormal numbers with `.ftz` and without, the smallest normal number, one, the largest number, both infinities, quiet and signalling NaNs of either sign with payloads (the device's NaN recorded as an observation, at `-O0` and by hand at `-O3`), constants, bit-size registers, components, guards and the destination as the source; recorded in `Tests/Instructions/NegFloatVectors.lean`. Integer and half-precision `neg` (9.7.1.12, 9.7.4.5) have the opcode; a `neg` naming only a half-precision type stays not defined yet. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.3.11 | `min` | `MinFloat.lean` | done | Every form is defined: `min{.ftz}{.NaN}{.xorsign.abs}.f32` with two sources (eight forms), `min{.ftz}{.NaN}{.abs}.f32` with three (eight forms; PTX 8.8, `sm_100`), and `min.f64`, on what it shares with floating-point `max` (`MinMaxFloat.lean`, unchanged). `-0` is less than `+0`, as the semantics block and the Notes say; a NaN result, with `.NaN` or without, is any NaN (the oracle's; the device gives `0x7fffffff` in single precision). The text of `min` differs from that of `max` in wording only (the header names each difference). Against the device (`sm_120`): random programs for both types, each form, guards, constants (`0f`, `0d`), bit-size registers and components (`.f32`); `scripts/probes/min-float.py` (the probe of `max` with the opcode `min`) for each form on every pair of 22 values and, with three sources, every triple of 12 and each of the 22 in each place, `.ftz` on subnormal sources, constants (also decimal), bit-size registers, guards, the section's `@p min.ftz.f32 z,z,x;` and components, with `-O0` (and once by hand with `-O3`: the same but for the NaN of `min(x, x)`), and `ptxas` on ten versions and seven targets; the `-O0` results recorded in `Tests/Instructions/MinFloatVectors.lean`. `min.f64` on `sm_13` is from the spec only. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.3.12 | `max` | `MaxFloat.lean` | done | Every form is defined: `max{.ftz}{.NaN}{.xorsign.abs}.f32` with two sources (eight forms), `max{.ftz}{.NaN}{.abs}.f32` with three (eight forms; PTX 8.8, `sm_100`), and `max.f64`. What `min` (9.7.3.11) shares is in `MinMaxFloat.lean`, with the direction as a parameter. `+0` is greater than `-0`, as the semantics block and the Notes say; a NaN result, with `.NaN` or without, is any NaN (the oracle's): the spec gives no encoding of a single-precision canonical NaN (the device gives `0x7fffffff`). Against the device (`sm_120`): random programs for both types, each form, guards, constants, bit-size registers and components (`.f32`); `scripts/probes/max-float.py` for each form on every pair of 22 values (zeros, subnormal, normal, largest numbers, infinities, quiet and signalling NaNs with payloads, of either sign) and, with three sources, every triple of 12 and each of the 22 in each place, `.ftz` on subnormal sources, constants, bit-size registers, guards and components, with `-O0` (and once by hand with `-O3`: the same but for the NaN of `max(x, x)`), and `ptxas` on ten versions and seven targets; the `-O0` results recorded in `Tests/Instructions/MaxFloatVectors.lean`. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.3.13 | `rcp` | `Rcp.lean` | done | Every form is defined: `rcp.rnd{.ftz}.f32` and `rcp.rnd.f64`, the exact reciprocal rounded once in the mode named, with the table of the section for special operands; `rcp.approx{.ftz}.f32` as the set of results within one unit in the last place of the exact reciprocal (`withinUlps`, with `.ftz` `withinUlpsFtz`), which the oracle chooses among, as the pilot had it. The modifiers are taken only in the order of the syntax (`STRICTER` where `ptxas` takes others). Against the device (`sm_120`, `ptxas -O0`): random programs for the fourteen forms, with guards, constants, bit-size registers and components (`.f32`), the approximate result read from the device's log; `scripts/probes/rcp.py` for each form on exact reciprocals, reciprocals nearest a midpoint and nearest a number of the format (in single precision the nearest among all significands of a binade, in double precision among those at the ends of a binade), the ends of the format (reciprocals beyond it, at `2^128`, subnormal), subnormal operands with `.ftz` and without, zeros, infinities, NaNs, and for seven forms constants, bit-size registers, guards and, for six, components as destination and as the source, with and without a guard; recorded in `Tests/Instructions/RcpResults.lean`; the pilot's table `Tests/Instructions/RcpVectors.lean` stays; `rcp.approx` on all 2^32 operands by hand (`scripts/probes/rcp-exhaustive.c`). Refused: a component of a vector register as destination under a guard (D1), in the eleven forms that take a component; `rcp.approx.ftz.f64`, which is 9.7.3.14. `rcp.{rz,rm,rp}.f64` with a component as an operand is invalid: `ptxas` takes none |
| 9.7.3.14 | `rcp.approx.ftz.f64` | | open | a bound |
| 9.7.3.15 | `sqrt` | `Sqrt.lean` | done | Every form is defined: `sqrt.rnd{.ftz}.f32` and `sqrt.rnd.f64`, the root rounded once in the mode named (`FloatFormat.sqrt`), with the table of the section for special operands; `sqrt.approx{.ftz}.f32` as the set of results within the relative error 2^-23 of the exact root, which the oracle chooses among (`withinRel` in `Floats.lean`). Against the device (`sm_120`): random programs for the fourteen forms, with guards, constants, bit-size registers and components (`.f32`), the approximate result read from the device's log; `scripts/probes/sqrt.py` for each form on perfect squares, roots just beside numbers of the format and midpoints, the ends of the format, subnormal operands with `.ftz` and without, zeros, infinities, negative numbers, NaNs, and for six forms constants, bit-size registers and guards, for five of them (not `sqrt.rm.f64`) components; recorded in `Tests/Instructions/SqrtVectors.lean`; `sqrt.approx` on all 2^32 operands by hand, assembled by `ptxas -O0` (`scripts/probes/sqrt-exhaustive.c`). Refused: a component of a vector register as destination under a guard (D1), in the eleven forms that take a component. `sqrt.{rz,rm,rp}.f64` with a component as an operand is invalid: `ptxas` takes none |
| 9.7.3.16 | `rsqrt` | `Rsqrt.lean` | done | Every form is defined, as a set of results the oracle chooses among, with the table of the section for special operands: `rsqrt.approx{.ftz}.f32` within the relative error `1.071773462537 * 2^-23` of `1/√x`, the least rational of twelve decimals not below the spec's `2^-22.9` (`withinRel` with `recipRootCut`, tested exactly as `(1 - e)^2 ≤ r^2 x ≤ (1 + e)^2`); `rsqrt.approx.f64` **without a bound**: the section bounds `.f32` only, so for a positive finite number any positive finite result, and a proof gets no error bound from this form (use `sqrt.rn.f64` with `rcp.rn.f64` or `div.rn.f64`); the device's largest relative error, `0.508 * 2^-52` on 2^28 operands, is an observation and not part of the model. Against the device (`sm_120`): random programs for the three forms, with guards, `0f` and `0d` constants, bit-size registers and components (`.f32`), the result read from the device's log; `scripts/probes/rsqrt.py` for each form on powers of four and their neighbours, the ends of the format, subnormal operands with `.ftz` and without, zeros, infinities, negative numbers, NaNs, 2,000 more positive `.f64` operands, constants (decimal ones too), bit-size registers, guards and components; recorded in `Tests/Instructions/RsqrtVectors.lean`; `rsqrt.approx{.ftz}.f32` on all 2^32 operands by hand, assembled by `ptxas -O0` (`scripts/probes/rsqrt-exhaustive.c`: every result allowed, the largest error 0.976 of the bound), and `.f64` on 2^28 operands (within `0.508 * 2^-52`). Refused: a component of a vector register as destination under a guard (D1), in the three forms. `rsqrt.approx.ftz.f64` is 9.7.3.17, not defined yet |
| 9.7.3.17 | `rsqrt.approx.ftz.f64` | | open | a bound |
| 9.7.3.18 | `sin` | | open | a bound |
| 9.7.3.19 | `cos` | | open | a bound |
| 9.7.3.20 | `lg2` | | open | a bound |
| 9.7.3.21 | `ex2` | `Ex2.lean` | done | Every form is defined: `ex2.approx{.ftz}.f32`, as the set of results within two units in the last place of the correctly rounded `2^a` (to nearest; the unit the larger of the one there and the one at the result, `withinUlpsOf` in `Floats.lean`), with the table of the section for the special operands. `2^a` is enclosed in integer arithmetic (`Enclosure.lean`, shared, for `tanh` too; at most `2^-88` wide relative on every argument the tests run), and a result is allowed if it is within the bound of a value of the format between the rounded ends; that the enclosure holds `2^a` is a proof owed to the library over the reals. The enclosure is checked against Python's `decimal` on 1,050 arguments of `2^a` and 111 of `e^x` (`Tests/Instructions/Ex2Enclosure.lean`, `scripts/probes/ex2-enclosure-vectors.py`). Against the device (`sm_120`): random programs for both forms, with guards, constants, bit-size registers and components, the result read from the device's log; `scripts/probes/ex2.py` for both forms on 1,530 operands (a grid of quarters from -150 to 128, the edges at 128, -126, -149 and -150, tiny operands, zeros, infinities, NaNs, random ones), constants, bit-size registers, components and guards; recorded in `Tests/Instructions/Ex2Vectors.lean`; both forms on all 2^32 operands by hand, assembled by `ptxas -O0` (`scripts/probes/ex2-exhaustive.c`): every result allowed. Half-precision `ex2` (9.7.4.10) is left to its unit. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.3.22 | `tanh` | `Tanh.lean` | done | Every form is defined: `tanh.approx.f32`, as the set of numbers of the sign of `a` within `2^-11` of `tanh a`, relative to it, with the table of the section for the special operands; subnormal operands are numbers like any other. `tanh a` is enclosed in integer arithmetic (`Enclosure.tanh`, added to the group's `Enclosure.lean`: the series below `2^-16`, `e^(2x)` up to 32, cut off at 1 beyond; less than `2^-66` wide relative on every argument the tests run and on 49,276 measured by `scripts/probes/tanh-width.lean`), and a result is allowed if it is within the bound of a point of the enclosure, the point 1 left out as `tanh a < 1`; that the enclosure holds `tanh a` is a proof owed to the library over the reals. The enclosure is checked on 875 arguments (`Tests/Instructions/TanhEnclosure.lean`, `scripts/probes/tanh-enclosure-vectors.py`): 823 below 400 against `mpmath` at 2,000 bits, itself checked against `decimal`, and 52 from 400 on against `[1 - 2^-1150, 1]`, which holds `tanh a` as `tanh` grows and is below 1. Against the device (`sm_120`): random programs, with guards, constants, bit-size registers and components, the result read from the device's log; `scripts/probes/tanh.py` on 1,011 operands (grids, powers of two, the edges near 1 and of the subnormal numbers, the changes of branch, far out, zeros, infinities, NaNs, random ones), constants, bit-size registers, components and guards; recorded in `Tests/Instructions/TanhVectors.lean`; all 2^32 operands by hand, assembled by `ptxas -O0` (`scripts/probes/tanh-exhaustive.c`): every result allowed, the largest relative error `2^-16.46`. PTX 7.0 and `sm_75` (feature row; `gating.py` on its grid of 18 versions and 9 targets, the others from the spec). Half-precision `tanh` (9.7.4.9) is left to its unit. Refused: a component of a vector register as destination under a guard (D1) |

### 9.7.4 Half-precision floating point

As 9.7.3, in each element of a packed type.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.4.1 | `add` | `AddHalf.lean` | part | |
| 9.7.4.2 | `sub` | | open | |
| 9.7.4.3 | `mul` | `MulHalf.lean` | part | |
| 9.7.4.4 | `fma` | | open | |
| 9.7.4.5 | `neg` | | open | |
| 9.7.4.6 | `abs` | | open | |
| 9.7.4.7 | `min` | | open | |
| 9.7.4.8 | `max` | | open | |
| 9.7.4.9 | `tanh` | | open | a bound |
| 9.7.4.10 | `ex2` | | open | a bound |

### 9.7.5 Mixed-precision floating point

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.5.1 | `add` | `AddMixed.lean` | part | |
| 9.7.5.2 | `sub` | | open | |
| 9.7.5.3 | `fma` | | open | |
| 9.7.5.4 | `mul` | | open | |

### 9.7.6 Alternate floating-point formats

The first unit writes the numbers of the formats (`.e4m3` and the like), outside the core
or as an addition to `Core/Float` that changes nothing there.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.6.1 | `add` | | open | |
| 9.7.6.2 | `sub` | | open | |
| 9.7.6.3 | `mul` | | open | |
| 9.7.6.4 | `fma` | | open | |

### 9.7.7 and 9.7.8 Comparison and selection

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.7.1 | `set` | `SetCompare.lean` (`Set.lean` is the table of the instruction set) | done | Every form of the first two lines of the syntax is defined: each comparison with each source type the Notes give it (those of `setp`, `Setp.cmpsOf` and `Setp.holds`), `.ftz` with `.f32` sources, the destination types `.u32` and `.s32` (`0xffffffff` where `BoolOp(t, c)` holds, 0 where not) and `.f32` (1.0 and 0), the three Boolean operators with `c`, `!c` or a constant; the destination a 32-bit register or a component compatible with the destination type (a wider register is not a destination, and `ptxas` agrees); the modifiers in the order of the syntax (another order, which `ptxas` takes, is not PTX: `STRICTER`). `set` writes all ones or 1.0 exactly where `setp` with the same comparison, type and sources gives true: proved (`SetCompare.value_eq_true_iff_setp`) and run side by side on the device in every case of the probe. The packed types `.u16x2`, `.s16x2`, `.u8x4`, `.s8x4` are defined from the spec only (PTX 9.4, `sm_107f`, which the `ptxas` at hand does not know; feature rows, and `scripts/probes/gating.py`), `lo`, `ls`, `hi`, `hs` with the unsigned ones only. Against the device: random programs for every comparison, source type and destination type; `scripts/probes/set.py` with every pair of the edges of the source type for each of the ninety-six forms and the three destination types, every pair of three edges with each Boolean operator and `c` true, false and complemented, constants as `c`, `a` and `b`, registers of the other types and components as sources, components and source registers as destination, guards with every source and destination type, the examples of the section (31,025 cases, the same with `-O3`); recorded in `Tests/Instructions/SetVectors.lean` (29,279 rows). Refused: a constant third source whose low 32 bits are zero and that is not zero (D4, as with `setp`); a guard with the destination type `.f32` or a 16-bit source type, where the device changes the destination when the guard does not hold (D27); a component as destination under a guard (D1). The half-precision forms are 9.7.8.1 |
| 9.7.7.2 | `setp` | `Setp.lean` | done | Every form is defined: each comparison with each type the Notes give it (`lo`, `ls`, `hi`, `hs` unsigned only, `eq` and `ne` for the bit types, the unordered ones, `num` and `nan` for `.f32` and `.f64`), `.ftz` with `.f32`, the three Boolean operators with `c`, `!c` or a constant, one destination, the pair and the bit bucket for one of them; the modifiers in the order of the syntax (another order, which `ptxas` takes, is not PTX: `STRICTER`). Against the device: random programs for every type and comparison; `scripts/probes/setp.py` for each of the ninety-six forms at every pair of the edges of the type (zeros, subnormal numbers, infinities, quiet and signalling NaNs for `.f32` and `.f64`), each operator with each kind of `c`, every shape of destination, constants, registers of the other types of the size, components, guards; recorded in `Tests/Instructions/SetpVectors.lean`. Refused: a constant third source whose low 32 bits are zero and that is not zero (D4), a guard with the bit bucket first (A11), the same register as both destinations (the section does not say which result it holds; the device gives the first). The half-precision types are 9.7.8.2 |
| 9.7.7.3 | `selp` | `Selp.lean` | done | The eleven types are defined, `.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, `.f32` and `.f64`, but for the refusal below: `d` gets the bits of `a` where `c` is true and those of `b` where it is false, for `.f32` and `.f64` bit for bit (NaN payloads, signed zeros, subnormal numbers); `d`, `a` and `b` are registers of a type compatible with the instruction type (5.2.1), components of one, and as `a` and `b` constants of the type; `c` is a predicate register or an integer constant, true if it is not zero. The group's file `CompareSelect.lean` is new: the eleven types (`types`) and the form of a selection (`Select`, with the type of `c` as a parameter, for `selp` and `slct`). Against the device: random programs for the eleven types, with registers of the types each takes, components, constants as `a`, `b` and `c`, and guards; `scripts/probes/selp.py` for each type with its values (for `.f32` and `.f64`, and as bits for `.b32` and `.b64`, NaNs with payloads and of either sign, signed zeros, subnormal numbers, infinities) as `a` and as `b`, from registers and as constants, constants outside the type, double and decimal constants with `.f32`, eleven constants as `c` (among them ones whose low 32 bits are zero), registers of every type each takes, components as sources, sources written by a floating-point instruction before an integer type and by an integer one before `.f32` and `.f64`, guards, the destination as a source, and components of a `.v2` register as destination; nothing but D1 differs from the section, also with the optimizer on. `Tests/Instructions/SelpVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with guarded `selp` end in the same state in the model and on the device, but a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1). Invalid where `ptxas` takes more than the spec (`STRICTER`): `!p` as `c`, an `.f16x2` register with `.u32` and `.s32`, a single constant with `.f64`, `g+4` and names of functions as `a` or `b` |
| 9.7.7.4 | `slct` | `Slct.lean` | done | Every form is defined: the eleven `.dtype` with `.s32`, `.f32` and `.ftz .f32` as the second type; `d` gets the bits of `a` where `c >= 0` and those of `b` where not, bit for bit whatever `.dtype` is (NaN payloads, signed zeros, subnormal numbers). `c >= 0` is the comparison `ge` of `setp` with zero: the signed value for `.s32`; for `.f32` ordered, so that every NaN selects `b`, both zeros select `a`, a negative subnormal number selects `b`, and with `.ftz` it is flushed to -0 and selects `a`. `slct{.ftz}.dtype.ct` gives what `setp.ge{.ftz}.ct p, c, 0; selp.dtype d, a, b, p` gives, `.ftz` on both or on neither (with `.ftz`, a negative subnormal `c` selects `a`, and `setp.ge.f32` without `.ftz` gives false there): proved (`Slct.value_eq_selp`), and the two side by side in a kernel of the tests, `slct.ftz` beside `setp.ge.ftz`. The operands: `d`, `a` and `b` are read and written as the bit-size type of the width of `.dtype` ("treated as a bitsize type"), and are the registers of that width that `ptxas` takes: a type compatible with `.dtype` (5.2.1), and `.f16x2` with `.u32` and `.s32`; `ptxas` refuses the others (`.f32` with `.u32`, `.f16` with `.u16`, …), and the decoder follows it. A wider or narrower register is not a destination. Components, and as `a` and `b` constants of `.dtype`; `c` a register compatible with the second type, a component, or a constant of it. The sentence on `sm_1x` is outside the range of the project. Against the device: random programs for each `.dtype` and second type, with registers of the fuzzer's pool (no `.f16` or `.f16x2`), components, constants as `a`, `b` and `c`, and guards; `scripts/probes/slct.py` (8,983 cases, the same with `-O3` but for D30) with every value of the list of `c` (twenty-two for `.f32`: every NaN kind of either sign, both zeros, both infinities, the smallest and the largest subnormal and the smallest normal number of either sign), the values of each `.dtype` as `a` and `b`, constants, registers of each type taken, components as sources and destination, every `.dtype` with each second type under four guards over the values before `0x5a5a5a5a`, `0x80000000`, `0x8000`, `0x3f800000`, `0x5a5a5a5a5a5a5a5a` and `0x8000000000000000` cut to the type (six distinct for 64 bits, five for 32, three for 16) (no write where the guard does not hold, unlike `set`, D27; `slct.py --sass` shows the guard on what the assembler emits), the destination as `a`, `b` and `c`, and the examples of the section; recorded in `Tests/Instructions/SlctVectors.lean` (4,754 rows). Refused: a component of a vector register as destination under a guard (D1). With the optimizer only, `slct.s32.s32` with a constant `c` near the sign bit selects the other source (D30), outside the model. Invalid where `ptxas` takes more than the spec (`STRICTER`): `.ftz` after `.dtype` or the second type, a single constant with `.f64`, `g+4` and names of functions as `a`, `b` or `c` |
| 9.7.8.1 | half precision `set` | | open | |
| 9.7.8.2 | half precision `setp` | | open | |

### 9.7.9 Logic and shift

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.9.1 | `and` | `And.lean` | done | Every form is defined: `.pred`, `.b16`, `.b32` and `.b64`. What the group shares is in `LogicShift.lean`: its types, the rule for its operands, and the form with two sources of its type. Against the device: random programs for the four types; `scripts/probes/and.py` for bit patterns of each type, registers of every type of the size, constants as either source and as both (integers, also negative and wider than the type, floating-point ones with `.b32` and `.b64`, and for `.pred` twelve constants read as true or false), guards, and components of a `.v2` register as destination. `Tests/Instructions/AndVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe and with the model by the random programs only. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.9.2 | `or` | `Or.lean` | done | Every form is defined: `.pred`, `.b16`, `.b32` and `.b64`, with the form of the group (`LogicShift.lean`, which is not changed). Against the device: random programs for the four types; `scripts/probes/or.py` for bit patterns of each type, registers of every type of the size, the destination as a source, constants as either source and as both (integers, also negative and wider than the type, floating-point ones with `.b32` and `.b64`, and for `.pred` twelve constants read as true or false), guards, and components of a `.v2` and of a `.v4` register as destination. `Tests/Instructions/OrVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe; with the model, `or` under a guard is compared by the random programs only, on the registers at the end of a program, and a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.9.3 | `xor` | `Xor.lean` | done | Every form is defined: `.pred`, `.b16`, `.b32` and `.b64`, with the form, decoder and program the group shares (`LogicShift.lean`, unchanged). Against the device: random programs for the four types, with the registers they declare (none is `.f16` or `.f16x2`); `scripts/probes/xor.py` for bit patterns of each type, registers of every type of the size, one register as destination and both sources, constants as either source and as both (integers, also negative and wider than the type, floating-point ones with `.b32` and `.b64`, and for `.pred` twelve constants read as true or false), guards, and components of a `.v2` register as destination. `Tests/Instructions/XorVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them. A guard that does not hold: the probe compares the device with the spec; the model is compared with the device by the random programs only, which have `xor` under guards and do not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.9.4 | `not` | `Not.lean` | done | Every form is defined: `.pred`, `.b16`, `.b32` and `.b64`. The form with one source of its type (`Unary`) is added to `LogicShift.lean`, for `not` and `cnot`. Against the device: random programs for the four types; `scripts/probes/not.py` for bit patterns of each type, registers of every type of the size, constants (integers, also negative and wider than the type, floating-point ones with `.b32` and `.b64`, and for `.pred` twelve constants read as true or false), guards, and components of a `.v2` register as destination. `Tests/Instructions/NotVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with guarded `not` end in the same state in the model and on the device, but a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.9.5 | `cnot` | `Cnot.lean` | done | Every form is defined: `.b16`, `.b32` and `.b64` (there is no `.pred`), with the form with one source of the group (`LogicShift.Unary`, which is not changed): 1 in the width of the type where every bit of the source is clear, and 0 otherwise. Against the device: random programs for the three types, with registers of the types the fuzzer's pools have (no `.f16`, no `.f16x2`), constants (zero among them) and guards, and one time in three a second `cnot` whose source is the destination of the first (what that source held is not recorded); `scripts/probes/cnot.py` for zero and bit patterns of each type, among them ones that are zero in the type and not above it, registers of every type of the size with zero, a value that is not, and the sign bit alone (a negative zero of the floating-point types, which is not zero as bits), constants (integers, also negative, wider than the type and zero once cut, floating-point ones with `.b32` and `.b64`, `0.0` and `-0.0` among them), guards with a source that is zero and one that is not, components of a `.v2` register as destination, and the destination as the source; the whole destination is read back, and where it is not the source it held a value other than 0 and 1 before. `Tests/Instructions/CnotVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with guarded `cnot` end in the same state in the model and on the device, but a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.9.6 | `lop3` | `Lop3.lean` | done | Every form is defined: `lop3.b32`, and `lop3.and.b32` and `lop3.or.b32` with the pair `d\|p` and with `_\|p`. A form of its own; it uses `typeOf` and `operands` of `LogicShift.lean`, which is not changed. Against the device: random programs for both forms, with tables drawn at random from the 256, registers and components of the vector register and constants as sources, a component as destination without `.BoolOp`, the bit bucket, `q` a register or a constant, and guards; `scripts/probes/lop3.py` for every one of the 256 tables, each with three triples of sources, `immLut` written seven other ways, registers of `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`, constants as each source and as all three (integers, also negative and wider than 32 bits, `WARP_SZ`, `0f` constants), the destination as a source, guards, components of a `.v2` register as destination, and with `.BoolOp` `d` zero and not zero, `q` true and false, `p` itself as `q`, twelve constants as `q`, and the bit bucket, reading back `d` and `p`. `Tests/Instructions/Lop3Vectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with a guarded `lop3` end in the same state in the model and on the device, but a program does not record whether a guard held. Versions and targets: `scripts/probes/lop3-targets.py` asks `ptxas` both forms under six versions and eight targets (named in the module, assembled for `sm_120`), and the model gives the same. Refused: a component of a vector register as destination under a guard (D1). Invalid where `ptxas` takes more than the spec (`STRICTER`): `.BoolOp` after the type (`lop3.b32.and`), the bit bucket without `.BoolOp`, `immLut` outside 0 to 255, `!q`, `g+4` and names of functions as sources |
| 9.7.9.7 | `shf` | `Shf.lean` | done | Every form is defined: `shf.l.clamp.b32`, `shf.l.wrap.b32`, `shf.r.clamp.b32` and `shf.r.wrap.b32`, with a form of its own (`Shf.lean`; of `LogicShift.lean`, which is not changed, it uses the rule for operands, for `d`, `a` and `b`); the shift amount `c` is read as `.u32`, as `ptxas` asks (no `.f32` or `.f16x2` register, no floating-point constant). The code of the section is the definition, a shift of 32 bits by 32 giving 0, and a test checks it against the description (the 64-bit `b:a` shifted). Feature row: `shf` from PTX 3.1 on `sm_32` and higher, asked of `ptxas` for PTX 9.2 and `sm_120` only. Against the device: random programs for the four forms; `scripts/probes/shf.py` for the edges of the shift amount (0, 1, 15, 16, 31, 32, 33, 48, 63, 64, 65, 256, 287, 0x7FFFFFFF, 0x80000000, 0x80000020, 0xFFFFFFE0, 0xFFFFFFFF) from a register and as a constant in each direction and mode, constants for `c` that are negative or wider than 32 bits and `WARP_SZ`, constants as `a` and `b` (integers, also negative and wider, and `0f...`), registers of `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2` as `d`, `a` and `b` and of `.b32`, `.u32` and `.s32` as `c`, rotates, the destination as each source, components of a vector register as sources and as destination, and guards. `Tests/Instructions/ShfVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with guarded `shf` end in the same state in the model and on the device, but a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1) |
| 9.7.9.8 | `shl` | `Shl.lean` | done | The three types are defined, `.b16`, `.b32` and `.b64`, but for the refusals below; the shift amount is a 32-bit register (`.u32`, `.s32`, `.b32`, or a component of one; with `.b64` not `.b32`) or an integer constant, its low 32 bits, read as unsigned, and an amount of the width or more clamped to it, which gives 0. The form of a shift (`Shift`, with `Shift.clamp`) is added to `LogicShift.lean`, for `shl` and `shr`. Against the device: random programs for the three types, with registers and constants as the value and the amount, an amount masked to below 128, and guards; `scripts/probes/shl.py` for each type with the amounts 0, 1, N-1, N, N+1, 2N-1, 2N and edges of 16 and 32 bits up to `0xffffffff`, from a `.u32` register and as constants, constants with bits above 32, negative ones and `WARP_SZ` as the amount, the amount in `.s32` and `.b32` registers and in a component, and in a `.b32` register written by `ld.global.f32` and by `add.f32`, registers of every type of the size as destination and value, constants as the value (integers, also negative and wider than the type, floating-point ones with `.b32` and `.b64`), guards, the destination as the value and as the amount, and components of a `.v2` register as destination. `Tests/Instructions/ShlVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with guarded `shl` end in the same state in the model and on the device, but a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1); `shl.b16` with a constant amount of 2^16 or more as a 32-bit value, which the assembler takes as 16 bits (D16); `shl.b64` with a `.b32` register as the amount, which the assembler converts as a float where a floating-point instruction wrote it (D17) |
| 9.7.9.9 | `shr` | `Shr.lean` | done | The nine types are defined, `.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`, `.s16`, `.s32` and `.s64`, but for the refusals below: the signed types shift in the sign bit, the others zeros; the shift amount is a 32-bit register (`.u32`, `.s32`, `.b32`, or a component of one; with a 64-bit type not `.b32`) or an integer constant, its low 32 bits, read as unsigned, and an amount of the width or more clamped to it, which gives 0, or all ones for a negative value of a signed type. An instance of the form of a shift of `LogicShift.lean` (`Shift`), which is not changed. Against the device: random programs for the nine types, with registers and constants as the value and the amount, an amount masked to below 128, and guards; `scripts/probes/shr.py` for each type with the amounts 0, 1, N-1, N, N+1, 2N-1, 2N and edges of 16 and 32 bits up to `0xffffffff`, for six values of the type, with the sign bit set and not, from a `.u32` register and as constants, constants with bits above 32, negative ones and `WARP_SZ` as the amount, the amount in `.s32` and `.b32` registers and in a component, and in a `.b32` register written by `ld.global.f32` and by `add.f32`, registers of the types of the size that both the decoder and `ptxas` take as destination and value (an `.f16x2` register with `.u32` and `.s32`, which `ptxas` takes and the decoder refuses, was asked of the assembler only, in `instructions.sh`), constants as the value (integers, also negative and wider than the type, floating-point ones with `.b32` and `.b64`), guards, the destination as the value and as the amount, and components of a `.v2` register as destination. `Tests/Instructions/ShrVectors.lean` records what the device gives for the cases in which the instruction is executed and whose form is defined, and the model is checked against them; the cases under a guard that does not hold are compared with the spec by the probe, and not with the model: random programs with guarded `shr` end in the same state in the model and on the device, but a program does not record whether a guard held. Refused: a component of a vector register as destination under a guard (D1); a 16-bit type with a constant amount of 2^16 or more as a 32-bit value, which the assembler takes as 16 bits (D16); a 64-bit type with a `.b32` register as the amount, which the assembler converts as a float where a floating-point instruction wrote it (D17). Invalid where `ptxas` takes more than the spec (`STRICTER`): an `.f16x2` register with `.u32` and `.s32`, `g+4` as either source, and names of functions as the first source |

### 9.7.10 Data movement and conversion

Shared by the memory instructions: `Address.lean` (the address operand, the qualifiers of
an access).

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.10.3 | `mov` | `Mov.lean` | part | |
| 9.7.10.4 | `mov`, packing and unpacking a vector | `Mov.lean` | part | one file with 9.7.10.3 |
| 9.7.10.5 | `shfl` (removed) | `Shfl.lean` | part | decoded, not executed |
| 9.7.10.6 | `shfl.sync` | `Shfl.lean` | part | |
| 9.7.10.7 | `prmt` | | open | |
| 9.7.10.8 | `ld` | `Ld.lean` | part | forms outside: `.mmio`, `.unified`, `.proxy::readonly` |
| 9.7.10.9 | `ld.global.nc` | | open | a load from memory no thread of the launch writes, else undefined (coverage, decision 6) |
| 9.7.10.10 | `ldu` | | later | the promise that the warp agrees is not built (coverage, decision 4) |
| 9.7.10.11 | `st` | `St.lean` | part | forms outside: `.mmio` |
| 9.7.10.12 | `st.async` | | later | |
| 9.7.10.13 | `multimem.st.async` | | outside | memory of other devices |
| 9.7.10.14 | `st.bulk` | | open | `ptxas` takes it from `sm_100` |
| 9.7.10.15 | `multimem.ld_reduce`, `multimem.st`, `multimem.red` | | outside | memory of other devices |
| 9.7.10.16 | `prefetch`, `prefetchu` | | open | no effect; forms outside: `valid_addr` |
| 9.7.10.17 | `applypriority` | | open | no effect |
| 9.7.10.18 | `applypriority.async.bulk` | | later | |
| 9.7.10.19 | `applypriority.async.bulk.tensor` | | later | |
| 9.7.10.20 | `discard` | `Discard.lean` | part | |
| 9.7.10.21 | `createpolicy` | | open | the bits of the result: the oracle |
| 9.7.10.22 | `isspacep` | | open | |
| 9.7.10.23 | `cvta` | | open | |
| 9.7.10.24 | `cvt` | `Cvt.lean` | part | integers only so far |
| 9.7.10.25 | `cvt.pack` | | open | |
| 9.7.10.26 | `mapa` | | open | |
| 9.7.10.27 | `getctarank` | | open | |
| 9.7.10.28.3.1 | `cp.async` | `CpAsync.lean` | part | |
| 9.7.10.28.3.2 | `cp.async.commit_group` | `CpAsync.lean` | part | |
| 9.7.10.28.3.3 | `cp.async.wait_group`, `cp.async.wait_all` | `CpAsync.lean` | part | |
| 9.7.10.28.4.1 | `cp.async.bulk` | `CpAsync.lean` | part | defined: global to the shared memory of the CTA, tracked by an `mbarrier`. Forms outside: a bulk group, `.multicast`, another CTA's `mbarrier`, `.ignore_oob` |
| 9.7.10.28.4.2 | `cp.reduce.async.bulk` | | later | |
| 9.7.10.28.4.3 | `cp.async.bulk.prefetch` | | open | no effect |
| 9.7.10.28.4.4 | `multimem.cp.async.bulk` | | outside | memory of other devices |
| 9.7.10.28.4.5 | `multimem.cp.reduce.async.bulk` | | outside | memory of other devices |
| 9.7.10.28.5.3 | `cp.async.bulk.tensor` | | later | |
| 9.7.10.28.5.4 | `cp.reduce.async.bulk.tensor` | | later | |
| 9.7.10.28.5.5 | `cp.async.bulk.prefetch.tensor` | | later | reads a tensor map |
| 9.7.10.28.6.1 | `cp.async.bulk.commit_group` | | later | bulk groups |
| 9.7.10.28.6.2 | `cp.async.bulk.wait_group` | | later | bulk groups |
| 9.7.10.29 | `tensormap.replace` | | later | |
| 9.7.10.30 | `tensormap.query.alloc_class_large` | | later | |
| 9.7.10.31 | `spcompress` | | open | |
| 9.7.10.32 | `spdecompress` | | open | |

### 9.7.11 Fabric instructions (PTX 9.3)

Not on the test device: `ptxas` of CUDA 13.2 does not know them.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.11.5.1 | `fabric.try_get` | | outside | |
| 9.7.11.5.2 | `fabric.try_put` | | outside | |
| 9.7.11.5.3 | `fabric.try_red` | | outside | |
| 9.7.11.5.4 | `fabric.try_pullred` | | outside | |
| 9.7.11.5.5 | `fabric.submit` | | outside | |
| 9.7.11.5.6 | `fabric.wait` | | outside | |
| 9.7.11.5.7 | `fabric.try_get.async.tensor` | | outside | |
| 9.7.11.5.8 | `fabric.try_put.async.tensor` | | outside | |
| 9.7.11.5.9 | `fabric.try_red.async.tensor` | | outside | |
| 9.7.11.5.10 | `fabric.try_atom` | | outside | |

### 9.7.12 and 9.7.13 Textures and surfaces

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.12.3 | `tex` | | outside | |
| 9.7.12.4 | `tld4` | | outside | |
| 9.7.12.5 | `txq` | | outside | |
| 9.7.12.6 | `istypep` | | outside | |
| 9.7.13.1 | `suld` | | outside | |
| 9.7.13.2 | `sust` | | outside | |
| 9.7.13.3 | `sured` | | outside | |
| 9.7.13.4 | `suq` | | outside | |

### 9.7.14 Control flow

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.14.3 | `bra` | `Bra.lean` | part | forms outside: `.uni` (coverage, decision 4) |
| 9.7.14.4 | `brx.idx` | | open | forms outside: `.uni` |
| 9.7.14.5 | `call` | `Call.lean` | part | forms outside: `.uni` |
| 9.7.14.6 | `ret` | `Ret.lean` | part | |
| 9.7.14.7 | `exit` | `Trap.lean` | part | one file with `trap` |

### 9.7.15 Parallel synchronization and communication

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.15.1 | `bar`, `barrier` | `Bar.lean` | part | forms outside: an aligned barrier under a guard; a count at an unaligned instruction where a lane has exited |
| 9.7.15.2 | `bar.warp.sync` | `Bar.lean` | part | refused so far; readiness with an exited lane in the mask is open (`TODO.md`) |
| 9.7.15.3 | `barrier.cluster` | `Bar.lean` | part | |
| 9.7.15.4 | `membar`, `fence` | `Fence.lean` | part | |
| 9.7.15.5 | `atom` | `Atom.lean` | part | `.add` so far |
| 9.7.15.6 | `red` | | open | |
| 9.7.15.7 | `red.async` | | later | |
| 9.7.15.8 | `multimem.red.async` | | outside | memory of other devices |
| 9.7.15.9 | `vote` (removed) | `Vote.lean` | part | decoded, not executed |
| 9.7.15.10 | `vote.sync` | `Vote.lean` | part | |
| 9.7.15.11 | `match.sync` | | open | |
| 9.7.15.12 | `activemask` | `Activemask.lean` | part | |
| 9.7.15.13 | `redux.sync` | | open | |
| 9.7.15.14 | `griddepcontrol` | | open | no effect, under the assumption that the launch is alone |
| 9.7.15.15 | `elect.sync` | | open | which thread is elected: a probe, or a number the launch lists |
| 9.7.15.16.12 | `mbarrier.init` | `Mbarrier.lean` | part | forms outside in all of 9.7.15.16: `.layout::v1`, an object of another CTA |
| 9.7.15.16.13 | `mbarrier.inval` | `Mbarrier.lean` | part | |
| 9.7.15.16.14 | `mbarrier.expect_tx` | `Mbarrier.lean` | part | |
| 9.7.15.16.15 | `mbarrier.complete_tx` | `Mbarrier.lean` | part | |
| 9.7.15.16.16 | `mbarrier.arrive` | `Mbarrier.lean` | part | |
| 9.7.15.16.17 | `mbarrier.arrive_drop` | `Mbarrier.lean` | part | |
| 9.7.15.16.18 | `cp.async.mbarrier.arrive` | `CpAsync.lean` | part | |
| 9.7.15.16.19 | `mbarrier.test_wait`, `mbarrier.try_wait` | `Mbarrier.lean` | part | |
| 9.7.15.16.20 | `mbarrier.pending_count` | `Mbarrier.lean` | part | |
| 9.7.15.16.21 | `mbarrier.check_layout` | `Mbarrier.lean` | part | |
| 9.7.15.17 | `tensormap.cp_fenceproxy` | | later | |
| 9.7.15.18 | `clusterlaunchcontrol.try_cancel` | | later | a launch would not consist of the threads the core starts |
| 9.7.15.19 | `clusterlaunchcontrol.query_cancel` | | later | |

### 9.7.16 Warp-level matrix multiply-accumulate

Needs the whole warp at one instruction; floating-point results with the bound a launch
lists.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.16.4.3 | `wmma.load` | | open | |
| 9.7.16.4.4 | `wmma.store` | | open | |
| 9.7.16.4.5 | `wmma.mma` | | open | |
| 9.7.16.5.14 | `mma` | `Mma.lean`, `MmaFloat.lean` | part | two forms so far; every shape and type, block scaling. Forms outside: a warp that is not full |
| 9.7.16.5.15 | `ldmatrix` | | open | |
| 9.7.16.5.16 | `stmatrix` | | open | |
| 9.7.16.5.17 | `movmatrix` | | open | |
| 9.7.16.6.3 | `mma.sp`, `mma.sp::ordered_metadata` | | open | |

### 9.7.17 Asynchronous warpgroup-level matrix multiply-accumulate

Not on the test device: `ptxas` takes these for `sm_90a` only. The core has no warpgroup
and no operation in flight that writes registers (coverage, decision 2).

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.17.5.2 | `wgmma.mma_async` | | later | |
| 9.7.17.6.3 | `wgmma.mma_async.sp` | | later | |
| 9.7.17.7.1 | `wgmma.fence` | | later | |
| 9.7.17.7.2 | `wgmma.commit_group` | | later | |
| 9.7.17.7.3 | `wgmma.wait_group` | | later | |

### 9.7.18 TensorCore, fifth generation

Not on the test device: `ptxas` takes these for `sm_100a`. The core has no Tensor Memory
(coverage, decision 3).

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.18.7.1 | `tcgen05.alloc`, `tcgen05.dealloc`, `tcgen05.relinquish_alloc_permit` | | later | |
| 9.7.18.8.3 | `tcgen05.ld` | | later | |
| 9.7.18.8.4 | `tcgen05.st` | | later | |
| 9.7.18.8.5 | `tcgen05.wait` | | later | |
| 9.7.18.9.2 | `tcgen05.cp` | | later | |
| 9.7.18.9.3 | `tcgen05.shift` | | later | |
| 9.7.18.10.10.1 | `tcgen05.mma` | | later | |
| 9.7.18.10.10.2 | `tcgen05.mma.sp` | | later | |
| 9.7.18.10.10.3 | `tcgen05.mma.ws` | | later | |
| 9.7.18.10.10.4 | `tcgen05.mma.ws.sp` | | later | |
| 9.7.18.11.1 | `tcgen05.fence` | | later | |
| 9.7.18.12.1 | `tcgen05.commit` | | later | |

### 9.7.19 Stack manipulation

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.19.1 | `stacksave` | `Stack.lean` | part | |
| 9.7.19.2 | `stackrestore` | `Stack.lean` | part | |
| 9.7.19.3 | `alloca` | `Stack.lean` | part | |

### 9.7.20 Video instructions

Needs registers only. Forms outside in all of them: an operand with a byte selector.

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.20.1.1 | `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` | | open | |
| 9.7.20.1.2 | `vshl`, `vshr` | | open | |
| 9.7.20.1.3 | `vmad` | | open | |
| 9.7.20.1.4 | `vset` | | open | |
| 9.7.20.2.1 | `vadd2`, `vsub2`, `vavrg2`, `vabsdiff2`, `vmin2`, `vmax2` | | open | |
| 9.7.20.2.2 | `vset2` | | open | |
| 9.7.20.2.3 | `vadd4`, `vsub4`, `vavrg4`, `vabsdiff4`, `vmin4`, `vmax4` | | open | |
| 9.7.20.2.4 | `vset4` | | open | |

### 9.7.21 Miscellaneous

| Section | Instruction | File | State | Note |
|---|---|---|---|---|
| 9.7.21.1 | `brkpt` | | outside | a debugger |
| 9.7.21.2 | `nanosleep` | | open | no effect |
| 9.7.21.3 | `pmevent` | | open | no effect |
| 9.7.21.4 | `trap` | `Trap.lean` | part | |
| 9.7.21.5 | `setmaxnreg` | | later | blocks on a pool of the CTA (coverage, decision 3) |
| 9.7.21.6 | `trace.mark` | | open | no effect; forms outside: a metadata label |
