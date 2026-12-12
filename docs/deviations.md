# Where the device and the assembler differ from the spec

The core is formalized from the PTX ISA spec. This note records every case found so far
where the real toolchain does something else than the spec says: the device computes
another value, or the assembler stores another value, gives a construct another meaning,
or fails. Each entry says what the spec says, what was observed, how to reproduce it, and
what the core does about it.

A new case gets an entry here and a probe that reproduces it, so that a later toolkit
that changes the behaviour is noticed.

## Environment

All observations were made with:

| | |
|---|---|
| Spec | PTX ISA 9.5 (`scripts/fetch-spec.sh`) |
| Toolkit | CUDA 13.2; `ptxas` built 2026-03-19, accepts up to `.version 9.2` |
| Device | NVIDIA GeForce RTX 5090 (`sm_120`), driver 610.57.04 |

Nothing here has been checked on another device or toolkit, and nothing has been reported
to NVIDIA.

## What the core does

| Kind of difference | What the core does |
|---|---|
| The device runs a thread at a time the spec does not allow (D5) | The core allows both: it does not fix when a thread runs. |
| The device computes a value the spec does not allow (section 1) | The form is not defined: its decoder answers `unsupported`. Following the spec would make the model wrong about the device, and following the device would make it wrong about the spec. |
| The assembler stores another value or gives another meaning (section 2) | The module is rejected, unless the spec's text contradicts itself and `ptxas` settles it; then the core follows `ptxas`. |
| The assembler accepts what the spec rules out, or is narrower than its text (sections 3, 4) | The core follows the stricter of the two. |
| The optimizer of the assembler gives another value than the device computes at run time (D9 to D13, D19, D28, D30) | Outside the model. The model is of a module assembled without the optimizer, `ptxas -O0` (decided 2026-11-29; `docs/design.md`, 9.1): there the device does what the spec says in each of these cases, and the core defines them as the spec does. |

D14 is the one case so far in which the device does not do what the spec says with
`ptxas -O0` and does with the optimizer on; it is in section 1, and its form is not
defined.

D1 to D8 were found with the optimizer on. They are the same with `ptxas -O0`: every probe
of `scripts/probes/run.sh` that can be assembled alone gives the same bytes without the
optimizer, except the four of D9 to D13 and the NaN of an `fma` the assembler evaluates.

## 1. The device does not do what the spec says

### D1. A guarded write to a component of a vector register, with the guard false

- **Spec.** "Threads with a False guard predicate do nothing" (9.7.14.2), so the
  destination keeps its value.
- **Observed** (2026-11-25). After `@p mov.u32 v.y, 0x99` with `p` false, `v.y` holds the
  value of `v.x`. The same happens for `v.z` and `v.w`, for `add`, and with `@!p`. A scalar
  destination and `v.x` keep their value. With the guard true the write is done as
  written. Seen with `.v4 .u32` and `.v2 .u32` registers.
  - `sub` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q sub.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.u16`, `.u32`,
    `.u64`, `.s16`, `.s32` and `.s64` with a `.v2` register of the type, and for `.u8x4`
    and `.s8x4` with a `.v2 .b32` register (the target `sm_120f`). With the guard true the
    difference is written, and a scalar destination keeps its value where the guard is
    false. So does `v.x`, for the same eight types: the first component is not
    overwritten.
  - integer `add` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q add.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for each of the sixteen forms (`.u16`, `.u32`,
    `.u64`, `.s16`, `.s32`, `.s64`, `.u16x2`, `.s16x2`, `.u8x4`, `.s8x4`, and `.sat` with
    `.u32`, `.s32` and the four packed types) with a `.v2` register of the type, or of
    `.b32` for a packed type (the target `sm_120f` for the forms that need it). With the
    guard true the sum is written to `v.y` and to `v.x`, with the other component kept, and
    with the guard false `v.x` keeps its value. A scalar destination keeps its value where
    the guard is false, also where it is the first source. A `.v4` register was not run in
    this probe.
  - integer `mul` (2026-12-07, with `ptxas -O0` and with the optimizer on):
    `@q mul.mode.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for each of
    the sixteen forms (`.hi` and `.lo` with `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`,
    `.wide` with `.u16`, `.u32`, `.s16`, `.s32`) with a `.v2` register of the type of the
    destination (twice as wide for `.wide`). With the guard true the product is written to
    `v.y` and to `v.x`, with the other component kept, and with the guard false `v.x` keeps
    its value. A scalar destination keeps its value where the guard is false, also where it
    is the first source. A `.v4` register was not run for `mul`.
  - integer `mad` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q mad.mode.t v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`, for each
    of the sixteen forms of `.mode.type` and for `mad.hi.sat.s32`, with a `.v2` register of
    the type of the destination (twice as wide for `.wide`). With the guard true the result
    is written to `v.y` and to `v.x`, with the other component kept, and with the guard
    false `v.x` keeps its value. A scalar destination keeps its value where the guard is
    false, also where it is `a`, `b` or `c`. A `.v4` register was not run for `mad`.
  - `mul24` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q mul24.mode.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for each
    of the four forms (`.hi` and `.lo` with `.u32` and `.s32`) with a `.v2` register of the
    type. With the guard true the result is written to `v.y` and to `v.x`, with the other
    component kept, and with the guard false `v.x` keeps its value. A scalar destination
    keeps its value where the guard is false, also where it is the first source. A `.v4`
    register as destination was not run for `mul24`.
  - `mad24` (2026-12-10, with `ptxas -O0` and with the optimizer on):
    `@q mad24.mode.t v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`, for
    each of the five forms (`.hi` and `.lo` with `.u32` and `.s32`, and `.hi.sat.s32`) with a
    `.v2` register of the type. With the guard true the result is written, with the other
    component kept, and with the guard false `v.x` keeps its value. A scalar destination
    keeps its value where the guard is false, also where it is `c`. A `.v4` register as
    destination under a guard was not run for `mad24`.
  - integer `div` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q div.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for the types
    `.u16`, `.u32`, `.s16` and `.s32` with a `.v2` register of the type. With the guard true
    the quotient is written to `v.y` and to `v.x`, with the other component kept, and with
    the guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false, also where it is the dividend or the divisor. With `.u64` and `.s64`
    `ptxas` takes no component of a vector register as an operand (section 4), so the case
    does not arise. A `.v4` register was not run for `div`.
  - integer `rem` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q rem.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for the types
    `.u16`, `.u32`, `.s16` and `.s32` with a `.v2` register of the type. With the guard true
    the remainder is written to `v.y` and to `v.x`, with the other component kept, and with
    the guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false, also where it is the dividend or the divisor. With `.u64` and `.s64`
    `ptxas` takes no component of a vector register as an operand (section 4), so the case
    does not arise. A `.v4` register was not run for `rem`.
  - floating-point `div` (2026-12-08, with `ptxas -O0`): `@q div.mode.t v.y, a, b` with `q`
    false leaves the value of `v.x` in `v.y`, and so do `v.z` and `v.w` of a `.v4 .f32`
    register, for `div.approx.f32`, `div.approx.ftz.f32`, `div.full.f32`,
    `div.full.ftz.f32` and `div.rn.f32`; for `div.rn.f64` with a `.v2 .f64` register `v.y`
    the same. With the guard true the result is written, and with the guard false `v.x`
    keeps its value. A scalar destination keeps its value where the guard is false, also
    where it is the dividend. With `.rz`, `.rm` and `.rp` `ptxas` takes no component
    (section 4), so the case does not arise there.
  - integer `abs` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q abs.t v.y, a` with `q` false leaves the value of `v.x` in `v.y`, for each of the
    three forms (`.s16`, `.s32`, `.s64`) with a `.v2` register of the type, of the unsigned
    type and of the bit-size type of the size, with a source that is the smallest number of
    the type and one that is not. With the guard true the absolute value is written to
    `v.y` and to `v.x`, with the other component kept, and with the guard false `v.x` keeps
    its value. A scalar destination keeps its value where the guard is false, also where it
    is the source. A `.v4` register was not run for `abs`.
  - integer `neg` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q neg.t v.y, a` with `q` false leaves the value of `v.x` in `v.y`, for each of the
    four forms (`.s16`, `.s32`, `.s64`, `.s8x4`) with a `.v2` register of the type, or of
    `.b32` for `.s8x4` (the target `sm_120f`). With the guard true the negation is written
    to `v.y` and to `v.x`, with the other component kept, and with the guard false `v.x`
    keeps its value. A scalar destination keeps its value where the guard is false, also
    where it is the source. A `.v4` register was not run for `neg`.
  - integer `min` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q min.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for each of the
    thirteen forms (`.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, `.u16x2`, `.s16x2`,
    `.u8x4`, `.s8x4`, and `.relu` with `.s16x2`, `.s32` and `.s8x4`) with a `.v2` register
    of the type, or of `.b32` for a packed type (the target `sm_120f` for `.u8x4` and
    `.s8x4`). With the guard true the minimum is written to `v.y` and to `v.x`, with the
    other component kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is the first
    source. A `.v4` register was not run for `min`.
  - integer `max` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q max.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for each of the
    thirteen forms (`.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, `.u16x2`, `.s16x2`,
    `.u8x4`, `.s8x4`, and `.relu` with `.s16x2`, `.s32` and `.s8x4`) with a `.v2` register
    of the type, or of `.b32` for a packed type (the target `sm_120f` for `.u8x4` and
    `.s8x4`). With the guard true the maximum is written to `v.y` and to `v.x`, with the
    other component kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is the first
    source. A `.v4` register was not run for `max`.
  - `popc` (2026-12-08, with `ptxas -O0` and with the optimizer on): `@q popc.t v.y, a`
    with `q` false leaves the value of `v.x` in `v.y`, for `.b32` and `.b64` with a `.v2`
    register of `.u32`, `.s32` and `.b32` (the destination is `.u32` with either type). With
    each of the three: with the guard true the count is written to `v.y` and to `v.x`,
    with the other component kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is `a`. A `.v4`
    register was not run for `popc`.
  - `clz` (2026-12-08, with `ptxas -O0` and with the optimizer on): `@q clz.t v.y, a`
    with `q` false leaves the value of `v.x` in `v.y`, for `.b32` and `.b64` with a
    `.v2 .u32` register (the destination is `.u32` with both types), with a source that
    is zero and one that is not. With the guard true the count is written to `v.y` and to
    `v.x`, with the other component kept, and with the guard false `v.x` keeps its value.
    A scalar destination keeps its value where the guard is false, also where it is the
    source (`.b32`, with a `.u32`, `.s32` and `.b32` register). A `.v4` register was not
    run for `clz`.
  - `bfind` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q bfind{.shiftamt}.t v.y, a` with `q` false leaves the value of `v.x` in `v.y`, for
    each of the eight forms (`.u32`, `.s32`, `.u64`, `.s64`, with `.shiftamt` and without)
    with a `.v2 .u32` register (the destination is `.u32` with every type), with a source
    that is zero and one that is not. With the guard true the result is written to `v.y`
    and to `v.x`, with the other component kept, and with the guard false `v.x` keeps its
    value. A scalar destination keeps its value where the guard is false, also where it is
    the source (the 32-bit types, with a `.u32`, `.s32` and `.b32` register). Without a
    guard each component of a `.v2` and of a `.v4 .u32` register is written as the section
    says, with the others kept; a `.v4` register under a guard was not run for `bfind`.
  - `brev` (2026-12-09, with `ptxas -O0` and with the optimizer on): `@q brev.t v.c, a`
    with `q` false leaves the value of `v.x` in `v.c`, for `.b32` with `.y` of a `.v2 .u32`
    register and `.y`, `.z` and `.w` of a `.v4 .u32` register, and for `.b64` with `.y` of
    a `.v2 .u64` register (a `.v4` of 64 bits is not a register); the other components keep
    their values. With the guard true the reversed operand is written to each component,
    with the others kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is `a`.
  - `bfe` (2026-12-08, with `ptxas -O0` and with the optimizer on): `@q bfe.t v.y, a, b, c`
    with `q` false leaves the value of `v.x` in `v.y`, for each of the four types (`.u32`,
    `.u64`, `.s32`, `.s64`) with a `.v2` register of the type and of the other integer and
    bit-size types of the size, with `b` and `c` from registers and as constants. With the
    guard true the field is written to `v.y` and to `v.x`, with the other component kept,
    and with the guard false `v.x` keeps its value. A scalar destination keeps its value
    where the guard is false, also where it is `a`, and with the 32-bit types where it is
    `b` or `c`. A `.v4` register was not run for `bfe`.
  - `bfi` (2026-12-09, with `ptxas -O0` and with the optimizer on): `@q bfi.t v.y, a, b, c, d`
    with `q` false leaves the value of `v.x` in `v.y`, for both types (`.b32`, `.b64`) with a
    `.v2` register of the type and of the other fundamental types of the size (`.u32`,
    `.s32`, `.f32`; `.u64`, `.s64`, `.f64`), with `c` and `d` from registers and as
    constants. With the guard true the result is written to `v.y` and to `v.x`, with the
    other component kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is `a` or `b`, and
    with `.b32` where it is `c` or `d`. A `.v4` register was not run for `bfi`.
  - `szext` (2026-12-11, with `ptxas -O0` and with the optimizer on): `@q szext.mode.type
    v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for both modes and both types
    with a `.v2` register of `.b32`, `.u32` and `.s32`, with `a` and `b` from registers and as
    constants. With the guard true the result is written to `v.y` and to `v.x`, with the other
    component kept, and with the guard false `v.x` keeps its value. A scalar destination keeps
    its value where the guard is false, also where it is `a` or `b`. A `.v4` register was not
    run as the destination of `szext`.
  - `bmsk` (2026-12-10, with `ptxas -O0` and with the optimizer on): `@q bmsk.mode.b32 v.y,
    a, b` with `q` false leaves the value of `v.x` in `v.y`, for both modes with a `.v2`
    register of `.b32`, `.u32` and `.s32`, with `a` and `b` from registers and as constants.
    With the guard true the mask is written to `v.y` and to `v.x`, with the other component
    kept, and with the guard false `v.x` keeps its value. A scalar destination keeps its
    value where the guard is false, also where it is `a` or `b`. A `.v4` register was not
    run as the destination of `bmsk`.
  - `sad` (2026-12-10, with `ptxas -O0` and with the optimizer on): `@q sad.t v.y, a, b, c`
    with `q` false leaves the value of `v.x` in `v.y`, for each of the six types (`.u16`,
    `.u32`, `.u64`, `.s16`, `.s32`, `.s64`) with a `.v2` register of the type. With the guard
    true the result is written to `v.y` and to `v.x`, with the other component kept, and with
    the guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false, also where it is `a`, `b` or `c`. A `.v4` register was not run for `sad`.
  - `fns` (2026-12-10, with `ptxas -O0` and with the optimizer on):
    `@q fns.b32 v.y, mask, base, offset` with `q` false leaves the value of `v.x` in `v.y`,
    with a `.v2 .b32` register, for two triples of sources in registers. With the guard true
    the result is written to `v.y` and to `v.x`, with the other component kept, and with the
    guard false `v.x` keeps its value. A scalar destination keeps its value where the guard
    is false. A `.v4` register was not run for `fns`.
  - `dp4a` (2026-12-10, with `ptxas -O0` and with the optimizer on):
    `@q dp4a.atype.btype v.c, a, b, c` with `q` false leaves the value of `v.x` in `v.c`, for
    each of the four forms, with `v.c` each of `.y` of a `.v2 .s32` register and `.y`, `.z`,
    `.w` of a `.v4 .u32` register; the other components keep their values, `v.x` among them.
    With the guard true the result is written to `v.c` and the other components keep their
    values. A scalar destination keeps its value where the guard is false, also where it is
    `a`, `b` or `c`.
  - `dp2a` (2026-12-11, with `ptxas -O0` and with the optimizer on):
    `@q dp2a.mode.atype.btype v.c, a, b, c` with `q` false leaves the value of `v.x` in `v.c`,
    for each of the eight forms (`.lo` and `.hi`, each with the four pairs of types), with
    `v.c` each of `.y` of a `.v2 .s32` register and `.y`, `.z`, `.w` of a `.v4 .u32` register;
    the other components keep their values, `v.x` among them. With the guard true the result
    is written to `v.c` and the other components keep their values. A scalar destination
    keeps its value where the guard is false, also where it is `a`, `b` or `c`.
  - `addc` (2026-12-11, with `ptxas -O0` and with the optimizer on): `@q addc.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for each of the four types (`.u32`,
    `.s32`, `.u64`, `.s64`), with the flag 0 and 1 before, with `v.y` each of `.y` of a
    `.v2 .s32` register and `.y`, `.z`, `.w` of a `.v4 .u32` register (32 bits), and `.y`
    of a `.v2 .u64` and of a `.v2 .s64` register (64 bits); the flag and the other
    components keep their values, `v.x` among them. `addc.cc` and `add.cc` (9.7.2.1) do
    what the spec says in the same cases: the component keeps its value. With the guard
    true the sum is written to the component and the other components keep their values. A
    scalar destination keeps its value where the guard is false, also where it is `a` or
    `b`.
  - floating-point `add` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q add.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for `add.rn.f32`,
    `add.rz.ftz.f32`, `add.sat.f32` and `add.rp.ftz.sat.f32` with a `.v2 .f32` register, and
    in `v.z` and `v.w` of a `.v4 .f32` register with the same four; for `add.rn.f64`,
    `add.rm.f64` and `add.f64` with a `.v2 .f64` register; and for `add.rn.f32x2`,
    `add.rm.ftz.f32x2` and `add.f32x2` with a `.v2 .b64` register. With the guard true the
    sum is written to the component, with the others kept, and with the guard false `v.x`
    keeps its value. A scalar destination keeps its value where the guard is false, also
    where it is the first source.
  - half-precision `add` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q add.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, and in `v.z` and
    `v.w` of a `.v4` register, for `add.rn.f16`, `add.ftz.f16`, `add.sat.f16` and
    `add.rn.ftz.sat.f16` with `.v2` and `.v4` registers of `.f16` and of `.b16`; for
    `add.rn.f16x2`, `add.ftz.f16x2`, `add.sat.f16x2` and `add.rn.ftz.sat.f16x2` with `.v2`
    and `.v4` registers of `.b32` and of `.f16x2`; for `add.rn.bf16` and `add.bf16` with
    `.b16` ones, and for `add.rn.bf16x2` and `add.bf16x2` with `.b32` ones. With the guard
    true the sum is written to the component, with the others kept, and with the guard
    false `v.x` keeps its value. A scalar destination keeps its value where the guard is
    false, also where it is the first source.
  - mixed-precision `add` (2026-12-11, with `ptxas -O0` and with the optimizer on):
    `@q add.t v.y, a, c` with `q` false leaves the value of `v.x` in `v.y`, and in `v.z` and
    `v.w` of a `.v4 .f32` register, for `add.rn.f32.f16`, `add.rz.f32.f16`,
    `add.sat.f32.f16`, `add.rm.f32.bf16`, `add.rp.sat.f32.bf16` and `add.f32.bf16`. With the
    guard true the sum is written to the component, with the others kept, and with the guard
    false `v.x` keeps its value. A scalar destination keeps its value where the guard is
    false, also where it is `c`.
  - mixed-precision `sub` (2026-12-11, with `ptxas -O0` and with the optimizer on): the
    same as mixed-precision `add`, for `sub.rn.f32.f16`, `sub.rz.f32.f16`,
    `sub.sat.f32.f16`, `sub.rm.f32.bf16`, `sub.rp.sat.f32.bf16` and `sub.f32.bf16`: under a
    false guard `v.y`, and `v.z` and `v.w` of a `.v4 .f32` register, get the value of `v.x`,
    which keeps its own; with the guard true the difference is written to the component
    (clamped, with `.sat`), with the others kept.
  - mixed-precision `fma` (2026-12-11, with `ptxas -O0` and with the optimizer on):
    `@q fma.t v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`, and in `v.z`
    and `v.w` of a `.v4 .f32` register, for `fma.rn.f32.f16`, `fma.rz.sat.f32.f16`,
    `fma.rp.f32.f16`, `fma.rm.f32.bf16`, `fma.rp.sat.f32.bf16` and `fma.rn.f32.bf16`. With
    the guard true the result is written to the component, with the others kept, and with
    the guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false, also where it is `c`.
  - half-precision `sub` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q sub.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, and in `v.z` and
    `v.w` of a `.v4` register, for each of the twenty forms of 9.7.4.2: the eight of `.f16`
    with `.v2` and `.v4` registers of `.f16` and of `.b16`, the eight of `.f16x2` with
    `.v2` and `.v4` registers of `.b32` and of `.f16x2`, the two of `.bf16` with `.b16`
    ones and the two of `.bf16x2` with `.b32` ones. With the guard true the difference is
    written to the component (clamped, with `.sat`), with the others kept, and with the
    guard false `v.x` keeps its value. A scalar destination keeps its value where the guard
    is false, also where it is the first source.
  - half-precision `fma` (2026-12-10, with `ptxas -O0`): `@q fma.rn.t v.y, a, b, c` with `q`
    false leaves the value of `v.x` in `v.y`, and in `v.z` and `v.w` of a `.v4` register,
    for each of the sixteen forms without `.oob` (`.f16` and `.f16x2` with `.ftz` or not and
    with `.sat`, `.relu` or neither; `.bf16` and `.bf16x2` with `.relu` or not), with `.v2`
    and `.v4` registers of `.f16` and `.b16` (`.f16`), `.b32` and `.f16x2` (`.f16x2`), `.b16`
    (`.bf16`) and `.b32` (`.bf16x2`). With the guard true the result is written to the
    component, with the others kept, and with the guard false `v.x` keeps its value.
  - floating-point `sub` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q sub.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for `sub.rn.f32`,
    `sub.rz.ftz.f32`, `sub.sat.f32`, `sub.rp.ftz.sat.f32` and `sub.rm.f32` with a `.v2 .f32`
    register, and in `v.z` and `v.w` of a `.v4 .f32` register with the same five; for
    `sub.rn.f64`, `sub.rm.f64` and `sub.f64` with a `.v2 .f64` register; and for
    `sub.rn.f32x2`, `sub.rm.ftz.f32x2` and `sub.f32x2` with a `.v2 .b64` register. With the
    guard true the difference is written to the component, with the others kept, and with
    the guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false, also where it is the first source.
  - floating-point `mul` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q mul.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for `mul.rn.f32`,
    `mul.rz.ftz.f32`, `mul.sat.f32`, `mul.rp.ftz.sat.f32` and `mul.f32` with a `.v2 .f32`
    register, and in `v.z` and `v.w` of a `.v4 .f32` register with the same five; for
    `mul.rn.f64`, `mul.rm.f64` and `mul.f64` with a `.v2 .f64` register; and for
    `mul.rn.f32x2`, `mul.rm.ftz.f32x2` and `mul.f32x2` with a `.v2 .b64` register. Each
    component starts with a value of its own, so the value written is that of `v.x`, and not
    of another component. With the guard true the product is written to the component, with
    the others kept, and with the guard false `v.x` keeps its value. A scalar destination
    keeps its value where the guard is false, also where it is the first source.
  - half-precision `mul` (9.7.4.3; 2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q mul.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, and in `v.z` and
    `v.w` of a `.v4` register, for each of the twenty forms of the section: the eight of
    `.f16` with `.v2` and `.v4` registers of `.f16` and of `.b16`, the eight of `.f16x2` with
    `.v2` and `.v4` registers of `.b32` and of `.f16x2`, the two of `.bf16` with `.b16` ones
    and the two of `.bf16x2` with `.b32` ones. With the guard true the product is written to
    the component, with the others kept, and with the guard false `v.x` keeps its value. A
    scalar destination keeps its value where the guard is false, also where it is the first
    source.
  - `fma` (9.7.3.6; 2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q fma.rnd.t v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`, for
    `fma.rn.f32`, `fma.rz.ftz.f32`, `fma.rm.sat.f32` and `fma.rp.ftz.sat.f32` with a
    `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register with the same four;
    for `fma.rn.f64`, `fma.rm.f64` and `fma.rp.f64` with a `.v2 .f64` register; and for
    `fma.rn.f32x2`, `fma.rm.ftz.f32x2` and `fma.rz.f32x2` with a `.v2 .b64` register. With
    the guard true the result is written to the component, with the others kept, and with
    the guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false, also where it is `c`.
  - floating-point `mad` (9.7.3.7; 2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q mad.rnd.t v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`, for
    `mad.rn.f32`, `mad.rz.ftz.f32`, `mad.rm.sat.f32` and `mad.rp.ftz.sat.f32` with a
    `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register with the same four;
    and for `mad.rn.f64`, `mad.rz.f64`, `mad.rm.f64` and `mad.rp.f64` with a `.v2 .f64`
    register. Each component started with a value of its own (`0x11111111`, `0x22222222`,
    `0x33333333`, `0x44444444`, and `0x1111111111111111`, `0x2222222222222222`): the value
    written is that of `v.x`, and the other components keep theirs. With the guard true the
    result is written to the component, with the others kept, and with the guard false `v.x`
    keeps its value. A scalar destination keeps its value where the guard is false, also
    where it is `c`.
  - `sqrt` (2026-12-08, with `ptxas -O0`): `@q sqrt.t v.y, a` with `q` false leaves the value
    of `v.x` in `v.y`, for `sqrt.approx.f32`, `sqrt.approx.ftz.f32`, `sqrt.rn.f32` and
    `sqrt.rp.ftz.f32` with a `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32`
    register with the same four, and for `sqrt.rn.f64` with a `.v2 .f64` register
    (`scripts/probes/sqrt.py`). With the guard true the root is written to the component,
    with the others kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is the source.
    `sqrt.{rz,rm,rp}.f64` takes no component (section 4).
  - floating-point `abs` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q abs.t v.y, a` with `q` false leaves the value of `v.x` in `v.y`, for `abs.f32`,
    `abs.ftz.f32` and `abs.f64` with a `.v2` register of the type, and in `v.z` and `v.w` of
    a `.v4 .f32` register for the two single-precision forms, with each component holding a
    value of its own before (`scripts/probes/abs-float.py`). With the guard true the
    absolute value is written to the component, with the others kept, and with the guard
    false `v.x` keeps its value. A scalar destination keeps its value where the guard is
    false, also where it is the source.
  - half-precision `abs` (9.7.4.6; 2026-12-10, with `ptxas -O0` and with the optimizer on):
    `@q abs.t v.y, a` with `q` false leaves the value of `v.x` in `v.y`, and in `v.z` and
    `v.w` of a `.v4` register, for each of the six forms, with `.v2` and `.v4` registers of
    each type the section lists (`.f16` and `.b16` for the `.f16` forms, `.f16x2` and `.b32`
    for the `.f16x2` forms, `.b16` for `.bf16`, `.b32` for `.bf16x2`), with three operands for
    a scalar type and two for a packed one, each component holding a value of its own before (`scripts/probes/abs-half.py`). With the
    guard true the result is written to the component, with the others kept, and with the
    guard false `v.x` keeps its value. A scalar destination keeps its value where the guard
    is false, also where it is the source.
  - half-precision `tanh` (9.7.4.9; 2026-12-10, with `ptxas -O0` and with the optimizer on):
    the same as half-precision `abs`, for each of the four forms (`tanh.approx.f16`,
    `.f16x2`, `.bf16`, `.bf16x2`), with the cases of `scripts/probes/abs-half.py` for those
    forms run with `tanh.approx` in place of `abs` (`scripts/probes/tanh-half.py`).
  - half-precision `ex2` (9.7.4.10; 2026-12-10, with `ptxas -O0`): `@q ex2.approx.t v.y, a`
    (with `.ftz` for the `.bf16` types) with `q` false leaves the value of `v.x` in `v.y`,
    and in `v.z` and `v.w` of a `.v4` register, for each of the four forms, with `.v2` and
    `.v4` registers of each type the section lists, with three operands for a scalar type
    and two for a packed one, each component holding a value of its own before
    (`scripts/probes/ex2-half.py`). With the guard true a result is written to the
    component, with the others kept, and with the guard false `v.x` keeps its value. A
    scalar destination keeps its value where the guard is false, also where it is the
    source.
  - floating-point `neg` (9.7.3.10; 2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q neg.t v.y, a` with `q` false leaves the value of `v.x` in `v.y`, for `neg.f32` and
    `neg.ftz.f32` with a `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register
    with the same two, and for `neg.f64` with a `.v2 .f64` register; each component had a
    starting value of its own, so the value is that of `v.x` and not the result or the old
    value (`scripts/probes/neg-float.py`). With the guard true the result is written to the
    component, a NaN too, with the others kept, and with the guard false `v.x` keeps its
    value. A scalar destination keeps its value where the guard is false, also where it is
    the source.
  - floating-point `max` (2026-12-08, with `ptxas -O0` and with the optimizer on):
    `@q max.t v.y, a, b` (and with three sources `@q max.t v.y, a, b, c`) with `q` false
    leaves the value of `v.x` in `v.y`, for `max.f32`, `max.ftz.NaN.xorsign.abs.f32`,
    `max.NaN.f32`, the three-source `max.ftz.abs.f32` and `max.NaN.f32` with a `.v2 .f32`
    register, and in `v.z` and `v.w` of a `.v4 .f32` register with the same five; and for
    `max.f64` with a `.v2 .f64` register. The destination started with `0x0d0c0b0a` and
    each other component with a value of its own, and the value the destination gets is
    that of `v.x`; the components that are not the destination keep theirs. With the guard true the maximum is written to the
    component, with the others kept, and with the guard false `v.x` keeps its value. A
    scalar destination keeps its value where the guard is false, also where it is the
    first source.
  - `copysign` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q copysign.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, for
    `copysign.f32` with a `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register,
    and for `copysign.f64` with a `.v2 .f64` register (`scripts/probes/copysign.py`). The
    destination started with `0x0d0c0b0a` and each other component with a value of its own,
    and the value the destination gets is that of `v.x`; the components that are not the
    destination keep theirs. With the guard true the result is written to the component, with
    the others kept, and with the guard false `v.x` keeps its value. A scalar destination keeps
    its value where the guard is false, also where it is `a` or `b`.
  - floating-point `min` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q min.t v.y, a, b` (and with three sources `@q min.t v.y, a, b, c`) with `q` false
    leaves the value of `v.x` in `v.y`, for `min.f32`, `min.ftz.f32`, `min.ftz.NaN.f32`,
    `min.ftz.NaN.xorsign.abs.f32`, `min.NaN.f32`, the three-source `min.ftz.abs.f32` and
    `min.NaN.f32` with a `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register
    with the same seven; and for `min.f64` with a `.v2 .f64` register. The destination started
    with `0x0d0c0b0a` and each other component with a value of its own, and the value the
    destination gets is that of `v.x`; the components that are not the destination keep
    theirs. With the guard true the minimum is written to the component, with the others
    kept, and with the guard false `v.x` keeps its value. A scalar destination keeps its value
    where the guard is false, also where it is the first source (the section's example
    `@p min.ftz.f32 z,z,x;`).
  - half-precision `min` (9.7.4.7; 2026-12-10, with `ptxas -O0`): `@q min.t v.y, a, b` with
    `q` false leaves the value of `v.x` in `v.y`, and in `v.y`, `v.z` and `v.w` of a `.v4`
    register, for each of the 24 forms (`min{.ftz}{.NaN}{.xorsign.abs}.f16` and `.f16x2`,
    `min{.NaN}{.xorsign.abs}.bf16` and `.bf16x2`), with `.v2` and `.v4` registers of `.f16`
    and of `.b16` (`.f16`), of `.b32` and of `.f16x2` (`.f16x2`), of `.b16` (`.bf16`) and of
    `.b32` (`.bf16x2`), on two pairs of sources each (320 cases). With the guard true the
    minimum is written to the component, with the others kept, and with the guard false
    `v.x` keeps its value. A scalar destination keeps its value where the guard is false, also
    where it is the register of a source.
  - half-precision `max` (9.7.4.8; 2026-12-10, with `ptxas -O0`): the same as half-precision
    `min`, for each of the 24 forms (`max{.ftz}{.NaN}{.xorsign.abs}.f16` and `.f16x2`,
    `max{.NaN}{.xorsign.abs}.bf16` and `.bf16x2`), with the same registers and pairs of sources
    (320 cases): `@q max.t v.y, a, b` with `q` false leaves the value of `v.x` in `v.y`, and in
    `v.y`, `v.z` and `v.w` of a `.v4` register. With the guard true the maximum is written to
    the component, with the others kept, and with the guard false `v.x` keeps its value.
  - `rcp` (9.7.3.13; 2026-12-08, with `ptxas -O0`): `@q rcp.t v.y, a` with `q` false leaves
    the value of `v.x` in `v.y`, for `rcp.approx.f32`, `rcp.approx.ftz.f32`, `rcp.rn.f32`,
    `rcp.rz.ftz.f32` and `rcp.rm.f32` with a `.v2 .f32` register, and in `v.z` and `v.w` of a
    `.v4 .f32` register with the same five, and for `rcp.rn.f64` with a `.v2 .f64` register,
    also where the result would be a NaN (`scripts/probes/rcp.py`). Each component starts with
    a value of its own, so the value written is that of `v.x`, and not of another component.
    With the guard true the reciprocal is written to the component, with the others kept, and
    with the guard false `v.x` keeps its value; without a guard the reciprocal is written,
    with the others kept. A scalar destination keeps its value where the guard is false, also
    where it is the source. `rcp.{rz,rm,rp}.f64` takes no component (section 4).
  - `rcp.approx.ftz.f64` (9.7.3.14; 2026-12-10, with `ptxas -O0`): `@q rcp.approx.ftz.f64 v.y, a`
    with `q` false leaves the value of `v.x` in `v.y`, with a `.v2 .f64` register, also where
    the result would be a NaN (`scripts/probes/rcp-approx-ftz-f64.py`). Each component started
    with a value of its own; with the guard true the result is written to the component, with
    the other kept, and with the guard false `v.x` keeps its value; without a guard the result
    is written, with the other kept. A scalar destination keeps its value where the guard is
    false, also where it is the source.
  - `rsqrt.approx.ftz.f64` (9.7.3.17; 2026-12-10, with `ptxas -O0`): `@q rsqrt.approx.ftz.f64
    v.y, a` with `q` false leaves the value of `v.x` in `v.y`, with a `.v2 .f64` register, also
    where the result would be a NaN (`scripts/probes/rsqrt-approx-ftz-f64.py`). Each component
    started with a value of its own; with the guard true the result is written to the
    component, with the other kept, and with the guard false `v.x` keeps its value; without a
    guard the result is written, with the other kept. A scalar destination keeps its value
    where the guard is false, also where it is the source.
  - `rsqrt` (9.7.3.16; 2026-12-08, with `ptxas -O0`): `@q rsqrt.approx.t v.y, a` with `q`
    false leaves the value of `v.x` in `v.y`, for `rsqrt.approx.f32` and
    `rsqrt.approx.ftz.f32` with a `.v2 .f32` register, and in `v.z` or `v.w` of a `.v4 .f32`
    register with the same two, and for `rsqrt.approx.f64` with a `.v2 .f64` register
    (`scripts/probes/rsqrt.py`). Each component started with a value of its own, and only the
    destination changed: the other components keep theirs. With the guard true the result is
    written to the component, with the others kept, and with the guard false `v.x` keeps its
    value. A scalar destination keeps its value where the guard is false, also where it is the
    source.
  - `lg2` (9.7.3.20; 2026-12-09, with `ptxas -O0`): `@q lg2.approx.f32 v.y, a` with `q` false
    leaves the value of `v.x` in `v.y`, for `lg2.approx.f32` and `lg2.approx.ftz.f32` with a
    `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register; each other
    component started with a value of its own (`0x11111111` in `v.x`, `0x22222222` in `v.y`,
    ...), and keeps it (`scripts/probes/lg2.py`). With the guard true the result is written
    to the component, with the others kept, and with the guard false `v.x` keeps its value.
    A scalar destination keeps its value where the guard is false, also where it is the
    source.
  - `ex2` (9.7.3.21; 2026-12-08, with `ptxas -O0`): `@q ex2.approx.f32 v.y, a` with `q` false
    leaves the value of `v.x` in `v.y`, for `ex2.approx.f32` and `ex2.approx.ftz.f32` with a
    `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register; each other
    component started with a value of its own (`0x11111111` in `v.x`, `0x22222222` in `v.y`,
    ...), and keeps it (`scripts/probes/ex2.py`). With the guard true the result is written
    to the component, with the others kept, and with the guard false `v.x` keeps its value.
    A scalar destination keeps its value where the guard is false, also where it is the
    source.
  - `sin` (9.7.3.18; 2026-12-09, with `ptxas -O0`): `@q sin.approx.f32 v.y, a` with `q` false
    leaves the value of `v.x` in `v.y`, for `sin.approx.f32` and `sin.approx.ftz.f32` with a
    `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register; each other
    component started with a value of its own and keeps it (`scripts/probes/sin.py`). With
    the guard true the result is written to the component, with the others kept, and with the
    guard false `v.x` keeps its value. A scalar destination keeps its value where the guard is
    false, also where it is the source.
  - `cos` (9.7.3.19; 2026-12-09, with `ptxas -O0`): `@q cos.approx.f32 v.y, a` with `q` false
    leaves the value of `v.x` in `v.y`, for `cos.approx.f32` and `cos.approx.ftz.f32` with a
    `.v2 .f32` register, and in `v.z` and `v.w` of a `.v4 .f32` register; each other
    component started with a value of its own and keeps it (`scripts/probes/cos.py`). With
    the guard true the result is written to the component, with the others kept, and with the
    guard false `v.x` keeps its value. A scalar destination keeps its value where the guard is
    false, also where it is the source.
  - `tanh` (9.7.3.22; 2026-12-09, with `ptxas -O0`): `@q tanh.approx.f32 v.y, a` with `q`
    false leaves the value of `v.x` in `v.y`, with a `.v2 .f32` register, and in `v.z` and
    `v.w` of a `.v4 .f32` register; each other component started with a value of its own
    (`0x11111111` in `v.x`, `0x22222222` in `v.y`, ...), and keeps it
    (`scripts/probes/tanh.py`). With the guard true the result is written to the component,
    with the others kept, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false, also where it is the source.
  - `selp` (2026-12-08, with `ptxas -O0` and with the optimizer on): `@q selp.t v.y, a, b, c`
    with `q` false leaves the value of `v.x` in `v.y`, for each of the eleven types, with
    `c` true and with `c` false, with a `.v2` register of the type and of each other type
    of the size it takes (`.f16` with `.b16`; `.f32` and `.f16x2` with `.b32`; `.f64` with
    `.b64`; the bit-size one with `.f32` and `.f64`). With a `.v2` register of the type: with the guard
    true the source chosen is written to `v.y` and to `v.x`, and with the guard false
    `v.x` keeps its value. A scalar destination keeps its value where the guard is false
    (registers of the type, also where the register is `b`). A `.v4` register was not run
    for `selp`.
  - `slct` (2026-12-09, with `ptxas -O0` and with the optimizer on):
    `@q slct.dtype.ct v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`, for
    each of the eleven `.dtype` with each second type (`.s32`, `.f32`, `.ftz .f32`), with
    `c` that selects `a` and `c` that selects `b`, with a `.v2` register of the type and of
    each other type of the size it takes (`.u16`, `.s16`, `.f16` with `.b16`; `.u32`, `.s32`,
    `.f32`, `.f16x2` with `.b32`; `.u64`, `.s64`, `.f64` with `.b64`; the other integer and
    the bit-size type with the integer types; the bit-size one with `.f32` and `.f64`): 210
    cases. With a `.v2` register of the type: with the guard true the source chosen is
    written to the component named, `v.y` or `v.x`, and the other keeps its value; with the
    guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false (with every `.dtype` and second
    type, over the values before of the probe cut to the type, and where the register is
    `b` or `c`). A `.v4` register
    was not run for `slct`.
  - `and` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q and.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.b16`, `.b32` and
    `.b64` with a `.v2` register of the bit-size type and of the two integer types of the
    size, and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register. With a
    `.v2` register of the three bit-size types: with the guard true the result is written
    to `v.y` and to `v.x`, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false (registers of the bit-size
    types, and predicates for `and.pred`).
  - `or` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q or.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.b16`, `.b32` and
    `.b64` with a `.v2` register of the bit-size type and of the two integer types of the
    size, and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register. With a
    `.v4` register of the type, for `.b16` and `.b32`: `@q or.t v.z, a, b` and
    `@q or.t v.w, a, b` with `q` false leave the value of `v.x` in the destination, with
    the four components holding four different values before; `v.x` is the same after.
    With a `.v2` register of the three bit-size types: with the guard true the result is
    written to `v.y` and to `v.x`, and with the guard false `v.x` keeps its value. With
    the guard true the result is written to `v.z` and to `v.w` of the `.v4` register. A
    scalar destination keeps its value where the guard is false (registers of the
    bit-size types, and predicates for `or.pred`).
  - `xor` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q xor.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.b16`, `.b32` and
    `.b64` with a `.v2` register of the bit-size type and of the two integer types of the
    size, and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register. With a
    `.v2` register of the three bit-size types: with the guard true the result is written
    to `v.y` and to `v.x`, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false (registers of the bit-size
    types, and predicates for `xor.pred`). A `.v4` register was not run for `xor`.
  - `not` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q not.t v.y, a`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.b16`, `.b32` and
    `.b64` with a `.v2` register of the bit-size type and of the two integer types of the
    size, and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register. With a
    `.v2` register of the three bit-size types: with the guard true the result is written
    to `v.y` and to `v.x`, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false (registers of the bit-size
    types, and predicates for `not.pred`). A `.v4` register was not run for `not`.
  - `cnot` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q cnot.t v.y, a`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.b16`, `.b32` and
    `.b64` with a `.v2` register of the bit-size type and of the two integer types of the
    size, and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register, with a
    source that is zero and one that is not. With a `.v2` register of the three bit-size
    types: with the guard true the result is written to `v.y` and to `v.x`, and with the
    guard false `v.x` keeps its value. A scalar destination keeps its value where the
    guard is false (registers of the bit-size types). A `.v4` register was not run for
    `cnot`.
  - `lop3` (2026-12-07, with `ptxas -O0` and with the optimizer on):
    `@q lop3.b32 v.y, a, b, c, immLut` with `q` false leaves the value of `v.x` in `v.y`,
    with a `.v2 .b32` register for the tables `0x96` and `0xE8`, and with a `.v2` register
    of `.u32`, `.s32` and `.f32` for `0x96`. With a `.v2 .b32` register: with the guard true
    the result is written to `v.y` and to `v.x`, and with the guard false `v.x` keeps its
    value. A scalar destination keeps its value where the guard is false. A `.v4` register
    was not run for `lop3`. The form with `.BoolOp` has no component as destination:
    `ptxas` does not take one in the pair `d|p`.
  - `shf` (2026-12-07, with `ptxas -O0` and with the optimizer on):
    `@q shf.dir.mode.b32 v.y, a, b, c` with `q` false leaves the value of `v.x` in `v.y`,
    in both directions and both modes, with a `.v2` register of the types `.b32`, `.u32`,
    `.s32` and `.f32`. With a `.v2 .b32` register: with the guard true the result is
    written to `v.y` and to `v.x`, with the other component kept, and with the guard false
    `v.x` keeps its value. A scalar destination keeps its value where the guard is false,
    also where it is one of the sources. A `.v4` register was not run for `shf`.
  - `shl` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q shl.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for the types `.b16`, `.b32` and
    `.b64` with a `.v2` register of the bit-size type and of the two integer types of the
    size, and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register. With a
    `.v2` register of the three bit-size types: with the guard true the result is written
    to `v.y` and to `v.x`, and with the guard false `v.x` keeps its value. A scalar
    destination keeps its value where the guard is false (registers of the bit-size
    types, and with `.b32` a `.u32` register that is also the amount). A `.v4` register
    was not run for `shl`.
  - `shr` (2026-12-07, with `ptxas -O0` and with the optimizer on): `@q shr.t v.y, a, b`
    with `q` false leaves the value of `v.x` in `v.y`, for each of the nine types, with a
    `.v2` register of the type and of the other integer and bit-size types of the size,
    and for `.b32` and `.b64` with a `.v2 .f32` and a `.v2 .f64` register. With a `.v2`
    register of the type: with the guard true the result is written to `v.y` and to
    `v.x`, and with the guard false `v.x` keeps its value. A scalar destination keeps its
    value where the guard is false (registers of the type, also where the register is the
    first source, and with the 32-bit types a register that is also the amount). A `.v4`
    register was not run for `shr`.
  - `cvta` (2026-12-09, with `ptxas -O0`): `@q cvta.to.global.u64 v.y, a` with `q` false
    leaves the value of `v.x` in `v.y`, with a `.v2 .u64` register; `v.x` under the same
    guard keeps its value, and without a guard a component is written as written. Only
    `cvta.to.global` was run so; a `.v4` register cannot hold an address.
  - `cvt` (9.7.10.24; between integer types 2026-12-02, with a floating-point type
    2026-12-09, with `ptxas -O0`): `@q cvt.s16.u16 v.w, h` with `q` false leaves the value of
    `v.x` in `v.w`; with a floating-point type `@q cvt... v.y, a` and `v.w` the same, for 23
    forms of every direction (among them `cvt.rn.f32.s32`, `cvt.rzi.s32.f32`,
    `cvt.rni.u16.f32`, `cvt.rzi.s16.f64`, `cvt.f32.f16`, `cvt.rn.f16.f32`, `cvt.f64.f32`,
    `cvt.rn.f32.f64`, `cvt.rni.ftz.f32.f32` and nine forms with `.sat`) with `.v2` and `.v4`
    registers of the type of the destination (`.v2` only for 64 bits). Each component starts
    with a value of its own. With the guard true the result is written, with the others
    kept, and with the guard false `v.x` keeps its value.
- **Not checked.** Other instructions than `mov`, `add` (integer and floating point), `fma`, `sub`, `mul` (integer and floating point), `mad` (integer and floating point), `div` (integer and floating point), `rem`, `abs`, `neg`, `min` and `max` (integer and floating point), half-precision `min` and `max`, `copysign`, `addc`, `popc`, `clz`, `bfind`, `brev`, `fns`, `bfe`, `bfi`, `szext`, `bmsk`, `selp`, `slct`, `and`, `or`, `xor`, `not`, `cnot`,
  `lop3`, `shf`, `shl`, `shr`, `cvta` and `cvt`;
  whether the assembler or the driver's compiler is responsible.
- **Reproduce.** `scripts/probes/component-writes.ptx` (in `scripts/probes/run.sh`),
  bytes 4 and 12. Found by `lake exe instrfuzz`, program 0. For `sub`:
  `scripts/probes/sub.py`, the cases `to a component under a false guard` and
  `to the first component under a false guard`. For integer `mul`: `scripts/probes/mul.py`,
  the cases of the same two names. For integer `mad`: `scripts/probes/mad.py`, the cases of
  the same two names. For `sad`: `scripts/probes/sad.py`, the cases of the same two names.
  For integer `div`: `scripts/probes/div.py`, the cases of
  the same two names. For integer `rem`: `scripts/probes/rem.py`, the cases of
  the same two names. For integer `abs`: `scripts/probes/abs.py`, the cases of
  the same two names. For integer `neg`: `scripts/probes/neg.py`, the cases of
  the same two names. For integer `min`: `scripts/probes/min.py`, the cases of
  the same two names. For integer `add`: `scripts/probes/add.py`, the cases of the same two
  names. For integer `max`: `scripts/probes/max.py`, the cases of
  the same two names. For `popc`: `scripts/probes/popc.py`, the cases of the same two names. For `clz`: `scripts/probes/clz.py`, the cases of the same two
  names. For `bfind`: `scripts/probes/bfind.py`, the cases `to component .y of a .v2 under
  a false guard` and `to component .x of a .v2 under a false guard`. For `brev`: `scripts/probes/brev.py`, the five cases of `DEVIATES`
  (`to .y of .v2 .u32`, `to .y`, `.z` and `.w of .v4 .u32`, `to .y of .v2 .u64`, each
  `under a false guard`) and the cases `to .x of ... under a false guard`. For `bfe`: `scripts/probes/bfe.py`, the cases of the same two names. For `bfi`:
  `scripts/probes/bfi.py`, the cases of the same two names. For `szext`:
  `scripts/probes/szext.py`, the cases of the same two names. For `bmsk`:
  `scripts/probes/bmsk.py`, the cases of the same two names. For `fns`:
  `scripts/probes/fns.py`, the cases of the same two names (D1 in its `DEVIATES`). For `dp4a`:
  `scripts/probes/dp4a.py`, the sixteen cases of `DEVIATES` (`to .y of .v2 .s32`, `to .y`,
  `.z` and `.w of .v4 .u32`, each `under a false guard`, for each form) and the cases
  `to .x of ... under a false guard`. For `dp2a`: `scripts/probes/dp2a.py`, the 32 cases of
  `DEVIATES` (the same four, for each of the eight forms) and the cases `to .x of ... under a
  false guard`. For `addc`: `scripts/probes/addc.py`, the 24 cases of `DEVIATES` (`addc`
  without `.cc`, the components after the first, each `under a false guard`, with the flag
  0 and 1 before) and the cases `to .x of ... under a false guard`. For `selp`:
  `scripts/probes/selp.py`, the cases of the same
  two names. For `slct`: `scripts/probes/slct.py`, the cases `to a component under @q` and
  `to the first component under @q`. For `and`: `scripts/probes/and.py`, the
  cases of the same two names. For `or`: `scripts/probes/or.py`, the cases of the same two
  names and `to the third component of four under a false guard` and
  `to the last component of four under a false guard`. For `xor`: `scripts/probes/xor.py`,
  the cases `to a component under a false guard` and
  `to the first component under a false guard`. For `not`: `scripts/probes/not.py`, the
  cases of the same two names. For `cnot`: `scripts/probes/cnot.py`, the cases of the same
  two names. For `lop3`: `scripts/probes/lop3.py`, the cases
  `to a component under a false guard` and `to the first component under a false guard`.
  For `shf`: `scripts/probes/shf.py`, the cases of the same two names.
  For `shl`: `scripts/probes/shl.py`, the cases of the same two names.
  For `shr`: `scripts/probes/shr.py`, the cases of the same two names.
  For `mul24`: `scripts/probes/mul24.py`, the cases `to a component under a false guard`
  (D1 in its `DEVIATES`) and `to the first component under a false guard`.
  For `mad24`: `scripts/probes/mad24.py`, the cases of the same two names.
  For floating-point `add`: `scripts/probes/add-float.py`, the cases
  `to .y of a .v2 under a false guard`, `to .z of a .v4 under a false guard` and
  `to .w of a .v4 under a false guard` (D1 in its `deviates`). For half-precision `add`:
  `scripts/probes/add-half.py`, the cases `to .y of a .v2 .f16 under a false guard`, and the
  like for `.z` and `.w` of a `.v4` and for each element type (D1 in its `deviates`); for
  half-precision `sub`, `scripts/probes/sub-half.py`, the cases of the same names. For
  mixed-precision `add`: `scripts/probes/add-mixed.py`, the cases `to .y of a .v2 under a
  false guard`, `to .z of a .v4 under a false guard` and `to .w of a .v4 under a false
  guard` (D1 in its `deviates`); for mixed-precision `sub`, `scripts/probes/sub-mixed.py`,
  the cases of the same three names; for mixed-precision `fma`, `scripts/probes/fma-mixed.py`,
  the cases of the same three names. For floating-point `sub`:
  `scripts/probes/sub-float.py`, the cases of the same three names (D1 in its `deviates`). For
  floating-point `mul`: `scripts/probes/mul-float.py`, the cases of the same three names (D1
  in its `deviates`). For half-precision `mul`: `scripts/probes/mul-half.py`, the cases
  `to .y of a .v2 .f16 under a false guard`, and the like for `.z` and `.w` of a `.v4` and for
  each element type (D1 in its `deviates`). For `fma`: `scripts/probes/fma.py`, the cases of the same three names. For
  half-precision `fma`: `scripts/probes/fma-half.py`, the cases `to .y of a .v2 .f16 under a
  false guard`, and the like for `.z` and `.w` of a `.v4` and for each element type (D1 in
  its `deviates`).
  For floating-point `mad`: `scripts/probes/mad-float.py`, the cases of the same three names
  (D1 in its `deviates`).
  For floating-point `div`: `scripts/probes/div-float.py`, the cases of the same three
  names (D1 in its `deviates`). For floating-point `neg`: `scripts/probes/neg-float.py`, the cases of the same
  three names. For floating-point `max`: `scripts/probes/max-float.py`, the
  cases of the same three names. For floating-point `min`: `scripts/probes/min-float.py`, the cases
  of the same three names (D1 in the `deviates` of `max-float.py`, which it uses). For half-precision `min`: `scripts/probes/min-half.py`, the cases
  `to .y of a .v2 .f16 under a false guard`, and the like for `.y`, `.z` and `.w` of a `.v4`
  and for each register type (D1 in its `deviates`). For half-precision `max`:
  `scripts/probes/max-half.py`, the cases of the same names with `max` (D1 in the `deviates` of
  `min-half.py`, which it uses). For floating-point `abs`: `scripts/probes/abs-float.py`, the
  cases of the same three names. For half-precision `abs`: `scripts/probes/abs-half.py`, the cases
  `to .y of a .v2 .f16 under a false guard`, and the like for `.z` and `.w` of a `.v4` and
  for each register type (D1 in its `deviates`); for half-precision `tanh`:
  `scripts/probes/tanh-half.py`, the same cases with `tanh.approx`. For half-precision `ex2`:
  `scripts/probes/ex2-half.py`, the cases of the same names (D1 in its `deviates`). For `copysign`: `scripts/probes/copysign.py`, the cases of
  the same three names (D1 in its `deviates`). For `cvt`: `scripts/probes/cvt.py`, the kernel
  `v: guard false`, and `scripts/probes/cvt-float.py`, the cases `... to .y of a .v2 under a
  false guard` and `... to .w of a .v4 under a false guard` (D1 in its `DEVIATES`). For `cvta`:
  `scripts/probes/cvta.py`, the observation `observed: a guarded component (D1)`.
- **Core.** Not defined. `Sem.guardSafe` says which destinations an instruction under a
  guard can have; the decoders of `mov`, `add` (integer, floating point and half precision), `fma`, `sub` (integer, floating point and half precision), integer, floating-point and half-precision `mul`, integer and floating-point `mad`, `mul24`, `mad24`, `sad`, `div` (integer and floating point), integer `rem`, `abs` (integer and floating point), `neg` (integer and floating point), `min` and `max` (integer and floating point), half-precision `min` and `max`, `copysign`, `popc`, `clz`, `bfind`, `brev`, `fns`, `bfe`, `bfi`, `szext`, `bmsk`, `dp4a`, `dp2a`, `selp`, `slct`, `and`, `or`, `xor`, `not`, `cnot`, `lop3`, `shf`, `shl`, `shr` and `cvt` answer
  `unsupported` for the rest (`LInstr.guarded` tells a decoder that there is a guard).

### D2. `add.sat` with a component of a vector register as destination

- **Spec.** `.sat` "limits result to MININT..MAXINT (no overflow) for the size of the
  operation" (9.7.1.1).
- **Observed** (2026-11-25). `add.sat.s32 x.y, a, b` with `a` = `0x7fffffff` and `b` = 5
  gives `0x80000004`: the sum wraps. With a scalar register as destination the same
  operands give `0x7fffffff`. Components as sources are read correctly. Seen with
  `.v2 .s32` and `.v4 .u32` registers. `add.sat.u32 x.y, a, b` with `a` = `0xfffffff0`
  and `b` = `0x20` gives `0x10` in the same way (2026-11-29).
  - `cvt.sat` (2026-12-02): `cvt.sat.u32.u64 v.y, a` with `a` = `0x1234567890abcdef`
    gives `0x90abcdef`, the low 32 bits, where a scalar destination gives `0xffffffff`.
    `cvt.sat.u32.s64` and `cvt.sat.u32.s32` of a negative number give its low 32 bits,
    where a scalar destination gives 0. The other pairs of types tried are limited as
    the spec says (`.s32` from `.u64` and `.u32`, `.u16` from `.u64`, `.s8` and `.u8`
    from `.u32`).
  - `sub.sat` (2026-12-07, with `ptxas -O0` and with the optimizer on; "limits result to
    MININT..MAXINT (no overflow) for the size and signedness of the operation", 9.7.1.2):
    `sub.sat.s32 x.y, a, b` with `a` = `0x80000000` and `b` = 1 gives `0x7fffffff`, and
    with `a` = `0x7fffffff` and `b` = `0xffffffff` it gives `0x80000000`: the difference
    wraps. With a scalar register as destination the same operands give `0x80000000` and
    `0x7fffffff`. The packed types are the same (the target `sm_120f`, a `.v2 .b32`
    register): `sub.sat.u8x4 x.y, a, b` and `sub.sat.s8x4 x.y, a, b` with `a` =
    `0x807f00ff` and `b` = `0x7f80ff01` both give `0x01ff01fe`, the four differences cut
    to 8 bits, where a scalar destination gives `0x010000fe` and `0x807f01fe`. With `x.x`
    as destination every one of these gives the same as with `x.y`: the first component is
    not limited either. The third and the fourth component of a `.v4` register were not
    written.
  - `add.sat` with a packed type (2026-12-08, with `ptxas -O0` and with the optimizer on,
    the target `sm_120f`, a `.v2 .b32` register): `add.sat.u16x2 x.y, a, b` with `a` = `0xcafef00d` and `b` =
    `0x80000003` gives `0x4afef010`, the two sums cut to 16 bits, where a scalar destination
    gives `0xfffff010`; with `a` = `b` = `0xffffffff` it gives `0xfffefffe`, where the
    limited sum is `0xffffffff`. The same `a` and `b` give `0x4afef010` for
    `add.sat.s16x2`, `add.sat.u8x4` and `add.sat.s8x4` too, and `0xfefefefe` for two
    `0xffffffff` with `add.sat.u8x4`: each element is cut to its width as without `.sat`.
    With `x.x` as destination every one of these gives the same as with `x.y`, and so do
    `add.sat.s32` and `add.sat.u32` (`0x4afef010`, and `0xfffffffe` for two `0xffffffff`).
    This is without a guard. Under a guard that holds, `@p add.sat.u16x2 x.y, a, b` with
    the same `a` and `b` gives `0xfffff010`, the limited sum, and so does each of the six
    forms with `.sat`, with `x.y` and with `x.x` as destination (the decoder refuses a guard
    with a component as destination for D1 all the same).
  - `mad.hi.sat.s32` (2026-12-08, with `ptxas -O0` and with the optimizer on; `.sat`
    "limits result to MININT..MAXINT (no overflow) for the size of the operation", 9.7.1.4,
    and the result is `t<63..32> + c`): `mad.hi.sat.s32 x.y, a, b, c` with `a` = `b` =
    `0x80000000` and `c` = `0x7fffffff` gives `0xbfffffff`, the high half `0x40000000` and
    `c` added and cut to 32 bits, where the limited sum is `0x7fffffff`; with `a` = `b` =
    `0x10000` and `c` = `0x7fffffff` it gives `0x80000000`. Below the range, with `a` =
    `0x80000000`, `b` = `0x7fffffff` and `c` = `0x80000000` it gives `0x40000000`, and with
    `a` = `0xffffffff`, `b` = 1 and `c` = `0x80000000` it gives `0x7fffffff`, where the
    limited sum is `0x80000000`. With a scalar register as destination every one of these
    is limited, and so is every sum of 4,096 triples of edges. `x.x` as destination gives
    the same as `x.y`. A sum within the range is written as it is. Seen with a `.v2 .s32`
    register; a `.v4` register was not run.
  - `mad24.hi.sat.s32` (9.7.1.7; 2026-12-10, with `ptxas -O0` and with the optimizer on;
    `.sat` "limits result of 32-bit signed addition to MININT..MAXINT (no overflow)", and the
    result is `t<47..16> + c`): `mad24.hi.sat.s32 x.y, a, b, c` with `a` = `b` = `-2^23`
    (`0xff800000`, whose high part is `2^30`) and `c` = `0x7fffffff` gives `0xbfffffff`, the
    high part and `c` added and cut to 32 bits, where the limited sum is `0x7fffffff`; with
    `c` = `0x40000000` it gives `0x80000000`. Below the range, with `a` = `0x7fffff`, `b` =
    `-2^23` (the high part `-2^30 + 2^7`) and `c` = `0x80000000` it gives `0x40000080`, and
    with `c` = `0xbfffff7f` it gives `0x7fffffff`, where the limited sum is `0x80000000`. The
    same with `x.x` of a `.v2 .s32` register and each of `x.x` to `x.w` of a `.v4 .s32`
    register, all without a guard; a sum within the range or at its bounds is written as it
    is. With a scalar register as destination every one of these is limited, and so is every
    sum of the 4,096 triples of the probe's edges.
  - `add.sat.f32` (2026-12-08, with `ptxas -O0` and with the optimizer on; "`add.sat.f32`
    clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f", 9.7.3.3): with a
    component of a vector register as destination and no guard the result is not clamped.
    `add.sat.f32 x.y, a, b` gives 1.5 (`0x3fc00000`) for 0.75 and 0.75, and 4 for 1.5 and
    2.5, where the spec gives 1; -0.25 (`0xbe800000`) for -0.5 and 0.25, `-0` for `-0` and
    `-0`, minus infinity for minus infinity and 1, where it gives `+0`; infinity for the
    largest number twice, where it gives 1; and the NaN `0x7fffffff` for infinity and minus
    infinity and for a NaN and 1, where it gives `+0`. Each is the result of the same form
    without `.sat`. The same with `x.x` of a `.v2 .f32` register and `x.w` of a `.v4 .f32`
    register, and for `add.rp.ftz.sat.f32`, where `.ftz` is applied as without `.sat`.
    Within the range the result is what the spec says. Under a guard that holds the result
    written to `x.x`, `x.y`, `x.z` or `x.w` is clamped (seen for 1.5 and 2.5; a component
    under a guard is not defined for another reason, D1). With a scalar register as destination every one of
    these is clamped.
  - `add.sat.f16` and `add.sat.f16x2` (2026-12-09, with `ptxas -O0` and with the optimizer
    on; "`add.sat.{f16, f16x2}` clamps the result to [0.0, 1.0]. NaN results are flushed to
    +0.0f", 9.7.4.1): the same as `add.sat.f32`. With a component of a vector register as
    destination and no guard the result is that of the same form without `.sat`:
    `add.sat.f16 x.y, a, b` gives 4 (`0x4400`) for 1.5 and 2.5 and 1.5 (`0x3e00`) for 0.75
    and 0.75, where the spec gives 1; -0.25 (`0xb400`) for -0.5 and 0.25, `-0` for `-0` and
    `-0`, minus infinity for minus infinity and 1, where it gives `+0`; infinity for the
    largest number twice, where it gives 1; and the NaN `0x7fff` for infinity and minus
    infinity and for a NaN and 1, where it gives `+0`. The same with `x.x` of a `.v2`
    register and `x.z` and `x.w` of a `.v4` register, of `.f16` and of `.b16`, and for
    `add.rn.ftz.sat.f16`, `add.ftz.sat.f16` and `add.rn.sat.f16`; and for the four forms of
    `.f16x2` with `.sat`, in each element, with registers of `.b32` and of `.f16x2`. Within
    the range the result is what the spec says. Under a guard that holds the result written
    to a component is clamped (seen for 1.5 and 2.5; a component under a guard is not
    defined for D1). With a scalar register as destination every one of these is clamped.
    (`.bf16` and `.bf16x2` have no `.sat`.)
  - `add.sat.f32.f16` and `add.sat.f32.bf16` (2026-12-11, with `ptxas -O0` and with the
    optimizer on; "`add.sat` clamps the result to [0.0, 1.0]. NaN results are flushed to
    +0.0f", 9.7.5.1): the same as `add.sat.f32`. With a component of a vector register as
    destination and no guard the result is that of the same form without `.sat`:
    `add.sat.f32.f16 x.y, a, c` gives 4 (`0x40800000`) for 1.5 and 2.5 and 1.5
    (`0x3fc00000`) for 0.75 and 0.75, where the spec gives 1; -0.25 (`0xbe800000`) for -0.5
    and 0.25, `-0` for `-0` and `-0`, minus infinity for minus infinity and 1, where it
    gives `+0`; and the NaN `0x7fffffff` for infinity and minus infinity and for a NaN and
    1, where it gives `+0`. The same with `x.x` of a `.v2 .f32` register and `x.z` and `x.w`
    of a `.v4 .f32` register, and for `add.rp.sat.f32.bf16`. Within the range the result is
    what the spec says. Under a guard that holds the result is clamped.
  - `sub.sat.f32.f16` and `sub.sat.f32.bf16` (2026-12-11, with `ptxas -O0` and with the
    optimizer on; "`sub.sat` clamps the result to [0.0, 1.0]. NaN results are flushed to
    +0.0f", 9.7.5.2): the same as `add.sat.f32.f16`. With a component of a vector register
    as destination and no guard the result is that of the same form without `.sat`:
    `sub.sat.f32.f16 x.y, a, c` gives -1 (`0xbf800000`) for 1.5 and 2.5, -0.75
    (`0xbf400000`) for -0.5 and 0.25, minus the largest single (`0xff7fffff`) for 2 and the
    largest single, minus infinity for minus infinity and 1, `-0` (`0x80000000`) for `-0`
    and `+0`, where the spec gives `+0`; infinity for infinity and minus infinity, where it
    gives 1; and the NaN `0x7fffffff` for a NaN and 1, where it gives `+0`. The same with
    `x.x` of a `.v2 .f32` register and `x.z` and `x.w` of a `.v4 .f32` register, and for
    `sub.rp.sat.f32.bf16` (with
    `0xff7ffffe` for 2 and the largest single, rounded toward plus infinity). Within the
    range the result is what the spec says. Under a guard that holds the result is clamped.
  - `fma.rz.sat.f32.f16` and `fma.rp.sat.f32.bf16` (2026-12-11, with `ptxas -O0` and with
    the optimizer on; "`fma.sat` clamps the result to [0.0, 1.0]. NaN results are flushed to
    +0.0f", 9.7.5.3): the same as `fma.sat.f32`. With a component of a vector register as
    destination and no guard the result is that of the same form without `.sat`:
    `fma.rz.sat.f32.f16 x.y, a, b, c` gives 1.5 (`0x3fc00000`) for 0.75, 1 and 0.75, and
    2.125 (`0x40080000`) for 1.5, -0.25 and 2.5, where the spec gives 1; -0.25
    (`0xbe800000`) for -0.5, 1 and 0.25, `-0` for `-0`, 1 and `-0`, minus infinity for minus
    infinity, 1 and 1, where it gives `+0`; and the NaN `0x7fffffff` for infinity, 1 and
    minus infinity, for a NaN, 1 and 1, and for zero, infinity and 1, where it gives `+0`.
    `fma.rp.sat.f32.bf16` gives infinity for 2, 1 and the largest single, where the spec
    gives 1. The same with `x.x` of a `.v2 .f32` register and `x.z` and `x.w` of a `.v4 .f32`
    register. Within the range the result is what the spec says. Under a guard that holds
    the result is clamped.
  - `sub.sat.f16` and `sub.sat.f16x2` (2026-12-09, with `ptxas -O0` and with the optimizer
    on; "`sub.sat.{f16, f16x2}` clamps the result to [0.0, 1.0]. NaN results are flushed to
    +0.0f", 9.7.4.2): the same as `add.sat.f16`. With a component of a vector register as
    destination and no guard the result is that of the same form without `.sat`:
    `sub.sat.f16 x.y, a, b` gives 4 (`0x4400`) for 1.5 and -2.5 and 1.5 (`0x3e00`) for 0.75
    and -0.75, where the spec gives 1; -0.25 (`0xb400`) for -0.5 and -0.25, `-0` for `-0`
    and `+0`, minus infinity for minus infinity and 1, where it gives `+0`; infinity for the
    largest number and its negation, where it gives 1; and the NaN `0x7fff` for infinity
    minus infinity and for a NaN and 1, where it gives `+0`. The same with `x.x` of a `.v2`
    register and `x.w` of a `.v4` register (`x.z` was run with 1.5 and -2.5 only), of `.f16`
    and of `.b16`, for each of the four forms of `.f16` with `.sat` (`sub.sat.f16`,
    `sub.rn.sat.f16`, `sub.ftz.sat.f16`, `sub.rn.ftz.sat.f16`); and for the four forms of
    `.f16x2` with `.sat`, in each element, with registers of `.b32` and of `.f16x2`
    (`scripts/probes/sub-half.py`, D2 in its `deviates`). Within the range the result is
    what the spec says. Under a guard that holds the result written to `x.x`, `x.y`, `x.z`
    or `x.w` is clamped (seen for 1.5 and -2.5; a component under a guard is not defined for
    D1). With a scalar register as destination every one of these is clamped.
  - `fma.rn.sat.f16` and `fma.rn.sat.f16x2`, with `.ftz` and without (2026-12-10, with
    `ptxas -O0`; "`fma.sat.{f16, f16x2}` clamps the result to [0.0, 1.0]. NaN results are
    flushed to +0.0f", 9.7.4.4): the same as `add.sat.f16`. With a component of a vector
    register as destination and no guard the result is that of the same form without
    `.sat`, `.ftz` applied, in each element: `fma.rn.sat.f16 x.y, a, b, c` gives 1.5
    (`0x3e00`) for 0.75, 1 and 0.75, -0.25 (`0xb400`) for -0.5, 1 and 0.25, `-0` for `-0`, 1
    and `-0`, infinity for the largest number, 2 and 0, and the NaN `0x7fff` for a NaN, 1 and
    1 and for zero times infinity, where the spec gives 1, `+0`, `+0`, 1 and `+0`. The same
    with `.x` of a `.v2` and `.w` of a `.v4` register, of each element type the section
    allows. Under a guard that holds the result is clamped. `.relu` has no such fault: the
    device clamps a result written to a component as one written to a register, for every
    form with `.relu` (`fma.rn.relu.f16`, `fma.rn.ftz.relu.f16`, the same of `.f16x2`,
    `fma.rn.relu.bf16`, `fma.rn.relu.bf16x2`).
  - `sub.sat.f32` (2026-12-08, with `ptxas -O0` and with the optimizer on; "`sub.sat.f32`
    clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f", 9.7.3.4): the same
    as `add.sat.f32`. With a component of a vector register as destination and no guard,
    `sub.sat.f32 x.y, a, b` gives 2.25 (`0x40100000`) for 1.5 and -0.75, where the spec
    gives 1; -0.75 for -0.5 and 0.25, `-0` for `-0` and `+0`, minus infinity for minus
    infinity and 1, where it gives `+0`; infinity for the largest number minus its
    negation, where it gives 1; and the NaN `0x7fffffff` for infinity minus infinity and
    for a NaN and 1, where it gives `+0`. Each is the result of the same form without
    `.sat`. The same with `x.x` of a `.v2 .f32` register and `x.w` of a `.v4 .f32`
    register, and for `sub.rp.ftz.sat.f32`. Within the range the result is what the spec
    says. Under a guard that holds the probe has only 2.5 minus 1.5, which is 1 clamped or
    not, so whether the device clamps there was not seen for `sub`. With a scalar register
    as destination every result of `.sat` in the probe is clamped.
  - `mul.sat.f32` (2026-12-08, with `ptxas -O0` and with the optimizer on; "`mul.sat.f32`
    clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f", 9.7.3.5): with a
    component of a vector register as destination and no guard the result is not clamped,
    as for `add.sat.f32`. `mul.sat.f32 x.y, a, b` gives 3.75 (`0x40700000`) for 1.5 and 2.5,
    and 2.25 for 1.5 and 1.5, where the spec gives 1; -0.25 (`0xbe800000`) for -0.5 and 0.5,
    `-0` for `-0` and 1, minus infinity for minus infinity and 1, where it gives `+0`;
    infinity for the largest number times 2 and times itself, where it gives 1; and the NaN
    `0x7fffffff` for infinity times zero and for a NaN times 1, where it gives `+0`. Each is
    the result of the same form without `.sat`. The same with `x.x` of a `.v2 .f32` register
    and `x.z` and `x.w` of a `.v4 .f32` register, and for `mul.rp.ftz.sat.f32`, where `.ftz`
    and the rounding are applied as without `.sat` (`(1 + 2^-23) (1 - 2^-24)` gives
    `0x3f800001`, and the smallest subnormal number times infinity, a NaN with `.ftz`, gives
    `0x7fffffff`). Within the range the result is what the spec says. Under a guard that
    holds the result written to `x.x`, `x.y` or `x.w` is clamped, for each of these
    operands (`x.z` was run under a guard that holds with 1.5 and 2.5 only; a component
    under a guard is not defined for another reason, D1). With a
    scalar register as destination every one of these is clamped.
  - `mul.sat.f16` and `mul.sat.f16x2` (9.7.4.3; 2026-12-09, with `ptxas -O0` and with the
    optimizer on; "`mul.sat.{f16, f16x2}` clamps the result to [0.0, 1.0]. NaN results are
    flushed to +0.0f"): the same as `add.sat.f16`. With a component of a vector register as
    destination and no guard the result is that of the same form without `.sat`:
    `mul.sat.f16 x.y, a, b` gives 3.75 (`0x4380`) for 1.5 and 2.5 and 2.25 (`0x4080`) for
    1.5 and 1.5, where the spec gives 1; -0.125 (`0xb000`) for -0.5 and 0.25, `-0` for `-0`
    and 1, minus infinity for minus infinity and 1, where it gives `+0`; infinity for
    infinity times 2 and for the largest number times itself, where it gives 1; and the NaN
    `0x7fff` for a NaN times 1 and for infinity times zero, where it gives `+0`. The same with
    `x.x` of a `.v2` register and `x.z` and `x.w` of a `.v4` register, of `.f16` and of
    `.b16`, and for `mul.rn.sat.f16`, `mul.ftz.sat.f16` and `mul.rn.ftz.sat.f16`; and for the
    four forms of `.f16x2` with `.sat`, in each element, with registers of `.b32` and of
    `.f16x2`. Within the range the result is what the spec says. Under a guard that holds
    the result written to a component is clamped (seen for 1.5 and 2.5; a component under a
    guard is not defined for D1). With a scalar register as destination every one of these is
    clamped. (`.bf16` and `.bf16x2` have no `.sat`.)
  - `fma.sat.f32` (9.7.3.6; 2026-12-08, with `ptxas -O0` and with the optimizer on;
    "`fma.sat.f32` clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f"): the
    same as `add.sat.f32`. With a component of a vector register as destination and no guard
    the result is that of the same form without `.sat`: `fma.rm.sat.f32 x.y, a, b, c` gives
    3.5 (`0x40600000`) for 1.5, 2.5 and -0.25, and 1.5 for 0.75, 1 and 0.75, where the spec
    gives 1; -0.25 for -0.5, 1 and 0.25, `-0` for `-0`, 1 and `-0`, minus infinity for minus
    infinity, 1 and 1, where it gives `+0`; the largest number for the largest number, 2 and
    0 (rounded down), where it gives 1; and the NaN `0x7fffffff` for infinity, 1 and minus
    infinity, for a NaN, 1 and 1, and for infinity, 0 and 1, where it gives `+0`. The same
    with `x.x` of a `.v2 .f32` register and `x.w` of a `.v4 .f32` register, and for
    `fma.rp.ftz.sat.f32`, where `.ftz` is applied as without `.sat`. Within the range the
    result is what the spec says. Under a guard that holds the result written to `x.x`,
    `x.y`, `x.z` or `x.w` is clamped (seen for 1.5, 2.5 and -0.25; a component under a guard
    is not defined for D1). With a scalar register as destination every one of these is
    clamped.
  - floating-point `mad.sat.f32` (9.7.3.7; 2026-12-09, with `ptxas -O0` and with the
    optimizer on; "`mad.sat.f32` clamps the result to [0.0, 1.0]. NaN results are flushed to
    +0.0f"): the same as `fma.sat.f32`. With a component of a vector register as destination
    and no guard the result is that of the same form without `.sat`:
    `mad.rm.sat.f32 x.y, a, b, c` gives 3.5 (`0x40600000`) for 1.5, 2.5 and -0.25, and 1.5
    for 0.75, 1 and 0.75, where the spec gives 1; -0.25 for -0.5, 1 and 0.25, `-0` for `-0`,
    1 and `-0`, minus infinity for minus infinity, 1 and 1, where it gives `+0`; the largest
    number for the largest number, 2 and 0 (rounded down), where it gives 1; and the NaN
    `0x7fffffff` for infinity, 1 and minus infinity, for a NaN, 1 and 1, and for infinity, 0
    and 1, where it gives `+0`. The same with `x.x` of a `.v2 .f32` register and `x.w` of a
    `.v4 .f32` register (`x.z` with 1.5, 2.5 and -0.25), with a component as a source too,
    and for `mad.rp.ftz.sat.f32`, where `.ftz` is applied as without `.sat`. Within the range
    the result is what the spec says. Under a guard that holds the result written to `x.x`,
    `x.y`, `x.z` or `x.w` is clamped (seen for 1.5, 2.5 and -0.25; a component under a guard
    is not defined for D1). With a scalar register as destination every one of these is
    clamped.
  - `cvt.sat` to a floating-point type (9.7.10.24; 2026-12-09, with `ptxas -O0`; ".sat limits
    the result to the range [0.0, 1.0]. NaN results are flushed to positive zero"): with a
    component of a vector register as destination and no guard the result is not limited.
    `cvt.rn.sat.f32.s32 x.y, a` gives 5 (`0x40a00000`) for 5 and -7 for -7;
    `cvt.sat.f32.f32 x.y, a` gives 1.5 for 1.5, -0.5 for -0.5 and the NaN `0x7fffffff` for a
    NaN; `cvt.rn.sat.f16.f32 x.y, a` gives `0x3e00` (1.5), `0xb800` (-0.5) and `0x7fff`;
    `cvt.sat.f64.f32 x.y, a` gives 2.5 and -0.5. Each is the result of the form without
    `.sat`. The same with `x.x` of a `.v2` register and `x.w` of a `.v4` register; under a
    guard that holds the result is limited. A conversion from a floating-point type to an
    integer type into a component is limited to the range of the destination type, with
    `.sat` and without, as the Integer Notes say ("clamped to the destination range by
    default"): `cvt.rzi.s32.f32`, `cvt.rni.s32.f32`, `cvt.rzi.u32.f32`, `cvt.rni.u16.f32`,
    `cvt.rzi.s16.f64` and, with `.sat`, `cvt.rzi.sat.s32.f32`, `cvt.rzi.sat.u32.f32`,
    `cvt.rni.sat.u16.f32`, `cvt.rpi.sat.s16.f16`, `cvt.rmi.sat.u64.f64`,
    `cvt.rni.sat.s64.f32`, `cvt.rzi.sat.u16.f64` and `cvt.rzi.ftz.sat.s32.f32`, each on
    numbers beyond each end of the range and a NaN, into `.x` and `.y` of a `.v2` and `.w`
    of a `.v4` register (`.v2` only for 64 bits), with no guard and with one that holds.
- **Not checked.** Other instructions with `.sat`.
- **Reproduce.** `scripts/probes/component-writes.ptx`, bytes 28 and 32, and
  `scripts/probes/add-sat-u32.ptx`, bytes 24 to 27. Found by `lake exe instrfuzz`,
  program 16. For `cvt`: `scripts/probes/cvt.py`, the kernels `v: sat. ...`; found by
  `lake exe instrfuzz`, program 4158 of that day. For `sub`: `scripts/probes/sub.py`, the
  cases `sub.sat. ... to a component` and `to the first component`. For `mad`:
  `scripts/probes/mad.py`, the cases `mad.hi.sat.s32 ... to a component` and
  `... to the first component` listed under D2 in its `DEVIATES`. For `mad24`:
  `scripts/probes/mad24.py`, the cases `mad24.hi.sat.s32 ... to a component`, `... to the
  first component` and `... to .v4.x` to `... to .v4.w`, listed under D2 in its `DEVIATES`. For `add`, with every
  form of `.sat`: `scripts/probes/add.py`, the cases listed under D2 in its `DEVIATES`.
  For `add.sat.f32`: `scripts/probes/add-float.py`, the cases `add.sat.f32 ... to .x of
  a .v2` and the like, without a guard (D2 in its `deviates`); found by that probe. For
  `add.sat.f16` and `add.sat.f16x2`: `scripts/probes/add-half.py`, the cases `add.sat.f16 ...
  to .x of a .v2 .f16` and the like, without a guard (D2 in its `deviates`). For
  `add.sat.f32.f16` and `add.sat.f32.bf16`: `scripts/probes/add-mixed.py`, the cases
  `add.sat.f32.f16 ... to .x of a .v2` and the like, without a guard (D2 in its
  `deviates`); for `sub.sat.f32.f16` and `sub.sat.f32.bf16`, `scripts/probes/sub-mixed.py`,
  the cases of the same names with `sub` (D2 in its `deviates`). For `fma.rz.sat.f32.f16` and `fma.rp.sat.f32.bf16`:
  `scripts/probes/fma-mixed.py`, the cases `fma.rz.sat.f32.f16 ... to .x of a .v2` and the
  like, without a guard (D2 in its `deviates`). For
  `sub.sat.f16` and `sub.sat.f16x2`: `scripts/probes/sub-half.py`, the cases of the same
  names with `sub` (D2 in its `deviates`). For `sub.sat.f32`: `scripts/probes/sub-float.py`, the cases `sub.sat.f32 ... to .x of a .v2`
  and the like, without a guard (D2 in its `deviates`). For `mul.sat.f32`:
  `scripts/probes/mul-float.py`, the cases `mul.sat.f32 ... to .x of a .v2` and the like,
  without a guard (D2 in its `deviates`); found by that probe. For `mul.sat.f16` and
  `mul.sat.f16x2`: `scripts/probes/mul-half.py`, the cases `mul.sat.f16 ... to .x of a .v2
  .f16` and the like, without a guard (D2 in its `deviates`). For `fma.sat.f32`:
  `scripts/probes/fma.py`, the cases `fma.rm.sat.f32 ... to .x of a .v2` and the like,
  without a guard (D2 in its `deviates`); found by that probe. For `fma.sat.f16` and
  `fma.sat.f16x2`: `scripts/probes/fma-half.py`, the cases `fma.rn.sat.f16 ... to .x of a
  .v2 .f16` and the like, without a guard (D2 in its `deviates`). For `mad.sat.f32`:
  `scripts/probes/mad-float.py`, the cases `mad.rm.sat.f32 ... to .x of a .v2` and the like,
  without a guard (D2 in its `deviates`). For `cvt.sat` to a
  floating-point type: `scripts/probes/cvt-float.py`, the cases `cvt.rn.sat.f32.s32 ... to .y
  of a .v2` and the like, without a guard (D2 in its `DEVIATES`); found by that probe.
- **Core.** Not defined: the decoders of `add` (integer, floating point, half precision and mixed precision), of `fma` (also half precision and mixed precision), of
  floating-point `mad`, of
  `sub` (integer, floating point, half precision and mixed precision), of floating-point and half-precision `mul` and of `cvt` answer `unsupported`, for `.sat` with a
  component as destination whatever the types (for `cvt` but from a floating-point type to
  an integer type, which the device limits as the section says, and the model defines), and the decoder of integer `mad` for
  `mad.hi.sat.s32` with a component as
  destination, with a guard or without, and so does the decoder of `mad24` for
  `mad24.hi.sat.s32`.

### D3. A signed load or conversion of less than 64 bits into a `.b128` register

- **Spec.** "When a destination operand has a size that exceeds the instruction-type
  size, the destination data is zero- or sign-extended to the size of the destination
  register" (9.4.1); Table 28 lists `.b128` as a destination and has "sext" for `.s8`,
  `.s16`, `.s32` and `.s64`.
- **Observed** (2026-11-25). `ld.global.s8 q, [g]` with the byte `0x80` and a `.b128`
  register `q` gives `0xffffffffffffff80` in the low 64 bits and zero in the upper 64.
  `.s32` does the same. `.s64` gives ones in the upper half, as the spec says, and the
  unsigned and bit types are zero-extended as the spec says. In one random program the
  upper half was neither all zeros nor all ones.
  - `cvt` (2026-12-02) does the same: "the result is extended to the destination
    register width after chopping. The type of extension (sign or zero) is based on the
    destination format" (6.5.1), and `cvt.s16.s16`, `cvt.s32.u32` and `cvt.s8.u8` into a
    `.b128` register give the sign in the low 64 bits and zero above. `.s64` and the
    unsigned types are extended as the spec says. In one random program (4117 of that
    day) the upper half was all ones after conversions that give zeros there when run
    alone; it was not reduced. The three kernels alone do it too, rarely: in 6 of 120
    runs (forty of each, the same day) the upper half was all ones, which is what the
    spec says, with the same kernel and the same input. So the device does not always
    give the same upper half, and the probe accepts both.
  - `cvt` from a floating-point type (2026-12-09, with `ptxas -O0`): `cvt.rzi.s32.f32` and
    `cvt.rni.s16.f32` of -2.5 into a `.b128` register give `0xfffffffffffffffe` in the low 64
    bits and zero above, where the section gives ones above. `cvt.rzi.s64.f64` extends by the
    sign to 128 bits, and an unsigned or a floating-point destination type (`cvt.rzi.u32.f32`,
    `cvt.rn.f32.s32`, `cvt.f64.f32`, `cvt.rn.f16.f32`, `cvt.rni.u8.f64`, `cvt.rn.f16.u64`,
    `cvt.f64.f16`, `cvt.rpi.u64.f32`; `cvt.rzi.s64.f32` by its sign) is extended as the
    section says; each was run once by the probe, and in random programs. The upper half is
    not the same on every run here either: in one run of the full check (2026-12-10) both
    conversions gave ones above, which is what the section says, and in eight other runs of
    that day, of the same binary, zeros (the full check before it, and seven runs of the
    probe by hand after it). What it depends on is not known. The probe accepts both for
    these two cases and prints which the run gave.
- **Not checked.** Other instructions with a wider destination.
- **Reproduce.** `scripts/probes/wide-load.ptx` (in `scripts/probes/run.sh`). Found by
  `lake exe instrfuzz`, programs 113, 125 and 170. For `cvt`: `scripts/probes/cvt.py`,
  the kernels `q: ...`.
- **Core.** Not defined: the decoder of `ld` answers `unsupported` for the signed types
  of less than 64 bits, and the decoder of `cvt` for a `.b128` register as destination
  with any type, because of the program that was not reduced. From a floating-point type the
  decoder of `cvt` answers `unsupported` for a signed integer type of less than 64 bits only
  (`Cvt.narrowSigned`); to `.s64`, to an unsigned type and to a floating-point type the
  device extends as the section says (`scripts/probes/cvt-float.py`, the cases `... to a .b128
  register`, ten forms), and the model defines them.

### D4. A constant as the third source of `setp` and of `set`

- **Spec.** "Integer constants are interpreted as predicates: zero is False, non-zero is
  True" (4.5.3), and the third source of `setp` has type `.pred` (9.7.7.2).
- **Observed** (2026-11-26). `setp.eq.and.u32 p, 0, 0, 0x100000000` gives false: the
  constant is cut to 32 bits before it is tested. Every constant whose low 32 bits are
  zero is read as false (`0x200000000`, `0x8000000000000000`, `-0x100000000`); one with a
  bit among the low 32 is read as true. `mov.pred p, 0x100000000` and
  `selp.u32 v, 1, 0, 0x100000000` read the same constant as true, as the spec says.
- **`set`** (9.7.7.1) reads its third source the same way (2026-12-09): with each Boolean
  operator and each of the five constants above, `set` with each of the destination types
  `.u32`, `.s32` and `.f32` writes what `BoolOp(t, false)` gives, and the `setp` beside it
  gives the same (`scripts/probes/set.py`, fifteen cases, the same with `ptxas -O3`).
- **Half-precision `setp`** (9.7.8.2) reads its third source the same way (2026-12-11):
  with each Boolean operator and each of the five constants above, `setp.lt.{and,or,xor}`
  of `.f16` and of `.f16x2` writes what `BoolOp(t, false)` gives, in both destinations of
  `.f16x2` (`scripts/probes/setp-half.py`, thirty cases, the same with `ptxas -O3`). With
  `.bf16` and `.bf16x2` `ptxas` takes no constant as the third source.
- **Not checked.** Whether the assembler or the driver's compiler is responsible.
- **Reproduce.** `scripts/probes/pred-const.ptx` (in `scripts/probes/run.sh`), and
  `scripts/probes/setp.py`, `scripts/probes/set.py` and `scripts/probes/setp-half.py`, which record five such constants
  with each Boolean operator (2026-12-08 and 2026-12-09, the same with `ptxas -O3`). Found by a review of `setp`; the random programs
  only had the constants 0, 1 and 2 there.
- **Core.** Not defined: the decoders of `setp`, of `set` and of half-precision `setp`
  answer `unsupported` for a constant third source that is not zero and whose low 32 bits are zero. For every other constant the
  two readings agree.

### D5. A return with several threads of a warp in the function

- **Spec.** "A divergent return suspends threads until all threads are ready to return to
  the caller. This allows multiple divergent `ret` instructions" (9.7.14.6).
- **Observed** (2026-11-26). Lanes 0 and 1 of a warp call the same function. Lane 0
  returns at once, goes on in the kernel and writes a flag; lane 1, still in the
  function, reads the flag and only then returns. So lane 0 was not suspended until
  lane 1 was ready to return. The machine code has a real call and a conditional return;
  the function is not inlined.
- **Reading.** The sentence fits the processors before `sm_70`, where a warp had one
  program counter and a call stack in common; since `sm_70` each thread has its own
  (3.2, Independent Thread Scheduling). The spec does not restrict the sentence to the
  old processors.
- **Not checked.** A device other than the RTX 5090; `ret.uni`; more than two lanes.
- **Reproduce.** `scripts/probes/divergent-ret.ptx` (in `scripts/probes/run.sh`). Found
  by a review of `call`.
- **Core.** This is a difference in when a thread runs, not in a value, so the form is
  not left undefined. A return in the core does not wait: it is one step of one thread,
  taken whenever the thread is chosen. An execution in which the threads wait as the
  spec says is one of those (the thread is not chosen while it would wait), and so is
  what the device does; a statement about every execution of a program covers both.
  What the core cannot support is a statement that needs the wait, such as that a
  program ends on a processor that suspends returning threads
  (`PTXLean/Core/Step/Call.lean`; `docs/design.md`, 8.5).

### D6. `st.param` from a register wider than the type

- **Spec.** "When a source operand has a size that exceeds the instruction-type size, the
  source data is truncated (chopped) to the number of bits specified by the
  instruction-type size" (9.4.1), for `st` as for `ld` and `cvt`.
- **Observed** (2026-11-26). `mov.f64 x, 0d4008000000000001` into a `.b64` register and
  then `st.param.u32 [pa], x` passes 3 to the function, and not the low 32 bits, which
  are 1: the double is converted to the integer. With `st.param.s32` and the negative
  number the function gets -3, with `st.param.f32` the single 3.0, with `st.param.u16`
  from a `.b32` register that holds 3.0 it gets 3. The same happens in a function that
  stores its return value. The low bits are stored, as the spec says, when the register
  got the same bits by an integer `mov`, when its value is loaded at run time, when the
  type is as wide as the register, and for a store to global or local memory.
- **Reading.** The assembler seems to pass on what it knows of the register, a
  floating-point constant, and to convert it as it converts a constant operand.
- **Not checked.** Other ways for the assembler to know a floating-point value in a wider
  register.
- **Reproduce.** `scripts/probes/param-store.ptx` (in `scripts/probes/run.sh`). Found by
  `lake exe instrfuzz`, program 110206.
- **Core.** Not defined: the decoder of `st` answers `unsupported` for `st.param` with a
  source register wider than the type.

### D7. A vector load into a list of `.b128` registers

- **Spec.** The registers of a list in braces take the elements of the vector in order
  (6.4.3), and a destination wider than the type takes the value extended to its size
  (9.4.1, Table 28, which lists `.b128` as a destination).
- **Observed** (2026-11-28). `ld.global.v2.u64 {q, r}, [g]` with two `.b128` registers:
  `q` gets the first element in its low half and again in its upper half, `r` gets zero
  in its low half and the first element in its upper half. The second element appears
  in neither. `ld.global.v2.u32` does the same with the element extended to 64 bits. A
  list of registers of at most 64 bits behaves as the spec says, also when they are
  wider than the type (`scripts/probes/vector-load.ptx`).
- **Not checked.** Lists of four; `mov` with a list. A vector store from a list of
  `.b128` registers does what the spec says (`scripts/probes/vector-store.ptx`).
- **Reproduce.** `scripts/probes/vector-load-b128.ptx` (in `scripts/probes/run.sh`).
  Found by `lake exe instrfuzz`, in 17 of 200 programs from seed 140000.
- **Core.** Not defined: the decoder of `ld` answers `unsupported` for a list with a
  128-bit register.

### D8. A vector store from wider registers of a bit type

- **Spec.** "When a source operand has a size that exceeds the instruction-type size, the
  source data is truncated (chopped) to the number of bits specified by the
  instruction-type size" (9.4.1), and a vector store is a store of each element (8.2.4).
- **Observed** (2026-11-28). A vector store of an integer or floating-point type whose
  source is a register of a bit type wider than the type converts the value, from what
  the assembler takes the register to hold:
  - `st.global.v2.f32 [a], {x, y}` with two `.b64` registers loaded with `ld.b64`, holding
    0x8000 and 3, stores the singles 32768.0 and 3.0;
  - `st.global.v2.u8 [a], {z, z}` with a `.b32` register written by `ld.f32`, `mov.f32`
    or `fma.f32`, holding 300.5, stores ff ff, the number limited to a byte;
    `st.global.v2.s16` stores the integer 300; the same from a `.v2 .b32` register loaded
    with `ld.v2.f32`;
  - with two `.b128` registers and `st.global.v2.f64` the assembler ends with an internal
    error (C7907).

  The low bits are stored, as the spec says: by the scalar store in each of these cases;
  by a vector store of a bit type, from any register; by a vector store of an integer
  type from registers of an integer type, or from a `.b32` register written by `ld.b32`
  or `add.u32`.
- **Reading.** For a vector store that narrows, the assembler converts between its own
  idea of what a register holds and the type of the store. For a register of an integer
  type that is a cut; for a register of a bit type it depends on the instruction that
  wrote the register. This is what D6 shows for `st.param`.
- **Not checked.** Whether a list that mixes such a register with others is converted as
  a whole; in one random program it was, in a probe it was not.
- **Reproduce.** `scripts/probes/vector-store-narrow.ptx` (in `scripts/probes/run.sh`).
  Found by `lake exe instrfuzz`: 6 of 200 programs from seed 140000 for the
  floating-point types, programs 150039 and 150150 for the integer types.
- **Core.** Not defined: the decoder of `st` answers `unsupported` for a vector store of
  an integer or floating-point type with a source register of a bit type that is wider
  than the type.

### D9. `mul.ftz` without a rounding modifier, of a subnormal number and an infinity

- **Spec.** "`mul.ftz.f32` ... flushes subnormal inputs and results to sign-preserving
  zero" (9.7.3.5). A subnormal operand is then a zero, and zero times infinity is a NaN.
- **Observed** (2026-11-29). `mul.ftz.f32 r, a, b` with `a` the smallest subnormal number
  and `b` infinity:
  - with the operands loaded from memory the result is a NaN (`7fffffff`), as the spec
    says;
  - with the operands written as constants, or moved into registers from constants, the
    result is the infinity, with the sign of the product;
  - `mul.rn.ftz.f32` gives the NaN in both cases;
  - assembled with `ptxas -O0` or `--fmad false` the result is the NaN in every case.

  A subnormal number times a finite number is zero in every one of these cases.
- **Reading.** Where the assembler knows both operands it evaluates the instruction
  itself. For a `mul` without a rounding modifier, which it may fuse with an addition,
  it does not flush the subnormal operand before it decides that the product is an
  infinity. Which result a program gets depends on what the assembler knows about the
  operands.
- **Reproduce.** `scripts/probes/mul-ftz-const.ptx` (in `scripts/probes/run.sh`). Found by
  `lake exe instrfuzz`: 11 of 600 programs from the seeds 290000, 300000 and 310000.
- **Core.** Outside the model, which is of a module assembled without the optimizer. The
  core gives the NaN, as the spec says and as the device does with `ptxas -O0`.

### D10. An `add` with a constant before an `add.sat` with a constant

- **Spec.** `add.sat` "limits result to MININT..MAXINT (no overflow) for the size and
  signedness of the operation" (9.7.1.1); `add` without `.sat` wraps. Each instruction
  works on the values of its operands.
- **Observed** (2026-11-29), with `u` = `16cf561e` loaded from memory.
  - `add.u32 x, u, 2147483648; add.sat.s32 d, -128, x` gives `7fffffff`. `x` is
    `96cf561e`, negative as a signed number, and `-128 + x` is `96cf559e`, with nothing to
    limit.
  - `add.u32 x, u, 16; add.sat.s32 d, 2147483647, x` gives `96cf562d`, where the sum
    overflows and the spec says `7fffffff`.
  - The same with the constant of the `add.sat` moved into a register first, with a `mov`
    of `x` in between, across a branch, and with the `add.sat` under a guard.
  - The spec's result comes out if the constant of the `add.sat` is loaded from memory, if
    the first `add` has two registers, if `x` has another use, if the saturating `add`
    comes first, and with `ptxas -O0` in every case.
  - `mad24.hi.sat.s32` (9.7.1.7; 2026-12-10), with the optimizer only. The section gives
    `d = t<47..16> + c` limited to MININT..MAXINT. With `u` = `16cf561e` loaded from memory,
    `add.u32 x, u, 2147483648; mad24.hi.sat.s32 d, -8388608, 8388607, x` gives
    `56cf569e`. The high part is `-2^30 + 2^7`, and `x` is `96cf561e`, so the section
    gives `80000000`. The device's result is `u` plus the constant
    `2^31 + (-2^30 + 2^7)` = `40000080`, limited. `add.u32 x, u, 2147483647;
    mad24.hi.sat.s32 d, 0, 0, x` gives `7fffffff`, where `x` is `96cf561d` and the section
    gives that. The device's result is `u + (2^31 - 1)`, limited.
    It shows where a `mad24.hi.sat.s32` has a product the assembler knows (`a` and `b`
    constants, or a register and the constant 0) and its `c` comes from `add.u32 x, u, K`
    or from `mad24.hi.s32 x, K1, K2, u` with constants. It does not show where `c` comes
    from a `mad24.hi.sat.s32` or from a `mad24.lo.s32` with a register factor, nor where such
    an `add` writes `a`. 38 of the 266 cases of
    `scripts/probes/mad24.py` with such a preceding instruction and `.sat` differ with
    `-O3`. Assembled with `ptxas -O0` every one of the 394 cases with a preceding instruction
    gives what the section says, and so does every one without `.sat` with `-O3`.
- **Reading.** With the optimizer on, the assembler adds the two constants first and
  applies one saturating addition, which is not the same computation. It needs to know
  both constants, and follows them through `mov` and across branches.
- **Not checked.** `add.sat.u32`; whether other pairs of instructions are merged in the
  same way; other instructions with `.sat`.
- **Reproduce.** `scripts/probes/add-sat-merge.ptx` (in `scripts/probes/run.sh`). Found by
  `lake exe instrfuzz`, program 300194. For `mad24`: `scripts/probes/mad24.py -O3`, the cases
  listed under D10 in its `DEVIATES`; found by that probe.
- **Core.** Outside the model, which is of a module assembled without the optimizer.
  `add.sat` is defined as the spec says, which is what the device computes with
  `ptxas -O0`, except for two constants (D14), and on operands the assembler does not know
  (`scripts/probes/add-sat-u32.ptx`). For one day `add.sat` was not defined because of
  this.

### D11. `.sat` without a rounding modifier, on a NaN

- **Spec.** "`add.sat` clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f"
  (9.7.3.3). A `mul` or `add` without a rounding modifier "may be optimized aggressively
  by the code optimizer"; the spec names fusion.
- **Observed** (2026-11-29). `mul.f32 t, x, x; add.sat.f32 d, t, 692.5` with `x` a NaN
  loaded from memory gives 1. With `.rn` on both, with the addend loaded from memory, or
  with `ptxas --fmad false`, it gives `+0`.
- **Reading.** `x * x + 692.5` is at least 1 for every number, so `.sat` gives 1, and the
  assembler puts the constant in its place. A NaN is not taken into account.
- **Not checked.** Which other sums are replaced; `.sat` on `mul` and `fma`.
- **Reproduce.** `scripts/probes/unrounded.ptx`, bytes 0 to 11 (in
  `scripts/probes/run.sh`). Found by `lake exe instrfuzz`, program 310111.
- **Core.** Outside the model, which is of a module assembled without the optimizer. The
  core gives `+0`, as the spec says.

### D12. Two multiplications by constants, without rounding modifiers

- **Spec.** `mul` computes "the product of two values"; without a rounding modifier it
  "defaults to round-to-nearest-even" (9.7.3.5).
- **Observed** (2026-11-29). `mul.f32 t, x, 2.0; mul.f32 d, t, 0.5` with `x` the largest
  number gives `x`, where `x * 2` is an infinity and half of it too. `(x * 0.5) * 2` with
  `x` = `3 * 2^-149` gives `x`, where rounding the half first gives `4 * 2^-149`. The same
  for 4 and 0.25, and for 0.75 and 4. With `.rn` each product is rounded. `(x * 3) * 3`,
  `(x * 0.1) * 0.1` and `(x * 1.5) * 1.5` are rounded twice with or without a modifier.
- **Reading.** The assembler multiplies the two constants first if one of them is a power
  of two. That is the product of `x` and the exact product of the constants, which is what
  using the exact intermediate product gives.
- **Not checked.** Constants the assembler knows through registers; chains of more than
  two; whether an `add` of constants is treated alike (`(x + 1) + -1` was not).
- **Reproduce.** `scripts/probes/unrounded.ptx`, bytes 12 to 31.
- **Core.** Outside the model, which is of a module assembled without the optimizer. The
  core rounds each product, as the spec says.

### D13. `add` of two operands the assembler knows, at a tie

- **Spec.** `add.rn` rounds "mantissa LSB ... to nearest even" (9.7.3.3).
- **Observed** (2026-11-29). The largest single (`7f7fffff`) plus `fd04f178` is exactly
  halfway between two numbers; to nearest it is the even one, `7f77b0e8`.
  - With the operands loaded from memory, `add.rn.f32` gives `7f77b0e8`.
  - With the two operands written as constants, or one of them moved into a register from
    a constant, `add.rn.f32`, `add.f32`, `add.rn.ftz.f32` and `add.ftz.f32` give
    `7f77b0e7`.
  - Assembled with `ptxas -O0` or `--fmad false`, every one of these gives `7f77b0e8`.
- **Reading.** Where the assembler knows both operands it evaluates the instruction
  itself, and with the optimizer on it does not round a tie to even. A rounding modifier
  does not prevent it.
- **Not checked.** Other operands than this pair; the other rounding modes; `mul`, `fma`
  and `rcp` on known operands; double precision.
- **Reproduce.** `scripts/probes/add-const-tie.ptx` (in `scripts/probes/run.sh`). Found by
  `lake exe instrfuzz`, program 360146.
- **Core.** Outside the model, which is of a module assembled without the optimizer. The
  core gives `7f77b0e8`, as the spec says. A decoder could not have seen this case: a
  constant can reach an instruction through registers. This is the deviation that led to
  the assumption: with `ptxas -O0` the device agreed with the model on every program
  tried.

### D14. `add.sat.s32` of two constants, assembled without the optimizer

- **Spec.** `add.sat` "limits result to MININT..MAXINT (no overflow) for the size and
  signedness of the operation" (9.7.1.1).
- **Observed** (2026-12-01), with the module assembled by `ptxas -O0`.
  - `add.sat.s32 d, -2147483648, 1` gives `7fffffff`, where the limited sum is `80000001`.
    With `-1` as the second constant it gives `7fffffff` (the sum is below the range, and
    limited it is `80000000`); with `65536`, `7fffffff`; with `-2147483648`, 0; with
    `2147483647`, `7fffffff`, where the sum is `-1`. With 0 it gives `80000000`.
  - With the two constants the other way round the result is the limited sum. So it is
    with a register as either source, the register holding `-2^31` or the constant being
    it; with every other first constant that was tried; and for `add.sat.u32`.
  - Assembled with the optimizer on, every one of these gives the limited sum.
- **Reading.** What comes out is the second constant minus the first, limited. Without
  its optimizer the assembler seems to turn the addition of a known first operand into a
  subtraction of its negation, and `-2^31` has none in 32 bits.
- **Not checked.** Other first constants than the 9 tried; `.s32` constants that reach
  the instruction through a `mov`, which gave the limited sum in the two cases tried;
  other instructions with `.sat` on constants, but `sub.sat.s32`: that gives the limited
  difference for every pair of 11 constants, `-2^31` and `2^31 - 1` among them
  (2026-12-07, `scripts/probes/sub.py`), and is defined for two constants.
  - (2026-12-08, `scripts/probes/add.py`, with `ptxas -O0`) The first constant written as
    `2147483648`, whose low 32 bits are `-2^31`, gives the same: `7fffffff` with `-1`, `5`
    and `4294967295` as the second, and 0 with `2147483648`. Of the 45 pairs of constants
    the probe has for `add.sat.s32` (`WARP_SZ` among them, and the 13 pairs of
    constants of `scripts/probes/add-sat-constants.py`), 12 have `-2^31` or `2147483648` as the first
    constant: 11 of them give another value than the limited sum, and the one with 0 as the
    second gives it. The other 33, and the same 45 pairs with `add.sat.u32`, give the
    limited sum. With the optimizer on all 45 give it.
- **Reproduce.** `scripts/probes/add-sat-constants.py`, 20 pairs at `-O0` and `-O3`. Found
  by `lake exe instrfuzz`, program 217 of seed 31. `scripts/probes/add.py`, the cases
  listed under D14 in its `DEVIATES`.
- **Core.** `add.sat.s32` with two constants as sources is not defined, for any two
  constants: what the assembler makes of them was seen on some pairs only, and such an
  instruction is a constant. With a register as either source, and for `.u32`, it is
  defined as the spec says. This is the first difference found with `ptxas -O0`, the
  toolchain the model is of; before it the device had agreed with the model on every
  program tried there.

D9 to D13 have one thing in common: with its optimizer on, the assembler evaluates and
rewrites instructions from what it knows of their operands, and not always as the device
computes them at run time. D9, D11 and D12 are about `mul` and `add` without a rounding
modifier, which the spec lets an optimizer treat "aggressively"; D10 and D13 are about
instructions it does not. The list is what one day of random programs found, and is not
known to be complete. The model does not follow the optimizer: it is of a module
assembled with `ptxas -O0`.

D1 and D2 concern writes to a component of a vector register by an instruction other than a
plain `mov`. A decoder of any instruction that can write a component should be compared
with the device before the form is defined.

### D15. `subc` after `add.cc`, and `addc` after `sub.cc`: the carry flag of a subtraction

- **Spec.** One flag for both families: "a single carry flag bit (CC.CF) holding
  carry-in/carry-out or borrow-in/borrow-out" (9.7.2). `sub.cc`: "d = a - b; borrow-out
  written to CC.CF". `subc`: "d = a - (b + CC.CF)". `addc`: "d = a + b + CC.CF".
- **Observed** (2026-12-01, `ptxas -O0` and with the optimizer on).
  - After `sub.cc.u32` of `0 - 1`, which borrows, `addc.u32 d, 0, 0` gives 0. After
    `1 - 0`, which does not, it gives 1.
  - After `add.cc.u32` that left a carry, `subc.u32 d, 0, 0` gives 0, where the formula
    gives `0 - (0 + 1)`. After one that left none it gives `0xffffffff`, where the formula
    gives 0.
  - `sub.cc` followed by `subc` gives what the formulas give: `5 - 0` after a borrow is
    4 and without one 5, and `0 - 1` over three words of 32 bits is all ones.
- **Reading.** The flag of a subtraction is kept the other way round: it is set when
  there is no borrow, and `subc` computes `a - b - 1 + flag`. Within one family the
  instructions agree with the formulas, in the cases tried; mixed, they do not.
  - A flag that no instruction has written reads as no carry for `addc` and as a borrow
    for `subc` (2026-12-02): one bit, 0, read the two ways.
- **Not checked.** More values of the mixed forms; `mad.cc` and `madc`.
- **Reproduce.** `scripts/probes/carry.py`: `sub.cc then addc`, `add.cc then subc`,
  `sub.cc then subc`, `subc.cc chain`.
- **Core** (2026-12-02). The carry flag of a thread has the kind of instruction that wrote
  it (`FlagKind`, `Thread.carry`). A `subc` that reads a flag an addition wrote, and an
  `addc` that reads one a subtraction wrote, have no meaning (`unsupported`). Within a
  kind the model follows the formulas of the spec, and which bit the device keeps for a
  subtraction is not modelled: it cannot be seen without mixing the two
  (`Tests/Instructions/Subc.lean`).

### D16. `shl.b16` and the 16-bit types of `shr` with a constant amount of 2^16 or more

- **Spec.** "Shift a left by the amount specified by unsigned 32-bit value in b." "Shift
  amounts greater than the register width N are clamped to N. [...] The b operand must be
  a 32-bit value, regardless of the instruction type" (9.7.9.8). An integer constant "is
  converted to the appropriate size based on the data or instruction type at its use"
  (4.5.1): for the amount, 32 bits.
- **Observed** (2026-12-07, with `ptxas -O0` and with the optimizer on). `shl.b16 d, a, k`
  with a constant `k` shifts `a` by the low 16 bits of `k`, clamped to 16: by 65536,
  `0x80000000`, `-2147483648` and `0xffff0000` it does not shift, and by 65537,
  `0x80000001` and `0xffff0001` it shifts by one, and by 65551 by 15, where the section
  clamps each of these amounts to 16 and gives 0. Seen for the values `0xf00d`, `0xffff`
  and 1. A constant whose low 16 bits are 16 or more gives 0, as the section does (65552,
  `0xfffffffe`, `0xffffffff`, `0x7fffffff`, `-1`, `-16`). The same amounts from a `.u32`
  register give 0, as the section says; and `shl.b32` and `shl.b64` with these constants
  give what the section says.
- **Observed for `shr`** (2026-12-07, with `ptxas -O0` and with the optimizer on; 9.7.9.9
  says of the amount what 9.7.9.8 says). `shr.b16`, `shr.u16` and `shr.s16 d, a, k` with a
  constant `k` shift `a` by the low 16 bits of `k` in the same way: by 65536, `0x80000000`,
  `-2147483648` and `0xffff0000` they do not shift, by 65537, `0x80000001` and
  `0xffff0001` they shift by one, and `.b16` and `.u16` by 65551 by 15, where the section
  clamps each of these amounts to 16 and gives 0, or for `.s16` with a negative value
  all ones. Seen for six values of each type (`0xf00d`, `0xffff`, 1, `0x8000`, `0x7fff`,
  `0x5ef5`), negative ones for `.s16` among them: 105 cases. Where the low 16 bits shift
  every bit out the result is the section's: by 65537 for 1, and with `.s16` by 65551,
  which fills with the sign as the clamp does. The same amounts from a `.u32` register,
  and the 32- and 64-bit types with these constants, give what the section says.
- **Reading.** The assembler takes the constant amount of a 16-bit shift as a 16-bit
  value: the code of `shl.b16 d, a, 65537` zero-extends 16 bits of the amount
  (`PRMT R4, R4, 0x7710, RZ`) before the 32-bit shift, and `shl.b16 d, a, 0x80000000`
  becomes a shift by `RZ`. For `shr` the code is the same with a right shift: the constant
  65537 becomes `MOV R0, 0x1`, zero-extended (`PRMT ..., 0x7710`) for `.u16` and
  sign-extended (`PRMT ..., 0x9910`) for `.s16`, before `SHF.R.U32.HI` or `SHF.R.S32.HI`,
  and `0x80000000` becomes a shift by `RZ`.
- **Not checked.** Other values; the other shifts (`shf` has no 16-bit type).
- **Reproduce.** `scripts/probes/shl.py`, the cases `shl.b16 ... by const 65536` and the
  others listed under D16 in its `DEVIATES`, at `-O0` and `-O3`. For `shr`:
  `scripts/probes/shr.py`, the cases `shr.b16 ... by const 65536`, `shr.u16 ...` and
  `shr.s16 ...` listed under D16 in its `DEVIATES`, at `-O0` and `-O3`.
- **Core.** `shl.b16` with a constant amount whose value as `.u32` is `2^16` or more is not
  defined (`Shl.narrowAmount`), whether the device happens to give the section's result
  or not: that the device takes the low 16 bits is inferred from the values tried, and the
  refusal follows what the assembler does with such a constant without depending on that
  rule being exact. With a smaller constant, with a register as the amount, and with `.b32` and
  `.b64`, it is defined as the section says. The same for `shr.b16`, `shr.u16` and
  `shr.s16` (`Shr.narrowAmount`), and the other types of `shr` as the section says.

### D17. `shl.b64` and the 64-bit types of `shr` with an amount that a floating-point instruction wrote

- **Spec.** "Shift a left by the amount specified by unsigned 32-bit value in b"
  (9.7.9.8): the amount is the bits of `b`, read as `.u32`, and an amount greater than 64
  is clamped to 64. A `.b32` register is an operand of an instruction of any type of its
  size (5.2.1), and holds bits, whatever wrote them.
- **Observed** (2026-12-07, with `ptxas -O0` and with the optimizer on). `shl.b64 d, a, b`
  where `b` is a `.b32` register last written by `ld.global.f32` or by `add.f32` shifts by
  the amount the bits of `b` have as a float, converted to an integer: the bits of `1.0`
  shift by 1, of `3.0` by 3, of `40.0` by 40; those of `-1.0`, of a NaN and of the
  subnormal numbers 3 and 5 by 0. The section reads the bits, which give 0 for the first
  ones and a shift by 3 or 5 for the last. The machine code converts the amount
  (`F2I.U64.TRUNC`) before the shift. With a `.b32` register loaded by `ld.global.b32`, with
  `.b16` and `.b32` and the same amounts, the result is the section's. With a `mov.b32` or
  an `add.u32` between the floating-point instruction and the shift, the machine code has
  no conversion (read from the code, not run). Found by
  `lake exe instrfuzz`, program 1016 of seed 932: `add.f32 b, b, c` then
  `shl.b64 d, -7227888204841086724, b`, with the bits `0x73` in `b`.
- **Observed for `shr`** (2026-12-07, with `ptxas -O0` and with the optimizer on; 9.7.9.9
  says of the amount what 9.7.9.8 says). `shr.b64`, `shr.u64` and `shr.s64 d, a, b` with
  `b` a `.b32` register last written by `ld.global.f32` or by `add.f32` shift by the
  amount the bits of `b` have as a float, converted to an integer: with `.b64` and `.u64`
  to an unsigned one, so the bits of `1.0` shift by 1, of `3.0` by 3, of `40.0` by 40,
  and those of `-1.0`, `-3.0`, a NaN and the subnormal numbers 3 and 5 by 0; with `.s64`
  to a signed one, so `1.0`, `3.0` and `40.0` shift as for the others, a NaN and 3 and 5
  by 0, and `-1.0` and `-3.0` by a negative amount, which shifts every bit out and gives
  what the section gives for those bits (0, or all ones for a negative value). Seen for
  the values `0xdeadbeefcafef00d` and `0x123456789abcdef5` and the constant `-3`: 84
  cases. The bits of `100.0` and `1e10` give the section's result for each of the three
  types, as both amounts are 64 or more. The 16- and 32-bit types of `shr` with the same
  amounts give the section's result.
- **Reading.** The assembler keeps, for a `.b32` register, that a floating-point value was
  put in it, and for a 64-bit shift converts that value to an integer amount. The code
  `ptxas -O0` makes for `shr.b64` and `shr.u64` has `F2I.U64.TRUNC`, and for `shr.s64`
  `F2I.S64.TRUNC`, on the amount before the shift.
- **Not checked.** Other floating-point instructions that write a `.b32` register (the
  machine code has the conversion after `mul.f32` too, read from the code, not run); a
  component of a `.b32` vector register written by one; other instructions with a 32-bit
  operand beside 64-bit ones, but `mad.wide.u32` and `mad.wide.s32`: there a `.b32` register
  that `ld.global.f32` or `add.f32` wrote, as `a` or as `b`, is read as its bits, beside a
  64-bit `c`, and so is a `.b64` register that `ld.global.f64` or `add.f64` wrote as `c`
  (2026-12-08, `scripts/probes/mad.py`, at `-O0` and `-O3`).
- **Reproduce.** `scripts/probes/shl.py`, the cases `... in a .b32 written by ld.f32` and
  `... in a .b32 written by add.f32`, listed under D17 in its `DEVIATES`, at `-O0` and
  `-O3`. For `shr`: `scripts/probes/shr.py`, the cases of the same names listed under D17
  in its `DEVIATES`, at `-O0` and `-O3`.
- **Core.** `shl.b64` with a `.b32` register, or a component of a `.b32` vector register, as
  the amount is not defined (`Shl.floatAmount`): a decoder does not see which instruction
  last wrote a register, so the form is refused whatever wrote it, and the refusal does
  not depend on what other writers do. A `.u32` or `.s32` register and a constant are
  amounts of `.b64` as the section says, and so is a `.b32` register with `.b16` and
  `.b32`: the two writers seen, `ld.global.f32` and `add.f32`, cannot put their result
  into a register of an integer type (`ptxas` refuses both: "Arguments mismatch"). Other
  instructions with a floating-point source can write one (`set.eq.u32.f32`); whether the
  assembler converts such a register was not looked at. The same for `shr.b64`, `shr.u64`
  and `shr.s64` (`Shr.floatAmount`), and a `.b32` register stays an amount of the 16- and
  32-bit types of `shr`.

### D18. `bfe.u64` and `bfe.s64` with a start or a length above 255 in a register

- **Spec.** "Operands b and c are type .u32, but are restricted to the 8-bit value range
  0..255", and the semantics block keeps the low 8 bits of each: `pos = b & 0xff;`,
  `len = c & 0xff;` (9.7.1.20). A register holds 32 bits, and nothing keeps a value above
  255 out of one.
- **Observed** (2026-12-08, with `ptxas -O0` and with the optimizer on). `bfe.u64` and
  `bfe.s64 d, a, b, c` with `b` or `c` a register whose value is above 255 read it as an
  unsigned 32-bit number, all of its bits: `bfe.u64` of `0xdeadbeefcafef00d` from `0x100`
  with length 8 gives 0 (the start is beyond the most significant bit), where the section
  starts at 0 and gives `0xd`; from 0 with length `0x108` the whole value, where the section
  has the length 8; from 3 with length `0x100` the value shifted right by 3, where the
  section has the length 0 and gives 0; `bfe.s64` from `0x13c` with length 8 all ones, where
  the section starts at 60 and gives `0xfffffffffffffffd`. Seen for 208 cases of the two
  types, with `0x100`, `0x1200`, `0xffffff00` and `0x80000000` added to a start and a length
  in 0..255, as `b`, as `c` and as both, in `.u32`, `.s32` and `.b32` registers and in a
  component of a `.v2 .u32` register, and with the bits of floating-point values that
  `ld.global.f32` or `add.f32` wrote (the bits of `3.0` are a start of `0x40400000`, and
  not 0 as for the section nor 3 as a conversion would give, D17), and with `0x105` in each
  component of a `.v2` and a `.v4 .u32` register: 244 cases, of which 199 differ from the
  section, and every one of the 244 is what the semantics block gives without the two
  masks. With values 0..255 in registers, and with every constant, the two types give the
  section's result (10,004 of 10,012 cases; the eight others are D1); `bfe.u32` and `bfe.s32` with the same registers keep the
  low 8 bits, as the section says.
- **Reading.** `sm_120` has no 64-bit bit field extract: the code of `ptxas -O0` for
  `bfe.u64` and `bfe.s64` builds the field with 64-bit shifts by `b` and `c` as they are
  (`SHF.R.U64`, `SHF.R.S64`, a mask `(1 << c) - 1`), where for the 32-bit types it takes
  the low byte of each (`PRMT ... 0x4`, `PRMT ... 0x5`) before `SHF.R` and `SGXT`.
- **Not checked.** Other values above 255 than those listed.
- **Reproduce.** `scripts/probes/bfe.py`, the cases listed under D18 in its `DEVIATES`, at
  `-O0` and `-O3`; the probe checks every one of the 244 against the semantics block without
  its two masks too (`nomask`), and prints how many give that.
- **Core.** The forms decode, and the check is at run time (review round 1 of the unit: a
  refusal in the decoder refused `bfe.u64 d, a, b, 0` with `b` in a register, whose result
  is 0 for every start). The program of `bfe.u64` and `bfe.s64` reads `b` and `c` as `.u32`,
  32 bits each as the device does; where one of them is above 255 it stops as `unsupported`
  (`Bfe.outside`, `Bfe.behaves_exec_outside`), and otherwise it gives the section's result
  (`Bfe.behaves_exec`), which the device gives too. The rule is a value above 255 and nothing
  more, which is on the safe side: the program also stops where only `b` is above 255 and the
  length is 0, though there the section gives 0 for every start and the device gives 0 too
  (review round 2 of the unit). Only a register can hold such a value: a
  constant `b` or `c` is in 0..255, as `ptxas` asks. `bfe.u32` and `bfe.s32` never stop so
  (`Bfe.outside_of_width`). The random programs keep a register `b` or `c` of the 64-bit
  types in 0..255 with an `and.b32` just before the instruction, as a program that stops
  cannot be compared with the device.

### D19. `bfe.s32` with a constant start beyond the most significant bit, with the optimizer

- **Spec.** "If the start position is beyond the msb of the input, the destination d is
  filled with the replicated sign bit of the extracted field"; by the semantics block, for
  `.s32` with a length other than 0, `sbit = a[min(pos+len-1,msb)]`, which is `a[31]`
  (9.7.1.20). So `bfe.s32 d, a, 32, 1` is 0 where `a` is not negative, and all ones where
  it is.
- **Observed** (2026-12-08). Assembled with the optimizer on (`ptxas -O3`), `bfe.s32 d, a,
  p, n` with constants `p` from 32 to 255 and `n` from 1 to 255 gives all ones whatever `a`
  is: also for `a` = 0 and for `a` = `0x35010ff2`. Seen for 106 cases (the starts 32, 33,
  100, 127, 128, 200, 254 and 255 with thirteen lengths each, and two with `a` = 0). With
  the length 0 it gives 0, as the section does. With `ptxas -O0`, with a start or a length in
  a register, and with `bfe.s64` and `bfe.u32`, it gives the section's result.
- **Reading.** The optimizer replaces the instruction by the constant -1 (`MOV R5,
  0xffffffff`) without reading `a`, where without it the code extracts the field
  (`SHF.R.S32.HI` by the start, `SGXT`).
- **Not checked.** Other optimization levels than `-O3`; `bfe.s32` whose start the
  optimizer knows through a register.
- **Reproduce.** `scripts/probes/bfe.py -O3`, the cases listed in its `DEVIATES_O3`.
- **Core.** Outside the model, which is of a module assembled without the optimizer
  (`docs/design.md`, 9.1). The core gives the sign of `a` in every bit, as the spec says and
  as the device does with `ptxas -O0`.

### D20. `bfe.u32` and `bfe.s32` with the start in a component of a vector register other than the first

- **Spec.** "Source b gives the bit field starting bit position", a `.u32` operand
  (9.7.1.20); a component of a vector register is an operand like a scalar register (5.4.2).
- **Observed** (2026-12-08, with `ptxas -O0` and with the optimizer on). `bfe.u32` and
  `bfe.s32 d, a, v.y, c` (and `v.z`, `v.w`) give 0: `bfe.u32` of `0xcafef00d` from 3 with
  length 8 gives 0, where the section gives 1. Seen for `.y` of a `.v2 .u32` register and
  `.y`, `.z` and `.w` of a `.v4 .u32` register, with four starts and lengths and `c` a
  register and a constant: 64 cases, every one 0. The start in `.x`, and the length in any
  component, give the section's result; so do `bfe.u64` and `bfe.s64` with a start or a
  length of 0..255 in any component. Found by `lake exe instrfuzz`: 48 of 200 programs of
  seed 932 differed once `bfe` was in the fuzzer; the six of the first twenty that were
  looked at end in such a `bfe`, and in one (program 951) the driver rejected the module.
  `ptxas -O0` crashes with a segmentation fault on
  `.reg .v2 .u32 %v; ... mov.u32 %v.y, %t; mov.u32 %v.x, 0x55; bfe.u32 %d, %a, %v.y, 8;`,
  and assembles it when `%v.x` is written first.
- **Reading.** For the 32-bit types the assembler puts the start and the length into one
  register, a byte each, and extracts them (`PRMT ... 0x4`, `PRMT ... 0x5`). With the start
  in `.x` the code is that; with it in another component it is `PRMT R0, RZ, R0, 0x0` for the
  start and the length, which takes both bytes from the zero register.
- **Not checked.** Other vector types than `.u32` (`.s32`, `.b32`); other instructions that
  take a byte position (`bfi`, `prmt`).
- **Reproduce.** `scripts/probes/bfe.py`, the cases listed under D20 in its `DEVIATES`
  (`... in component .y of a .v2 ...`), at `-O0` and `-O3`.
- **Core.** `bfe.u32` and `bfe.s32` with `b` a component other than the first are not
  defined (`Bfe.laterComponent`). `b` in the first component, and `c` in any component, are
  defined as the section says. With the 64-bit types `b` in any component is read as the
  section says (where it is in 0..255; D18 for the rest).

### D21. `abs.f64` of a negative or a signalling NaN

- **Spec.** "For abs.f64, NaN input is passed through unchanged. Future implementations may
  comply with the IEEE 754 standard by preserving payload and modifying only the sign bit"
  (9.7.3.9, Notes). So the result is the bits of the operand, its sign too.
- **Observed** (2026-12-08). Assembled with `ptxas -O0`, `abs.f64 d, a` with a signalling NaN
  in a register `a` gives that NaN made quiet, with its sign and payload:
  `0xfff0000000000001` gives `0xfff8000000000001`, `0x7ff4000000000000` gives
  `0x7ffc000000000000`; a quiet NaN comes out unchanged, of either sign. Seen with the
  register loaded from memory and written by a `mov` of a constant, `.f64` and `.b64`
  registers, a component of a `.v2` register as the source and as the destination, under a
  guard that holds, and with the destination the source. With a constant as the operand the
  assembler computes the result: the sign is cleared, and a signalling NaN is not made quiet
  (`0dfff8000000000123` gives `0x7ff8000000000123`, `0dfff0000000000001` gives
  `0x7ff0000000000001`). With the optimizer on (`ptxas -O3`) a register a `mov` of a
  constant wrote gives the same as a constant; one loaded from memory the same as with
  `-O0`. So the NaNs that deviate are those with the sign bit set, quiet or signalling (where
  the assembler knows them), and the signalling ones of either sign (where it does not, and
  with `-O3` the negative ones). A positive quiet NaN comes out unchanged on every path: 25
  cases of four such NaNs with different payloads (`0x7ff8000000000000`,
  `0x7ff8000000012345`, `0x7ff80000005a5a50`, `0x7fffffffffffffff`), from loaded registers,
  constants, registers a `mov` of a constant wrote, `.b64` registers, components (also under a
  guard) and under a guard that holds, at `-O0` and at `-O3`. Of the probe's 23 cases of a
  negative or a signalling NaN that are executed, 18 differ from the section at `-O0`, and 18
  at `-O3` (a positive signalling NaN a `mov` wrote comes out unchanged there, and a negative
  quiet one does not). `abs.f32` of a NaN gives some NaN, as the section says ("unspecified
  NaN").
- **Reading.** Where the instruction runs on the device, it handles a NaN as an arithmetic
  operation does (made quiet) and keeps the sign; where the assembler folds it, it clears the
  sign bit, which is the "future" behaviour the section names. Neither is "passed through
  unchanged" for every NaN; both are for a positive quiet NaN.
- **Not checked.** Other optimization levels than `-O0` and `-O3`; the machine code.
- **Reproduce.** `scripts/probes/abs-float.py` and `abs-float.py -O3`, the cases of
  `abs.f64` with a NaN operand (D21 in its `deviates`).
- **Core.** `abs.f64` decodes; its program stops as `unsupported` where the operand is a NaN
  whose sign bit is set or whose quiet bit (bit 51) is clear, a negative quiet NaN in a
  register too, since the assembler may know the register's value (`AbsFloat.refused`,
  `AbsFloat.behaves_exec_refused`; review round 1 of the unit narrowed it from every NaN). A
  positive quiet NaN it passes through unchanged, without asking the oracle, as the section
  says and the device does (`AbsFloat.behaves_exec_quiet`). For a number, a zero or an
  infinity it gives the operand with its sign cleared. The random programs give `abs.f64` no
  NaN, a positive quiet one neither: a NaN in its source register is replaced just before
  (`genAbsFloat`).

### D22. `testp` under a guard

- **Spec.** "All instructions have an optional guard predicate which controls conditional
  execution of the instruction" (9.3, `@{!}p`): where the guard does not hold, the
  instruction is not executed. `testp` "returns a predicate value of 1 if True and 0 if
  False" (9.7.3.1) and says nothing else about guards.
- **Observed** (2026-12-09, results with `ptxas -O0` and with `-O3`). A guarded `testp` is
  executed whatever its guard: `@g testp.notanumber.f32 p, a` with `g` false sets `p` to
  whether `a` is a NaN. `scripts/probes/testp.py` has 384 guarded cases: each of the six
  tests with `.f32` and `.f64`, on four values, under eight guards (`@g` and `@!g` with `g`
  true and false, and the destination as its own guard, `@p` and `@!p`, with `p` true and
  false), the guards set at run time from words of memory. In 192 the guard holds, and each
  gives what the section says. In 192 it does not hold, and each gives the result of the
  test: in 144 of them that differs from the value `p` had before, which the section says it
  keeps, and in 48 it coincides with it. The probe prints these three numbers. The same at
  `-O0` and `-O3`.
- **The control.** In the same kernel, just before each `testp`, a
  `setp.eq.u32 c, one, one` under the same guard, with `c` false before: it is set exactly
  where the guard holds and keeps its value where the guard does not, in all 384 cases, at
  `-O0` and `-O3`. So the guards and the harness are right, and only `testp` loses its guard.
- **The code.** `cuobjdump -sass` of a module with `@g setp.eq.u32 c, one, one;` and
  `@g testp.notanumber.f32 p, a;` (`g` from a word of memory), `ptxas -O0`:

  ```
  ISETP.EQ.U32.AND P1, PT, R0, RZ, PT          // g
  ISETP.EQ.U32.AND P2, PT, R0, R0, PT          // the control's comparison
  PLOP3.LUT P2, PT, P1, P2, PT, 0x80, 0x8      // ... merged with c under g
  PLOP3.LUT P0, PT, P1, P0, PT, 0x8, 0x80
  PLOP3.LUT P2, PT, P2, P0, PT, 0xf8, 0x8f
  LOP3.LUT R4, R4, 0x7fffffff, RZ, 0xc0, !PT   // testp: |a|
  ISETP.GT.U32.AND P0, PT, R4, R0, PT          //        |a| > 0x7f800000 (R0 = 0x7f800000)
  SEL R0, RZ, 0x1, !P0                         // selp of p: the test, unguarded
  ```

  The guard `P1` reaches the control and not the `testp`, and the old value of `p` is not
  even loaded from memory. With `-O3` the same: `ISETP.GT.U32.AND P1, PT, R4, 0x7f800000`
  and `SEL R5, RZ, 0x1, !P1` for the `testp`, the guard folded into the control only. SASS
  was looked at for these two, and before that for `@g`/`@!g` with `.notanumber.f32`,
  `.normal.f32`, `.finite.f32`, `.subnormal.f64` and `@p testp.notanumber.f32 p, a`, at `-O0`
  and `-O3`: in none is the guard computed for the `testp`. For the other forms and guards
  there are only the results of the probe.
- **Not checked.** Whether the driver's compiler does the same with the PTX text; other
  targets and toolkits.
- **Reproduce.** `scripts/probes/testp.py` (`deviates`, and the line `guarded cases: ...`),
  also with `-O3 --no-exhaustive`.
- **Core.** Not defined: the decoder of `testp` answers `unsupported` for every guarded
  `testp` (whether a guard holds is not known when a module is decoded). Without a guard
  every form is defined, and the device does what the section says.

### D23. `cvt.rm.ftz.f16.f32` and `cvt.rp.ftz.f16.f32`: a subnormal source is not flushed

- **Spec.** "Modifier .ftz may be specified to flush single-precision subnormal inputs and
  results to sign-preserving zero. Modifier .ftz can only be specified when either .dtype
  or .atype is .f32 and applies only to single precision (.f32) inputs and results"
  (Floating Point Notes of 9.7.10.24). A subnormal `.f32` source is a zero of its sign, and
  a zero converts to that zero.
- **Observed** (2026-12-09, with `ptxas -O0`). `cvt.rp.ftz.f16.f32` of `0x00000001`, the
  smallest subnormal number, gives `0x0001`, the smallest subnormal `.f16` number, where the
  section gives `+0`; `cvt.rm.ftz.f16.f32` of `0x80000001` gives `0x8001`, where the section
  gives `-0`; `cvt.rp.ftz.sat.f16.f32` of `0x007fffff` gives `0x0001`. On every one of the
  probe's 377 sources each of `cvt.rm.ftz.f16.f32`, `cvt.rp.ftz.f16.f32`,
  `cvt.rp.ftz.sat.f16.f32` and `cvt.rm.ftz.sat.f16.f32` gives what the same form without
  `.ftz` gives: the source is not flushed. That differs from the section on the positive
  subnormal sources under `.rp` (with `.sat` and without) and the negative ones under `.rm`,
  23 of the 46 subnormal sources of each of the three forms, and on no other source. A
  negative subnormal source under `.rp` and a positive one under `.rm` give a zero of the
  sign either way, and so does `cvt.rm.ftz.sat.f16.f32`, where `.sat` makes the negative
  result `+0`. With `.rn` and `.rz` a subnormal `.f32` number, far below half the smallest
  `.f16` number, is a zero of its sign either way. `.ftz` with the other conversions from
  `.f32` in the directed modes flushes as the section says (`cvt.{rm,rp}.ftz.bf16.f32`,
  `cvt.ftz.f64.f32`, `cvt.{rmi,rpi}.ftz` to each integer type: `cvt.rpi.ftz.s32.f32` of
  `0x00000001` is 0, and 1 without `.ftz`), and so does `.ftz` on an `.f32` result.
- **Not checked.** Whether the optimizer of the assembler does the same.
- **Reproduce.** `scripts/probes/cvt-float.py`, the forms of `UNSUPPORTED`: each is compared
  on all its sources with the form without `.ftz`, and the sources on which it differs from
  the section with the set the model refuses.
- **Core.** Not defined: the program of `cvt.rp.ftz{.sat}.f16.f32` with a positive subnormal
  source and of `cvt.rm.ftz.f16.f32` with a negative one stops as `unsupported`
  (`Cvt.refused`); every other source of these forms is defined.

### D24. The address of an element of an array of vectors

- **Spec.** A vector variable has an "overall size (vector length times base-type size)"
  (5.4.2). An array declaration reserves elements of the declared type: "The size of the
  array specifies how many elements should be reserved" (5.4.3). "Arrays of all types can
  be declared, and the identifier becomes an address constant in the space where the array
  is declared", and "Array elements can be accessed ... by indexing into the array using
  square-bracket notation" (6.4.2); `mov.u32 ptr, A[5]` moves "the address of A[5]"
  (9.7.10.3). So an element of `.shared .v4 .u32 sv[4]` is one `.v4 .u32` of 16 bytes, and
  `sv[1]` is 16 bytes after `sv`.
- **Observed** (2026-12-09, `ptxas -O0`, CUDA 13.2). `mov.u64 %b, sv[1]` gives the address
  of `sv` plus 4, the size of the base type. For arrays of scalars of one dimension the
  index steps by the element, as the spec says (`s[5]` of a `.b8` array is 5 bytes after
  `s`, `s4[3]` of a `.u32` array 12 bytes after `s4`, with a constant and with a register
  as index).
- **Also observed, not a deviation.** For `.shared .u32 s2d[4][4]`, `s2d[1]` is 4 bytes
  after `s2d`: the base element. A C reading would give the second row, 16 bytes after;
  the text does not say how one index applies to an array of two dimensions.
- **Reading.** The assembler indexes the array as if it were an array of its base type.
- **Not checked.** `ld` and `st` with an array element as address (not defined in the
  model, `Instructions/Address.lean`); `.v2` and other base types.
- **Reproduce.** `scripts/probes/mov.py`, `device: array elements` (the check of D24; the
  other lines of that kernel are observations).
- **Core.** `mov` of the address of an array element is not defined at all
  (`unsupported`): a program sees of a variable only the bytes of its declared type
  (`Ctx.elems`: 16 for `.v4 .u32`, 4 for `.u32 s2d[4][4]`, the same as for `.b128` and
  `.u32`), so the forms that differ cannot be told from the others. The declarations are
  visible to the check of the whole module (`Instructions.checkModule`): a later unit can
  refuse there the address of an element of an array of vectors or of more than one
  dimension, and define the rest with `Ctx.elems`.

### D25. `bfi.b64` with a start or a length above 255 in a register

- **Spec.** "Operands c and d are type .u32, but are restricted to the 8-bit value range
  0..255", and the semantics block keeps the low 8 bits of each: `pos = c & 0xff;`,
  `len = d & 0xff;` (9.7.1.21). A register holds 32 bits, and nothing keeps a value above
  255 out of one.
- **Observed** (2026-12-09; `ptxas -O0` and `-O3` agree). `bfi.b64 f, a, b, c, d` with `c`
  or `d` a register whose value is above 255 does the semantics block without the two
  masks: it reads `c` and `d` as unsigned 32-bit numbers, all of their bits. With
  `a` = `0xdeadbeefcafef00d` and `b` = `0x0123456789abcdef`: at `0x100` with length 8 it
  gives `b` (the start is beyond the most significant bit), where the section inserts at 0
  and gives `0x0123456789abcd0d`; at 0 with length `0x100` it gives `a`, where the section
  has the length 0 and gives `b`; at 60 with length `0x100` `0xd123456789abcdef`, where the
  section gives `b`. For a 64-bit type the block without the masks cannot be told from
  clamping `c` and `d` at 255: a start of 255 is beyond the msb as a larger one is, and a
  length of 255 reaches the msb as a larger one does. Seen with the values `0x100`, `0x101`,
  `0x11f`, `0x13f`, `0x140`, `0x1204`, `0x80000000`, `0x80000003`, `0xffffff05` and
  `0xffffffff` as `c` with four lengths, as `d` with four starts, and the first five as
  both; with 100 random 32-bit values of each; in `.u32`, `.s32` and `.b32` registers and in
  components of `.v2` and `.v4` registers of these types; and with the bits of
  floating-point values that `ld.global.f32` or `add.f32` wrote: 300 cases of `.b64` with a
  register above 255, of which 179 differ from the section, and every one of the 300 is the
  block without the masks. Below the edge, 318 cases of `.b64` with 254 or 255 in a register
  give the section's result, as do all other cases with values 0..255 in registers and with
  constants. `bfi.b32` keeps the low 8 bits, as the section says: 306 cases with a register
  above 255 and 319 with 254 or 255 give the section's result, and in 152 of the 306 the low
  8 bits and clamping at 255 give different results (`0x101` as the start is 1, not 255),
  and the device gives the low 8 bits in each. The probe has 44,849 cases in all.
- **Reading.** The same cause as D18 of `bfe`. The code `ptxas -O0` makes for `bfi.b64`
  shifts by `c` and `d` as they are, with no mask: the mask of the field is
  `((1 << d) - 1) << c` built with `SHF.L.U64.HI` and `SHF.L.U32` by the whole 32-bit
  registers, as the code of `bfe.u64` builds `(1 << c) - 1` and shifts by `b`. For
  `bfi.b32` it takes the low byte of each (`PRMT ... 0x4`, `PRMT ... 0x5`) before `BMSK`.
- **Not checked.** Other values above 255 than those listed.
- **Reproduce.** `scripts/probes/bfi.py`, the cases listed under D25 in its `DEVIATES`,
  at `-O0` and `-O3`; the probe checks every one of the 300 against the semantics block
  without its two masks too (`nomask`), and prints how many give that.
- **Core.** As for D18: the forms decode, and the check is at run time. The program of
  `bfi.b64` reads `c` and `d` as `.u32`, 32 bits each as the device does; exactly where one
  of them is above 255 it stops as `unsupported` (`Bfi.outside`, `Bfi.behaves_exec_outside`),
  and otherwise it gives the section's result (`Bfi.behaves_exec`). The rule is a value
  above 255 and nothing more, which is on the safe side: the program also stops where the
  device gives the section's result (a length above 255 whose low 8 bits are 0 with a start
  beyond the msb, for one). A constant `c` or `d` above 255 is refused by the decoder
  already, as with `bfe`: it is not PTX for `ptxas` (`Bfi.fieldConstant`). `bfi.b32` never
  stops so (`Bfi.outside_of_width`). The random programs keep a register `c` or `d` of
  `.b64` in 0..255 with an `and.b32` just before the instruction.

### D26. `bfi.b32` with the start in a component of a vector register other than the first

- **Spec.** "Source c gives the starting bit position for the insertion", a `.u32` operand
  (9.7.1.21); a component of a vector register is an operand like a scalar register (5.4.2).
- **Observed** (2026-12-09; `ptxas -O0` and `-O3` agree). `bfi.b32 f, a, b, v.y, d` (and
  `v.z`, `v.w`) gives `b`, whatever the start and the length are: `bfi.b32` of `0xcafef00d`
  into `0x89abcdef` at 0 (in `.y`) with length 32 gives `0x89abcdef`, where the section
  gives `0xcafef00d`; at 3 with length 8 `0x89abcdef`, where the section gives
  `0x89abc86f`. Seen for `.y` of a `.v2` register and `.y`, `.z` and `.w` of a `.v4`
  register, each of type `.u32`, `.s32` and `.b32`, with four starts and lengths and `d` a
  register and a constant, and with `d` in the next component of the same register: 100
  cases, every one `b`, of which 76 differ from the section. The 24 others agree with it
  because the bits inserted are the bits they replace: all have the start 8 and the length
  5 (or `0x105`, whose low 8 bits are 5), and the low five bits of `a` (`0x0d`) are bits 8
  to 12 of `b` (`0x89abcdef`), so `b` is the section's result there too; twelve such cases
  for each of the two lengths. Beside them, as the section says: `c` in `.x` (50 cases),
  `d` in each component with `c` a register, a constant or in `.x` (144 cases), and
  `bfi.b64` with `c` of 0..255 in each component (132 cases). A component of a
  register of another size (`.v2 .b64`, `.v2 .b16`) is not a `c` or `d` `ptxas` takes, with
  either type ("Arguments mismatch"). `ptxas -O0` crashes with a segmentation fault on a
  small kernel with `mov.b32 %v.x, 0x55; mov.b32 %v.y, %c; bfi.b32 %f, %a, %b, %v.y, %d;`
  and a `.v2 .u32` register `%v` (in either order of the two `mov`), as it does for `bfe`
  (D20); with `.x` written again after `.y` it assembles. The probe, whose kernel is larger,
  assembles. The probe has 44,849 cases in all.
- **Reading.** The same cause as D20 of `bfe`, seen in the machine code of `bfi`
  (`cuobjdump -sass` of a module assembled with `ptxas -O0`). With `c` in `.y` of a
  `.v4 .u32` register, in `.z` of one, and in `.y` of a `.v2 .u32` register (with `.x`
  written again after `.y`, so that `ptxas` does not crash), the code loads `a` and `b` and
  neither `c` nor `d`, and is:

  ```
  MOV R5, 0x4
  PRMT R5, RZ, R5, 0x0
  MOV R6, 0x5
  PRMT R6, RZ, R6, 0x0
  BMSK R6, R5, R6
  SHF.L.U32 R0, R0, R5, RZ
  LOP3.LUT R4, R0, R6, R4, 0xe2, !PT
  ```

  The start (`R5`) and the length (`R6`) are bytes of the zero register `RZ`, so both are 0,
  the mask `BMSK` builds is empty, and the result is `b` (`R4`). With `c` in `.x`, and with
  scalar registers, the code packs the low bytes of `c` and `d` into one register
  (`SHF.L.U32 R4, R4, 0x8, RZ`; `LOP3.LUT R7, R4, 0xff00, R7, 0xe2, !PT`) and takes them with
  `PRMT R4, RZ, 0x4, R7` and `PRMT R7, RZ, 0x5, R7` before `BMSK`.
- **Not checked.** `c` in a component together with `d` in another vector register.
- **Reproduce.** `scripts/probes/bfi.py`, the cases listed under D26 in its `DEVIATES`
  (`... in component .y of a .v2 ...`), at `-O0` and `-O3`; the probe checks every one of the
  100 to give `b`, and prints how many do. `instructions.sh`, `bfi-start-64-component`.
- **Core.** `bfi.b32` with `c` a component other than the first is refused by the decoder,
  exactly that operand shape (`Bfi.laterComponent`). `c` in the first component, and `d` in
  any component, are defined as the section says. With `.b64` `c` in any component is read
  as the section says (where it is in 0..255; D25 for the rest).

### D27. `set` under a guard, with a floating-point destination type or a 16-bit source type

- **Spec.** "Threads with a False guard predicate do nothing" (9.7.14.2): the destination
  of `set` keeps its value.
- **Observed** (2026-12-09, `ptxas -O0` and `-O3` alike). Under a guard that does not hold
  (`@p` with `p` false, `@!p` with `p` true), with and without a Boolean operator, `set`
  changes its destination where the destination type is `.f32` or the source type is
  `.b16`, `.u16` or `.s16`. The value it leaves is a fixed function of the value `v` the
  destination held, because the assembler emits the comparison and a select of its 0 or
  `0xffffffff` into the destination under the guard, and then converts the destination
  with instructions that carry no guard. From the disassembly (`cuobjdump -sass`, `-O0`):
  * `@!%t set.ls.s32.u16 d, h, h`: `ISETP.LE.U32.AND P1, PT, R4, R5, PT`; `SEL R4, RZ,
    0xffffffff, !P1`; `PLOP3.LUT P0, ...` (the guard); `SEL R0, R4, R0, P0` (the old value
    where the guard does not hold); then `PRMT R0, R0, 0x9910, RZ`, without the guard: the
    sign extension of the low 16 bits of the destination.
  * `@%f set.lt.f32.u32 d, a, b`: `ISETP.LT.U32.AND P1, PT, R6, R7, PT`; `SEL R0, RZ,
    0xffffffff, !P1`; `SEL R0, R0, R4, P0` (R4 the old value); then `IABS R0, R0` and
    `I2FP.F32.S32 R0, R0`, without the guard: the single nearest to the absolute value of
    the destination as a 32-bit signed integer. With `-O3` the comparison and the first
    `SEL` carry the guard (`@!P0`), and `IABS` and `I2FP.F32.S32` still do not.
  * With `.f32` and a 16-bit source type both happen: the sign extension of the low 16
    bits, then the absolute value and the conversion.

  | destination type, source type | `v` before | after |
  |---|---|---|
  | `.u32` or `.s32`, `.b16`/`.u16`/`.s16` | `0x5a5a5a5a` | `0x00005a5a` |
  | | `0x00008000` | `0xffff8000` |
  | | `0x80000000`, `0x3f800000` | `0` |
  | | `0x0000ffff`, `0xffffffff` | `0xffffffff` |
  | `.f32`, a source type of 32 or 64 bits | `0x5a5a5a5a` | `0x4eb4b4b5`, 1515870810.0, the value of `0x5a5a5a5a` as an integer |
  | | `0x3f800000` | `0x4e7e0000`, 1065353216.0 |
  | | `0x00008000` | `0x47000000`, 32768.0 |
  | | `0xffffffff` | `0x3f800000`, 1.0 (the absolute value of -1) |
  | | `0x80000000` | `0xcf000000`, -2^31 (its own absolute value as a 32-bit integer) |
  | `.f32`, `.b16`/`.u16`/`.s16` | `0x5a5a5a5a` | `0x46b4b400`, 23130.0 |
  | | `0x0000ffff`, `0xffffffff` | `0x3f800000`, 1.0 (the absolute value of -1 of 16 bits) |
  | | `0x00008000` | `0xc7000000`, -32768.0 (its own absolute value as a 16-bit integer) |
  | | `0x80000000`, `0x3f800000` | `0` |
  | any | `0` | `0` |

  A `.v2 .f32` component as destination (`.x` or `.y`) gets the same from its own value,
  and not the value of the first component as with D1. What stays right: a guarded `set`
  with the destination type `.u32` or `.s32` and a source type of 32 or 64 bits keeps its
  destination where the guard does not hold (448 cases) and writes the section's value
  where it holds; and every guarded `set` with a guard that holds gives what the section
  says, also with `.f32` and with a 16-bit source type (616 cases with the three
  destination types, a `.b32` destination with `.f32` and eight `.v2 .f32` components).
  `setp` with the same comparison and type under the same guard, run beside each case,
  keeps its predicate where the guard does not hold, with each of the eleven types.
- **Found** by the random programs of the unit of `set` (`instrfuzz 40 7`, focus `set`,
  program 29: `@!%preda set.ls.or.s32.u16 %s32b, %b16a, %b16b, (-(4294967295));` with
  `%preda` true left `%s32b`, which held `0x80000000`, at 0) and by its probe.
- **The grid.** `scripts/probes/set.py`: each of the eleven source types, a comparison that
  holds and one that does not, the four guards (two that hold, two that do not), with and
  without `.xor`, over seven values before (`0x5a5a5a5a`, `0x80000000`, `0x00008000`,
  `0x3f800000`, `0x0000ffff`, `0xffffffff`, 0), each case with the three destination types:
  1,232 cases, 616 under a guard that does not hold, of which 528 differ from the section
  (all but those over 0); the example of the section `@p set.lt.and.f32.s32` with the guard
  false, which differs too; and `.x` and `.y` of `.v2 .u32` and `.v2 .f32` registers under
  each guard. `kept` gives the rule, and the probe fails if the device leaves it. The same
  with `set.py -O3`.
- **Not checked.** Components as destination with a 16-bit source type and an integer
  destination type. The packed types (`.u16x2` and the others, 16-bit elements in a `.b32`
  operand): this `ptxas` does not take them (PTX 9.4), so whether they share the fault is
  not known.
- **Reproduce.** `scripts/probes/set.py` and `set.py -O3`.
- **Core.** Not defined: the decoder of `set` answers `unsupported` for `set` under a guard
  with the destination type `.f32` or a source type of 16 bits (`SetCompare.guardAgrees`),
  also where the guard holds and the device agrees with the section: whether the guard holds
  is not known when the instruction is decoded (as with `testp`, D22). The random programs
  give these forms no guard.
- **Half-precision `set` (9.7.8.1)**, added 2026-12-11 (RTX 5090, CUDA 13.2, `ptxas -O0` and
  `-O3`). The same under a guard that does not hold, with and without a Boolean operator:
  * the destination types `.u32` and `.s32` with the source type `.f16` or `.bf16` get the
    sign extension of the low 16 bits, as above for a 16-bit source type;
  * the destination types `.f16` and `.bf16`, with every source type, get the integer in the
    32-bit machine register converted to the format. The disassembly (`-O0`,
    `@%p set.lt.f16.f32 h, f, f`): `FSETP.LT.AND P1, ...`; `SEL R0, RZ, 0xffffffff, !P1`;
    `SEL R0, R0, R4, P0` (R4 the old value, where the guard does not hold); then `IABS R0, R0`
    and `I2F.F16 R0, R0` without the guard. The 16-bit register lives in a 32-bit one whose
    upper half the program does not set, so the value depends on bits outside the register
    and is no function of what it held (`0x0000` became `0x7c00` and `0x4ce0` in one kernel,
    stayed 0 in another).

  | destination type, source type | `v` before (16 bits) | after |
  |---|---|---|
  | `.u32` or `.s32`, `.f16`/`.bf16` | `0x5a5a5a5a` | `0x00005a5a` |
  | | `0x00008000` | `0xffff8000` |
  | | `0x80000000`, `0x3f800000` | `0` |
  | `.f16`, a 16-bit source type | `0x5a5a` | `0x75a6`, 23130.0 |
  | | `0x8000` | `0xf800`, -32768.0 |
  | | `0xffff` | `0x3c00`, 1.0 (the absolute value of -1) |
  | `.f16`, `.f32` or `.u32` source | `0x5a5a` | `0x75a6` |
  | | `0x8000` | `0x7800`, 32768.0 |
  | | `0xffff` | `0x7c00`, infinity (65535 rounded) |
  | | `0x0000` | `0x7c00` or `0`, by the upper half of the machine register |
  | `.bf16`, a 16-bit source type | `0x5a5a` | `0x46b5` |
  | | `0x8000` | `0xc700`, -32768.0 |
  | `.bf16`, `.f32` or `.u32` source | `0x8000` | `0x4700`, 32768.0 |
  | | `0x0000` | `0x4ce0` or `0`, by the upper half of the machine register |

  What stays right: the destination types `.u16`, `.s16`, `.f16x2` and `.bf16x2`, and `.u32`
  and `.s32` with `.f16x2` or `.bf16x2`, keep the destination where the guard does not hold
  (280 words), and every case under a guard that holds is as the section says (1,092 words).
  The grid: `scripts/probes/set-half.py`, each of the fifteen source types with every
  destination type it has, a comparison that holds, the four guards, with and without
  `.xor`, over seven values before (`0x5a5a5a5a`, `0x00008000`, `0x80000000`, `0x3f800000`,
  `0x0000ffff`, `0xffffffff`, `0x00007bff`, cut to the width of the destination): 840 cases,
  420 under a guard that does not hold, with 1,092 words, of which 812 are of the forms that
  change. The integer destinations are checked against the rule (`kept`); of the `.f16` and
  `.bf16` ones the probe asks that some change (292 cases with `-O0`, 260 with `-O3`). The
  decoder of half-precision `set` answers `unsupported` for those forms under a guard
  (`SetHalf.guardAgrees`), with the reason naming D27; the forms that keep the destination
  stay defined, and the random programs give them guards.

### D28. `bfi.b32` with a constant start and a constant length of 32 or more, with the optimizer

- **Spec.** `f = b; for (i=0; i<len && pos+i<=msb; i++) f[pos+i] = a[i];` (9.7.1.21): a
  length that reaches past the most significant bit inserts the bits of `a` from 0 up to
  `msb - pos` at `pos` to `msb`.
- **Observed** (2026-12-09). Assembled with the optimizer on (`ptxas -O3`), `bfi.b32 f, a,
  b, P, N` with constants `P` from 1 to 30 and `N` of 32 or more, `P + N > 32`, inserts
  `N mod 32` bits at `P`, but for `P` = 8, 16 and 24: with `a` = `0xcafef00d` and
  `b` = `0x89abcdef`, `P` = 1 and `N` = 32 give `0x89abcdef` (`b`), where the section gives
  `0x95fde01b`; `P` = 30 and `N` = 33 give `0xc9abcdef`, where the section gives
  `0x49abcdef`. Every case of the grid of constants (every start and length from 0 to 70,
  `a` and `b` as above) with such a `P` and `N` is what the block gives with the length
  `N mod 32`, and 595 of them differ from the section. Not affected: `P` = 0, 8, 16, 24 and
  from 31 on, lengths below 32, a start and a length in registers, and `bfi.b64`. With
  `ptxas -O0` the 595 cases give the section's result; they are among the 44,584 cases of
  the probe that give it there, of 44,849.
- **Not checked.** Other optimization levels than `-O3`; lengths above 70 with constants;
  a constant start with a length in a register; the machine code.
- **Reproduce.** `scripts/probes/bfi.py -O3`, the cases listed in its `DEVIATES_O3`.
- **Core.** Outside the model, which is of a module assembled without the optimizer
  (`docs/design.md`, 9.1), as D19. The core gives the section's result, as the device does
  with `ptxas -O0`.

### D29. `ld.shared::cluster` from the name of a variable, into another CTA

- **Spec.** "[var+immOff]: a sum of address of addressable variable var containing a byte
  address plus a constant integer byte offset" (6.4.1); "an address in shared memory can
  be read and written by any thread in a CTA cluster" (5.1.7), and `ld` with
  `.shared::cluster` reads at an address of the shared memory of the cluster (9.7.10.8).
  So in a cluster of two CTAs whose slices of the shared window are 16 MB apart,
  `ld.shared::cluster.u64 %y, [s+16777216]` in the CTA of rank 0 reads `s` of the CTA of
  rank 1.
- **Observed** (2026-12-09, RTX 5090, CUDA 13.2, `ptxas -O0`). The launch fails:
  `cuCtxSynchronize` returns error 715, `CUDA_ERROR_ILLEGAL_INSTRUCTION`, "an illegal
  instruction was encountered"; the same for `[s+-16777216]` in the CTA of rank 1. Each
  fails in a launch of its own, the other rank loading through a register; and both in one
  launch. The control: `ld.shared::cluster.u64 %y, [%so]` with the same address in a register reads
  the other CTA's `s` (101 and 100), and `[s+0]`, `[s+8]` read the CTA's own words.
  `st.shared::cluster` to `[s+16777216]` fails in the same way (an observation, for the
  unit of `st`).
- **Reading.** The assembler takes an address formed from the name of a variable as one
  in the shared memory of the CTA itself, also with `.shared::cluster`.
- **Not checked.** A named address that leaves the CTA's slice but no CTA of the cluster
  owns; clusters of more than two CTAs.
- **Reproduce.** `scripts/probes/ld-cluster-named.py` (and `scripts/probes/cluster.py`,
  `the other, from the name of its own`).
- **Core.** Nothing in the core. `ld` with `.shared::cluster` and an address formed from the
  name of a variable is not defined (`unsupported`) at run time exactly where the address,
  cut to the width of an address of the space, leaves the slice of the CTA in the shared
  window (`Ld.ownSlice`, `Windows.keeps`); inside the slice it is defined, and an address
  in a register is not affected. `st` with `.shared::cluster` the same (unit 9.7.10.11,
  `St.ownSlice`).
- **Observed with `st`** (2026-12-10, the same toolchain; `scripts/probes/st-cluster-named.py`):
  `st.shared::cluster.u64 [s+16777216], %w` in rank 0 and `[s+-16777216]` in rank 1 fail
  the launch with error 715, both in one launch and each in a launch of its own, the other
  rank storing through a register; the same addresses in a register write the other CTA's
  `s`, and `[s+8]` writes the CTA's own.

### D30. `slct.s32.s32` with a constant `c` near the sign bit, with the optimizer

- **Spec.** "If c >= 0, a is stored in d, otherwise b is stored in d", with `c` of the type
  `.s32` (9.7.7.4); an integer constant is "converted to the appropriate size" (4.5.1), its
  low 32 bits. So `c` = `2^31 - 1` selects `a`, and `c` = `-2^31` (or `0x80000000`) selects
  `b`.
- **Observed** (2026-12-09). Assembled with the optimizer on (`ptxas -O3`),
  `slct.s32.s32 d, a, b, c` with a constant `c`, or with `c` in a register that `mov.b32`
  wrote from a constant, selects `b` where the low 32 bits of `c` are `0x7f800001`,
  `0x7fc00000`, `0x7ffffffe` or `0x7fffffff`, and `a` where they are `0x80000000`: the
  reverse of the section. Thirteen cases of the probe: the constants `0x7f800001`,
  `0x7fc00000`, `2^31 - 2`, `2^31 - 1`, `0x17fffffff` (low bits `0x7fffffff`), `2^31`,
  `-2^31`, `0x180000000`, `0xffffffff80000000` (low bits `0x80000000`), and `0x7f800001`,
  `0x7ffffffe`, `0x7fffffff`, `0x80000000` moved into a register.
  - **The two changes.** On the device, as constants: `0x7f7fffff` and `0x7f800000` select
    `a`, as the section says, and `0x7f800001` selects `b`; `0x80000000` selects `a`, and
    `0x80000001` and `0x80000002` select `b`, as the section says. Moved into a register:
    `0x7f800000` selects `a`, `0x7f800001` `b`. So the optimizer's result differs from the
    section from `0x7f800001` on and back again after `0x80000000`; between `0x7fc00000`
    and `0x7ffffffe` the probe has no case.
  - **Not affected**, also with the optimizer: the other constants of the probe (0, 1, -1,
    `0xffffffff`, `-2^31 + 1`, `2^32`, `2^63`, `-2^32`, `WARP_SZ`); the same constants as `c`
    with each of the other ten `.dtype` (`.b16`, `.b32`, `.b64`, `.u16`, `.u32`, `.u64`,
    `.s16`, `.s64`, `.f32`, `.f64`), all of which were run; the constants of `.f32` as the
    second type, with and without `.ftz`; and every `c` loaded from memory into a register,
    with every `.dtype`. With `ptxas -O0` each of the thirteen cases gives the section's
    result.
- **Reading.** The optimizer decides the selection itself where it knows `c`, and for
  `slct.s32.s32` reads the bits of `c` as a single: from `0x7f800001` to `0x7fffffff` they
  are NaNs, which select `b`, and `0x80000000` is a negative zero, which selects `a`;
  `0x7f800000` is an infinity, and the negative numbers that are not `0x80000000` are
  negative singles or NaNs, which select `b` as the section does. The disassembly with the
  constant in the instruction (`slct.py --sass`, `-O3`, `slct.s32.s32 d, a, b, K` with `a`
  and `b` loaded from memory) has no comparison and a single load of `a` or of `b` into the
  destination: of `a` for `K` = 0, `0x7f7fffff`, `0x7f800000` and `0x80000000`, of `b` for
  `0x7f800001`, `0x7fc00000`, `0x7ffffffe`, `0x7fffffff`, `0x80000001`, `0x80000002`,
  `0xff800000` and `0xffffffff`. With `slct.u32.s32` and the same constants it loads the
  source the section gives.
- **Not checked.** Other optimization levels than `-O3`; whether other instructions that
  compare with zero are folded in the same way.
- **Reproduce.** `scripts/probes/slct.py -O3`, the cases listed in its `DEVIATES_O3`.
- **Core.** Outside the model, which is of a module assembled without the optimizer
  (`docs/design.md`, 9.1). The core selects by the sign of the low 32 bits of `c`, as the
  spec says and as the device does with `ptxas -O0`.

### D31. An address register of 16 or 8 bits

- **Spec.** "[reg+immOff]: a sum of register reg containing a byte address plus a constant
  integer byte offset (signed, 32-bit)"; "Addresses are zero-extended to the specified
  width as needed" (6.4.1). So the address in `[%h+66568]` with a `.u16` register holding 0
  is `0x10408`, and `[%c]` with a `.u8` register that `cvt.u8.u32` wrote from `0x408` is
  the address 8.
- **Observed** (2026-12-09, RTX 5090, CUDA 13.2, `ptxas -O0`), with `ld.shared.u64` after
  a store of 77 to `s+8`, at `0x408` (`scripts/probes/ld-addr.py`, the four kernels named
  `device: D31, ...`), two faults:
  1. `ptxas` keeps only as many bits of the offset as the register has: `[%c+1032]` with a
     `.u8` register of 0 assembles to `IADD R0, R0, 0x8` and reads the address 8, not
     `s+8`; `[%h+66568]` with a `.u16` register of 0 assembles to `IADD R0, R0, 0x408` and
     reads `s+8` (77), where the text has `0x10408`, past the shared memory.
  2. The address is the whole machine register, not the narrow value: `cvt.u8.u32 %c` of
     `0x408` assembles to `MOV R0, R0` with no mask, and `[%c]` reads `s+8` (77), where
     the text has the address 8; `cvt.u16.u32 %h` of `0x10408` likewise, and `[%h]`
     reads at `0x10408`: the launch fails.
  Four cases, all four as described. A register whose value fits its width and an offset
  that fits it agree with the text: the probe's kernels `device: 16 bits, refused (D31)`
  (a `.u16` and a `.s16` register with offsets 0, 8, 16, the `.s16` one with its top bit
  set) and `device: 8 bits, refused (D31)` (a `.u8` register with offsets 0 and 8) pass.
  A register of 32 bits has neither fault: an offset with bits above 8 and above 16
  (`[%r1+74504]`, `IADD R0, R0, 0x12308`), a register that `cvt.u32.u64` cut from a value
  with high bits, and one that an `add.u32` wrapped, each read `s+8` (the kernels
  `device: 32 bits, ...`).
- **Reading.** The assembler computes the address in a machine register of 32 bits, adds
  the offset cut to the width of the PTX register, and does not clear the bits above that
  width, which an earlier instruction may have left there.
- **Not checked.** Other state spaces than `.shared`; registers written by other
  instructions than `cvt` and `mov`.
- **Reproduce.** `scripts/probes/ld-addr.py`; the disassembly with `cuobjdump -sass` of the
  kernels.
- **Core.** Nothing in the core. Every address register of 16 or 8 bits is not defined
  (`unsupported`) in `ld`, by the decoder (`Parsed.getNarrow` takes 32 bits only): whether
  the machine register holds more than the value depends on how it was written, which the
  decoder does not see. A register of 32 bits stays defined. `st` (unit 9.7.10.11) refuses
  them the same way, through the same `Parsed.getNarrow`.
- **Observed with `st`** (2026-12-09, the same toolchain; `scripts/probes/st-addr.py`, the
  three kernels named `deviation: ...`, kept as recorded deviating cases, and the
  `device:` kernels for the cases that agree). Three cases, all three as described:
  1. a `.u8` register of 0, read from memory, and `st.shared.u32 [%c+1024]`: the store
     lands at shared address 0, not at `s` (`0x400`); `ptxas` writes `IADD R0, R0, 0x0`
     there, and for `[%c+1124]` `IADD R0, R0, 0x64` (a `.u16` register gets `0x464`, the
     offset fitting 16 bits);
  2. `cvt.u8.u32 %c` of `0x408` (`cvt.u32.u8` of `%c` gives 8), then `st.shared.u32 [%c]`:
     the store lands at `0x408`, not at 8;
  3. `cvt.u16.u32 %h` of `0x10408`, then `st.shared.u32 [%h]`: the launch fails (an illegal
     address), where the text has `0x408`.
  Where the value fits the register and the offset fits it, stores land where the text
  says: `.u16` and `.s16` registers in `.shared` with offsets 8, 16 and 32, also
  `st.shared.v2.u32`, the `.s16` one with its top bit set; and a `.u16` register with the
  low bits of the address of `l` (at `0xfffd80`) and the offset `0xff0000` lands at `l`.
  A register of 32 bits has neither fault with `st` either, in `.shared` and `.local`: an
  offset with bits above 8 and above 16 (`[r+0x12350]`, `IADD R0, R0, 0x12350`), and
  registers that `cvt.u32.u64` of a value with high bits, an `add.u32` that wraps and a
  `shl.b32` that shifts a set bit out wrote (`model: ...: 32-bit registers that wider
  operations wrote`, which the model runs too).

### D32. `isspacep.shared::cluster` of shared memory outside the cluster

- **Spec.** "Sub-qualifiers `::cta` or `::cluster` ... indicate whether the address belongs
  to the shared memory window of the executing CTA or of any CTA in the cluster
  respectively" (5.1.7); "`isspacep.shared::cluster` will return 1 for every shared memory
  address that is accessible to the threads in the cluster" (9.7.10.22), and otherwise 0.
  So an address of the shared window in the slice of a CTA whose rank is not in the
  cluster is 0, as `Windows.inCluster` (offset below `n * slice`) has it.
- **Observed** (2026-12-10, RTX 5090, CUDA 13.2, `ptxas -O0`; `scripts/probes/isspacep.py`,
  the kernels `device: D32 without a cluster` and `device: D32 in a cluster of two`). The
  shared window is 4 GB, in slices of 16 MB. In a launch without a cluster (one CTA, rank
  0) `isspacep.shared::cluster` of the first byte of the slice of rank 1 and of the last
  byte of the shared window is 1; in a cluster of two CTAs, each CTA gets 1 for the first
  byte of the slice of rank 2. Four cases, all four 1. `.shared` and `.shared::cta` are 1
  only in the CTA's own slice and `.global` is 0 in the whole shared window, as the
  section says (the `model:` kernels of the probe). The disassembly has one `QSPC.E.D` for
  `::cluster`, against `QSPC.E.S` for `::cta`.
- **Reading.** The device tests whether the address is in the distributed shared window,
  whatever the size of the cluster.
- **Next to `cvta`.** `cvta.to.shared::cluster` of such an address is undefined behaviour
  by its section ("the address must belong to the space specified by `::cta` or
  `::cluster` sub-qualifier, otherwise the behavior is undefined", 9.7.10.23), which adds
  "a program may use `isspacep` to guard against such incorrect behavior". So `isspacep`
  answering 1 there on the device is exactly the case a program would use it to guard
  against.
- **Not checked.** Clusters of more than two CTAs; other slices than those named.
- **Reproduce.** `scripts/probes/isspacep.py`.
- **Core.** Nothing in the core. `isspacep.shared::cluster` of an address of the shared
  window that is not in the shared memory of the cluster's CTAs is not defined
  (`unsupported`, `Isspacep.beyond`); every other address is defined.

### D33. `isspacep` with a `.u32` source and `.const`, `.global` or `.param`

- **Spec.** "The source address operand must be of type `.u32` or `.u64`"; "addresses are
  zero-extended to the specified width as needed" (6.4.1). In a module with
  `.address_size 64` a `.u32` source is the generic address of its 32 bits zero-extended.
  `ptxas` takes `.u32` here, while it rejects `.u32` for `cvta` in the same module (32-bit
  addressing, invalid there); the section allows `.u32`, so nothing is marked `STRICTER`.
- **Observed** (2026-12-10, the same toolchain; `scripts/probes/isspacep.py`, the kernel
  `device: D33`). Every window of this device lies above `2^32`, so a zero-extended `.u32`
  address is in none of them. With a `.u32` register holding the low 32 bits of the
  generic address of `c` (in the `.const` window), `isspacep.const` is 1 and
  `isspacep.global` 0; with the low 32 bits of that of `pbuf`, `isspacep.param` and
  `isspacep.param::entry` are 1. The section has 0, 1, 0 and 0. Four cases, all four as
  described. The disassembly: for `.const` and `.param` the 32 bits are compared with
  32-bit comparisons (`ISETP.GE.U32`, `ISETP.LT.U32` / `ISETP.LE.U32`) with the low 32 bits
  of the bounds of the window, and `.global` is `QSPC.E.G` of the zero-extended address and
  not that `.const` test. For `.local`, `.shared`, `.shared::cta` and `.shared::cluster`
  the register is zero-extended (`MOV R5, RZ`) and tested with `QSPC`, as the section says:
  the kernel `model: u32` of the probe, which the model runs too (seven values and a
  `.s32` register, each false for the four spellings).
- **Reading.** The assembler tests the windows of `.const` and `.param` on the width of the
  source register, as if the address were cut and not zero-extended.
- **Not checked.** A device or a driver whose windows lie below `2^32`.
- **Reproduce.** `scripts/probes/isspacep.py`; `cuobjdump -sass` of
  `isspacep.const %p, %r`.
- **Core.** Nothing in the core. `isspacep.const`, `isspacep.global`, `isspacep.param` and
  `isspacep.param::entry` with a source of 32 bits are not defined (`unsupported`, by the
  decoder): which values differ depends on the low 32 bits of where the windows are,
  which a program does not see. The local and shared spellings with a `.u32` source are
  defined.

### D34. `tanh.approx.bf16` and `.bf16x2` of `±0.74609375`

- **Spec.** "The maximum absolute error for .bf16 type is 2^-8" (9.7.4.9, Notes; the
  superscript is lost in the text): a result `r` of an element `x` has `|r - tanh x| ≤ 2^-8`.
- **Observed** (2026-12-10). Assembled with `ptxas -O0`, and the same with `-O3`,
  `tanh.approx.bf16` of `0x3f3f` (`0.74609375`) gives `0x3f21` (`0.62890625`), and of
  `0xbf3f` gives `0xbf21` (`-0.62890625`). The exact value is
  `tanh 0.74609375 = 0.6328127547316077508...`, so the error is `0.0039065047316077508...`,
  `2^-8 + 2.547316 · 10^-7` (`2^-7.99991`), above the section's `2^-8`. The correctly rounded
  result would be `0x3f22` (`0.6328125`), `2.5 · 10^-7` from it. The same in each element of
  `.bf16x2`, whatever the other element: `0x80013f3f` gives `0x80013f21` and `0x8001bf3f`
  gives `0x8001bf21` (element 0), `0x3f3fff85` gives `0x3f217fff` and `0xbf3fff85` gives
  `0xbf217fff` (element 1). Every other one of the 65,536 operands of `.bf16`, and every value of
  either element of `.bf16x2` beside a fixed other one, is within `2^-8` (the largest
  error there `2^-8 - 2.4 · 10^-7`, at `0x40ff`); every operand of `.f16` is within
  `2^-10.987` itself, not only within the rational `541730471 · 2^-40` the model uses for it:
  the largest error is `0.00049260470043...` (at `0x3e23`, `1.5341796875`, result `0x3b49`,
  `0.91064453125`, against `tanh x = 0.91113713595...`), and `2^-10.987 =
  0.00049270099308...`, `9.63 · 10^-8` above it.
- **Not checked.** Other optimization levels than `-O0` and `-O3`; other devices; the
  machine code.
- **Reproduce.** `scripts/probes/tanh-half.py` and `tanh-half.py -O3`, the sweeps of
  `tanh.approx.bf16` and `.bf16x2`: it asserts that the device gives exactly `0x3f21` and
  `0xbf21` there (`DEVIATES`), and fails if a later toolkit gives anything else.
- **Core.** `tanh.approx.bf16` and `.bf16x2` decode; the program stops as `unsupported`
  where the `.bf16` operand, or an element of the `.bf16x2` operand, has the bits `0x3f3f`
  or `0xbf3f` (`TanhHalf.deviates`, in `TanhHalf.result`), and nowhere else. For `.bf16x2`
  the instruction is refused as a whole where either element is one of these, whatever the
  value of the other element. The bound is not widened: for every other operand the result
  is one within the section's `2^-8`, and the device's `0x3f21` is not among the results the
  model allows for `0x3f3f` (`Tests/Instructions/TanhHalf.lean`). The random
  programs give the instruction no such element: one in the source register is made
  `±0x3f3e` just before (`genTanhHalf`).

### D35. `fns.b32` with the offset -2147483648

- **Spec.** "find the n-th (given by offset) set bit in mask from the base bit [...]. If not
  found, store 0xffffffff in d", and the semantics block: with a nonzero `offset`,
  `count = |offset| - 1`, and the walk from `base` stops at the set bit where `count` is 0,
  or leaves `d = 0xffffffff` when `pos` leaves 0..31 (9.7.1.18). For `offset` =
  -2147483648, `|offset| - 1` is `2^31 - 1`, which no walk over 32 bits reaches: the result
  is `0xffffffff`, for every `mask` and every `base` in 0..31.
- **Observed** (2026-12-10, RTX 5090, CUDA 13.2; `ptxas -O0` and `-O3` agree). The device
  gives 0: `fns.b32 d, 0xaaaaaaaa, 5, -2147483648` gives 0, where the section gives
  `0xffffffff`; so does every case tried: the masks 0, `0xffffffff`, single bits 0, 15 and
  31, `0xaaaaaaaa`, `0x55555555` and three random words, with the bases 0, 1, 16, 30 and 31,
  all in registers (50 cases), and a constant `offset` written `0x80000000`, `-2147483648`
  and `2147483648` (whose low 32 bits are the same), with two masks and the base 5, the mask
  and the base in registers and as constants (12 cases): 62 cases, 62 give 0. Every
  other offset tried gives the section's result: each from -33 to 33 with every base and the
  ten masks, and -2147483647, ±63, ±64, ±65, 100, 2147483646 and 2147483647.
- **Reading.** Not looked at in the code `ptxas` makes. In 32-bit arithmetic `|offset|` of
  -2147483648 is -2147483648 again, and a `count` of `|offset| - 1` wraps to `2^31 - 1` or
  is negative, depending on how it is computed; the device's 0 is consistent with neither
  walk reading, so the cause is not known.
- **Not checked.** Bases above 31 with this offset (they are undefined by the section);
  other instructions writing the offset than `ld.global.b32`.
- **Reproduce.** `scripts/probes/fns.py` checks every executed case with offset
  -2147483648 and a base in 0..31 to give 0 (`smallest`), and prints how many do; at `-O0`
  and `-O3`.
- **Core.** Nothing in the core. Exactly `offset` -2147483648, as an `.s32` value, is
  refused, and nothing else; which side decides follows D25 of `bfi`. A register: the check
  is at run time, where the program of `fns` reads `offset` as `.s32`, and exactly where it
  is -2147483648 (and `base` is in 0..31; above 31 there is no defined behaviour first) it
  stops as `unsupported` (`Fns.smallest`, `Fns.behaves_exec_smallest`). A constant: the
  decoder decides, as for the constant case of D25, and refuses the form as `unsupported`
  (`Fns.smallestConstant`). The section gives `offset` the type `.s32`, and a constant that
  does not fit it (`2147483648`, `0x80000000`, `0x180000000`) is first read as its low 32
  bits (4.5.1, `Const.toBits?`), which the device does too; where those are -2147483648 the
  decoder refuses it, and otherwise it is accepted with that value (`-2147483649` is
  2147483647). The constant is refused wherever the instruction stands, also under a guard
  that is false, where the instruction would not run: more than the deviation needs, and
  on the safe side. The random programs keep an
  `.s32` register `offset` from -2147483648 with `max.s32 o, o, -2147483647`, or bring it to
  -32..31, just before the instruction, and have no such constant.

### D36. `ex2.approx.f16` where `2^a` is below the smallest normal number

- **Spec.** "The maximum relative error for .f16 type is 2^-9.9" (9.7.4.10); the notes speak
  of subnormal inputs only ("For the .f16 type, subnormal inputs are supported").
- **Observed** (2026-12-10, `ptxas -O0` and `-O3` alike). For every value of an element of
  `ex2.approx.f16` and `ex2.approx.f16x2` with `2^x` below `2^-14` (12,543 of the 65,536,
  `x` from about -14.17 down to -65504), the result is `2^x` rounded toward zero to the
  format: a subnormal number or `+0`. For 12,366 of them that is not within `2^-9.9` of
  `2^x` relative; for 177 it is (every integer `x` from -24 to -15, where `2^x` is a
  number, 96 values between -15 and -14 and 71 others). At `x = -25` the result is `+0`,
  relative error 1. For 12,264 of the 12,543 no number of the format is within the bound at
  all (the numbers there are `2^-24` apart), among them every `x` from -25 down: there the
  section's bound cannot be kept by any result. The device's result is outside it for the
  12,366 values. `.ftz.bf16` flushes these results, as its note says, and is
  not affected.
- **Reproduce.** `scripts/probes/ex2-half.py`: the lines "elements for which 2^x is below
  the smallest normal number", which assert that each result is `2^x` rounded toward zero
  and count the refused and the defined ones, and those for which neither neighbour of
  `2^x` in the format is within the bound.
- **Core.** The decoder accepts the forms; an operand with such an element is refused at run
  time (`unsupported`, `Ex2Half.refused`), where `2^x` rounded toward zero is not within
  the bound of `2^x` or the enclosure of `2^x` does not decide that rounding (it decides it
  for every operand: `scripts/probes/ex2-half-width.lean`). The other 177 are defined, with
  the section's bound; the device's result is then within it.

### D39. `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax`: `.sat` with `.u32` above `U32_MAX`, and `.min` and `.max` as the secondary operation

Two parts, each refused at run time for exactly the values for which the section gives a
value and the device another (`Vadd.outsideOf`: what the device computes, `Vadd.deviceOf`,
differs from the section's result, `Vadd.valueOf`). Not part of this entry: `.min` and
`.max` without `.sat` where `tmp` is outside 33 bits, where the section gives no value
(`Video.openWidth`; the program stops there too, with a reason of its own, and the probe
does not compare the device with a value of the section). Seen 2026-12-11 on the RTX 5090 with CUDA 13.2, the
module assembled by `ptxas -O0` and again by `ptxas -O3`, with the same results; registers
loaded from memory, so that the assembler does not know their values.

**(A) `.sat` with `.dtype = .u32`.**

- **Spec.** "The intermediate result is optionally clamped to the range of the destination
  type (signed or unsigned)": `CLAMP( tmp, U32_MAX, U32_MIN )` (9.7.20.1, `optSaturate`).
- **Observed.** A `tmp` above `0xffffffff` is not clamped; its low 32 bits are written.
  A negative `tmp` is clamped to 0, as the section says (1,339 cases of the probe with `.sat`,
  `.u32` and a negative `tmp`, all right); with `.s32` both bounds are as the section says.

  | Instruction | `a` | `b` | `c` | exact `tmp` | device | section |
  |---|---|---|---|---|---|---|
  | `vadd.u32.u32.u32.sat` | `0x7fffffff` | `0x80000000` | | `0xffffffff` | `0xffffffff` | `0xffffffff` |
  | `vadd.u32.u32.u32.sat` | `0x80000000` | `0x80000000` | | `0x100000000` | `0x00000000` | `0xffffffff` |
  | `vadd.u32.u32.u32.sat` | `0xffffffff` | `0xfffffffe` | | `0x1fffffffd` | `0xfffffffd` | `0xffffffff` |
  | `vsub.u32.u32.s32.sat` | `0xffffffff` | -1 | | `0x100000000` | `0x00000000` | `0xffffffff` |
  | `vabsdiff.u32.u32.s32.sat` | `0x80000000` | `-2^31` | | `0x100000000` | `0x00000000` | `0xffffffff` |
  | `vsub.u32.u32.u32.sat` | 0 | 1 | | -1 | 0 | 0 |
  | `vadd.u32.u32.u32.sat.add` | `0x80000000` | `0x80000000` | 1 | `0x100000000` | 1 | 0 |

- **Refused** where `.sat`, `.dtype = .u32` and the exact `tmp` above `0xffffffff` give a
  result other than the section's: with no secondary operation and with `.add` every such
  `tmp` (its low 32 bits are never `0xffffffff`), with `.max` every one, with `.min` not
  where `c` is picked either way. In the probe 308 cases have such a `tmp`: 268 differ, and
  the 40 others (all with `.min`) are defined.

**(B) `.min` and `.max` as the secondary operation.**

- **Spec.** `optSecOp`: `MIN(tmp, c)`, `MAX(tmp, c)` of `tmp` and `c`, "The sign of the third
  operand is based on dtype"; the pseudocode has `tmp` of 34 bits and `optSecOp` takes
  `.s33` (9.7.20.1). This part is about a `tmp` within those 33 bits (from `-2^32` to
  `2^32 - 1`), or clamped by `.sat`.
- **Observed.** The device compares something else than `tmp` and `c`:

  | Instruction | `a` | `b` | `c` | exact `tmp` | device | section |
  |---|---|---|---|---|---|---|
  | `vadd.s32.s32.s32.min` | `0x7fffffff` | 0 | 0 | `0x7fffffff` | 0 | 0 |
  | `vadd.s32.s32.s32.min` | `0x7fffffff` | 1 | 0 | `0x80000000` | `0x80000000` | 0 |
  | `vadd.s32.s32.s32.min` | `0x7fffffff` | 1 | `0x80000000` | `0x80000000` | `0x80000000` | `0x80000000` |
  | `vsub.s32.s32.s32.max` | `-2^31` | 1 | 0 | `-0x80000001` | `0x7fffffff` | 0 |
  | `vmin.u32.s32.s32.min` | 0 | 1 | 5 | 0 | 0 | 0 |
  | `vmin.u32.s32.s32.min` | -1 | 0 | 5 | -1 | 5 | `0xffffffff` |
  | `vmin.u32.s32.s32.min` | -1 | 0 | `0xffffffff` | -1 | `0xffffffff` | `0xffffffff` |
  | `vadd.u32.u32.u32.min` | `0x7fffffff` | 0 | `0xffffffff` | `0x7fffffff` | `0x7fffffff` | `0x7fffffff` |
  | `vadd.u32.u32.u32.min` | `0x80000000` | 0 | `0x80000000` | `0x80000000` | `0x80000000` | `0x80000000` |
  | `vadd.u32.u32.u32.min` | `0x80000000` | 0 | `0x80000001` | `0x80000000` | `0x80000001` | `0x80000000` |
  | `vsub.u32.u32.u32.max` | 0 | 1 | 5 | -1 | `0xffffffff` | 5 |
  | `vabsdiff.s32.u32.s32.max` | `0xffffffff` | 1 | `0x7fffffff` | `0xfffffffe` | `0xfffffffe` | `0xfffffffe` |

- **Refused** where `tmp` is within 33 bits (or `.sat` is given) and the result differs from
  the section's, which is: with `.s32`, `vadd` and `vsub` where `tmp` is outside the range of
  `.s32` and its low 32 bits read as `.s32` fall on the other side of `c` (`.s32`) than
  `tmp`; with `.u32`, `vmin` and `vmax` where `tmp` is negative and `c` is not its low 32
  bits, and `vadd` and `vsub` where `tmp` is from `2^31` to `0xffffffff` and below `c`, or
  `tmp` is negative and the device, which compares its low 32 bits (from `2^31` on as above
  every `c`), picks the other operand than the section, where the two differ. `vabsdiff`,
  and `vmin` and `vmax` with `.s32`, give the section's result in every such case. In the
  probe: 956 cases differ (`vadd` and `vsub` with `.s32` 142 and 155, with `.u32` 152 and
  237; `vmin` and `vmax` with `.u32` 238 and 32), and the other 10,484 cases with `.min` or
  `.max` within 33 bits and outside (A) give the section's result.

**One cause?** Not one. Both are seen in the code `ptxas -O0` makes, read by hand from
`cuobjdump -sass` (the listing is not saved, and nothing checks it), not inferred from the
values alone; what is checked is the rule read from it (`device` in the probe,
`Vadd.deviceOf`) against the device, in every case of the probe. The operation is done on 64-bit numbers (`IADD.64` of
the sources extended by their types, `IMNMX.S64` for `vmin` and `vmax`, a negation for
`vabsdiff`), so `tmp` is exact there. (A): the saturation to `.u32` tests the sign of the
upper word only (`ISETP.GE`, `SEL`, `LOP3`) and has no upper bound. (B): for `vadd` and
`vsub` the low 32 bits of the sum are sign-extended again (`SHF.R.S32.HI`) before the
secondary operation, an intermediate kept in 32 bits; and the comparison is `IMNMX.U64` with
`.u32`, `IMNMX.S64` with `.s32`, so that with `.u32` a negative value (`tmp` of `vmin` and
`vmax`, the sign-extended `tmp` of `vadd` and `vsub`) is above every `c`. With `.add` the
sign extension changes nothing in the low 32 bits. `scripts/probes/vadd.py` computes this
(`device`) for every case and finds the device giving it in all 23,950, at `-O0` and `-O3`.
- **Not checked.** Values other than those of the grid, its random cases and `BOUNDARY`: the
  conditions above are sampled by them, not covered (`vadd.u32.u32.u32.sat` of `0x80000002`
  and `0x80000002`, say, is refused and not a case); the forms with a selector, which are
  outside the model; the code of `-O3` (its results agree).
- **Reproduce.** `scripts/probes/vadd.py`: every case against `device` and against the
  section, and the 53 cases of `BOUNDARY`, on each side of each edge of (A) and (B) and of
  the bounds of 33 bits, with what the device gave.
- **Core.** The forms decode, and the check is at run time, as for D18 and D25: where
  `Vadd.outsideOf` holds of the values read, the program stops as `unsupported`
  (`Vadd.behaves_exec_outside`), and otherwise it gives the section's result
  (`Vadd.behaves_exec`, `Vadd.behaves_exec_sec`). `Tests/Instructions/VaddVectors.lean`
  checks `outsideOf` on each of the 1,194 distinct cases of the probe where the device
  differs, `openOf` on the 344 where the section gives no value, and `valueOf` with both
  false on the 21,702 others; `Tests/Instructions/Vadd.lean` on the cases of `BOUNDARY`. The random programs mask `a` and `b` just before a form where
  the model can stop, so that `tmp` is from 0 to `2^31 - 1`.

### D40. `set.bf16.f32` with a double-precision constant as a source

- **Spec.** "Each 64-bit floating-point constant is converted to the appropriate
  floating-point size based on the data or instruction type at its use" (4.5.2): with the
  source type `.f32`, to the single it stands for. A decimal constant is such a 64-bit value
  too ("literals are always represented in 64-bit double-precision format").
- **Observed** (2026-12-11, RTX 5090, CUDA 13.2, `ptxas -O0` and `-O3` alike). Half-precision
  `set` with the destination type `.bf16` and the source type `.f32` reads a `0d` or a
  decimal constant as its low 32 bits taken as a single:

  | instruction | register | the section | the device |
  |---|---|---|---|
  | `set.eq.bf16.f32 d, 0d3ff8000000000000, r` | `r` = 1.5 | `0x3f80` | `0` (1.5 has low bits 0: 0.0 is compared) |
  | `set.eq.bf16.f32 d, r, 1.5` | `r` = 1.5 | `0x3f80` | `0` |
  | `set.lt.bf16.f32 d, 0de512cfe5163ca2f4, r` | `r` = -1.0 | `0x3f80` (minus infinity < -1) | `0` (`0x163ca2f4`, a small positive single) |
  | `set.eq.bf16.f32 d, 0d3ff8000000000000, 0f3fc00000` | | `0x3f80` | `0` |
  | `set.eq.bf16.f32 d, 1.5, 2.5` | | `0` | `0x3f80` (both read as 0.0) |
  | `set.eq.and.bf16.f32 d, 0d3ff8000000000000, r, p` | `r` = 1.5, `p` true | `0x3f80` | `0` |

  The cause is seen in the disassembly (`-O0`, the first line of the table):
  `FSETP.EQ.AND P0, PT, R0, 0, PT`, the constant 0, then `SEL` and `I2F.BF16`. The limits,
  each with cases on both sides in `scripts/probes/set-half.py` (the cases run the
  destination `.f16` beside `.bf16` with the same sources): the destination `.bf16`, and not
  `.f16`; the source type `.f32`, and not `.f64` (`set.eq.bf16.f64 d, 0d3ff8000000000000, r`
  is right); a `0d` or decimal constant, and not a `0f` one; the constant as `a` and as `b`;
  beside a register and beside another constant (a `0f` one or a decimal one); with and
  without a Boolean operator (`.and`, `.xor`); at `-O0` and at `-O3`. The half-precision
  source types take no constant (`ptxas` refuses one), and the integer and bit-size ones no
  floating-point constant. `set` of 9.7.7.1 with `.u32`, `.s32` or `.f32` and `.f32` sources
  reads such a constant as the section says (by hand on 2026-12-11: `set.eq.u32.f32`,
  `set.eq.s32.f32`, `set.eq.f32.f32` and `set.eq.and.u32.f32` with `0d3ff8000000000000` or
  `1.5` beside a register holding 1.5, and beside `0f3fc00000`, at `-O0` and `-O3`; and
  `scripts/probes/set.py` runs `0d` and decimal constants with `.f32`).
- **Found** by the random programs of the unit of half-precision `set` (`instrfuzz 200 932`,
  focus `setHalf`, program 942: `set.leu.bf16.f32 %b16a, 0de512cfe5163ca2f4, %b32a;` wrote 0
  where the model wrote `0x3f80`).
- **Reproduce.** `scripts/probes/set-half.py` and `set-half.py -O3`: thirteen cases recorded
  in `DEVIATES`, the `.f16` word of each as the section says.
- **Core.** Not defined: the decoder of half-precision `set` answers `unsupported` for
  `.bf16` with `.f32` and a double-precision constant as a source, with the reason naming
  D40 (`SetHalf.constantsAgree`). It is a condition on the form. The random programs give
  that form no such constant.

### D44. `vmad`: every source sign-extended

Refused at run time for exactly the values for which the section gives a value and the
device another (`Vmad.outsideOf`: what the device computes, `Vmad.deviceOf`, differs from the
section's result, `Vmad.valueOf`). Seen 2026-12-12 on the RTX 5090 with CUDA 13.2, the module
assembled by `ptxas -O0` and again by `ptxas -O3`, with the same results in every case;
registers loaded from memory, so that the assembler does not know their values.

- **Spec.** "extract byte/half-word/word and sign- or zero-extend based on source operand
  type": `ta = partSelectSignExtend( a, atype, asel )`, the same for `b`; `c128 =
  (signedFinal) sext32( c ) : zext ( c )`, where `signedFinal` is false with two `.u32`
  sources and no negate; then `tmp = ta * tb + c128 + lsb`, the shift and the 64 bits of
  `.scale`, and with `.sat` the clamp by `signedFinal` (9.7.20.1.3).
- **Observed.** The device sign-extends `a`, `b` and `c` from 32 bits whatever `.atype`,
  `.btype` and `.dtype` are, and does the rest as the pseudocode says: the negates, `.po`,
  with `.scale` the shift and the low 64 bits read by `signedFinal`, without `.scale` the
  number as it is, with `.sat` the clamp by `signedFinal`. Without `.sat` and without
  `.scale` only the low 32 bits of the sum are written, which do not depend on the
  extension, so those forms give the section's result for every source. With `.sat` or
  `.scale` the result differs where a source of a `.u32` type, or `c` with two `.u32`
  sources, has its top bit set and the extension changes the result. This is not D39 (A):
  the upper bound of `.sat` is clamped here (`vmad.u32.u32.u32.sat` of `0x7fffffff`,
  `0x7fffffff` and 0 gives `0xffffffff`). `.dtype` changes nothing on the device (each
  `.dtype` runs with each pair of source types).

  | Instruction | `a` | `b` | `c` | device | section |
  |---|---|---|---|---|---|
  | `vmad.u32.u32.u32.shr15` | 1 | `0x7fffffff` | 0 | `0x0000ffff` | `0x0000ffff` |
  | `vmad.u32.u32.u32.shr15` | 1 | `0x80000000` | 0 | `0xffff0000` | `0x00010000` |
  | `vmad.u32.u32.u32.sat` | 0 | 0 | `0x7fffffff` | `0x7fffffff` | `0x7fffffff` |
  | `vmad.u32.u32.u32.sat` | 0 | 0 | `0x80000000` | 0 | `0x80000000` |
  | `vmad.u32.u32.u32.sat` | 0 | 0 | `0xffffffff` | 0 | `0xffffffff` |
  | `vmad.u32.u32.u32.sat` | 1 | `0x80000000` | 0 | 0 | `0x80000000` |
  | `vmad.u32.u32.u32.sat` | `0x7fffffff` | `0x7fffffff` | 0 | `0xffffffff` | `0xffffffff` |
  | `vmad.u32.u32.u32.po.shr15` | `0xffffffff` | `0xffffffff` | `0xffffffff` | 0 | `0xfffe0000` |
  | `vmad.s32.s32.u32.shr7` | 1 | `0x80000000` | 0 | `0xff000000` | `0x01000000` |
  | `vmad.s32.u32.s32.sat` | `0xffffffff` | `0x80000000` | `0x80000000` | 0 | `0x80000000` |
  | `vmad.u32.u32.u32` | `0xffffffff` | `0xffffffff` | `0xffffffff` | 0 | 0 |

  **The rule** (`deviceOf`, and `device` in the probe) is read from the observations: it is
  the one rule among those tried that fits every case, and the probe checks it against the
  device in every one of its cases. By hand, and not saved: the code `ptxas -O0` makes for
  `vmad.u32.u32.u32.shr15`, read from `cuobjdump -sass` on 2026-12-12, has `IMAD.WIDE`, the
  signed multiplication of 32 by 32 bits (not `IMAD.WIDE.U32`), and `SHF.R.S32.HI` by 31 to
  extend `c`, which agrees with the rule. The forms with a negate, which are outside the model
  (its syntax has no negated register), follow the same rule on the device.
- **Refused** exactly where the device's value differs from the section's: so only with
  `.sat` or `.scale`, and there only for some sources (the table). Every other value of every
  form is defined, with the section's result.
- **Not checked.** Values other than those of the grid, its random cases and `BOUNDARY`: the
  condition is sampled by them, not covered; the forms with a selector, which are outside the
  model; `.po` with `-a, -b`, which `ptxas` takes and the text does not ("Source operands may
  not be negated in .po mode"), was not run.
- **Reproduce.** `scripts/probes/vmad.py`: every case against `device` and against the
  section, at `-O0` and at `-O3`, and the 19 cases of `BOUNDARY`, on each side of the top bit
  of a `.u32` source and of `c`, at the clamps and at the edges of 64 bits, with what the
  device gave. The log of the gate (2026-12-12), the same at `-O0` and `-O3`: "48087 cases:
  the device gives what the rule says in each. Without a negate 31766: the section's result
  in the 22424 the model defines, another in the 9342 where the model stops. With a negate
  (outside the model) 16321: the text's reading in 11509, the pseudocode's in 11611".
- **Core.** The forms decode, and the check is at run time, as for D39: where
  `Vmad.outsideOf` holds of the values read, the program stops as `unsupported`
  (`Vmad.behaves_exec_outside`), and otherwise it gives the section's result
  (`Vmad.behaves_exec`). `Tests/Instructions/VmadVectors.lean` checks `outsideOf` on each of
  the 9,192 distinct cases of the probe where the device differs, and `valueOf` with
  `outsideOf` false on the 22,346 others; `Tests/Instructions/Vmad.lean` on the cases of
  `BOUNDARY`. The random programs mask `a`, `b` and `c` to `0..0x7fffffff` just before a form
  with `.sat` or `.scale`, where the two extensions agree.

## 2. The assembler does not do what the spec says

| | Spec | `ptxas` | Core | Reproduce |
|---|---|---|---|---|
| A1 | An initializer with an incomplete inner list fills as C does: `{{1}, {3}}` for `a[2][2]` puts 3 in `a[1][0]` (5.4.4) | writes the values one after the other: 3 is in `a[0][1]` | accepts an initializer only if both readings agree | `variables.sh`, `inner-row-short` |
| A2 | An integer constant is converted to the size of its use (4.5.1) | for a `.b128` variable it writes the low 64 bits and leaves the upper 64 unset (`0x42` was seen there) | a `.b128` variable takes no initializer values | `variables.sh`, `initializer-b128` |
| A3 | A variable holding an address has type `.u32` or `.u64` (5.4.4) | stores all 64 bits of the address in a `.u32` variable: the four bytes after it hold the upper half | rejects an address in a `.u32` variable under 64-bit addressing | `variables.sh`, `address-u32`; `address-width.ptx` |
| A4 | In `c ? a : b` with one signed and one unsigned branch, both are converted to unsigned (4.5.5) | the result has the type of the branch chosen | rejected | `Tests/Core/Syntax.lean` |
| A5 | `c ? a : b` is allowed on floating-point constants (4.5.4) | rejected | allowed, as in the spec | `Tests/Core/Syntax.lean` |
| A6 | The `mask()` operator on a constant is available from PTX 7.3 (5.4.4) | accepts it from 7.2 | from 7.3 | `variables.sh`, `mask-constant-version-7.2` |
| A7 | `mov.u32 r1, %pm0_64` is an example in the spec (10.26) | rejected: "Arguments mismatch" | invalid: the register has 64 bits | `operands.sh`, `pm64-32` |
| A8 | A vector of two has the components `.x` and `.y` (5.4.2) | a read of `.z` crashes the assembler (segmentation fault); a write to `.z` is accepted | both rejected in linking | `linking.sh`, `selector-beyond-vector`, `selector-beyond-vector-destination` |
| A10 | A load can have a component of a vector register as destination (`ptxas` accepts `ld.global.u32 v.x, [g]`) | a 32-bit load from `.shared` memory into a component (`ld.shared.u32 v.y, [s]`, also without the state space) crashes the assembler when the component is used afterwards, offline and in the driver: "Internal compiler error" (C7907). From the other state spaces, and with `.u8`, it assembles, and the cases tried in November ran correctly. Not always (2026-12-07, found by the unit of `shf`, whose probe failed in one run of five): a module with three `ld.global.b32` into the components `x`, `y`, `z` of a `.v4 .b32` register gives another binary at every assembly with `ptxas -O0`, and the kernel stopped with "an illegal instruction was encountered" (error 715) in 17 of 40 assemblies there, and in 7 of 20 when run again; the others gave the right result | no load into a component is defined | `instructions.sh`, `ld-shared-component`; found by `lake exe instrfuzz`, programs 110 and 114. `scripts/probes/ld-component-global.ptx` |
| A11 | A `setp` can stand under a guard, and the bit bucket can stand for one of its destinations (9.7.7.2, 9.7.14.2) | a `setp` under a guard whose first destination is the bit bucket (`@c setp.lt.u32 _, a, b`, `@c setp.lt.u32 _\|q, a, b`, any type, with or without a Boolean operator; also the half-precision types of 9.7.8.2, `@c setp.eq.f16 _, a, b`, `@c setp.eq.f16x2 _\|q, a, b`) crashes the assembler with a segmentation fault, offline and in the driver. Without the guard, and with the bucket second (`p\|_`), it assembles and runs correctly | that form is not defined | `instructions.sh`, `setp-guarded-bucket` and the one after it, `setph-guarded-bucket` and the one after it; found by `lake exe instrfuzz`, program 20001 |
| A12 | (not a difference in meaning: the spec rules these out, and the core rejects them) | the assembler crashes with a segmentation fault on a constant where a call wants a return value (`call (5), f, (a)`), on an `ld.param` from a variable that passes an argument, on an `ld.param` from a result variable before its call, on an `st.param` through a register, and on a scalar register passed for a vector register | rejected, or not defined (`st.param` through a register) | `instructions.sh`, `call-const-ret`, `call-ld-from-argument`, `call-ld-before` |
| A13 | An argument of a call is "a constant that can be represented in the type of the formal parameter" (7.1) | accepts `0x123456789` for a 32-bit parameter and passes it cut | invalid: the constant is no number of the type, by its sign and the type's; `-1` is none for `.u32` and one for `.s32` and `.b32`; a double for a `.f32` parameter must be a single exactly (`Const.represented`) | `instructions.sh`, `call-const-too-big`; `call-const.ptx` |
| A14 | "The last parameter in the parameter list may be a `.param` array of type `.b8` with no size specified" (11.3.2) | accepts an open size with other element types | rejected for another type, and for a parameter that is not the last | `instructions.sh`; `Tests/Core/Variables.lean`, `open-function-parameter` |
| A15 | "When moving address of a kernel or a device function, only `.u32` or `.u64` instruction types are allowed", a signed type with a warning (9.7.10.3) | accepts `mov.b64` of a function | not defined for `.b64` | `instructions.sh`, `mov-function-address-b64` |
| A16 | `.reqntid` not with `.maxntid`; `.maxclusterrank` not with `.reqnctapercluster`; `.blocksareclusters` needs `.reqntid` and `.reqnctapercluster`; `.noreturn` not with return parameters; directives agree between declaration and definition; the parameters of a kernel take at most 32764 bytes (4352 before PTX 8.1, 256 before 1.5), counted without padding by the check and by their places at a launch; a directive stands on a kernel or on a device function as 11.5 says; a `.ptr` points into `.const`, `.global`, `.local` or `.shared`; no opaque variable in an initializer (11.5.3, 11.5.10, 11.9.1, 11.3.2, 11.3.1, 5.1.6.3, 5.3) | not asked: no probe yet | rejected, from the text of the spec alone (review of 2026-12-04) | `Tests/Core/Variables.lean` |
| A9 | (not a difference in meaning) | an alias whose name is defined with a body after the `.alias` is accepted without `-c` and crashes `ptxas` with `-c` | rejected | noted in `linking.sh`, not probed |

The spec contradicts itself in one place, and the core follows `ptxas` there: the type of
`%` in a constant expression is signed by Table 5 and follows the usual conversions by the
text; `ptxas` gives unsigned (`docs/design.md`, 6.1).

## 3. The assembler accepts what the spec rules out

These are not listed one by one here. Each is a probe marked `STRICTER`, with a matching
example in Lean, and the core rejects the module:

- `scripts/probes/linking.sh`: 8 cases on names, scopes and declarations;
- `scripts/probes/variables.sh`: 14 cases on declarations and initializers, among them
  constants of one type stored into a variable of another (`decimal-for-b32`,
  `single-for-f64`, `nan-for-f32`).

- `scripts/probes/instructions.sh`: `add.sat.sat.s32`, a modifier twice
  (`add-sat-twice`), and `bra.uni.uni` (`bra-uni-twice`); an offset in an address outside
  the signed 32-bit range of 6.4.1, such as `[r+4294967296]` (`ld-offset-too-big` and the
  two after it); `!p`, the complement of a predicate, as the source of `mov.pred`, where
  the spec has it only as the third source of `set` and `setp` (`mov-not-pred`); a
  single-precision constant `0f...` where a double is expected, whose 32 bits `ptxas`
  zero-extends (`setp-single-const-f64`); a single destination of a half-precision
  `setp` with two lanes, where the spec writes `p|q` (`setp-half-f16x2-single`).

- `scripts/probes/instructions.sh`, on integer `sub` (9.7.1.2): `sub.u16x2` and
  `sub.s16x2`, which the types of the section do not have and those of `add` do
  (`sub-u16x2`, `sub-s16x2`; `scripts/probes/sub.py` asks ten pairs of version and
  target, from PTX 6.3 with `sm_75` to PTX 9.2 with `sm_121a`); `.sat` twice
  (`sub-sat-twice`, `subp-sat-twice`); `.pred` as a modifier (`sub-pred-modifier`).

- `scripts/probes/instructions.sh`, on `and` (9.7.9.1): `!p`, the complement of a
  predicate, as a source of `and.pred`, where the syntax of the section has no `{!}`
  (`and-pred-not`, `and-pred-not-second`); the address of a variable with an offset,
  `g+4`, as a source (`and-variable-offset`; the variable alone `ptxas` rejects,
  `and-variable`); the name of a device function or of the kernel as a source
  (`and-function`, `and-kernel`). The spec gives the last three to `mov` (9.7.10.3).

- `scripts/probes/instructions.sh`, on `or` (9.7.9.2): `!p`, the complement of a
  predicate, as a source of `or.pred`, where the syntax of the section has no `{!}`
  (`or-pred-not`, `or-pred-not-second`, `or-pred-not-both`); the address of a variable
  with an offset, `g+4`, as a source with `.b64`, `.b32` and `.b16`
  (`or-variable-offset`, `or-variable-offset-first`, `or-variable-offset-b32`,
  `or-variable-offset-b16`; the variable alone `ptxas` rejects, `or-variable`, and the
  address with `.pred`, `or-pred-variable-offset`); the name of a device function or of
  the kernel as a source, with each of the four types (`or-function`, `or-kernel` and
  the four after each). The spec gives the last three to `mov` (9.7.10.3).

- `scripts/probes/instructions.sh`, around calls (7.1): `call.uni.uni`; the bit bucket for
  a return value; an `st.param` that passes an argument and is not directly before its
  call, or has a position between it and the call that a branch goes to; the same for
  the `ld.param` of a result after the call; an `st.param` that no call follows; an
  `st.param` to a variable that receives a result (`call-uni-twice`, `call-ret-bucket`,
  `call-st-apart`, `call-st-label-between`, `call-ld-apart`, `call-st-without-call`,
  `call-st-to-result`). `ptxas` enforces of these rules only that the `st.param` and
  `ld.param` have no guard.
- `scripts/probes/instructions.sh`, on what a call passes: an array of a bit type for an
  array of another type of the same size, where the spec asks for "matching type"
  (`call-array-bits`, `call-array-bytes-for-words`); a constant for a vector register
  (`call-vector-const`); a decimal constant for a `.b32` parameter, for which the device
  passes 0, and a single-precision constant for an `.f64` parameter, for which it passes
  the 32 bits zero-extended (`call-const-float-for-b32`, `call-const-single-for-f64`;
  `call-const.ptx`); a function with a register parameter of less than 32 bits that is
  declared and not called (`sig-reg-u16-defined`).
- `scripts/probes/instructions.sh`, on vector loads: the bit bucket in the list of a load
  of at most 128 bits, where the spec has it for the loads of 256 bits only
  (`ld-vector-list-bucket`); `.v8` with a type that is not of 32 bits
  (`ld-vector-v8-narrow`); and a type for a register that a scalar load refuses with it,
  `ld.v4.f32` into a `.v4 .u32` register and `ld.v2.f32` into a list of `.u32` registers,
  where `ptxas` rejects `ld.f32` into a `.u32` register (`ld-vector-float-type`,
  `ld-vector-list-float-type`); and a list whose registers are "similarly typed" (6.4.3)
  only from each to the next, such as a `.u32`, a `.b32` and two `.f32` registers, where
  the core asks that every two have compatible types (`ld-vector-list-chain`).
- `scripts/probes/instructions.sh`, on vector stores, as for the loads: `.v8` with a type
  that is not of 32 bits (`st-vector-v8-narrow`), a type for a register that a scalar
  store refuses with it (`st-vector-float-type`, `st-vector-list-float-type`), and a list
  whose registers go together only from each to the next (`st-vector-list-chain`).
- `scripts/probes/instructions.sh`, on the list of an indirect call: a `.calltargets`
  directive that names functions with different signatures, where the spec says "all
  functions must have the same type signature" (11.4.2), and a call table of such
  functions (`call-indirect-list-signatures`, `call-indirect-list-signatures-unused`,
  `call-indirect-table-signatures`). `ptxas` checks the operands of the call against each
  function and nothing else, so it accepts a call that passes the constant `1` to a list
  of a function with a `.u32` and one with a `.u64` parameter, and any list that no call
  uses.
- `scripts/probes/instructions.sh`, on `fma` (9.7.3.6): `.sat` twice (`fma-sat-twice`);
  `.pred` as a modifier (`fma-pred-modifier`, `fma-f32x2-pred-modifier`); the name of a
  device function or of the kernel as a source (`fma-function`, `fma-kernel`,
  `fma-f32x2-function`); and a single-precision constant for a double-precision `fma`
  (`fma-single-constant-f64`), whose 32 bits the device reads extended with zeros
  (`scripts/probes/fma.py`, `STRICT_CASES`).
- `scripts/probes/instructions.sh`, on floating-point `mad` (9.7.3.7): `.sat` twice
  (`madf-sat-twice`, `madf-sat-twice-after-type`); the name of a device function or of the
  kernel as a source (`madf-function`, `madf-kernel`, `madf-f64-function`); a
  single-precision constant for `mad.f64` (`madf-single-constant-f64`), whose 32 bits the
  device reads extended with zeros (`scripts/probes/mad-float.py`, `STRICT_CASES`); `.f64`
  on `sm_10` to `sm_12` in a module without the option `map_f64_to_f32`, where the section says "`mad.f64` requires `sm_13` or higher"
  (`madf-sm10-f64`; the model has the feature of the type); and `mad.f32` without a
  rounding modifier on `sm_20` under PTX 2.0 to 3.1, which the Errata of the section
  describe ("ptxas does not enforce this requirement", 3.1 with a warning;
  `madf-v30-sm20-no-rounding`, and the assembler cases of `mad-float.py`). Unlike `fma`,
  `ptxas` rejects `.pred` as a modifier of `mad`.
- `scripts/probes/instructions.sh`, on floating-point `add` (9.7.3.3): `.sat` twice
  (`addf-sat-twice`); `.pred` as a modifier (`addf-pred-modifier`,
  `addf-f32x2-pred-modifier`); the name of a device function or of the kernel as a source
  (`addf-function`, `addf-kernel`, `addf-f32x2-function`); and a single-precision constant
  for `add.f64`, whose 32 bits the device reads extended with zeros
  (`addf-single-constant-f64`, `addf-single-constant-f64-unrounded`;
  `scripts/probes/add-float.py`).
- `scripts/probes/instructions.sh`, on floating-point `sub` (9.7.3.4): the same as for
  `add`: `.sat` twice (`subf-sat-twice`); `.pred` as a modifier (`subf-pred-modifier`,
  `subf-f32x2-pred-modifier`); the name of a device function or of the kernel as a source
  (`subf-function`, `subf-kernel`, `subf-f32x2-function`); and a single-precision constant
  for `sub.f64`, whose 32 bits the device reads extended with zeros
  (`subf-single-constant-f64`, `subf-single-constant-f64-unrounded`;
  `scripts/probes/sub-float.py`).
- `scripts/probes/instructions.sh`, on floating-point `mul` (9.7.3.5): `.sat` twice
  (`mul-sat-twice`); `.pred` as a modifier (`mulf-pred-modifier`,
  `mulf-f32x2-pred-modifier`); the name of a device function or of the kernel as a source
  (`mulf-function`, `mulf-kernel`, `mulf-f32x2-function`); a single-precision constant for
  `mul.f64`, whose 32 bits the device reads extended with zeros (`mul-single-constant-f64`,
  `mulf-single-constant-f64-unrounded`; `scripts/probes/mul-float.py`); and the modifiers in
  another order than the syntax's (`mul-modifier-order`, `mulf-reversed` and the other
  `mulf-` cases marked `STRICTER`).
- `scripts/probes/instructions.sh`, on floating-point `div` (9.7.3.8): `.approx` twice
  (`divf-approx-twice`, `divf-approx-ftz-approx`); `.approx`, a rounding modifier or
  `.ftz` after the type, and `.ftz` before `.approx` or the rounding modifier
  (`divf-order-type-approx` and the six after it in the section, `divf-order-ftz-approx`,
  `divf-order-ftz-rounding`; `ptxas` takes `.full` only right after the opcode); the name
  of a device function or of the kernel as a source (`divf-function`, `divf-kernel`,
  `divf-f64-function`); and a single-precision constant for `div.rnd.f64`, whose 32 bits
  the device reads extended with zeros (`divf-single-constant-f64`,
  `divf-single-constants-f64`; `scripts/probes/div-float.py`).
- `scripts/probes/instructions.sh`, on `sqrt` (9.7.3.15): `.approx` twice
  (`sqrt-approx-twice`, `sqrt-approx-ftz-approx`); the modifiers in another order than the
  syntax's, `.approx` or `.rnd`, `.ftz`, the type (`sqrt-modifier-order`, `sqrt-type-first`,
  `sqrt-ftz-after-type`, `sqrt-ftz-before-rounding`, `sqrt-rounding-after-type`,
  `sqrt-reversed`, `sqrt-f64-rounding-after-type`); `.pred` as a modifier
  (`sqrt-pred-modifier`); the name of a device function or of the kernel as the source
  (`sqrt-function`, `sqrt-kernel`); and a single-precision constant for `sqrt.rnd.f64`, whose
  32 bits the device reads extended with zeros (`sqrt-single-constant-f64`;
  `scripts/probes/sqrt.py`).
- `scripts/probes/instructions.sh`, on `copysign` (9.7.3.2): the name of a device function or
  of the kernel as a source (`copysign-function`, `copysign-kernel`); and a single-precision
  constant for `copysign.f64`, as `a` and as `b`, whose 32 bits the device reads extended with
  zeros (`copysign-single-constant-f64`, `copysign-f64-single-constant-b`;
  `scripts/probes/copysign.py`, `STRICT_CASES`). `ptxas` takes no other modifier than the
  type, `.pred` neither, and no type twice.
- `scripts/probes/instructions.sh`, on floating-point `abs` (9.7.3.9): the type before
  `.ftz` (`absf-type-first`); `.pred` as a modifier (`absf-pred-modifier`, `absf-pred-after`);
  the name of a device function or of the kernel as the source (`absf-function`,
  `absf-kernel`); and a single-precision constant for `abs.f64`, whose 32 bits the device
  reads extended with zeros (`absf-single-constant-f64`; `scripts/probes/abs-float.py`).
- `scripts/probes/instructions.sh`, on floating-point `neg` (9.7.3.10): `.ftz` after the type
  (`negf-ftz-after-type`); `.pred` as a modifier (`negf-pred-modifier`, `negf-pred-after`,
  `negf-ftz-pred`); the name of a device function or of the kernel as the source
  (`negf-function`, `negf-kernel`); and a single-precision constant for `neg.f64`, whose 32
  bits the device reads extended with zeros (`negf-single-constant-f64`;
  `scripts/probes/neg-float.py`).
- `scripts/probes/instructions.sh`, on `rcp` (9.7.3.13): `.approx` twice
  (`rcp-approx-twice`, `rcp-approx-ftz-approx`); `.ftz` with a rounding modifier in double
  precision (`rcp-f64-ftz`); the modifiers in another order than the syntax's, `.approx` or
  `.rnd`, `.ftz`, the type (`rcp-modifier-order`, `rcp-type-first`, `rcp-ftz-after-type`,
  `rcp-ftz-before-rounding`, `rcp-rounding-after-type`, `rcp-reversed`,
  `rcp-f64-rounding-after-type`); `.pred` as a modifier (`rcp-pred-modifier`); the name of a
  device function or of the kernel as the source (`rcp-function`, `rcp-kernel`; not in
  `rcp.{rz,rm,rp}.f64`, where `ptxas` rejects it, `rcp-f64-directed-function`); and a
  single-precision constant for `rcp.rnd.f64`, whose 32 bits the device reads extended with
  zeros, also with the sign bit set (`0fc0400000` gives `+Inf`, not the NaN of a sign
  extension; `rcp-single-constant-f64`; `scripts/probes/rcp.py`, `STRICT_CASES`).
- `scripts/probes/instructions.sh`, on `rcp.approx.ftz.f64` (9.7.3.14): `.approx` twice
  (`rcpf64-approx-twice`); the modifiers in another order than the syntax's, `.approx`, `.ftz`,
  `.f64` (`rcpf64-ftz-approx`, `rcpf64-type-first`, `rcpf64-ftz-after-type`); `.pred` as a
  modifier (`rcpf64-pred-modifier`); the name of a device function or of the kernel as the
  source (`rcpf64-function`, `rcpf64-kernel`); and a single-precision constant, for which the
  device gives `+Inf` for `0f40000000`, `0f00000000`, `0f7f800000` and `0fc0400000`, consistent
  with its 32 bits extended with zeros (upper word `+0`) and with any placement that leaves a
  zero or subnormal upper word of sign `+` (`rcpf64-single-constant`;
  `scripts/probes/rcp-approx-ftz-f64.py`, `STRICT_CASES`).
- `scripts/probes/instructions.sh`, on `rsqrt.approx.ftz.f64` (9.7.3.17): `.approx` twice
  (`rsqrtf64-approx-twice`); the modifiers in another order than the syntax's, `.approx`,
  `.ftz`, `.f64` (`rsqrtf64-ftz-approx`, `rsqrtf64-type-first`, `rsqrtf64-ftz-after-type`);
  `.pred` as a modifier (`rsqrtf64-pred-modifier`); the name of a device function or of the
  kernel as the source (`rsqrtf64-function`, `rsqrtf64-kernel`); and a single-precision
  constant, for which the device gives `+Inf`, also for `0fc0400000`: consistent with its 32
  bits extended with zeros as the low word (the upper word `+0`), which the probe, reading the
  result only, does not establish (`rsqrtf64-single-constant`;
  `scripts/probes/rsqrt-approx-ftz-f64.py`, `STRICT_CASES`).
- `scripts/probes/instructions.sh`, on `rsqrt` (9.7.3.16): `.approx` twice
  (`rsqrt-approx-twice`, `rsqrt-approx-ftz-approx`, `rsqrt-f64-approx-twice`); the modifiers in
  another order than the syntax's, `.approx`, `.ftz`, the type (`rsqrt-modifier-order`,
  `rsqrt-type-first`, `rsqrt-ftz-after-type`, `rsqrt-f64-type-first`); `.pred` as a modifier
  (`rsqrt-pred-modifier`, `rsqrt-f64-pred-modifier`); the name of a device function or of the
  kernel as the source (`rsqrt-function`, `rsqrt-f64-function`, `rsqrt-kernel`); and a
  single-precision constant for `rsqrt.approx.f64`, whose 32 bits the device reads extended
  with zeros (`rsqrt-single-constant-f64`; `scripts/probes/rsqrt.py`).
- `scripts/probes/instructions.sh`, on `lg2` (9.7.3.20): `.approx` twice
  (`lg2-approx-twice`, `lg2-approx-ftz-approx`); the modifiers in another order than the
  syntax's, `.approx`, `.ftz`, the type (`lg2-ftz-first`, `lg2-type-first`,
  `lg2-ftz-after-type`, `lg2-reversed`); `.pred` as a modifier (`lg2-pred-modifier`,
  `lg2-pred-after-type`); and the name of a device function or of the kernel as the source
  (`lg2-function`, `lg2-kernel`).
- `scripts/probes/instructions.sh`, on `ex2` (9.7.3.21): `.approx` twice
  (`ex2-approx-twice`, `ex2-approx-ftz-approx`); the modifiers in another order than the
  syntax's, `.approx`, `.ftz`, the type (`ex2-ftz-first`, `ex2-type-first`,
  `ex2-ftz-after-type`, `ex2-reversed`); `.pred` as a modifier (`ex2-pred-modifier`,
  `ex2-pred-after-type`); and the name of a device function or of the kernel as the source
  (`ex2-function`, `ex2-kernel`).
- `scripts/probes/instructions.sh`, on `sin` (9.7.3.18): `.approx` twice
  (`sin-approx-twice`, `sin-approx-ftz-approx`); the modifiers in another order than the
  syntax's, `.approx`, `.2pi`, `.ftz`, the type (`sin-ftz-first`, `sin-type-first`,
  `sin-ftz-after-type`, `sin-reversed`); `.pred` as a modifier (`sin-pred-modifier`,
  `sin-pred-after-type`); and the name of a device function or of the kernel as the source
  (`sin-function`, `sin-kernel`). The other way round, `ptxas` of CUDA 13.2 does not take
  `.2pi`, from PTX 9.5 (`sin-2pi`); the model follows the spec there.
- `scripts/probes/instructions.sh`, on `cos` (9.7.3.19): the same as on `sin`: `.approx` twice
  (`cos-approx-twice`, `cos-approx-ftz-approx`); the modifiers in another order than the
  syntax's, `.approx`, `.2pi`, `.ftz`, the type (`cos-ftz-first`, `cos-type-first`,
  `cos-ftz-after-type`, `cos-reversed`); `.pred` as a modifier (`cos-pred-modifier`,
  `cos-pred-after-type`); and the name of a device function or of the kernel as the source
  (`cos-function`, `cos-kernel`). The other way round, `ptxas` of CUDA 13.2 does not take
  `.2pi`, from PTX 9.5 (`cos-2pi`); the model follows the spec there.
- `scripts/probes/instructions.sh`, on `tanh` (9.7.3.22): `.approx` twice
  (`tanh-approx-twice`); the type before `.approx` (`tanh-type-first`); `.pred` as a
  modifier (`tanh-pred-modifier`, `tanh-pred-after-type`); and the name of a device function
  or of the kernel as the source (`tanh-function`, `tanh-kernel`).

- `scripts/probes/instructions.sh`, on `cvt` (9.7.10.24): a conversion between `.f16` and
  `.bf16` without a rounding modifier, which loses precision either way and for which the
  Floating Point Notes require one (`cvt-bf16-f16-unrounded`, `cvt-f16-bf16-unrounded`); a
  rounding modifier in `cvt.f32.bf16` and `cvt.f64.bf16`, where nothing is lost and the
  Notes make it illegal (`cvt-f32-bf16-rounded`, `cvt-f64-bf16-rounded`; the spec's own
  example `cvt.f64.bf16.rp` has one); the modifiers of a conversion with a floating-point
  type in another order than the syntax's (`cvt-float-modifier-after-types`,
  `cvt-float-rounding-after-ftz`, `cvt-float-ftz-after-sat`; the spec's examples
  `cvt.f64.bf16.rp`, `cvt.bf16.f16.rz` and `cvt.s8.bf16.rpi` have the rounding modifier last;
  between two integer types the pilot takes `.sat` after the types, as `ptxas` does);
  `.sat` twice (`cvt-sat-twice`, `cvt-float-sat-twice`); `.pred` as a modifier
  (`cvt-pred-modifier`); the address of a variable with an offset as the source
  (`cvt-variable-offset`, `cvt-float-variable-offset`); the name of a device function as the
  source (`cvt-function`); and a single-precision constant as the source of a conversion
  from `.f64` (`cvt-single-constant-f64`).
- `scripts/probes/gating.py`, on versions: `cp.async` with `.shared::cta` under PTX 7.0
  to 7.7, where "support for sub-qualifier `::cta` introduced in PTX ISA version 7.8"
  (`cp-async-cta`; `ptxas` asks for 7.8 where a load names `.shared::cta`).
- `scripts/probes/instructions.sh`, on `szext` and `vote.sync`: the mode after the type
  (`szext-mode-after-type`, `vote-sync-type-first`), `.sync` after the mode
  (`vote-all-sync`), and a constant as the source of `vote.sync`, where "operand `a` is a
  predicate register" (`vote-sync-source-constant`).

`lake exe linkfuzz` counts the modules that differ for one of these reasons as "core
stricter on purpose".

## 4. The assembler is narrower than the text of the spec

Forms the text of the spec does not exclude and `ptxas` rejects. No program with them
reaches a device, so a decoder rejects them too:

- in the list of a vector store, a component of a vector register together with a
  constant ("must be register or constant"; each goes with a register), and an integer
  together with a floating-point number, register or constant (`instructions.sh`,
  `st-vector-list-component-constant`, `st-vector-list-int-constant-float`,
  `st-vector-list-int-float-constants`);
- the bit bucket `_` as destination of `mov` or `add` (`instructions.sh`, `mov-bucket`,
  `add-bucket`), of `and` (`and-bucket`, `and-pred-bucket`) and of `or` (`or-bucket`,
  `or-pred-bucket`);
- a special register as an operand of an instruction other than `mov` and `cvt`
  (`operands.sh`, `sreg-in-add` and the two after it);
- `.sat` on `add` with a type other than `.s32` (`instructions.sh`, `add-sat-s16`,
  `add-sat-s64`);
- a special register read with a floating-point type. A bit-size register such as
  `%envreg0` is compatible with `.f32` by 5.2.1, and `mov.f32 f, r` is accepted for an
  ordinary `.b32` register `r`, but `mov.f32 f, %envreg0` is rejected, and so is every
  `cvt` to or from a floating-point type with a special register as source
  (`instructions.sh`, `mov-f32-special-register` and the three after it).
  `Fit.acceptsSreg` in the core has this rule.
- a value of less than 32 bits passed to a `.param` variable of a function
  (`instructions.sh`, `call-param-u8`): the spec says "at least 32-bits" of register
  parameters only, and `ptxas` refuses both ("passing predicate, 8-bit and 16-bit
  parameters to device functions is not supported");
- a value in parameter memory with another alignment than the parameter, also between a
  register and a variable (`call-aligned-formal-register`): the spec asks for matching
  alignment of byte arrays only;
- a store to a parameter of a function, and a load from one of its return values, in its
  own body (`instructions.sh`, `callee-st-input`, `callee-ld-result`); a parameter of the
  caller passed on as an argument (`call-arg-kernel-param`); a component of a vector
  register or a special register as an argument (`call-arg-component`,
  `call-arg-special-register`);
- a component of a vector register as an operand of integer `div` with the type `.u64` or
  `.s64`, as the destination or as either source, with a guard or without,
  with `.v2 .b64`, `.v2 .u64` and `.v2 .s64` registers (`instructions.sh`,
  `divint-64-component-destination` and the seven after it).
  `ptxas` gives `div` of a 64-bit type to a subroutine of its own and copies the operands
  into it as they are written; there it stops at the component ("Parsing error near '.y':
  syntax error", in a file it calls `<builtin>`). With the 16- and 32-bit types it takes
  the component. `DivRem.wideComponent` has this rule;
- the same for integer `rem` with `.u64` and `.s64` (`instructions.sh`,
  `remint-64-component-destination` and the seven after it): the same message from the
  same subroutine;
- a component of a vector register as an operand of floating-point `div` with `.rz`, `.rm`
  or `.rp`, with `.f32` (with `.ftz` and without) and with `.f64`, as the destination or as
  either source, without a guard and under a guard that holds or is negated
  (`instructions.sh`, `divf-rz-component-destination` and the ten after it; the same
  message, "Parsing error near '.x': syntax error"). With `.rn`, `.approx` and
  `.full` it takes the component, of a `.v2` and of a `.v4 .f32` register, and with
  `div.rn.f64` of a `.v2 .b64` register. `DivFloat.parse` has this rule;
- a component of a vector register as an operand of `sqrt.rz.f64`, `sqrt.rm.f64` and
  `sqrt.rp.f64`, as the destination or as the source, with `.v2 .f64` and `.v2 .b64`
  registers (`instructions.sh`, `sqrt-f64-directed-component-source` and the two after
  it): "Parsing error near '.x'", as for `div.u64`. `ptxas` treats these three forms as a
  call (the name of a function as their source gives "Call argument 'fn' has illegal state
  space", `sqrt-f64-directed-function`). `sqrt.rn.f64` and the single-precision forms take a
  component (for `div.rm.f64` see the entry above, for `rcp.rm.f64` the next). `Sqrt.parse` has this rule;
- a component of a vector register as an operand of `rcp.rz.f64`, `rcp.rm.f64` and
  `rcp.rp.f64`, as the destination or as the source, without a guard and under a guard that
  holds or is negated, with `.v2 .f64` and `.v2 .b64` registers (`instructions.sh`,
  `rcp-f64-directed-component-source` and the four after it): "Parsing error near '.x'", as
  for `sqrt`, and the name of a function as their source is refused
  (`rcp-f64-directed-function`). `rcp.rn.f64` and the single-precision forms, with each
  rounding modifier and with `.approx`, take a component, of a `.v2` and of a `.v4 .f32`
  register. `Rcp.parse` has this rule;
- `.ftz` on floating-point `mad` under a PTX version before 1.4 (`instructions.sh`,
  `madf-v13-ftz-no-rounding`: "Feature '.ftz' requires PTX ISA .version 1.4 or later"); the
  section does not say so. `MadFloat.parse` has this rule; it matters only for the forms of
  `sm_1x`, which the model refuses by name anyway;
- in `cvt` with `.bf16` (9.7.10.24): a register wider than the type, on either side. The
  Notes say "A source register wider than the specified type may be used, except when the
  source operand has .bf16" and the same of a destination of `.bf16`; `ptxas` also takes no
  wider register for the other operand of such a conversion, and for `.u8` and `.s8` none
  but one of 8 bits (`instructions.sh`, `cvt-bf16-wide-destination` and the four after it).
  `Cvt.fitOf` has this rule;
- in `cvt` with `.bf16` as the source, `.sat` to an integer type: the Integer Notes allow
  `.sat` where saturation is possible and call it redundant for a floating-point source;
  `ptxas` rejects it with `.bf16` ("Illegal modifier '.sat'"; `cvt-sat-s16-bf16`), as it does
  `.sat` to `.bf16` and from `.bf16` to `.f32` and `.f64`, which the Floating Point Notes do
  not allow (".sat ... Applies to .f16, .f32, and .f64 types");
- in `cvt` between `.f16` and `.bf16`, which have one size, an integer rounding modifier: the
  Notes give integer rounding to "same-size float-to-float conversions"; `ptxas` takes it
  only between a type and itself (`cvt-bf16-f16-rni`);
- in `cvt` with `.ftz` from a floating-point type where one of the types has 64 bits, a
  `.b128` register as either operand (26 forms: `cvt.ftz.f64.f32`, `cvt.rnd.ftz.f32.f64`,
  `cvt.irnd.ftz.{s64,u64}.f32`, each with `.sat` and without), and in
  `cvt.{rz,rm,rp}.ftz{.sat}.f32.f64` a destination register wider than 32 bits: `ptxas`
  stops with "Arguments mismatch for instruction 'mov'", an instruction the line does not
  have (`cvt-ftz-b128-source-f64` and the three after it). With `.rn`, and without `.ftz`, the
  same registers are taken. Found by `lake exe instrfuzz`. `Cvt.assemblerFails` has this rule;
- the spec's own examples `cvt.f32.s32 f,i` and `cvt.s32.f64 j,r` without a rounding
  modifier: the Notes require one there, and `ptxas` asks for it ("Rounding modifier
  required"; `cvt-f32-s32-unrounded`, `cvt-s32-f64-unrounded`), so the examples are what is
  wrong, and the model follows the Notes and `ptxas`;
- a component of a vector register as an operand of `vadd`, `vsub`, `vabsdiff`, `vmin` and
  `vmax`, as destination or as source: "The source and destination operands are all 32-bit
  registers" (9.7.20.1), and `ptxas` says "Arguments mismatch for instruction 'mov'"
  (`instructions.sh`, `vadd-component-source` and the three after it);
- the comparisons `lo`, `ls`, `hi` and `hs` of `setp` with a signed, bit or floating-point
  type. The spec says they "may be used instead of" `lt`, `le`, `gt`, `ge` "for unsigned
  values" and does not exclude them elsewhere (`instructions.sh`, `setp-lo-s32` and the
  like).

## 5. The driver and the assembler differ from each other

- **The capacity of shared memory.** A module that names `.target sm_120` and declares
  64 KB of `.shared` memory is rejected by `ptxas -arch=sm_120` (48 KB) and runs when the
  driver loads it on the RTX 5090: the driver compiles for the device, with the capacity
  of `sm_120a` (`scripts/probes/shared-64k.ptx`, `limits.sh`). The core has no rule on
  capacity: it is the device's (`docs/design.md`, 6.3).

## Where the spec contradicts itself

Where two places of the spec say different things, the model does not pick the stricter
sentence against the spec's own examples; it takes what the examples, `ptxas` and the
device agree on, and says so here.

* **A constant as the source of `st`** (9.7.10.11). The Notes of the section say "Operand
  `b` must be in the `.reg` state space"; the examples of 11.3.2 (`.func`) store constants
  as the scalar source: "`st.param.u32 [N], 2;`" and "`st.param.b32 [numbers + 0], 5;`".
  `ptxas` takes a constant as the source of every `st` (`scripts/probes/instructions.sh`,
  `st-constant`, `st-local-r32-constant`), and the device stores it (the random programs
  store constants with `genSt` and `genStAddr32`). The model takes a constant as the scalar
  source, on these examples (`Instructions/St.lean`). The boundary is the examples: for a
  vector, 6.4.3 has a vector register or "a brace-enclosed list of similarly typed
  scalars", and no example of the manual has a constant in a list, so the Note decides
  there: a constant as an element of a source list is `invalid` (`ptxas` takes it:
  STRICTER, `st-vector-list-constant`, `st-shared-v4-list-constants`); so is a special
  register as the source, scalar and in a list, of which no example speaks.
* **The sign of `.xorsign` in packed half-precision `max`** (9.7.4.8). The semantics block for
  `.f16x2` and `.bf16x2` sets it "`if (.xorsign && !isNaN(fA[i]))`"; the block for `.f16` and
  `.bf16` of the same section has "`if (.xorsign && !isNaN(d))`", the Description says "If the
  result of max is NaN then the .xorsign and .abs modifiers will be ignored", and both blocks
  of `min` (9.7.4.7) test the result. The readings differ where `fA[i]` is a NaN and `fB[i]`
  a number, without `.NaN`: `max.xorsign.abs.f16x2` with element 0 of `a` `0xfe00` and of `b`
  `0x3c00` gives `0xbc00` (-1) there by the sentence and the scalar block, `0x3c00` (+1) by the
  packed line. The model takes the sentence and the scalar block (`Instructions/MaxHalf.lean`,
  `Tests/Instructions/MaxHalf.lean`), and so does the device: of such elements in the run of
  every pair (`scripts/probes/max-half-exhaustive.c`), 259,801,080 in each of
  `max.xorsign.abs.f16x2` and `max.ftz.xorsign.abs.f16x2` and 33,163,256 in
  `max.xorsign.abs.bf16x2`, every one agrees with the Description's reading and none is as the
  packed line only (the readings give the same bits, `+|fB[i]|`, where the signs of `fA[i]` and
  `fB[i]` are equal); the sweeps of `scripts/probes/max-half.py` have 3,168, likewise, 384 of which tell the
  readings apart.

* **The modes of `prmt`** (9.7.10.7). The semantics block gives a mode
  `ctl[0] = ctl[1] = ctl[2] = ctl[3] = (c >> 0) & 0x3` and each byte of the result as
  `ReadByte( mode, ctl[i], tmp64 )`, a function the spec does not define and which gets the
  same arguments for the four bytes: so the four bytes are equal, whatever it is. The tables
  of the section give the four bytes different sources in 18 of their 24 rows (all but the
  four of `rc8`, the row 3 of `ecl` and the row 0 of `ecr`): `prmt.b32.f4e` of
  `a = 0x33221100`, `b = 0x77665544` with `c = 0` is `0x33221100` by the table. The device
  gives the tables' result for every value of `c[15:0]` of every mode
  (`scripts/probes/prmt.py`, 1,179,648 results, 884,736 of them with bytes that are not all
  equal), and the Description speaks of the tables; the model takes the tables
  (`Instructions/Prmt.lean`, `block_contradicts_table`). For the generic form the block and
  the Description agree.
* **The clamp of `cvt.pack`** (9.7.10.25). The semantics block limits each source in two
  lines, and the second starts again from the source: `ta = a < MIN(convertType) ?
  MIN(convertType) : a; ta = a > MAX(convertType) ? MAX(convertType) : a;` (and the same for
  `tb`). Read as it is written, the first line is lost, and a source below `MIN` is not
  limited: its low bits are packed (`cvt.pack.sat.u8.s32.b32` of `a` = -300 would put
  `0xd4` there). The Description says the sources "are converted ... with saturation", and
  the note on `.sat` that it "limits the converted values to MIN(convertType)..
  MAX(convertedType)". The device limits both ways: `scripts/probes/cvt-pack.py` runs the
  eight forms on 9,721 operands each, the edges of every type among them, and the device
  gives the saturated value in every case, where the literal reading differs in 3,074 to
  6,569 cases of each form. The model takes the Description: `min(MAX, max(MIN, a))`
  (`Instructions/CvtPack.lean`, `clamp`).

* **The destination type in the Semantics of half-precision `set`** (9.7.8.1). The block
  tests `if (dtype == .f16x2 || stype == .bf16x2)` before it writes 1.0 or 0.0 in each half,
  and `else if (dtype == .f16 || stype == .bf16)` before it writes 1.0 or 0.0; read as
  written, `set.lt.u32.bf16x2` writes 1.0 in a half where `lt` holds, `set.lt.u32.bf16` 1.0,
  and `set.lt.bf16.f32` (which falls to the integer branch) `0xffffffff`. The Description
  says "0xffffffff is written for destination types .u32/.s32. ... 1.0 in target precision
  floating point format is written for destination type .f16, .bf16", and the `.f16` line
  beside each test reads `dtype`. The device follows the Description: `scripts/probes/set-half.py`
  gives `0xffff` in each half for `.u32.bf16x2` and `.s32.bf16x2`, `0xffffffff` for
  `.u32.bf16` and `.s32.bf16`, and `0x3f80` for `.bf16` with every source type, in every
  case. The model takes the Description (`Instructions/SetHalf.lean`, `trueBits`).

## Where the spec is silent

What the toolchain does where the spec says nothing (the layout of memory, the scope of
labels, the end of a function body without `ret`, which NaN a floating-point instruction
returns, when `.ftz` flushes a result, and more) is not a deviation. Those
observations are in `docs/design.md`, section 12, with their probes.

* **The window of the kernel parameters reaches one byte past the last parameter**
  (2026-12-10, RTX 5090, CUDA 13.2, `ptxas -O0`; `scripts/probes/isspacep.py`, the kernel
  `device: the end of the parameter window`). The spec: "each window is defined by a window
  base and a window size that is equal to the size of the corresponding state space"
  (6.4.1.1). For a kernel with one `.u64` parameter `pbuf`, `isspacep.param` of `pbuf+8`
  is 1 (`pbuf+9` and `pbuf+15` are 0): the disassembly compares with `<=` the end
  (`ISETP.GE.U64` against `c[0x0][0x348]`, `ISETP.LE.U64` against `c[0x0][0x350]`). The
  model's windows are an input of the launch (`Windows`), so nothing is refused; a launch
  that is to be this device's gives the window one byte more than the parameters. Not
  checked: kernels with more parameters or of other sizes.

### D37. `cvt.pack` into a register of more than 32 bits

- **Spec.** "Destination d is an unsigned 32-bit integer" (9.7.10.25), and `cvt` takes a
  wider destination: "When a destination operand has a size that exceeds the
  instruction-type size, the destination data is zero- or sign-extended to the size of the
  destination register" (9.4.1); Table 28 has "zext" for `.u32` into 64 and 128 bits.
- **Observed** (2026-12-10, RTX 5090, CUDA 13.2). With `ptxas -O0`, behind a branch that is
  not taken, so that the old value of the destination is live at the instruction,
  `@!%p bra skip; cvt.pack.sat.s8.s32.b32 %sd, 106, %r, %br; skip:` with `%p` true and
  `%sd` = `0x9bdbb699f7dbbeac` gives `0x9bdbb69955556a80`: the low 32 bits are the
  section's, and the upper half is the old one. So with a `.u64`, `.s64`, `.b64` and a
  `.b128` destination (the bits above 32 keep the old ones), with the 16-bit and the
  narrower types. Without the branch the upper bits come out 0, as if extended: the old value
  is dead there (the case `D37: d u64, old value dead`), which is why a probe of the
  instruction alone does not see it. A component of a `.v2 .u64` register as destination,
  `.x` and `.y`, behind the same branch, keeps the old upper half too; without the branch a
  `.y` gave `0x00fffdc0` above 32 once (run by hand, not in the probe). With `ptxas -O3` the
  same shapes give bits above 32 that vary from run to run (`0xd67d69ed`, `0xde7d69ef`, 0;
  a component gave 0), neither the old value nor always 0; the low 32 bits are the
  section's. Controls, as the spec says at `-O0` and `-O3`: a 32-bit destination of `.u32`,
  `.s32` or `.b32` in the same shape, and `cvt.u64.u32` into a `.u64` register in the same
  shape, which zero-extends. A 16-bit register is no destination of `cvt.pack` (`ptxas`:
  "Arguments mismatch").
- **Not checked.** A component of a `.v2 .b64` or `.v2 .s64` register.
- **Reproduce.** `scripts/probes/cvt-pack.py`, the cases `D37: ...` and `live: ...`;
  `--optimized` checks the `-O3` results under a mask (`OPTIMIZED`: the low 32 bits). Found by `lake exe instrfuzz` (gate of unit 9.7.10.25, seed
  932: 95 programs, 943 among them).
- **Core.** Not defined: the decoder of `cvt.pack` answers `unsupported` for every
  destination register of more than 32 bits (`CvtPack.wide`), whether or not its old value
  is live, which the model does not know.

### D38. `cvt.pack` with a `.b128` register as `a`, or as `b` of the forms with `c`

- **Spec.** `a` and `b` are of `.abType`, `.s32` (9.7.10.25), and a source register wider
  than the type is read as its low bits ("chopped", 9.4.1, Table 27).
- **Observed** (2026-12-10, RTX 5090, CUDA 13.2, the same with `ptxas -O0` and `-O3`). The
  32-bit words of the `.b128` register take the places of the source and of the one after
  it: `cvt.pack.sat.s8.s32.b32 d, %q, %a, %c` with `%q` all ones, `%a` = -300 and `%c` =
  `0xdeadbeef` gives `0xfed4ffff` (`a` = -1, `b` = -1, `c` = -300), where the section gives
  `0xbeefff80`; `%a, %q, %c` gives `0xffff80ff` (`b` = -1, `c` = -1), where the section gives
  `0xbeef80ff`. `ptxas` reports nothing. As `a` of the forms without `c` the same:
  `cvt.pack.sat.s16.s32 d, %q, %a` gives `0xffffffff` (`a` = -1, `b` = -1), where the
  section gives `0xfffffed4`, and `cvt.pack.sat.u16.s32 d, %q, %b` (`%b` = 70000) gives 0,
  where the section gives `0xffff`. Controls, as the spec says: as `b` of the forms without
  `c`, where no operand follows it, a `.b128` register is read as its low 32 bits
  (`cvt.pack.sat.s16.s32 d, %a, %q` gives `0xfed4ffff`, `cvt.pack.sat.u16.s32 d, %b, %q`
  gives `0xffff0000`); so is one as `c` (`cvt.pack.sat.u4.s32.b32 d, %a, %b, %q` gives
  `0xffffff0f`); `.u64` and `.b64` registers as `a`, `b` and `c` are read as theirs.
- **Not checked.** Nothing further of these shapes.
- **Reproduce.** `scripts/probes/cvt-pack.py`, the cases `D38: ...`, `c: b128 low bits`,
  `b: b128 low bits, ...`, `a: b64 low bits`, `b: b64 low bits` and `... u64 low bits`. Found by `lake exe instrfuzz`
  (gate of unit 9.7.10.25, seed 932: 101 programs).
- **Core.** Not defined: the decoder of `cvt.pack` answers `unsupported` for a `.b128`
  register as `a`, and as `b` of the forms with `c` (`CvtPack.is128`). As `b` of `.u16` and
  `.s16`, and as `c`, it is defined.
