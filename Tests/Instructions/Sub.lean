module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `sub` (9.7.1.2)

What the decoder of `PTXLean/Instructions/Sub.lean` says, with one example for each probe
on `sub` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets the packed forms are there; and a kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/SubVectors.lean`, which `scripts/probes/sub-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Sub

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types and `.sat`

`.type1 = { .u16, .u32, .u64, .s16, .s64 }`, and `.type2 = { .s32, .u8x4, .s8x4 }` with
`.sat` or without. -/

-- sub-u16
example : verdict (ins "sub" ["u16"] [r "%h", r "%h", r "%h"]) = .accepted := by decide +kernel
-- sub-u32
example : verdict (ins "sub" ["u32"] [r "%r", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- sub-u64
example : verdict (ins "sub" ["u64"] [r "%d", r "%d", n 1]) = .accepted := by decide +kernel
-- sub-s16
example : verdict (ins "sub" ["s16"] [r "%sh", r "%sh", r "%sh"]) = .accepted := by decide +kernel
-- sub-s32: an example of the section, `sub.s32 c,a,b;`
example : verdict (ins "sub" ["s32"] [r "%s", r "%s", n 1]) = .accepted := by decide +kernel
-- sub-s64
example : verdict (ins "sub" ["s64"] [r "%d", r "%d", r "%d"]) = .accepted := by decide +kernel
-- sub-u8
example : verdict (ins "sub" ["u8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- sub-bits-type
example : verdict (ins "sub" ["b32"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- sub-pred
example : verdict (ins "sub" ["pred"] [r "%p", r "%p", r "%p2"]) = .invalid := by decide +kernel
-- sub-sat-s32
example : verdict (ins "sub" ["sat", "s32"] [r "%s", r "%s", n 1]) = .accepted := by decide +kernel
-- sub-s32-sat: modifiers come in any order.
example : verdict (ins "sub" ["s32", "sat"] [r "%s", r "%s", n 1]) = .accepted := by decide +kernel
-- sub-sat-constants: defined, unlike the same form of `add` (`docs/deviations.md`, D14):
--   the device gives the limited difference for every pair of constants tried.
example : verdict (ins "sub" ["sat", "s32"] [r "%s", neg 2147483648, n 1]) = .accepted := by
  decide +kernel
example : verdict (ins "sub" ["sat", "s32"] [r "%s", n 5, neg 2147483648]) = .accepted := by
  decide +kernel
-- sub-sat-u32: `.sat` "applies only to `.s32`, `.u8x4`, `.s8x4` types"; `add` has it.
example : verdict (ins "sub" ["sat", "u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by
  decide +kernel
-- sub-sat-s16
example : verdict (ins "sub" ["sat", "s16"] [r "%sh", r "%sh", r "%sh"]) = .invalid := by
  decide +kernel
-- sub-sat-s64
example : verdict (ins "sub" ["sat", "s64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- sub-sat-u16
example : verdict (ins "sub" ["sat", "u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- sub-sat-u64
example : verdict (ins "sub" ["sat", "u64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- sub-sat-twice: STRICTER: the syntax of the spec has `.sat` once (9.7.1.2)
example : verdict (ins "sub" ["sat", "sat", "s32"] [r "%s", r "%s", r "%s"]) = .invalid := by
  decide +kernel
-- sub-pred-modifier: STRICTER: `ptxas` accepts `.pred` as a modifier; the syntax has no
--   modifier but `.sat`
example : verdict (ins "sub" ["pred", "u32"] [r "%r", r "%r", r "%r"]) = .invalid := by
  decide +kernel
-- sub-u16x2: STRICTER: `ptxas` takes it, as for `add` (`scripts/probes/sub.py` says under
--   which versions and targets); the types of 9.7.1.2 do not have it
example : verdict (ins "sub" ["u16x2"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- sub-s16x2: STRICTER
example : verdict (ins "sub" ["s16x2"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- sub-sat-s16x2
example : verdict (ins "sub" ["sat", "s16x2"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel

/-! ### Operands -/

-- sub-bits-register: a `.b32` register goes with every 32-bit type.
example : verdict (ins "sub" ["u32"] [r "%br", r "%br", r "%r"]) = .accepted := by decide +kernel
-- sub-signed-unsigned
example : verdict (ins "sub" ["s32"] [r "%r", r "%r", r "%s"]) = .accepted := by decide +kernel
-- sub-constants
example : verdict (ins "sub" ["u32"] [r "%r", n 1, n 2]) = .accepted := by decide +kernel
-- sub-negative-constant
example : verdict (ins "sub" ["u16"] [r "%h", r "%h", neg 1]) = .accepted := by decide +kernel
-- sub-constant-too-big: a constant is cut to the type.
example : verdict (ins "sub" ["u16"] [r "%h", r "%h", n 70000]) = .accepted := by decide +kernel
-- sub-component-source
example : verdict (ins "sub" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1]) = .accepted := by decide +kernel
-- sub-component-destination
example : verdict (ins "sub" ["u32"] [sel "%v" 0, r "%r", r "%r2"]) = .accepted := by decide +kernel
-- sub-wider-source
example : verdict (ins "sub" ["u32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- sub-wider-destination
example : verdict (ins "sub" ["u32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- sub-narrower-type
example : verdict (ins "sub" ["u16"] [r "%h", r "%r", r "%h"]) = .invalid := by decide +kernel
-- sub-float-constant
example : verdict (ins "sub" ["u32"] [r "%r", r "%r", dec 1]) = .invalid := by decide +kernel
-- sub-float-register
example : verdict (ins "sub" ["u32"] [r "%r", r "%f", r "%r"]) = .invalid := by decide +kernel
-- sub-bucket
example : verdict (ins "sub" ["u32"] [.atom .bucket, r "%r", r "%r"]) = .invalid := by decide +kernel
-- sub-special-register
example : verdict (ins "sub" ["u32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- sub-two-operands
example : verdict (ins "sub" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- sub-four-operands
example : verdict (ins "sub" ["u32"] [r "%r", r "%r", r "%r", r "%r"]) = .invalid := by
  decide +kernel
-- sub-address-operand
example : verdict (ins "sub" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- sub-vector-operand
example : verdict (ins "sub" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- sub-no-type
example : verdict (ins "sub" [] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- sub-two-types
example : verdict (ins "sub" ["u32", "s32"] [r "%r", r "%r", r "%r"]) = .invalid := by
  decide +kernel
-- sub-rounded
example : verdict (ins "sub" ["rn", "u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by
  decide +kernel
-- sub-ftz
example : verdict (ins "sub" ["ftz", "u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by
  decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- sub-guard
example : verdict (ins "sub" ["u32"] [r "%r", r "%r", n 1] (gd "%p")) = .accepted := by
  decide +kernel
-- sub-guard-negated
example : verdict (ins "sub" ["sat", "s32"] [r "%s", r "%s", n 1] (gd "%p" true)) = .accepted := by
  decide +kernel
-- sub-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/sub.py`).
example : verdict (ins "sub" ["u32"] [sel "%v" 1, r "%r", n 1] (gd "%p")) = .undefined := by
  decide +kernel
-- sub-guard-first-component: the first component keeps its value on the device, as the
--   spec says, and is refused with the others: a guarded write to any component is what
--   the core does not trust (`Sem.guardSafe`). Review round 1, finding 1.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      verdict (ins "sub" ["u32"] [sel "%v" i, r "%r", n 1] (gd "%p")))
    = List.replicate 4 .undefined := by decide +kernel
-- sub-sat-component: DEVICE: D2. The device does not limit the difference.
example : verdict (ins "sub" ["sat", "s32"] [sel "%v" 1, r "%s", n 1]) = .undefined := by
  decide +kernel
-- sub-sat-first-component: DEVICE: D2. Not limited in the first component either; the
--   third and the fourth were not written on the device and are refused with them.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      verdict (ins "sub" ["sat", "s32"] [sel "%v" i, r "%s", n 1]))
    = List.replicate 4 .undefined := by decide +kernel
-- Without `.sat` and without a guard a component is a destination like any other.
example : verdict (ins "sub" ["s32"] [sel "%v" 1, r "%s", n 1]) = .accepted := by decide +kernel

/-! ### The packed types

"For instruction types `.u8x4`, `.s8x4` operands d, a and b have type `.b32`." The probes
have the target `sm_120f`. -/

-- subp-u8x4: an example of the section, `sub.u8x4 p, q, r;`
example : verdict (ins "sub" ["u8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- subp-s8x4
example : verdict (ins "sub" ["s8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- subp-sat-u8x4
example : verdict (ins "sub" ["sat", "u8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by
  decide +kernel
-- subp-sat-s8x4
example : verdict (ins "sub" ["sat", "s8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by
  decide +kernel
-- subp-u8x4-sat
example : verdict (ins "sub" ["u8x4", "sat"] [r "%br", r "%br", r "%br"]) = .accepted := by
  decide +kernel
-- subp-base-target: TARGET (PTX 9.2, on `sm_107f` and `sm_120f` and higher in their
--   families; `ptxas` rejects it for `sm_120`). The decoder accepts it; the feature table
--   decides, as below under "Availability".
example : verdict (ins "sub" ["s8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- subp-u32-register: the operands of a packed type are `.b32` registers
example : verdict (ins "sub" ["u8x4"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- subp-s32-register
example : verdict (ins "sub" ["s8x4"] [r "%s", r "%s", r "%s"]) = .invalid := by decide +kernel
-- subp-u32-destination
example : verdict (ins "sub" ["u8x4"] [r "%r", r "%br", r "%br"]) = .invalid := by decide +kernel
-- subp-single-register
example : verdict (ins "sub" ["u8x4"] [r "%br", r "%f", r "%br"]) = .invalid := by decide +kernel
-- subp-narrow
example : verdict (ins "sub" ["u8x4"] [r "%br", r "%bh", r "%br"]) = .invalid := by decide +kernel
-- subp-wide
example : verdict (ins "sub" ["u8x4"] [r "%br", r "%bd", r "%br"]) = .invalid := by decide +kernel
-- subp-constant
example : verdict (ins "sub" ["u8x4"] [r "%br", r "%br", n 1]) = .invalid := by decide +kernel
-- subp-component: a component of a `.v2 .b32` register is a `.b32` register like any other
example : verdict (ins "sub" ["u8x4"] [sel "%vb" 0, sel "%vb" 1, r "%br"]) = .accepted := by
  decide +kernel
-- subp-integer-component
example : verdict (ins "sub" ["u8x4"] [r "%br", sel "%v" 0, sel "%v" 1]) = .invalid := by
  decide +kernel
-- subp-bucket
example : verdict (ins "sub" ["u8x4"] [.atom .bucket, r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- subp-special-register
example : verdict (ins "sub" ["u8x4"] [r "%br", r "%laneid", r "%br"]) = .invalid := by
  decide +kernel
-- subp-rounded
example : verdict (ins "sub" ["rn", "u8x4"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- subp-cc: `sub.cc` (9.7.2.3) has no packed type
example : verdict (ins "sub" ["cc", "u8x4"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- subp-sat-twice: STRICTER
example : verdict (ins "sub" ["sat", "sat", "u8x4"] [r "%br", r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- subp-guard
example : verdict (ins "sub" ["sat", "u8x4"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- subp-guard-component: DEVICE: D1
example : verdict (ins "sub" ["u8x4"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- subp-sat-component: DEVICE: D2
example : verdict (ins "sub" ["sat", "u8x4"] [sel "%vb" 1, r "%br", r "%br"])
    = .undefined := by decide +kernel
example : verdict (ins "sub" ["sat", "s8x4"] [sel "%vb" 1, r "%br", r "%br"])
    = .undefined := by decide +kernel
-- subp-sat-first-component: DEVICE: D2, and subp-guard-first-component (D1: refused with
--   the second component, though the device keeps its value)
example : (verdict (ins "sub" ["sat", "u8x4"] [sel "%vb" 0, r "%br", r "%br"]),
    verdict (ins "sub" ["sat", "s8x4"] [sel "%vb" 0, r "%br", r "%br"]),
    verdict (ins "sub" ["s8x4"] [sel "%vb" 0, r "%br", r "%br"] (gd "%p")))
    = (.undefined, .undefined, .undefined) := by decide +kernel

/-! ### The other instructions with the opcode `sub`

A `sub` with a floating-point type among its modifiers is not integer `sub`: it is the
instruction of 9.7.3.4 (`Instructions/SubFloat.lean`, `Tests/Instructions/SubFloat.lean`),
or of 9.7.4.2 (`Instructions/SubHalf.lean`, `Tests/Instructions/SubHalf.lean`), or of
9.7.5.2 or 9.7.6.2, which no file defines yet, and of which the instruction set says what it
says of an opcode no file defines. `sub.cc` is decoded by
`Instructions/Subc.lean` (`Tests/Instructions/Subc.lean`). -/

-- sub-f32: floating-point `sub` (9.7.3.4)
example : verdict (ins "sub" ["f32"] [r "%f", r "%f", r "%f"]) = .accepted := by decide +kernel
-- sub-f16: half-precision `sub` (9.7.4.2, `Instructions/SubHalf.lean`)
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", r "%fh"]) = .accepted := by decide +kernel
-- sub-mixed-precision: mixed-precision `sub` (9.7.5.2, `Instructions/SubMixed.lean`)
example : verdict (ins "sub" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%f"]) = .accepted := by
  decide +kernel
-- sub-float-and-integer: not PTX: a floating-point type of 9.7.3.4 with an integer type
--   (`Instructions/SubFloat.lean`)
example : verdict (ins "sub" ["f32", "s32"] [r "%s", r "%s", r "%s"]) = .invalid := by
  decide +kernel
-- sub-cc: `sub.cc`
example : verdict (ins "sub" ["cc", "u32"] [r "%r", r "%r", r "%r2"]) = .accepted := by
  decide +kernel

-- Which instruction a `sub` is.
open PTX.Instructions in
example : ([["u32"], ["sat", "s32"], ["u8x4"], ["u32", "s32"], ["cc", "u32"], ["f32"],
      ["rn", "f32", "f16"], ["f32", "s32"], ["e4m3x4", "e2m1x4"]].map fun mods =>
        Sub.claims { opcode := "sub", mods })
    = [true, true, true, true, false, false, false, false, false] := by decide +kernel
open PTX.Instructions in
example : Sub.claims { opcode := "subc", mods := ["u32"] } = false := by decide +kernel

/-! ### What the forms compute

"d = a - b", cut to the type. -/

/-- The value of `sub.t`, or with `sat` of `sub.sat.t`, for two operands. -/
def value (t : DataType) (sat : Bool) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.Sub.value ⟨t, sat, .bucket, .bucket, .bucket⟩ x y

example : (value u32 false (5 : BitVec 32) 7, value u32 false (0 : BitVec 32) 1,
    value s32 false (0x80000000 : BitVec 32) 1, value u16 false (0 : BitVec 16) 1,
    value s16 false (0x8000 : BitVec 16) 1, value u64 false (0 : BitVec 64) 1,
    value s64 false (0x8000000000000000 : BitVec 64) 1)
    = (0xfffffffe, 0xffffffff, 0x7fffffff, 0xffff, 0x7fff, 0xffffffffffffffff,
       0x7fffffffffffffff) := by decide +kernel

/-! `.sat` "limits result to MININT..MAXINT (no overflow) for the size and signedness of
the operation". For `.s32`: the difference of the two signed numbers, limited. -/

open PTX.Instructions.Sub in
example : [satSub (0x7fffffff : BitVec 32) 0xffffffff,     -- 2^31 - 1 - (-1): above
    satSub (0x80000000 : BitVec 32) 1,                      -- -2^31 - 1: below
    satSub (0 : BitVec 32) 0x80000000,                      -- 0 - (-2^31): above by one
    satSub (0xffffffff : BitVec 32) 0x80000000,             -- -1 - (-2^31): the largest
    satSub (0x80000000 : BitVec 32) 0x80000000,             -- -2^31 - (-2^31)
    satSub (0x7fffffff : BitVec 32) 0x80000000,             -- 2^31 - 1 - (-2^31): above
    satSub (0x80000000 : BitVec 32) 0x7fffffff,             -- -2^31 - (2^31 - 1): below
    satSub (5 : BitVec 32) 7]
    = [0x7fffffff, 0x80000000, 0x7fffffff, 0x7fffffff, 0, 0x7fffffff, 0x80000000, 0xfffffffe] := by
  decide +kernel
-- The form with `.sat` limits, and the one without it wraps.
example : (value s32 true (0x80000000 : BitVec 32) 1, value s32 false (0x80000000 : BitVec 32) 1)
    = (0x80000000, 0x7fffffff) := by decide +kernel

/-! The limited difference of two unsigned numbers: zero where the second is the larger. -/

open PTX.Instructions.Sub in
example : (satSubU (5 : BitVec 8) 7, satSubU (7 : BitVec 8) 5, satSubU (0 : BitVec 8) 0xff,
    satSubU (0xff : BitVec 8) 0, satSubU (0x80 : BitVec 8) 0x80)
    = (0, 2, 0, 0xff, 0) := by decide +kernel

/-! The packed types: "quarter-word operands are then subtracted in parallel",
`d[i] = iA[i] - iB[i]` with `iA[0] = a[0:7]`, ..., `iA[3] = a[24:31]`. No borrow goes from
one quarter word into the next. -/

-- Each quarter word alone: `04 03 02 01` less `01 01 01 01`.
example : value u8x4 false (0x04030201 : BitVec 32) 0x01010101 = 0x03020100 := by decide +kernel
-- `00 - 01` is `ff` in each, where the 32-bit difference would be `fefefeff`.
example : (value u8x4 false (0 : BitVec 32) 0x01010101, value u32 false (0 : BitVec 32) 0x01010101)
    = (0xffffffff, 0xfefefeff) := by decide +kernel
-- A borrow stays in its quarter word: `00 01 00 00` less `00 00 01 00`.
example : (value u8x4 false (0x00010000 : BitVec 32) 0x00000100,
    value u32 false (0x00010000 : BitVec 32) 0x00000100)
    = (0x0001ff00, 0x0000ff00) := by decide +kernel
-- Without `.sat` the signed and the unsigned type give the same bits.
example : (value s8x4 false (0x807f00ff : BitVec 32) 0x7f80ff01,
    value u8x4 false (0x807f00ff : BitVec 32) 0x7f80ff01)
    = (0x01ff01fe, 0x01ff01fe) := by decide +kernel
-- With `.sat` each quarter word is limited as the type reads it. The quarter words, from
-- the highest: `80 - 7f`, `7f - 80`, `00 - ff`, `ff - 01`. Unsigned: 1, 0 (below), 0
-- (below), `fe`. Signed: -128 - 127 is below, 127 - (-128) is above, 0 - (-1) is 1,
-- -1 - 1 is -2.
example : (value u8x4 true (0x807f00ff : BitVec 32) 0x7f80ff01,
    value s8x4 true (0x807f00ff : BitVec 32) 0x7f80ff01,
    value u8x4 false (0x807f00ff : BitVec 32) 0x7f80ff01)
    = (0x010000fe, 0x807f01fe, 0x01ff01fe) := by decide +kernel

/-! ### Availability

"`sub.u8x4`, `sub.s8x4` introduced in PTX ISA version 9.2", and they "are supported on
following family-specific architectures: `sm_107f` or higher in the same family, `sm_120f`
or higher in the same family". The rest of the instruction is "introduced in PTX ISA
version 1.0" and "supported on all target architectures". Here with the feature table of
the instruction set (`PTXLean/Instructions/Features.lean`). An architecture-specific target
has the features of its family (`TargetRule.family`), as `ptxas` has it
(`scripts/probes/sub.py`: PTX 9.1 and 9.2, for the targets `sm_100f`, `sm_110f`, `sm_120`,
`sm_120f`, `sm_120a`, `sm_121`, `sm_121f` and `sm_121a`). The family of `sm_107f` is from
the spec only: this `ptxas` does not know the target, which is one from PTX 9.4. -/

/-- A kernel with one `sub` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg s32 "%s",
        ins "sub" mods (if mods.contains "s32" then [r "%s", r "%s", r "%s"]
                        else [r "%x", r "%x", r "%x"]), ret]] version
      with target := { arch } }).toOption.isSome

-- The feature table has the two features.
example : ([u8x4, s8x4].all fun t =>
    (PTX.Instructions.table (PTX.Instructions.Sub.packedFeature t)).isSome) = true := by
  decide +kernel
example : (PTX.Instructions.Sub.packedFeature u8x4, PTX.Instructions.Sub.packedFeature s8x4)
    = (⟨"sub.u8x4"⟩, ⟨"sub.s8x4"⟩) := by decide +kernel
-- The forms that name them: the packed ones, with `.sat` or without.
open PTX.Instructions in
example : (Sub.features ⟨u8x4, false, .bucket, .bucket, .bucket⟩,
    Sub.features ⟨s8x4, true, .bucket, .bucket, .bucket⟩,
    Sub.features ⟨s32, true, .bucket, .bucket, .bucket⟩)
    = ([⟨".u8x4"⟩, ⟨"sub.u8x4"⟩], [⟨".s8x4"⟩, ⟨"sub.s8x4"⟩], [⟨".s32"⟩]) := by decide +kernel
-- PTX 9.2: `sm_120f`, `sm_120a`, `sm_121f` and `sm_121a`.
example : ([⟨120, .f⟩, ⟨120, .a⟩, ⟨121, .f⟩, ⟨121, .a⟩].map fun a =>
      (validOn ⟨9, 2⟩ a ["u8x4"], validOn ⟨9, 2⟩ a ["sat", "s8x4"]))
    = [(true, true), (true, true), (true, true), (true, true)] := by decide +kernel
-- Not `sm_120` and `sm_121`, and not the other families.
example : ([⟨120, .base⟩, ⟨121, .base⟩, ⟨100, .f⟩, ⟨103, .f⟩, ⟨110, .f⟩, ⟨110, .a⟩].map fun a =>
      (validOn ⟨9, 2⟩ a ["u8x4"], validOn ⟨9, 2⟩ a ["sat", "s8x4"]))
    = List.replicate 6 (false, false) := by decide +kernel
-- Not before PTX 9.2.
example : ([⟨120, .f⟩, ⟨120, .a⟩, ⟨121, .f⟩].map fun a =>
      (validOn ⟨9, 1⟩ a ["u8x4"], validOn ⟨9, 0⟩ a ["sat", "s8x4"]))
    = List.replicate 3 (false, false) := by decide +kernel
-- `sm_107f` (a target from PTX 9.4) and `sm_107a`, and not `sm_107`.
example : (validOn ⟨9, 4⟩ ⟨107, .f⟩ ["u8x4"], validOn ⟨9, 5⟩ ⟨107, .a⟩ ["sat", "s8x4"],
    validOn ⟨9, 5⟩ ⟨107, .base⟩ ["u8x4"], validOn ⟨9, 5⟩ ⟨120, .f⟩ ["s8x4"])
    = (true, true, false, true) := by decide +kernel
-- The scalar forms need no such target and no such version.
example : (validOn ⟨9, 2⟩ ⟨120, .base⟩ ["sat", "s32"], validOn ⟨9, 1⟩ ⟨100, .f⟩ ["s32"],
    validOn ⟨7, 0⟩ ⟨80, .base⟩ ["sat", "s32"], validOn ⟨7, 0⟩ ⟨80, .base⟩ ["s32"])
    = (true, true, true, true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.s32 %a, -2147483648
1  mov.u32 %b, 5
2  sub.u32 %c, %b, 7               // 5 - 7, cut to 32 bits
3  sub.sat.s32 %d, %a, 1           // -2^31 - 1, limited
4  sub.s32 %e, %a, 1               // the same, not limited
5  sub.sat.s32 %f, 5, -2147483648  // two constants: 5 + 2^31, limited
6  mov.b32 %x, 0x807f00ff
7  mov.b32 %y, 0x7f80ff01
8  sub.sat.s8x4 %z, %x, %y
9  sub.u8x4 %x, %x, %y             // the destination is a source
10 setp.eq.u32 %q, %b, 0           // false
11 @%q sub.u32 %b, %b, 1           // not executed
```

The module has the target `sm_120f`, for the packed forms. -/

def regs : List Stmt :=
  [reg s32 "%a", reg u32 "%b", reg u32 "%c", reg s32 "%d", reg s32 "%e", reg s32 "%f",
   reg b32 "%x", reg b32 "%y", reg b32 "%z", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 2147483648], ins "mov" ["u32"] [r "%b", n 5],
   ins "sub" ["u32"] [r "%c", r "%b", n 7],
   ins "sub" ["sat", "s32"] [r "%d", r "%a", n 1],
   ins "sub" ["s32"] [r "%e", r "%a", n 1],
   ins "sub" ["sat", "s32"] [r "%f", n 5, neg 2147483648],
   ins "mov" ["b32"] [r "%x", n 0x807f00ff], ins "mov" ["b32"] [r "%y", n 0x7f80ff01],
   ins "sub" ["sat", "s8x4"] [r "%z", r "%x", r "%y"],
   ins "sub" ["u8x4"] [r "%x", r "%x", r "%y"],
   ins "setp" ["eq", "u32"] [r "%q", r "%b", n 0],
   ins "sub" ["u32"] [r "%b", r "%b", n 1] (gd "%q")]

def kernelModule : Module :=
  { modOf [kernel (regs ++ body ++ [ret])] with target := { arch := ⟨120, .f⟩ } }

/-- The registers 0 to 8 (`%a` to `%z`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 9).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨if k == 0 || (3 ≤ k && k ≤ 5) then s32 else if k ≤ 2 then u32 else b32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0x80000000, some 5, some 0xfffffffe, some 0x80000000,
    some 0x7fffffff, some 0x7fffffff, some 0x01ff01fe, some 0x7f80ff01, some 0x807f01fe] := by
  decide +kernel
-- The same module for `sm_120`, which has no packed `sub`, is not valid.
example : (PTX.Instructions.checkModule
    { kernelModule with target := { arch := ⟨120, .base⟩ } }).toOption.isSome = false := by
  decide +kernel

end PTX.Tests.Instructions.Sub
