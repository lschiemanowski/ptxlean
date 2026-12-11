module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `sub`

What the decoder of `PTXLean/Instructions/SubFloat.lean` says, with one example for each
probe on floating-point `sub` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probe `sub-f32` has its example
in `Tests/Instructions/Sub.lean`); which instruction a `sub` is; what `sub` computes; a
kernel in which the oracle chooses a NaN; and multiply-subtract fusion under the choices
of the assembler.
-/

namespace PTX.Tests.Instructions.SubFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- subf-modifier-order: STRICTER: the rounding modifier after the type; the syntax has the
-- modifiers before it, in the order `.rnd`, `.ftz`, `.sat`. Review round 1, finding 1.
example : verdict (ins "sub" ["f32", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f64
example : verdict (ins "sub" ["rm", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- subf-f64-sat
example : verdict (ins "sub" ["rn", "sat", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- subf-f64-rounded-ftz
example : verdict (ins "sub" ["rn", "ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- subf-bits-register
example : verdict (ins "sub" ["rn", "f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subf-bits-and-float
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- subf-integer-register
example : verdict (ins "sub" ["rn", "f32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- subf-double-register
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- subf-constant
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- subf-decimal-constant
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", dec (3/2)])
    = .accepted := by decide +kernel
-- subf-double-constant
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000))])
    = .accepted := by decide +kernel
-- subf-integer-constant
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", n 1])
    = .invalid := by decide +kernel
-- subf-constants
example : verdict (ins "sub" ["rn", "f32"] [r "%f", dec (3/2), dec (5/2)])
    = .accepted := by decide +kernel
-- subf-single-constant-f64: STRICTER: a single-precision constant where a double is expected
example : verdict (ins "sub" ["rn", "f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- subf-component-source
example : verdict (ins "sub" ["rn", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- subf-component-destination
example : verdict (ins "sub" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- subf-special-register
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- subf-bucket
example : verdict (ins "sub" ["rn", "f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-rounding-twice
example : verdict (ins "sub" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-ftz-twice
example : verdict (ins "sub" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "sub" ["rn", "sat", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-cc
example : verdict (ins "sub" ["rn", "cc", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-unrounded-ftz: without a rounding modifier
example : verdict (ins "sub" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- subf-unrounded-f64: without a rounding modifier
example : verdict (ins "sub" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- subf-guard
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- subf-two-operands
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-predicate
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- subf-component-destination-second
example : verdict (ins "sub" ["rz", "ftz", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- subf-v4-component-destination
example : verdict (ins "sub" ["rp", "f32"] [sel "%vf" 3, sel "%vf" 2, r "%f"])
    = .accepted := by decide +kernel
-- subf-f64-component-destination
example : verdict (ins "sub" ["rm", "f64"] [sel "%vd" 1, r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- subf-component-destination-guard: DEVICE: under a guard that does not hold the device
-- writes the first component into the second (D1)
example : verdict (ins "sub" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- subf-component-destination-guard-first: DEVICE: refused with the others (D1)
example : verdict (ins "sub" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- subf-f64-component-guard: DEVICE (D1)
example : verdict (ins "sub" ["f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- subf-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "sub" ["rn", "sat", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- subf-sat-component-unrounded: DEVICE (D2)
example : verdict (ins "sub" ["ftz", "sat", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- subf-sat-component-source
example : verdict (ins "sub" ["rn", "sat", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- subf-f32x2-rz
example : verdict (ins "sub" ["rz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- subf-f32x2-rm-ftz
example : verdict (ins "sub" ["rm", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- subf-f32x2-rp
example : verdict (ins "sub" ["rp", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- subf-f32x2-modifier-order: STRICTER (review round 1, finding 1)
example : verdict (ins "sub" ["f32x2", "rn"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-sat-after-type: STRICTER
example : verdict (ins "sub" ["rn", "f32", "sat"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f64-rounding-after-type: STRICTER
example : verdict (ins "sub" ["f64", "rz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- subf-ftz-before-rounding: STRICTER: the rounding modifier after `.ftz`
example : verdict (ins "sub" ["ftz", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-sat-before-rounding: STRICTER: the rounding modifier after `.sat`
example : verdict (ins "sub" ["sat", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f32x2-ftz-before-rounding: STRICTER
example : verdict (ins "sub" ["ftz", "rm", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-sat-before-ftz: STRICTER: `.ftz` after `.sat`
example : verdict (ins "sub" ["rn", "sat", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f64-ftz-after-type
example : verdict (ins "sub" ["rn", "f64", "ftz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- subf-reversed: STRICTER: the order of the syntax reversed (review round 2)
example : verdict (ins "sub" ["f32", "sat", "ftz", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f32x2-reversed: STRICTER
example : verdict (ins "sub" ["f32x2", "ftz", "rz"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-f32x2-guard
example : verdict (ins "sub" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"] (gd "%p"))
    = .accepted := by decide +kernel
-- subf-f32x2-component-guard: DEVICE (D1)
example : verdict (ins "sub" ["rn", "f32x2"] [sel "%vd" 1, r "%bd", r "%bd"] (gd "%p"))
    = .undefined := by decide +kernel
-- subf-f32x2-u64-register
example : verdict (ins "sub" ["rn", "f32x2"] [r "%bd", r "%bd", r "%d"])
    = .invalid := by decide +kernel
-- subf-f32x2-f32-register
example : verdict (ins "sub" ["rn", "f32x2"] [r "%bd", r "%f", r "%bd"])
    = .invalid := by decide +kernel
-- subf-f32x2-double-constant
example : verdict (ins "sub" ["rn", "f32x2"] [r "%bd", r "%bd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- subf-f32x2-rounding-twice
example : verdict (ins "sub" ["rn", "rz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-f32x2-ftz-twice
example : verdict (ins "sub" ["rn", "ftz", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-f32x2-cc
example : verdict (ins "sub" ["rn", "cc", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-f32x2-bucket
example : verdict (ins "sub" ["rn", "f32x2"] [.atom .bucket, r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-f32x2-two-operands
example : verdict (ins "sub" ["rn", "f32x2"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-single-constant-f64-unrounded: STRICTER: a single-precision constant where a double
-- is expected
example : verdict (ins "sub" ["f64"] [r "%fd", .atom (.imm (.f32Bits 0x3f800000)), r "%fd"])
    = .invalid := by decide +kernel
-- subf-f64-double-constant
example : verdict (ins "sub" ["rz", "f64"] [r "%fd", r "%fd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .accepted := by decide +kernel
-- subf-f64-decimal-constant
example : verdict (ins "sub" ["f64"] [r "%fd", dec (3/2), r "%fd"])
    = .accepted := by decide +kernel
-- subf-f64-bits-register
example : verdict (ins "sub" ["rn", "f64"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- subf-function: STRICTER: the name of a device function as a source; the spec has it in
-- `call` and `mov` (6.4.4)
example : verdict (ins "sub" ["rn", "f32"] [r "%f", r "%f", r "inc"])
    = .invalid := by decide +kernel
-- subf-kernel: STRICTER: the name of the kernel
example : verdict (ins "sub" ["f64"] [r "%fd", r "k", r "%fd"])
    = .invalid := by decide +kernel
-- subf-f32x2-function: STRICTER
example : verdict (ins "sub" ["rn", "f32x2"] [r "%bd", r "%bd", r "inc"])
    = .invalid := by decide +kernel
-- subf-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "sub" ["rn", "pred", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f32x2-pred-modifier: STRICTER
example : verdict (ins "sub" ["f32x2", "pred"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel

-- subf-f32-f64: two types of the section
example : verdict (ins "sub" ["f32", "f64"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-f32x2-f32
example : verdict (ins "sub" ["f32x2", "f32"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- subf-satfinite
example : verdict (ins "sub" ["rn", "satfinite", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- subf-example: `sub.f32 c,a,b;` of the section, with a bit-size register
example : verdict (ins "sub" ["f32"] [r "%f", r "%f", r "%br"])
    = .accepted := by decide +kernel
-- subf-example-ftz: `sub.rn.ftz.f32 f1,f2,f3;` of the section
example : verdict (ins "sub" ["rn", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- subf-same-register
example : verdict (ins "sub" ["rm", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel

/-! ### Which instruction a `sub` is

A `sub` whose floating-point types are all of this section is this file's: `.f32x2` alone
is `Pair`, the rest `Form`, whose decoder says which are not PTX. One with a half-precision
type or a type of the alternate formats is another instruction (9.7.4.2, 9.7.5.2, 9.7.6.2),
which no file defines; one without a floating-point type is integer `sub` or `sub.cc`. -/

open PTX.Instructions in
example : ([["f32"], ["rn", "ftz", "sat", "f32"], ["f64"], ["f32x2"], ["rz", "ftz", "f32x2"],
      ["f32", "s32"], ["f32", "f64"], ["f32x2", "f32"], ["pred", "f32"], ["cc", "f32"],
      ["u32"], ["cc", "u32"], ["f16"], ["bf16x2"], ["rn", "f32", "f16"], ["f32", "bf16"],
      ["e4m3x4", "e2m1x4"]].map fun mods =>
        (SubFloat.claims { opcode := "sub", mods }, SubFloat.claimsPair { opcode := "sub", mods }))
    = [(true, false), (true, false), (true, false), (false, true), (false, true),
       (true, false), (true, false), (true, false), (true, false), (true, false),
       (false, false), (false, false), (false, false), (false, false), (false, false),
       (false, false), (false, false)] := by decide +kernel

-- Integer `sub` and `sub.cc` decode as before.
example : (verdict (ins "sub" ["u32"] [r "%r", r "%r", r "%r2"]),
    verdict (ins "sub" ["sat", "s32"] [r "%s", r "%s", n 1]),
    verdict (ins "sub" ["cc", "u32"] [r "%r", r "%r", r "%r2"]),
    verdict (ins "sub" ["rn", "u32"] [r "%r", r "%r", r "%r2"]),
    verdict (ins "sub" ["cc", "f32"] [r "%f", r "%f", r "%f"]))
    = (.accepted, .accepted, .accepted, .invalid, .invalid) := by decide +kernel
-- Half-precision `sub` is another instruction (9.7.4.2, `Instructions/SubHalf.lean`), which
-- accepts the first and the last; mixed-precision `sub` another (9.7.5.2,
-- `Instructions/SubMixed.lean`), which accepts the second and the third; alternate-format
-- `sub` is not defined yet.
example : (verdict (ins "sub" ["f16"] [r "%fh", r "%fh", r "%fh"]),
    verdict (ins "sub" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%f"]),
    verdict (ins "sub" ["rn", "f32", "bf16"] [r "%f", r "%bh", r "%f"]),
    verdict (ins "sub" ["rn", "bf16x2"] [r "%br", r "%br", r "%br"]))
    = (.accepted, .accepted, .accepted, .accepted) := by decide +kernel

/-! ### Rounding toward an infinity is a feature for single precision

"`.rm`, `.rp`: for `sub.f64`, requires `sm_13` or higher; for `sub.f32`, requires `sm_20`
or higher" (9.7.3.4). `sub.rm.f32` and `sub.rp.f32` name a feature for it. In the table
here it needs `sm_80`, to have two targets that are in scope. -/

def tableSub : FeatureTable := fun f =>
  if f == PTX.Instructions.SubFloat.directedFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else table f

def subOn (sm : Nat) (rnd : String) : Bool :=
  (check tableSub PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "sub" [rnd, "f32"] [r "%f", r "%f", r "%f"], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (subOn 75 "rm", subOn 75 "rp", subOn 80 "rm", subOn 80 "rp") = (false, false, true, true) := by
  decide +kernel
example : (subOn 75 "rn", subOn 75 "rz") = (true, true) := by decide +kernel

/-! ### `sub.f32x2`: from PTX 8.6, on `sm_100` and higher

"`sub.f32x2` introduced in PTX ISA version 8.6", "requires `sm_100` or higher". The feature
`sub.f32x2` (`SubFloat.pairFeature`); `ptxas` names it so (`scripts/probes/gating.py`,
`sub-f32x2`). -/

def pairOn (major minor sm : Nat) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg b64 "%bd", ins "sub" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"], ret]]
      ⟨major, minor⟩ sm)).toOption.isSome

example : (pairOn 8 5 100, pairOn 8 6 90, pairOn 8 6 100, pairOn 8 8 120, pairOn 9 2 120)
    = (false, false, true, true, true) := by decide +kernel

/-! ### What `sub` computes

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. The
expected values are those of the reference of `scripts/probes/sub-float.py`, which the
device agrees with. -/

open PTX.Instructions in
/-- The encoding of a single-precision `sub` of two encodings; `none` for a NaN. -/
def single (rnd : RoundingMode) (ftz sat : Bool) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match SubFloat.valueOf fmt rnd ftz sat (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for double precision. -/
def double (rnd : RoundingMode) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match SubFloat.valueOf fmt rnd false false (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

-- `x - x` is `+0`, and `-0` when rounding toward minus infinity.
example : [single .rn false false 0x3f800000 0x3f800000, single .rz false false 0x3f800000 0x3f800000,
    single .rm false false 0x3f800000 0x3f800000, single .rp false false 0x3f800000 0x3f800000,
    single .rm false false 0x7f7fffff 0x7f7fffff]
  = [some 0x00000000, some 0x00000000, some 0x80000000, some 0x00000000, some 0x80000000] := by
  decide +kernel

-- Zeros: `(+0) - (-0)` is `+0` and `(-0) - (+0)` is `-0` in every mode; `(+0) - (+0)` and
--   `(-0) - (-0)` are `+0`, and `-0` toward minus infinity.
example : [single .rn false false 0x00000000 0x00000000, single .rm false false 0x00000000 0x00000000,
    single .rn false false 0x00000000 0x80000000, single .rm false false 0x00000000 0x80000000,
    single .rn false false 0x80000000 0x00000000, single .rp false false 0x80000000 0x00000000,
    single .rn false false 0x80000000 0x80000000, single .rm false false 0x80000000 0x80000000]
  = [some 0x00000000, some 0x80000000, some 0x00000000, some 0x00000000, some 0x80000000,
     some 0x80000000, some 0x00000000, some 0x80000000] := by decide +kernel

-- Nearly equal numbers of one sign: the difference is exact, also a subnormal one.
example : [single .rn false false 0x3f800001 0x3f800000, single .rz false false 0x3f800001 0x3f800000,
    single .rm false false 0x40000000 0x3fffffff, single .rp false false 0x00800001 0x00800000,
    single .rn false false 0xbf800000 0xbf800001]
  = [some 0x34000000, some 0x34000000, some 0x34000000, some 0x00000001, some 0x34000000] := by
  decide +kernel

-- `1 - (-2^-24)` is the tie of `1 + 2^-24`: 1 to nearest, the next number upward;
--   `1 - 2^-24` is a number; `1 - 2^-25` a tie between it and 1.
example : [single .rn false false 0x3f800000 0xb3800000, single .rp false false 0x3f800000 0xb3800000,
    single .rz false false 0x3f800000 0x33800000, single .rn false false 0x3f800000 0x33000000,
    single .rm false false 0x3f800000 0x33000000]
  = [some 0x3f800000, some 0x3f800001, some 0x3f7fffff, some 0x3f800000, some 0x3f7fffff] := by
  decide +kernel

-- Infinities of one sign give a NaN, of opposite signs the first; a number minus an
--   infinity is the other infinity; a NaN on either side gives a NaN; the largest number
--   minus its negation is beyond the format.
example : [single .rn false false 0x7f800000 0x7f800000, single .rn false false 0xff800000 0xff800000,
    single .rn false false 0x7f800000 0xff800000, single .rn false false 0x3f800000 0x7f800000,
    single .rn false false 0x7fc00001 0x3f800000, single .rn false false 0x3f800000 0xffc00001,
    single .rn false false 0x7f7fffff 0xff7fffff, single .rz false false 0x7f7fffff 0xff7fffff]
  = [none, none, some 0x7f800000, some 0xff800000, none, none, some 0x7f800000, some 0x7f7fffff] := by
  decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, and a result below the smallest normal
--   number is zero.
example : [single .rn false false 0x00800001 0x00800000, single .rn true false 0x00800001 0x00800000,
    single .rm false false 0x3f800000 0x00000001, single .rm true false 0x3f800000 0x00000001,
    single .rn true false 0x00800000 0x00000001, single .rn false false 0x00800000 0x00000001,
    single .rn true false 0x01000000 0x00800001, single .rn true false 0x00000001 0x00000001]
  = [some 0x00000001, some 0x00000000, some 0x3f7fffff, some 0x3f800000, some 0x00800000,
     some 0x007fffff, some 0x00000000, some 0x00000000] := by decide +kernel

-- `.sat`: the range from 0 to 1, and `+0` for a NaN, for `-0` and for everything negative.
example : [single .rn false true 0x3fc00000 0x3f000000, single .rn false true 0x3e800000 0x3f000000,
    single .rn false true 0x80000000 0x00000000, single .rn false true 0x7f800000 0x7f800000,
    single .rn false true 0x3f400000 0x3e800000, single .rn false true 0x40000000 0xbf800000,
    single .rm false true 0x3f800000 0x3f800000]
  = [some 0x3f800000, some 0x00000000, some 0x00000000, some 0x00000000, some 0x3f000000,
     some 0x3f800000, some 0x00000000] := by decide +kernel

-- Double precision: `1 - 2^-54` is the tie between 1 and the number below it, in the four
--   modes; `x - x`; infinity minus infinity; a subnormal difference; a NaN operand; the
--   negative largest number minus the largest, toward plus infinity; `(-0) - (+0)`.
example : [double .rn 0x3ff0000000000000 0x3c90000000000000,
    double .rz 0x3ff0000000000000 0x3c90000000000000, double .rm 0x3ff0000000000000 0x3c90000000000000,
    double .rp 0x3ff0000000000000 0x3c90000000000000, double .rm 0x3ff0000000000000 0x3ff0000000000000,
    double .rn 0x3ff0000000000000 0x3ff0000000000000, double .rn 0x7ff0000000000000 0x7ff0000000000000,
    double .rn 0x0010000000000001 0x0010000000000000, double .rn 0x7ff8000000012345 0x3ff0000000000000,
    double .rp 0xffefffffffffffff 0x7fefffffffffffff, double .rm 0x8000000000000000 0x0000000000000000]
  = [some 0x3ff0000000000000, some 0x3fefffffffffffff, some 0x3fefffffffffffff,
     some 0x3ff0000000000000, some 0x8000000000000000, some 0x0000000000000000, none,
     some 0x0000000000000001, none, some 0xffefffffffffffff, some 0x8000000000000000] := by
  decide +kernel

open PTX.Instructions in
/-- `x - (-y)` and `x + y` have the same value: `sub` of `x` and the encoding of `y` with its
sign flipped, against `add` of `x` and `y`, for the encodings `xs` in each pair, in each
mode, with and without `.ftz` and `.sat`. -/
def negatedAgrees (xs : List Nat) : Bool :=
  let fmt := FloatFormat.binary32
  xs.all fun a => xs.all fun b => [RoundingMode.rn, .rz, .rm, .rp].all fun m =>
    [false, true].all fun ftz => [false, true].all fun sat =>
      SubFloat.valueOf fmt m ftz sat (fmt.decodeNat a) (fmt.decodeNat (b ^^^ 0x80000000)) ==
        AddFloat.valueOf fmt m ftz sat (fmt.decodeNat a) (fmt.decodeNat b)

example : negatedAgrees [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x33800000, 0x00000001,
    0x80800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000] = true := by decide +kernel

open PTX.Instructions in
/-- The encodings of a `sub.f32x2` of two operands, element 0 first; `none` for a NaN. -/
def pair (rnd : RoundingMode) (ftz : Bool) (a b : Nat) : List (Option Nat) :=
  (SubFloat.pairValues ⟨rnd, true, ftz, .bucket, .bucket, .bucket⟩ (BitVec.ofNat 64 a)
    (BitVec.ofNat 64 b)).map fun
    | .nan => none
    | v    => FloatFormat.binary32.encode? v

-- Each element is the single-precision difference of its elements, element 0 in the low 32
--   bits: `1 - 1` and `(1 + 2^-23) - 1`; `x - x` toward minus infinity in both; a NaN in
--   one element (infinity minus infinity) and `1 - (-1)` in the other; `.ftz`; a tie
--   upward in both.
example : [pair .rn false 0x3f8000013f800000 0x3f8000003f800000,
    pair .rm false 0x3f8000003f800000 0x3f8000003f800000,
    pair .rn false 0x3f8000007f800000 0xbf8000007f800000,
    pair .rn true 0x0080000100800001 0x0080000000800000,
    pair .rp false 0x3f8000003f800000 0xb3800000b3800000]
  = [[some 0x00000000, some 0x34000000], [some 0x80000000, some 0x80000000],
     [none, some 0x40000000], [some 0x00000000, some 0x00000000],
     [some 0x3f800001, some 0x3f800001]] := by decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.f32 %a, 0f7f800000        // infinity
1  mov.f32 %b, 0fbf800000        // -1
2  mov.f32 %c, 0f3f800000
3  sub.rn.f32 %d, %a, %a         // infinity minus infinity: a NaN
4  sub.rn.f32 %e, %c, %b         // 1 - (-1)
5  sub.rn.sat.f32 %d, %a, %a     // with `.sat` the NaN is +0, and nothing is asked
``` -/

def kernelNaN : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x7f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0xbf800000)],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "sub" ["rn", "f32"] [r "%d", r "%a", r "%a"],
   ins "sub" ["rn", "f32"] [r "%e", r "%c", r "%b"],
   ins "sub" ["rn", "sat", "f32"] [r "%d", r "%a", r "%a"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the three `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 3 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨3, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's NaN is the result: the device's, `0x7fffffff`, or another.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc00123] 1 = some (.inr (some 0xffc00123, none, [])) := by decide +kernel
-- The second `sub` has a number as result and asks nothing: the answer stays. So does the
-- third, which clamps the NaN to `+0`.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0x40000000, [5])) := by
  decide +kernel
example : withOracle [0x7fffffff, 5] 3 = some (.inr (some 0x00000000, some 0x40000000, [5])) := by
  decide +kernel

/-! ### A NaN in one element of `sub.f32x2`

The oracle is asked once, for the whole value: an answer in which the element that is a
NaN is some NaN and the other element is the encoding of its difference.

```
0  mov.b64 %a, 0x3f8000007f800000     // 1 and infinity
1  mov.b64 %b, 0xbf8000007f800000     // -1 and infinity
2  sub.rn.f32x2 %d, %a, %b            // a NaN and 2
``` -/

def kernelPair : List Stmt :=
  [reg b64 "%a", reg b64 "%b", reg b64 "%d",
   ins "mov" ["b64"] [r "%a", n 0x3f8000007f800000],
   ins "mov" ["b64"] [r "%b", n 0xbf8000007f800000],
   ins "sub" ["rn", "f32x2"] [r "%d", r "%a", r "%b"], ret]

/-- After the two `mov`s and the `sub` with these answers of the oracle: the register `%d`
and the answers that are left; or why a step stopped. -/
def pairWithOracle (answers : List Nat) :
    Option (Stop ⊕ (Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelPair])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 2 ⟨M, []⟩).bind fun s => steps m 1 { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨2, ⟨b64, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, s.oracle)

-- The device's answer, `0x7fffffff` in the NaN element, and another NaN there.
example : pairWithOracle [0x400000007fffffff, 7]
    = some (.inr (some 0x400000007fffffff, [7])) := by decide +kernel
example : pairWithOracle [0x40000000ffc00001] = some (.inr (some 0x40000000ffc00001, [])) := by
  decide +kernel
-- What the oracle may answer is what `fitsValues` admits: the element that is a NaN is some
-- NaN, and the other one is the difference, 2. An answer with 0 there, or with a number for
-- the NaN, is not admitted.
open PTX.Instructions in
example : [0x400000007fffffff, 0x40000000ffc00001, 0x000000007fffffff, 0x4000000000000000,
      0x400000007f800000].map (fun x =>
      fitsValues .f32x2 .binary32
        (SubFloat.pairValues ⟨.rn, true, false, .bucket, .bucket, .bucket⟩
          (BitVec.ofNat 64 0x3f8000007f800000) (BitVec.ofNat 64 0xbf8000007f800000))
        (BitVec.ofNat 64 x))
    = [true, true, false, false, false] := by decide +kernel
-- Without an answer there is no step.
example : pairWithOracle [] = some (.inl .noAnswer) := by decide +kernel

/-! ### Multiply-subtract fusion

As in `Tests/Instructions/Mul.lean`: a kernel with a `.local` variable `loc` and the
registers `%a`, `%b`, `%c`, `%t`, `%u`, `%d` (`.f32`) and `%x` (`.b32`). `run body n site k`
gives `%d` after `n` steps when the assembler's choice at position `site` is `k`: 0 for no
fusion, 1 to fuse with the product in the first source of the `sub`, 2 with the one in
the second.

`a = b = 1 + 2^-12` and `c = 1 + 2^-11`. The exact product is `1 + 2^-11 + 2^-24`, which
rounds to `1 + 2^-11`. So `a * b - c` is 0 if the product is rounded first and `2^-24`
(`0x33800000`) if the two are fused, and `c - a * b` is 0 or `-2^-24` (`0xb3800000`).
Those are the values the device gives (`scripts/probes/fusion.py`, `sub d,t,-c` and
`sub d,-c,t`): the fused ones with the optimizer of `ptxas` on, the others with `ptxas -O0`
or `--fmad false`. The model is of a module assembled with `-O0`, where the choice is 0 at
every instruction; the other choices say what the spec allows an assembler to do. -/

def launchWith (choices : List ((Nat × Nat) × List Nat)) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none]], funcs := [0x80000000] },
    params := [none], choices }

/-- `%d` after `n` steps, or why a step stopped. -/
def run (body : List Stmt) (n site choice : Nat) : Option (Stop ⊕ Option Nat) :=
  let prog := [.decl (var .local f32 "loc"), reg f32 "%a", reg f32 "%b", reg f32 "%c",
    reg f32 "%t", reg f32 "%u", reg f32 "%d", reg b32 "%x"] ++ body ++ [ret]
  ((link PTX.Instructions.decoder (modOf [kernel prog])).toOption.bind fun m =>
    (Machine.init m (launchWith [((0, site), [choice])])
      { shared := [[]], frames := [[[some (Region.zeros 0 4)]]] }).map (m, ·)).map
    fun (m, M) =>
      match steps m n ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    =>
        .inr ((s.machine.thread? ⟨0, 0⟩).bind fun t =>
          (t.readReg ⟨5, ⟨f32, 1⟩⟩).map BitVec.toNat)

/-- `%d` under each of the three choices. -/
def under (body : List Stmt) (n site : Nat) : List (Option (Stop ⊕ Option Nat)) :=
  [0, 1, 2].map (run body n site)

def bits (v : Nat) : Option (Stop ⊕ Option Nat) := some (.inr (some v))

def set (name : String) (v : BitVec 32) : Stmt := ins "mov" ["f32"] [r name, .const (.f32Bits v)]
def abc : List Stmt := [set "%a" 0x3f800800, set "%b" 0x3f800800, set "%c" 0x3f801000]
def i3 (o : String) (ms : List String) (x y z : String) : Stmt := ins o ms [r x, r y, r z]

-- `mul.f32 %t, %a, %b; sub.f32 %d, %t, %c`: the product as the minuend, fused where the
--   assembler chose the first source.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0x33800000, bits 0] := by decide +kernel

-- The product as the subtrahend: the other choice fuses, and the difference is negative.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%c" "%t"]) 5 4
    = [bits 0, bits 0, bits 0xb3800000] := by decide +kernel

-- A rounding modifier on the `sub`: nothing is fused, whatever the choice.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["rn", "f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["rn", "f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%c" "%t"]) 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- `x - x` of a register that holds no product is `+0` under every choice.
example : under [set "%a" 0x3f800800, i3 "sub" ["f32"] "%d" "%a" "%a"] 2 1
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- The sign of a zero difference, fused or not, is that of IEEE 754: with `a = -0` and
--   `b = 1` the exact product is `-0`; `(-0) - (+0)` is `-0`, `(+0) - (-0)` is `+0`,
--   `(-0) - (-0)` is `+0`.
example : under [set "%a" 0x80000000, set "%b" 0x3f800000, set "%c" 0x00000000,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%t" "%c"] 5 4
    = [bits 0x80000000, bits 0x80000000, bits 0x80000000] := by decide +kernel
example : under [set "%a" 0x80000000, set "%b" 0x3f800000, set "%c" 0x00000000,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%c" "%t"] 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel
example : under [set "%a" 0x80000000, set "%b" 0x3f800000, set "%c" 0x80000000,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%t" "%c"] 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel
-- An exact product equal to the other operand: `+0` to nearest under every choice.
example : under [set "%a" 0x3f800000, set "%b" 0x3f800000, set "%c" 0x3f800000,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%t" "%c"] 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- `.ftz` on both: `a = 2^-126`, `b = 1/2`, `c = -2^-126`. The exact product `2^-127` is
--   below the smallest normal number, and `mul.ftz` gives zero. Fused, the product is used
--   as it is: `1.5 * 2^-126`. Not fused, `0 - c` is `2^-126`.
example : under [set "%a" 0x00800000, set "%b" 0x3f000000, set "%c" 0x80800000,
    i3 "mul" ["ftz", "f32"] "%t" "%a" "%b", i3 "sub" ["ftz", "f32"] "%d" "%t" "%c"] 5 4
    = [bits 0x00800000, bits 0x00c00000, bits 0x00800000] := by decide +kernel

-- `.ftz` on one of the two only: not fused.
example : under (abc ++ [i3 "mul" ["ftz", "f32"] "%t" "%a" "%b", i3 "sub" ["f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- Two products: one multiply-subtract uses one of them. `%u = c * b` and `%t = a * b`; the
--   first choice gives `a * b - round(c * b)`, the second `round(a * b) - c * b`.
example : under [set "%a" 0x3f800800, set "%b" 0x3f800800, set "%c" 0x3f800800,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "mul" ["f32"] "%u" "%c" "%b",
    i3 "sub" ["f32"] "%d" "%t" "%u"] 6 5 = [bits 0, bits 0x33800000, bits 0xb3800000] := by
  decide +kernel

end PTX.Tests.Instructions.SubFloat
