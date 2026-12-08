module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `sqrt`

What the decoder of `PTXLean/Instructions/Sqrt.lean` says, with one example for each probe
on `sqrt` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; what the rounded forms compute and which results the approximate form allows;
and a kernel in which the oracle chooses the approximate result. The model is compared
with an RTX 5090 in `Tests/Instructions/SqrtVectors.lean`.
-/

namespace PTX.Tests.Instructions.Sqrt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- sqrt-approx
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- sqrt-approx-ftz
example : verdict (ins "sqrt" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- sqrt-rn
example : verdict (ins "sqrt" ["rn", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- sqrt-rz
example : verdict (ins "sqrt" ["rz", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- sqrt-rm
example : verdict (ins "sqrt" ["rm", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- sqrt-rp
example : verdict (ins "sqrt" ["rp", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- sqrt-rn-ftz
example : verdict (ins "sqrt" ["rn", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- sqrt-rp-ftz
example : verdict (ins "sqrt" ["rp", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- sqrt-f64
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- sqrt-f64-rz
example : verdict (ins "sqrt" ["rz", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- sqrt-f64-rm
example : verdict (ins "sqrt" ["rm", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- sqrt-f64-rp
example : verdict (ins "sqrt" ["rp", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- sqrt-modifier-order: STRICTER
example : verdict (ins "sqrt" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-type-first: STRICTER
example : verdict (ins "sqrt" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-ftz-after-type: STRICTER
example : verdict (ins "sqrt" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-ftz-before-rounding: STRICTER
example : verdict (ins "sqrt" ["ftz", "rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-rounding-after-type: STRICTER
example : verdict (ins "sqrt" ["f32", "rn"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-reversed: STRICTER
example : verdict (ins "sqrt" ["f32", "ftz", "rz"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-f64-rounding-after-type: STRICTER
example : verdict (ins "sqrt" ["f64", "rp"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- sqrt-f64-ftz
example : verdict (ins "sqrt" ["rn", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- sqrt-approx-f64
example : verdict (ins "sqrt" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- sqrt-approx-ftz-f64
example : verdict (ins "sqrt" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- sqrt-no-mode
example : verdict (ins "sqrt" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-no-mode-f64
example : verdict (ins "sqrt" ["f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- sqrt-no-mode-ftz
example : verdict (ins "sqrt" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-approx-rounded
example : verdict (ins "sqrt" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-approx-twice: STRICTER
example : verdict (ins "sqrt" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-approx-ftz-approx: STRICTER
example : verdict (ins "sqrt" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-ftz-twice
example : verdict (ins "sqrt" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-rn-ftz-twice
example : verdict (ins "sqrt" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-rounding-twice
example : verdict (ins "sqrt" ["rn", "rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-two-roundings
example : verdict (ins "sqrt" ["rn", "rz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-rna
example : verdict (ins "sqrt" ["rna", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-approx-sat
example : verdict (ins "sqrt" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-rn-sat
example : verdict (ins "sqrt" ["rn", "sat", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-full
example : verdict (ins "sqrt" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-relu
example : verdict (ins "sqrt" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-satfinite
example : verdict (ins "sqrt" ["approx", "satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-cc
example : verdict (ins "sqrt" ["rn", "cc", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sqrt-f16
example : verdict (ins "sqrt" ["rn", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- sqrt-approx-f16
example : verdict (ins "sqrt" ["approx", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- sqrt-bf16
example : verdict (ins "sqrt" ["approx", "bf16"] [r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- sqrt-f16x2
example : verdict (ins "sqrt" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- sqrt-f32x2
example : verdict (ins "sqrt" ["rn", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- sqrt-integer-type
example : verdict (ins "sqrt" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- sqrt-bits-type
example : verdict (ins "sqrt" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- sqrt-type-twice
example : verdict (ins "sqrt" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-bits-registers
example : verdict (ins "sqrt" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- sqrt-bits-source
example : verdict (ins "sqrt" ["rn", "f32"] [r "%f", r "%br"]) = .accepted := by decide +kernel
-- sqrt-f64-bits
example : verdict (ins "sqrt" ["rn", "f64"] [r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- sqrt-integer-destination
example : verdict (ins "sqrt" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- sqrt-integer-source
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- sqrt-signed-source
example : verdict (ins "sqrt" ["rn", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- sqrt-double-source
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- sqrt-double-destination
example : verdict (ins "sqrt" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- sqrt-f64-integer-source
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", r "%d"]) = .invalid := by decide +kernel
-- sqrt-f64-single-source
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- sqrt-constant
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- sqrt-hex-constant
example : verdict (ins "sqrt" ["rn", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- sqrt-double-constant
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- sqrt-integer-constant
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- sqrt-single-constant-f64: STRICTER
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", .atom (.imm (.f32Bits 0x40000000))])
    = .invalid := by decide +kernel
-- sqrt-constant-f64
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", dec 2.0]) = .accepted := by decide +kernel
-- sqrt-hex-constant-f64
example : verdict (ins "sqrt" ["rz", "f64"] [r "%fd", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- sqrt-component-source
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- sqrt-component-destination
example : verdict (ins "sqrt" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- sqrt-component-destination-v4
example : verdict (ins "sqrt" ["rn", "f32"] [sel "%vf" 3, r "%f"]) = .accepted := by decide +kernel
-- sqrt-bits-component-destination
example : verdict (ins "sqrt" ["rn", "ftz", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- sqrt-f64-component-destination
example : verdict (ins "sqrt" ["rn", "f64"] [sel "%vd" 1, r "%fd"]) = .accepted := by decide +kernel
-- sqrt-f64-component-source
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", sel "%vd" 0]) = .accepted := by decide +kernel
-- sqrt-f64-directed-component-source
example : verdict (ins "sqrt" ["rm", "f64"] [r "%fd", sel "%vd" 0]) = .invalid := by decide +kernel
-- sqrt-f64-directed-component-destination
example : verdict (ins "sqrt" ["rz", "f64"] [sel "%vd" 1, r "%fd"]) = .invalid := by decide +kernel
-- sqrt-f64-directed-bits-component
example : verdict (ins "sqrt" ["rp", "f64"] [sel "%vd" 0, r "%bd"]) = .invalid := by decide +kernel
-- sqrt-f64-directed-constant
example : verdict (ins "sqrt" ["rm", "f64"] [r "%fd", dec 2.0]) = .accepted := by decide +kernel
-- sqrt-f64-directed-bits
example : verdict (ins "sqrt" ["rp", "f64"] [r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- sqrt-f64-directed-guard
example : verdict (ins "sqrt" ["rz", "f64"] [r "%fd", r "%fd"] (gd "%p"))
    = .accepted := by decide +kernel
-- sqrt-component-destination-guard: DEVICE
example : verdict (ins "sqrt" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- sqrt-component-destination-guard-first: DEVICE
example : verdict (ins "sqrt" ["rn", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- sqrt-f64-component-destination-guard: DEVICE
example : verdict (ins "sqrt" ["rn", "f64"] [sel "%vd" 1, r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- sqrt-vector
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- sqrt-bucket
example : verdict (ins "sqrt" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- sqrt-special-register
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- sqrt-special-bits-register
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- sqrt-one-operand
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- sqrt-three-operands
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-address-operand
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- sqrt-variable
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- sqrt-function: STRICTER
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- sqrt-kernel: STRICTER
example : verdict (ins "sqrt" ["rn", "f64"] [r "%fd", r "k"]) = .invalid := by decide +kernel
-- sqrt-f64-directed-function
example : verdict (ins "sqrt" ["rm", "f64"] [r "%fd", r "inc"]) = .invalid := by decide +kernel
-- sqrt-pred-modifier: STRICTER
example : verdict (ins "sqrt" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sqrt-guard
example : verdict (ins "sqrt" ["rn", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- sqrt-negated-guard
example : verdict (ins "sqrt" ["approx", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

/-! ### What a form needs

`sqrt.approx.f32` is "supported on all target architectures". "`sqrt.rnd.f32` requires
`sm_20` or higher", and so does `sqrt.f64` rounded in another mode than to nearest; each
names a feature. `sqrt.rn.f64` needs what `.f64` needs (`sm_13`). With a table that has the
rule of the spec, the check of a module decides by it. (`ptxas` of CUDA 13.2 has no target
below `sm_75`, so there is no probe.) -/

def tableSqrt : FeatureTable := fun f =>
  if f == PTX.Instructions.Sqrt.roundedFeature || f == PTX.Instructions.Sqrt.directedFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 20 }]
  else table f

def sqrtOn (sm : Nat) (mods : List String) (name : String) : Bool :=
  (check tableSqrt PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", reg f64 "%fd", ins "sqrt" mods [r name, r name], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (sqrtOn 13 ["approx", "f32"] "%f", sqrtOn 13 ["rn", "f32"] "%f",
    sqrtOn 20 ["rn", "f32"] "%f") = (true, false, true) := by decide +kernel
example : (sqrtOn 13 ["rn", "f64"] "%fd", sqrtOn 13 ["rz", "f64"] "%fd",
    sqrtOn 20 ["rz", "f64"] "%fd") = (true, false, true) := by decide +kernel

/-! ### What the rounded forms compute

The operand and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of `sqrt.rnd{.ftz}.f32` of an encoding; `none` for a NaN. -/
def single (m : RoundingMode) (ftz : Bool) (a : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match Sqrt.valueOf fmt m ftz (fmt.decodeNat a) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for `sqrt.rnd.f64`. -/
def double (m : RoundingMode) (a : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match Sqrt.valueOf fmt m false (fmt.decodeNat a) with
  | .nan => none
  | v    => fmt.encode? v

-- One rounding of the root: `√4` and `√9` are exact; `√2` and `√3` are between two numbers,
--   and the modes choose.
example : [single .rn false 0x40800000, single .rp false 0x41100000,
    single .rn false 0x40000000, single .rz false 0x40000000, single .rm false 0x40000000,
    single .rp false 0x40000000, single .rm false 0x40400000, single .rp false 0x40400000]
  = [some 0x40000000, some 0x40400000, some 0x3fb504f3, some 0x3fb504f3, some 0x3fb504f3,
     some 0x3fb504f4, some 0x3fddb3d7, some 0x3fddb3d8] := by decide +kernel

-- The table of the section: `-Inf` and a negative number give a NaN, a zero keeps its sign,
--   `+Inf` gives `+Inf`, a NaN a NaN. A negative subnormal number is negative: a NaN.
example : [single .rn false 0xff800000, single .rn false 0xbf800000,
    single .rm false 0x80000000, single .rp false 0x00000000, single .rz false 0x7f800000,
    single .rn false 0x7fc00000, single .rn false 0x80000001]
  = [none, none, some 0x80000000, some 0x00000000, some 0x7f800000, none, none] := by
  decide +kernel

-- The ends of the format: the root of the smallest number `2^-149` is `2^-74.5`, a normal
--   number; of the largest subnormal number; of the smallest normal number `2^-126`, exact;
--   of the largest number, which `.rp` rounds up to `2^64`.
example : [single .rn false 0x00000001, single .rp false 0x00000001,
    single .rn false 0x007fffff, single .rz false 0x007fffff, single .rn false 0x00800000,
    single .rn false 0x7f7fffff, single .rp false 0x7f7fffff]
  = [some 0x1a3504f3, some 0x1a3504f4, some 0x1fffffff, some 0x1ffffffe, some 0x20000000,
     some 0x5f7fffff, some 0x5f800000] := by decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, whose root is that zero; a normal one
--   is not changed, and its root is not subnormal.
example : [single .rn true 0x00000001, single .rp true 0x007fffff, single .rn true 0x80000001,
    single .rn true 0x00800000, single .rn true 0x40000000]
  = [some 0x00000000, some 0x00000000, some 0x80000000, some 0x20000000, some 0x3fb504f3] := by
  decide +kernel

-- Double precision: `√2` in the four modes; `√4`; the root of the smallest number `2^-1074`
--   is `2^-537`, exact; the largest number, which `.rp` rounds up to `2^512`; `-0`, `-1`, a
--   NaN, `-Inf`.
example : [double .rn 0x4000000000000000, double .rz 0x4000000000000000,
    double .rm 0x4000000000000000, double .rp 0x4000000000000000,
    double .rn 0x4010000000000000, double .rm 0x0000000000000001,
    double .rn 0x7fefffffffffffff, double .rp 0x7fefffffffffffff]
  = [some 0x3ff6a09e667f3bcd, some 0x3ff6a09e667f3bcc, some 0x3ff6a09e667f3bcc,
     some 0x3ff6a09e667f3bcd, some 0x4000000000000000, some 0x1e60000000000000,
     some 0x5fefffffffffffff, some 0x5ff0000000000000] := by decide +kernel
example : [double .rz 0x8000000000000000, double .rn 0xbff0000000000000,
    double .rn 0x7ff8000000000000, double .rp 0xfff0000000000000]
  = [some 0x8000000000000000, none, none, none] := by decide +kernel

/-! ### Which results `sqrt.approx.f32` allows

A result within the relative error `2^-23` of the exact root. -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Sqrt.allowed fmt ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `√4 = 2` is a power of two: the bound is `2^-22`, two units below 2 and one above. So two
--   numbers below and one above are allowed, at the bound exactly, and no more.
example : among false 0x40800000 [0x3ffffffd, 0x3ffffffe, 0x3fffffff, 0x40000000, 0x40000001,
    0x40000002] = [false, true, true, true, true, false] := by decide +kernel

-- `√2` lies between `0x3fb504f3` and `0x3fb504f4`; the bound is about 1.41 units: one number
--   more is allowed below, none above. Not the result with the other sign, nor a NaN.
example : among false 0x40000000 [0x3fb504f1, 0x3fb504f2, 0x3fb504f3, 0x3fb504f4, 0x3fb504f5,
    0xbfb504f3, 0x7fffffff] = [false, true, true, true, false, false, false] := by decide +kernel

-- The ends: the root of the smallest subnormal number (without `.ftz` it is in the bound's
--   range) and of the largest number; an infinity is not within the bound.
example : among false 0x00000001 [0x1a3504f1, 0x1a3504f2, 0x1a3504f3, 0x1a3504f4, 0x1a3504f5]
    = [false, true, true, true, false] := by decide +kernel
example : among false 0x7f7fffff [0x5f7ffffe, 0x5f7fffff, 0x5f800000, 0x5f800001, 0x7f800000]
    = [true, true, true, false, false] := by decide +kernel

-- The table of the section: a NaN for `-Inf`, a negative number and a NaN; `+Inf` for
--   `+Inf`; a zero for itself. A negative subnormal number gives a NaN without `.ftz`.
example : among false 0xff800000 [0x7fffffff, 0xff800000, 0x00000000] = [true, false, false] := by
  decide +kernel
example : among false 0xbf800000 [0x7fffffff, 0xbf800000, 0x3f800000] = [true, false, false] := by
  decide +kernel
example : among false 0x7f800000 [0x7f800000, 0x7f7fffff, 0x7fffffff] = [true, false, false] := by
  decide +kernel
example : (among false 0x80000000 [0x80000000, 0x00000000],
    among false 0x00000000 [0x00000000, 0x80000000],
    among false 0x7fc00000 [0x7fffffff, 0xff800001, 0x7f800000, 0x00000000],
    among false 0x80000001 [0x7fffffff, 0x80000000, 0xffc00000])
  = ([true, false], [true, false], [true, true, false, false], [true, false, true]) := by
  decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, whose root is that zero.
example : (among true 0x00000001 [0x00000000, 0x80000000, 0x1a3504f3],
    among true 0x80000001 [0x80000000, 0x00000000, 0x7fffffff],
    among true 0x40800000 [0x3ffffffe, 0x40000001, 0x40000002])
  = ([true, false, false], [true, false, false], [true, true, false]) := by decide +kernel

/-! ### The relative bound at its edges (`withinRel`)

The test of `Instructions/Floats.lean` with a rational exact value, whose cut is a
comparison. -/

open PTX.Instructions in
def ratCut (q : Rat) (p : Rat) : Ordering := if p < q then .lt else if p = q then .eq else .gt

open PTX.Instructions in
-- Within `1/4` of 1: `3/4` and `5/4` at the bound, not beyond; a zero only for a bound of 1
--   or more; the sign is that of the exact value; a NaN never.
example : ([FVal.finite (3/4), .finite (5/4), .finite (74/100), .finite (126/100),
      .finite (-1), .zero false, .nan].map (withinRel .binary32 (1/4) false (ratCut 1)),
    withinRel .binary32 1 false (ratCut 1) (.zero false),
    withinRel .binary32 3 false (ratCut 1) (.finite (-2)),
    withinRel .binary32 3 false (ratCut 1) (.finite (-21/10)))
  = ([true, true, false, false, false, false, false], true, true, false) := by decide +kernel

open PTX.Instructions in
-- An infinity counts as `2^128`: within `2^-23` of an exact value just below it, not of the
--   largest number, which is one unit below.
example : (withinRel .binary32 (pow2 (-23)) false (ratCut (pow2 128 - 1)) (.inf false),
    withinRel .binary32 (pow2 (-23)) false (ratCut (pow2 128 - 1)) (.inf true),
    withinRel .binary32 (pow2 (-25)) false (ratCut FloatFormat.binary32.maxFinite) (.inf false))
  = (true, false, false) := by decide +kernel

/-! ### The oracle chooses the approximate result

```
0  mov.f32 %a, 0f40000000     // 2
1  sqrt.approx.f32 %d, %a     // asks the oracle
2  sqrt.rn.f32 %e, %a         // asks nothing
```

The step takes the answer as it comes. That an answer which is not allowed is no
behaviour is the law `Sqrt.not_behaves_exec_approx`. -/

def kernelSqrt : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x40000000)],
   ins "sqrt" ["approx", "f32"] [r "%d", r "%a"],
   ins "sqrt" ["rn", "f32"] [r "%e", r "%a"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the `mov` and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelSqrt])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 1 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨1, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨2, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step: the approximate form always asks.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- Each of the allowed results can be the answer.
example : withOracle [0x3fb504f3] 1 = some (.inr (some 0x3fb504f3, none, [])) := by decide +kernel
example : withOracle [0x3fb504f2] 1 = some (.inr (some 0x3fb504f2, none, [])) := by decide +kernel
-- The rounded form has one result and asks nothing: the next answer stays.
example : withOracle [0x3fb504f4, 5] 2 = some (.inr (some 0x3fb504f4, some 0x3fb504f3, [5])) := by
  decide +kernel

end PTX.Tests.Instructions.Sqrt
