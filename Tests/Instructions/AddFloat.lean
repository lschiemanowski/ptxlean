module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `add`

What the decoder of `PTXLean/Instructions/AddFloat.lean` says, with one example for each
probe on floating-point `add` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes `add-f32`,
`add-rounded`, `add-f32-modifiers`, the `add-f32x2` probes and those on modifiers that do not go
together have their examples in `Tests/Instructions/Add.lean`); what `add` computes; and a
kernel in which the oracle chooses a NaN. The results with `.ftz` and `.sat` are compared
with an RTX 5090 in `Tests/Instructions/AddGpu.lean`.
-/

namespace PTX.Tests.Instructions.AddFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- addf-modifier-order: STRICTER: the rounding modifier after the type; the syntax has the
-- modifiers before it, in the order `.rnd`, `.ftz`, `.sat`. Review round 1, finding 1.
example : verdict (ins "add" ["f32", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-f64
example : verdict (ins "add" ["rm", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- addf-f64-sat
example : verdict (ins "add" ["rn", "sat", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- addf-f64-rounded-ftz
example : verdict (ins "add" ["rn", "ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- addf-bits-register
example : verdict (ins "add" ["rn", "f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addf-bits-and-float
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- addf-integer-register
example : verdict (ins "add" ["rn", "f32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- addf-double-register
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- addf-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- addf-decimal-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", dec (3/2)])
    = .accepted := by decide +kernel
-- addf-double-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000))])
    = .accepted := by decide +kernel
-- addf-integer-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", n 1])
    = .invalid := by decide +kernel
-- addf-constants
example : verdict (ins "add" ["rn", "f32"] [r "%f", dec (3/2), dec (5/2)])
    = .accepted := by decide +kernel
-- addf-single-constant-f64: STRICTER: a single-precision constant where a double is expected
example : verdict (ins "add" ["rn", "f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- addf-component-source
example : verdict (ins "add" ["rn", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- addf-component-destination
example : verdict (ins "add" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- addf-special-register
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- addf-bucket
example : verdict (ins "add" ["rn", "f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-rounding-twice
example : verdict (ins "add" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-ftz-twice
example : verdict (ins "add" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "add" ["rn", "sat", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-cc
example : verdict (ins "add" ["rn", "cc", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-unrounded-ftz: without a rounding modifier
example : verdict (ins "add" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- addf-unrounded-f64: without a rounding modifier
example : verdict (ins "add" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- addf-guard
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- addf-two-operands
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-predicate
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- addf-component-destination-second
example : verdict (ins "add" ["rz", "ftz", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- addf-v4-component-destination
example : verdict (ins "add" ["rp", "f32"] [sel "%vf" 3, sel "%vf" 2, r "%f"])
    = .accepted := by decide +kernel
-- addf-f64-component-destination
example : verdict (ins "add" ["rm", "f64"] [sel "%vd" 1, r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- addf-component-destination-guard: DEVICE: under a guard that does not hold the device
-- writes the first component into the second (D1)
example : verdict (ins "add" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- addf-component-destination-guard-first: DEVICE: refused with the others (D1)
example : verdict (ins "add" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- addf-f64-component-guard: DEVICE (D1)
example : verdict (ins "add" ["f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- addf-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "add" ["rn", "sat", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- addf-sat-component-unrounded: DEVICE (D2)
example : verdict (ins "add" ["ftz", "sat", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- addf-sat-component-source
example : verdict (ins "add" ["rn", "sat", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- addf-f32x2-rz
example : verdict (ins "add" ["rz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- addf-f32x2-rm-ftz
example : verdict (ins "add" ["rm", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- addf-f32x2-rp
example : verdict (ins "add" ["rp", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- addf-f32x2-modifier-order: STRICTER (review round 1, finding 1)
example : verdict (ins "add" ["f32x2", "rn"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-sat-after-type: STRICTER
example : verdict (ins "add" ["rn", "f32", "sat"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-f64-rounding-after-type: STRICTER
example : verdict (ins "add" ["f64", "rz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- addf-ftz-before-rounding: STRICTER: the rounding modifier after `.ftz`
example : verdict (ins "add" ["ftz", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-sat-before-rounding: STRICTER: the rounding modifier after `.sat`
example : verdict (ins "add" ["sat", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-f32x2-ftz-before-rounding: STRICTER
example : verdict (ins "add" ["ftz", "rm", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-sat-before-ftz: STRICTER: `.ftz` after `.sat`
example : verdict (ins "add" ["rn", "sat", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-f64-ftz-after-type
example : verdict (ins "add" ["rn", "f64", "ftz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- addf-reversed: STRICTER: the order of the syntax reversed (review round 2)
example : verdict (ins "add" ["f32", "sat", "ftz", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-f32x2-reversed: STRICTER
example : verdict (ins "add" ["f32x2", "ftz", "rz"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-f32x2-guard
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"] (gd "%p"))
    = .accepted := by decide +kernel
-- addf-f32x2-component-guard: DEVICE (D1)
example : verdict (ins "add" ["rn", "f32x2"] [sel "%vd" 1, r "%bd", r "%bd"] (gd "%p"))
    = .undefined := by decide +kernel
-- addf-f32x2-u64-register
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", r "%d"])
    = .invalid := by decide +kernel
-- addf-f32x2-f32-register
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%f", r "%bd"])
    = .invalid := by decide +kernel
-- addf-f32x2-double-constant
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- addf-f32x2-rounding-twice
example : verdict (ins "add" ["rn", "rz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-f32x2-ftz-twice
example : verdict (ins "add" ["rn", "ftz", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-f32x2-cc
example : verdict (ins "add" ["rn", "cc", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-f32x2-bucket
example : verdict (ins "add" ["rn", "f32x2"] [.atom .bucket, r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-f32x2-two-operands
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addf-single-constant-f64-unrounded: STRICTER: a single-precision constant where a double
-- is expected
example : verdict (ins "add" ["f64"] [r "%fd", .atom (.imm (.f32Bits 0x3f800000)), r "%fd"])
    = .invalid := by decide +kernel
-- addf-f64-double-constant
example : verdict (ins "add" ["rz", "f64"] [r "%fd", r "%fd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .accepted := by decide +kernel
-- addf-f64-decimal-constant
example : verdict (ins "add" ["f64"] [r "%fd", dec (3/2), r "%fd"])
    = .accepted := by decide +kernel
-- addf-f64-bits-register
example : verdict (ins "add" ["rn", "f64"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- addf-function: STRICTER: the name of a device function as a source; the spec has it in
-- `call` and `mov` (6.4.4)
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "inc"])
    = .invalid := by decide +kernel
-- addf-kernel: STRICTER: the name of the kernel
example : verdict (ins "add" ["f64"] [r "%fd", r "k", r "%fd"])
    = .invalid := by decide +kernel
-- addf-f32x2-function: STRICTER
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", r "inc"])
    = .invalid := by decide +kernel
-- addf-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "add" ["rn", "pred", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-f32x2-pred-modifier: STRICTER
example : verdict (ins "add" ["f32x2", "pred"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel

/-! ### Rounding toward an infinity is a feature for single precision

"`.rm`, `.rp`: for `add.f64`, requires `sm_13` or higher; for `add.f32`, requires `sm_20`
or higher" (9.7.3.3). `add.rm.f32` and `add.rp.f32` name a feature for it. In the table
here it needs `sm_80`, to have two targets that are in scope. -/

def tableAdd : FeatureTable := fun f =>
  if f == PTX.Instructions.AddFloat.directedFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else table f

def addOn (sm : Nat) (rnd : String) : Bool :=
  (check tableAdd PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "add" [rnd, "f32"] [r "%f", r "%f", r "%f"], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (addOn 75 "rm", addOn 75 "rp", addOn 80 "rm", addOn 80 "rp") = (false, false, true, true) := by
  decide +kernel
example : (addOn 75 "rn", addOn 75 "rz") = (true, true) := by decide +kernel

/-! ### `add.f32x2`: from PTX 8.6, on `sm_100` and higher

"`add.f32x2` introduced in PTX ISA version 8.6", "requires `sm_100` or higher". The feature
`add.f32x2` (`AddFloat.pairFeature`); `ptxas` names it so, and agrees on 18 versions and 9
targets (`scripts/probes/gating.py`, `add-f32x2`). -/

def pairOn (major minor sm : Nat) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg b64 "%bd", ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"], ret]]
      ⟨major, minor⟩ sm)).toOption.isSome

example : (pairOn 8 5 100, pairOn 8 6 90, pairOn 8 6 100, pairOn 8 8 120, pairOn 9 2 120)
    = (false, false, true, true, true) := by decide +kernel

/-! ### What `add` computes

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of a single-precision `add` of two encodings; `none` for a NaN. -/
def single (rnd : RoundingMode) (ftz sat : Bool) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match AddFloat.valueOf fmt rnd ftz sat (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for double precision. -/
def double (rnd : RoundingMode) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match AddFloat.valueOf fmt rnd false false (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

-- One rounding of the exact sum: `1 + 2^-24` is halfway between 1 and the next number.
--   To nearest it is 1, the even one; only toward plus infinity it is the next number.
--   `(1 + 2^-23) + 2^-24` is halfway again, and the even neighbour is above.
example : [single .rn false false 0x3f800000 0x3f800000,
    single .rn false false 0x3f800000 0x33800000, single .rz false false 0x3f800000 0x33800000,
    single .rm false false 0x3f800000 0x33800000, single .rp false false 0x3f800000 0x33800000,
    single .rn false false 0x3f800001 0x33800000]
  = [some 0x40000000, some 0x3f800000, some 0x3f800000, some 0x3f800000, some 0x3f800001,
     some 0x3f800002] := by decide +kernel

-- A sum that is exactly zero is `+0`, and `-0` when rounding toward minus infinity; two
--   zeros of one sign keep it.
example : [single .rn false false 0x3f800000 0xbf800000,
    single .rm false false 0x3f800000 0xbf800000, single .rn false false 0x80000000 0x80000000,
    single .rn false false 0x00000000 0x80000000, single .rm false false 0x00000000 0x80000000]
  = [some 0x00000000, some 0x80000000, some 0x80000000, some 0x00000000, some 0x80000000] := by
  decide +kernel

-- Infinities and NaNs: infinity minus infinity is a NaN, a NaN operand gives a NaN; a sum
--   beyond the largest number is infinity, or the largest number when rounding toward zero.
example : [single .rn false false 0x7f800000 0xff800000,
    single .rn false false 0x7fc00001 0x3f800000, single .rn false false 0x7f800000 0x3f800000,
    single .rn false false 0x7f7fffff 0x7f7fffff, single .rz false false 0x7f7fffff 0x7f7fffff]
  = [none, none, some 0x7f800000, some 0x7f800000, some 0x7f7fffff] := by decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, and a result below the smallest normal
--   number is zero. `0x00800001 - 0x00800000` is the smallest subnormal number;
--   `0x01000000 - 0x00800001` is just below the smallest normal number.
example : [single .rn true false 0x00000001 0x3f800000,
    single .rp false false 0x00000001 0x3f800000, single .rp true false 0x00000001 0x3f800000,
    single .rn true false 0x007fffff 0x007fffff, single .rn false false 0x007fffff 0x007fffff,
    single .rn true false 0x00800001 0x80800000, single .rn false false 0x00800001 0x80800000,
    single .rn true false 0x00800000 0x00800000, single .rn true false 0x01000000 0x80800001,
    single .rn false false 0x01000000 0x80800001]
  = [some 0x3f800000, some 0x3f800001, some 0x3f800000, some 0x00000000, some 0x00fffffe,
     some 0x00000000, some 0x00000001, some 0x01000000, some 0x00000000, some 0x007fffff] := by
  decide +kernel

-- `.sat`: the range from 0 to 1, and `+0` for a NaN, for `-0` and for everything negative.
example : [single .rn false true 0x3f400000 0x3f400000,
    single .rn false true 0xbf000000 0x3e800000, single .rn false true 0x7f800000 0xff800000,
    single .rn false true 0x3e800000 0x3e800000, single .rn false true 0x80000000 0x80000000,
    single .rn false true 0xff800000 0x3f800000, single .rn true true 0x00000001 0x00000001,
    single .rn false true 0x00000001 0x00000001]
  = [some 0x3f800000, some 0x00000000, some 0x00000000, some 0x3f000000, some 0x00000000,
     some 0x00000000, some 0x00000000, some 0x00000002] := by decide +kernel

-- Double precision.
example : [double .rn 0x3ff0000000000000 0x3ca0000000000000,
    double .rp 0x3ff0000000000000 0x3ca0000000000000,
    double .rm 0x3ff0000000000000 0xbff0000000000000,
    double .rn 0x7ff0000000000000 0xfff0000000000000,
    double .rn 0x0000000000000001 0x0000000000000001]
  = [some 0x3ff0000000000000, some 0x3ff0000000000001, some 0x8000000000000000, none,
     some 0x0000000000000002] := by decide +kernel

-- Double precision: ties in the four modes, the sign of a zero sum, an overflow to the
--   largest number toward zero, a subnormal sum, and a quiet NaN as an operand.
example : [double .rn 0x3ff0000000000001 0x3ca0000000000000,
    double .rz 0x3ff0000000000000 0x3ca8000000000000, double .rm 0xbff0000000000000 0xbca0000000000000,
    double .rp 0xbff0000000000000 0xbca0000000000000, double .rn 0x8000000000000000 0x0000000000000000,
    double .rz 0x7fefffffffffffff 0x7fefffffffffffff, double .rm 0xffefffffffffffff 0xffefffffffffffff,
    double .rn 0x0010000000000000 0x8000000000000001, double .rn 0x7ff8000000012345 0x3ff0000000000000]
  = [some 0x3ff0000000000002, some 0x3ff0000000000000, some 0xbff0000000000001,
     some 0xbff0000000000000, some 0x0000000000000000, some 0x7fefffffffffffff,
     some 0xfff0000000000000, some 0x000fffffffffffff, none] := by decide +kernel

open PTX.Instructions in
/-- The encodings of an `add.f32x2` of two operands, element 0 first; `none` for a NaN. -/
def pair (rnd : RoundingMode) (ftz : Bool) (a b : Nat) : List (Option Nat) :=
  (AddFloat.pairValues ⟨rnd, true, ftz, .bucket, .bucket, .bucket⟩ (BitVec.ofNat 64 a)
    (BitVec.ofNat 64 b)).map fun
    | .nan => none
    | v    => FloatFormat.binary32.encode? v

-- Each element is the single-precision sum of its elements: element 0 in the low 32 bits.
--   `1 + 2^-24` is a tie, and `(1 + 2^-23) + 2^-24` another one, to the even neighbour.
example : [pair .rn false 0x3f8000013f800000 0x3380000033800000,
    pair .rp false 0x3f8000013f800000 0x3380000033800000,
    pair .rz false 0x3f8000013f800000 0x3380000033800000,
    pair .rm false 0xbf800001bf800000 0xb3800000b3800000]
  = [[some 0x3f800000, some 0x3f800002], [some 0x3f800001, some 0x3f800002],
     [some 0x3f800000, some 0x3f800001], [some 0xbf800001, some 0xbf800002]] := by decide +kernel

-- A NaN in one element and a number in the other; infinity minus infinity; `.ftz` in each
--   element, and a zero sum, `-0` toward minus infinity.
example : [pair .rn false 0x3f8000007f800000 0x3f800000ff800000,
    pair .rn false 0x7fc123453f800000 0x3f8000003f800000,
    pair .rn true 0x0000000100000001 0x3f80000000000001,
    pair .rn false 0x0000000100000001 0x3f80000000000001,
    pair .rm false 0x3f8000003f800000 0xbf800000bf800000]
  = [[none, some 0x40000000], [some 0x40000000, none], [some 0x00000000, some 0x3f800000],
     [some 0x00000002, some 0x3f800000], [some 0x80000000, some 0x80000000]] := by decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.f32 %a, 0f7f800000        // infinity
1  mov.f32 %b, 0fff800000        // minus infinity
2  mov.f32 %c, 0f3f800000
3  add.rn.f32 %d, %a, %b         // a NaN
4  add.rn.f32 %e, %c, %c         // 1 + 1
5  add.rn.sat.f32 %d, %a, %b     // with `.sat` the NaN is +0, and nothing is asked
``` -/

def kernelNaN : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x7f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0xff800000)],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "add" ["rn", "f32"] [r "%d", r "%a", r "%b"],
   ins "add" ["rn", "f32"] [r "%e", r "%c", r "%c"],
   ins "add" ["rn", "sat", "f32"] [r "%d", r "%a", r "%b"], ret]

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
-- The oracle's NaN is the result.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc00123] 1 = some (.inr (some 0xffc00123, none, [])) := by decide +kernel
-- The second `add` has a number as result and asks nothing: the answer stays. So does the
-- third, which clamps the NaN to `+0`.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0x40000000, [5])) := by
  decide +kernel
example : withOracle [0x7fffffff, 5] 3 = some (.inr (some 0x00000000, some 0x40000000, [5])) := by
  decide +kernel

/-! ### A NaN in one element of `add.f32x2`

The oracle is asked once, for the whole value: an answer in which the element that is a
NaN is some NaN and the other element is the encoding of its sum.

```
0  mov.b64 %a, 0x3f8000007f800000     // 1 and infinity
1  mov.b64 %b, 0x3f800000ff800000     // 1 and minus infinity
2  add.rn.f32x2 %d, %a, %b            // 2 and a NaN
``` -/

def kernelPair : List Stmt :=
  [reg b64 "%a", reg b64 "%b", reg b64 "%d",
   ins "mov" ["b64"] [r "%a", n 0x3f8000007f800000],
   ins "mov" ["b64"] [r "%b", n 0x3f800000ff800000],
   ins "add" ["rn", "f32x2"] [r "%d", r "%a", r "%b"], ret]

/-- After the two `mov`s and the `add` with these answers of the oracle: the register `%d`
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
-- What the oracle may answer is what `fitsValues` admits (`admitted_writeFloats_nan`; the
-- step itself takes any bits, and a run with an answer that is not admitted is no
-- behaviour, `not_behaves_execPair_nan`): the element that is a NaN is some NaN, and the
-- other one is the sum, 2. An answer with 1 there, or with a number for the NaN, is not
-- admitted.
open PTX.Instructions in
example : [0x400000007fffffff, 0x40000000ffc00001, 0x3f8000007fffffff, 0x4000000000000000,
      0x400000007f800000].map (fun x =>
      fitsValues .f32x2 .binary32
        (AddFloat.pairValues ⟨.rn, true, false, .bucket, .bucket, .bucket⟩
          (BitVec.ofNat 64 0x3f8000007f800000) (BitVec.ofNat 64 0x3f800000ff800000))
        (BitVec.ofNat 64 x))
    = [true, true, false, false, false] := by decide +kernel
-- Without an answer there is no step.
example : pairWithOracle [] = some (.inl .noAnswer) := by decide +kernel

end PTX.Tests.Instructions.AddFloat
