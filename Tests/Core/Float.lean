module

import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Float`

Small examples, each checked by the kernel (`decide +kernel`). They are meant to be read:
one for each behaviour worth pinning down. The bulk comparison with the GPU is in
`Tests/Core/FloatGpu.lean`.

Encodings are written as numbers, e.g. `0x3F800000` for the single-precision `1.0`.
-/

namespace PTX.Tests.Float

open PTX.FloatFormat

/-- The format of a PTX floating-point type (`.tf32` has none and is not used here). -/
def fmt (k : FloatKind) : FloatFormat := (k.format?).getD binary32

/-- A two-operand operation on single-precision encodings. -/
def op32 (g : FVal → FVal → FVal) (a b : Nat) : Option Nat :=
  binary32.encode? (g (binary32.decodeNat a) (binary32.decodeNat b))

/-- The same in double precision. -/
def op64 (g : FVal → FVal → FVal) (a b : Nat) : Option Nat :=
  binary64.encode? (g (binary64.decodeNat a) (binary64.decodeNat b))

/-! ## Formats -/

-- Every floating-point type with a format has the width `Types` gives it.
example : [FloatKind.f16, .f32, .f64, .bf16, .e4m3, .e5m2, .e2m1, .e2m3, .e3m2, .ue8m0, .ue4m3,
    .ue5m3].all (fun k => (fmt k).width == k.width) = true := by decide +kernel
example : FloatKind.tf32.format? = none := by decide

-- Largest finite numbers.
example : binary16.maxFinite = 65504 := by decide +kernel
example : (fmt .e4m3).maxFinite = 448 := by decide +kernel
example : (fmt .e5m2).maxFinite = 57344 := by decide +kernel
example : (fmt .e2m1).maxFinite = 6 := by decide +kernel
example : (fmt .e2m3).maxFinite = 15 / 2 := by decide +kernel
example : (fmt .e3m2).maxFinite = 28 := by decide +kernel
example : (fmt .ue8m0).maxFinite = pow2 127 := by decide +kernel

-- Smallest positive numbers.
example : binary32.minPositive = pow2 (-149) := by decide +kernel
example : binary64.minPositive = pow2 (-1074) := by decide +kernel
example : (fmt .e2m1).minPositive = 1 / 2 := by decide +kernel
example : (fmt .ue8m0).minPositive = pow2 (-127) := by decide +kernel

/-! ## Decoding -/

example : binary32.decodeNat 0x3F800000 = .finite 1 := by decide +kernel
example : binary32.decodeNat 0xC0400000 = .finite (-3) := by decide +kernel
example : binary32.decodeNat 0x80000000 = .zero true := by decide +kernel
example : binary32.decodeNat 0x7F800000 = .inf false := by decide +kernel
example : binary32.decodeNat 0x7FC00000 = .nan := by decide +kernel
example : binary32.decodeNat 0x00000001 = .finite (pow2 (-149)) := by decide +kernel

-- `.e4m3`: NaN only at 0x7f and 0xff; 0x78 is the ordinary number 256, not infinity.
example : (fmt .e4m3).decodeNat 0x7F = .nan := by decide +kernel
example : (fmt .e4m3).decodeNat 0xFF = .nan := by decide +kernel
example : (fmt .e4m3).decodeNat 0x78 = .finite 256 := by decide +kernel
example : (fmt .e4m3).decodeNat 0x7E = .finite 448 := by decide +kernel
-- `.e5m2` is IEEE-like.
example : (fmt .e5m2).decodeNat 0x7C = .inf false := by decide +kernel
example : (fmt .e5m2).decodeNat 0x7D = .nan := by decide +kernel
-- `.e2m1`: the eight magnitudes 0, 0.5, 1, 1.5, 2, 3, 4, 6.
example : (List.range 8).map (fmt .e2m1).decodeNat
    = [.zero false, .finite (1 / 2), .finite 1, .finite (3 / 2), .finite 2, .finite 3, .finite 4,
       .finite 6] := by decide +kernel
-- `.ue8m0`: a power of two, no zero; 0x7f is 1 (the spec's default scale factor).
example : (fmt .ue8m0).decodeNat 0x7F = .finite 1 := by decide +kernel
example : (fmt .ue8m0).decodeNat 0x00 = .finite (pow2 (-127)) := by decide +kernel
example : (fmt .ue8m0).decodeNat 0xFF = .nan := by decide +kernel
-- Bits above the format's width are ignored.
example : (fmt .e2m3).decodeNat 0xC8 = (fmt .e2m3).decodeNat 0x08 := by decide +kernel

-- Fixed point: 01.111111 is 127/64 and 10.000000 is -2 (5.2.4).
example : s2f6Value (0x7F#8) = 127 / 64 := by decide +kernel
example : s2f6Value (0x80#8) = -2 := by decide +kernel

/-! ## Encoding

Every encoding of the 8-bit and smaller formats that is not a NaN decodes to a value whose
encoding is the one started from. -/

/-- Decoding and re-encoding the first `n` encodings of `f` gives them back. -/
def roundTrips (f : FloatFormat) (n : Nat) : Bool :=
  (List.range n).all fun c => f.isNaNCode c || f.encode? (f.decodeNat c) == some c

example : roundTrips (fmt .e4m3) 256 = true := by decide +kernel
example : roundTrips (fmt .e5m2) 256 = true := by decide +kernel
example : roundTrips (fmt .e2m1) 16 = true := by decide +kernel
example : roundTrips (fmt .e2m3) 64 = true := by decide +kernel
example : roundTrips (fmt .e3m2) 64 = true := by decide +kernel
example : roundTrips (fmt .ue8m0) 256 = true := by decide +kernel
example : roundTrips (fmt .ue4m3) 128 = true := by decide +kernel
example : roundTrips (fmt .ue5m3) 256 = true := by decide +kernel

-- Values a format cannot hold have no encoding.
example : binary32.encode? .nan = none := by decide +kernel
example : binary32.encode? (.finite (1 / 3)) = none := by decide +kernel
example : (fmt .e4m3).encode? (.inf false) = none := by decide +kernel
example : (fmt .e4m3).encode? (.finite 480) = none := by decide +kernel
example : (fmt .ue8m0).encode? (.zero false) = none := by decide +kernel
example : (fmt .ue8m0).encode? (.finite (-1)) = none := by decide +kernel
example : (fmt .ue8m0).encode? (.finite 3) = none := by decide +kernel

/-! ## Arithmetic and rounding -/

example : op32 (binary32.add .rn) 0x3F800000 0x40000000 = some 0x40400000 := by decide +kernel

-- 1 / 3 under the four directed and nearest modes.
example : op32 (binary32.div .rn) 0x3F800000 0x40400000 = some 0x3EAAAAAB := by decide +kernel
example : op32 (binary32.div .rz) 0x3F800000 0x40400000 = some 0x3EAAAAAA := by decide +kernel
example : op32 (binary32.div .rm) 0x3F800000 0x40400000 = some 0x3EAAAAAA := by decide +kernel
example : op32 (binary32.div .rp) 0x3F800000 0x40400000 = some 0x3EAAAAAB := by decide +kernel

-- A tie: 2^24 + 1 lies halfway between 2^24 and 2^24 + 2.
example : op32 (binary32.add .rn) 0x4B800000 0x3F800000 = some 0x4B800000 := by decide +kernel
example : op32 (binary32.add .rna) 0x4B800000 0x3F800000 = some 0x4B800001 := by decide +kernel
example : op32 (binary32.add .rp) 0x4B800000 0x3F800000 = some 0x4B800001 := by decide +kernel
-- The next tie goes the other way under "ties to even".
example : op32 (binary32.add .rn) 0x4B800002 0x3F800000 = some 0x4B800002 := by decide +kernel
example : op32 (binary32.add .rna) 0x4B800002 0x3F800000 = some 0x4B800003 := by decide +kernel

-- Overflow: infinity or the largest finite number, by mode and sign.
example : op32 (binary32.mul .rn) 0x7F7FFFFF 0x40000000 = some 0x7F800000 := by decide +kernel
example : op32 (binary32.mul .rz) 0x7F7FFFFF 0x40000000 = some 0x7F7FFFFF := by decide +kernel
example : op32 (binary32.mul .rm) 0x7F7FFFFF 0x40000000 = some 0x7F7FFFFF := by decide +kernel
example : op32 (binary32.mul .rm) 0xFF7FFFFF 0x40000000 = some 0xFF800000 := by decide +kernel
example : op32 (binary32.mul .rp) 0xFF7FFFFF 0x40000000 = some 0xFF7FFFFF := by decide +kernel

-- Underflow: half the smallest subnormal rounds to zero or to the smallest subnormal.
example : op32 (binary32.mul .rn) 0x00000001 0x3F000000 = some 0x00000000 := by decide +kernel
example : op32 (binary32.mul .rp) 0x00000001 0x3F000000 = some 0x00000001 := by decide +kernel

-- Signed zeros: x - x is +0, except under rounding toward negative infinity.
example : op32 (binary32.sub .rn) 0x3F800000 0x3F800000 = some 0x00000000 := by decide +kernel
example : op32 (binary32.sub .rm) 0x3F800000 0x3F800000 = some 0x80000000 := by decide +kernel
example : op32 (binary32.add .rn) 0x80000000 0x80000000 = some 0x80000000 := by decide +kernel
example : op32 (binary32.add .rn) 0x80000000 0x00000000 = some 0x00000000 := by decide +kernel
example : op32 (binary32.mul .rn) 0x80000000 0x3F800000 = some 0x80000000 := by decide +kernel

-- Invalid operations give NaN; a nonzero number divided by zero gives infinity.
example : binary32.sub .rn (.inf false) (.inf false) = .nan := by decide +kernel
example : binary32.mul .rn (.zero false) (.inf true) = .nan := by decide +kernel
example : binary32.div .rn (.zero false) (.zero true) = .nan := by decide +kernel
example : binary32.div .rn (.inf true) (.inf false) = .nan := by decide +kernel
example : binary32.div .rn (.finite 1) (.zero true) = .inf true := by decide +kernel
example : binary32.sqrt .rn (.finite (-1)) = .nan := by decide +kernel
example : binary32.sqrt .rn (.zero true) = .zero true := by decide +kernel

-- Square root of 2, in single and double precision.
example : binary32.encode? (binary32.sqrt .rn (.finite 2)) = some 0x3FB504F3 := by decide +kernel
example : binary32.encode? (binary32.sqrt .rp (.finite 2)) = some 0x3FB504F4 := by decide +kernel
example : binary64.encode? (binary64.sqrt .rn (.finite 2)) = some 0x3FF6A09E667F3BCD := by
  decide +kernel
example : binary32.sqrt .rn (.finite 9) = .finite 3 := by decide +kernel

-- Fused multiply-add rounds once. With a = b = 1 + 2^-23 and c = -(1 + 2^-22), the exact
-- a * b + c is 2^-46; multiplying and adding separately loses it.
example : binary32.encode? (binary32.fma .rn (binary32.decodeNat 0x3F800001)
    (binary32.decodeNat 0x3F800001) (binary32.decodeNat 0xBF800002)) = some 0x28800000 := by
  decide +kernel
example : binary32.encode? (binary32.add .rn (binary32.mul .rn (binary32.decodeNat 0x3F800001)
    (binary32.decodeNat 0x3F800001)) (binary32.decodeNat 0xBF800002)) = some 0x00000000 := by
  decide +kernel

-- Double precision at the edges of its range.
example : op64 (binary64.mul .rn) 0x0010000000000000 0x3FE0000000000001 = some 0x0008000000000000 := by
  decide +kernel
example : op64 (binary64.div .rp) 0x7FEFFFFFFFFFFFFF 0x0000000000000001 = some 0x7FF0000000000000 := by
  decide +kernel

/-! ## Comparison -/

example : FVal.eq (.zero false) (.zero true) = true := by decide +kernel
example : FVal.lt (.zero true) (.zero false) = false := by decide +kernel
example : FVal.lt (.inf true) (.finite (-5)) = true := by decide +kernel
example : FVal.lt (.finite 5) (.inf false) = true := by decide +kernel
example : FVal.eq .nan .nan = false := by decide +kernel
example : FVal.le .nan (.finite 1) = false := by decide +kernel
example : FVal.le (.finite 1) (.finite 1) = true := by decide +kernel

/-! ## Rounding to an integer -/

example : [IntRounding.rni, .rzi, .rmi, .rpi].map (·.round (5 / 2)) = [2, 2, 2, 3] := by
  decide +kernel
example : [IntRounding.rni, .rzi, .rmi, .rpi].map (·.round (-5 / 2)) = [-2, -2, -3, -2] := by
  decide +kernel
example : [IntRounding.rni, .rzi, .rmi, .rpi].map (·.round (7 / 2)) = [4, 3, 3, 4] := by
  decide +kernel
example : [IntRounding.rni, .rzi, .rmi, .rpi].map (·.round (-7)) = [-7, -7, -7, -7] := by
  decide +kernel

/-! ## Integer square root -/

example : (List.range 17).map isqrt = [0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4] := by
  decide +kernel
example : (List.range 2000).all (fun n => isqrt n ^ 2 ≤ n && n < (isqrt n + 1) ^ 2) = true := by
  decide +kernel

end PTX.Tests.Float
