module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `mul`, and for multiply-add fusion

What the decoder of `PTXLean/Instructions/Mul.lean` says, with one example for each probe
on `mul` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what `mul` computes; and
kernels in which a `mul` and an `add` without rounding modifiers are run under each choice
of the assembler, with the results an RTX 5090 gave for the same instructions
(`scripts/probes/fusion.py`).
-/

namespace PTX.Tests.Instructions.Mul

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- mul-f32: without a rounding modifier: its product may be fused with a later addition
example : verdict (ins "mul" ["f32"] [r "%f", r "%f", r "%f"]) = .accepted := by decide +kernel
-- mul-f64
example : verdict (ins "mul" ["f64"] [r "%fd", r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- mul-rn
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-rz
example : verdict (ins "mul" ["rz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-rm
example : verdict (ins "mul" ["rm", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-rp
example : verdict (ins "mul" ["rp", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-modifier-order: STRICTER: the rounding modifier after the type; the syntax has the
--   modifiers before it, in the order `.rnd`, `.ftz`, `.sat`
example : verdict (ins "mul" ["f32", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul-ftz
example : verdict (ins "mul" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-sat
example : verdict (ins "mul" ["sat", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-modifiers
example : verdict (ins "mul" ["rz", "ftz", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-rounded-f64
example : verdict (ins "mul" ["rm", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- mul-f64-ftz
example : verdict (ins "mul" ["ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- mul-f64-sat
example : verdict (ins "mul" ["rn", "sat", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- mul-bits-register
example : verdict (ins "mul" ["rn", "f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- mul-bits-and-float
example : verdict (ins "mul" ["f32"] [r "%f", r "%br", r "%f"]) = .accepted := by decide +kernel
-- mul-integer-register
example : verdict (ins "mul" ["rn", "f32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- mul-double-register
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- mul-constant
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- mul-decimal-constant
example : verdict (ins "mul" ["f32"] [r "%f", r "%f", dec 1.5]) = .accepted := by decide +kernel
-- mul-double-constant
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000))])
    = .accepted := by decide +kernel
-- mul-integer-constant
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", n 2]) = .invalid := by decide +kernel
-- mul-constants
example : verdict (ins "mul" ["rn", "f32"] [r "%f", dec 1.5, dec 2.5])
    = .accepted := by decide +kernel
-- mul-single-constant-f64: STRICTER: a single-precision constant where a double is expected
example : verdict (ins "mul" ["rn", "f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- mul-component-source
example : verdict (ins "mul" ["f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- mul-component-destination
example : verdict (ins "mul" ["f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mul-vector
example : verdict (ins "mul" ["f32"] [r "%f", r "%vb", r "%f"]) = .invalid := by decide +kernel
-- mul-special-register
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- mul-bucket
example : verdict (ins "mul" ["rn", "f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul-rounding-twice
example : verdict (ins "mul" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul-two-roundings
example : verdict (ins "mul" ["rn", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul-ftz-twice
example : verdict (ins "mul" ["ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "mul" ["sat", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mul-guard
example : verdict (ins "mul" ["f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- mul-hi-float, mul-wide-float, mul-cc, mul-satfinite, mul-approx: modifiers a
--   floating-point `mul` does not have: those of the integer one, and others
example : verdict (ins "mul" ["hi", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
example : verdict (ins "mul" ["wide", "f64"] [r "%fd", r "%fd", r "%fd"]) = .invalid := by
  decide +kernel
example : verdict (ins "mul" ["cc", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
example : verdict (ins "mul" ["rn", "satfinite", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by
  decide +kernel
example : verdict (ins "mul" ["approx", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by
  decide +kernel
-- mul-two-operands
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- mul-predicate
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", r "%p"]) = .invalid := by decide +kernel
-- mul-f32x2
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mul-f32x2-ftz
example : verdict (ins "mul" ["ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mul-f32x2-sat
example : verdict (ins "mul" ["rn", "sat", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mul-f32x2-component
example : verdict (ins "mul" ["f32x2"] [sel "%vd" 0, sel "%vd" 1, r "%bd"])
    = .accepted := by decide +kernel
-- mul-f32x2-narrow
example : verdict (ins "mul" ["f32x2"] [r "%bd", r "%br", r "%bd"]) = .invalid := by decide +kernel
-- mul-f32x2-constant
example : verdict (ins "mul" ["f32x2"] [r "%bd", r "%bd", dec 1.0]) = .invalid := by decide +kernel
-- mul-lo: integer `mul` (9.7.1.3, `Tests/Instructions/MulInt.lean`)
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mul-wide: integer `mul`
example : verdict (ins "mul" ["wide", "u32"] [r "%d", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mul-f16: half-precision `mul` (`Tests/Instructions/MulHalf.lean`)
example : verdict (ins "mul" ["f16"] [r "%fh", r "%fh", r "%fh"]) = .accepted := by decide +kernel
-- mulf-component-destination-second
example : verdict (ins "mul" ["rz", "ftz", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- mulf-v4-component-destination
example : verdict (ins "mul" ["rp", "f32"] [sel "%vf" 3, sel "%vf" 2, r "%f"])
    = .accepted := by decide +kernel
-- mulf-f64-component-destination
example : verdict (ins "mul" ["rm", "f64"] [sel "%vd" 1, r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- mulf-component-destination-guard: DEVICE: under a guard that does not hold the device
--   writes the first component into the second (D1)
example : verdict (ins "mul" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- mulf-component-destination-guard-first: DEVICE: refused with the others (D1)
example : verdict (ins "mul" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- mulf-f64-component-guard: DEVICE (D1)
example : verdict (ins "mul" ["f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- mulf-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "mul" ["rn", "sat", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- mulf-sat-component-unrounded: DEVICE (D2)
example : verdict (ins "mul" ["ftz", "sat", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- mulf-sat-component-source
example : verdict (ins "mul" ["rn", "sat", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- mulf-f32x2-rz
example : verdict (ins "mul" ["rz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulf-f32x2-rm-ftz
example : verdict (ins "mul" ["rm", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulf-f32x2-rp
example : verdict (ins "mul" ["rp", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulf-f32x2-unrounded
example : verdict (ins "mul" ["f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulf-f32x2-modifier-order: STRICTER
example : verdict (ins "mul" ["f32x2", "rn"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-sat-after-type: STRICTER
example : verdict (ins "mul" ["rn", "f32", "sat"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-ftz-after-type: STRICTER
example : verdict (ins "mul" ["f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-f64-rounding-after-type: STRICTER
example : verdict (ins "mul" ["f64", "rz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- mulf-ftz-before-rounding: STRICTER: the rounding modifier after `.ftz`
example : verdict (ins "mul" ["ftz", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-sat-before-rounding: STRICTER: the rounding modifier after `.sat`
example : verdict (ins "mul" ["sat", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-f32x2-ftz-before-rounding: STRICTER
example : verdict (ins "mul" ["ftz", "rm", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-sat-before-ftz: STRICTER: `.ftz` after `.sat`
example : verdict (ins "mul" ["rn", "sat", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-f64-ftz-after-type
example : verdict (ins "mul" ["rn", "f64", "ftz"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- mulf-reversed: STRICTER: the order of the syntax reversed
example : verdict (ins "mul" ["f32", "sat", "ftz", "rn"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-f32x2-reversed: STRICTER
example : verdict (ins "mul" ["f32x2", "ftz", "rz"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-guard
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"] (gd "%p"))
    = .accepted := by decide +kernel
-- mulf-f32x2-component-destination
example : verdict (ins "mul" ["rz", "f32x2"] [sel "%vd" 1, r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulf-f32x2-component-guard: DEVICE (D1)
example : verdict (ins "mul" ["rn", "f32x2"] [sel "%vd" 1, r "%bd", r "%bd"] (gd "%p"))
    = .undefined := by decide +kernel
-- mulf-f32x2-u64-register
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%bd", r "%d"])
    = .invalid := by decide +kernel
-- mulf-f32x2-f32-register
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%f", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-double-constant
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%bd", .const (.f64Bits 0x3ff0000000000000)])
    = .invalid := by decide +kernel
-- mulf-f32x2-rounding-twice
example : verdict (ins "mul" ["rn", "rz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-ftz-twice
example : verdict (ins "mul" ["rn", "ftz", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-cc
example : verdict (ins "mul" ["rn", "cc", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-bucket
example : verdict (ins "mul" ["rn", "f32x2"] [.atom .bucket, r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-two-operands
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- mulf-single-constant-f64-unrounded: STRICTER: a single-precision constant where a double is
--   expected; the device reads its 32 bits extended with zeros (`scripts/probes/mul-float.py`)
example : verdict (ins "mul" ["f64"] [r "%fd", .const (.f32Bits 0x3f800000), r "%fd"])
    = .invalid := by decide +kernel
-- mulf-f64-double-constant
example : verdict (ins "mul" ["rz", "f64"] [r "%fd", r "%fd", .const (.f64Bits 0x3ff0000000000000)])
    = .accepted := by decide +kernel
-- mulf-f64-decimal-constant
example : verdict (ins "mul" ["f64"] [r "%fd", dec 1.5, r "%fd"]) = .accepted := by decide +kernel
-- mulf-f64-bits-register
example : verdict (ins "mul" ["rn", "f64"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulf-function: STRICTER: the name of a device function as a source; the spec has it in
--   `call` and `mov` (6.4.4)
example : verdict (ins "mul" ["rn", "f32"] [r "%f", r "%f", r "inc"])
    = .invalid := by decide +kernel
-- mulf-kernel: STRICTER: the name of the kernel
example : verdict (ins "mul" ["f64"] [r "%fd", r "k", r "%fd"])
    = .invalid := by decide +kernel
-- mulf-f32x2-function: STRICTER
example : verdict (ins "mul" ["rn", "f32x2"] [r "%bd", r "%bd", r "inc"])
    = .invalid := by decide +kernel
-- mulf-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "mul" ["rn", "pred", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-f32x2-pred-modifier: STRICTER
example : verdict (ins "mul" ["f32x2", "pred"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulf-two-types: no `mul` of the spec names two types
example : verdict (ins "mul" ["f32", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- mulf-bits-type
example : verdict (ins "mul" ["rn", "b32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulf-half-and-single
example : verdict (ins "mul" ["f16", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- mulf-f64-and-f32x2
example : verdict (ins "mul" ["f64", "f32x2"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel

/-! ### Which line of the decoder takes a `mul`

Four instructions have the opcode: floating-point `mul` (this file, `Mul.claims`, with
`.f32x2` its own form, `Mul.claimsPair`), half-precision `mul` (`MulHalf.claims`), integer
`mul` (`MulInt.claims`), and mixed-precision `mul` (9.7.5.4, three types), which no file
defines. Floating-point `mul` claims a `mul` with two types as well, one of them its own and
neither a mode nor an integer type; it is invalid (above). What integer and half-precision
`mul` claim is as it was, and a `mul` of three types is still not defined yet. -/

open PTX.Instructions in
/-- Which of the four claims an instruction: floating-point, its packed form,
half-precision, integer. -/
def claimedBy (mods : List String) : List Bool :=
  let i : LInstr := { opcode := "mul", mods }
  [Mul.claimsScalar i, Mul.claimsPair i, MulHalf.claims i, MulInt.claims i]

example : [claimedBy ["rn", "f32"], claimedBy ["f64"], claimedBy ["ftz", "f32x2"],
    claimedBy ["f16x2"], claimedBy ["lo", "u32"], claimedBy ["wide", "s16"],
    claimedBy ["f32", "f16"], claimedBy ["b32", "f32"], claimedBy ["f32", "u32"],
    claimedBy ["lo", "f32"], claimedBy ["hi", "f32", "f16"],
    claimedBy ["rz", "bf16x2", "f32x2", "f32x2"], claimedBy ["bf16x2", "f16x2"], claimedBy []]
  = [[true, false, false, false], [true, false, false, false], [false, true, false, false],
     [false, false, true, false], [false, false, false, true], [false, false, false, true],
     [true, false, false, false], [true, false, false, false], [false, false, false, true],
     [true, false, false, false], [false, false, false, true],
     [false, false, false, false], [false, false, false, false], [false, false, false, true]] := by
  decide +kernel
-- Mixed-precision `mul` (PTX 9.4): not defined yet.
example : verdict (ins "mul" ["ftz", "rz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- Integer `mul` with a floating-point type, and floating-point `mul` with a mode: invalid,
--   each by the line that claims it, as before.
example : [verdict (ins "mul" ["f32", "u32"] [r "%r", r "%r", r "%r2"]),
    verdict (ins "mul" ["lo", "f32"] [r "%f", r "%f", r "%f"]),
    verdict (ins "mul" ["lo", "f32", "f16"] [r "%f", r "%fh", r "%fh"])]
  = [.invalid, .invalid, .invalid] := by decide +kernel

/-! ### What `mul` computes

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of a single-precision `mul` of two encodings; `none` for a NaN. -/
def single (rnd : RoundingMode) (ftz sat : Bool) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match Mul.valueOf fmt rnd ftz sat (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

-- One rounding of the exact product. `(1 + 2^-12)^2` is `1 + 2^-11 + 2^-24`, halfway
--   between two numbers: to nearest it is the even one below, toward plus infinity the one
--   above.
example : [single .rn false false 0x40000000 0x40400000,
    single .rn false false 0x3f800800 0x3f800800, single .rz false false 0x3f800800 0x3f800800,
    single .rm false false 0x3f800800 0x3f800800, single .rp false false 0x3f800800 0x3f800800]
  = [some 0x40c00000, some 0x3f801000, some 0x3f801000, some 0x3f801000, some 0x3f801001] := by
  decide +kernel

-- Zeros, infinities and NaN: zero times infinity is a NaN; the sign of a zero is that of
--   the product.
example : [single .rn false false 0x00000000 0x7f800000,
    single .rn false false 0x80000000 0x3f800000, single .rn false false 0x7f800000 0xbf800000,
    single .rn false false 0x7fc00000 0x3f800000, single .rn false false 0x7f7fffff 0x40000000,
    single .rz false false 0x7f7fffff 0x40000000]
  = [none, some 0x80000000, some 0xff800000, none, some 0x7f800000, some 0x7f7fffff] := by
  decide +kernel

-- `.ftz`: a subnormal operand is a zero, and a product below the smallest normal number
--   is a zero. `2^-126 * 1/2` is the subnormal `2^-127`. `.sat` clamps to the range from 0
--   to 1.
example : [single .rn false false 0x00800000 0x3f000000,
    single .rn true false 0x00800000 0x3f000000, single .rn true false 0x00000001 0x7f000000,
    single .rn false true 0x40000000 0x40000000, single .rn false true 0xbf800000 0x3f000000]
  = [some 0x00400000, some 0x00000000, some 0x00000000, some 0x3f800000, some 0x00000000] := by
  decide +kernel

-- `.ftz` at the smallest normal number: a result is flushed if it is below it after rounding
--   with an unbounded exponent (`roundFtz`). `(1 - 2^-24) * 2^-126` has 24 significant bits
--   and is flushed in every mode, although rounded in the format to nearest it is `2^-126`;
--   `(1 - 2^-46) * 2^-126` is `2^-126` with 24 bits to nearest and upward, and flushed toward
--   zero (and toward minus infinity for a positive product; for a negative one that is
--   away from zero, and gives `-2^-126`). The device agrees (`scripts/probes/mul-float.py`,
--   the pairs of the boundary).
example : [single .rn false false 0x3f7fffff 0x00800000, single .rn true false 0x3f7fffff 0x00800000,
    single .rp true false 0x3f7fffff 0x00800000, single .rn true false 0x3f7ffffe 0x00800001,
    single .rp true false 0x3f7ffffe 0x00800001, single .rz true false 0x3f7ffffe 0x00800001,
    single .rz false false 0x3f7ffffe 0x00800001, single .rm true false 0xbf7ffffe 0x00800001]
  = [some 0x00800000, some 0x00000000, some 0x00000000, some 0x00800000, some 0x00800000,
     some 0x00000000, some 0x007fffff, some 0x80800000] := by decide +kernel

-- Subnormal products in the four modes: `1.5 * 2^-149` is halfway between the two smallest
--   subnormal numbers, `2^-149 / 4` underflows to zero or, upward, to the smallest one.
example : [single .rn false false 0x00000001 0x3fc00000, single .rz false false 0x00000001 0x3fc00000,
    single .rm false false 0x80000001 0x3fc00000, single .rp false false 0x00000001 0x3e800000,
    single .rn false false 0x00000001 0x3e800000, single .rm false false 0x80000001 0x3e800000]
  = [some 0x00000002, some 0x00000001, some 0x80000002, some 0x00000001, some 0x00000000,
     some 0x80000001] := by decide +kernel

open PTX.Instructions in
/-- The same for double precision. -/
def double (rnd : RoundingMode) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match Mul.valueOf fmt rnd false false (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

-- Double precision: `(1 + 2^-26) * (1 + 2^-27)` is a tie, to the even neighbour below and
--   upward above; zero times infinity; an overflow toward zero; a subnormal product.
example : [double .rn 0x3ff0000004000000 0x3ff0000002000000,
    double .rp 0x3ff0000004000000 0x3ff0000002000000,
    double .rn 0x0000000000000000 0x7ff0000000000000,
    double .rz 0x7fefffffffffffff 0x4000000000000000,
    double .rn 0x0010000000000000 0x3fe0000000000000, double .rn 0x8000000000000000 0x3ff0000000000000]
  = [some 0x3ff0000006000000, some 0x3ff0000006000001, none, some 0x7fefffffffffffff,
     some 0x0008000000000000, some 0x8000000000000000] := by decide +kernel

open PTX.Instructions in
/-- The encodings of a `mul.f32x2` of two operands, element 0 first; `none` for a NaN. -/
def pair (rnd : RoundingMode) (ftz : Bool) (a b : Nat) : List (Option Nat) :=
  (Mul.pairValues ⟨rnd, true, ftz, .bucket, .bucket, .bucket⟩ (BitVec.ofNat 64 a)
    (BitVec.ofNat 64 b)).map fun
    | .nan => none
    | v    => FloatFormat.binary32.encode? v

-- Each element is the single-precision product of its elements, element 0 in the low 32
--   bits: `(1 + 2^-12)^2` in element 0, a tie, and `2 * 3` in element 1; zero times
--   infinity in one element; `.ftz` in each.
example : [pair .rn false 0x400000003f800800 0x404000003f800800,
    pair .rp false 0x400000003f800800 0x404000003f800800,
    pair .rn false 0x3f80000000000000 0x400000007f800000,
    pair .rn true 0x3f00000000800000 0x3f0000003f000000,
    pair .rn false 0x3f00000000800000 0x3f0000003f000000]
  = [[some 0x3f801000, some 0x40c00000], [some 0x3f801001, some 0x40c00000],
     [none, some 0x40000000], [some 0x00000000, some 0x3e800000],
     [some 0x00400000, some 0x3e800000]] := by decide +kernel

/-! ### Multiply-add fusion

A kernel with a `.local` variable `loc` and the registers `%a`, `%b`, `%c`, `%t`, `%u`,
`%d` (`.f32`) and `%x` (`.b32`). It first moves constants into `%a`, `%b` and `%c`, then
runs the instructions in question. `run body n site k` gives `%d` after `n` steps when the
assembler's choice at position `site` is `k`: 0 for no fusion, 1 to fuse with the product
in the first source of the `add`, 2 with the one in the second.

`a = b = 1 + 2^-12` and `c = -(1 + 2^-11)`. The exact product is `1 + 2^-11 + 2^-24`,
which rounds to `1 + 2^-11`. So `a * b + c` is 0 if the product is rounded first, and
`2^-24` (`0x33800000`) if the two are fused. Those are the values the device gives
(`scripts/probes/fusion.py`): the fused one with the optimizer of `ptxas` on, the other
with `ptxas -O0` or `--fmad false`. The model is of a module assembled with `-O0`, where
the choice is 0 at every instruction; the other choices say what the spec allows an
assembler to do. -/

def launchWith (choices : List ((Nat × Nat) × List Nat)) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none]], funcs := [0x80000000] },
    params := [none], choices }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- The register `out` after `n` steps of a kernel with the declarations `decls` and the
body, or why a step stopped. -/
def runOn (decls : List Stmt) (out : RegRef) (body : List Stmt) (n site choice : Nat) :
    Option (Stop ⊕ Option Nat) :=
  let prog := [.decl (var .local f32 "loc")] ++ decls ++ body ++ [ret]
  ((link PTX.Instructions.decoder (modOf [kernel prog])).toOption.bind fun m =>
    (Machine.init m (launchWith [((0, site), [choice])])
      { shared := [[]], frames := [[[some (Region.zeros 0 4)]]] }).map (m, ·)).map
    fun (m, M) =>
      match steps m n ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    =>
        .inr ((s.machine.thread? ⟨0, 0⟩).bind fun t => (t.readReg out).map BitVec.toNat)

/-- `%d` after `n` steps, or why a step stopped. -/
def run (body : List Stmt) (n site choice : Nat) : Option (Stop ⊕ Option Nat) :=
  runOn [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f32 "%t", reg f32 "%u", reg f32 "%d",
    reg b32 "%x", .decl { decl .reg f32 "%v" with type := .data ⟨f32, 2⟩ }] ⟨5, ⟨f32, 1⟩⟩ body
    n site choice

/-- `%d` under each of the three choices. -/
def under (body : List Stmt) (n site : Nat) : List (Option (Stop ⊕ Option Nat)) :=
  [0, 1, 2].map (run body n site)

def bits (v : Nat) : Option (Stop ⊕ Option Nat) := some (.inr (some v))

def set (name : String) (v : BitVec 32) : Stmt := ins "mov" ["f32"] [r name, .const (.f32Bits v)]
def abc : List Stmt := [set "%a" 0x3f800800, set "%b" 0x3f800800, set "%c" 0xbf801000]
def i3 (o : String) (ms : List String) (x y z : String) : Stmt := ins o ms [r x, r y, r z]

-- `mul.f32 %t, %a, %b; add.f32 %d, %t, %c`: fused where the assembler chose the first
--   source, which holds the product.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", i3 "add" ["f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0x33800000, bits 0] := by decide +kernel

-- The product as the second source: the other choice fuses.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", i3 "add" ["f32"] "%d" "%c" "%t"]) 5 4
    = [bits 0, bits 0, bits 0x33800000] := by decide +kernel

-- A rounding modifier on either instruction: nothing is fused, whatever the choice. A
--   `mul.rn` leaves no exact product, and an `add.rn` does not ask.
example : under (abc ++ [i3 "mul" ["rn", "f32"] "%t" "%a" "%b", i3 "add" ["f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", i3 "add" ["rn", "f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- The product goes with the value through a `mov`, also through a register of a bit type.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", ins "mov" ["f32"] [r "%u", r "%t"],
    i3 "add" ["f32"] "%d" "%u" "%c"]) 6 5 = [bits 0, bits 0x33800000, bits 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", ins "mov" ["b32"] [r "%x", r "%t"],
    ins "mov" ["b32"] [r "%u", r "%x"], i3 "add" ["f32"] "%d" "%u" "%c"]) 7 6
    = [bits 0, bits 0x33800000, bits 0] := by decide +kernel

-- A register that was written again holds no product: `%t` gets the value of `%a`, and
--   the `add` gives `a + c` under every choice.
example : under (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b", ins "mov" ["f32"] [r "%t", r "%a"],
    i3 "add" ["f32"] "%d" "%t" "%c"]) 6 5 = [bits 0xb9800000, bits 0xb9800000, bits 0xb9800000] := by
  decide +kernel

-- Operands that are no products: the sum is the sum, under every choice. Here `1 + -1`.
example : under [set "%a" 0x3f800000, set "%b" 0xbf800000, i3 "add" ["f32"] "%d" "%a" "%b"] 3 2
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- `.ftz` on both: `a = c = 2^-126`, `b = 1/2`. The exact product `2^-127` is below the
--   smallest normal number, and `mul.ftz` gives zero. Fused, the product is used as it
--   is: `1.5 * 2^-126`. The device gives `0x00c00000` with `ptxas` as it is and
--   `0x00800000` with `--fmad false`.
example : under [set "%a" 0x00800000, set "%b" 0x3f000000, set "%c" 0x00800000,
    i3 "mul" ["ftz", "f32"] "%t" "%a" "%b", i3 "add" ["ftz", "f32"] "%d" "%t" "%c"] 5 4
    = [bits 0x00800000, bits 0x00c00000, bits 0x00800000] := by decide +kernel

-- `.ftz` on one of the two only: not fused, as on the device.
example : under (abc ++ [i3 "mul" ["ftz", "f32"] "%t" "%a" "%b", i3 "add" ["f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0, bits 0, bits 0] := by decide +kernel

-- `mul.sat` leaves no product: the device does not fuse it. The product is clamped to 1,
--   and `1 + c` is `-2^-11`.
example : under (abc ++ [i3 "mul" ["sat", "f32"] "%t" "%a" "%b", i3 "add" ["f32"] "%d" "%t" "%c"]) 5 4
    = [bits 0xba000000, bits 0xba000000, bits 0xba000000] := by decide +kernel

-- Two products: one multiply-add uses one of them. `%u` is `-(a * b)`. The device fuses
--   the first source (`0x33800000`); the model also has the other choice.
example : under [set "%a" 0x3f800800, set "%b" 0x3f800800, set "%c" 0xbf800800,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "mul" ["f32"] "%u" "%c" "%b",
    i3 "add" ["f32"] "%d" "%t" "%u"] 6 5 = [bits 0, bits 0x33800000, bits 0xb3800000] := by
  decide +kernel

/-! ### The product in a component of a vector register, and of `.f32x2`

A component holds an exact value as a scalar register does (`Sem.keep`, `Sem.exactAt`): a
`mul` without a rounding modifier to `%v.y` leaves its product there, and an `add` that
reads `%v.y` can use it. `mul.f32x2` leaves one product for each element, and an
`add.f32x2` uses both or none (`Mul.pairKept`, `AddFloat.pairFused`). The device does
that with `ptxas -O3`, and fuses nothing with `-O0` (`scripts/probes/mul-float.py`, the
pairs of `FUSION`). -/

def sv : Operand := sel "%v" 1

-- `mul.f32 %v.y, %a, %b; add.f32 %d, %v.y, %c`: fused where the assembler chose the first
--   source.
example : under (abc ++ [ins "mul" ["f32"] [sv, r "%a", r "%b"], ins "add" ["f32"] [r "%d", sv, r "%c"]]) 5 4
    = [bits 0, bits 0x33800000, bits 0] := by decide +kernel
-- Written again, the component holds no product; the other component holds none either.
example : under (abc ++ [ins "mul" ["f32"] [sv, r "%a", r "%b"], ins "mov" ["f32"] [sv, r "%a"],
    ins "add" ["f32"] [r "%d", sv, r "%c"]]) 6 5 = [bits 0xb9800000, bits 0xb9800000, bits 0xb9800000] := by
  decide +kernel
example : under (abc ++ [ins "mul" ["f32"] [sv, r "%a", r "%b"], ins "mov" ["f32"] [sel "%v" 0, r "%a"],
    ins "add" ["f32"] [r "%d", sel "%v" 0, r "%c"]]) 6 5
    = [bits 0xb9800000, bits 0xb9800000, bits 0xb9800000] := by decide +kernel

/-- `%d` (`.b64`) of a kernel with `.b64` registers `%a`, `%b`, `%c`, `%t`, `%d`. -/
def runPair (body : List Stmt) (n site choice : Nat) : Option (Stop ⊕ Option Nat) :=
  runOn [reg b64 "%a", reg b64 "%b", reg b64 "%c", reg b64 "%t", reg b64 "%d"] ⟨4, ⟨b64, 1⟩⟩ body
    n site choice

/-- `a = {1 + 2^-12, 3}`, `b = {1 + 2^-12, 5}`, `c = {-(1 + 2^-11), 1}`: element 0 as in the
kernels above, element 1 `3 * 5 + 1`, which fusion does not change. -/
def abcPair : List Stmt :=
  [ins "mov" ["b64"] [r "%a", n 0x404000003f800800], ins "mov" ["b64"] [r "%b", n 0x40a000003f800800],
   ins "mov" ["b64"] [r "%c", n 0x3f800000bf801000]]

def underPair (body : List Stmt) (n site : Nat) : List (Option (Stop ⊕ Option Nat)) :=
  [0, 1, 2].map (runPair body n site)

-- `mul.f32x2 %t, %a, %b; add.f32x2 %d, %t, %c`: element 0 is fused where the assembler chose
--   the first source, and is 0 otherwise; element 1 is 16 either way.
example : underPair (abcPair ++ [i3 "mul" ["f32x2"] "%t" "%a" "%b", i3 "add" ["f32x2"] "%d" "%t" "%c"]) 5 4
    = [bits 0x4180000000000000, bits 0x4180000033800000, bits 0x4180000000000000] := by decide +kernel
-- The product as the second source; and with `.ftz` on both.
example : underPair (abcPair ++ [i3 "mul" ["f32x2"] "%t" "%a" "%b", i3 "add" ["f32x2"] "%d" "%c" "%t"]) 5 4
    = [bits 0x4180000000000000, bits 0x4180000000000000, bits 0x4180000033800000] := by decide +kernel
example : underPair (abcPair ++ [i3 "mul" ["ftz", "f32x2"] "%t" "%a" "%b",
    i3 "add" ["ftz", "f32x2"] "%d" "%t" "%c"]) 5 4
    = [bits 0x4180000000000000, bits 0x4180000033800000, bits 0x4180000000000000] := by decide +kernel
-- A rounding modifier on either, or `.ftz` on one of the two only: nothing is fused.
example : underPair (abcPair ++ [i3 "mul" ["rn", "f32x2"] "%t" "%a" "%b", i3 "add" ["f32x2"] "%d" "%t" "%c"]) 5 4
    = [bits 0x4180000000000000, bits 0x4180000000000000, bits 0x4180000000000000] := by decide +kernel
example : underPair (abcPair ++ [i3 "mul" ["f32x2"] "%t" "%a" "%b", i3 "add" ["rn", "f32x2"] "%d" "%t" "%c"]) 5 4
    = [bits 0x4180000000000000, bits 0x4180000000000000, bits 0x4180000000000000] := by decide +kernel
example : underPair (abcPair ++ [i3 "mul" ["ftz", "f32x2"] "%t" "%a" "%b", i3 "add" ["f32x2"] "%d" "%t" "%c"]) 5 4
    = [bits 0x4180000000000000, bits 0x4180000000000000, bits 0x4180000000000000] := by decide +kernel
-- The products of a `mul.f32x2` are not those of a `mul.f32` that an `add.f32` could use:
--   the marks differ.
open PTX.Instructions in
example : fusionTag f32x2 false ≠ fusionTag f32 false ∧ fusionTag f32x2 false ≠ fusionTag f32x2 true := by
  decide +kernel

/-! ### The spec, where the optimizer of the assembler differs

The model is of a module assembled without the optimizer (`ptxas -O0`), and there the
device does what the spec says in each of these cases. With the optimizer on it does not
(`docs/deviations.md`, D9, D11, D12; `scripts/probes/mul-ftz-const.ptx`,
`unrounded.ptx`). -/

-- D9: `mul.ftz` of a subnormal number and an infinity. The subnormal operand is a zero,
--   and zero times infinity is a NaN, which the oracle is asked for. The optimizer gives
--   the infinity where it knows the operands.
example : run [set "%a" 0x00000001, set "%b" 0x7f800000, i3 "mul" ["ftz", "f32"] "%d" "%a" "%b"] 3 0 0
    = some (.inl .noAnswer) := by decide +kernel
-- Without `.ftz` the subnormal number is a number, and the product the infinity.
example : run [set "%a" 0x00000001, set "%b" 0x7f800000, i3 "mul" ["f32"] "%d" "%a" "%b"] 3 0 0
    = bits 0x7f800000 := by decide +kernel

-- D12: `(a * 2) * 1/2` with `a` the largest number. `a * 2` is beyond the format, an
--   infinity, and half of an infinity is an infinity. The optimizer multiplies the two
--   constants first and gives `a`.
example : run [set "%a" 0x7f7fffff, set "%b" 0x40000000, set "%c" 0x3f000000,
    i3 "mul" ["f32"] "%t" "%a" "%b", i3 "mul" ["f32"] "%d" "%t" "%c"] 5 0 0
    = bits 0x7f800000 := by decide +kernel

-- D11: `.sat` on a sum that is a NaN is `+0`. The optimizer gives 1 where it replaced
--   the sum by a constant.
example : run [set "%a" 0x7fc00000, set "%c" 0x442d2320, i3 "add" ["sat", "f32"] "%d" "%a" "%c"] 3 0 0
    = bits 0 := by decide +kernel

-- A product is stored to memory as any value; what is stored is its rounded bits.
example : run (abc ++ [i3 "mul" ["f32"] "%t" "%a" "%b",
    ins "st" ["local", "f32"] [.brackets [.atom (.ident "loc")], r "%t"],
    ins "mov" ["f32"] [r "%d", r "%t"]]) 6 4 0 = bits 0x3f801000 := by decide +kernel

/-! ### The exact values of a packed type, and what they are marked with

A component holds one exact value for each element (`Exact`), and the mark names the type
of the instruction that left them (`Instructions.fusionTag`). These are examples of the
definitions; the kernels are in `Tests/Instructions/MulHalf.lean`. -/

open PTX.Instructions in
-- A `.b32` register is an operand of `.f32`, `.f16x2` and `.bf16x2`: three marks.
example : fusionTag f32 false ≠ fusionTag f16x2 false ∧ fusionTag f16x2 false ≠ fusionTag bf16x2 false
    ∧ fusionTag f32 false ≠ fusionTag bf16x2 false := by decide +kernel
open PTX.Instructions in
-- `.ftz` is part of the mark, as before.
example : fusionTag f16x2 false ≠ fusionTag f16x2 true := by decide +kernel
open PTX.Instructions in
-- The marks of the types that had one before are different from each other.
example : [fusionTag f32 false, fusionTag f32 true, fusionTag f64 false, fusionTag f64 true].Nodup := by
  decide +kernel

/-- What a `mul.f16x2` of `{3, 5}` by `{1, 1}` would leave: a product for each element. -/
def twoProducts : Exact := ⟨[.finite 3, .finite 5], Instructions.fusionTag f16x2 false⟩

open PTX.Instructions in
-- An addition of the same type finds the product of each element, and none beyond.
example : (List.range 3).map (usable (fusionTag f16x2 false) (some twoProducts))
    = [some (.finite 3), some (.finite 5), none] := by decide +kernel
open PTX.Instructions in
-- An addition of another type of the same width finds none: it reads the bits as other
-- numbers. Nor does one with `.ftz`.
example : (List.range 2).map (usable (fusionTag bf16x2 false) (some twoProducts)) = [none, none] := by
  decide +kernel
open PTX.Instructions in
example : usable (fusionTag f32 false) (some twoProducts) 0 = none
    ∧ usable (fusionTag f16x2 true) (some twoProducts) 0 = none := by decide +kernel
open PTX.Instructions in
-- The sum an addition rounds, element by element, under one choice for the instruction:
-- fused on the left, each element uses its own product (`5 + 2`, where the operand read
-- as 1); not fused, or with the product on the other side, it is the sum of the operands.
example : fusedSum .binary16 false (fusionTag f16x2 false) fuseLeft (some twoProducts) none 1
    (.finite 1) (.finite 2) = .finite 7 := by decide +kernel
open PTX.Instructions in
example : fusedSum .binary16 false (fusionTag f16x2 false) fuseLeft (some twoProducts) none 0
    (.finite 1) (.finite 2) = .finite 5 := by decide +kernel
open PTX.Instructions in
example : fusedSum .binary16 false (fusionTag f16x2 false) fuseRight (some twoProducts) none 1
    (.finite 1) (.finite 2) = .finite 3 := by decide +kernel
open PTX.Instructions in
example : fusedSum .binary16 false (fusionTag f16x2 false) 0 (some twoProducts) none 1
    (.finite 1) (.finite 2) = .finite 3 := by decide +kernel
open PTX.Instructions in
-- The same operand under an addition of `.bf16x2`: nothing to fuse with.
example : fusedSum { expBits := 8, manBits := 7 } false (fusionTag bf16x2 false) fuseLeft
    (some twoProducts) none 1 (.finite 1) (.finite 2) = .finite 3 := by decide +kernel

end PTX.Tests.Instructions.Mul
