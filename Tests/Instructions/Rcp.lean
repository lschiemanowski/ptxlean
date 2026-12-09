module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `rcp`

What the decoder of `PTXLean/Instructions/Rcp.lean` says, with one example for each probe
on `rcp` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; what the rounded forms compute and which results the approximate form allows;
witnesses that the set of the approximate form has no subnormal result with `.ftz`, no result
of the wrong sign next to zero and no number where the exact result is an infinity; and a
kernel in which the oracle chooses the approximate result. The model is compared with an
RTX 5090 in `Tests/Instructions/RcpResults.lean` and `Tests/Instructions/RcpGpu.lean`.
-/

namespace PTX.Tests.Instructions.Rcp

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- rcp-approx
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-approx-ftz
example : verdict (ins "rcp" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- rcp-rn
example : verdict (ins "rcp" ["rn", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-rz
example : verdict (ins "rcp" ["rz", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-rm
example : verdict (ins "rcp" ["rm", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-rp
example : verdict (ins "rcp" ["rp", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-rn-ftz
example : verdict (ins "rcp" ["rn", "ftz", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-rm-ftz
example : verdict (ins "rcp" ["rm", "ftz", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rcp-f64
example : verdict (ins "rcp" ["rn", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- rcp-f64-rz
example : verdict (ins "rcp" ["rz", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- rcp-f64-rm
example : verdict (ins "rcp" ["rm", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- rcp-f64-rp
example : verdict (ins "rcp" ["rp", "f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- rcp-modifier-order: STRICTER: the syntax of the section has the modifiers in the order `.approx` or `.rnd`, `.ftz`, the type
example : verdict (ins "rcp" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-type-first: STRICTER
example : verdict (ins "rcp" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-ftz-after-type: STRICTER
example : verdict (ins "rcp" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-ftz-before-rounding: STRICTER
example : verdict (ins "rcp" ["ftz", "rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-rounding-after-type: STRICTER
example : verdict (ins "rcp" ["f32", "rz"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-reversed: STRICTER
example : verdict (ins "rcp" ["f32", "ftz", "rp"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-f64-rounding-after-type: STRICTER
example : verdict (ins "rcp" ["f64", "rm"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- rcp-f64-ftz: STRICTER: the syntax of the spec has no `.ftz` on `rcp.rnd.f64`
example : verdict (ins "rcp" ["rn", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcp-no-mode: one of `.approx` and a rounding modifier is required (PTX 1.4 and later)
example : verdict (ins "rcp" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-no-mode-f64
example : verdict (ins "rcp" ["f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- rcp-no-mode-ftz
example : verdict (ins "rcp" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-approx-f64
example : verdict (ins "rcp" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- rcp-approx-ftz-f64: PART: an instruction of its own (9.7.3.14)
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .undefined := by decide +kernel
-- rcp-approx-rounded
example : verdict (ins "rcp" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-approx-twice: STRICTER: the syntax of the spec has `.approx` once
example : verdict (ins "rcp" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-approx-ftz-approx: STRICTER
example : verdict (ins "rcp" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-ftz-twice
example : verdict (ins "rcp" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-rn-ftz-twice
example : verdict (ins "rcp" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-rounding-twice
example : verdict (ins "rcp" ["rn", "rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-two-roundings
example : verdict (ins "rcp" ["rn", "rz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-rna
example : verdict (ins "rcp" ["rna", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-approx-sat
example : verdict (ins "rcp" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-rn-sat
example : verdict (ins "rcp" ["rn", "sat", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-full
example : verdict (ins "rcp" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rcp-relu
example : verdict (ins "rcp" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-f16
example : verdict (ins "rcp" ["rn", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- rcp-integer-type
example : verdict (ins "rcp" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- rcp-bits-type
example : verdict (ins "rcp" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- rcp-f32x2
example : verdict (ins "rcp" ["approx", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- rcp-type-twice
example : verdict (ins "rcp" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-bits-registers
example : verdict (ins "rcp" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- rcp-bits-source
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%br"]) = .accepted := by decide +kernel
-- rcp-f64-bits
example : verdict (ins "rcp" ["rm", "f64"] [r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- rcp-integer-destination
example : verdict (ins "rcp" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- rcp-integer-source
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- rcp-double-source
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- rcp-double-destination
example : verdict (ins "rcp" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- rcp-f64-single-source
example : verdict (ins "rcp" ["rn", "f64"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- rcp-constant
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- rcp-hex-constant
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- rcp-double-constant
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- rcp-integer-constant
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- rcp-single-constant-f64: STRICTER: a single-precision constant where a double is expected; such a constant keeps its 32-bit value (4.5.2)
example : verdict (ins "rcp" ["rn", "f64"] [r "%fd", .atom (.imm (.f32Bits 0x40000000))])
    = .invalid := by decide +kernel
-- rcp-constant-f64
example : verdict (ins "rcp" ["rn", "f64"] [r "%fd", dec 2.0]) = .accepted := by decide +kernel
-- rcp-hex-constant-f64
example : verdict (ins "rcp" ["rp", "f64"] [r "%fd", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- rcp-component-source
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", sel "%vb" 0])
    = .accepted := by decide +kernel
-- rcp-component-destination
example : verdict (ins "rcp" ["approx", "f32"] [sel "%vb" 0, r "%f"])
    = .accepted := by decide +kernel
-- rcp-rounded-component-destination
example : verdict (ins "rcp" ["rn", "f32"] [sel "%vb" 0, r "%f"]) = .accepted := by decide +kernel
-- rcp-component-destination-v4
example : verdict (ins "rcp" ["rz", "ftz", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- rcp-directed-component-source
example : verdict (ins "rcp" ["rm", "f32"] [r "%f", sel "%vf" 2]) = .accepted := by decide +kernel
-- rcp-f64-component-destination
example : verdict (ins "rcp" ["rn", "f64"] [sel "%vd" 1, r "%fd"]) = .accepted := by decide +kernel
-- rcp-f64-component-source
example : verdict (ins "rcp" ["rn", "f64"] [r "%fd", sel "%vd" 0]) = .accepted := by decide +kernel
-- rcp-f64-directed-component-source: `ptxas` takes no component of a vector register in `rcp.{rz,rm,rp}.f64`; the model follows it
example : verdict (ins "rcp" ["rm", "f64"] [r "%fd", sel "%vd" 0]) = .invalid := by decide +kernel
-- rcp-f64-directed-component-destination
example : verdict (ins "rcp" ["rz", "f64"] [sel "%vd" 1, r "%fd"]) = .invalid := by decide +kernel
-- rcp-f64-directed-bits-component
example : verdict (ins "rcp" ["rp", "f64"] [sel "%vd" 0, r "%bd"]) = .invalid := by decide +kernel
-- rcp-f64-directed-guard-component-destination
example : verdict (ins "rcp" ["rm", "f64"] [sel "%vd" 0, r "%fd"] (gd "%p"))
    = .invalid := by decide +kernel
-- rcp-f64-directed-guard-component-source
example : verdict (ins "rcp" ["rp", "f64"] [r "%fd", sel "%vd" 1] (gd "%p" true))
    = .invalid := by decide +kernel
-- rcp-f64-directed-constant
example : verdict (ins "rcp" ["rm", "f64"] [r "%fd", dec 2.0]) = .accepted := by decide +kernel
-- rcp-f64-directed-guard
example : verdict (ins "rcp" ["rz", "f64"] [r "%fd", r "%fd"] (gd "%p"))
    = .accepted := by decide +kernel
-- rcp-guard-component: DEVICE: D1
example : verdict (ins "rcp" ["approx", "f32"] [sel "%vb" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- rcp-guard-component-first: DEVICE: D1; the first component is refused with the others
example : verdict (ins "rcp" ["rn", "f32"] [sel "%vb" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- rcp-f64-guard-component: DEVICE: D1
example : verdict (ins "rcp" ["rn", "f64"] [sel "%vd" 1, r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- rcp-vector
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%vb"]) = .invalid := by decide +kernel
-- rcp-bucket
example : verdict (ins "rcp" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- rcp-special-register
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- rcp-special-bits-register
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- rcp-one-operand
example : verdict (ins "rcp" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- rcp-three-operands
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-address-operand
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- rcp-variable
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- rcp-function: STRICTER
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- rcp-kernel: STRICTER
example : verdict (ins "rcp" ["rn", "f64"] [r "%fd", r "k"]) = .invalid := by decide +kernel
-- rcp-f64-directed-function
example : verdict (ins "rcp" ["rm", "f64"] [r "%fd", r "inc"]) = .invalid := by decide +kernel
-- rcp-pred-modifier: STRICTER
example : verdict (ins "rcp" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rcp-guard
example : verdict (ins "rcp" ["approx", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- rcp-negated-guard
example : verdict (ins "rcp" ["rn", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel
-- rcp-approx-ftz-f64-bits: PART: 9.7.3.14
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- rcp-approx-ftz-f64-integer
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- rcp-approx-ftz-f64-constant: PART
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", dec 2.0])
    = .undefined := by decide +kernel
-- rcp-approx-ftz-f64-component: PART
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [sel "%vd" 0, r "%fd"])
    = .undefined := by decide +kernel
-- rcp-cc
example : verdict (ins "rcp" ["rn", "cc", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel

/-! ### What a form needs

`rcp.approx.f32` is "supported on all target architectures". "`rcp.rnd.f32` requires
`sm_20` or higher", and so does `rcp.f64` rounded in another mode than to nearest; each
names a feature. With a table that has the rule of the spec, the check of a module
decides by it. (`ptxas` of CUDA 13.2 has no target below `sm_75`, so there is no probe.) -/

def tableRcp : FeatureTable := fun f =>
  if f == PTX.Instructions.Rcp.roundedFeature || f == PTX.Instructions.Rcp.directedFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 20 }]
  else table f

def rcpOn (sm : Nat) (mods : List String) (name : String) : Bool :=
  (check tableRcp PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", reg f64 "%fd", ins "rcp" mods [r name, r name], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (rcpOn 13 ["approx", "f32"] "%f", rcpOn 13 ["rn", "f32"] "%f",
    rcpOn 20 ["rn", "f32"] "%f") = (true, false, true) := by decide +kernel
example : (rcpOn 13 ["rn", "f64"] "%fd", rcpOn 13 ["rz", "f64"] "%fd",
    rcpOn 20 ["rz", "f64"] "%fd") = (true, false, true) := by decide +kernel

/-! ### What the rounded forms compute

The operand and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of `rcp.rnd{.ftz}.f32` of an encoding; `none` for a NaN. -/
def single (m : RoundingMode) (ftz : Bool) (a : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match Rcp.valueOf fmt m ftz (fmt.decodeNat a) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for `rcp.rnd.f64`. -/
def double (m : RoundingMode) (a : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match Rcp.valueOf fmt m false (fmt.decodeNat a) with
  | .nan => none
  | v    => fmt.encode? v

-- One rounding of the exact reciprocal: `1/2` is exact; `1/3` is between two numbers, and
--   the modes choose.
example : [single .rn false 0x40000000, single .rn false 0x40400000,
    single .rz false 0x40400000, single .rm false 0x40400000, single .rp false 0x40400000,
    single .rm false 0xc0400000]
  = [some 0x3f000000, some 0x3eaaaaab, some 0x3eaaaaaa, some 0x3eaaaaaa, some 0x3eaaaaab,
     some 0xbeaaaaab] := by decide +kernel

-- Zeros, infinities and NaN: the reciprocal of a zero is the infinity of its sign, and
--   the other way round.
example : [single .rn false 0x00000000, single .rn false 0x80000000,
    single .rn false 0x7f800000, single .rn false 0xff800000, single .rn false 0x7fc00000]
  = [some 0x7f800000, some 0xff800000, some 0x00000000, some 0x80000000, none] := by
  decide +kernel

-- The ends of the format. The reciprocal of the smallest number is beyond the format: an
--   infinity, or the largest number when rounding toward zero. `0x00200000` is `2^-128`,
--   whose reciprocal is just beyond. The reciprocal of the largest number is subnormal.
example : [single .rn false 0x00000001, single .rz false 0x00000001,
    single .rn false 0x00200000, single .rz false 0x00200000, single .rn false 0x00200001,
    single .rn false 0x7f7fffff]
  = [some 0x7f800000, some 0x7f7fffff, some 0x7f800000, some 0x7f7fffff, some 0x7f7ffff8,
     some 0x00200000] := by decide +kernel

-- `.ftz`: a subnormal operand is a zero, so the result is an infinity; a subnormal result
--   is a zero. `0x7e800000` is `2^126`, whose reciprocal is the smallest normal number;
--   that of the next number is below it.
example : [single .rn true 0x00000001, single .rn true 0x80000001,
    single .rn true 0x7f7fffff, single .rn true 0x7e800000, single .rn true 0x7e800001]
  = [some 0x7f800000, some 0xff800000, some 0x00000000, some 0x00800000, some 0x00000000] := by
  decide +kernel

-- Double precision.
example : [double .rn 0x4008000000000000, double .rn 0x0000000000000000,
    double .rn 0x0000000000000001, double .rn 0x7ff8000000000000]
  = [some 0x3fd5555555555555, some 0x7ff0000000000000, some 0x7ff0000000000000, none] := by
  decide +kernel

/-! ### Which results `rcp.approx.f32` allows -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Rcp.allowed fmt ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `1/3` lies between `0x3eaaaaaa` and `0x3eaaaaab`: both are within one unit, the numbers
--   next to them are not, nor is the result with the other sign, nor a NaN.
example : among false 0x40400000 [0x3eaaaaa9, 0x3eaaaaaa, 0x3eaaaaab, 0x3eaaaaac, 0xbeaaaaab,
    0x7fc00000] = [false, true, true, false, false, false] := by decide +kernel

-- `1/2` is a power of two: the numbers below it are half as far apart as those above. One
--   unit at `1/2` reaches the number above and two numbers below.
example : among false 0x40000000 [0x3efffffd, 0x3efffffe, 0x3effffff, 0x3f000000, 0x3f000001,
    0x3f000002] = [false, true, true, true, true, false] := by decide +kernel

-- The table of the spec: for an infinity the zero of its sign, for a zero the infinity
--   of its sign, for a NaN any NaN.
example : among false 0x7f800000 [0x00000000, 0x80000000, 0x00000001] = [true, false, false] := by
  decide +kernel
example : among false 0x80000000 [0xff800000, 0x7f800000, 0xff7fffff] = [true, false, false] := by
  decide +kernel
example : among false 0x7fc00000 [0x7fffffff, 0xffc00001, 0x7f800000, 0x00000000]
    = [true, true, false, false] := by decide +kernel

-- Beyond the format the result is the infinity. For `2^-128` the reciprocal is `2^128`,
--   one unit above the largest number: the infinity and the two largest numbers are
--   within one unit of it.
example : among false 0x00000001 [0x7f800000, 0x7f7fffff, 0xff800000] = [true, false, false] := by
  decide +kernel
example : among false 0x00200000 [0x7f800000, 0x7f7fffff, 0x7f7ffffe, 0x7f7ffffd]
    = [true, true, true, false] := by decide +kernel

-- The reciprocal of the largest number is a little above the subnormal `0x00200000`.
--   Without `.ftz` that number and the next are allowed. With `.ftz` no subnormal number
--   is a result, and the zero of the same sign is.
example : among false 0x7f7fffff [0x00200000, 0x00200001, 0x001fffff, 0x00000000]
    = [true, true, false, false] := by decide +kernel
example : among true 0x7f7fffff [0x00000000, 0x80000000, 0x00200000, 0x00800000]
    = [true, false, false, false] := by decide +kernel

-- `.ftz` at the smallest normal number, the reciprocal of `2^126`: that number and the
--   next are allowed, and a zero, because the subnormal number below is within one unit.
--   A subnormal operand is a zero, and the result the infinity.
example : among true 0x7e800000 [0x00800000, 0x00800001, 0x007fffff, 0x00000000]
    = [true, true, false, true] := by decide +kernel
example : among true 0x00000001 [0x7f800000, 0x7f7fffff, 0xff800000] = [true, false, false] := by
  decide +kernel

/-! ### Where the sets of floating-point `div` were narrowed

The review of floating-point `div` (9.7.3.8) narrowed its sets where they allowed a subnormal
result with `.ftz`, a result of the wrong sign next to zero, or a number where the exact
result is an infinity. The set of `rcp.approx` allows none of the three, and these are the
witnesses. Every result of the device recorded in `Tests/Instructions/RcpResults.lean` and
`Tests/Instructions/RcpVectors.lean` is in the set. -/

-- `.ftz`: the reciprocal of `2^127` is the subnormal `2^-127` (`0x00400000`). Without
--   `.ftz` it is the one allowed number besides its neighbours; with `.ftz` no subnormal
--   number is allowed, only the zero of its sign, and not the smallest normal number.
example : among false 0x7f000000 [0x00400000, 0x003fffff, 0x00400001, 0x00000000, 0x00800000]
    = [true, true, true, false, false] := by decide +kernel
example : among true 0x7f000000 [0x00000000, 0x00400000, 0x003fffff, 0x80000000, 0x00800000]
    = [true, false, false, false, false] := by decide +kernel
-- `.ftz` and a subnormal operand of either sign: the infinity of its sign, nothing else.
example : among true 0x807fffff [0xff800000, 0x7f800000, 0xff7fffff, 0x80000000]
    = [true, false, false, false] := by decide +kernel

-- The sign next to zero: the reciprocal of `-2^127` is `-2^-127`. Neither the number of the
--   other sign nor a zero of either sign is allowed without `.ftz`; with `.ftz` the zero of
--   the operand's sign is, and not the other.
example : among false 0xff000000 [0x80400000, 0x00400000, 0x80000000, 0x00000000, 0x80000001]
    = [true, false, false, false, false] := by decide +kernel
example : among true 0xff000000 [0x80000000, 0x00000000, 0x80400000, 0x00400000]
    = [true, false, false, false] := by decide +kernel
-- The largest negative number: its reciprocal is just below `-2^-128` in size.
example : among false 0xff7fffff [0x80200000, 0x80200001, 0x00200000, 0x80000000, 0x00000000]
    = [true, true, false, false, false] := by decide +kernel

-- An exact infinity: the reciprocal of a zero is the infinity of its sign (the table of the
--   section), not the largest number nor the other infinity.
example : among false 0x00000000 [0x7f800000, 0x7f7fffff, 0xff800000, 0x7fc00000]
    = [true, false, false, false] := by decide +kernel
example : among true 0x80000000 [0xff800000, 0xff7fffff, 0x7f800000] = [true, false, false] := by
  decide +kernel

/-! ### The oracle chooses the approximate result

```
0  mov.f32 %a, 0f40400000     // 3
1  rcp.approx.f32 %d, %a      // asks the oracle
2  rcp.rn.f32 %e, %a          // asks nothing
```

The step takes the answer as it comes. That an answer which is not allowed is no
behaviour is the law `Rcp.not_behaves_exec_approx`. -/

def kernelRcp : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x40400000)],
   ins "rcp" ["approx", "f32"] [r "%d", r "%a"],
   ins "rcp" ["rn", "f32"] [r "%e", r "%a"], ret]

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
  ((link PTX.Instructions.decoder (modOf [kernel kernelRcp])).toOption.bind fun m =>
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
-- Either of the two allowed results can be the answer.
example : withOracle [0x3eaaaaab] 1 = some (.inr (some 0x3eaaaaab, none, [])) := by decide +kernel
example : withOracle [0x3eaaaaaa] 1 = some (.inr (some 0x3eaaaaaa, none, [])) := by decide +kernel
-- The rounded form has one result and asks nothing: the next answer stays.
example : withOracle [0x3eaaaaaa, 5] 2 = some (.inr (some 0x3eaaaaaa, some 0x3eaaaaab, [5])) := by
  decide +kernel

end PTX.Tests.Instructions.Rcp
