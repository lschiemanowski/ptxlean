module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for mixed-precision `mul`

What the decoder of `PTXLean/Instructions/MulMixed.lean` says, with one example for each
probe on mixed-precision `mul` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); the reason of each kind of
refusal; when the instruction is available; and what it computes.

Every form of the section is from PTX 9.4, which the `ptxas` of CUDA 13.2 does not know: it
rejects every one of them, and what is said of them here follows the spec alone (`NEWER`,
and `PART` for the forms that are refused by name). No form is run on a device.
-/

namespace PTX.Tests.Instructions.MulMixed

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- mulm-down-bf16: NEWER: in the spec from PTX 9.4 (9.7.5.4); the ptxas of CUDA 13.2 does not know it
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- mulm-down-bf16-component: NEWER
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [sel "%vb" 1, sel "%vd" 0, sel "%vd" 1])
    = .accepted := by decide +kernel
-- mulm-down-bf16-guard: NEWER
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"] (gd "%p"))
    = .accepted := by decide +kernel
-- mulm-down-bf16-guarded-component: NEWER: a guarded write to a component (D1)
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [sel "%vb" 0, r "%bd", r "%bd"] (gd "%p"))
    = .undefined := by decide +kernel
-- mulm-down-f16: PART: the section does not say what `.ftz` does here
example : verdict (ins "mul" ["ftz", "rz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- mulm-down-f16-register: PART
example : verdict (ins "mul" ["ftz", "rz", "f16x2", "f32x2", "f32x2"] [r "%hx", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- mulm-convert-bf16: PART: the section gives no rounding for the conversion of `c` nor for the product
example : verdict (ins "mul" ["bf16x2", "bf16x2", "f16x2"] [r "%br", r "%br", r "%hx"])
    = .undefined := by decide +kernel
-- mulm-convert-f16: PART
example : verdict (ins "mul" ["f16x2", "f16x2", "bf16x2"] [r "%hx", r "%hx", r "%br"])
    = .undefined := by decide +kernel
-- mulm-convert-f16-bits: PART
example : verdict (ins "mul" ["f16x2", "f16x2", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- mulm-convert-bf16-half-register: data of `.bf16x2` is held in a `.b32` register (5.2.3)
example : verdict (ins "mul" ["bf16x2", "bf16x2", "f16x2"] [r "%hx", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- mulm-down-f16-add-order: the order of mixed-precision `add`, `.rz.ftz`; this section has `.ftz.rz`
example : verdict (ins "mul" ["rz", "ftz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-f16-no-ftz
example : verdict (ins "mul" ["rz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-f16-rn
example : verdict (ins "mul" ["ftz", "rn", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-f16-unrounded
example : verdict (ins "mul" ["ftz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-ftz
example : verdict (ins "mul" ["ftz", "rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-rn
example : verdict (ins "mul" ["rn", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-unrounded
example : verdict (ins "mul" ["bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-sat
example : verdict (ins "mul" ["rz", "sat", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-satfinite
example : verdict (ins "mul" ["rz", "satfinite", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-order
example : verdict (ins "mul" ["bf16x2", "f32x2", "f32x2", "rz"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-rounding-twice
example : verdict (ins "mul" ["rz", "rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-pred-modifier
example : verdict (ins "mul" ["rz", "pred", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-approx
example : verdict (ins "mul" ["approx", "rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-wide-destination
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-half-register
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%hx", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-narrow-source
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-constant
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- mulm-down-bf16-bucket
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [.atom .bucket, r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-down-bf16-two-operands
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-convert-rounded
example : verdict (ins "mul" ["rn", "bf16x2", "bf16x2", "f16x2"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- mulm-convert-rz
example : verdict (ins "mul" ["rz", "f16x2", "f16x2", "bf16x2"] [r "%hx", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- mulm-convert-ftz
example : verdict (ins "mul" ["ftz", "f16x2", "f16x2", "bf16x2"] [r "%hx", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- mulm-convert-swapped
example : verdict (ins "mul" ["bf16x2", "f16x2", "bf16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- mulm-convert-same
example : verdict (ins "mul" ["f16x2", "f16x2", "f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- mulm-up: the conversion up of mixed-precision `add` (9.7.5.1); `mul` has none
example : verdict (ins "mul" ["rn", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-four-types
example : verdict (ins "mul" ["rz", "bf16x2", "f32x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulm-single-three-types
example : verdict (ins "mul" ["rn", "f32", "f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- mulm-alternate-formats: PART: `mul` on the alternate formats (9.7.6.3), an instruction of its own
example : verdict (ins "mul" ["rn", "e5m2x4", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel

/-! ### The reasons

Each refusal names what is wrong with the form. -/

open PTX.Instructions in
/-- The reason the decoder gives for refusing an instruction, or `""` if it accepts it. -/
def reason (mods : List String) (types : List DataType) (guarded : Bool := false) : String :=
  let i : LInstr :=
    { opcode := "mul", mods := mods, guarded := guarded,
      operands := types.zipIdx.map fun (t, k) => .atom (.reg ⟨k, ⟨t, 1⟩⟩) }
  match MulMixed.decode i with
  | .error (.invalid why) => why
  | .error (.unsupported why) => why
  | _ => ""

example : [reason ["ftz", "rz", "f16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["bf16x2", "bf16x2", "f16x2"] [b32, b32, b32],
    reason ["f16x2", "f16x2", "bf16x2"] [b32, b32, b32],
    reason ["rz", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64]]
  = ["mul.ftz.rz.f16x2.f32x2.f32x2: the section does not say what .ftz flushes, the \
      single-precision inputs or also the half-precision results",
     "mul.bf16x2.bf16x2.f16x2: the section gives no rounding for the conversion of c to the \
      type of d, nor for the product",
     "mul.f16x2.f16x2.bf16x2: the section gives no rounding for the conversion of c to the \
      type of d, nor for the product",
     ""] := by decide +kernel

example : [reason ["rz", "ftz", "f16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rz", "f16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rn", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rn", "bf16x2", "bf16x2", "f16x2"] [b32, b32, b32],
    reason ["ftz", "rz", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rz", "sat", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rz", "satfinite", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["approx", "rz", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rz", "rz", "bf16x2", "f32x2", "f32x2"] [b32, b64, b64],
    reason ["rz", "bf16x2", "f32x2", "f32x2"] [b64, b64, b64],
    reason ["rn", "f32x2", "f16x2", "f32x2"] [b64, b32, b64],
    reason ["rz", "bf16x2", "f32x2", "f32x2", "f32x2"] [b32, b64, b64]]
  = ["mul: the modifiers are not in the order of the syntax: .ftz, .rz, the types",
     "mul: the conversion down to .f16x2 has .ftz",
     "mul: the conversion down from .f32x2 is rounded toward zero, .rz",
     "mul: no rounding modifier goes with a conversion of c to the type of d",
     "mul: .ftz goes with the conversion down to .f16x2 only",
     "mul: mixed-precision mul has no .sat",
     "mul: .satfinite goes with the alternate formats only",
     "mul: .approx is not a modifier of mixed-precision mul",
     "mul: a modifier twice",
     "mul: an operand does not fit the types",
     "mul: three types that do not go together",
     "mul: mixed-precision mul names exactly three types"] := by decide +kernel

-- Which `mul` is this file's: three types or more, not all of them alternate formats. One
--   or two types are floating-point, half-precision or integer `mul`'s.
open PTX.Instructions in
example : ([["rz", "bf16x2", "f32x2", "f32x2"], ["bf16x2", "bf16x2", "f16x2"],
      ["rn", "f32", "f32", "f32"], ["e5m2x4", "e4m3x4", "f16x2"],
      ["rn", "e5m2x4", "e4m3x4", "e4m3x4"], ["rn", "f32"], ["bf16x2"], ["f32", "f16"],
      ["lo", "u32"]].map fun mods => MulMixed.claims { opcode := "mul", mods })
    = [true, true, true, true, false, false, false, false, false] := by decide +kernel

/-! ### Versions and targets

The forms are from PTX 9.4 and are "supported on following family-specific architectures:
`sm_107f` or higher in the same family", with the feature table of the instruction set
(`Instructions/Features.lean`, `Mixed.packedSince`). -/

def availableOn (version : Version) (arch : Arch) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    { modOf [kernel [reg b32 "%br", reg b64 "%bd",
        ins "mul" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"], ret]]
        version with target := { arch } }).toOption.isSome

-- From PTX 9.4 on `sm_107f`, `sm_107a` and higher targets of the family.
example : (availableOn ⟨9, 4⟩ ⟨107, .f⟩, availableOn ⟨9, 5⟩ ⟨107, .a⟩) = (true, true) := by decide +kernel
-- Not before PTX 9.4, not on `sm_107` without the suffix, not on `sm_100f` (below it in the
-- family), not on `sm_120f` (another family), not on the RTX 5090's `sm_120`.
example : (availableOn ⟨9, 3⟩ ⟨107, .f⟩, availableOn ⟨9, 4⟩ ⟨107, .base⟩, availableOn ⟨9, 4⟩ ⟨100, .f⟩,
    availableOn ⟨9, 4⟩ ⟨120, .f⟩, availableOn ⟨9, 4⟩ ⟨120, .base⟩)
    = (false, false, false, false, false) := by decide +kernel

/-! ### What the instruction computes

Element 0 is in the low bits. Each element is the exact product of two singles, rounded
once toward zero to `.bf16`; `none` where an element is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of the result for two `.f32x2` operands, or `none` where an element is a
NaN. -/
def out (a c : Nat) : Option Nat :=
  let vs := MulMixed.values (BitVec.ofNat 64 a) (BitVec.ofNat 64 c)
  match formatOf bf16x2 with
  | some fmt =>
    if vs.any (·.isNaN) then none
    else (vs.mapM fmt.encode?).map fun ns => (packed bf16x2 ns).toNat
  | none => none

-- `1 · 1` and `2 · 3`; `(1 + 2^-8) · 1`, which is not a number of `.bf16`, cut to 1, and its
--   negative to -1; `(1 - 2^-24)^2`, just below 1, cut to `1 - 2^-8` (rounded to nearest it
--   would be 1, and so would `1 - 2^-23`, which rounding it to single precision first, to
--   nearest, gives), beside the largest
--   single times 2, the largest `.bf16` number and not an infinity; `-0 · 1` is `-0`, beside
--   minus the largest single times 2; `2^-126 · 2^-2 = 2^-128`, a subnormal number of
--   `.bf16`, kept, beside `-2^-126 · 2^-10`, below the smallest one and cut to `-0`; an
--   infinity times 2, beside 1; an infinity times 0 is a NaN.
example : [out 0x400000003f800000 0x404000003f800000,
    out 0xbf8080003f808000 0x3f8000003f800000,
    out 0x7f7fffff3f7fffff 0x400000003f7fffff,
    out 0xff7fffff80000000 0x400000003f800000,
    out 0x8080000000800000 0x3a8000003e800000,
    out 0x3f8000007f800000 0x3f80000040000000,
    out 0x7f8000007f800000 0x0000000040000000]
  = [some 0x40c03f80, some 0xbf803f80, some 0x7f7f3f7f, some 0xff7f8000, some 0x80000020,
     some 0x3f807f80, none] := by decide +kernel

end PTX.Tests.Instructions.MulMixed
