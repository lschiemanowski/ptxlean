module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for mixed-precision `add`

What the decoder of `PTXLean/Instructions/AddMixed.lean` says, with one example for each
probe on mixed-precision `add` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes `add-mixed-precision`
and `add-mixed-precision-rounded` have their examples in `Tests/Instructions/Add.lean`);
when the instruction is available; what it computes, also on the packed types; and a
kernel in which the oracle chooses a NaN. The results are compared with an RTX 5090 in
`Tests/Instructions/AddMixedResults.lean` (by the kernel) and
`Tests/Instructions/AddMixedGpu.lean` (by the evaluator).
-/

namespace PTX.Tests.Instructions.AddMixed

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### Forms

The forms on packed types are from PTX 9.4, which the `ptxas` of CUDA 13.2 does not know:
it rejects every one of them, and what is said of them here follows the spec alone
(`NEWER`). -/

-- addm-rz
example : verdict (ins "add" ["rz", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-rm
example : verdict (ins "add" ["rm", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-rp
example : verdict (ins "add" ["rp", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-sat
example : verdict (ins "add" ["rn", "sat", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-unrounded-sat: without a rounding modifier
example : verdict (ins "add" ["sat", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-bf16
example : verdict (ins "add" ["rn", "f32", "bf16"] [r "%f", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- addm-bf16-sat-last: the example of the spec, with `.sat` after the types
example : verdict (ins "add" ["rz", "f32", "bf16", "sat"] [r "%f", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- addm-bf16-unrounded
example : verdict (ins "add" ["f32", "bf16"] [r "%f", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- addm-bf16-f16-register
example : verdict (ins "add" ["rn", "f32", "bf16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-f16-bits-register
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- addm-ftz
example : verdict (ins "add" ["rn", "ftz", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-cc
example : verdict (ins "add" ["rn", "cc", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-types-swapped
example : verdict (ins "add" ["rn", "f16", "f32"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-operands-swapped
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%f", r "%fh"])
    = .invalid := by decide +kernel
-- addm-two-halves
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addm-two-singles
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addm-u16-register
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%h", r "%f"])
    = .invalid := by decide +kernel
-- addm-u32-register
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- addm-u32-destination
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%r", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-double-register
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fd"])
    = .invalid := by decide +kernel
-- addm-bits-registers
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%br", r "%fh", r "%br"])
    = .accepted := by decide +kernel
-- addm-constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", dec 1.0])
    = .accepted := by decide +kernel
-- addm-hex-constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- addm-double-constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .accepted := by decide +kernel
-- addm-integer-constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", n 1])
    = .invalid := by decide +kernel
-- addm-half-constant: the 16-bit operand is not a constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", dec 1.0, r "%f"])
    = .invalid := by decide +kernel
-- addm-half-hex-constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", .atom (.imm (.f32Bits 0x3f800000)), r "%f"])
    = .invalid := by decide +kernel
-- addm-component-source
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", sel "%vh" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- addm-bf16-component-source
example : verdict (ins "add" ["rn", "f32", "bf16"] [r "%f", sel "%vh" 0, r "%f"])
    = .accepted := by decide +kernel
-- addm-component-destination
example : verdict (ins "add" ["rn", "f32", "f16"] [sel "%vb" 0, r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-unrounded-component-destination
example : verdict (ins "add" ["f32", "bf16"] [sel "%vf" 2, r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- addm-guarded-component: DEVICE: a guarded write to a component (D1)
example : verdict (ins "add" ["rn", "f32", "f16"] [sel "%vb" 0, r "%fh", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- addm-sat-component: DEVICE: `.sat` with a component as destination does not clamp (D2)
example : verdict (ins "add" ["rn", "sat", "f32", "f16"] [sel "%vb" 1, r "%fh", r "%f"])
    = .undefined := by decide +kernel
-- addm-half-component-source
example : verdictH (ins "add" ["rn", "f32", "f16"] [r "%f", sel "%vfh" 1, sel "%vf" 3])
    = .accepted := by decide +kernel
-- addm-packed-half-register
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%hx", r "%f"])
    = .invalid := by decide +kernel
-- addm-negative-constant
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", .const (.un .neg (.float 1.5))])
    = .accepted := by decide +kernel
-- Without a guard `.sat` is refused with a component, the guard first (D1).
example : verdict (ins "add" ["rn", "sat", "f32", "f16"] [sel "%vb" 1, r "%fh", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- addm-component-wide
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", sel "%vb" 0, r "%f"])
    = .invalid := by decide +kernel
-- addm-vector
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%vh", r "%f"])
    = .invalid := by decide +kernel
-- addm-bucket
example : verdict (ins "add" ["rn", "f32", "f16"] [.atom .bucket, r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-special-register
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- addm-guard
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- addm-f64
example : verdict (ins "add" ["rn", "f64", "f16"] [r "%fd", r "%fh", r "%fd"])
    = .invalid := by decide +kernel
-- addm-f64-f32
example : verdict (ins "add" ["rn", "f64", "f32"] [r "%fd", r "%f", r "%fd"])
    = .invalid := by decide +kernel
-- addm-integer-type
example : verdict (ins "add" ["rn", "u32", "f16"] [r "%r", r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- addm-rounding-twice
example : verdict (ins "add" ["rn", "rn", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "add" ["rn", "sat", "sat", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-modifier-order: STRICTER: the order of the syntax, `{.rnd}{.sat}` and then the types
--   (or `.sat` last, as in the example of the spec)
example : verdict (ins "add" ["f32", "sat", "f16", "rn"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-rounding-after-types: STRICTER
example : verdict (ins "add" ["f32", "f16", "rn"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-sat-before-rounding: STRICTER
example : verdict (ins "add" ["sat", "rn", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-sat-between-types: STRICTER
example : verdict (ins "add" ["rn", "f32", "sat", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-sat-last-rounding-last: STRICTER
example : verdict (ins "add" ["sat", "f32", "f16", "rz"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-sat-last-unrounded
example : verdict (ins "add" ["f32", "f16", "sat"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- addm-sat-last-twice: STRICTER: `.sat` twice, also after the types
example : verdict (ins "add" ["rz", "f32", "bf16", "sat", "sat"] [r "%f", r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- addm-pred-modifier: STRICTER: `.pred` as a modifier
example : verdict (ins "add" ["rn", "pred", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-function: STRICTER: a function as a source
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "inc"])
    = .invalid := by decide +kernel
-- addm-kernel: STRICTER
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "k"])
    = .invalid := by decide +kernel
-- addm-two-operands
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh"]) = .invalid := by decide +kernel
-- addm-three-types
example : verdict (ins "add" ["rn", "f32", "f16", "f32"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addm-packed-narrow
example : verdict (ins "add" ["rn", "f32", "f16x2"] [r "%f", r "%br", r "%f"])
    = .invalid := by decide +kernel
-- addm-packed-wide
example : verdict (ins "add" ["rn", "f32x2", "f16x2"] [r "%bd", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-up: NEWER: in the spec from PTX 9.4 (9.7.5.1); the ptxas of CUDA 13.2 does not know it
example : verdict (ins "add" ["rn", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- addm-packed-up-bf16: NEWER
example : verdict (ins "add" ["f32x2", "bf16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- addm-packed-up-rp: NEWER
example : verdict (ins "add" ["rp", "f32x2", "bf16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- addm-packed-up-component: NEWER
example : verdict (ins "add" ["rm", "f32x2", "f16x2", "f32x2"] [sel "%vd" 1, sel "%vb" 0, sel "%vd" 0])
    = .accepted := by decide +kernel
-- addm-packed-up-guarded-component: NEWER: a guarded write to a component (D1)
example : verdict (ins "add" ["rm", "f32x2", "f16x2", "f32x2"] [sel "%vd" 1, r "%br", r "%bd"] (gd "%p"))
    = .undefined := by decide +kernel
-- addm-packed-up-guard
example : verdict (ins "add" ["rn", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", r "%bd"] (gd "%p"))
    = .accepted := by decide +kernel
-- addm-packed-down: PART: the section does not say what `.ftz` does here
example : verdict (ins "add" ["rz", "ftz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- addm-packed-down-bf16: NEWER
example : verdict (ins "add" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- addm-packed-down-rn
example : verdict (ins "add" ["rn", "ftz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-down-no-ftz
example : verdict (ins "add" ["rz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-down-bf16-ftz
example : verdict (ins "add" ["rz", "ftz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-down-bf16-rn
example : verdict (ins "add" ["rn", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-down-bf16-unrounded
example : verdict (ins "add" ["bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-down-registers
example : verdict (ins "add" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-up-sat
example : verdict (ins "add" ["rn", "sat", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- The reason for `.sat` with a packed type is `.sat` (review round 1).
def packedSat : LInstr :=
  { opcode := "add", mods := ["rn", "sat", "f32x2", "f16x2", "f32x2"],
    operands := [b64, b32, b64].zipIdx.map fun (t, k) => .atom (.reg ⟨k, ⟨t, 1⟩⟩) }

open PTX.Instructions in
example : (match AddMixed.parsePacked packedSat with
      | .error (.invalid why) => why
      | _ => "") = "add: .sat does not go with the packed types" := by decide +kernel
-- addm-packed-up-ftz
example : verdict (ins "add" ["rn", "ftz", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-up-registers
example : verdict (ins "add" ["rn", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-up-constant
example : verdict (ins "add" ["rn", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- addm-packed-up-order
example : verdict (ins "add" ["f32x2", "f16x2", "f32x2", "rn"] [r "%bd", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- addm-packed-four-types
example : verdict (ins "add" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .invalid := by decide +kernel

-- An `add` with two types of which none is one of this section, such as `.cc` with `.pred`
--   and `.u32` (found in the review of `add.cc`; `ptxas` takes that one, `.pred` being a
--   modifier to it, which the unit of `add.cc` decides), or `.s32` and `.u32`: invalid, and the
--   reason says so, not that `.cc` does not go with a floating-point type. The same with
--   three such types.
open PTX.Instructions in
example : ((match AddMixed.parse { opcode := "add", mods := ["cc", "pred", "u32"] } with
      | .error (.invalid why) => why
      | _ => ""),
    (match AddMixed.parsePacked { opcode := "add", mods := ["u32", "s32", "b32"] } with
      | .error (.invalid why) => why
      | _ => ""))
    = ("add: two types, and none of them a type of mixed precision",
       "add: more than two types, and none of them a type of mixed precision") := by
  decide +kernel
-- addm-cc-two-integer-types
example : verdict (ins "add" ["cc", "s32", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### The alternate formats

`add` on the alternate formats (9.7.6.1) is an instruction of its own that names two types
as well. It is from PTX 9.4, which the `ptxas` of CUDA 13.2 does not know: it rejects
every one of these, and what is said here follows the spec alone. -/

-- adda-example: NEWER: the example of the spec; in the spec from PTX 9.4 (9.7.6.1); the ptxas of CUDA 13.2 does not know it
example : verdict (ins "add" ["rn", "e5m2x4", "e4m3x4", "satfinite"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- adda-plain: NEWER
example : verdict (ins "add" ["rn", "e5m2x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- adda-unrounded: NEWER
example : verdict (ins "add" ["e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- adda-e2m1x4: NEWER: four numbers of 4 bits in a `.b16` register
example : verdict (ins "add" ["rn", "e4m3x4", "e2m1x4"] [r "%br", r "%bh", r "%br"])
    = .accepted := by decide +kernel
-- adda-e2m1p4x4: NEWER
example : verdict (ins "add" ["rn", "e4m3x4", "e2m1p4x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- adda-component: NEWER
example : verdict (ins "add" ["rn", "e5m2x4", "ue8m0x4"] [sel "%vb" 0, sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- adda-e2m1x4-wide
example : verdict (ins "add" ["rn", "e4m3x4", "e2m1x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- adda-narrow
example : verdict (ins "add" ["rn", "e5m2x4", "e4m3x4"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- adda-u32-register
example : verdict (ins "add" ["rn", "e5m2x4", "e4m3x4"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- adda-wide-component
example : verdict (ins "add" ["rn", "e5m2x4", "e4m3x4"] [r "%br", sel "%vd" 0, r "%br"])
    = .invalid := by decide +kernel
-- adda-rz
example : verdict (ins "add" ["rz", "e5m2x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- adda-sat
example : verdict (ins "add" ["rn", "sat", "e5m2x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- adda-result-type
example : verdict (ins "add" ["rn", "e3m2x4", "e4m3x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- adda-constant
example : verdict (ins "add" ["rn", "e5m2x4", "e4m3x4"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- adda-satfinite-f32: `.satfinite` goes with the alternate formats only
example : verdict (ins "add" ["rn", "satfinite", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- adda-satfinite-u32
example : verdict (ins "add" ["satfinite", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- adda-satfinite-mixed
example : verdict (ins "add" ["rn", "satfinite", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

`add.f32.f16` and `add.f32.bf16` are from PTX 8.6 and require `sm_100`. Each form names a
feature of its own, by the name `ptxas` gives it. With a table that has the rule of the
spec, the check of a module decides as `ptxas` does. -/

example : (PTX.Instructions.AddMixed.feature f16, PTX.Instructions.AddMixed.feature bf16)
    = (⟨"add.f32.f16"⟩, ⟨"add.f32.bf16"⟩) := by decide +kernel

def tableMixed : FeatureTable := fun f =>
  if f == PTX.Instructions.AddMixed.feature f16 || f == PTX.Instructions.AddMixed.feature bf16 then
    some [{ since := ⟨8, 6⟩, rule := .atLeast 100 }]
  else table f

def mixedOn (version : Version) (sm : Nat) (narrow : String) : Bool :=
  (check tableMixed PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", reg b16 "%h",
      ins "add" ["rn", "f32", narrow] [r "%f", r "%h", r "%f"], ret]] version sm)).toOption.isSome

-- addm-target, and the target of the other probes
example : (mixedOn ⟨9, 2⟩ 100 "f16", mixedOn ⟨8, 6⟩ 100 "bf16", mixedOn ⟨9, 2⟩ 120 "f16")
    = (true, true, true) := by decide +kernel
-- addm-target-lower, addm-target-lower-bf16: TARGET: `sm_100` or higher
example : (mixedOn ⟨9, 2⟩ 90 "f16", mixedOn ⟨9, 2⟩ 90 "bf16") = (false, false) := by
  decide +kernel
-- Before PTX 8.6 (`ptxas`: "requires PTX ISA .version 8.6 or later").
example : (mixedOn ⟨8, 5⟩ 100 "f16", mixedOn ⟨8, 5⟩ 100 "bf16") = (false, false) := by
  decide +kernel

/-! The forms on packed types are from PTX 9.4 and are "supported on following
family-specific architectures: `sm_107f` or higher in the same family", with the feature
table of the instruction set (`Instructions/Features.lean`, `Mixed.packedSince`). -/

def packedOn (version : Version) (arch : Arch) (mods : List String) (ops : List Operand) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    { modOf [kernel [reg b32 "%br", reg b64 "%bd", ins "add" mods ops, ret]]
        version with target := { arch } }).toOption.isSome

def up : List Operand := [r "%bd", r "%br", r "%bd"]
def down : List Operand := [r "%br", r "%bd", r "%bd"]

-- From PTX 9.4 on `sm_107f`, `sm_107a` and higher targets of the family.
example : (packedOn ⟨9, 4⟩ ⟨107, .f⟩ ["rn", "f32x2", "f16x2", "f32x2"] up,
    packedOn ⟨9, 5⟩ ⟨107, .a⟩ ["f32x2", "bf16x2", "f32x2"] up,
    packedOn ⟨9, 4⟩ ⟨107, .f⟩ ["rz", "bf16x2", "f32x2", "f32x2"] down)
    = (true, true, true) := by decide +kernel
-- Not before PTX 9.4, not on `sm_107` without the suffix, not on `sm_100f` (below it in the
-- family), not on `sm_120f` (another family).
example : (packedOn ⟨9, 3⟩ ⟨107, .f⟩ ["rn", "f32x2", "f16x2", "f32x2"] up,
    packedOn ⟨9, 4⟩ ⟨107, .base⟩ ["rn", "f32x2", "f16x2", "f32x2"] up,
    packedOn ⟨9, 4⟩ ⟨100, .f⟩ ["rz", "bf16x2", "f32x2", "f32x2"] down,
    packedOn ⟨9, 4⟩ ⟨120, .f⟩ ["f32x2", "bf16x2", "f32x2"] up)
    = (false, false, false, false) := by decide +kernel

/-! ### What the instruction computes

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of `add.rnd.f32.f16` of a half-precision and a single-precision encoding;
`none` for a NaN. -/
def half (rnd : RoundingMode) (sat : Bool) (a c : Nat) : Option Nat :=
  match AddMixed.valueOf rnd sat (FloatFormat.binary16.decodeNat a)
      (FloatFormat.binary32.decodeNat c) with
  | .nan => none
  | v    => FloatFormat.binary32.encode? v

open PTX.Instructions in
/-- The same for `add.rnd.f32.bf16`. -/
def brain (rnd : RoundingMode) (sat : Bool) (a c : Nat) : Option Nat :=
  (formatOf bf16).bind fun fmt =>
    match AddMixed.valueOf rnd sat (fmt.decodeNat a) (FloatFormat.binary32.decodeNat c) with
    | .nan => none
    | v    => FloatFormat.binary32.encode? v

-- The conversion changes no value: adding zero gives the number as a single. `0x0001` is
--   the smallest half-precision number, `2^-24`; `0x03ff` the largest subnormal one;
--   `0x7bff` the largest, 65504.
example : [half .rn false 0x3c00 0x00000000, half .rn false 0x0001 0x00000000,
    half .rn false 0x03ff 0x00000000, half .rn false 0x7bff 0x00000000,
    half .rn false 0x7c00 0x3f800000, half .rn false 0xfc00 0x7f7fffff]
  = [some 0x3f800000, some 0x33800000, some 0x387fc000, some 0x477fe000, some 0x7f800000,
     some 0xff800000] := by decide +kernel

-- One rounding of the exact sum, in single precision: `1 + 2^-24` is halfway between 1
--   and the next number. To nearest it is 1, the even one; only toward plus infinity it is
--   the next number. `(1 + 2^-23) + 2^-24` is halfway again, and the even neighbour is
--   above.
example : [half .rn false 0x3c00 0x3f800000, half .rn false 0x0001 0x3f800000,
    half .rz false 0x0001 0x3f800000, half .rm false 0x0001 0x3f800000,
    half .rp false 0x0001 0x3f800000, half .rn false 0x0001 0x3f800001]
  = [some 0x40000000, some 0x3f800000, some 0x3f800000, some 0x3f800000, some 0x3f800001,
     some 0x3f800002] := by decide +kernel

-- Zeros: `-0 + 0` is `+0`, two zeros of one sign keep it, and a sum that is exactly zero
--   is `-0` when rounding toward minus infinity. The largest half-precision number is
--   far below the last place of the largest single. Subnormal numbers are numbers:
--   `2^-24 + 2^-149` rounds to `2^-24`.
example : [half .rn false 0x8000 0x00000000, half .rn false 0x8000 0x80000000,
    half .rm false 0x3c00 0xbf800000, half .rn false 0x7bff 0x7f7fffff,
    half .rn false 0x0001 0x00000001]
  = [some 0x00000000, some 0x80000000, some 0x80000000, some 0x7f7fffff, some 0x33800000] := by
  decide +kernel

-- NaNs: infinity minus infinity, and a NaN in either operand.
example : [half .rn false 0x7c00 0xff800000, half .rn false 0x7e00 0x3f800000,
    half .rn false 0x7c01 0x00000000, half .rn false 0x3c00 0x7fc00000]
  = [none, none, none, none] := by decide +kernel

-- `.sat`: the range from 0 to 1, and `+0` for a NaN, for `-0` and for everything negative.
example : [half .rn true 0x3a00 0x3f400000, half .rn true 0xbc00 0x3f000000,
    half .rn true 0x7c00 0xff800000, half .rn true 0x3400 0x3e800000,
    half .rn true 0x8000 0x80000000, half .rn true 0x7e00 0x3f800000,
    half .rn true 0xfc00 0x00000000]
  = [some 0x3f800000, some 0x00000000, some 0x00000000, some 0x3f000000, some 0x00000000,
     some 0x00000000, some 0x00000000] := by decide +kernel

-- `.bf16`: the 16 bits are the upper half of a single. `0x3f80` is 1; `0x3c00`, which is
--   1 in half precision, is `2^-7` here; `0x0001` and `0x007f` are subnormal, and their
--   sums with subnormal singles are exact.
example : [brain .rn false 0x3f80 0x3f800000, brain .rn false 0x3c00 0x00000000,
    brain .rn false 0x0001 0x00000000, brain .rn false 0x007f 0x00000001,
    brain .rn false 0x3f80 0x33800000, brain .rp false 0x3f80 0x33800000,
    brain .rn false 0x7f80 0xff800000, brain .rn false 0x7fc0 0x00000000,
    brain .rn true 0x7fc0 0x00000000, brain .rz true 0x4000 0xbf000000]
  = [some 0x40000000, some 0x3c000000, some 0x00010000, some 0x007f0001, some 0x3f800000,
     some 0x3f800001, none, none, some 0x00000000, some 0x3f800000] := by decide +kernel

-- Without a rounding modifier and with no product to fuse, the sum rounded to nearest
--   (`fused_zero`); with `.sat` clamped. Where the assembler fuses and `c` holds the exact
--   product `1 + 2^-11 + 2^-24` of a `mul.f32`, whose bits are its rounding `1 + 2^-11`,
--   the sum with `-1` is that of the exact product, `2^-11 + 2^-24`; a product with the mark
--   of another type, or of `.ftz`, is not used.
open PTX.Instructions in
def unrounded (sat : Bool) (k : Nat) (ec : Option Exact) (a c : Nat) : Option Nat :=
  let f : AddMixed.Form := ⟨.rn, false, sat, f16, .bucket, .bucket, .bucket⟩
  match AddMixed.fused f k ec (BitVec.ofNat 16 a) (BitVec.ofNat 32 c) with
  | .nan => none
  | v    => FloatFormat.binary32.encode? v

open PTX.Instructions in
def product (tag : Nat) : Option Exact :=
  some ⟨[FloatFormat.binary32.decodeNat 0x3f800800 |>.mul (FloatFormat.binary32.decodeNat 0x3f800800)], tag⟩

open PTX.Instructions in
example : [unrounded false 0 none 0x0001 0x3f800000, unrounded true 0 none 0x3c00 0x3f800000,
    unrounded false 0 (product (fusionTag f32 false)) 0xbc00 0x3f801000,
    unrounded false fuseRight (product (fusionTag f32 false)) 0xbc00 0x3f801000,
    unrounded false fuseLeft (product (fusionTag f32 false)) 0xbc00 0x3f801000,
    unrounded false fuseRight (product (fusionTag f32 true)) 0xbc00 0x3f801000,
    unrounded false fuseRight (product (fusionTag f32x2 false)) 0xbc00 0x3f801000]
  = [some 0x3f800000, some 0x3f800000, some 0x3a000000, some 0x3a000400, some 0x3a000000,
     some 0x3a000000, some 0x3a000000] := by decide +kernel

/-! ### The packed forms

Element 0 is in the low bits. Converting up, each element is the scalar `add` of its
elements; converting down to `.bf16x2`, the exact sum of two singles rounded once toward
zero. -/

open PTX.Instructions in
/-- The encoding of a packed form's result, or `none` where an element is a NaN. -/
def packedOut (f : AddMixed.Packed) (a : Nat) (c : Nat) : Option Nat :=
  let vs := AddMixed.packedValues f (BitVec.ofNat _ a) (BitVec.ofNat 64 c)
  match formatOf f.td with
  | some fmt =>
    if vs.any (·.isNaN) then none
    else (vs.mapM fmt.encode?).map fun ns => (packed f.td ns).toNat
  | none => none

open PTX.Instructions in
def upForm (rnd : RoundingMode) (n : DataType) : AddMixed.Packed :=
  ⟨false, rnd, true, n, .bucket, .bucket, .bucket⟩

open PTX.Instructions in
def downForm : AddMixed.Packed := ⟨true, .rz, true, bf16x2, .bucket, .bucket, .bucket⟩

-- Up: `1 + 1` and `2 + 3`; the tie `2^-24 + 1` to nearest and toward plus infinity, beside
--   `1 + 1`; `.bf16x2`, where `0x3f80` is 1; a NaN in one element.
example : [packedOut (upForm .rn f16x2) 0x40003c00 0x404000003f800000,
    packedOut (upForm .rn f16x2) 0x3c000001 0x3f8000003f800000,
    packedOut (upForm .rp f16x2) 0x3c000001 0x3f8000003f800000,
    packedOut (upForm .rz bf16x2) 0xc0003f80 0x404000003f800000,
    packedOut (upForm .rn f16x2) 0x7e003c00 0x3f8000003f800000]
  = [some 0x40a0000040000000, some 0x400000003f800000, some 0x400000003f800001,
     some 0x3f80000040000000, none] := by decide +kernel

-- Down to `.bf16x2`: `1 + 2^-7` is a number of `.bf16`, `1 + 2^-8` is not and is cut to 1;
--   so is `-(1 + 2^-8)` to -1; `(1 + 2^-7) - 2^-40` is below `1 + 2^-7`, which rounding it
--   to single precision first, to nearest, would give: cut once toward zero it is 1. The
--   largest single twice is the largest `.bf16` number, not an infinity; `1 - 1` is `+0`.
example : [packedOut downForm 0x3f8000003f800000 0x3b8000003c000000,
    packedOut downForm 0xbf8000003f810000 0xbb800000ab800000,
    packedOut downForm 0x3f8000007f7fffff 0xbf8000007f7fffff,
    packedOut downForm 0x7fc000003f800000 0x3f8000003f800000]
  = [some 0x3f803f81, some 0xbf803f80, some 0x00007f7f, none] := by decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.b16 %a, 0x7c00               // infinity, in half precision
1  mov.f32 %b, 0fff800000           // minus infinity
2  mov.b16 %one, 0x3c00             // 1, in half precision
3  mov.f32 %c, 0f3f800000
4  add.rn.f32.f16 %d, %a, %b        // a NaN
5  add.rn.f32.f16 %e, %one, %c      // 1 + 1
6  add.rn.sat.f32.f16 %d, %a, %b    // with `.sat` the NaN is +0, and nothing is asked
``` -/

def kernelNaN : List Stmt :=
  [reg b16 "%a", reg f32 "%b", reg b16 "%one", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["b16"] [r "%a", n 0x7c00],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0xff800000)],
   ins "mov" ["b16"] [r "%one", n 0x3c00],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "add" ["rn", "f32", "f16"] [r "%d", r "%a", r "%b"],
   ins "add" ["rn", "f32", "f16"] [r "%e", r "%one", r "%c"],
   ins "add" ["rn", "sat", "f32", "f16"] [r "%d", r "%a", r "%b"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the four `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 4 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨5, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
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

end PTX.Tests.Instructions.AddMixed
