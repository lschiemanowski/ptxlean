module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `add`

What the decoder of `PTXLean/Instructions/AddHalf.lean` says, with one example for each
probe on half-precision `add` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the instruction computes
for the four types, with the results an RTX 5090 gave for the same operands; kernels in
which the oracle chooses a NaN for one element; and kernels under each choice of the
assembler. The results of the device on the cases of `scripts/probes/add-half.py` are in
`Tests/Instructions/AddHalfVectors.lean`, checked by the kernel; the pilot's table of 2,800
records, checked by the evaluator, in `Tests/Instructions/AddHalfGpu.lean`.
-/

namespace PTX.Tests.Instructions.AddHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### Forms -/

-- addh-bits-register
example : verdict (ins "add" ["f16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-bits-destination
example : verdict (ins "add" ["f16"] [r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-rn
example : verdict (ins "add" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-modifiers
example : verdict (ins "add" ["rn", "ftz", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-rz: `.rn` is the only rounding mode
example : verdict (ins "add" ["rz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-rm
example : verdict (ins "add" ["rm", "ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-rp-bf16x2
example : verdict (ins "add" ["rp", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-single-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- addh-single-destination
example : verdict (ins "add" ["f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-u16-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- addh-s16-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%sh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-b32-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- addh-constant: no constant of any kind is an operand of the four types
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- addh-constant-single
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- addh-constant-double
example : verdict (ins "add" ["f16"] [r "%fh", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%fh"])
    = .invalid := by decide +kernel
-- addh-constant-hex
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- addh-constant-integer
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", n 1])
    = .invalid := by decide +kernel
-- addh-component-source
example : verdict (ins "add" ["f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- addh-component-destination
example : verdict (ins "add" ["f16"] [sel "%vh" 0, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-component-destination-rounded
example : verdict (ins "add" ["rn", "ftz", "f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-component-destination-guard: DEVICE: under a guard that does not hold the device
--  writes the first component into the second (D1); the first is refused with the others
example : verdict (ins "add" ["f16"] [sel "%vh" 1, r "%fh", r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- addh-component-destination-guard-first: DEVICE (D1)
example : verdict (ins "add" ["rn", "f16"] [sel "%vh" 0, r "%fh", r "%fh"] (gd "%p" true))
    = .undefined := by decide +kernel
-- addh-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "add" ["sat", "f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- addh-sat-component-rounded: DEVICE (D2)
example : verdict (ins "add" ["rn", "ftz", "sat", "f16"] [sel "%vh" 0, r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- addh-sat-component-source
example : verdict (ins "add" ["sat", "f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- addh-wide-component
example : verdict (ins "add" ["f16"] [r "%fh", sel "%vb" 0, r "%fh"])
    = .invalid := by decide +kernel
-- addh-special-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- addh-bucket
example : verdict (ins "add" ["f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-cc
example : verdict (ins "add" ["cc", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-satfinite
example : verdict (ins "add" ["rn", "satfinite", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "add" ["sat", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-f16x2-sat-twice: STRICTER
example : verdict (ins "add" ["rn", "sat", "sat", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-ftz-twice
example : verdict (ins "add" ["ftz", "ftz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-rn-twice
example : verdict (ins "add" ["rn", "rn", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-modifier-order: STRICTER: the syntax of the spec has `{.rnd}{.ftz}{.sat}` before the
--  type, in that order
example : verdict (ins "add" ["sat", "ftz", "f16x2", "rn"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-rn-after-type: STRICTER
example : verdict (ins "add" ["f16", "rn"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-sat-after-type: STRICTER
example : verdict (ins "add" ["rn", "f16x2", "sat"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-ftz-before-rounding: STRICTER
example : verdict (ins "add" ["ftz", "rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-sat-before-rounding: STRICTER
example : verdict (ins "add" ["sat", "rn", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-sat-before-ftz: STRICTER
example : verdict (ins "add" ["sat", "ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-reversed: STRICTER
example : verdict (ins "add" ["f16", "sat", "ftz", "rn"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-bf16-rn-after-type: STRICTER
example : verdict (ins "add" ["bf16", "rn"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16x2-rn-after-type: STRICTER
example : verdict (ins "add" ["bf16x2", "rn"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "add" ["rn", "pred", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-bf16x2-pred-modifier: STRICTER
example : verdict (ins "add" ["bf16x2", "pred"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-function: STRICTER: the name of a device function or of the kernel as a source; the
--  spec has a function name as an operand of `call` and `mov` only (6.4.4)
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "inc"])
    = .invalid := by decide +kernel
-- addh-kernel: STRICTER
example : verdict (ins "add" ["bf16"] [r "%bh", r "k", r "%bh"])
    = .invalid := by decide +kernel
-- addh-f16x2-function: STRICTER
example : verdict (ins "add" ["rn", "f16x2"] [r "%br", r "inc", r "%br"])
    = .invalid := by decide +kernel
-- addh-guard
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- addh-f16x2
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-f16x2-modifiers
example : verdict (ins "add" ["rn", "ftz", "sat", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-f16x2-register: STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.1);
--  ptxas takes an `.f16x2` register too (review round 1, finding 1; the pilot accepted it)
example : verdict (ins "add" ["f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- addh-f16x2-register-mixed: STRICTER
example : verdict (ins "add" ["f16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-register-destination: STRICTER
example : verdict (ins "add" ["f16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-half-register
example : verdict (ins "add" ["f16x2"] [r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-single-register
example : verdict (ins "add" ["f16x2"] [r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-u32-register
example : verdict (ins "add" ["f16x2"] [r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-u32-destination
example : verdict (ins "add" ["f16x2"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-wide
example : verdict (ins "add" ["f16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-wide-destination
example : verdict (ins "add" ["f16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-narrow
example : verdict (ins "add" ["f16x2"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-constant
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- addh-f16x2-constant-single
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- addh-f16x2-constant-double
example : verdict (ins "add" ["f16x2"] [r "%br", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-constant-decimal
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- addh-f16x2-constant-hex
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- addh-f16x2-rz
example : verdict (ins "add" ["rz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-bucket
example : verdict (ins "add" ["f16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-special-register
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- addh-f16x2-cc
example : verdict (ins "add" ["cc", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-component
example : verdict (ins "add" ["f16x2"] [r "%br", sel "%vb" 0, r "%br"])
    = .accepted := by decide +kernel
-- addh-f16x2-integer-component
example : verdict (ins "add" ["f16x2"] [r "%br", sel "%w" 0, r "%br"])
    = .invalid := by decide +kernel
-- addh-f16x2-component-destination
example : verdict (ins "add" ["f16x2"] [sel "%vb" 0, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-f16x2-ftz-component-destination
example : verdict (ins "add" ["rn", "ftz", "f16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-f16x2-component-guard: DEVICE (D1)
example : verdict (ins "add" ["f16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- addh-f16x2-sat-component: DEVICE (D2)
example : verdict (ins "add" ["sat", "f16x2"] [sel "%vb" 0, r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addh-f16-packed-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- addh-bf16
example : verdict (ins "add" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-bf16-f16-register
example : verdict (ins "add" ["bf16"] [r "%bh", r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-f16-destination
example : verdict (ins "add" ["bf16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-u16-register
example : verdict (ins "add" ["bf16"] [r "%bh", r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-sat
example : verdict (ins "add" ["rn", "sat", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-ftz
example : verdict (ins "add" ["rn", "ftz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-rz
example : verdict (ins "add" ["rz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-constant
example : verdict (ins "add" ["bf16"] [r "%bh", r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- addh-bf16-constant-single
example : verdict (ins "add" ["bf16"] [r "%bh", r "%bh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- addh-bf16-constant-double
example : verdict (ins "add" ["bf16"] [r "%bh", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-constant-decimal
example : verdict (ins "add" ["bf16"] [r "%bh", r "%bh", dec 1.0])
    = .invalid := by decide +kernel
-- addh-bf16-constant-integer
example : verdict (ins "add" ["bf16"] [r "%bh", r "%bh", n 1])
    = .invalid := by decide +kernel
-- addh-bf16-packed-register
example : verdict (ins "add" ["bf16"] [r "%bh", r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-wide
example : verdict (ins "add" ["bf16"] [r "%bh", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-component-destination
example : verdict (ins "add" ["bf16"] [sel "%vh" 0, r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-bf16-component-guard: DEVICE (D1)
example : verdict (ins "add" ["bf16"] [sel "%vh" 1, r "%bh", r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- addh-bf16x2
example : verdict (ins "add" ["rn", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-bf16x2-wide
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-wide-component
example : verdict (ins "add" ["bf16x2"] [r "%br", sel "%vd" 0, r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-u32-register
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-sat
example : verdict (ins "add" ["sat", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-constant
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- addh-bf16x2-constant-single
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- addh-bf16x2-constant-double
example : verdict (ins "add" ["bf16x2"] [r "%br", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-constant-decimal
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- addh-bf16x2-constant-integer
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- addh-bf16x2-half-register
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-packed-register: a `.bf16x2` operand is a `.b32` register only
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-packed-destination
example : verdict (ins "add" ["bf16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-bf16x2-component-destination
example : verdict (ins "add" ["rn", "bf16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-f16-f16-src: The declared type of each operand against the instruction type, for a
--  register and for a component of a `.v2` register of each element type, as the second
--  source and as the destination (review round 2, finding 3). The section allows `.f16` and
--  `.b16` for `.f16`, `.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`; there
--  is no `.bf16` or `.bf16x2` register type.
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-m-f16-f16-dst
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-m-f16-b16-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-m-f16-b16-dst
example : verdictH (ins "add" ["f16"] [r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-m-f16-u16-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- addh-m-f16-u16-dst
example : verdictH (ins "add" ["f16"] [r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-b32-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16-b32-dst
example : verdictH (ins "add" ["f16"] [r "%br", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-f16x2-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- addh-m-f16-f16x2-dst
example : verdictH (ins "add" ["f16"] [r "%hx", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-b64-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- addh-m-f16-b64-dst
example : verdictH (ins "add" ["f16"] [r "%bd", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-vf16-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- addh-m-f16-vf16-dst
example : verdictH (ins "add" ["f16"] [sel "%vfh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-m-f16-vb16-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- addh-m-f16-vb16-dst
example : verdictH (ins "add" ["f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- addh-m-f16-vb32-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- addh-m-f16-vb32-dst
example : verdictH (ins "add" ["f16"] [sel "%vb" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-vf16x2-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- addh-m-f16-vf16x2-dst
example : verdictH (ins "add" ["f16"] [sel "%vhx" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-vb64-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- addh-m-f16-vb64-dst
example : verdictH (ins "add" ["f16"] [sel "%vd" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16-vu32-src
example : verdictH (ins "add" ["f16"] [r "%fh", r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- addh-m-f16-vu32-dst
example : verdictH (ins "add" ["f16"] [sel "%w" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-f16-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-f16-dst
example : verdictH (ins "add" ["f16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-b16-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-b16-dst
example : verdictH (ins "add" ["f16x2"] [r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-u16-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-u16-dst
example : verdictH (ins "add" ["f16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-b32-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-f16x2-b32-dst
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-f16x2-f16x2-src: STRICTER: not a type the section names for the operands
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-f16x2-dst: STRICTER: not a type the section names for the operands
example : verdictH (ins "add" ["f16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-b64-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-b64-dst
example : verdictH (ins "add" ["f16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vf16-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vf16-dst
example : verdictH (ins "add" ["f16x2"] [sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vb16-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vb16-dst
example : verdictH (ins "add" ["f16x2"] [sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vb32-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- addh-m-f16x2-vb32-dst
example : verdictH (ins "add" ["f16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-f16x2-vf16x2-src: STRICTER: not a type the section names for the operands
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vf16x2-dst: STRICTER: not a type the section names for the operands
example : verdictH (ins "add" ["f16x2"] [sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vb64-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vb64-dst
example : verdictH (ins "add" ["f16x2"] [sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vu32-src
example : verdictH (ins "add" ["f16x2"] [r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- addh-m-f16x2-vu32-dst
example : verdictH (ins "add" ["f16x2"] [sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16-f16-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-f16-dst
example : verdictH (ins "add" ["bf16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-b16-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-m-bf16-b16-dst
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-m-bf16-u16-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- addh-m-bf16-u16-dst
example : verdictH (ins "add" ["bf16"] [r "%h", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-b32-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16-b32-dst
example : verdictH (ins "add" ["bf16"] [r "%br", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-f16x2-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- addh-m-bf16-f16x2-dst
example : verdictH (ins "add" ["bf16"] [r "%hx", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-b64-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- addh-m-bf16-b64-dst
example : verdictH (ins "add" ["bf16"] [r "%bd", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-vf16-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16-vf16-dst
example : verdictH (ins "add" ["bf16"] [sel "%vfh" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-vb16-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- addh-m-bf16-vb16-dst
example : verdictH (ins "add" ["bf16"] [sel "%vh" 1, r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- addh-m-bf16-vb32-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16-vb32-dst
example : verdictH (ins "add" ["bf16"] [sel "%vb" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-vf16x2-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16-vf16x2-dst
example : verdictH (ins "add" ["bf16"] [sel "%vhx" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-vb64-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16-vb64-dst
example : verdictH (ins "add" ["bf16"] [sel "%vd" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16-vu32-src
example : verdictH (ins "add" ["bf16"] [r "%bh", r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16-vu32-dst
example : verdictH (ins "add" ["bf16"] [sel "%w" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-f16-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-f16-dst
example : verdictH (ins "add" ["bf16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-b16-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-b16-dst
example : verdictH (ins "add" ["bf16x2"] [r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-u16-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-u16-dst
example : verdictH (ins "add" ["bf16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-b32-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-bf16x2-b32-dst
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-bf16x2-f16x2-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-f16x2-dst
example : verdictH (ins "add" ["bf16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-b64-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-b64-dst
example : verdictH (ins "add" ["bf16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vf16-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vf16-dst
example : verdictH (ins "add" ["bf16x2"] [sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vb16-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vb16-dst
example : verdictH (ins "add" ["bf16x2"] [sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vb32-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- addh-m-bf16x2-vb32-dst
example : verdictH (ins "add" ["bf16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addh-m-bf16x2-vf16x2-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vf16x2-dst
example : verdictH (ins "add" ["bf16x2"] [sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vb64-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vb64-dst
example : verdictH (ins "add" ["bf16x2"] [sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vu32-src
example : verdictH (ins "add" ["bf16x2"] [r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- addh-m-bf16x2-vu32-dst
example : verdictH (ins "add" ["bf16x2"] [sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

Half-precision `add` "requires `sm_53` or higher", which is more than the type `.f16`
needs: a register of that type can be declared and moved on a lower target. The `.f16`
and `.f16x2` forms name the feature of half-precision arithmetic for it
(`Instructions.halfFeature`). "`add{.rnd}.bf16` and `add{.rnd}.bf16x2` introduced in PTX
ISA version 7.8" and require "`sm_90` or higher"; each names a feature of its own, by the
name `ptxas` gives it. With a table that has the rules of the spec, the check of a module
decides as `ptxas` does. -/

def tableHalf : FeatureTable := fun f =>
  if f == PTX.Instructions.AddHalf.bf16Feature || f == PTX.Instructions.AddHalf.bf16x2Feature then
    some [{ since := ⟨7, 8⟩, rule := .atLeast 90 }]
  else if f == PTX.Instructions.halfFeature then some [{ since := ⟨7, 0⟩, rule := .atLeast 53 }]
  else table f

def halfOn (version : Version) (sm : Nat) (type : String) : Bool :=
  (check tableHalf PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg b32 "%x",
      if type == "f16" || type == "bf16" then ins "add" [type] [r "%h", r "%h", r "%h"]
      else ins "add" [type] [r "%x", r "%x", r "%x"], ret]] version sm)).toOption.isSome

-- The `.f16` forms are older than PTX 7.0.
example : (halfOn ⟨7, 0⟩ 80 "f16", halfOn ⟨7, 0⟩ 80 "f16x2") = (true, true) := by decide +kernel
-- addh-f16-target, addh-f16x2-target: TARGET: `sm_53` or higher
example : (halfOn ⟨7, 0⟩ 52 "f16", halfOn ⟨9, 2⟩ 52 "f16x2") = (false, false) := by
  decide +kernel
-- addh-f16-target-53, addh-f16x2-target-53
example : (halfOn ⟨7, 0⟩ 53 "f16", halfOn ⟨9, 2⟩ 53 "f16x2") = (true, true) := by decide +kernel
-- addh-f16-register-only: a register of type `.f16` needs no more than its type.
example : (check tableHalf PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg f16 "%fh", ins "mov" ["b16"] [r "%h", r "%fh"], ret]]
      ⟨7, 0⟩ 52)).toOption.isSome = true := by decide +kernel
-- addh-bf16-target, addh-bf16x2-target: TARGET: `sm_90` or higher
example : (halfOn ⟨9, 2⟩ 80 "bf16", halfOn ⟨9, 2⟩ 86 "bf16x2") = (false, false) := by
  decide +kernel
example : (halfOn ⟨7, 8⟩ 90 "bf16", halfOn ⟨7, 8⟩ 90 "bf16x2", halfOn ⟨9, 2⟩ 120 "bf16x2")
    = (true, true, true) := by decide +kernel
-- Before PTX 7.8 (`ptxas`: "requires PTX ISA .version 7.8 or later").
example : (halfOn ⟨7, 7⟩ 90 "bf16", halfOn ⟨7, 0⟩ 90 "bf16x2") = (false, false) := by
  decide +kernel

/-! ### What `add` computes

The operands and the result as bits. In an element that is a NaN the value below has
`0x7fff`, the NaN of the device; the model says of it only that it is a NaN. The expected
values are what an RTX 5090 computed for the same operands, loaded from memory, with the
module assembled by `ptxas -O0` (2026-12-01). -/

open PTX.Instructions in
/-- What a form with `.rn` writes for two operands, with `0x7fff` for a NaN. -/
def word (t : DataType) (ftz sat : Bool) (ab : Nat × Nat) : Option Nat :=
  let f : AddHalf.Form := ⟨true, ftz, sat, t, .bucket, .bucket, .bucket⟩
  (formatOf t).bind fun fmt =>
    ((AddHalf.values f (BitVec.ofNat _ ab.1) (BitVec.ofNat _ ab.2)).mapM fun (v : FVal) =>
      if v.isNaN then some 0x7fff else fmt.encode? v).map fun ns => (packed t ns).toNat

/-- Operands for the packed types, element 1 in the high half. As `.f16`: a NaN beside
`1 + 2`; infinity minus infinity beside a signalling NaN; two NaNs; subnormal numbers;
differences at the smallest normal number; `2 + 1` beside `-1 + 1/4`; sums beyond the
largest number; `1 + 2^-11`, halfway to the next number, with an even and an odd last
bit; three more, chosen for `.bf16`; zeros of both signs. -/
def pairs : List (Nat × Nat) :=
  [(0x7e013c00, 0x3c004000), (0x7c007d55, 0xfc003c00), (0xfe027e03, 0x7e04fe05),
   (0x000103ff, 0x00010001), (0x04000401, 0x80018400), (0x4000bc00, 0x3c003400),
   (0x7bff7bff, 0x7bff7800), (0x3c003c01, 0x10001000), (0x3f803f81, 0x37803780),
   (0x7fc17f80, 0x3f80ff80), (0x00010080, 0x00010001), (0x80008000, 0x00008000)]

-- `add.rn.f16x2`: each element on its own. A NaN in one element leaves the other alone;
--   a tie goes to the even neighbour; `-0 + +0` is `+0` and `-0 + -0` is `-0`.
example : pairs.mapM (word f16x2 false false)
    = some [0x7fff4200, 0x7fff7fff, 0x7fff7fff, 0x00020400, 0x03ff0001, 0x4200ba00, 0x7c007c00,
            0x3c003c02, 0x40b040b0, 0x7fff7fff, 0x00020081, 0x00008000] := by decide +kernel
-- `.ftz`: a subnormal operand is a zero, and a result below the smallest normal number
--   is a zero.
example : pairs.mapM (word f16x2 true false)
    = some [0x7fff4200, 0x7fff7fff, 0x7fff7fff, 0x00000000, 0x04000000, 0x4200ba00, 0x7c007c00,
            0x3c003c02, 0x40b040b0, 0x7fff7fff, 0x00000000, 0x00008000] := by decide +kernel
-- `.sat`: each element in the range from 0 to 1, and `+0` for a NaN.
example : pairs.mapM (word f16x2 false true)
    = some [0x00003c00, 0x00000000, 0x00000000, 0x00020400, 0x03ff0001, 0x3c000000, 0x3c003c00,
            0x3c003c00, 0x3c003c00, 0x00000000, 0x00020081, 0x00000000] := by decide +kernel
example : pairs.mapM (word f16x2 true true)
    = some [0x00003c00, 0x00000000, 0x00000000, 0x00000000, 0x04000000, 0x3c000000, 0x3c003c00,
            0x3c003c00, 0x3c003c00, 0x00000000, 0x00000000, 0x00000000] := by decide +kernel
-- `add.bf16x2`: the same bits are other numbers. `0x7e01` is a large number and not a
--   NaN; `0x3c00 + 0x4000` is `2 + 2^-7`, halfway, and goes to `2`.
example : pairs.mapM (word bf16x2 false false)
    = some [0x7e014000, 0x00007d55, 0x7b00fb00, 0x000203ff, 0x04000080, 0x4000bc00, 0x7c7f7c00,
            0x3c003c01, 0x3f803f81, 0x7fff7fff, 0x00020081, 0x00008000] := by decide +kernel

/-- Operands for the scalar types. -/
def scalars : List (Nat × Nat) :=
  [(0x7e01, 0x3c00), (0x3c00, 0x4000), (0x7c00, 0xfc00), (0x7d55, 0x3c00), (0xfe02, 0x7e04),
   (0x03ff, 0x0001), (0x0401, 0x8400), (0xbc00, 0x3400), (0x7bff, 0x7bff), (0x3c01, 0x1000),
   (0x8000, 0x8000), (0x7fc1, 0x3f80), (0x7f80, 0xff80)]

-- `add.f16`, `add.rn.ftz.f16`, `add.sat.f16` and `add.bf16`: an element of the packed
--   instruction, alone.
example : scalars.mapM (word f16 false false)
    = some [0x7fff, 0x4200, 0x7fff, 0x7fff, 0x7fff, 0x0400, 0x0001, 0xba00, 0x7c00, 0x3c02,
            0x8000, 0x7fff, 0x7fff] := by decide +kernel
example : scalars.mapM (word f16 true false)
    = some [0x7fff, 0x4200, 0x7fff, 0x7fff, 0x7fff, 0x0000, 0x0000, 0xba00, 0x7c00, 0x3c02,
            0x8000, 0x7fff, 0x7fff] := by decide +kernel
example : scalars.mapM (word f16 false true)
    = some [0x0000, 0x3c00, 0x0000, 0x0000, 0x0000, 0x0400, 0x0001, 0x0000, 0x3c00, 0x3c00,
            0x0000, 0x0000, 0x0000] := by decide +kernel
example : scalars.mapM (word bf16 false false)
    = some [0x7e01, 0x4000, 0x0000, 0x7d55, 0x7b00, 0x03ff, 0x0080, 0xbc00, 0x7c7f, 0x3c01,
            0x8000, 0x7fff, 0x7fff] := by decide +kernel

/-- The boundary of `.ftz` in binary16, in both signs: the smallest normal number less the
smallest subnormal one; the largest subnormal number plus the smallest one; the largest
subnormal number as the difference of two normal numbers; the smallest normal number from
above. Every sum below the smallest normal number is exact, so none rounds up to it. -/
def boundary : List (Nat × Nat) :=
  [(0x0400, 0x8001), (0x8400, 0x0001), (0x03ff, 0x0001), (0x83ff, 0x8001), (0x0800, 0x8401),
   (0x8800, 0x0401), (0x0401, 0x8001)]

-- Without `.ftz` the largest subnormal number and the smallest normal one. With `.ftz` a
--   subnormal operand is a zero of its sign, so the first two sums are their normal
--   operand and the next two zeros of the operands' sign; a subnormal result is a zero of
--   its sign. The device gives the same (`scripts/probes/add-half.py`).
example : (boundary.mapM (word f16 false false), boundary.mapM (word f16 true false))
    = (some [0x03ff, 0x83ff, 0x0400, 0x8400, 0x03ff, 0x83ff, 0x0400],
       some [0x0400, 0x8400, 0x0000, 0x8000, 0x0000, 0x8000, 0x0401]) := by decide +kernel

/-! ### What is asked of the oracle

One answer for the instruction, the whole value: an element that is a NaN is some NaN,
and the other element is the encoding of its sum. -/

open PTX.Instructions in
/-- The values of `add.rn.f16x2` for the first pair: `3` in element 0, a NaN in element 1. -/
def firstValues : List FVal :=
  AddHalf.values ⟨true, false, false, f16x2, .bucket, .bucket, .bucket⟩
    (0x7e013c00 : BitVec 32) (0x3c004000 : BitVec 32)

example : firstValues = [.finite 3, .nan] := by decide +kernel

open PTX.Instructions in
-- The device's answer and another NaN in element 1 are answers; a value with another
-- number in element 0, or with a number in element 1, is not.
example : [(0x7fff4200 : BitVec 32), 0xfe014200, 0x7fff4201, 0x40004200, 0x7fff0000].map
    (fitsValues f16x2 .binary16 firstValues) = [true, true, false, false, false] := by
  decide +kernel

-- The values are one for each element. A list of another length is not written, with
-- zeros or with an answer of the oracle in the elements it lacks: the program stops.
open PTX.Instructions in
theorem tooFew : writeFloats f16x2 .bucket [.finite 1]
    = Sem.unsupported "a result for each element of the type is expected" :=
  writeFloats_of_length_ne (fmt := .binary16) rfl (by decide)
open PTX.Instructions in
theorem tooMany : writeFloats f16 .bucket [.finite 1, .nan]
    = Sem.unsupported "a result for each element of the type is expected" :=
  writeFloats_of_length_ne (fmt := .binary16) rfl (by decide)

/-! ### Kernels

The registers are `%a`, `%b`, `%c`, `%d` and `%x` (`.b32`), `%fa` and `%fb` (`.f32`), and
`%ha`, `%hb` and `%hd` (`.b16`). A kernel is run for some steps, with the choices of the
assembler and the answers of the oracle given; what is shown is `%d`, `%hd` and the
answers that are left. -/

def launchWith (choices : List ((Nat × Nat) × List Nat)) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] }, choices }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

def run (body : List Stmt) (k : Nat) (answers : List Nat := [])
    (choices : List ((Nat × Nat) × List Nat) := []) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  let prog := [reg b32 "%a", reg b32 "%b", reg b32 "%c", reg b32 "%d", reg b32 "%x",
    reg f32 "%fa", reg f32 "%fb", reg b16 "%ha", reg b16 "%hb", reg b16 "%hd"] ++ body ++ [ret]
  ((link PTX.Instructions.decoder (modOf [kernel prog])).toOption.bind fun m =>
    (Machine.init m (launchWith choices) { shared := [[]], frames := [[[]]] }).map (m, ·)).map
    fun (m, M) =>
      match steps m k ⟨M, answers⟩ with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨3, ⟨b32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨9, ⟨b16, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

def setb (name : String) (v : Nat) : Stmt := ins "mov" ["b32"] [r name, n v]
def seth (name : String) (v : Nat) : Stmt := ins "mov" ["b16"] [r name, n v]
def i3 (o : String) (ms : List String) (x y z : String) : Stmt := ins o ms [r x, r y, r z]

/-- ```
0  mov.b32 %a, 0x7e013c00
1  mov.b32 %b, 0x3c004000
2  add.rn.f16x2 %d, %a, %b         // 3 in element 0, a NaN in element 1
3  add.rn.sat.f16x2 %d, %a, %b     // with `.sat` the NaN is +0, and nothing is asked
4  add.rn.bf16x2 %d, %a, %b        // as `.bf16` no element is a NaN
``` -/
def kernelNaN : List Stmt :=
  [setb "%a" 0x7e013c00, setb "%b" 0x3c004000, i3 "add" ["rn", "f16x2"] "%d" "%a" "%b",
   i3 "add" ["rn", "sat", "f16x2"] "%d" "%a" "%b", i3 "add" ["rn", "bf16x2"] "%d" "%a" "%b"]

-- Without an answer there is no step.
example : run kernelNaN 3 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's answer is the result, and one answer is used for the two elements.
example : run kernelNaN 3 [0x7fff4200, 5] = some (.inr (some 0x7fff4200, none, [5])) := by
  decide +kernel
-- The next two instructions have no NaN and ask nothing: the answer that is left stays.
example : run kernelNaN 4 [0x7fff4200, 5] = some (.inr (some 0x00003c00, none, [5])) := by
  decide +kernel
example : run kernelNaN 5 [0x7fff4200, 5] = some (.inr (some 0x7e014000, none, [5])) := by
  decide +kernel

-- The scalar types, on `.b16` registers: `1 + 2` as `.f16`, and the same bits as `.bf16`.
example : run [seth "%ha" 0x3c00, seth "%hb" 0x4000, i3 "add" ["f16"] "%hd" "%ha" "%hb"] 3
    = some (.inr (none, some 0x4200, [])) := by decide +kernel
example : run [seth "%ha" 0x3c00, seth "%hb" 0x4000, i3 "add" ["rn", "bf16"] "%hd" "%ha" "%hb"] 3
    = some (.inr (none, some 0x4000, [])) := by decide +kernel
-- A NaN of the scalar type: the answer is 16 bits.
example : run [seth "%ha" 0x7c00, seth "%hb" 0xfc00, i3 "add" ["f16"] "%hd" "%ha" "%hb"] 3 [0x7fff]
    = some (.inr (none, some 0x7fff, [])) := by decide +kernel

/-- The result under each of the three choices of the assembler at position `site`. -/
def under (body : List Stmt) (k site : Nat) (answers : List Nat := []) :
    List (Option (Stop ⊕ (Option Nat × Option Nat × List Nat))) :=
  [0, 1, 2].map fun c => run body k answers [((0, site), [c])]

-- Without `.rn` the assembler has a choice. No operand holds a product here, so every
-- choice gives the sum of the operands.
example : under [setb "%a" 0x000103ff, setb "%b" 0x00010001, i3 "add" ["f16x2"] "%d" "%a" "%b"] 3 2
    = List.replicate 3 (some (.inr (some 0x00020400, none, []))) := by decide +kernel

-- An operand that holds the product of a `mul.f32` is not fused by an `add.f16x2`: the
-- product is a single-precision number, and the addition reads the bits as two
-- half-precision ones. `%x` is `(1 + 2^-12)^2`, rounded: `0x3f801000`. Added to zeros as
-- `.f16x2` it stays what it is under every choice. (With a mark that names only the
-- width, element 0 would be `1 + 2^-11 + 2^-24` rounded to half precision, `0x3c01`.)
example : under [ins "mov" ["f32"] [r "%fa", .const (.f32Bits 0x3f800800)],
    ins "mov" ["f32"] [r "%fb", .const (.f32Bits 0x3f800800)], setb "%c" 0,
    i3 "mul" ["f32"] "%x" "%fa" "%fb", i3 "add" ["f16x2"] "%d" "%x" "%c"] 5 4
    = List.replicate 3 (some (.inr (some 0x3f801000, none, []))) := by decide +kernel
-- The single-precision addition does use it, on the side the assembler chose.
example : under [ins "mov" ["f32"] [r "%fa", .const (.f32Bits 0x3f800800)],
    ins "mov" ["f32"] [r "%fb", .const (.f32Bits 0x3f800800)], setb "%c" 0xbf801000,
    i3 "mul" ["f32"] "%x" "%fa" "%fb", i3 "add" ["f32"] "%d" "%x" "%c"] 5 4
    = [some (.inr (some 0, none, [])), some (.inr (some 0x33800000, none, [])),
       some (.inr (some 0, none, []))] := by decide +kernel

end PTX.Tests.Instructions.AddHalf
