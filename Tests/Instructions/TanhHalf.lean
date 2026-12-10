module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `tanh` (9.7.4.9)

What the decoder of `PTXLean/Instructions/TanhHalf.lean` says, with one example for each
probe on half-precision `tanh` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them), among them the whole matrix of the
declared type of a register against the type of the instruction (`tanhh-m-*`); what the model
allows for one element at the table of the section, for the largest and the smallest
operands, where `1.0` becomes a result, for the operand of the largest error of the device,
for the elements of D34, and for packed values.

What the device gives for a part of the operands of `scripts/probes/tanh-half.py` is in
`Tests/Instructions/TanhHalfVectors.lean`, which `scripts/probes/tanh-half-vectors.py`
writes. The edges below were found with the probe's reference (`allowed` there, `mpmath`),
not with the model.
-/

namespace PTX.Tests.Instructions.TanhHalf

open DataType PTX.Instructions
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### What `ptxas` says, and the decoder

`tanh.approx.f16`, `.f16x2`, `.bf16`, `.bf16x2`, and no other modifier. The operands are
registers of the types the section lists, or components of vector registers of those types:
for `.f16x2` an `.f16x2` register too, as in the section of `abs`. -/

-- tanhh-f16: the examples of the section: `tanh.approx.f16 h1, h0;`, `tanh.approx.f16x2 hd1, hd0;`, `tanh.approx.bf16 b1, b0;`, `tanh.approx.bf16x2 hb1, hb0;`
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- tanhh-f16x2
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-f16x2-register: "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- tanhh-bf16
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- tanhh-bf16x2
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-f16-bits
example : verdictH (ins "tanh" ["approx", "f16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- tanhh-no-approx: `ptxas`: ".approx modifier required for instruction 'tanh'"
example : verdictH (ins "tanh" ["f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-bf16x2-no-approx
example : verdictH (ins "tanh" ["bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-type-first: STRICTER: the syntax of 9.7.4.9 has `.approx` before the type
example : verdictH (ins "tanh" ["f16", "approx"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-bf16-type-first: STRICTER
example : verdictH (ins "tanh" ["bf16", "approx"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-approx-twice: STRICTER: the syntax of 9.7.4.9 has `.approx` once
example : verdictH (ins "tanh" ["approx", "approx", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-ftz: `ptxas`: "Illegal modifier '.ftz' for instruction 'tanh'"
example : verdictH (ins "tanh" ["approx", "ftz", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-ftz-f16x2
example : verdictH (ins "tanh" ["approx", "ftz", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-ftz-bf16
example : verdictH (ins "tanh" ["approx", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-rn
example : verdictH (ins "tanh" ["approx", "rn", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-rn-only
example : verdictH (ins "tanh" ["rn", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-sat
example : verdictH (ins "tanh" ["approx", "sat", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-relu
example : verdictH (ins "tanh" ["approx", "relu", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-cc
example : verdictH (ins "tanh" ["approx", "cc", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-satfinite
example : verdictH (ins "tanh" ["approx", "satfinite", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-full
example : verdictH (ins "tanh" ["full", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-type-twice
example : verdictH (ins "tanh" ["approx", "f16", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-two-types
example : verdictH (ins "tanh" ["approx", "bf16", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-half-and-bits
example : verdictH (ins "tanh" ["approx", "f16", "b16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-bits-type
example : verdictH (ins "tanh" ["approx", "b16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-pred-modifier: STRICTER: the syntax of 9.7.4.9 has no modifier but `.approx` and the type
example : verdictH (ins "tanh" ["approx", "pred", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-pred-after: STRICTER
example : verdictH (ins "tanh" ["approx", "bf16x2", "pred"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-kernel: STRICTER: the name of the kernel as the source; the operands of 9.7.4.9 are registers (6.4.4)
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "k"])
    = .invalid := by decide +kernel
-- tanhh-function: STRICTER: the name of a device function as the source
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "inc"])
    = .invalid := by decide +kernel
-- tanhh-constant: `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'tanh'"
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- tanhh-single-constant
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- tanhh-decimal-constant
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- tanhh-f16x2-constant
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- tanhh-f16x2-single-constant
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- tanhh-f16x2-decimal-constant
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- tanhh-bf16-constant
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- tanhh-bf16-single-constant
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- tanhh-bf16-decimal-constant
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", dec 1.0])
    = .invalid := by decide +kernel
-- tanhh-bf16x2-constant
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- tanhh-bf16x2-single-constant
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- tanhh-bf16x2-decimal-constant
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- tanhh-bucket
example : verdictH (ins "tanh" ["approx", "f16"] [.atom .bucket, r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-special-register
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- tanhh-one-operand
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-three-operands
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-vector
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%vb"])
    = .invalid := by decide +kernel
-- tanhh-component-source
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- tanhh-component-destination
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- tanhh-bf16-component
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- tanhh-guard
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%fh"] (gd "%p"))
    = .accepted := by decide +kernel
-- tanhh-guard-component-source
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%vb" 1] (gd "%p" true))
    = .accepted := by decide +kernel
-- tanhh-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/tanh-half.py`)
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%vh" 1, r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- tanhh-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vb" 0, r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- tanhh-guard-bf16-component: DEVICE: D1
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vh" 0, r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- tanhh-guard-not-ptx: the modifiers and the operands are checked before the guard
example : verdictH (ins "tanh" ["approx", "ftz", "bf16"] [sel "%vh" 1, r "%bh"] (gd "%p"))
    = .invalid := by decide +kernel
-- tanhh-m-f16-f16-src: the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination; `ptxas` takes what the section lists and nothing else
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- tanhh-m-f16-f16-dst
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- tanhh-m-f16-b16-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- tanhh-m-f16-b16-dst
example : verdictH (ins "tanh" ["approx", "f16"] [r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- tanhh-m-f16-u16-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-u16-dst
example : verdictH (ins "tanh" ["approx", "f16"] [r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-b32-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-b32-dst
example : verdictH (ins "tanh" ["approx", "f16"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-f16x2-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-f16x2-dst
example : verdictH (ins "tanh" ["approx", "f16"] [r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-b64-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-b64-dst
example : verdictH (ins "tanh" ["approx", "f16"] [r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vf16-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- tanhh-m-f16-vf16-dst
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%vfh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- tanhh-m-f16-vb16-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- tanhh-m-f16-vb16-dst
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- tanhh-m-f16-vb32-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vb32-dst
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%vb" 1, r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vf16x2-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vf16x2-dst
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%vhx" 1, r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vb64-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vb64-dst
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%vd" 1, r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vu32-src
example : verdictH (ins "tanh" ["approx", "f16"] [r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16-vu32-dst
example : verdictH (ins "tanh" ["approx", "f16"] [sel "%w" 1, r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-f16-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-f16-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-b16-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-b16-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-u16-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-u16-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-b32-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-b32-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-f16x2-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%hx"])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-f16x2-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%hx", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-b64-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-b64-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vf16-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vf16-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vb16-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vb16-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vb32-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-vb32-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-vf16x2-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", sel "%vhx" 1])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-vf16x2-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vhx" 1, r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-f16x2-vb64-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vb64-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vu32-src
example : verdictH (ins "tanh" ["approx", "f16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- tanhh-m-f16x2-vu32-dst
example : verdictH (ins "tanh" ["approx", "f16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-f16-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-f16-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-b16-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- tanhh-m-bf16-b16-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- tanhh-m-bf16-u16-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-u16-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-b32-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-b32-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-f16x2-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-f16x2-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-b64-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-b64-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bd", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vf16-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vf16-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vfh" 1, r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vb16-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- tanhh-m-bf16-vb16-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- tanhh-m-bf16-vb32-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vb32-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vb" 1, r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vf16x2-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vf16x2-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vhx" 1, r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vb64-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vb64-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%vd" 1, r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vu32-src
example : verdictH (ins "tanh" ["approx", "bf16"] [r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16-vu32-dst
example : verdictH (ins "tanh" ["approx", "bf16"] [sel "%w" 1, r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-f16-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-f16-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-b16-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-b16-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-u16-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-u16-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-b32-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-bf16x2-b32-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-bf16x2-f16x2-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-f16x2-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-b64-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-b64-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vf16-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vf16-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vb16-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vb16-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vb32-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- tanhh-m-bf16x2-vb32-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- tanhh-m-bf16x2-vf16x2-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vf16x2-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vb64-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vb64-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vu32-src
example : verdictH (ins "tanh" ["approx", "bf16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- tanhh-m-bf16x2-vu32-dst
example : verdictH (ins "tanh" ["approx", "bf16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel

/-! ### What the model allows for an element -/

/-- The model allows the bits `d` for the operand `a` of `tanh.approx.t`. -/
def ok (t : DataType) (a d : Nat) : Bool :=
  TanhHalf.allows ⟨t, .bucket, .bucket⟩ (BitVec.ofNat _ a) (BitVec.ofNat _ d)

/-- The model refuses the operand `a` of `tanh.approx.t` (D34). -/
def refused (t : DataType) (a : Nat) : Bool :=
  TanhHalf.deviates ⟨t, .bucket, .bucket⟩ (BitVec.ofNat _ a)

-- The table of the section: `±Inf` gives `±1.0` and nothing else, a zero itself, a NaN some NaN.
example : ok f16 0x7c00 0x3c00 ∧ !ok f16 0x7c00 0x3bff ∧ ok f16 0xfc00 0xbc00 ∧
    ok f16 0x0000 0x0000 ∧ !ok f16 0x0000 0x8000 ∧ ok f16 0x8000 0x8000 ∧
    ok f16 0x7e00 0x7fff ∧ ok f16 0xfc05 0xfe01 ∧ !ok f16 0x7e00 0x3c00 := by decide +kernel
example : ok bf16 0x7f80 0x3f80 ∧ !ok bf16 0x7f80 0x3f7f ∧ ok bf16 0xff80 0xbf80 ∧
    ok bf16 0x8000 0x8000 ∧ !ok bf16 0x8000 0x0000 ∧ ok bf16 0x7fc0 0x7fff ∧
    !ok bf16 0xff85 0xbf80 := by decide +kernel
-- The largest number: `1.0` and the number below it, nothing above 1 (`1 + 2^-10`, `1 + 2^-7`
-- are further than the bound), nothing lower.
example : ok f16 0x7bff 0x3c00 ∧ ok f16 0x7bff 0x3bff ∧ !ok f16 0x7bff 0x3bfe ∧
    !ok f16 0x7bff 0x3c01 ∧ ok f16 0xfbff 0xbc00 ∧ !ok f16 0x7bff 0x7c00 := by decide +kernel
example : ok bf16 0x7f7f 0x3f80 ∧ ok bf16 0x7f7f 0x3f7f ∧ !ok bf16 0x7f7f 0x3f7e ∧
    !ok bf16 0x7f7f 0x3f81 := by decide +kernel
-- Where `1.0` becomes a result: `0x4428` (4.156) in `.f16`, `0x4048` (3.125) in `.bf16`.
example : ok f16 0x4428 0x3c00 ∧ !ok f16 0x4427 0x3c00 ∧ ok bf16 0x4048 0x3f80 ∧
    !ok bf16 0x4047 0x3f80 := by decide +kernel
-- The smallest subnormal number: the bound is far above it, so a zero of either sign and
-- numbers of the other sign are allowed, up to `0x1009` in magnitude in `.f16` (`2^-11 + 9 ·
-- 2^-21`), and up to `2^-8` above and below `2^-8` beneath in `.bf16`; the device gives the
-- operand itself.
example : ok f16 0x0001 0x0001 ∧ ok f16 0x0001 0x0000 ∧ ok f16 0x0001 0x8000 ∧
    ok f16 0x0001 0x8001 ∧ ok f16 0x0001 0x1009 ∧ !ok f16 0x0001 0x100a ∧
    ok f16 0x0001 0x9009 ∧ !ok f16 0x0001 0x900a := by decide +kernel
example : ok bf16 0x0001 0x0001 ∧ ok bf16 0x0001 0x3b80 ∧ !ok bf16 0x0001 0x3b81 ∧
    ok bf16 0x0001 0xbb7f ∧ !ok bf16 0x0001 0xbb80 := by decide +kernel
-- A zero is a result of a number up to `0x1009` (`.f16`) and `0x3b80` (`.bf16`), not beyond.
example : ok f16 0x1009 0x8000 ∧ !ok f16 0x100a 0x0000 ∧ ok bf16 0x3b80 0x0000 ∧
    !ok bf16 0x3b81 0x0000 := by decide +kernel
-- The largest error of the device in `.f16`: `0x3e23` (1.5342) gives `0x3b49`, `2^-10.987`
-- less `9.6 · 10^-8` from `tanh x = 0.91114`; the allowed results there are `0x3b49` to `0x3b4b`.
example : ok f16 0x3e23 0x3b49 ∧ ok f16 0x3e23 0x3b4b ∧ !ok f16 0x3e23 0x3b48 ∧
    !ok f16 0x3e23 0x3b4c := by decide +kernel
-- D34: `±0x3f3f` of `.bf16` is refused, in either element of `.bf16x2`, and in no other type;
-- the device's `0x3f21` is outside the bound, the correctly rounded `0x3f22` within it.
example : refused bf16 0x3f3f ∧ refused bf16 0xbf3f ∧ refused bf16x2 0x80013f3f ∧
    refused bf16x2 0xbf3f0000 ∧ !refused bf16 0x3f3e ∧ !refused bf16 0x3f40 ∧
    !refused f16 0x3f3f ∧ !refused f16x2 0x3f3f3f3f := by decide +kernel
example : !ok bf16 0x3f3f 0x3f21 ∧ ok bf16 0x3f3f 0x3f22 ∧ ok bf16 0x3f3f 0x3f23 ∧
    !ok bf16 0xbf3f 0xbf21 := by decide +kernel
-- Packed: element 0 in the low 16 bits, each element by itself.
example : ok f16x2 0xfc007c00 0xbc003c00 ∧ !ok f16x2 0xfc007c00 0x3c00bc00 ∧
    ok f16x2 0x00007e00 0x00007fff ∧ !ok f16x2 0x00007e00 0x80007fff ∧
    ok bf16x2 0x7f80ff80 0x3f80bf80 ∧ ok bf16x2 0x80017fc0 0x80017fff := by decide +kernel

end PTX.Tests.Instructions.TanhHalf
