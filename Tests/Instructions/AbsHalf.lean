module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `abs` (9.7.4.6)

What the decoder of `PTXLean/Instructions/AbsHalf.lean` says, with one example for each
probe on half-precision `abs` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them), among them the whole matrix of the
declared type of a register against the type of the instruction (`absh-m-*`); what one
element gives, on both sides of the smallest normal number, of either sign, with `.ftz` and
without, and for NaNs; what the model allows for a packed value with a NaN in one element;
and when the forms are there.

What the device gives for every operand of the sweeps of `scripts/probes/abs-half.py` is in
`Tests/Instructions/AbsHalfVectors.lean`, which `scripts/probes/abs-half-vectors.py`
writes.
-/

namespace PTX.Tests.Instructions.AbsHalf

open DataType PTX.Instructions
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### What `ptxas` says, and the decoder

`abs{.ftz}.f16`, `abs{.ftz}.f16x2`, `abs.bf16`, `abs.bf16x2`, and no other modifier.
The operands are registers of the types the section lists, or components of vector
registers of those types: for `.f16x2` an `.f16x2` register too, which the sections of
`add`, `sub` and `mul` do not list. -/

-- absh-f16
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- absh-ftz-f16: the examples of the section: `abs.ftz.f16 x,f0;`, `abs.bf16 x,b0;`, `abs.bf16x2 x1,b1;`
example : verdictH (ins "abs" ["ftz", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- absh-bf16
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- absh-bf16x2
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-f16x2
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-ftz-f16x2
example : verdictH (ins "abs" ["ftz", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-ftz-f16x2-register: "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"
example : verdictH (ins "abs" ["ftz", "f16x2"] [r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- absh-ftz-bf16: `ptxas`: "Illegal modifier '.ftz' for instruction 'abs'"
example : verdictH (ins "abs" ["ftz", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- absh-ftz-bf16x2
example : verdictH (ins "abs" ["ftz", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absh-ftz-twice: `ptxas`: "Duplicate .ftz modifier"
example : verdictH (ins "abs" ["ftz", "ftz", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-type-first: STRICTER: the syntax of 9.7.4.6 has `.ftz` before the type
example : verdictH (ins "abs" ["f16", "ftz"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-f16x2-type-first: STRICTER
example : verdictH (ins "abs" ["f16x2", "ftz"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absh-type-twice: `ptxas`: "Unexpected instruction types specified for 'abs'"
example : verdictH (ins "abs" ["f16", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-two-types
example : verdictH (ins "abs" ["bf16", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absh-half-and-bits
example : verdictH (ins "abs" ["f16", "b16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-rounded: `ptxas`: "Illegal rounding modifier for instruction 'abs'"
example : verdictH (ins "abs" ["rn", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-sat: `ptxas`: "Illegal modifier '.sat' for instruction 'abs'"
example : verdictH (ins "abs" ["sat", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-relu
example : verdictH (ins "abs" ["relu", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absh-cc
example : verdictH (ins "abs" ["cc", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-pred-modifier: STRICTER: the syntax of 9.7.4.6 has no modifier but `.ftz` and the type
example : verdictH (ins "abs" ["pred", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-pred-after: STRICTER
example : verdictH (ins "abs" ["bf16x2", "pred"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- absh-kernel: STRICTER: the name of the kernel as the source; the operands of 9.7.4.6 are registers (6.4.4)
example : verdictH (ins "abs" ["f16"] [r "%fh", r "k"])
    = .invalid := by decide +kernel
-- absh-function: STRICTER: the name of a device function as the source
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "inc"])
    = .invalid := by decide +kernel
-- absh-constant: `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'abs'"
example : verdictH (ins "abs" ["f16"] [r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- absh-single-constant
example : verdictH (ins "abs" ["f16"] [r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- absh-decimal-constant
example : verdictH (ins "abs" ["f16"] [r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- absh-f16x2-constant
example : verdictH (ins "abs" ["f16x2"] [r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- absh-bf16-constant
example : verdictH (ins "abs" ["bf16"] [r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- absh-bf16x2-constant
example : verdictH (ins "abs" ["bf16x2"] [r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- absh-f16x2-single-constant
example : verdictH (ins "abs" ["f16x2"] [r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- absh-f16x2-decimal-constant
example : verdictH (ins "abs" ["f16x2"] [r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- absh-bf16-single-constant
example : verdictH (ins "abs" ["bf16"] [r "%bh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- absh-bf16-decimal-constant
example : verdictH (ins "abs" ["bf16"] [r "%bh", dec 1.0])
    = .invalid := by decide +kernel
-- absh-bf16x2-single-constant
example : verdictH (ins "abs" ["bf16x2"] [r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- absh-bf16x2-decimal-constant
example : verdictH (ins "abs" ["bf16x2"] [r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- absh-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'abs'"
example : verdictH (ins "abs" ["f16"] [.atom .bucket, r "%fh"])
    = .invalid := by decide +kernel
-- absh-special-register
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- absh-three-operands
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-component-source
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- absh-component-destination
example : verdictH (ins "abs" ["ftz", "f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- absh-bf16-component
example : verdictH (ins "abs" ["bf16"] [sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- absh-guard
example : verdictH (ins "abs" ["ftz", "f16"] [r "%fh", r "%fh"] (gd "%p"))
    = .accepted := by decide +kernel
-- absh-guard-component-source
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%vb" 1] (gd "%p" true))
    = .accepted := by decide +kernel
-- absh-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/abs-half.py`)
example : verdictH (ins "abs" ["f16"] [sel "%vh" 1, r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- absh-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others
example : verdictH (ins "abs" ["f16x2"] [sel "%vb" 0, r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- absh-guard-bf16-component: DEVICE: D1
example : verdictH (ins "abs" ["bf16"] [sel "%vh" 0, r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- absh-guard-not-ptx: the modifiers and the operands are checked before the guard
example : verdictH (ins "abs" ["ftz", "bf16"] [sel "%vh" 1, r "%bh"] (gd "%p"))
    = .invalid := by decide +kernel
-- absh-m-f16-f16-src: the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination; `ptxas` takes what the section lists and nothing else
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- absh-m-f16-f16-dst
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- absh-m-f16-b16-src
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- absh-m-f16-b16-dst
example : verdictH (ins "abs" ["f16"] [r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- absh-m-f16-u16-src
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- absh-m-f16-u16-dst
example : verdictH (ins "abs" ["f16"] [r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-b32-src
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16-b32-dst
example : verdictH (ins "abs" ["f16"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-f16x2-src
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- absh-m-f16-f16x2-dst
example : verdictH (ins "abs" ["f16"] [r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-b64-src
example : verdictH (ins "abs" ["f16"] [r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- absh-m-f16-b64-dst
example : verdictH (ins "abs" ["f16"] [r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-vf16-src
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- absh-m-f16-vf16-dst
example : verdictH (ins "abs" ["f16"] [sel "%vfh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- absh-m-f16-vb16-src
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- absh-m-f16-vb16-dst
example : verdictH (ins "abs" ["f16"] [sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- absh-m-f16-vb32-src
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- absh-m-f16-vb32-dst
example : verdictH (ins "abs" ["f16"] [sel "%vb" 1, r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-vf16x2-src
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- absh-m-f16-vf16x2-dst
example : verdictH (ins "abs" ["f16"] [sel "%vhx" 1, r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-vb64-src
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- absh-m-f16-vb64-dst
example : verdictH (ins "abs" ["f16"] [sel "%vd" 1, r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16-vu32-src
example : verdictH (ins "abs" ["f16"] [r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- absh-m-f16-vu32-dst
example : verdictH (ins "abs" ["f16"] [sel "%w" 1, r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-f16-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-f16-dst
example : verdictH (ins "abs" ["f16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-b16-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-b16-dst
example : verdictH (ins "abs" ["f16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-u16-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-u16-dst
example : verdictH (ins "abs" ["f16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-b32-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-m-f16x2-b32-dst
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-m-f16x2-f16x2-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%hx"])
    = .accepted := by decide +kernel
-- absh-m-f16x2-f16x2-dst
example : verdictH (ins "abs" ["f16x2"] [r "%hx", r "%br"])
    = .accepted := by decide +kernel
-- absh-m-f16x2-b64-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-b64-dst
example : verdictH (ins "abs" ["f16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vf16-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vf16-dst
example : verdictH (ins "abs" ["f16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vb16-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vb16-dst
example : verdictH (ins "abs" ["f16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vb32-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- absh-m-f16x2-vb32-dst
example : verdictH (ins "abs" ["f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- absh-m-f16x2-vf16x2-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", sel "%vhx" 1])
    = .accepted := by decide +kernel
-- absh-m-f16x2-vf16x2-dst
example : verdictH (ins "abs" ["f16x2"] [sel "%vhx" 1, r "%br"])
    = .accepted := by decide +kernel
-- absh-m-f16x2-vb64-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vb64-dst
example : verdictH (ins "abs" ["f16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vu32-src
example : verdictH (ins "abs" ["f16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- absh-m-f16x2-vu32-dst
example : verdictH (ins "abs" ["f16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16-f16-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-f16-dst
example : verdictH (ins "abs" ["bf16"] [r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-b16-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- absh-m-bf16-b16-dst
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- absh-m-bf16-u16-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- absh-m-bf16-u16-dst
example : verdictH (ins "abs" ["bf16"] [r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-b32-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16-b32-dst
example : verdictH (ins "abs" ["bf16"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-f16x2-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- absh-m-bf16-f16x2-dst
example : verdictH (ins "abs" ["bf16"] [r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-b64-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- absh-m-bf16-b64-dst
example : verdictH (ins "abs" ["bf16"] [r "%bd", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-vf16-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16-vf16-dst
example : verdictH (ins "abs" ["bf16"] [sel "%vfh" 1, r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-vb16-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- absh-m-bf16-vb16-dst
example : verdictH (ins "abs" ["bf16"] [sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- absh-m-bf16-vb32-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16-vb32-dst
example : verdictH (ins "abs" ["bf16"] [sel "%vb" 1, r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-vf16x2-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16-vf16x2-dst
example : verdictH (ins "abs" ["bf16"] [sel "%vhx" 1, r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-vb64-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16-vb64-dst
example : verdictH (ins "abs" ["bf16"] [sel "%vd" 1, r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16-vu32-src
example : verdictH (ins "abs" ["bf16"] [r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16-vu32-dst
example : verdictH (ins "abs" ["bf16"] [sel "%w" 1, r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-f16-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-f16-dst
example : verdictH (ins "abs" ["bf16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-b16-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-b16-dst
example : verdictH (ins "abs" ["bf16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-u16-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-u16-dst
example : verdictH (ins "abs" ["bf16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-b32-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-m-bf16x2-b32-dst
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- absh-m-bf16x2-f16x2-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-f16x2-dst
example : verdictH (ins "abs" ["bf16x2"] [r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-b64-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-b64-dst
example : verdictH (ins "abs" ["bf16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vf16-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vf16-dst
example : verdictH (ins "abs" ["bf16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vb16-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vb16-dst
example : verdictH (ins "abs" ["bf16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vb32-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- absh-m-bf16x2-vb32-dst
example : verdictH (ins "abs" ["bf16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- absh-m-bf16x2-vf16x2-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vf16x2-dst
example : verdictH (ins "abs" ["bf16x2"] [sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vb64-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vb64-dst
example : verdictH (ins "abs" ["bf16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vu32-src
example : verdictH (ins "abs" ["bf16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- absh-m-bf16x2-vu32-dst
example : verdictH (ins "abs" ["bf16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel


/-! ### One element

`abs` clears the sign of a number, a zero or an infinity; with `.ftz` a subnormal element of
either sign is `+0`; a NaN has no fixed result (`none`): the oracle chooses a NaN. Binary16:
the smallest normal number is `0x0400`, the largest subnormal one `0x03ff`; in the format of
`.bf16` they are `0x0080` and `0x007f`. -/

def f16e (ftz : Bool) (x : Nat) : Option Nat :=
  (AbsHalf.elem .binary16 ftz (BitVec.ofNat 16 x)).map (·.toNat)

def bf16e (x : Nat) : Option Nat :=
  (AbsHalf.elem { expBits := 8, manBits := 7 } false (BitVec.ofNat 16 x)).map (·.toNat)

-- Numbers, zeros and infinities: the sign cleared, with `.ftz` and without.
example : ([0xc000, 0x4000, 0x8000, 0x0000, 0xfbff, 0xfc00, 0x7c00].map (f16e false),
    [0xc000, 0x8000, 0xfbff, 0xfc00].map (f16e true))
    = ([some 0x4000, some 0x4000, some 0, some 0, some 0x7bff, some 0x7c00, some 0x7c00],
       [some 0x4000, some 0, some 0x7bff, some 0x7c00]) := by decide +kernel
-- Without `.ftz` subnormal numbers are supported: the smallest and the largest, of either sign.
example : [0x0001, 0x8001, 0x03ff, 0x83ff].map (f16e false)
    = [some 0x0001, some 0x0001, some 0x03ff, some 0x03ff] := by decide +kernel
-- With `.ftz` below the smallest normal number, of either sign, `+0`; from it on, the sign
-- cleared.
example : [0x0001, 0x8001, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x0401, 0x8401].map (f16e true)
    = [some 0, some 0, some 0, some 0, some 0x0400, some 0x0400, some 0x0401, some 0x0401] := by
  decide +kernel
-- `.bf16`, which has no `.ftz`: subnormal numbers are numbers.
example : [0xc000, 0x807f, 0x0001, 0x8080, 0xff80, 0xff7f].map bf16e
    = [some 0x4000, some 0x007f, some 0x0001, some 0x0080, some 0x7f80, some 0x7f7f] := by
  decide +kernel
-- NaNs, quiet and signalling, of either sign: no fixed result.
example : ([0x7e00, 0xfe00, 0x7c01, 0xfc05, 0x7fff].map (f16e false),
    [0x7c01, 0xfe00].map (f16e true), [0x7fc0, 0xff81, 0x7f81].map bf16e)
    = ([none, none, none, none, none], [none, none], [none, none, none]) := by decide +kernel

/-! ### What the model allows

With no NaN among the elements the one value with the results side by side; with a NaN, an
answer of the oracle in which that element is a NaN and the other is its result. On an RTX
5090 the NaN is `0x7fff` (`scripts/probes/abs-half.py`). -/

def allowsBits (ftz : Bool) (t : DataType) (a b : Nat) : Bool :=
  PTX.Instructions.AbsHalf.allows ⟨ftz, t, .bucket, .bucket⟩ (BitVec.ofNat _ a) (BitVec.ofNat _ b)

-- Element 0 is the low half. `abs.ftz.f16x2` of (-2, a negative subnormal number) in
-- elements (1, 0): (2, +0).
example : (allowsBits true f16x2 0xc0008001 0x40000000, allowsBits false f16x2 0xc0008001 0x40000001,
    allowsBits true f16x2 0xc0008001 0x40008000, allowsBits true f16x2 0xc0008001 0x00004000)
    = (true, true, false, false) := by decide +kernel
-- A NaN in element 0 beside -1 in element 1: any NaN there, and 1 in element 1.
example : (allowsBits false f16x2 0xbc00fc05 0x3c007fff, allowsBits false f16x2 0xbc00fc05 0x3c00fc05,
    allowsBits false f16x2 0xbc00fc05 0xbc007fff, allowsBits false f16x2 0xbc00fc05 0x3c003c00)
    = (true, true, false, false) := by decide +kernel
-- `.bf16x2`, a NaN in each element; and the scalar types.
example : (allowsBits false bf16x2 0xff81ffc0 0x7fff7fff, allowsBits false bf16x2 0xff81ffc0 0x7fff3f80,
    allowsBits false bf16 0xbf80 0x3f80, allowsBits false bf16 0xff81 0x7fff, allowsBits true f16 0x8001 0,
    allowsBits false f16 0x8001 0) = (true, false, true, true, true, false) := by decide +kernel

/-! ### When the forms are there

"Introduced in PTX ISA version 6.5. `abs.bf16` and `abs.bf16x2` introduced in PTX ISA 7.0";
"Requires `sm_53` or higher. `abs.bf16` and `abs.bf16x2` requires architecture `sm_80` or
higher". The `.f16` forms name the feature `ptxas` calls "abs.f16 or abs.f16x2", the `.bf16`
forms one each (`Instructions/Features.lean`). -/

example : (AbsHalf.features ⟨true, f16, .bucket, .bucket⟩, AbsHalf.features ⟨false, f16x2, .bucket, .bucket⟩,
    AbsHalf.features ⟨false, bf16, .bucket, .bucket⟩, AbsHalf.features ⟨false, bf16x2, .bucket, .bucket⟩)
    = ([⟨".f16"⟩, AbsHalf.f16Feature], [⟨".f16x2"⟩, AbsHalf.f16Feature],
       [⟨".bf16"⟩, AbsHalf.bf16Feature], [⟨".bf16x2"⟩, AbsHalf.bf16x2Feature]) := by
  decide +kernel

def absOn (version : Version) (sm : Nat) (type : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg b32 "%x",
      if type == "f16" || type == "bf16" then ins "abs" [type] [r "%h", r "%h"]
      else ins "abs" [type] [r "%x", r "%x"], ret]] version sm)).toOption.isSome

-- PTX 6.5 and `sm_53`; not before (the `ptxas` at hand: "Feature 'abs.f16 or abs.f16x2'
-- requires PTX ISA .version 6.5 or later").
example : (absOn ⟨6, 5⟩ 53 "f16", absOn ⟨6, 5⟩ 53 "f16x2", absOn ⟨6, 4⟩ 75 "f16",
    absOn ⟨7, 0⟩ 52 "f16x2") = (true, true, false, false) := by decide +kernel
-- PTX 7.0 and `sm_80` for the `.bf16` forms.
example : (absOn ⟨7, 0⟩ 80 "bf16", absOn ⟨7, 0⟩ 80 "bf16x2", absOn ⟨6, 5⟩ 80 "bf16",
    absOn ⟨7, 0⟩ 75 "bf16x2", absOn ⟨9, 2⟩ 120 "bf16") = (true, true, false, false, true) := by
  decide +kernel

end PTX.Tests.Instructions.AbsHalf
