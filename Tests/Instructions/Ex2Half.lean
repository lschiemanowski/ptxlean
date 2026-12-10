module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `ex2` (9.7.4.10)

What the decoder of `PTXLean/Instructions/Ex2Half.lean` says, with one example for each
probe on half-precision `ex2` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them), among them the whole matrix of the
declared type of a register against the type of the instruction (`ex2h-m-*`); which results
one element allows, for the special operands, inside the range, at the edges of the format
(overflow, the smallest normal number, subnormal results, the flushed results of `.ftz`),
for subnormal operands and for NaNs; which operands are refused at run time (D36); what the
model allows for a packed value; and when the forms are there.

What the device gives is in `Tests/Instructions/Ex2HalfVectors.lean`, which
`scripts/probes/ex2-half-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Ex2Half

open DataType PTX.Instructions
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### What `ptxas` says, and the decoder

`ex2.approx.f16`, `ex2.approx.f16x2`, `ex2.approx.ftz.bf16`, `ex2.approx.ftz.bf16x2`, and no
other modifier. The operands are registers of the types the section lists, or components of
vector registers of those types: for `.f16x2` an `.f16x2` register too, as for
half-precision `abs`. -/

-- ex2h-f16: the examples of the section: `ex2.approx.f16 h1, h0;`, `ex2.approx.f16x2 hd1, hd0;`, `ex2.approx.ftz.bf16 b1, b2;`, `ex2.approx.ftz.bf16x2 hb1, hb2;`
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- ex2h-f16x2
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-bf16
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-bf16x2
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-f16-bits: "For .f16 instruction type, operands d and a have .f16 or .b16 type"
example : verdictH (ins "ex2" ["approx", "f16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-f16-mixed
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-f16x2-register: "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- ex2h-ftz-f16: not in the syntax: `.ftz` is in the line of `.btype` only; `ptxas`: "Illegal modifier '.ftz' for instruction 'ex2'"
example : verdictH (ins "ex2" ["approx", "ftz", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-ftz-f16x2
example : verdictH (ins "ex2" ["approx", "ftz", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-bf16-no-ftz: not in the syntax: the line of `.btype` has `.ftz`; `ptxas`: ".ftz modifier required for instruction 'ex2.bf16'"
example : verdictH (ins "ex2" ["approx", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-bf16x2-no-ftz
example : verdictH (ins "ex2" ["approx", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-no-approx: `ptxas`: ".approx modifier required for instruction 'ex2'"
example : verdictH (ins "ex2" ["f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-ftz-no-approx
example : verdictH (ins "ex2" ["ftz", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-ftz-twice: `ptxas`: "Duplicate .ftz modifier"
example : verdictH (ins "ex2" ["approx", "ftz", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-approx-twice: STRICTER: the syntax of 9.7.4.10 has `.approx` once
example : verdictH (ins "ex2" ["approx", "approx", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-ftz-first: STRICTER: the syntax of 9.7.4.10 has `.approx`, then `.ftz`, then the type
example : verdictH (ins "ex2" ["ftz", "approx", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-ftz-after-type: STRICTER
example : verdictH (ins "ex2" ["approx", "bf16", "ftz"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-type-first: STRICTER
example : verdictH (ins "ex2" ["f16", "approx"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-bf16x2-type-first: STRICTER
example : verdictH (ins "ex2" ["bf16x2", "approx", "ftz"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-pred-modifier: STRICTER: the syntax of 9.7.4.10 has no modifier but `.approx`, `.ftz` and the type
example : verdictH (ins "ex2" ["approx", "pred", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-pred-after: STRICTER
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2", "pred"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-kernel: STRICTER: the name of the kernel as the source; the operands of 9.7.4.10 are registers (6.4.4)
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "k"])
    = .invalid := by decide +kernel
-- ex2h-function: STRICTER: the name of a device function as the source
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "inc"])
    = .invalid := by decide +kernel
-- ex2h-type-twice: `ptxas`: "Unexpected instruction types specified for 'ex2'"
example : verdictH (ins "ex2" ["approx", "f16", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-two-types
example : verdictH (ins "ex2" ["approx", "ftz", "bf16", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-half-and-bits
example : verdictH (ins "ex2" ["approx", "f16", "b16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-rn: `ptxas`: "Illegal modifier 'rounding' for instruction 'ex2'"
example : verdictH (ins "ex2" ["approx", "rn", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-sat: `ptxas`: "Illegal modifier '.sat' for instruction 'ex2'"
example : verdictH (ins "ex2" ["approx", "sat", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-relu
example : verdictH (ins "ex2" ["approx", "relu", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-full
example : verdictH (ins "ex2" ["full", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-constant: `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'ex2'"
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- ex2h-single-constant
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- ex2h-decimal-constant
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- ex2h-f16x2-constant
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- ex2h-bf16-constant
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- ex2h-bf16x2-constant
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- ex2h-bucket
example : verdictH (ins "ex2" ["approx", "f16"] [.atom .bucket, r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-special-register
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- ex2h-three-operands
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-component-source
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- ex2h-component-destination
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- ex2h-bf16-components
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- ex2h-f16x2-components
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vhx" 1, sel "%vhx" 0])
    = .accepted := by decide +kernel
-- ex2h-guard
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%fh"] (gd "%p"))
    = .accepted := by decide +kernel
-- ex2h-guard-component-source
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%vb" 1] (gd "%p" true))
    = .accepted := by decide +kernel
-- ex2h-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/ex2-half.py`)
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%vh" 1, r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- ex2h-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vb" 0, r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- ex2h-guard-bf16-component: DEVICE: D1
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vh" 0, r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- ex2h-guard-not-ptx: the modifiers and the operands are checked before the guard
example : verdictH (ins "ex2" ["approx", "bf16"] [sel "%vh" 1, r "%bh"] (gd "%p"))
    = .invalid := by decide +kernel
-- ex2h-m-f16-f16-src: the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination; `ptxas` takes what the section lists and nothing else
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- ex2h-m-f16-f16-dst
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- ex2h-m-f16-b16-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-m-f16-b16-dst
example : verdictH (ins "ex2" ["approx", "f16"] [r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- ex2h-m-f16-u16-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-u16-dst
example : verdictH (ins "ex2" ["approx", "f16"] [r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-b32-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-b32-dst
example : verdictH (ins "ex2" ["approx", "f16"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-f16x2-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-f16x2-dst
example : verdictH (ins "ex2" ["approx", "f16"] [r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-b64-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-b64-dst
example : verdictH (ins "ex2" ["approx", "f16"] [r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vf16-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- ex2h-m-f16-vf16-dst
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%vfh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- ex2h-m-f16-vb16-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- ex2h-m-f16-vb16-dst
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- ex2h-m-f16-vb32-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vb32-dst
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%vb" 1, r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vf16x2-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vf16x2-dst
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%vhx" 1, r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vb64-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vb64-dst
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%vd" 1, r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vu32-src
example : verdictH (ins "ex2" ["approx", "f16"] [r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16-vu32-dst
example : verdictH (ins "ex2" ["approx", "f16"] [sel "%w" 1, r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-f16-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-f16-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-b16-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-b16-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-u16-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-u16-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-b32-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-b32-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-f16x2-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%hx"])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-f16x2-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%hx", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-b64-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-b64-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vf16-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vf16-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vb16-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vb16-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vb32-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-vb32-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-vf16x2-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", sel "%vhx" 1])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-vf16x2-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vhx" 1, r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-f16x2-vb64-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vb64-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vu32-src
example : verdictH (ins "ex2" ["approx", "f16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- ex2h-m-f16x2-vu32-dst
example : verdictH (ins "ex2" ["approx", "f16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-f16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-f16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-b16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-m-bf16-b16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-m-bf16-u16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-u16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-b32-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-b32-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-f16x2-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-f16x2-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-b64-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-b64-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bd", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vf16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vf16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vfh" 1, r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vb16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- ex2h-m-bf16-vb16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- ex2h-m-bf16-vb32-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vb32-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vb" 1, r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vf16x2-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vf16x2-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vhx" 1, r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vb64-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vb64-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%vd" 1, r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vu32-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16-vu32-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16"] [sel "%w" 1, r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-f16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-f16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-b16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-b16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-u16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-u16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-b32-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-bf16x2-b32-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-bf16x2-f16x2-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-f16x2-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-b64-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-b64-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vf16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vf16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vb16-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vb16-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vb32-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- ex2h-m-bf16x2-vb32-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- ex2h-m-bf16x2-vf16x2-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vf16x2-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vb64-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vb64-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vu32-src
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- ex2h-m-bf16x2-vu32-dst
example : verdictH (ins "ex2" ["approx", "ftz", "bf16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel

/-! ### One element

`allowsBits t a b`: the model allows the bits `b` for the operand `a`. Binary16: the
smallest normal number is `0x0400`, the smallest subnormal one `0x0001` (`2^-24`), the
largest number `0x7bff` (65504); in the format of `.bf16` `0x0080` (`2^-126`), `0x0001`
(`2^-133`) and `0x7f7f`. The results here are those of the reference of
`scripts/probes/ex2-half.py` as well. -/

def allowsBits (t : DataType) (a b : Nat) : Bool :=
  Ex2Half.allows ⟨t, .bucket, .bucket⟩ (BitVec.ofNat _ a) (BitVec.ofNat _ b)

-- `2^1.5 = 2.8284...`: `0x41a7` to `0x41a9` (2.8262, 2.8281, 2.8301) are within `2^-9.9` of it, `0x41a6` and `0x41aa` (2.8242, 2.8320) are not; no negative result.
example : [0x41a6, 0x41a7, 0x41a8, 0x41a9, 0x41aa, 0xc1a8].map (allowsBits f16 0x3e00)
    = [false, true, true, true, false, false] := by decide +kernel
-- The table: `-Inf` gives `+0` and nothing else.
example : [0x0000, 0x8000, 0x0001].map (allowsBits f16 0xfc00)
    = [true, false, false] := by decide +kernel
-- A zero of either sign gives `+1` and nothing else.
example : [0x3c00, 0x3c01, 0x3bff].map (allowsBits f16 0x8000)
    = [true, false, false] := by decide +kernel
-- `+Inf` gives `+Inf`.
example : [0x7c00, 0x7bff].map (allowsBits f16 0x7c00)
    = [true, false] := by decide +kernel
-- A NaN gives any NaN.
example : [0x7fff, 0x7e00, 0xfe00, 0x3c00].map (allowsBits f16 0x7e00)
    = [true, true, true, false] := by decide +kernel
-- Subnormal operands are numbers: `2^x` next to 1, and `1 - 2^-10` to `1 + 2^-10` are within the bound.
example : [0x3bfd, 0x3bfe, 0x3bff, 0x3c00, 0x3c01, 0x3c02].map (allowsBits f16 0x0001)
    = [false, true, true, true, true, false] := by decide +kernel
-- The other sign.
example : [0x3bfe, 0x3c01, 0x3c02].map (allowsBits f16 0x8001)
    = [true, true, false] := by decide +kernel
-- `x = 16`: `2^16` is the power of two above the largest number (65504), which `+Inf` counts as: `+Inf`, 65504 and 65472 are within the bound, 65440 is not.
example : [0x7c00, 0x7bff, 0x7bfe, 0x7bfd].map (allowsBits f16 0x4c00)
    = [true, true, true, false] := by decide +kernel
-- `x = 15.9921875`, the largest number below 16: `2^x = 65181.7...`; no `+Inf` and not the largest number.
example : [0x7c00, 0x7bff, 0x7bf6, 0x7bf5, 0x7bf4, 0x7bf3, 0x7bf2, 0x7bf1].map (allowsBits f16 0x4bff)
    = [false, false, true, true, true, true, false, false] := by decide +kernel
-- From the next number above 16 on only `+Inf`: `x = 16.015625`.
example : [0x7c00, 0x7bff].map (allowsBits f16 0x4c01)
    = [true, false] := by decide +kernel
-- `x = 17`, where `bounds` takes `2^17` without the enclosure.
example : [0x7c00, 0x7bff].map (allowsBits f16 0x4c40)
    = [true, false] := by decide +kernel
-- The largest number.
example : [0x7c00, 0x7bff].map (allowsBits f16 0x7bff)
    = [true, false] := by decide +kernel
-- `x = -14`: `2^x` is the smallest normal number; the largest subnormal number and the number above it are within `2^-9.9` of it.
example : [0x03fe, 0x03ff, 0x0400, 0x0401, 0x0402].map (allowsBits f16 0xcb00)
    = [false, true, true, true, false] := by decide +kernel
-- `x = -20`: `2^x` is 16 smallest subnormal numbers, which is the only number within the bound (15 and 17 are 1/16 off); the device gives it, so this operand is defined.
example : [0x000e, 0x000f, 0x0010, 0x0011, 0x0012].map (allowsBits f16 0xcd00)
    = [false, false, true, false, false] := by decide +kernel
-- `x = -24`: `2^x` is the smallest subnormal number, the only result; not `+0`.
example : [0x0000, 0x0001, 0x0002, 0x8000].map (allowsBits f16 0xce00)
    = [false, true, false, false] := by decide +kernel
-- `.bf16`: `2^1.5`: `0x4034` to `0x4036` (2.8125, 2.828125, 2.84375) are within `2^-7`, `0x4037` (2.859375) is not.
example : [0x4034, 0x4035, 0x4036, 0x4037].map (allowsBits bf16 0x3fc0)
    = [true, true, true, false] := by decide +kernel
-- With `.ftz` a subnormal operand of either sign is a zero, and gives `+1` exactly, as the table of `.ftz.bf16` says.
example : [0x3f80, 0x3f81, 0x3f7f].map (allowsBits bf16 0x0001)
    = [true, false, false] := by decide +kernel
-- The other sign.
example : [0x3f80, 0x3f7f].map (allowsBits bf16 0x8001)
    = [true, false] := by decide +kernel
-- The largest negative subnormal number.
example : [0x3f80].map (allowsBits bf16 0x807f)
    = [true] := by decide +kernel
-- `x = -126`: `2^x` is the smallest normal number: it and the one above it are within `2^-7`, and `+0`, as `2^x (1 - 2^-7)` is below the smallest normal number; no subnormal result and not `-0`.
example : [0x0000, 0x0080, 0x0081, 0x0082, 0x007f, 0x8000].map (allowsBits bf16 0xc2fc)
    = [true, true, true, false, false, false] := by decide +kernel
-- `x = -125.5`: `2^x (1 - 2^-7)` is above the smallest normal number: no `+0`.
example : [0x0000, 0x00b4, 0x00b5, 0x00b6].map (allowsBits bf16 0xc2fb)
    = [false, true, true, true] := by decide +kernel
-- `x = -127`: `2^x` and everything within `2^-7` of it is below the smallest normal number, which `.ftz` flushes: `+0` only.
example : [0x0000, 0x0080, 0x0040].map (allowsBits bf16 0xc2fe)
    = [true, false, false] := by decide +kernel
-- `x = -135`, where `bounds` takes `2^-135`: `+0` only.
example : [0x0000, 0x0001, 0x0080].map (allowsBits bf16 0xc307)
    = [true, false, false] := by decide +kernel
-- `x = 128`: `2^128` is the power of two above the largest number: `+Inf`, the largest number and the one below it.
example : [0x7f80, 0x7f7f, 0x7f7e].map (allowsBits bf16 0x4300)
    = [true, true, true] := by decide +kernel
-- `x = 127.5`, the largest number below 128: no `+Inf`.
example : [0x7f80, 0x7f7f, 0x7f36, 0x7f35, 0x7f34].map (allowsBits bf16 0x42ff)
    = [false, false, true, true, true] := by decide +kernel
-- The tables of `.ftz.bf16`.
example : [0x0000, 0x8000].map (allowsBits bf16 0xff80)
    = [true, false] := by decide +kernel
-- `+Inf`.
example : [0x7f80].map (allowsBits bf16 0x7f80)
    = [true] := by decide +kernel
-- A NaN.
example : [0x7fff, 0x3f80].map (allowsBits bf16 0x7fc1)
    = [true, false] := by decide +kernel

/-! ### Refused at run time (D36)

`.f16` where `2^x` is below `2^-14` and `2^x` rounded toward zero, the device's result, is
not within the bound. At `-20` and `-24` it is `2^x` itself (`2^x` is a number), and the
operand is defined; at `-20.03125` (`0xcd01`) it is 15 smallest subnormal numbers, 4% off;
from `-25` (`0xce40`) down it is `+0`. `-14` and above are not below the smallest normal
number, nor is any positive operand or the subnormal operand `0x8001`. -/

def refusedBits (t : DataType) (a : Nat) : Bool :=
  Ex2Half.refused ⟨t, .bucket, .bucket⟩ (BitVec.ofNat _ a)

example : [0xcd00, 0xcd01, 0xce00, 0xce40, 0xce80, 0xcf80, 0xfbff, 0xcb00, 0xcbff, 0xcc00, 0x4e40, 0x8001].map (refusedBits f16)
    = [false, true, false, true, true, true, true, false, true, false, false, false] := by decide +kernel
-- An element of `.f16x2`: one refused element refuses the operand; `.bf16` refuses nothing.
example : (refusedBits f16x2 0x3c00ce40, refusedBits f16x2 0xce403c00, refusedBits f16x2 0xcd003c00,
    refusedBits bf16 0xc307, refusedBits bf16x2 0xc307c307) = (true, true, false, false, false) := by decide +kernel
-- The reason names the form that was decoded.
example : (Ex2Half.refusedReason f16, Ex2Half.refusedReason f16x2)
    = ("ex2.approx.f16: 2^a of an element is below the smallest normal number, and the " ++
        "device's result there, 2^a rounded toward zero, is not within the relative bound " ++
        "(docs/deviations.md, D36)",
       "ex2.approx.f16x2: 2^a of an element is below the smallest normal number, and the " ++
        "device's result there, 2^a rounded toward zero, is not within the relative bound " ++
        "(docs/deviations.md, D36)") := by decide +kernel

/-! ### A packed value

Element 0 is the low half, and each element is allowed by itself. -/

-- `ex2.approx.f16x2` of (`-Inf`, 1.5) in elements (1, 0): (`+0`, 2.828...); not the two
-- swapped, and not `-0` in element 1.
example : (allowsBits f16x2 0xfc003e00 0x000041a8, allowsBits f16x2 0xfc003e00 0x41a80000,
    allowsBits f16x2 0xfc003e00 0x800041a8, allowsBits f16x2 0xfc003e00 0x000041a9)
    = (true, false, false, true) := by decide +kernel
-- `ex2.approx.ftz.bf16x2` of (a NaN, a subnormal number): (a NaN, `+1`).
example : (allowsBits bf16x2 0x7fc10001 0x7fff3f80, allowsBits bf16x2 0x7fc10001 0x3f803f80,
    allowsBits bf16x2 0x7fc10001 0x7fff3f81) = (true, false, false) := by decide +kernel

/-! ### When the forms are there

"Introduced in PTX ISA version 7.0. `ex2.approx.ftz.{bf16/bf16x2}` introduced in PTX ISA
version 7.8"; "Requires `sm_75` or higher. `ex2.approx.ftz.{bf16/bf16x2}` requires `sm_90` or
higher". The `.f16` forms name the feature `ptxas` calls "ex2.f16/f16x2", the `.bf16` forms
"ex2.bf16" and "ex2.bf16x2" (`Instructions/Features.lean`). -/

example : (Ex2Half.features ⟨f16, .bucket, .bucket⟩, Ex2Half.features ⟨f16x2, .bucket, .bucket⟩,
    Ex2Half.features ⟨bf16, .bucket, .bucket⟩, Ex2Half.features ⟨bf16x2, .bucket, .bucket⟩)
    = ([⟨".f16"⟩, Ex2Half.f16Feature], [⟨".f16x2"⟩, Ex2Half.f16Feature],
       [⟨".bf16"⟩, Ex2Half.bf16Feature], [⟨".bf16x2"⟩, Ex2Half.bf16x2Feature]) := by
  decide +kernel

def ex2On (version : Version) (sm : Nat) (type : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg b32 "%x",
      if type == "f16" then ins "ex2" ["approx", "f16"] [r "%h", r "%h"]
      else if type == "f16x2" then ins "ex2" ["approx", "f16x2"] [r "%x", r "%x"]
      else if type == "bf16" then ins "ex2" ["approx", "ftz", "bf16"] [r "%h", r "%h"]
      else ins "ex2" ["approx", "ftz", "bf16x2"] [r "%x", r "%x"], ret]] version sm)).toOption.isSome

-- PTX 7.0 and `sm_75`; not before (the `ptxas` at hand: "Feature 'ex2.f16/f16x2' requires PTX
-- ISA .version 7.0 or later").
example : (ex2On ⟨7, 0⟩ 75 "f16", ex2On ⟨7, 0⟩ 75 "f16x2", ex2On ⟨6, 5⟩ 75 "f16",
    ex2On ⟨7, 0⟩ 72 "f16x2") = (true, true, false, false) := by decide +kernel
-- PTX 7.8 and `sm_90` for the `.bf16` forms ("Feature 'ex2.bf16' requires .target sm_90 or
-- higher", "requires PTX ISA .version 7.8 or later").
example : (ex2On ⟨7, 8⟩ 90 "bf16", ex2On ⟨7, 8⟩ 90 "bf16x2", ex2On ⟨7, 7⟩ 90 "bf16",
    ex2On ⟨7, 8⟩ 89 "bf16x2", ex2On ⟨7, 8⟩ 80 "bf16", ex2On ⟨9, 2⟩ 120 "bf16")
    = (true, true, false, false, false, true) := by decide +kernel

end PTX.Tests.Instructions.Ex2Half
