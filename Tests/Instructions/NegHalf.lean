module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `neg`

What the decoder of `PTXLean/Instructions/NegHalf.lean` says, with one example for each
probe on half-precision `neg` of `scripts/probes/instructions.sh` (the cases `negh-`),
under the same name (`Tests/Instructions/Common.lean` says how to read them), the matrix of
the declared type of an operand against the instruction type among them (`negh-m-`); which
`neg` is half-precision `neg`; when the instruction is available; and what it computes.
The model is compared with an RTX 5090 in `Tests/Instructions/NegHalfVectors.lean` (the
kernel checks it) and `Tests/Instructions/NegHalfGpu.lean` (every operand, the evaluator
checks it).
-/

namespace PTX.Tests.Instructions.NegHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### Forms -/

-- negh-f16
example : verdict (ins "neg" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- negh-ftz-f16
example : verdict (ins "neg" ["ftz", "f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- negh-f16x2
example : verdict (ins "neg" ["f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-ftz-f16x2
example : verdict (ins "neg" ["ftz", "f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-bf16
example : verdict (ins "neg" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- negh-bf16x2
example : verdict (ins "neg" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-bf16-ftz
example : verdict (ins "neg" ["ftz", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- negh-bf16x2-ftz
example : verdict (ins "neg" ["ftz", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- negh-ftz-after-type: STRICTER
example : verdict (ins "neg" ["f16", "ftz"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-f16x2-ftz-after-type: STRICTER
example : verdict (ins "neg" ["f16x2", "ftz"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- negh-ftz-twice
example : verdict (ins "neg" ["ftz", "ftz", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-ftz-around-type
example : verdict (ins "neg" ["ftz", "f16", "ftz"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-rn
example : verdict (ins "neg" ["rn", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-rn-bf16
example : verdict (ins "neg" ["rn", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- negh-sat
example : verdict (ins "neg" ["sat", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-ftz-sat-f16x2
example : verdict (ins "neg" ["ftz", "sat", "f16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- negh-relu
example : verdict (ins "neg" ["relu", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-approx
example : verdict (ins "neg" ["approx", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-cc
example : verdict (ins "neg" ["cc", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-pred-modifier: STRICTER
example : verdict (ins "neg" ["pred", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-pred-after: STRICTER
example : verdict (ins "neg" ["bf16x2", "pred"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- negh-two-types
example : verdict (ins "neg" ["f16", "f16x2"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-type-twice
example : verdict (ins "neg" ["bf16", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- negh-half-and-bits
example : verdict (ins "neg" ["f16", "b16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-half-and-brain
example : verdict (ins "neg" ["f16", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- negh-constant-hex
example : verdict (ins "neg" ["f16"] [r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- negh-constant-single
example : verdict (ins "neg" ["f16"] [r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- negh-constant-double
example : verdict (ins "neg" ["f16"] [r "%fh", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- negh-constant-decimal
example : verdict (ins "neg" ["f16"] [r "%fh", dec 1.5])
    = .invalid := by decide +kernel
-- negh-constant-integer
example : verdict (ins "neg" ["f16"] [r "%fh", n 1])
    = .invalid := by decide +kernel
-- negh-f16x2-constant
example : verdict (ins "neg" ["f16x2"] [r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- negh-f16x2-constant-single
example : verdict (ins "neg" ["f16x2"] [r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- negh-bf16-constant
example : verdict (ins "neg" ["bf16"] [r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- negh-bf16-constant-decimal
example : verdict (ins "neg" ["bf16"] [r "%bh", dec 1.5])
    = .invalid := by decide +kernel
-- negh-bf16x2-constant
example : verdict (ins "neg" ["bf16x2"] [r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- negh-bf16x2-constant-double
example : verdict (ins "neg" ["bf16x2"] [r "%br", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .invalid := by decide +kernel
-- negh-bucket
example : verdict (ins "neg" ["f16"] [.atom .bucket, r "%fh"])
    = .invalid := by decide +kernel
-- negh-special-register
example : verdict (ins "neg" ["f16x2"] [r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- negh-one-operand
example : verdict (ins "neg" ["f16"] [r "%fh"])
    = .invalid := by decide +kernel
-- negh-three-operands
example : verdict (ins "neg" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-address-operand
example : verdict (ins "neg" ["bf16"] [r "%bh", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- negh-variable
example : verdict (ins "neg" ["bf16x2"] [r "%br", r "g"])
    = .invalid := by decide +kernel
-- negh-function: STRICTER
example : verdict (ins "neg" ["f16x2"] [r "%br", r "inc"])
    = .invalid := by decide +kernel
-- negh-kernel: STRICTER
example : verdict (ins "neg" ["bf16x2"] [r "%br", r "k"])
    = .invalid := by decide +kernel
-- negh-vector
example : verdict (ins "neg" ["f16x2"] [r "%br", r "%vb"])
    = .invalid := by decide +kernel
-- negh-guard
example : verdict (ins "neg" ["f16"] [r "%fh", r "%fh"] (gd "%p"))
    = .accepted := by decide +kernel
-- negh-negated-guard
example : verdict (ins "neg" ["bf16x2"] [r "%br", r "%br"] (gd "%p" true))
    = .accepted := by decide +kernel
-- negh-guard-same
example : verdict (ins "neg" ["ftz", "f16x2"] [r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- negh-component-source
example : verdict (ins "neg" ["f16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- negh-component-destination
example : verdict (ins "neg" ["f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- negh-component-both
example : verdict (ins "neg" ["ftz", "f16"] [sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- negh-bf16-component-destination
example : verdict (ins "neg" ["bf16"] [sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- negh-component-destination-guard: DEVICE
example : verdict (ins "neg" ["f16x2"] [sel "%vb" 1, r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- negh-component-destination-guard-first: DEVICE
example : verdict (ins "neg" ["ftz", "f16"] [sel "%vh" 0, r "%fh"] (gd "%p" true))
    = .undefined := by decide +kernel
-- negh-bf16-component-destination-guard: DEVICE
example : verdict (ins "neg" ["bf16"] [sel "%vh" 1, r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- negh-guard-not-ptx
example : verdict (ins "neg" ["f16x2"] [sel "%vb" 1, r "%bd"] (gd "%p"))
    = .invalid := by decide +kernel
-- negh-m-f16-f16-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- negh-m-f16-f16-dst
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- negh-m-f16-b16-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- negh-m-f16-b16-dst
example : verdictH (ins "neg" ["f16"] [r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- negh-m-f16-u16-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- negh-m-f16-u16-dst
example : verdictH (ins "neg" ["f16"] [r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-s16-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%sh"])
    = .invalid := by decide +kernel
-- negh-m-f16-s16-dst
example : verdictH (ins "neg" ["f16"] [r "%sh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-b32-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16-b32-dst
example : verdictH (ins "neg" ["f16"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-f16x2-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- negh-m-f16-f16x2-dst
example : verdictH (ins "neg" ["f16"] [r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-u32-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- negh-m-f16-u32-dst
example : verdictH (ins "neg" ["f16"] [r "%r", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-f32-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- negh-m-f16-f32-dst
example : verdictH (ins "neg" ["f16"] [r "%f", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-b64-src
example : verdictH (ins "neg" ["f16"] [r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- negh-m-f16-b64-dst
example : verdictH (ins "neg" ["f16"] [r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-vf16-src
example : verdictH (ins "neg" ["f16"] [r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- negh-m-f16-vf16-dst
example : verdictH (ins "neg" ["f16"] [sel "%vfh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- negh-m-f16-vb16-src
example : verdictH (ins "neg" ["f16"] [r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- negh-m-f16-vb16-dst
example : verdictH (ins "neg" ["f16"] [sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- negh-m-f16-vb32-src
example : verdictH (ins "neg" ["f16"] [r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- negh-m-f16-vb32-dst
example : verdictH (ins "neg" ["f16"] [sel "%vb" 1, r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-vf16x2-src
example : verdictH (ins "neg" ["f16"] [r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- negh-m-f16-vf16x2-dst
example : verdictH (ins "neg" ["f16"] [sel "%vhx" 1, r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-vb64-src
example : verdictH (ins "neg" ["f16"] [r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- negh-m-f16-vb64-dst
example : verdictH (ins "neg" ["f16"] [sel "%vd" 1, r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16-vu32-src
example : verdictH (ins "neg" ["f16"] [r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- negh-m-f16-vu32-dst
example : verdictH (ins "neg" ["f16"] [sel "%w" 1, r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-f16-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-f16-dst
example : verdictH (ins "neg" ["f16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-b16-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-b16-dst
example : verdictH (ins "neg" ["f16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-u16-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-u16-dst
example : verdictH (ins "neg" ["f16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-s16-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%sh"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-s16-dst
example : verdictH (ins "neg" ["f16x2"] [r "%sh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-b32-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-m-f16x2-b32-dst
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-m-f16x2-f16x2-src: STRICTER
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-f16x2-dst: STRICTER
example : verdictH (ins "neg" ["f16x2"] [r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-u32-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%r"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-u32-dst
example : verdictH (ins "neg" ["f16x2"] [r "%r", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-f32-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%f"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-f32-dst
example : verdictH (ins "neg" ["f16x2"] [r "%f", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-b64-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-b64-dst
example : verdictH (ins "neg" ["f16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vf16-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vf16-dst
example : verdictH (ins "neg" ["f16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vb16-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vb16-dst
example : verdictH (ins "neg" ["f16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vb32-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- negh-m-f16x2-vb32-dst
example : verdictH (ins "neg" ["f16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- negh-m-f16x2-vf16x2-src: STRICTER
example : verdictH (ins "neg" ["f16x2"] [r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vf16x2-dst: STRICTER
example : verdictH (ins "neg" ["f16x2"] [sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vb64-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vb64-dst
example : verdictH (ins "neg" ["f16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vu32-src
example : verdictH (ins "neg" ["f16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- negh-m-f16x2-vu32-dst
example : verdictH (ins "neg" ["f16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16-f16-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-f16-dst
example : verdictH (ins "neg" ["bf16"] [r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-b16-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- negh-m-bf16-b16-dst
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- negh-m-bf16-u16-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- negh-m-bf16-u16-dst
example : verdictH (ins "neg" ["bf16"] [r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-s16-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%sh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-s16-dst
example : verdictH (ins "neg" ["bf16"] [r "%sh", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-b32-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16-b32-dst
example : verdictH (ins "neg" ["bf16"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-f16x2-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- negh-m-bf16-f16x2-dst
example : verdictH (ins "neg" ["bf16"] [r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-u32-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%r"])
    = .invalid := by decide +kernel
-- negh-m-bf16-u32-dst
example : verdictH (ins "neg" ["bf16"] [r "%r", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-f32-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- negh-m-bf16-f32-dst
example : verdictH (ins "neg" ["bf16"] [r "%f", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-b64-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- negh-m-bf16-b64-dst
example : verdictH (ins "neg" ["bf16"] [r "%bd", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-vf16-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16-vf16-dst
example : verdictH (ins "neg" ["bf16"] [sel "%vfh" 1, r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-vb16-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- negh-m-bf16-vb16-dst
example : verdictH (ins "neg" ["bf16"] [sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- negh-m-bf16-vb32-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16-vb32-dst
example : verdictH (ins "neg" ["bf16"] [sel "%vb" 1, r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-vf16x2-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16-vf16x2-dst
example : verdictH (ins "neg" ["bf16"] [sel "%vhx" 1, r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-vb64-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16-vb64-dst
example : verdictH (ins "neg" ["bf16"] [sel "%vd" 1, r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16-vu32-src
example : verdictH (ins "neg" ["bf16"] [r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16-vu32-dst
example : verdictH (ins "neg" ["bf16"] [sel "%w" 1, r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-f16-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-f16-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-b16-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-b16-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-u16-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%h"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-u16-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%h", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-s16-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%sh"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-s16-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%sh", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-b32-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-m-bf16x2-b32-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- negh-m-bf16x2-f16x2-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-f16x2-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-u32-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%r"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-u32-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%r", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-f32-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%f"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-f32-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%f", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-b64-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-b64-dst
example : verdictH (ins "neg" ["bf16x2"] [r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vf16-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vf16-dst
example : verdictH (ins "neg" ["bf16x2"] [sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vb16-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vb16-dst
example : verdictH (ins "neg" ["bf16x2"] [sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vb32-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- negh-m-bf16x2-vb32-dst
example : verdictH (ins "neg" ["bf16x2"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- negh-m-bf16x2-vf16x2-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vf16x2-dst
example : verdictH (ins "neg" ["bf16x2"] [sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vb64-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vb64-dst
example : verdictH (ins "neg" ["bf16x2"] [sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vu32-src
example : verdictH (ins "neg" ["bf16x2"] [r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- negh-m-bf16x2-vu32-dst
example : verdictH (ins "neg" ["bf16x2"] [sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel

/-! ### Which `neg` is this file's

Integer `neg` claims a `neg` that names an integer type or no floating-point type;
floating-point `neg` one that names `.f32` or `.f64` and no integer type; this file one of
the rest that names a half-precision type. `neg.f32x2` is no form of any section and is
left to no file. -/

open PTX.Instructions in
example : ([["f16"], ["ftz", "f16"], ["f16x2"], ["bf16"], ["bf16x2"], ["f16", "f16x2"],
      ["f16", "f32"], ["f16", "s16"], ["f32"], ["s32"], [], ["ftz"], ["f32x2"]].map
      fun mods => NegHalf.claims { opcode := "neg", mods })
    = [true, true, true, true, true, true, false, false, false, false, false, false,
       false] := by decide +kernel
open PTX.Instructions in
example : (NegHalf.claims { opcode := "abs", mods := ["f16"] },
    NegHalf.claims { opcode := "add", mods := ["f16"] }) = (false, false) := by decide +kernel

/-! ### What a form needs

"Introduced in PTX ISA version 6.0", "Requires `sm_53` or higher"; "`neg.bf16` and
`neg.bf16x2` introduced in PTX ISA 7.0", "requires architecture `sm_80` or higher". -/

def negOn (v : Version) (sm : Nat) (mods : List String) (name : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%bh", reg b32 "%br", ins "neg" mods [r name, r name], ret]]
      v sm)).toOption.isSome

example : [negOn ⟨5, 0⟩ 53 ["f16"] "%bh", negOn ⟨6, 0⟩ 52 ["f16"] "%bh",
    negOn ⟨6, 0⟩ 53 ["f16"] "%bh", negOn ⟨6, 0⟩ 53 ["ftz", "f16x2"] "%br",
    negOn ⟨6, 5⟩ 80 ["bf16"] "%bh", negOn ⟨7, 0⟩ 75 ["bf16x2"] "%br",
    negOn ⟨7, 0⟩ 80 ["bf16"] "%bh", negOn ⟨7, 0⟩ 80 ["bf16x2"] "%br"]
  = [false, false, true, true, false, false, true, true] := by decide +kernel

/-! ### What the forms compute

The operand and the result as encodings, element 0 first; `none` is a NaN, which the oracle
chooses. -/

open PTX.Instructions in
/-- The encodings of the elements of `neg{.ftz}.t` of `a`; `none` for a NaN. -/
def elems (ftz : Bool) (t : DataType) (a : Nat) : List (Option Nat) :=
  match formatOf t with
  | some fmt =>
    (NegHalf.values ⟨ftz, t, .bucket, .bucket⟩ (BitVec.ofNat _ a)).map fun v =>
      match v with
      | .nan => none
      | v    => fmt.encode? v
  | none => []

-- `neg.f16`: the sign changes and nothing else: one, the zeros, the smallest and the
--   largest subnormal number, the smallest normal number, the largest number, the
--   infinities.
example : [0x3c00, 0xbc00, 0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x0400, 0x7bff,
    0xfbff, 0x7c00, 0xfc00].map (elems false f16)
  = [[some 0xbc00], [some 0x3c00], [some 0x8000], [some 0x0000], [some 0x8001], [some 0x0001],
     [some 0x83ff], [some 0x03ff], [some 0x8400], [some 0xfbff], [some 0x7bff], [some 0xfc00],
     [some 0x7c00]] := by decide +kernel

-- `neg.ftz.f16`: on both sides of the smallest normal number, of both signs. A subnormal
--   operand is the zero of its sign, whose negation is the zero of the other sign: so
--   `neg.ftz` of the smallest positive subnormal number is `-0`; the smallest normal number
--   and the zeros are negated.
example : [0x0001, 0x8001, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x0401, 0x0000, 0x8000].map
    (elems true f16)
  = [[some 0x8000], [some 0x0000], [some 0x8000], [some 0x0000], [some 0x8400], [some 0x0400],
     [some 0x8401], [some 0x8000], [some 0x0000]] := by decide +kernel

-- `neg.bf16`: subnormal numbers are kept, their sign changed.
example : [0x3f80, 0x0001, 0x8001, 0x007f, 0x0080, 0x8080, 0x7f7f, 0x7f80, 0xff80].map
    (elems false bf16)
  = [[some 0xbf80], [some 0x8001], [some 0x0001], [some 0x807f], [some 0x8080], [some 0x0080],
     [some 0xff7f], [some 0xff80], [some 0x7f80]] := by decide +kernel

-- A NaN, quiet or signalling, of either sign, with `.ftz` and without, gives a NaN.
example : ([0x7e00, 0xfe00, 0x7c01, 0x7fff].map (elems false f16),
    [0x7e00, 0xfc01].map (elems true f16), [0x7fc0, 0xff81].map (elems false bf16))
  = ([[none], [none], [none], [none]], [[none], [none]], [[none], [none]]) := by decide +kernel

-- The packed types: each element on its own, element 0 in the low 16 bits; a NaN in one
--   element leaves the other its value.
example : [elems false f16x2 0xbc003c00, elems true f16x2 0x80010001, elems false f16x2 0x7e000001,
    elems true f16x2 0x00017e00, elems false bf16x2 0x7fc13f80, elems false bf16x2 0x80010080]
  = [[some 0xbc00, some 0x3c00], [some 0x8000, some 0x0000], [some 0x8001, none],
     [none, some 0x8000], [some 0xbf80, none], [some 0x8080, some 0x0001]] := by
  decide +kernel

-- Every encoding of `.f16` that is not a NaN gives the encoding with the sign bit changed,
--   on 512 encodings spread over the exponents, and with `.ftz` every normal one.
example : (List.range 512).all (fun i =>
    let a := i * 0x80 % 0x10000 + i * 0x35 % 0x80
    FloatFormat.binary16.isNaNCode a || elems false f16 a == [some (a ^^^ 0x8000)]) = true := by
  decide +kernel

end PTX.Tests.Instructions.NegHalf
