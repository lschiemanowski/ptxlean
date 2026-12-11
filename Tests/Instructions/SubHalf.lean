module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `sub`

What the decoder of `PTXLean/Instructions/SubHalf.lean` says, with one example for each
probe on half-precision `sub` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the instruction computes
for the four types, with the results an RTX 5090 gave for the same operands; kernels in
which the oracle chooses a NaN for one element; and kernels with a half-precision `mul`
and a `sub` under each choice of the assembler, with what the device gave at `-O0` and
`-O3` (`scripts/probes/sub-half-fusion.py`). The results of the device on the cases of
`scripts/probes/sub-half.py` are in `Tests/Instructions/SubHalfVectors.lean`, checked by
the kernel.
-/

namespace PTX.Tests.Instructions.SubHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### Forms -/

-- subh-bits-register
example : verdict (ins "sub" ["f16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-bits-destination
example : verdict (ins "sub" ["f16"] [r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-rn
example : verdict (ins "sub" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-modifiers
example : verdict (ins "sub" ["rn", "ftz", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-rz: `.rn` is the only rounding mode
example : verdict (ins "sub" ["rz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-rm
example : verdict (ins "sub" ["rm", "ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-rp-bf16x2
example : verdict (ins "sub" ["rp", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-single-register
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- subh-single-destination
example : verdict (ins "sub" ["f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-u16-register
example : verdict (ins "sub" ["f16"] [r "%fh", r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- subh-s16-register
example : verdict (ins "sub" ["f16"] [r "%fh", r "%sh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-b32-register
example : verdict (ins "sub" ["f16"] [r "%fh", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- subh-constant: no constant of any kind is an operand of the four types
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- subh-constant-single
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- subh-constant-double
example : verdict (ins "sub" ["f16"] [r "%fh", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%fh"])
    = .invalid := by decide +kernel
-- subh-constant-hex
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- subh-constant-integer
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", n 1])
    = .invalid := by decide +kernel
-- subh-component-source
example : verdict (ins "sub" ["f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- subh-component-destination
example : verdict (ins "sub" ["f16"] [sel "%vh" 0, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-component-destination-rounded
example : verdict (ins "sub" ["rn", "ftz", "f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-component-destination-guard: DEVICE: under a guard that does not hold the device
--  writes the first component into the second (D1); the first is refused with the others
example : verdict (ins "sub" ["f16"] [sel "%vh" 1, r "%fh", r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- subh-component-destination-guard-first: DEVICE (D1)
example : verdict (ins "sub" ["rn", "f16"] [sel "%vh" 0, r "%fh", r "%fh"] (gd "%p" true))
    = .undefined := by decide +kernel
-- subh-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "sub" ["sat", "f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- subh-sat-component-rounded: DEVICE (D2)
example : verdict (ins "sub" ["rn", "ftz", "sat", "f16"] [sel "%vh" 0, r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- subh-sat-component-source
example : verdict (ins "sub" ["sat", "f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- subh-wide-component
example : verdict (ins "sub" ["f16"] [r "%fh", sel "%vb" 0, r "%fh"])
    = .invalid := by decide +kernel
-- subh-special-register
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- subh-bucket
example : verdict (ins "sub" ["f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-cc
example : verdict (ins "sub" ["cc", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-two-types: a half-precision type with another type is this file's (`SubHalf.claims`),
--  and not PTX
example : verdict (ins "sub" ["f16", "s32"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-type-twice
example : verdict (ins "sub" ["f16", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-packed-and-integer
example : verdict (ins "sub" ["f16x2", "u32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-integer-first
example : verdict (ins "sub" ["s16", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-single-and-packed: `.f32` with a packed type is not the shape of mixed-precision `sub`
example : verdict (ins "sub" ["f32", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-mixed-packed-f16x2: NEWER: the packed forms of mixed-precision `sub` (9.7.5.2, PTX 9.4)
--  are not this file's (`SubHalf.mixedTypes`, review round 1, finding 1), but
--  `Instructions/SubMixed.lean`'s; this `ptxas` does not know PTX 9.4 and rejects them
example : verdict (ins "sub" ["rn", "f32x2", "f16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- subh-mixed-packed-bf16x2: NEWER
example : verdict (ins "sub" ["f32x2", "bf16x2", "f32x2"] [r "%bd", r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- subh-mixed-packed-down-f16x2: PART: refused by mixed-precision `sub`, whose section does
--  not say what `.ftz` does here
example : verdict (ins "sub" ["rz", "ftz", "f16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- subh-mixed-packed-down-bf16x2: NEWER
example : verdict (ins "sub" ["rz", "bf16x2", "f32x2", "f32x2"] [r "%br", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- With other modifiers or operands mixed-precision `sub` decides them too (9.7.5.2).
example : (verdict (ins "sub" ["sat", "f32x2", "f16x2", "f32x2"] [r "%br", r "%br", r "%br"]),
    verdict (ins "sub" ["f32", "bf16"] [r "%bh", r "%bh", r "%bh"]))
    = (.invalid, .invalid) := by decide +kernel
-- subh-mixed-shape-operands: `.f32` with `.f16` is mixed-precision `sub` (9.7.5.2,
--  `Instructions/SubMixed.lean`); `ptxas` rejects these operands, and so does it
example : verdict (ins "sub" ["f32", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-satfinite
example : verdict (ins "sub" ["rn", "satfinite", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "sub" ["sat", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-f16x2-sat-twice: STRICTER
example : verdict (ins "sub" ["rn", "sat", "sat", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-ftz-twice
example : verdict (ins "sub" ["ftz", "ftz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-rn-twice
example : verdict (ins "sub" ["rn", "rn", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-modifier-order: STRICTER: the syntax of the spec has `{.rnd}{.ftz}{.sat}` before the
--  type, in that order
example : verdict (ins "sub" ["sat", "ftz", "f16x2", "rn"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-rn-after-type: STRICTER
example : verdict (ins "sub" ["f16", "rn"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-sat-after-type: STRICTER
example : verdict (ins "sub" ["rn", "f16x2", "sat"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-ftz-before-rounding: STRICTER
example : verdict (ins "sub" ["ftz", "rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-sat-before-rounding: STRICTER
example : verdict (ins "sub" ["sat", "rn", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-sat-before-ftz: STRICTER
example : verdict (ins "sub" ["sat", "ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-reversed: STRICTER
example : verdict (ins "sub" ["f16", "sat", "ftz", "rn"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-bf16-rn-after-type: STRICTER
example : verdict (ins "sub" ["bf16", "rn"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16x2-rn-after-type: STRICTER
example : verdict (ins "sub" ["bf16x2", "rn"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "sub" ["rn", "pred", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-bf16x2-pred-modifier: STRICTER
example : verdict (ins "sub" ["bf16x2", "pred"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-function: STRICTER: the name of a device function or of the kernel as a source; the
--  spec has a function name as an operand of `call` and `mov` only (6.4.4)
example : verdict (ins "sub" ["f16"] [r "%fh", r "%fh", r "inc"])
    = .invalid := by decide +kernel
-- subh-kernel: STRICTER
example : verdict (ins "sub" ["bf16"] [r "%bh", r "k", r "%bh"])
    = .invalid := by decide +kernel
-- subh-f16x2-function: STRICTER
example : verdict (ins "sub" ["rn", "f16x2"] [r "%br", r "inc", r "%br"])
    = .invalid := by decide +kernel
-- subh-guard
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- subh-f16x2
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-f16x2-modifiers
example : verdict (ins "sub" ["rn", "ftz", "sat", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-f16x2-register: STRICTER: the operands of `.f16x2` "have `.b32` type" (9.7.4.2);
--  ptxas takes an `.f16x2` register too (as for `add`: 9.7.4.1, review round 1, finding 1)
example : verdict (ins "sub" ["f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- subh-f16x2-register-mixed: STRICTER
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-register-destination: STRICTER
example : verdict (ins "sub" ["f16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-half-register
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-single-register
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-u32-register
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-u32-destination
example : verdict (ins "sub" ["f16x2"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-wide
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-wide-destination
example : verdict (ins "sub" ["f16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-narrow
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-constant
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- subh-f16x2-constant-single
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- subh-f16x2-constant-double
example : verdict (ins "sub" ["f16x2"] [r "%br", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-constant-decimal
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- subh-f16x2-constant-hex
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- subh-f16x2-rz
example : verdict (ins "sub" ["rz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-bucket
example : verdict (ins "sub" ["f16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-special-register
example : verdict (ins "sub" ["f16x2"] [r "%br", r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- subh-f16x2-cc
example : verdict (ins "sub" ["cc", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-component
example : verdict (ins "sub" ["f16x2"] [r "%br", sel "%vb" 0, r "%br"])
    = .accepted := by decide +kernel
-- subh-f16x2-integer-component
example : verdict (ins "sub" ["f16x2"] [r "%br", sel "%w" 0, r "%br"])
    = .invalid := by decide +kernel
-- subh-f16x2-component-destination
example : verdict (ins "sub" ["f16x2"] [sel "%vb" 0, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-f16x2-ftz-component-destination
example : verdict (ins "sub" ["rn", "ftz", "f16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-f16x2-component-guard: DEVICE (D1)
example : verdict (ins "sub" ["f16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- subh-f16x2-sat-component: DEVICE (D2)
example : verdict (ins "sub" ["sat", "f16x2"] [sel "%vb" 0, r "%br", r "%br"])
    = .undefined := by decide +kernel
-- subh-f16-packed-register
example : verdict (ins "sub" ["f16"] [r "%fh", r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- subh-bf16
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-bf16-f16-register
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-f16-destination
example : verdict (ins "sub" ["bf16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-u16-register
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-sat
example : verdict (ins "sub" ["rn", "sat", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-ftz
example : verdict (ins "sub" ["rn", "ftz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-rz
example : verdict (ins "sub" ["rz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-constant
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- subh-bf16-constant-single
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%bh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- subh-bf16-constant-double
example : verdict (ins "sub" ["bf16"] [r "%bh", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-constant-decimal
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%bh", dec 1.0])
    = .invalid := by decide +kernel
-- subh-bf16-constant-integer
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%bh", n 1])
    = .invalid := by decide +kernel
-- subh-bf16-packed-register
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-wide
example : verdict (ins "sub" ["bf16"] [r "%bh", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- subh-bf16-component-destination
example : verdict (ins "sub" ["bf16"] [sel "%vh" 0, r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-bf16-component-guard: DEVICE (D1)
example : verdict (ins "sub" ["bf16"] [sel "%vh" 1, r "%bh", r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- subh-bf16x2
example : verdict (ins "sub" ["rn", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-bf16x2-wide
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-wide-component
example : verdict (ins "sub" ["bf16x2"] [r "%br", sel "%vd" 0, r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-u32-register
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-sat
example : verdict (ins "sub" ["sat", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-ftz
example : verdict (ins "sub" ["rn", "ftz", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-constant
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- subh-bf16x2-constant-single
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- subh-bf16x2-constant-double
example : verdict (ins "sub" ["bf16x2"] [r "%br", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-constant-decimal
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- subh-bf16x2-constant-integer
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- subh-bf16x2-half-register
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-packed-register: a `.bf16x2` operand is a `.b32` register only
example : verdict (ins "sub" ["bf16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-packed-destination
example : verdict (ins "sub" ["bf16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-bf16x2-component-destination
example : verdict (ins "sub" ["rn", "bf16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-f16-f16-src: The declared type of each operand against the instruction type, for a
--  register and for a component of a `.v2` register of each element type, as the second
--  source and as the destination (as for `add`: 9.7.4.1, review round 2, finding 3). The
--  section allows `.f16` and `.b16` for `.f16`, `.b32` for `.f16x2`, `.b16` for `.bf16`,
--  `.b32` for `.bf16x2`; there is no `.bf16` or `.bf16x2` register type.
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-m-f16-f16-dst
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-m-f16-b16-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-m-f16-b16-dst
example : verdictH (ins "sub" ["f16"] [r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-m-f16-u16-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- subh-m-f16-u16-dst
example : verdictH (ins "sub" ["f16"] [r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-b32-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16-b32-dst
example : verdictH (ins "sub" ["f16"] [r "%br", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-f16x2-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- subh-m-f16-f16x2-dst
example : verdictH (ins "sub" ["f16"] [r "%hx", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-b64-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- subh-m-f16-b64-dst
example : verdictH (ins "sub" ["f16"] [r "%bd", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-vf16-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- subh-m-f16-vf16-dst
example : verdictH (ins "sub" ["f16"] [sel "%vfh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-m-f16-vb16-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- subh-m-f16-vb16-dst
example : verdictH (ins "sub" ["f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- subh-m-f16-vb32-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- subh-m-f16-vb32-dst
example : verdictH (ins "sub" ["f16"] [sel "%vb" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-vf16x2-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- subh-m-f16-vf16x2-dst
example : verdictH (ins "sub" ["f16"] [sel "%vhx" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-vb64-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- subh-m-f16-vb64-dst
example : verdictH (ins "sub" ["f16"] [sel "%vd" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16-vu32-src
example : verdictH (ins "sub" ["f16"] [r "%fh", r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- subh-m-f16-vu32-dst
example : verdictH (ins "sub" ["f16"] [sel "%w" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-f16-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-f16-dst
example : verdictH (ins "sub" ["f16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-b16-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-b16-dst
example : verdictH (ins "sub" ["f16x2"] [r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-u16-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-u16-dst
example : verdictH (ins "sub" ["f16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-b32-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-f16x2-b32-dst
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-f16x2-f16x2-src: STRICTER: not a type the section names for the operands
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-f16x2-dst: STRICTER: not a type the section names for the operands
example : verdictH (ins "sub" ["f16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-b64-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-b64-dst
example : verdictH (ins "sub" ["f16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vf16-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vf16-dst
example : verdictH (ins "sub" ["f16x2"] [sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vb16-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vb16-dst
example : verdictH (ins "sub" ["f16x2"] [sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vb32-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- subh-m-f16x2-vb32-dst
example : verdictH (ins "sub" ["f16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-f16x2-vf16x2-src: STRICTER: not a type the section names for the operands
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vf16x2-dst: STRICTER: not a type the section names for the operands
example : verdictH (ins "sub" ["f16x2"] [sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vb64-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vb64-dst
example : verdictH (ins "sub" ["f16x2"] [sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vu32-src
example : verdictH (ins "sub" ["f16x2"] [r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- subh-m-f16x2-vu32-dst
example : verdictH (ins "sub" ["f16x2"] [sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16-f16-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-f16-dst
example : verdictH (ins "sub" ["bf16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-b16-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-m-bf16-b16-dst
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-m-bf16-u16-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- subh-m-bf16-u16-dst
example : verdictH (ins "sub" ["bf16"] [r "%h", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-b32-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16-b32-dst
example : verdictH (ins "sub" ["bf16"] [r "%br", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-f16x2-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- subh-m-bf16-f16x2-dst
example : verdictH (ins "sub" ["bf16"] [r "%hx", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-b64-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- subh-m-bf16-b64-dst
example : verdictH (ins "sub" ["bf16"] [r "%bd", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-vf16-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16-vf16-dst
example : verdictH (ins "sub" ["bf16"] [sel "%vfh" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-vb16-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- subh-m-bf16-vb16-dst
example : verdictH (ins "sub" ["bf16"] [sel "%vh" 1, r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- subh-m-bf16-vb32-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16-vb32-dst
example : verdictH (ins "sub" ["bf16"] [sel "%vb" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-vf16x2-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16-vf16x2-dst
example : verdictH (ins "sub" ["bf16"] [sel "%vhx" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-vb64-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16-vb64-dst
example : verdictH (ins "sub" ["bf16"] [sel "%vd" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16-vu32-src
example : verdictH (ins "sub" ["bf16"] [r "%bh", r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16-vu32-dst
example : verdictH (ins "sub" ["bf16"] [sel "%w" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-f16-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-f16-dst
example : verdictH (ins "sub" ["bf16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-b16-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-b16-dst
example : verdictH (ins "sub" ["bf16x2"] [r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-u16-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-u16-dst
example : verdictH (ins "sub" ["bf16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-b32-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-bf16x2-b32-dst
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-bf16x2-f16x2-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-f16x2-dst
example : verdictH (ins "sub" ["bf16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-b64-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-b64-dst
example : verdictH (ins "sub" ["bf16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vf16-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vf16-dst
example : verdictH (ins "sub" ["bf16x2"] [sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vb16-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vb16-dst
example : verdictH (ins "sub" ["bf16x2"] [sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vb32-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- subh-m-bf16x2-vb32-dst
example : verdictH (ins "sub" ["bf16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- subh-m-bf16x2-vf16x2-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vf16x2-dst
example : verdictH (ins "sub" ["bf16x2"] [sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vb64-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vb64-dst
example : verdictH (ins "sub" ["bf16x2"] [sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vu32-src
example : verdictH (ins "sub" ["bf16x2"] [r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- subh-m-bf16x2-vu32-dst
example : verdictH (ins "sub" ["bf16x2"] [sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

Half-precision `sub` "requires `sm_53` or higher", which is more than the type `.f16`
needs: a register of that type can be declared and moved on a lower target. The `.f16`
and `.f16x2` forms name the feature of half-precision arithmetic for it
(`Instructions.halfFeature`). "`sub{.rnd}.bf16` and `sub{.rnd}.bf16x2` introduced in PTX
ISA version 7.8" and require "`sm_90` or higher"; each names a feature of its own, by the
name `ptxas` gives it. With a table that has the rules of the spec, the check of a module
decides as `ptxas` does. -/

def tableHalf : FeatureTable := fun f =>
  if f == PTX.Instructions.SubHalf.bf16Feature || f == PTX.Instructions.SubHalf.bf16x2Feature then
    some [{ since := ⟨7, 8⟩, rule := .atLeast 90 }]
  else if f == PTX.Instructions.halfFeature then some [{ since := ⟨7, 0⟩, rule := .atLeast 53 }]
  else table f

def halfOn (version : Version) (sm : Nat) (type : String) : Bool :=
  (check tableHalf PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg b32 "%x",
      if type == "f16" || type == "bf16" then ins "sub" [type] [r "%h", r "%h", r "%h"]
      else ins "sub" [type] [r "%x", r "%x", r "%x"], ret]] version sm)).toOption.isSome

-- The `.f16` forms are older than PTX 7.0.
example : (halfOn ⟨7, 0⟩ 80 "f16", halfOn ⟨7, 0⟩ 80 "f16x2") = (true, true) := by decide +kernel
-- subh-f16-target, subh-f16x2-target: TARGET: `sm_53` or higher
example : (halfOn ⟨7, 0⟩ 52 "f16", halfOn ⟨9, 2⟩ 52 "f16x2") = (false, false) := by
  decide +kernel
-- subh-f16-target-53, subh-f16x2-target-53
example : (halfOn ⟨7, 0⟩ 53 "f16", halfOn ⟨9, 2⟩ 53 "f16x2") = (true, true) := by decide +kernel
-- subh-f16-register-only: a register of type `.f16` needs no more than its type.
example : (check tableHalf PTX.Instructions.decoder
    (modOf [kernel [reg b16 "%h", reg f16 "%fh", ins "mov" ["b16"] [r "%h", r "%fh"], ret]]
      ⟨7, 0⟩ 52)).toOption.isSome = true := by decide +kernel
-- subh-bf16-target, subh-bf16x2-target: TARGET: `sm_90` or higher
example : (halfOn ⟨9, 2⟩ 80 "bf16", halfOn ⟨9, 2⟩ 86 "bf16x2") = (false, false) := by
  decide +kernel
example : (halfOn ⟨7, 8⟩ 90 "bf16", halfOn ⟨7, 8⟩ 90 "bf16x2", halfOn ⟨9, 2⟩ 120 "bf16x2")
    = (true, true, true) := by decide +kernel
-- Before PTX 7.8 (`ptxas`: "requires PTX ISA .version 7.8 or later").
example : (halfOn ⟨7, 7⟩ 90 "bf16", halfOn ⟨7, 0⟩ 90 "bf16x2") = (false, false) := by
  decide +kernel

/-! ### What `sub` computes

The operands and the result as bits. In an element that is a NaN the value below has
`0x7fff`, the NaN of the device; the model says of it only that it is a NaN. The expected
values are what an RTX 5090 computed for the same operands, loaded from memory, with the
module assembled by `ptxas -O0` (2026-12-09, through `scripts/probes/sub-half.py`), and
each is what the section gives. -/

open PTX.Instructions in
/-- What a form with `.rn` writes for two operands, with `0x7fff` for a NaN. -/
def word (t : DataType) (ftz sat : Bool) (ab : Nat × Nat) : Option Nat :=
  let f : SubHalf.Form := ⟨true, ftz, sat, t, .bucket, .bucket, .bucket⟩
  (formatOf t).bind fun fmt =>
    ((SubHalf.values f (BitVec.ofNat _ ab.1) (BitVec.ofNat _ ab.2)).mapM fun (v : FVal) =>
      if v.isNaN then some 0x7fff else fmt.encode? v).map fun ns => (packed t ns).toNat

/-- Operands for the packed types, element 1 in the high half: the pairs of the examples of
half-precision `add` (`Tests/Instructions/AddHalf.lean`) with the second operand negated in
each element, so that the differences have the values the sums had there: a NaN beside
`1 - (-2)`; infinity minus infinity beside a signalling NaN; two NaNs; subnormal numbers;
differences at the smallest normal number; `2 - (-1)` beside `-1 - (-1/4)`; differences
beyond the largest number; `1 - (-2^-11)`, halfway to the next number, with an even and an
odd last bit; three more, chosen for `.bf16`; zeros. Then three of `sub` alone: `x - x` in
each element; `+0 - (-0)` beside `-0 - (+0)`, which are `+0` and `-0`; an infinity minus
itself in each element. -/
def pairs : List (Nat × Nat) :=
  [(0x7e013c00, 0xbc00c000), (0x7c007d55, 0x7c00bc00), (0xfe027e03, 0xfe047e05),
   (0x000103ff, 0x80018001), (0x04000401, 0x00010400), (0x4000bc00, 0xbc00b400),
   (0x7bff7bff, 0xfbfff800), (0x3c003c01, 0x90009000), (0x3f803f81, 0xb780b780),
   (0x7fc17f80, 0xbf807f80), (0x00010080, 0x80018001), (0x80008000, 0x80000000),
   (0x3c00bc00, 0x3c00bc00), (0x80000000, 0x00008000), (0x7c00fc00, 0x7c00fc00)]

-- `sub.rn.f16x2`: each element on its own. A NaN in one element leaves the other alone;
--   a tie goes to the even neighbour; `x - x` is `+0`; `+0 - (-0)` is `+0` and
--   `-0 - (+0)` is `-0`; an infinity minus itself is a NaN.
example : pairs.mapM (word f16x2 false false)
    = some [0x7fff4200, 0x7fff7fff, 0x7fff7fff, 0x00020400, 0x03ff0001, 0x4200ba00,
            0x7c007c00, 0x3c003c02, 0x40b040b0, 0x7fff7fff, 0x00020081, 0x00008000,
            0x00000000, 0x80000000, 0x7fff7fff] := by decide +kernel
-- `.ftz`: a subnormal operand is a zero, and a result below the smallest normal number
--   is a zero.
example : pairs.mapM (word f16x2 true false)
    = some [0x7fff4200, 0x7fff7fff, 0x7fff7fff, 0x00000000, 0x04000000, 0x4200ba00,
            0x7c007c00, 0x3c003c02, 0x40b040b0, 0x7fff7fff, 0x00000000, 0x00008000,
            0x00000000, 0x80000000, 0x7fff7fff] := by decide +kernel
-- `.sat`: each element in the range from 0 to 1, and `+0` for a NaN and for `-0`.
example : pairs.mapM (word f16x2 false true)
    = some [0x00003c00, 0x00000000, 0x00000000, 0x00020400, 0x03ff0001, 0x3c000000,
            0x3c003c00, 0x3c003c00, 0x3c003c00, 0x00000000, 0x00020081, 0x00000000,
            0x00000000, 0x00000000, 0x00000000] := by decide +kernel
example : pairs.mapM (word f16x2 true true)
    = some [0x00003c00, 0x00000000, 0x00000000, 0x00000000, 0x04000000, 0x3c000000,
            0x3c003c00, 0x3c003c00, 0x3c003c00, 0x00000000, 0x00000000, 0x00000000,
            0x00000000, 0x00000000, 0x00000000] := by decide +kernel
-- `sub.rn.bf16x2`: the same bits are other numbers. `0x7e01` is a large number and not a
--   NaN; `0x3c00 - 0xc000` is `2 + 2^-7`, halfway, and goes to `2`; `0x7c00 - 0x7c00` is
--   `+0`.
example : pairs.mapM (word bf16x2 false false)
    = some [0x7e014000, 0x00007d55, 0x7b00fb00, 0x000203ff, 0x04000080, 0x4000bc00,
            0x7c7f7c00, 0x3c003c01, 0x3f803f81, 0x7fff7fff, 0x00020081, 0x00008000,
            0x00000000, 0x80000000, 0x00000000] := by decide +kernel

/-- Operands for the scalar types. -/
def scalars : List (Nat × Nat) :=
  [(0x7e01, 0xbc00), (0x3c00, 0x4000), (0x7c00, 0x7c00), (0x7d55, 0xbc00), (0xfe02, 0xfe04),
   (0x03ff, 0x8001), (0x0401, 0x0400), (0xbc00, 0xb400), (0x7bff, 0xfbff), (0x3c01, 0x9000),
   (0x8000, 0x0000), (0x7fc1, 0xbf80), (0x7f80, 0x7f80), (0x0000, 0x8000), (0x3c00, 0x3c00)]

-- `sub.rn.f16`, `sub.rn.ftz.f16`, `sub.rn.sat.f16` and `sub.rn.bf16`: an element of the
--   packed instruction, alone.
example : scalars.mapM (word f16 false false)
    = some [0x7fff, 0xbc00, 0x7fff, 0x7fff, 0x7fff, 0x0400, 0x0001, 0xba00, 0x7c00, 0x3c02,
            0x8000, 0x7fff, 0x7fff, 0x0000, 0x0000] := by decide +kernel
example : scalars.mapM (word f16 true false)
    = some [0x7fff, 0xbc00, 0x7fff, 0x7fff, 0x7fff, 0x0000, 0x0000, 0xba00, 0x7c00, 0x3c02,
            0x8000, 0x7fff, 0x7fff, 0x0000, 0x0000] := by decide +kernel
example : scalars.mapM (word f16 false true)
    = some [0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0400, 0x0001, 0x0000, 0x3c00, 0x3c00,
            0x0000, 0x0000, 0x0000, 0x0000, 0x0000] := by decide +kernel
example : scalars.mapM (word bf16 false false)
    = some [0x7e01, 0xbfff, 0x0000, 0x7d55, 0x7b00, 0x03ff, 0x0080, 0xbc00, 0x7c7f, 0x3c01,
            0x8000, 0x7fff, 0x7fff, 0x0000, 0x0000] := by decide +kernel

/-- The boundary of `.ftz` in binary16, in both signs: the smallest normal number less the
smallest subnormal one; the largest subnormal number less the negated smallest one; the
largest subnormal number as the difference of two normal numbers; the smallest normal number
from above. Every difference below the smallest normal number is exact, so none rounds up to
it. -/
def boundary : List (Nat × Nat) :=
  [(0x0400, 0x0001), (0x8400, 0x8001), (0x03ff, 0x8001), (0x83ff, 0x0001), (0x0800, 0x0401),
   (0x8800, 0x8401), (0x0401, 0x0001)]

-- Without `.ftz` the largest subnormal number and the smallest normal one. With `.ftz` a
--   subnormal operand is a zero of its sign, so the first two differences are their normal
--   operand and the next two zeros of the sign of the first operand; a subnormal result is a
--   zero of its sign.
example : (boundary.mapM (word f16 false false), boundary.mapM (word f16 true false))
    = (some [0x03ff, 0x83ff, 0x0400, 0x8400, 0x03ff, 0x83ff, 0x0400],
       some [0x0400, 0x8400, 0x0000, 0x8000, 0x0000, 0x8000, 0x0401]) := by decide +kernel

/-! ### What is asked of the oracle

One answer for the instruction, the whole value: an element that is a NaN is some NaN,
and the other element is the encoding of its difference. -/

open PTX.Instructions in
/-- The values of `sub.rn.f16x2` for the first pair: `1 - (-2) = 3` in element 0, a NaN in
element 1. -/
def firstValues : List FVal :=
  SubHalf.values ⟨true, false, false, f16x2, .bucket, .bucket, .bucket⟩
    (0x7e013c00 : BitVec 32) (0xbc00c000 : BitVec 32)

example : firstValues = [.finite 3, .nan] := by decide +kernel

open PTX.Instructions in
-- The device's answer and another NaN in element 1 are answers; a value with another
-- number in element 0, or with a number in element 1, is not.
example : [(0x7fff4200 : BitVec 32), 0xfe014200, 0x7fff4201, 0x40004200, 0x7fff0000].map
    (fitsValues f16x2 .binary16 firstValues) = [true, true, false, false, false] := by
  decide +kernel

/-! ### Kernels

The registers are `%a`, `%b`, `%c`, `%d`, `%m`, `%q` and `%x` (`.b32`), and `%ha`, `%hb`,
`%hc`, `%hd` and `%hm` (`.b16`). A kernel is run for some steps, with the choices of the
assembler and the answers of the oracle given; what is shown is `%d`, `%hd` and the answers
that are left. -/

def launchWith (choices : List ((Nat × Nat) × List Nat)) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] }, choices }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

def run (body : List Stmt) (k : Nat) (answers : List Nat := [])
    (choices : List ((Nat × Nat) × List Nat) := []) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  let prog := [reg b32 "%a", reg b32 "%b", reg b32 "%c", reg b32 "%d", reg b32 "%m",
    reg b32 "%q", reg b32 "%x", reg b16 "%ha", reg b16 "%hb", reg b16 "%hc", reg b16 "%hd",
    reg b16 "%hm"] ++ body ++ [ret]
  ((link PTX.Instructions.decoder (modOf [kernel prog])).toOption.bind fun m =>
    (Machine.init m (launchWith choices) { shared := [[]], frames := [[[]]] }).map (m, ·)).map
    fun (m, M) =>
      match steps m k ⟨M, answers⟩ with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨3, ⟨b32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨10, ⟨b16, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

def setb (name : String) (v : Nat) : Stmt := ins "mov" ["b32"] [r name, n v]
def seth (name : String) (v : Nat) : Stmt := ins "mov" ["b16"] [r name, n v]
def i3 (o : String) (ms : List String) (x y z : String) : Stmt := ins o ms [r x, r y, r z]

/-- ```
0  mov.b32 %a, 0x7e013c00
1  mov.b32 %b, 0xbc00c000
2  sub.rn.f16x2 %d, %a, %b         // 3 in element 0, a NaN in element 1
3  sub.rn.sat.f16x2 %d, %a, %b     // with `.sat` the NaN is +0, and nothing is asked
4  sub.rn.bf16x2 %d, %a, %b        // as `.bf16` no element is a NaN
``` -/
def kernelNaN : List Stmt :=
  [setb "%a" 0x7e013c00, setb "%b" 0xbc00c000, i3 "sub" ["rn", "f16x2"] "%d" "%a" "%b",
   i3 "sub" ["rn", "sat", "f16x2"] "%d" "%a" "%b", i3 "sub" ["rn", "bf16x2"] "%d" "%a" "%b"]

-- Without an answer there is no step.
example : run kernelNaN 3 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's answer is the result, and one answer is used for the two elements.
example : run kernelNaN 3 [0x7fff4200, 5] = some (.inr (some 0x7fff4200, none, [5])) := by
  decide +kernel
-- The next two instructions have no NaN and ask nothing: the answer that is left stays.
-- As `.bf16`, `0x3c00 - 0xc000` is `2^-7 + 2`, halfway between 2 and the next number, and
-- goes to 2 (`0x4000`); `0x7e01`, a large number, less a small one is itself.
example : run kernelNaN 4 [0x7fff4200, 5] = some (.inr (some 0x00003c00, none, [5])) := by
  decide +kernel
example : run kernelNaN 5 [0x7fff4200, 5] = some (.inr (some 0x7e014000, none, [5])) := by
  decide +kernel

-- The scalar types, on `.b16` registers: `1 - 2` as `.f16`; the same bits as `.bf16`,
-- `2^-7 - 2`, which is `-(2 - 2^-7)`, a number of the format (`0xbfff`).
example : run [seth "%ha" 0x3c00, seth "%hb" 0x4000, i3 "sub" ["f16"] "%hd" "%ha" "%hb"] 3
    = some (.inr (none, some 0xbc00, [])) := by decide +kernel
example : run [seth "%ha" 0x3c00, seth "%hb" 0x4000, i3 "sub" ["rn", "bf16"] "%hd" "%ha" "%hb"] 3
    = some (.inr (none, some 0xbfff, [])) := by decide +kernel
-- `x - x` of one register is `+0`, also for `-0`; for an infinity it is a NaN, and the
-- answer is 16 bits.
example : run [seth "%ha" 0xc200, i3 "sub" ["f16"] "%hd" "%ha" "%ha"] 2
    = some (.inr (none, some 0x0000, [])) := by decide +kernel
example : run [seth "%ha" 0x8000, i3 "sub" ["rn", "bf16"] "%hd" "%ha" "%ha"] 2
    = some (.inr (none, some 0x0000, [])) := by decide +kernel
example : run [seth "%ha" 0x7c00, i3 "sub" ["f16"] "%hd" "%ha" "%ha"] 2 [0x7fff]
    = some (.inr (none, some 0x7fff, [])) := by decide +kernel

/-! ### A `mul` and a `sub`, under each choice of the assembler

`under` gives `%d` (or `%hd`, for the scalar types) when the assembler's choice at the `sub`
is 0 for no fusion, 1 to fuse with the product in the first source, 2 with the one in the
second. The operands are those of `scripts/probes/sub-half-fusion.py`: element 0 of the
product is `(1 + 2^-10)(1 + 5 * 2^-10)`, which rounds to `c = 1 + 6 * 2^-10`, element 1
`(1 + 3 * 2^-10)(1 + 2^-10)`, which rounds to `1 + 4 * 2^-10`. So `m - c` is `+0` if the
product is rounded first and `5 * 2^-20` (`0x0050`) and `3 * 2^-20` (`0x0030`) if fused,
and `c - m` is `+0` or their negatives. Each example names the program of the probe and
what the device gave: with `-O0` the result under choice 0, with `-O3` the fused one. -/

def under (body : List Stmt) (half : Bool := false) : List (Option Nat) :=
  [0, 1, 2].map fun c =>
    match run body body.length [] [((0, body.length - 1), [c])] with
    | some (.inr (d, hd, _)) => if half then hd else d
    | _ => none

/-- The `.f16x2` operands. -/
def abc : List Stmt := [setb "%a" 0x3c033c01, setb "%b" 0x3c013c05, setb "%c" 0x3c043c06]

/-- The `.bf16x2` operands: the same with `2^-7` for `2^-10`. Fused, the elements are
`5 * 2^-14` (`0x39a0`) and `3 * 2^-14` (`0x3940`). -/
def abcBrain : List Stmt := [setb "%a" 0x3f833f81, setb "%b" 0x3f813f85, setb "%c" 0x3f843f86]

-- f16x2-left: `mul.f16x2 %m, %a, %b; sub.f16x2 %d, %m, %c`. Fused where the assembler chose
--   the first source, in both elements. Device: `-O0` 0, `-O3` `0x00300050`.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%c"])
    = [some 0, some 0x00300050, some 0] := by decide +kernel
-- f16x2-right: `sub.f16x2 %d, %c, %m`, the product on the right: `c - a * b`, rounded once.
--   Device: `-O0` 0, `-O3` `0x80308050`.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%c" "%m"])
    = [some 0, some 0, some 0x80308050] := by decide +kernel
-- f16x2-mul-rn, f16x2-sub-rn, f16x2-right-mul-rn, f16x2-right-sub-rn: `.rn` on either
--   instruction: nothing is fused, whatever the choice.
example : under (abc ++ [i3 "mul" ["rn", "f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%c"])
    = [some 0, some 0, some 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["rn", "f16x2"] "%d" "%m" "%c"])
    = [some 0, some 0, some 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["rn", "f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%c" "%m"])
    = [some 0, some 0, some 0] := by decide +kernel
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["rn", "f16x2"] "%d" "%c" "%m"])
    = [some 0, some 0, some 0] := by decide +kernel
-- f16x2-mov: the products go with the value through a `mov.b32`.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", ins "mov" ["b32"] [r "%q", r "%m"],
    i3 "sub" ["f16x2"] "%d" "%q" "%c"]) = [some 0, some 0x00300050, some 0] := by decide +kernel
-- f16x2-mul-sat: `mul.sat` leaves no product; the products are clamped to 1, and
--   `1 - (1 + 6 * 2^-10)` and `1 - (1 + 4 * 2^-10)` are the result under every choice.
example : under (abc ++ [i3 "mul" ["sat", "f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%c"])
    = [some 0x9c009e00, some 0x9c009e00, some 0x9c009e00] := by decide +kernel
-- f16x2-sub-sat: `.sat` on the `sub` does not prevent fusion; the fused results are within
--   [0, 1]. Device: `-O0` 0, `-O3` `0x00300050`.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["sat", "f16x2"] "%d" "%m" "%c"])
    = [some 0, some 0x00300050, some 0] := by decide +kernel
-- f16x2-right-sub-sat: fused on the right the result is below 0, and `.sat` makes it `+0`:
--   fused and not fused give the same (device: 0 with `-O0` and with `-O3`).
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["sat", "f16x2"] "%d" "%c" "%m"])
    = [some 0, some 0, some 0] := by decide +kernel
-- f16x2-as-bf16x2: the products of a `mul.f16x2` are not what a `sub.bf16x2` subtracts: it
--   reads the bits of `%m` and of `%c` as `.bf16` numbers, `x - x`, under every choice.
example : under (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["bf16x2"] "%d" "%m" "%c"])
    = [some 0, some 0, some 0] := by decide +kernel
-- Nor what a single-precision `sub` subtracts: `%m` is `0x3c043c06`, a number near `0.008`,
--   and `%x` is 0 here.
example : under [setb "%a" 0x3c033c01, setb "%b" 0x3c013c05, setb "%x" 0,
    i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["f32"] "%d" "%m" "%x"]
    = [some 0x3c043c06, some 0x3c043c06, some 0x3c043c06] := by decide +kernel

/-- Operands for `.ftz`: element 0 is `2^-14 * 1/2`, element 1 `2^-13 * 1/4`, products
below the smallest normal number; `%a` is subtracted from them, or they from `%a`. -/
def tiny : List Stmt := [setb "%a" 0x08000400, setb "%b" 0x34003800]

-- f16x2-ftz: `.ftz` on both. Not fused, the product is flushed to zero and the result is
--   `-a`. Fused, the exact product is used as it is: `2^-15 - 2^-14`, flushed to `-0`, and
--   `2^-15 - 2^-13`. Device: `-O0` `0x88008400`, `-O3` `0x86008000`.
example : under (tiny ++ [i3 "mul" ["ftz", "f16x2"] "%m" "%a" "%b",
    i3 "sub" ["ftz", "f16x2"] "%d" "%m" "%a"])
    = [some 0x88008400, some 0x86008000, some 0x88008400] := by decide +kernel
-- f16x2-ftz-right: `a - m`. Device: `-O0` `0x08000400`, `-O3` `0x06000000`.
example : under (tiny ++ [i3 "mul" ["ftz", "f16x2"] "%m" "%a" "%b",
    i3 "sub" ["ftz", "f16x2"] "%d" "%a" "%m"])
    = [some 0x08000400, some 0x08000400, some 0x06000000] := by decide +kernel
-- f16x2-ftz-mul-only, f16x2-ftz-sub-only: `.ftz` on one of the two only: not fused.
example : under (tiny ++ [i3 "mul" ["ftz", "f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%a"])
    = [some 0x88008400, some 0x88008400, some 0x88008400] := by decide +kernel
example : under (tiny ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["ftz", "f16x2"] "%d" "%m" "%a"])
    = [some 0x88008400, some 0x88008400, some 0x88008400] := by decide +kernel
-- f16x2-tiny: without `.ftz` the products are subnormal numbers, exact, and the result is
--   the same fused or not.
example : under (tiny ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%a"])
    = [some 0x86008200, some 0x86008200, some 0x86008200] := by decide +kernel

-- f16-left, f16-right, bf16-left, bf16-right: the scalar types, on the low halves of the
--   same operands. Device: `-O0` 0; `-O3` `0x0050`, `0x8050`, `0x39a0`, `0xb9a0`.
example : under [seth "%ha" 0x3c01, seth "%hb" 0x3c05, seth "%hc" 0x3c06,
    i3 "mul" ["f16"] "%hm" "%ha" "%hb", i3 "sub" ["f16"] "%hd" "%hm" "%hc"] (half := true)
    = [some 0, some 0x0050, some 0] := by decide +kernel
example : under [seth "%ha" 0x3c01, seth "%hb" 0x3c05, seth "%hc" 0x3c06,
    i3 "mul" ["f16"] "%hm" "%ha" "%hb", i3 "sub" ["f16"] "%hd" "%hc" "%hm"] (half := true)
    = [some 0, some 0, some 0x8050] := by decide +kernel
example : under [seth "%ha" 0x3f81, seth "%hb" 0x3f85, seth "%hc" 0x3f86,
    i3 "mul" ["bf16"] "%hm" "%ha" "%hb", i3 "sub" ["bf16"] "%hd" "%hm" "%hc"] (half := true)
    = [some 0, some 0x39a0, some 0] := by decide +kernel
example : under [seth "%ha" 0x3f81, seth "%hb" 0x3f85, seth "%hc" 0x3f86,
    i3 "mul" ["bf16"] "%hm" "%ha" "%hb", i3 "sub" ["bf16"] "%hd" "%hc" "%hm"] (half := true)
    = [some 0, some 0, some 0xb9a0] := by decide +kernel

-- bf16x2-left, bf16x2-right, bf16x2-mul-rn, bf16x2-sub-rn: the other format. Device: `-O0`
--   0; `-O3` `0x394039a0` and `0xb940b9a0`, and 0 with `.rn`.
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b", i3 "sub" ["bf16x2"] "%d" "%m" "%c"])
    = [some 0, some 0x394039a0, some 0] := by decide +kernel
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b", i3 "sub" ["bf16x2"] "%d" "%c" "%m"])
    = [some 0, some 0, some 0xb940b9a0] := by decide +kernel
example : under (abcBrain ++ [i3 "mul" ["rn", "bf16x2"] "%m" "%a" "%b",
    i3 "sub" ["bf16x2"] "%d" "%m" "%c"]) = [some 0, some 0, some 0] := by decide +kernel
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b",
    i3 "sub" ["rn", "bf16x2"] "%d" "%c" "%m"]) = [some 0, some 0, some 0] := by decide +kernel
-- The products of a `mul.bf16x2` are not what a `sub.f16x2` subtracts.
example : under (abcBrain ++ [i3 "mul" ["bf16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%c"])
    = [some 0, some 0, some 0] := by decide +kernel

/-! ### Several choices: the oracle says which, each time the instruction runs

A launch can list several choices for a `sub`. The oracle then says which of them the
assembler made, by its place in the list, before it is asked for a NaN. -/

-- With the choices 0 and 1 listed, the answer 1 (the place of choice 1) fuses on the left,
-- and the answer 0 does not; the answer is used up.
example : run (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%c"]) 5
    [1, 7] [((0, 4), [0, 1])] = some (.inr (some 0x00300050, none, [7])) := by decide +kernel
example : run (abc ++ [i3 "mul" ["f16x2"] "%m" "%a" "%b", i3 "sub" ["f16x2"] "%d" "%m" "%c"]) 5
    [0, 7] [((0, 4), [0, 1])] = some (.inr (some 0, none, [7])) := by decide +kernel

end PTX.Tests.Instructions.SubHalf
