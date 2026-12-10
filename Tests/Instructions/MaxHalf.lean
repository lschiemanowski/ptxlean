module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `max` (9.7.4.8)

What the decoder of `PTXLean/Instructions/MaxHalf.lean` says, with one example for each probe
on half-precision `max` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them), among them the whole matrix of the
declared type of a register against the type of the instruction, as the destination, as `a`
and as `b` (`maxh-m-*`); which `max` is half-precision `max`; what one element gives at the
edges the section names (two zeros, subnormal numbers with `.ftz` and without, `.xorsign.abs`,
NaNs with `.NaN` and without), and the two elements of a packed type each on its own, with the
line of the packed block that differs from the scalar one (`!isNaN(fA[i])`); and the features
of the forms.

What the device gives for the sweeps and the cases of `scripts/probes/max-half.py` is in
`Tests/Instructions/MaxHalfVectors.lean`, which `scripts/probes/max-half-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MaxHalf

open DataType PTX.Instructions
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-! ### What `ptxas` says, and the decoder

`max{.ftz}{.NaN}{.xorsign.abs}.f16`, `.f16x2`, `max{.NaN}{.xorsign.abs}.bf16`, `.bf16x2`, and
no other modifier, each once and in the order of the syntax. The operands are registers of the
types the section lists, or components of vector registers of those types: for `.f16x2` an
`.f16x2` register too, as in `abs` (9.7.4.6) and unlike `add`, `sub` and `mul`. The section
says it of `d` and `a`; it is read for `b` as well, and `ptxas` takes the same for `b`
(`maxh-m-*-b`). -/

-- maxh-f16: the 24 forms of the section; its examples are `max.ftz.f16 h0,h1,h2;`, `max.f16x2 b0,b1,b2;`, `max.NaN.f16x2 b0,b1,b2;`, `max.xorsign.abs.f16 Rd, Ra, Rb;`, `max.bf16 h0, h1, h2;`, `max.NaN.bf16x2 b0, b1, b2;`, `max.xorsign.abs.bf16x2 Rd, Ra, Rb;`
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-xorsign-abs-f16
example : verdictH (ins "max" ["xorsign", "abs", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-nan-f16
example : verdictH (ins "max" ["NaN", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-nan-xorsign-abs-f16
example : verdictH (ins "max" ["NaN", "xorsign", "abs", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-ftz-f16
example : verdictH (ins "max" ["ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-ftz-xorsign-abs-f16
example : verdictH (ins "max" ["ftz", "xorsign", "abs", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-ftz-nan-f16
example : verdictH (ins "max" ["ftz", "NaN", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-ftz-nan-xorsign-abs-f16
example : verdictH (ins "max" ["ftz", "NaN", "xorsign", "abs", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-f16x2
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-xorsign-abs-f16x2
example : verdictH (ins "max" ["xorsign", "abs", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-nan-f16x2
example : verdictH (ins "max" ["NaN", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-nan-xorsign-abs-f16x2
example : verdictH (ins "max" ["NaN", "xorsign", "abs", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-ftz-f16x2
example : verdictH (ins "max" ["ftz", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-ftz-xorsign-abs-f16x2
example : verdictH (ins "max" ["ftz", "xorsign", "abs", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-ftz-nan-f16x2
example : verdictH (ins "max" ["ftz", "NaN", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-ftz-nan-xorsign-abs-f16x2
example : verdictH (ins "max" ["ftz", "NaN", "xorsign", "abs", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-bf16
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-xorsign-abs-bf16
example : verdictH (ins "max" ["xorsign", "abs", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-nan-bf16
example : verdictH (ins "max" ["NaN", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-nan-xorsign-abs-bf16
example : verdictH (ins "max" ["NaN", "xorsign", "abs", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-bf16x2
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-xorsign-abs-bf16x2
example : verdictH (ins "max" ["xorsign", "abs", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-nan-bf16x2
example : verdictH (ins "max" ["NaN", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-nan-xorsign-abs-bf16x2
example : verdictH (ins "max" ["NaN", "xorsign", "abs", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-f16x2-register: "For .f16x2 instruction type, operands d and a have .f16x2 or .b32 type"; read for b as well, which `ptxas` does
example : verdictH (ins "max" ["NaN", "f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- maxh-ftz-bf16: `ptxas`: "Arguments mismatch for instruction 'max'"; the syntax has no `.ftz` with `.bf16`
example : verdictH (ins "max" ["ftz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-ftz-bf16x2
example : verdictH (ins "max" ["ftz", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-xorsign-alone: `ptxas`: "Modifier '.xorsign' requires modifier '.abs'"
example : verdictH (ins "max" ["xorsign", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-abs-alone: `ptxas`: "Modifier '.abs' requires modifier '.xorsign'"
example : verdictH (ins "max" ["abs", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-ftz-twice: `ptxas`: "Duplicate .ftz modifier"
example : verdictH (ins "max" ["ftz", "ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-xorsign-twice: `ptxas`: "Multiple .xorsign modifiers specified"
example : verdictH (ins "max" ["xorsign", "xorsign", "abs", "f16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-abs-twice
example : verdictH (ins "max" ["xorsign", "abs", "abs", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-nan-twice: STRICTER: the syntax has {.NaN}, once
example : verdictH (ins "max" ["NaN", "NaN", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-nan-before-ftz: STRICTER: the order of the syntax, {.ftz}{.NaN}{.xorsign.abs}.type
example : verdictH (ins "max" ["NaN", "ftz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-abs-before-xorsign: STRICTER
example : verdictH (ins "max" ["abs", "xorsign", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-xorsign-abs-before-nan: STRICTER
example : verdictH (ins "max" ["xorsign", "abs", "NaN", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-nan-between: STRICTER
example : verdictH (ins "max" ["xorsign", "NaN", "abs", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-ftz-after-type: STRICTER
example : verdictH (ins "max" ["f16", "ftz"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-nan-after-type: STRICTER
example : verdictH (ins "max" ["f16x2", "NaN"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-xorsign-abs-after-type: STRICTER
example : verdictH (ins "max" ["bf16", "xorsign", "abs"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-rounded: `ptxas`: "Illegal rounding modifier for instruction 'max'"
example : verdictH (ins "max" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-sat: `ptxas`: "Illegal modifier '.sat' for instruction 'max'"
example : verdictH (ins "max" ["sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-cc
example : verdictH (ins "max" ["cc", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-relu: `ptxas`: "Unexpected instruction types specified for 'max'"
example : verdictH (ins "max" ["relu", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-relu-bf16x2
example : verdictH (ins "max" ["relu", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-pred-modifier: STRICTER: the syntax has no modifier but .ftz, .NaN, .xorsign and .abs
example : verdictH (ins "max" ["pred", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-pred-after: STRICTER
example : verdictH (ins "max" ["f16", "pred"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-type-twice: `ptxas`: "Unexpected instruction types specified for 'max'"
example : verdictH (ins "max" ["f16", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-two-types
example : verdictH (ins "max" ["f16", "bf16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-kernel: STRICTER: the name of the kernel as a source; the operands of 9.7.4.8 are registers (6.4.4)
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "k"])
    = .invalid := by decide +kernel
-- maxh-function: STRICTER: the name of a device function as a source
example : verdictH (ins "max" ["bf16"] [r "%bh", r "inc", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-f16-hex-constant: `ptxas` takes no constant for any of the four types: "Arguments mismatch for instruction 'max'"
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- maxh-f16-single-constant
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- maxh-f16-decimal-constant
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- maxh-f16x2-hex-constant
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- maxh-f16x2-single-constant
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- maxh-f16x2-decimal-constant
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- maxh-bf16-hex-constant
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", n 0x3f80])
    = .invalid := by decide +kernel
-- maxh-bf16-single-constant
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- maxh-bf16-decimal-constant
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", dec 1.0])
    = .invalid := by decide +kernel
-- maxh-bf16x2-hex-constant
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", n 0x3f803f80])
    = .invalid := by decide +kernel
-- maxh-bf16x2-single-constant
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- maxh-bf16x2-decimal-constant
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", dec 1.0])
    = .invalid := by decide +kernel
-- maxh-constant-first-source
example : verdictH (ins "max" ["f16"] [r "%fh", n 0x3c00, r "%fh"])
    = .invalid := by decide +kernel
-- maxh-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'max'"
example : verdictH (ins "max" ["f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-special-register: special registers are read by `mov` or `cvt` (chapter 10)
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- maxh-two-operands
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-four-operands: three sources are of single-precision `max` (9.7.3.12) only
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-pred-not
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- maxh-same-register
example : verdictH (ins "max" ["ftz", "NaN", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-component-a
example : verdictH (ins "max" ["xorsign", "abs", "f16"] [r "%fh", sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- maxh-component-b
example : verdictH (ins "max" ["NaN", "f16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- maxh-component-destination
example : verdictH (ins "max" ["ftz", "f16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-bf16-components
example : verdictH (ins "max" ["bf16"] [sel "%vh" 0, sel "%vh" 1, sel "%vh" 0])
    = .accepted := by decide +kernel
-- maxh-guard
example : verdictH (ins "max" ["ftz", "NaN", "f16"] [r "%fh", r "%fh", r "%fh"] (gd "%p"))
    = .accepted := by decide +kernel
-- maxh-guard-negated
example : verdictH (ins "max" ["xorsign", "abs", "bf16x2"] [r "%br", r "%br", r "%br"] (gd "%p" true))
    = .accepted := by decide +kernel
-- maxh-guard-component-source
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%vb" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- maxh-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/max-half.py`)
example : verdictH (ins "max" ["f16"] [sel "%vh" 1, r "%fh", r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- maxh-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others
example : verdictH (ins "max" ["NaN", "f16x2"] [sel "%vb" 0, r "%br", r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- maxh-guard-bf16-component: DEVICE: D1
example : verdictH (ins "max" ["xorsign", "abs", "bf16"] [sel "%vh" 1, r "%bh", r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- maxh-guard-not-ptx: the modifiers and the operands are checked before the guard
example : verdictH (ins "max" ["ftz", "bf16"] [sel "%vh" 1, r "%bh", r "%bh"] (gd "%p"))
    = .invalid := by decide +kernel
-- maxh-m-f16-f16-dst: the matrix: a register declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64`, and a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the destination, as `a` and as `b`; the section lists `.f16`/`.b16` for `.f16`, `.f16x2`/`.b32` for `.f16x2`, `.b16` for `.bf16`, `.b32` for `.bf16x2`
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-f16-a
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-f16-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-b16-dst
example : verdictH (ins "max" ["f16"] [r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-b16-a
example : verdictH (ins "max" ["f16"] [r "%fh", r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-b16-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-u16-dst
example : verdictH (ins "max" ["f16"] [r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-u16-a
example : verdictH (ins "max" ["f16"] [r "%fh", r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-u16-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- maxh-m-f16-b32-dst
example : verdictH (ins "max" ["f16"] [r "%br", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-b32-a
example : verdictH (ins "max" ["f16"] [r "%fh", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-b32-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16-f16x2-dst
example : verdictH (ins "max" ["f16"] [r "%hx", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-f16x2-a
example : verdictH (ins "max" ["f16"] [r "%fh", r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-f16x2-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- maxh-m-f16-b64-dst
example : verdictH (ins "max" ["f16"] [r "%bd", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-b64-a
example : verdictH (ins "max" ["f16"] [r "%fh", r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-b64-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vf16-dst
example : verdictH (ins "max" ["f16"] [sel "%vfh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-vf16-a
example : verdictH (ins "max" ["f16"] [r "%fh", sel "%vfh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-vf16-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- maxh-m-f16-vb16-dst
example : verdictH (ins "max" ["f16"] [sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-vb16-a
example : verdictH (ins "max" ["f16"] [r "%fh", sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- maxh-m-f16-vb16-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- maxh-m-f16-vb32-dst
example : verdictH (ins "max" ["f16"] [sel "%vb" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vb32-a
example : verdictH (ins "max" ["f16"] [r "%fh", sel "%vb" 1, r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vb32-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16-vf16x2-dst
example : verdictH (ins "max" ["f16"] [sel "%vhx" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vf16x2-a
example : verdictH (ins "max" ["f16"] [r "%fh", sel "%vhx" 1, r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vf16x2-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16-vb64-dst
example : verdictH (ins "max" ["f16"] [sel "%vd" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vb64-a
example : verdictH (ins "max" ["f16"] [r "%fh", sel "%vd" 1, r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vb64-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16-vu32-dst
example : verdictH (ins "max" ["f16"] [sel "%w" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vu32-a
example : verdictH (ins "max" ["f16"] [r "%fh", sel "%w" 1, r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16-vu32-b
example : verdictH (ins "max" ["f16"] [r "%fh", r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-f16-dst
example : verdictH (ins "max" ["f16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-f16-a
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-f16-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-b16-dst
example : verdictH (ins "max" ["f16x2"] [r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-b16-a
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-b16-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-u16-dst
example : verdictH (ins "max" ["f16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-u16-a
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%h", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-u16-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-b32-dst
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-b32-a
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-b32-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-f16x2-dst
example : verdictH (ins "max" ["f16x2"] [r "%hx", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-f16x2-a
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%hx", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-f16x2-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%hx"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-b64-dst
example : verdictH (ins "max" ["f16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-b64-a
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-b64-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vf16-dst
example : verdictH (ins "max" ["f16x2"] [sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vf16-a
example : verdictH (ins "max" ["f16x2"] [r "%br", sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vf16-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vb16-dst
example : verdictH (ins "max" ["f16x2"] [sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vb16-a
example : verdictH (ins "max" ["f16x2"] [r "%br", sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vb16-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vb32-dst
example : verdictH (ins "max" ["f16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-vb32-a
example : verdictH (ins "max" ["f16x2"] [r "%br", sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-vb32-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-vf16x2-dst
example : verdictH (ins "max" ["f16x2"] [sel "%vhx" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-vf16x2-a
example : verdictH (ins "max" ["f16x2"] [r "%br", sel "%vhx" 1, r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-vf16x2-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", sel "%vhx" 1])
    = .accepted := by decide +kernel
-- maxh-m-f16x2-vb64-dst
example : verdictH (ins "max" ["f16x2"] [sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vb64-a
example : verdictH (ins "max" ["f16x2"] [r "%br", sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vb64-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vu32-dst
example : verdictH (ins "max" ["f16x2"] [sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vu32-a
example : verdictH (ins "max" ["f16x2"] [r "%br", sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-f16x2-vu32-b
example : verdictH (ins "max" ["f16x2"] [r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16-f16-dst
example : verdictH (ins "max" ["bf16"] [r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-f16-a
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-f16-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b16-dst
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-m-bf16-b16-a
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-m-bf16-b16-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-m-bf16-u16-dst
example : verdictH (ins "max" ["bf16"] [r "%h", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-u16-a
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-u16-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b32-dst
example : verdictH (ins "max" ["bf16"] [r "%br", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b32-a
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b32-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-f16x2-dst
example : verdictH (ins "max" ["bf16"] [r "%hx", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-f16x2-a
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-f16x2-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b64-dst
example : verdictH (ins "max" ["bf16"] [r "%bd", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b64-a
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bd", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-b64-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vf16-dst
example : verdictH (ins "max" ["bf16"] [sel "%vfh" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vf16-a
example : verdictH (ins "max" ["bf16"] [r "%bh", sel "%vfh" 1, r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vf16-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vb16-dst
example : verdictH (ins "max" ["bf16"] [sel "%vh" 1, r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- maxh-m-bf16-vb16-a
example : verdictH (ins "max" ["bf16"] [r "%bh", sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- maxh-m-bf16-vb16-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- maxh-m-bf16-vb32-dst
example : verdictH (ins "max" ["bf16"] [sel "%vb" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vb32-a
example : verdictH (ins "max" ["bf16"] [r "%bh", sel "%vb" 1, r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vb32-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vf16x2-dst
example : verdictH (ins "max" ["bf16"] [sel "%vhx" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vf16x2-a
example : verdictH (ins "max" ["bf16"] [r "%bh", sel "%vhx" 1, r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vf16x2-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vb64-dst
example : verdictH (ins "max" ["bf16"] [sel "%vd" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vb64-a
example : verdictH (ins "max" ["bf16"] [r "%bh", sel "%vd" 1, r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vb64-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vu32-dst
example : verdictH (ins "max" ["bf16"] [sel "%w" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vu32-a
example : verdictH (ins "max" ["bf16"] [r "%bh", sel "%w" 1, r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16-vu32-b
example : verdictH (ins "max" ["bf16"] [r "%bh", r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-f16-dst
example : verdictH (ins "max" ["bf16x2"] [r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-f16-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-f16-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b16-dst
example : verdictH (ins "max" ["bf16x2"] [r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b16-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b16-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-u16-dst
example : verdictH (ins "max" ["bf16x2"] [r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-u16-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%h", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-u16-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b32-dst
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-bf16x2-b32-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-bf16x2-b32-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-bf16x2-f16x2-dst
example : verdictH (ins "max" ["bf16x2"] [r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-f16x2-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-f16x2-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b64-dst
example : verdictH (ins "max" ["bf16x2"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b64-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-b64-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vf16-dst
example : verdictH (ins "max" ["bf16x2"] [sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vf16-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vf16-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb16-dst
example : verdictH (ins "max" ["bf16x2"] [sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb16-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb16-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb32-dst
example : verdictH (ins "max" ["bf16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-bf16x2-vb32-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- maxh-m-bf16x2-vb32-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- maxh-m-bf16x2-vf16x2-dst
example : verdictH (ins "max" ["bf16x2"] [sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vf16x2-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vf16x2-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb64-dst
example : verdictH (ins "max" ["bf16x2"] [sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb64-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vb64-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vu32-dst
example : verdictH (ins "max" ["bf16x2"] [sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vu32-a
example : verdictH (ins "max" ["bf16x2"] [r "%br", sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- maxh-m-bf16x2-vu32-b
example : verdictH (ins "max" ["bf16x2"] [r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel

/-! ### Which `max` is half-precision `max`

One that names a half-precision type. The lines of integer and single-precision `max` stand
before it in the table of the decoder and take those that name an integer type, `.f32` or
`.f64`, or no floating-point type; so `max.f16.s16` is integer `max`'s, and `max.f16.f32` is
single-precision `max`'s, and each refuses it. -/

example : ([["f16"], ["ftz", "NaN", "xorsign", "abs", "f16x2"], ["bf16"], ["NaN", "bf16x2"],
      ["f16", "f32"], ["relu", "f16x2"], ["f32"], ["u32"], []].map
        fun mods => MaxHalf.claims { opcode := "max", mods })
    = [true, true, true, true, true, true, false, false, false] := by decide +kernel
example : (MaxHalf.claims { opcode := "min", mods := ["f16"] },
    MaxHalf.claims { opcode := "vmax", mods := ["f16"] }) = (false, false) := by decide +kernel
-- The others keep what they had.
example : (verdict (ins "max" ["f16", "s16"] [r "%sh", r "%sh", r "%sh"]),
    verdict (ins "max" ["f16", "f32"] [r "%f", r "%f", r "%f"]),
    verdict (ins "max" ["NaN", "f32"] [r "%f", r "%f", r "%f"]),
    verdict (ins "max" ["u16x2"] [r "%br", r "%br", r "%br"]))
    = (.invalid, .invalid, .accepted, .accepted) := by decide +kernel

/-! ### What one element gives

`res ftz nan xs t a b`: the values of `max{.ftz}{.NaN}{.xorsign.abs}.t` for the bits `a` and `b`,
element 0 first, each as its encoding, or `none` for a NaN (any NaN, the oracle's choice). -/

def res (ftz nan xs : Bool) (t : DataType) (a b : Nat) : List (Option Nat) :=
  let f : MaxHalf.Form := ⟨ftz, nan, xs, t, .bucket, .bucket, .bucket⟩
  match formatOf t with
  | some fmt =>
    (MaxHalf.values f (BitVec.ofNat _ a) (BitVec.ofNat _ b)).map fun v =>
      if v.isNaN then none else fmt.encode? v
  | none => []

-- "If values of both inputs are 0.0, then +0.0 > -0.0": `max` of the two zeros is `+0`, in
-- either order, in both formats.
example : (res false false false f16 0x0000 0x8000, res false false false f16 0x8000 0x0000,
    res false false false bf16 0x0000 0x8000, res false false false bf16 0x8000 0x0000)
    = ([some 0x0000], [some 0x0000], [some 0x0000], [some 0x0000]) := by decide +kernel
-- With `.xorsign.abs` both zeros are made `+0`, and the result has the exclusive or of the
-- signs: of `+0` and `-0`, in either order, `-0`; of two zeros of one sign, `+0`.
example : (res false false true f16 0x0000 0x8000, res false false true f16 0x8000 0x0000,
    res false false true f16 0x8000 0x8000, res false false true bf16 0x8000 0x0000,
    res false false true bf16 0x0000 0x0000)
    = ([some 0x8000], [some 0x8000], [some 0x0000], [some 0x8000], [some 0x0000]) := by
  decide +kernel
-- Subnormal numbers are numbers without `.ftz`; with it they are zeros of their sign.
example : (res false false false f16 0x0001 0x8000, res true false false f16 0x0001 0x8000,
    res true false false f16 0x8001 0x8000, res true false false f16 0x03ff 0x0400,
    res true false false f16 0x83ff 0x0001)
    = ([some 0x0001], [some 0x0000], [some 0x8000], [some 0x0400], [some 0x0000]) := by
  decide +kernel
-- Without `.ftz` `-0` is greater than a negative subnormal number.
example : res false false false f16 0x8001 0x8000 = [some 0x8000] := by decide +kernel
-- `.xorsign.abs`: the greater magnitude with the exclusive or of the sign bits: of -3 and 2,
-- -3; of -3 and -2, 3; with `.ftz` the sign of a flushed subnormal source still counts.
example : (res false false true f16 0xc200 0x4000, res false false true f16 0xc200 0xc000,
    res true false true f16 0x8001 0x4000, res false false true bf16 0xc040 0x4000)
    = ([some 0xc200], [some 0x4200], [some 0xc000], [some 0xc040]) := by decide +kernel
-- A NaN and a number: the number without `.NaN`, a NaN with it; two NaNs: a NaN.
example : (res false false false f16 0x7e00 0x3c00, res false true false f16 0x7e00 0x3c00,
    res false false false f16 0x7c01 0xfe00, res false false false bf16 0xff81 0xbf80,
    res false true false bf16 0x3f80 0x7fc0)
    = ([some 0x3c00], [none], [none], [some 0xbf80], [none]) := by decide +kernel
-- With `.xorsign.abs` the sign bit of a NaN source counts ("considers the sign bit of both
-- inputs before applying .abs"), and a NaN result has no sign set ("If the result of max is
-- NaN then the .xorsign and .abs modifiers will be ignored").
example : (res false false true f16 0xfe00 0x3c00, res false true true f16 0xfe00 0x3c00)
    = ([some 0xbc00], [none]) := by decide +kernel
-- A packed type: each element on its own, element 0 in the low bits.
example : (res false false false f16x2 0x7e003c00 0x3c004000,
    res false true false f16x2 0x7e003c00 0x3c004000,
    res false false true bf16x2 0x8000c040 0x00004000)
    = ([some 0x4000, some 0x3c00], [some 0x4000, none], [some 0xc040, some 0x8000]) := by
  decide +kernel
-- The packed block sets the sign `if (.xorsign && !isNaN(fA[i]))`, the scalar one `if
-- (.xorsign && !isNaN(d))`. Where `fA[i]` is a NaN and `fB[i]` a number, without `.NaN`, the
-- result is the number, and it gets the sign of `.xorsign`, as in the scalar block and as the
-- text says ("If the result of max is NaN then the .xorsign and .abs modifiers will be
-- ignored"); the device does the same (`scripts/probes/max-half.py`,
-- `max-half-exhaustive.c`; `docs/deviations.md`, "Where the spec contradicts itself"). The
-- element that tells the readings apart, alone: `0xfe00` and `0x3c00` give `0xbc00` (-1), not
-- `0x3c00` (+1).
example : res false false true f16x2 0x0000fe00 0x00003c00 = [some 0xbc00, some 0x0000] := by
  decide +kernel
-- The same element beside others, and with `.ftz`, and in `.bf16x2`.
example : (res false false true f16x2 0x3c00fe00 0x40003c00,
    res true false true f16x2 0x3c00fe00 0x40003c00,
    res false false true bf16x2 0x0000ffc1 0x00003f80)
    = ([some 0xbc00, some 0x4000], [some 0xbc00, some 0x4000], [some 0xbf80, some 0x0000]) := by
  decide +kernel

/-! ### Versions and targets

"Introduced in PTX ISA version 7.0", "Requires `sm_80` or higher"; "`max.xorsign.abs`
introduced in PTX ISA version 7.2", "`max.xorsign.abs` support requires `sm_86` or higher". -/

example : ([MaxHalf.features ⟨true, true, true, f16, .bucket, .bucket, .bucket⟩,
      MaxHalf.features ⟨false, false, false, f16x2, .bucket, .bucket, .bucket⟩,
      MaxHalf.features ⟨false, true, false, bf16, .bucket, .bucket, .bucket⟩,
      MaxHalf.features ⟨false, false, true, bf16x2, .bucket, .bucket, .bucket⟩].map
        (·.map (·.name)))
    = [[".f16", "max.f16 or max.f16x2", "max.NaN", "max.xorsign.abs"],
       [".f16x2", "max.f16 or max.f16x2"], [".bf16", "max.bf16", "max.NaN"],
       [".bf16x2", "max.bf16x2", "max.xorsign.abs"]] := by decide +kernel
-- Each has a row in the table of features (`Instructions/Features.lean`).
example : ([MinMaxHalf.f16Feature .max, MinMaxHalf.bf16Feature .max, MinMaxHalf.bf16x2Feature .max,
      MinMaxFloat.nanFeature .max, MinMaxFloat.xorsignFeature .max].all fun f =>
        (PTX.Instructions.table f).isSome) = true := by decide +kernel
example : ((MinMaxHalf.f16Feature .max).name, (MinMaxHalf.bf16Feature .max).name,
    (MinMaxHalf.bf16x2Feature .max).name)
    = ("max.f16 or max.f16x2", "max.bf16", "max.bf16x2") := by decide +kernel

end PTX.Tests.Instructions.MaxHalf
