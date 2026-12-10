module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `fma`

What the decoder of `PTXLean/Instructions/FmaHalf.lean` says, with one example for each
probe on half-precision `fma` of `scripts/probes/instructions.sh` (the cases `fmah-`), under
the same name (`Tests/Instructions/Common.lean` says how to read them); and what the
instruction computes, with the results an RTX 5090 gave for the same operands. The results
of the device on all the cases of `scripts/probes/fma-half.py` are in
`Tests/Instructions/FmaHalfVectors.lean`, checked by the kernel.
-/

namespace PTX.Tests.Instructions.FmaHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]


/-! ### the forms of the section, and its examples -/

-- fmah-f16
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-ftz
example : verdictH (ins "fma" ["rn", "ftz", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-sat
example : verdictH (ins "fma" ["rn", "sat", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-ftz-sat
example : verdictH (ins "fma" ["rn", "ftz", "sat", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-relu
example : verdictH (ins "fma" ["rn", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-ftz-relu
example : verdictH (ins "fma" ["rn", "ftz", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-f16x2
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-ftz-sat-f16x2
example : verdictH (ins "fma" ["rn", "ftz", "sat", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-ftz-relu-f16x2
example : verdictH (ins "fma" ["rn", "ftz", "relu", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-bf16
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-relu-bf16
example : verdictH (ins "fma" ["rn", "relu", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-bf16x2
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-relu-bf16x2
example : verdictH (ins "fma" ["rn", "relu", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-oob: PART: `.oob` is refused: the spec gives no encoding of the OOB-NaN
example : verdictH (ins "fma" ["rn", "oob", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- fmah-oob-relu-f16x2: PART
example : verdictH (ins "fma" ["rn", "oob", "relu", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- fmah-oob-bf16: PART
example : verdictH (ins "fma" ["rn", "oob", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .undefined := by decide +kernel
-- fmah-oob-relu-bf16x2: PART
example : verdictH (ins "fma" ["rn", "oob", "relu", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel

/-! ### rounding and modifiers -/

-- fmah-no-rounding: a rounding modifier is required
example : verdictH (ins "fma" ["f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-no-rounding-relu
example : verdictH (ins "fma" ["relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-no-rounding-bf16x2
example : verdictH (ins "fma" ["bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-no-rounding-oob
example : verdictH (ins "fma" ["oob", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-rz: `.rn` is the only rounding mode
example : verdictH (ins "fma" ["rz", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-rm-ftz
example : verdictH (ins "fma" ["rm", "ftz", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-rm-bf16x2: STRICTER: the section has `.rnd = { .rn }`
example : verdictH (ins "fma" ["rm", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-rp-relu-bf16: STRICTER
example : verdictH (ins "fma" ["rp", "relu", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-rn-twice
example : verdictH (ins "fma" ["rn", "rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-ftz-twice
example : verdictH (ins "fma" ["rn", "ftz", "ftz", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-oob-twice
example : verdictH (ins "fma" ["rn", "oob", "oob", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-sat-twice: STRICTER: the syntax has `.sat` once
example : verdictH (ins "fma" ["rn", "sat", "sat", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-relu-twice: STRICTER: the syntax has `.relu` once
example : verdictH (ins "fma" ["rn", "relu", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-sat-relu
example : verdictH (ins "fma" ["rn", "sat", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-relu-sat
example : verdictH (ins "fma" ["rn", "relu", "sat", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-ftz-sat-relu
example : verdictH (ins "fma" ["rn", "ftz", "sat", "relu", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-ftz-bf16
example : verdictH (ins "fma" ["rn", "ftz", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-sat-bf16x2
example : verdictH (ins "fma" ["rn", "sat", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-ftz-relu-bf16
example : verdictH (ins "fma" ["rn", "ftz", "relu", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-oob-ftz
example : verdictH (ins "fma" ["rn", "oob", "ftz", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-ftz-oob
example : verdictH (ins "fma" ["rn", "ftz", "oob", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-oob-ftz-relu
example : verdictH (ins "fma" ["rn", "oob", "ftz", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-oob-sat: STRICTER: the syntax has `.oob` with `{.relu}` only
example : verdictH (ins "fma" ["rn", "oob", "sat", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-cc
example : verdictH (ins "fma" ["rn", "cc", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-satfinite
example : verdictH (ins "fma" ["rn", "satfinite", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdictH (ins "fma" ["rn", "pred", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel

/-! ### the order of the modifiers: `.rnd`, `.ftz`, then `.sat` or `.relu`, the type; `.rnd`, `.oob`, `.relu`, the type -/

-- fmah-relu-before-ftz: STRICTER: the order of the syntax is followed
example : verdictH (ins "fma" ["rn", "relu", "ftz", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-sat-before-ftz: STRICTER
example : verdictH (ins "fma" ["rn", "sat", "ftz", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-ftz-after-type: STRICTER
example : verdictH (ins "fma" ["rn", "relu", "f16", "ftz"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-ftz-before-rounding: STRICTER
example : verdictH (ins "fma" ["ftz", "rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-rounding-after-type: STRICTER
example : verdictH (ins "fma" ["bf16", "rn"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-relu-before-oob: STRICTER
example : verdictH (ins "fma" ["rn", "relu", "oob", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-oob-before-rounding: STRICTER
example : verdictH (ins "fma" ["oob", "rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel

/-! ### operands -/

-- fmah-bits-registers
example : verdictH (ins "fma" ["rn", "f16"] [r "%bh", r "%fh", r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-oob-u16: the operands of `.oob` are checked before it is refused
example : verdictH (ins "fma" ["rn", "oob", "f16"] [r "%fh", r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-constant: no constant of any kind is an operand of the four types
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", dec 1.0])
    = .invalid := by decide +kernel
-- fmah-constant-single
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", .atom (.imm (.f32Bits 0x3f800000)), r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-constant-double
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", .atom (.imm (.f64Bits 0x3ff0000000000000)), r "%fh"])
    = .invalid := by decide +kernel
-- fmah-constant-hex
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", n 0x3c00])
    = .invalid := by decide +kernel
-- fmah-constant-integer
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", n 1])
    = .invalid := by decide +kernel
-- fmah-constant-f16x2
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", n 0x3c003c00])
    = .invalid := by decide +kernel
-- fmah-constant-bf16
example : verdictH (ins "fma" ["rn", "relu", "bf16"] [r "%bh", r "%bh", n 0x3f80, r "%bh"])
    = .invalid := by decide +kernel
-- fmah-constant-bf16x2
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", dec 1.0, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-special-register
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- fmah-bucket
example : verdictH (ins "fma" ["rn", "f16"] [.atom .bucket, r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-predicate
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%p"])
    = .invalid := by decide +kernel
-- fmah-vector
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%vh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-three-operands
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-five-operands
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-function: STRICTER: the name of a device function or of the kernel as a source; the spec has a function name as an operand of `call` and `mov` only (6.4.4)
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "inc"])
    = .invalid := by decide +kernel
-- fmah-kernel: STRICTER
example : verdictH (ins "fma" ["rn", "relu", "f16"] [r "%fh", r "k", r "%fh", r "%fh"])
    = .invalid := by decide +kernel

/-! ### components of vector registers, and guards -/

-- fmah-component-source
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%vfh" 0, sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- fmah-component-source-f16x2
example : verdictH (ins "fma" ["rn", "ftz", "relu", "f16x2"] [r "%br", r "%br", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- fmah-component-destination: `.relu` clamps a result written to a component (`scripts/probes/fma-half.py`)
example : verdictH (ins "fma" ["rn", "ftz", "relu", "f16"] [sel "%vh" 0, r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-component-destination-f16x2
example : verdictH (ins "fma" ["rn", "relu", "f16x2"] [sel "%vb" 1, r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-component-destination-bf16
example : verdictH (ins "fma" ["rn", "relu", "bf16"] [sel "%vh" 1, r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-guarded
example : verdictH (ins "fma" ["rn", "relu", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- fmah-component-destination-guard: DEVICE: under a guard that does not hold the device writes the first component into the second (D1)
example : verdictH (ins "fma" ["rn", "f16"] [sel "%vh" 1, r "%fh", r "%fh", r "%fh"] (gd "%p"))
    = .undefined := by decide +kernel
-- fmah-component-destination-guard-first: DEVICE: refused with the others (D1)
example : verdictH (ins "fma" ["rn", "relu", "f16x2"] [sel "%vb" 0, r "%br", r "%br", r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- fmah-component-guard-bf16: DEVICE: (D1)
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%vh" 0, r "%bh", r "%bh", r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- fmah-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdictH (ins "fma" ["rn", "sat", "f16"] [sel "%vh" 1, r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- fmah-sat-component-f16x2: DEVICE: (D2)
example : verdictH (ins "fma" ["rn", "ftz", "sat", "f16x2"] [sel "%vb" 0, r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- fmah-sat-component-source
example : verdictH (ins "fma" ["rn", "sat", "f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel

/-! ### The declared type of each operand against the instruction type -/

-- fmah-m-f16-f16-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-f16-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-f16-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-f16-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-b16-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%bh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-b16-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-b16-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%bh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-b16-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-u16-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%h", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u16-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u16-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u16-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- fmah-m-f16-s16-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%sh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-s16-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%sh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-s16-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%sh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-s16-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%sh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b32-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%br", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b32-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%br", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b32-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b32-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u32-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%r", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u32-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%r", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u32-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%r", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-u32-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%r"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f32-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%f", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f32-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f32-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%f", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f32-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f16x2-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%hx", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f16x2-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%hx", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f16x2-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%hx", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-f16x2-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%hx"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b64-d
example : verdictH (ins "fma" ["rn", "f16"] [r "%bd", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b64-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%bd", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b64-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-b64-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%bd"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vf16-d
example : verdictH (ins "fma" ["rn", "f16"] [sel "%vfh" 1, r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-vf16-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%vfh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-vf16-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", sel "%vfh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-vf16-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", sel "%vfh" 1])
    = .accepted := by decide +kernel
-- fmah-m-f16-vb16-d
example : verdictH (ins "fma" ["rn", "f16"] [sel "%vh" 1, r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-vb16-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%vh" 1, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-vb16-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- fmah-m-f16-vb16-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- fmah-m-f16-vb32-d
example : verdictH (ins "fma" ["rn", "f16"] [sel "%vb" 1, r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb32-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%vb" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb32-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", sel "%vb" 1, r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb32-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16-vf16x2-d
example : verdictH (ins "fma" ["rn", "f16"] [sel "%vhx" 1, r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vf16x2-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%vhx" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vf16x2-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", sel "%vhx" 1, r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vf16x2-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb64-d
example : verdictH (ins "fma" ["rn", "f16"] [sel "%vd" 1, r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb64-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%vd" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb64-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", sel "%vd" 1, r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vb64-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16-vu32-d
example : verdictH (ins "fma" ["rn", "f16"] [sel "%w" 1, r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vu32-a
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", sel "%w" 1, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vu32-b
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", sel "%w" 1, r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16-vu32-c
example : verdictH (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", sel "%w" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%fh", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b16-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%bh", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b16-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b16-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b16-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u16-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%h", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u16-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u16-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%h", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u16-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-s16-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%sh", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-s16-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%sh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-s16-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%sh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-s16-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%sh"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b32-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-b32-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-b32-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-b32-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-u32-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%r", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u32-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u32-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-u32-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f32-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%f", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f32-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%f", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f32-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f32-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%f"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16x2-d: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%hx", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16x2-a: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16x2-b: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-f16x2-c: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b64-d
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%bd", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b64-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b64-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-b64-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16-d
example : verdictH (ins "fma" ["rn", "f16x2"] [sel "%vfh" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb16-d
example : verdictH (ins "fma" ["rn", "f16x2"] [sel "%vh" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb16-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb16-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb16-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb32-d
example : verdictH (ins "fma" ["rn", "f16x2"] [sel "%vb" 1, r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-vb32-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-vb32-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-vb32-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- fmah-m-f16x2-vf16x2-d: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [sel "%vhx" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16x2-a: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16x2-b: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vf16x2-c: STRICTER: not a type the section names for the operands
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb64-d
example : verdictH (ins "fma" ["rn", "f16x2"] [sel "%vd" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb64-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb64-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vb64-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vu32-d
example : verdictH (ins "fma" ["rn", "f16x2"] [sel "%w" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vu32-a
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vu32-b
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-f16x2-vu32-c
example : verdictH (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%fh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%fh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b16-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-b16-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-b16-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-b16-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-u16-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%h", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u16-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%h", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u16-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u16-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%h"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-s16-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%sh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-s16-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%sh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-s16-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%sh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-s16-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%sh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b32-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%br", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b32-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%br", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b32-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b32-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u32-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%r", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u32-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%r", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u32-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%r", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-u32-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%r"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f32-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%f", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f32-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%f", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f32-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%f", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f32-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%f"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16x2-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%hx", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16x2-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%hx", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16x2-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%hx", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-f16x2-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%hx"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b64-d
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bd", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b64-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bd", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b64-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bd", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-b64-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bd"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16-d
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%vfh" 1, r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", sel "%vfh" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", sel "%vfh" 1, r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb16-d
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%vh" 1, r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-vb16-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", sel "%vh" 1, r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-vb16-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", sel "%vh" 1, r "%bh"])
    = .accepted := by decide +kernel
-- fmah-m-bf16-vb16-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", sel "%vh" 1])
    = .accepted := by decide +kernel
-- fmah-m-bf16-vb32-d
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%vb" 1, r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb32-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", sel "%vb" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb32-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", sel "%vb" 1, r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb32-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", sel "%vb" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16x2-d
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%vhx" 1, r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16x2-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", sel "%vhx" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16x2-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", sel "%vhx" 1, r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vf16x2-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb64-d
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%vd" 1, r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb64-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", sel "%vd" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb64-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", sel "%vd" 1, r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vb64-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", sel "%vd" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vu32-d
example : verdictH (ins "fma" ["rn", "bf16"] [sel "%w" 1, r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vu32-a
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", sel "%w" 1, r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vu32-b
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", sel "%w" 1, r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16-vu32-c
example : verdictH (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", sel "%w" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%fh", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%fh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%fh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b16-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%bh", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b16-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%bh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b16-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b16-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u16-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%h", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u16-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%h", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u16-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%h", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u16-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%h"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-s16-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%sh", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-s16-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%sh", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-s16-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%sh", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-s16-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%sh"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b32-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-b32-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-b32-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-b32-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-u32-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%r", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u32-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u32-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-u32-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f32-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%f", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f32-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%f", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f32-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f32-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%f"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16x2-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%hx", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16x2-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%hx", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16x2-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-f16x2-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b64-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%bd", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b64-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b64-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-b64-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [sel "%vfh" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", sel "%vfh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", sel "%vfh" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", sel "%vfh" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb16-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [sel "%vh" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb16-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", sel "%vh" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb16-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", sel "%vh" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb16-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", sel "%vh" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb32-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [sel "%vb" 1, r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-vb32-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", sel "%vb" 1, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-vb32-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-vb32-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", sel "%vb" 1])
    = .accepted := by decide +kernel
-- fmah-m-bf16x2-vf16x2-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [sel "%vhx" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16x2-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", sel "%vhx" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16x2-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", sel "%vhx" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vf16x2-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", sel "%vhx" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb64-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [sel "%vd" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb64-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", sel "%vd" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb64-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", sel "%vd" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vb64-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", sel "%vd" 1])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vu32-d
example : verdictH (ins "fma" ["rn", "bf16x2"] [sel "%w" 1, r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vu32-a
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", sel "%w" 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vu32-b
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", sel "%w" 1, r "%br"])
    = .invalid := by decide +kernel
-- fmah-m-bf16x2-vu32-c
example : verdictH (ins "fma" ["rn", "bf16x2"] [r "%br", r "%br", r "%br", sel "%w" 1])
    = .invalid := by decide +kernel

/-! ### What it computes

`run` gives the bits the model writes for the bits of the three sources where no element is
a NaN, and `none` where one is (then the bits are the oracle's: some NaN there). Each
example is a result an RTX 5090 gave for the same operands (`scripts/probes/fma-half.py`). -/

open PTX.Instructions in
/-- The bits of `fma.rn{.ftz}{.sat}{.relu}.t` for three sources, if no element is a NaN. -/
def run (ftz sat relu : Bool) (t : DataType) (a b c : Nat) : Option Nat :=
  let f : FmaHalf.Form := ⟨ftz, sat, relu, t, .bucket, .bucket, .bucket, .bucket⟩
  match formatOf t with
  | some fmt =>
    let vs := FmaHalf.values f (BitVec.ofNat _ a) (BitVec.ofNat _ b) (BitVec.ofNat _ c)
    if vs.any (·.isNaN) then none else (vs.mapM fmt.encode?).map fun ns => (packed t ns).toNat
  | none => none

-- Fused: `(1 + 2^-10)^2 - (1 + 2^-9)` is `2^-20`, a subnormal number; the product rounded
-- first would give 0.
example : run false false false f16 0x3c01 0x3c01 0xbc02 = some 0x0010 := by decide +kernel
-- With `.ftz` the result `2^-20` is flushed.
example : run true false false f16 0x3c01 0x3c01 0xbc02 = some 0x0000 := by decide +kernel
-- The boundary of `.ftz` (review of 9.7.4.4, finding 1): `2^-14 * (1 - 2^-11)` is halfway
-- between the largest subnormal number and the smallest normal one. Rounded to the format
-- it is `0x0400`; with `.ftz` it is flushed, being tiny after rounding with an unbounded
-- exponent. The device gives the same.
example : run false false false f16 0x0400 0x3bff 0x0000 = some 0x0400 := by decide +kernel
example : run true false false f16 0x0400 0x3bff 0x0000 = some 0x0000 := by decide +kernel
-- `-0 * 1 + -0` is `-0`; with `.relu` `+0`, the sign bit read as negative (review of
-- 9.7.4.4, finding 2), as the device has it.
example : run false false false f16 0x8000 0x3c00 0x8000 = some 0x8000 := by decide +kernel
example : run false false true f16 0x8000 0x3c00 0x8000 = some 0x0000 := by decide +kernel
example : run false false true bf16 0x8000 0x3f80 0x8000 = some 0x0000 := by decide +kernel
-- `-1 * 1 + 1/2` with `.relu`, in both formats: `+0`.
example : run false false true f16 0xbc00 0x3c00 0x3800 = some 0x0000 := by decide +kernel
example : run false false true bf16 0xbf80 0x3f80 0x3f00 = some 0x0000 := by decide +kernel
-- `-Inf` with `.relu`: `+0`; `Inf - Inf` with `.relu`: a NaN, which the oracle chooses.
example : run false false true f16 0xfc00 0x3c00 0x0000 = some 0x0000 := by decide +kernel
example : run false false true bf16 0x7f80 0x3f80 0xff80 = none := by decide +kernel
-- `2^-14 * 1/2` is the subnormal number `2^-15`; with `.ftz.relu` it is flushed to `+0`.
example : run false false true f16 0x0400 0x3800 0x0000 = some 0x0200 := by decide +kernel
example : run true false true f16 0x0400 0x3800 0x0000 = some 0x0000 := by decide +kernel
-- `.sat`: `3/2 * 1 + 0` is clamped to 1, a NaN to `+0`.
example : run false true false f16 0x3e00 0x3c00 0x0000 = some 0x3c00 := by decide +kernel
example : run false true false f16 0x7e01 0x3c00 0x0000 = some 0x0000 := by decide +kernel
-- The example of the section `fma.rn.relu.f16x2 p3, p1, p2, p2;`, on `2 * 3 + 3` and
-- `1/2 * -4 + -4`: element 0 is 9, element 1 is `-6`, which `.relu` makes `+0`.
example : run false false false f16x2 0x38004000 0xc4004200 0xc4004200 = some 0xc6004880 := by
  decide +kernel
example : run false false true f16x2 0x38004000 0xc4004200 0xc4004200 = some 0x00004880 := by
  decide +kernel

end PTX.Tests.Instructions.FmaHalf
