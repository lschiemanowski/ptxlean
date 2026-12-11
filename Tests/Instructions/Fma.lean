module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `fma`

What the decoder of `PTXLean/Instructions/Fma.lean` says, with one example for each probe
on `fma` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what `fma` computes, with the
values an RTX 5090 gave for the same operands (`scripts/probes/fma.ptx`, and
`fma-nan.ptx` for the NaNs); and a kernel in
which the oracle chooses a NaN.
-/

namespace PTX.Tests.Instructions.Fma

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions


/-! ### Fma: rounding, modifiers and types -/

-- fma-rn-f32
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-rn-f64
example : verdict (ins "fma" ["rn", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- fma-rz-f32
example : verdict (ins "fma" ["rz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-rz-f64
example : verdict (ins "fma" ["rz", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- fma-rm-f32
example : verdict (ins "fma" ["rm", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-rm-f64
example : verdict (ins "fma" ["rm", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- fma-rp-f32
example : verdict (ins "fma" ["rp", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-rp-f64
example : verdict (ins "fma" ["rp", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- fma-no-rounding: there is no default rounding mode
example : verdict (ins "fma" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-two-roundings
example : verdict (ins "fma" ["rn", "rz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-rn-twice
example : verdict (ins "fma" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-rna
example : verdict (ins "fma" ["rna", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-ftz
example : verdict (ins "fma" ["rn", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-sat
example : verdict (ins "fma" ["rn", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-ftz-sat
example : verdict (ins "fma" ["rn", "ftz", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-order: STRICTER: `ptxas` takes the modifiers in any order; the syntax has `.rnd`,
-- `.ftz`, `.sat`, the type
example : verdict (ins "fma" ["f32", "ftz", "rn"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-ftz-twice
example : verdict (ins "fma" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-sat-twice: STRICTER
example : verdict (ins "fma" ["rn", "sat", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-ftz-f64
example : verdict (ins "fma" ["rn", "ftz", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- fma-sat-f64
example : verdict (ins "fma" ["rn", "sat", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- fma-f32x2
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- fma-f16: half precision: defined by 9.7.4.4 (`FmaHalf.lean`)
example : verdict (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fma-bf16
example : verdict (ins "fma" ["rn", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fma-mixed: mixed precision: defined by 9.7.5.3 (`FmaMixed.lean`)
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fma-u32
example : verdict (ins "fma" ["rn", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- fma-bits-type
example : verdict (ins "fma" ["rn", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-no-type
example : verdict (ins "fma" ["rn"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-two-types
example : verdict (ins "fma" ["rn", "f32", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### Fma: operands -/

-- fma-bits-registers: a `.b32` register goes with `.f32`
example : verdict (ins "fma" ["rn", "f32"] [r "%br", r "%br", r "%f", r "%br"])
    = .accepted := by decide +kernel
-- fma-b64-registers
example : verdict (ins "fma" ["rn", "f64"] [r "%bd", r "%bd", r "%fd", r "%bd"])
    = .accepted := by decide +kernel
-- fma-u32-source
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-u32-destination
example : verdict (ins "fma" ["rn", "f32"] [r "%r", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-f64-source-in-f32
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%fd", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-constants
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", dec 2.5, .const (.f32Bits 0x3f800000)])
    = .accepted := by decide +kernel
-- fma-all-constants
example : verdict (ins "fma" ["rn", "f32"] [r "%f", dec 1.5, dec 2.5, dec 3.5])
    = .accepted := by decide +kernel
-- fma-integer-constant
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", n 2, r "%f"])
    = .invalid := by decide +kernel
-- fma-double-constant
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", .const (.f64Bits 0x4004000000000000), r "%f"])
    = .accepted := by decide +kernel
-- fma-single-constant-f64: STRICTER: `ptxas` zero-extends the 32 bits
example : verdict (ins "fma" ["rn", "f64"] [r "%fd", r "%fd", .const (.f32Bits 0x40200000), r "%fd"])
    = .invalid := by decide +kernel
-- fma-special-register
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%clock", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-bucket
example : verdict (ins "fma" ["rn", "f32"] [.atom .bucket, r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-variable
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "g", r "%f"])
    = .invalid := by decide +kernel
-- fma-three-operands
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- fma-five-operands
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-guarded
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- fma-component-source
example : verdict (ins "fma" ["rn", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1, r "%f"])
    = .accepted := by decide +kernel
-- fma-component-destination
example : verdict (ins "fma" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-component-destination-second
example : verdict (ins "fma" ["rz", "ftz", "f32"] [sel "%vb" 1, r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- fma-v4-component-destination
example : verdict (ins "fma" ["rp", "f32"] [sel "%vf" 3, sel "%vf" 2, r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- fma-f64-component-destination
example : verdict (ins "fma" ["rm", "f64"] [sel "%vd" 1, r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- fma-component-destination-guard: DEVICE: under a guard that does not hold the device
-- writes the first component into the second (D1)
example : verdict (ins "fma" ["rn", "f32"] [sel "%vb" 1, r "%f", r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- fma-component-destination-guard-first: DEVICE: refused with the others (D1)
example : verdict (ins "fma" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- fma-f64-component-guard: DEVICE (D1)
example : verdict (ins "fma" ["rz", "f64"] [sel "%vd" 1, r "%fd", r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- fma-sat-component: DEVICE: `.sat` does not clamp a result written to a component (D2)
example : verdict (ins "fma" ["rn", "sat", "f32"] [sel "%vb" 1, r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- fma-sat-component-ftz: DEVICE (D2)
example : verdict (ins "fma" ["rm", "ftz", "sat", "f32"] [sel "%vb" 0, r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- fma-sat-component-source
example : verdict (ins "fma" ["rn", "sat", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1, r "%f"])
    = .accepted := by decide +kernel

/-! ### Fma: the order of the modifiers, and operands `ptxas` takes beyond the spec -/

-- fma-sat-after-type: STRICTER: `.sat` after the type
example : verdict (ins "fma" ["rn", "f32", "sat"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-f64-rounding-after-type: STRICTER: the rounding modifier after the type
example : verdict (ins "fma" ["f64", "rz"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- fma-ftz-before-rounding: STRICTER: the rounding modifier after `.ftz`
example : verdict (ins "fma" ["ftz", "rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-sat-before-rounding: STRICTER: the rounding modifier after `.sat`
example : verdict (ins "fma" ["sat", "rz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-sat-before-ftz: STRICTER: `.ftz` after `.sat`
example : verdict (ins "fma" ["rn", "sat", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-reversed: STRICTER: the order of the syntax reversed
example : verdict (ins "fma" ["f32", "sat", "ftz", "rm"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-f64-ftz-after-type
example : verdict (ins "fma" ["rn", "f64", "ftz"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- fma-no-rounding-f64
example : verdict (ins "fma" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- fma-cc
example : verdict (ins "fma" ["rn", "cc", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-satfinite
example : verdict (ins "fma" ["rn", "satfinite", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-f64-decimal-constant
example : verdict (ins "fma" ["rm", "f64"] [r "%fd", dec (3/2), r "%fd", .const (.f64Bits 0x3ff0000000000000)])
    = .accepted := by decide +kernel
-- fma-predicate
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- fma-function: STRICTER: the name of a device function as a source; the spec has it in
-- `call` and `mov` (6.4.4)
example : verdict (ins "fma" ["rn", "f32"] [r "%f", r "%f", r "inc", r "%f"])
    = .invalid := by decide +kernel
-- fma-kernel: STRICTER: the name of the kernel
example : verdict (ins "fma" ["rz", "f64"] [r "%fd", r "k", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- fma-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "fma" ["rn", "pred", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### Fma: the other families (half precision, packed, mixed precision)

Half precision is defined by its own section (9.7.4.4, `FmaHalf.lean`) but for `.oob`, and
mixed precision by its own (9.7.5.3, `FmaMixed.lean`) but for the packed types; the others
are not defined, and still told apart from what is not PTX: each family has its rounding
modes, its modifiers and its operand types (9.7.3.6, 9.7.5.3). -/

-- fma-half-rz: half precision has `.rn` only
example : verdict (ins "fma" ["rz", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fma-half-ftz-sat
example : verdict (ins "fma" ["rn", "ftz", "sat", "f16"] [r "%fh", r "%bh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fma-half-relu
example : verdict (ins "fma" ["rn", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fma-half-relu-sat
example : verdict (ins "fma" ["rn", "sat", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fma-half-oob: PART: `.oob` is refused (9.7.4.4: the spec gives no encoding of the OOB-NaN)
example : verdict (ins "fma" ["rn", "oob", "relu", "f16"] [r "%fh", r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- fma-half-u16-register
example : verdict (ins "fma" ["rn", "f16"] [r "%fh", r "%h", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- fma-half-constant
example : verdict (ins "fma" ["rn", "f16"] [r "%fh", r "%fh", dec 1.0, r "%fh"])
    = .invalid := by decide +kernel
-- fma-f16x2
example : verdict (ins "fma" ["rn", "f16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- fma-f16x2-f32-register
example : verdict (ins "fma" ["rn", "f16x2"] [r "%br", r "%f", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-half-component-source: components of a vector register, as sources and as
-- destination
example : verdict (ins "fma" ["rn", "f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1, r "%fh"])
    = .accepted := by decide +kernel
-- fma-half-component-destination
example : verdict (ins "fma" ["rn", "f16"] [sel "%vh" 0, r "%fh", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- fma-f16x2-component
example : verdict (ins "fma" ["rn", "f16x2"] [sel "%vb" 0, r "%br", sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- fma-f16x2-vector
example : verdict (ins "fma" ["rn", "f16x2"] [r "%br", r "%vb", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-bf16-ftz
example : verdict (ins "fma" ["rn", "ftz", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fma-bf16-sat
example : verdict (ins "fma" ["rn", "sat", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fma-bf16-relu
example : verdict (ins "fma" ["rn", "relu", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- fma-bf16-f16-register
example : verdict (ins "fma" ["rn", "bf16"] [r "%bh", r "%fh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fma-bf16-rz: STRICTER: the spec has `.rn` only
example : verdict (ins "fma" ["rz", "bf16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- fma-f32x2-ftz
example : verdict (ins "fma" ["rz", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- fma-f32x2-sat
example : verdict (ins "fma" ["rn", "sat", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-f64-register
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%fd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-constant
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%bd", dec 1.0, r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-component-source
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", sel "%vd" 0, sel "%vd" 1, r "%bd"])
    = .accepted := by decide +kernel
-- fma-f32x2-component-destination
example : verdict (ins "fma" ["rn", "f32x2"] [sel "%vd" 0, r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- fma-f32x2-rm
example : verdict (ins "fma" ["rm", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- fma-f32x2-rp-ftz
example : verdict (ins "fma" ["rp", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- fma-f32x2-guard
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"] (gd "%p"))
    = .accepted := by decide +kernel
-- fma-f32x2-component-guard: DEVICE (D1)
example : verdict (ins "fma" ["rz", "f32x2"] [sel "%vd" 1, r "%bd", r "%bd", sel "%vd" 0] (gd "%p" true))
    = .undefined := by decide +kernel
-- fma-f32x2-no-rounding
example : verdict (ins "fma" ["ftz", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-rounding-twice
example : verdict (ins "fma" ["rn", "rz", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-ftz-twice
example : verdict (ins "fma" ["rn", "ftz", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-relu
example : verdict (ins "fma" ["rn", "relu", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-u64-register
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%bd", r "%d", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-f32-destination
example : verdict (ins "fma" ["rn", "f32x2"] [r "%f", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-bucket
example : verdict (ins "fma" ["rn", "f32x2"] [.atom .bucket, r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-three-operands
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-vector
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%vd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-modifier-order: STRICTER
example : verdict (ins "fma" ["f32x2", "rn"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-ftz-before-rounding: STRICTER
example : verdict (ins "fma" ["ftz", "rm", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-reversed: STRICTER
example : verdict (ins "fma" ["f32x2", "ftz", "rp"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-f32x2-function: STRICTER
example : verdict (ins "fma" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd", r "inc"])
    = .invalid := by decide +kernel
-- fma-f32x2-pred-modifier: STRICTER
example : verdict (ins "fma" ["rn", "f32x2", "pred"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-relu-f32
example : verdict (ins "fma" ["rn", "relu", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-oob-f32
example : verdict (ins "fma" ["rn", "oob", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- fma-mixed-sat
example : verdict (ins "fma" ["rn", "sat", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fma-mixed-bf16
example : verdict (ins "fma" ["rz", "f32", "bf16"] [r "%f", r "%bh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- fma-mixed-constant
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%fh", dec 1.0])
    = .accepted := by decide +kernel
-- fma-mixed-ftz
example : verdict (ins "fma" ["rn", "ftz", "f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fma-mixed-no-rounding: the text of the spec makes the rounding mode optional here; `ptxas` requires it
example : verdict (ins "fma" ["f32", "f16"] [r "%f", r "%fh", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fma-mixed-operands
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fma-mixed-component-source
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", sel "%vh" 0, r "%fh", sel "%vb" 1])
    = .accepted := by decide +kernel
-- fma-mixed-component-destination
example : verdict (ins "fma" ["rn", "f32", "f16"] [sel "%vb" 0, r "%fh", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- fma-mixed-component-narrow
example : verdict (ins "fma" ["rn", "f32", "f16"] [r "%f", sel "%vb" 0, r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- fma-mixed-f64
example : verdict (ins "fma" ["rn", "f64", "f16"] [r "%fd", r "%fh", r "%fh", r "%fd"])
    = .invalid := by decide +kernel
-- fma-mixed-packed: PART: refused by name (9.7.5.3: the section does not say what the elements of `b`
--   are); in the spec from PTX 9.4, the `ptxas` of CUDA 13.2 does not know it
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"] [r "%bd", r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel

/-! ### Packed mixed precision and the alternate formats

Both are from PTX 9.4, which the `ptxas` of CUDA 13.2 does not know: it rejects every one
of these, and what is said here follows the spec alone. An operand has to fit the type the
instruction gives it: in the packed mixed form the first source holds two 16-bit numbers
and is 32 bits wide. -/

-- fma-mixed-packed-bf16: PART: refused by name (9.7.5.3), as above
example : verdict (ins "fma" ["rz", "f32x2", "bf16x2", "f32x2", "f32x2"] [r "%bd", r "%br", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- fma-mixed-packed-component: PART
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"] [sel "%vd" 0, sel "%vb" 0, r "%bd", sel "%vd" 1])
    = .undefined := by decide +kernel
-- fma-mixed-packed-wide-component: the first source holds two 16-bit numbers
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"] [r "%bd", sel "%vd" 0, r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-mixed-packed-registers
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-mixed-packed-narrow
example : verdict (ins "fma" ["rn", "f32x2", "f16x2", "f32x2", "f32x2"] [r "%br", r "%br", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- fma-alt: PART
example : verdict (ins "fma" ["rn", "e5m2x4", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- fma-alt-unrounded: PART
example : verdict (ins "fma" ["e4m3x4", "ue8m0x4", "e2m1p4x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- fma-alt-satfinite: PART
example : verdict (ins "fma" ["rn", "satfinite", "e5m2x4", "e2m1x4", "e4m3x4"] [r "%br", r "%bh", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- fma-alt-component: PART
example : verdict (ins "fma" ["rn", "e5m2x4", "e4m3x4", "e4m3x4"] [sel "%vb" 0, r "%br", sel "%vb" 1, r "%br"])
    = .undefined := by decide +kernel
-- fma-alt-e2m1x4-wide
example : verdict (ins "fma" ["rn", "e5m2x4", "e2m1x4", "e4m3x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-alt-rz
example : verdict (ins "fma" ["rz", "e5m2x4", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-alt-result-type
example : verdict (ins "fma" ["rn", "e3m2x4", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-alt-u32-register
example : verdict (ins "fma" ["rn", "e5m2x4", "e4m3x4", "e4m3x4"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- fma-alt-wide-component
example : verdict (ins "fma" ["rn", "e5m2x4", "e4m3x4", "e4m3x4"] [r "%br", sel "%vd" 0, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- fma-alt-relu
example : verdict (ins "fma" ["rn", "relu", "e5m2x4", "e4m3x4", "e4m3x4"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

`fma.f32` "requires `sm_20` or higher" and `fma.f64` `sm_13` (9.7.3.6). A form names the
instruction with its type as a feature, besides the type, so the check of a module asks
the feature table for it. In the table here `fma.f32` needs `sm_80`, to have two targets
that are in scope; the real rule is `sm_20`, and the feature table of the instruction
library is not written yet. The kernel declares `.f32` registers only, which every target
has. -/

def tableFma : FeatureTable := fun f =>
  if f.name == "fma.f32" then some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else if f.name == "fma.f64" then some [{ since := ⟨7, 0⟩, rule := .all }]
  else if f.name == ".f32" then some [{ since := ⟨7, 0⟩, rule := .all }]
  else table f

def fmaOn (sm : Nat) : Option CheckError :=
  match check tableFma PTX.Instructions.decoder
      (modOf [kernel [reg f32 "%f", ins "fma" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"], ret]]
        ⟨9, 2⟩ sm) with
  | .ok _    => none
  | .error e => some e

example : fmaOn 75 = some (.unavailable "k" 0 ⟨"fma.f32"⟩) := by decide +kernel
example : fmaOn 80 = none := by decide +kernel

/-! ### What `fma` computes

Each list is one group of `scripts/probes/fma.ptx`: the operands as encodings, and the
result as the device gave it. `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of a single-precision `fma` of three encodings; `none` for a NaN. -/
def single (rnd : RoundingMode) (ftz sat : Bool) (a b c : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match Fma.valueOf fmt rnd ftz sat (fmt.decodeNat a) (fmt.decodeNat b) (fmt.decodeNat c) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for double precision. -/
def double (rnd : RoundingMode) (a b c : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match Fma.valueOf fmt rnd false false (fmt.decodeNat a) (fmt.decodeNat b) (fmt.decodeNat c) with
  | .nan => none
  | v    => fmt.encode? v


-- NaN results, single precision: always `0x7fffffff` on the device; the core asks the oracle
example : [single .rn false false 0x7fc00001 0x3f800000 0x3f800000,
    single .rn false false 0x3f800000 0x7fc00002 0x3f800000,
    single .rn false false 0x3f800000 0x3f800000 0x7fc00003,
    single .rn false false 0x7fc00001 0x7fc00002 0x7fc00003,
    single .rn false false 0xffc00011 0x7fc00002 0x3f800000,
    single .rn false false 0x7f800001 0x3f800000 0x3f800000,
    single .rn false false 0x3f800000 0x3f800000 0x7f800003,
    single .rn false false 0x7f800000 0x00000000 0x3f800000,
    single .rn false false 0x7f800000 0x3f800000 0xff800000,
    single .rn false false 0x00000000 0x7f800000 0x7fc00003]
  = [none, none, none, none, none, none, none, none, none, none] := by
  decide +kernel

-- `.ftz`: a subnormal input is a zero of its sign; a result is zero if it is below the smallest
--   normal number after rounding to 24 bits without a lower bound on the exponent. `0x1fffffff`
--   times `0x20000000` is `(1 - 2^-24) * 2^-126`, which has 24 bits and is flushed in every
--   mode
example : [single .rn true false 0x1fffffff 0x20000000 0x00000000,
    single .rn false false 0x1fffffff 0x20000000 0x00000000,
    single .rn true false 0x9fffffff 0x20000000 0x00000000,
    single .rn true false 0x1fffffff 0x1fffffff 0x00000000,
    single .rn false false 0x1fffffff 0x1fffffff 0x00000000,
    single .rz true false 0x1fffffff 0x20000000 0x00000000,
    single .rz false false 0x1fffffff 0x20000000 0x00000000,
    single .rz true false 0x9fffffff 0x20000000 0x00000000,
    single .rz true false 0x1fffffff 0x1fffffff 0x00000000,
    single .rz false false 0x1fffffff 0x1fffffff 0x00000000,
    single .rm true false 0x1fffffff 0x20000000 0x00000000,
    single .rm false false 0x1fffffff 0x20000000 0x00000000,
    single .rm true false 0x9fffffff 0x20000000 0x00000000,
    single .rm true false 0x1fffffff 0x1fffffff 0x00000000,
    single .rm false false 0x1fffffff 0x1fffffff 0x00000000,
    single .rp true false 0x1fffffff 0x20000000 0x00000000,
    single .rp false false 0x1fffffff 0x20000000 0x00000000,
    single .rp true false 0x9fffffff 0x20000000 0x00000000,
    single .rp true false 0x1fffffff 0x1fffffff 0x00000000,
    single .rp false false 0x1fffffff 0x1fffffff 0x00000000,
    single .rn true false 0x00800000 0x3f800000 0x00000000,
    single .rn true false 0x80000001 0x3f800000 0x80000000,
    single .rn true false 0x3f800000 0x00000000 0x00000001,
    single .rn true false 0x3f800000 0x00000000 0x80000001,
    single .rn true false 0x3f800000 0x00800000 0x807fffff,
    single .rn true false 0x3f800000 0x00c00000 0x80800000,
    single .rn false false 0x3f800000 0x00c00000 0x80800000,
    single .rm true false 0x3f800000 0x00800000 0x80c00000]
  = [some 0x00000000, some 0x00800000, some 0x80000000, some 0x00000000, some 0x007fffff, some 0x00000000, some 0x007fffff, some 0x80000000, some 0x00000000, some 0x007fffff, some 0x00000000, some 0x007fffff, some 0x80000000, some 0x00000000, some 0x007fffff, some 0x00000000, some 0x00800000, some 0x80000000, some 0x00000000, some 0x00800000, some 0x00800000, some 0x80000000, some 0x00000000, some 0x00000000, some 0x00800000, some 0x00000000, some 0x00400000, some 0x80000000] := by
  decide +kernel

-- `.ftz`, closer to the boundary: `0x20000001` times `0x1ffffffe` is `(1 - 2^-46) * 2^-126`.
--   With 24 bits it is the smallest normal number when rounding to nearest or away from zero,
--   and is then not flushed; toward zero it stays below and is flushed
example : [single .rn true false 0x20000001 0x1ffffffe 0x00000000,
    single .rn true false 0xa0000001 0x1ffffffe 0x00000000,
    single .rn false false 0x20000001 0x1ffffffe 0x00000000,
    single .rz true false 0x20000001 0x1ffffffe 0x00000000,
    single .rz true false 0xa0000001 0x1ffffffe 0x00000000,
    single .rz false false 0x20000001 0x1ffffffe 0x00000000,
    single .rm true false 0x20000001 0x1ffffffe 0x00000000,
    single .rm true false 0xa0000001 0x1ffffffe 0x00000000,
    single .rm false false 0x20000001 0x1ffffffe 0x00000000,
    single .rp true false 0x20000001 0x1ffffffe 0x00000000,
    single .rp true false 0xa0000001 0x1ffffffe 0x00000000,
    single .rp false false 0x20000001 0x1ffffffe 0x00000000]
  = [some 0x00800000, some 0x80800000, some 0x00800000, some 0x00000000, some 0x80000000, some 0x007fffff, some 0x00000000, some 0x80800000, some 0x007fffff, some 0x00800000, some 0x80000000, some 0x00800000] := by
  decide +kernel

-- `.sat`: the range from 0 to 1, and `+0` for a NaN, for `-0` and for everything negative
example : [single .rn false true 0x80000000 0x3f800000 0x80000000,
    single .rn false true 0x40000000 0x3f800000 0x00000000,
    single .rn false true 0xbf800000 0x3f800000 0x00000000,
    single .rn false true 0x7fc00001 0x3f800000 0x00000000,
    single .rn false true 0x3f000000 0x3f800000 0x00000000,
    single .rn false true 0xff800000 0x3f800000 0x00000000,
    single .rn false true 0x7f800000 0x3f800000 0x00000000,
    single .rn false true 0x3fc00000 0x3f800000 0x00000000,
    single .rn false true 0x00000001 0x3f800000 0x00000000,
    single .rn true true 0x00000001 0x3f800000 0x00000000,
    single .rn false true 0x3f7fffff 0x3f800000 0x00000000,
    single .rn false true 0x7f800000 0x00000000 0x00000000,
    single .rn false true 0x80000001 0x3f800000 0x00000000,
    single .rn true true 0x1fffffff 0x20000000 0x00000000]
  = [some 0x00000000, some 0x3f800000, some 0x00000000, some 0x00000000, some 0x3f000000, some 0x00000000, some 0x3f800000, some 0x3f800000, some 0x00000001, some 0x00000000, some 0x3f7fffff, some 0x00000000, some 0x00000000, some 0x00000000] := by
  decide +kernel

-- Without modifiers: one rounding of the exact result (the product `(1 + 2^-23)^2` minus `1 +
--   2^-22` is `2^-46` and not 0; an exact zero is `-0` only when rounding down)
example : [single .rn false false 0x3f800001 0x3f800001 0xbf800002,
    single .rz false false 0x3f800001 0x3f800001 0xbf800002,
    single .rm false false 0x3f800000 0x3f800000 0xbf800000,
    single .rn false false 0x3f800000 0x3f800000 0xbf800000,
    single .rp false false 0x7f7fffff 0x40000000 0x00000000,
    single .rz false false 0x7f7fffff 0x40000000 0x00000000,
    single .rn false false 0x3dcccccd 0x41200000 0xbf800000,
    single .rm false false 0x00000001 0x3f000000 0x00000000,
    single .rp false false 0x00000001 0x3f000000 0x00000000]
  = [some 0x28800000, some 0x28800000, some 0x80000000, some 0x00000000, some 0x7f800000, some 0x7f7fffff, some 0x32800000, some 0x00000000, some 0x00000001] := by
  decide +kernel

-- NaN results, double precision: the device gives one of the operands' NaNs, made quiet, or
-- `0xfff8000000000000`, and not the same one at run time as with constant operands
-- (`scripts/probes/fma-nan.ptx`); the core says only that it is a NaN.
example : [double .rn 0x7ff8000000000001 0x3ff0000000000000 0x3ff0000000000000,
    double .rn 0x3ff0000000000000 0x7ff8000000000002 0x3ff0000000000000,
    double .rn 0x3ff0000000000000 0x3ff0000000000000 0x7ff8000000000003,
    double .rn 0x7ff8000000000001 0x7ff8000000000002 0x7ff8000000000003,
    double .rn 0xfff8000000000011 0x7ff8000000000002 0x3ff0000000000000,
    double .rn 0x7ff0000000000001 0x3ff0000000000000 0x3ff0000000000000,
    double .rn 0x3ff0000000000000 0x3ff0000000000000 0x7ff0000000000003,
    double .rn 0x7ff0000000000000 0x0000000000000000 0x3ff0000000000000,
    double .rn 0x7ff0000000000000 0x3ff0000000000000 0xfff0000000000000,
    double .rn 0x0000000000000000 0x7ff0000000000000 0x7ff8000000000003]
  = List.replicate 10 none := by
  decide +kernel

/-! ### What `fma.f32x2` computes

Each element is the single-precision `fma` of its three elements, element 0 in the low 32
bits. The operands and the results are cases of `scripts/probes/fma.py`, as an RTX 5090
gave them (the first is the example of the section, `fma.rp.ftz.f32x2`); `none` is a NaN,
which the oracle chooses for its element, and the device has `0x7fffffff` there. -/

open PTX.Instructions in
/-- The encodings of the two elements of `fma.rnd{.ftz}.f32x2` of three 64-bit operands;
`none` for a NaN. -/
def pair (rnd : RoundingMode) (ftz : Bool) (a b c : Nat) : List (Option Nat) :=
  (Fma.pairValues ⟨rnd, ftz, .bucket, .bucket, .bucket, .bucket⟩ (BitVec.ofNat 64 a)
      (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)).map fun v =>
    match v with
    | .nan => none
    | v    => FloatFormat.binary32.encode? v

-- Element 0: `(1 + 2^-23)^2 - (1 + 2^-22)` is `2^-46`, which a product rounded first loses;
-- element 1: subnormal inputs flushed, `+0 + -0` rounded upward is `+0`.
example : pair .rp true 0x000000053f800001 0x3f8000003f800001 0x80000001bf800002
    = [some 0x28800000, some 0x00000000] := by decide +kernel
-- A NaN in one element and a number in the other, each way round.
example : pair .rn false 0x7fc000003f800001 0x7f8000003f800001 0x00000000bf800002
    = [some 0x28800000, none] := by decide +kernel
example : pair .rz false 0x3f80000100000000 0x3f7ffffe7f800000 0xbf8000007f800001
    = [none, some 0xa8800000] := by decide +kernel
example : pair .rm true 0x7f8000007f7fffff 0x3f8000003f800000 0x7fc1234573000000
    = [some 0x7f7fffff, none] := by decide +kernel
-- Pseudo-random bits in one element; in the other of the second, infinity times the
-- smallest subnormal number, without `.ftz`.
example : pair .rn true 0x23795a2cc0400000 0x4d0084507e7fffff 0xb0fa5bef80000001
    = [some 0xff3fffff, some 0xa58a9120] := by decide +kernel
example : pair .rp false 0x7f8000009d1ca819 0x000000012f537d45 0x0000000008217271
    = [some 0x8d0142d8, some 0x7f800000] := by decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.f32 %a, 0f7f800000      // infinity
1  mov.f32 %b, 0f00000000
2  mov.f32 %c, 0f3f800000
3  fma.rn.f32 %d, %a, %b, %c   // infinity times zero: a NaN
4  fma.rn.f32 %e, %c, %c, %c   // 1 * 1 + 1
``` -/

def kernelNaN : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x7f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0)],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "fma" ["rn", "f32"] [r "%d", r "%a", r "%b", r "%c"],
   ins "fma" ["rn", "f32"] [r "%e", r "%c", r "%c", r "%c"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the three `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 3 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨3, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's NaN is the result: the one an RTX 5090 gives, or another.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc00123] 1 = some (.inr (some 0xffc00123, none, [])) := by decide +kernel
-- The second `fma` has a number as result and asks nothing: the answer stays.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0x40000000, [5])) := by
  decide +kernel

/-! The step takes whatever the oracle says. An answer that is not a NaN is not one the
instruction permits, so that step is no behaviour (`Step.Behaves`): what is asked of the
oracle is `isNaNBits` (`Instructions.admitted_writeFloat_nan`). -/

example : withOracle [0x3f800000] 1 = some (.inr (some 0x3f800000, none, [])) := by decide +kernel
example : PTX.Instructions.isNaNBits f32 0x3f800000#32 = false := by decide +kernel
example : PTX.Instructions.isNaNBits f32 0x7fffffff#32 = true := by decide +kernel
example : PTX.Instructions.isNaNBits f32 0x7f800000#32 = false := by decide +kernel
example : PTX.Instructions.isNaNBits f64 0xfff8000000000000#64 = true := by decide +kernel

end PTX.Tests.Instructions.Fma
