module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mma.sync` with half-precision elements

What the decoder of `PTXLean/Instructions/MmaFloat.lean` says, with one example for each
probe `mmaf-*` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the bound allows; and a
kernel on a warp with what an RTX 5090 computed for it (`scripts/probes/mma.py`,
`model-f16`).

The spec leaves the result open, so the model does not compute what the device gave. What
is checked is that the device's results are ones the model allows when the launch lists
the bound `2^-21` for the form, and that a result that is not within the bound is not
allowed.
-/

namespace PTX.Tests.Instructions.MmaFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.MmaFloat (regular within allowed terms? contract)

/-! ### Forms -/

-- mmaf-f16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-in-place
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-guard
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]] (gd "%p"))
    = .accepted := by decide +kernel
-- mmaf-d-b32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-c-b32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"]])
    = .accepted := by decide +kernel
-- mmaf-d-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-c-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"]])
    = .invalid := by decide +kernel
-- mmaf-d-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-c-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mmaf-d-f16x2
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%hx", .ident "%hx", .ident "%hx", .ident "%hx"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-c-f16x2
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%hx", .ident "%hx", .ident "%hx", .ident "%hx"]])
    = .invalid := by decide +kernel
-- mmaf-d-f64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%fd", .ident "%fd", .ident "%fd", .ident "%fd"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-c-f64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%fd", .ident "%fd", .ident "%fd", .ident "%fd"]])
    = .invalid := by decide +kernel
-- mmaf-d-mixed
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%br", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-c-mixed
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%br", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-d-vector: PART: a whole vector register in place of a list of registers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.atom (.ident "%vf"), .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-c-vector: PART: a whole vector register in place of a list of registers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .atom (.ident "%vf")])
    = .undefined := by decide +kernel
-- mmaf-d-component: PART: a write to a component was not compared with the device for this instruction
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%vf" (some 0), .ident "%vf" (some 1), .ident "%vf" (some 2), .ident "%vf" (some 3)], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-c-component
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%vf" (some 0), .ident "%vf" (some 1), .ident "%vf" (some 2), .ident "%vf" (some 3)]])
    = .accepted := by decide +kernel
-- mmaf-d-two
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-c-two
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-d-bucket: PART: the bit bucket as a destination
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.bucket, .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-c-constant-single: PART: a constant as an accumulator
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.imm (.f32Bits 0x3F800000), .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-c-constant-decimal
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.imm (.float 1.0), .imm (.float 0.0), .imm (.float 0.0), .imm (.float 0.0)]])
    = .invalid := by decide +kernel
-- mmaf-c-constant-integer
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.imm (.int 0), .imm (.int 0), .imm (.int 0), .imm (.int 0)]])
    = .invalid := by decide +kernel
-- mmaf-a-f16x2
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%hx", .ident "%hx", .ident "%hx", .ident "%hx"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-a-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-f32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-b16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%bh", .ident "%bh", .ident "%bh", .ident "%bh"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-f16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%fh", .ident "%fh", .ident "%fh", .ident "%fh"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-b64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%bd", .ident "%bd", .ident "%bd", .ident "%bd"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-two
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-constant
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.imm (.int 1), .imm (.int 2), .imm (.int 3), .imm (.int 4)], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-vector
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .atom (.ident "%v"), .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-a-mixed
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%hx", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-a-component
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%vb" (some 0), .ident "%vb" (some 1), .ident "%vb" (some 0), .ident "%vb" (some 1)], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-a-pred
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%p", .ident "%p", .ident "%p", .ident "%p"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-b-f16x2
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%hx", .ident "%hx"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-b-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%r", .ident "%r"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-b-one
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-b-four
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-b-vector: PART: a whole vector register in place of a list of registers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .atom (.ident "%vb"), .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-b-b16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%bh", .ident "%bh"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-b-constant
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.imm (.int 1), .imm (.int 2)], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-b-other-type
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%hx", .ident "%hx"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-satfinite
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "satfinite", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-rounding
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "rn", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-col-row
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "col", "row", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-no-sync
example : verdict (ins "mma" ["aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-sync-twice: STRICTER: the syntax of the spec has `.sync` once
example : verdict (ins "mma" ["sync", "sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mmaf-order
example : verdict (ins "mma" ["f32", "f16", "f16", "f32", "aligned", "sync", "row", "col", "m16n8k16"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mmaf-three-operands
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"]])
    = .invalid := by decide +kernel
-- mmaf-types-f16-f16-f16-f32: COARSE: a form of another type is not looked at further; these types do not go together
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f16", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-types-f32-f16-f16-f16: COARSE: a form of another type is not looked at further; these types do not go together
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f16"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-types-f32-f16-f32-f32: COARSE: a form of another type is not looked at further; these types do not go together
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f32", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-types-f32-bf16-bf16-f32: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "bf16", "bf16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mmaf-types-f16-f16-f16-f16: COARSE: a form of another type is not looked at further; these types do not go together
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f16", "f16", "f16", "f16"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel

/-! ### The instruction is a feature

"`.f16` floating point type `mma` operation with `.m16n8k16` shape introduced in PTX ISA
version 7.0", and it requires "`sm_80` or higher". -/

def tableMma : FeatureTable := fun f =>
  if f == PTX.Instructions.MmaFloat.feature then some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else table f

def mmaOn (version : Version) (sm : Nat) : Bool :=
  (check tableMma PTX.Instructions.decoder
    (modOf [kernel [reg b32 "%x",
      ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"]
        [.braces (List.replicate 4 (.ident "%x")), .braces (List.replicate 4 (.ident "%x")),
         .braces (List.replicate 2 (.ident "%x")), .braces (List.replicate 4 (.ident "%x"))],
      ret]] version sm)).toOption.isSome

-- mmaf-target-75: TARGET: `sm_80` or higher
example : (mmaOn ⟨7, 0⟩ 75, mmaOn ⟨9, 2⟩ 75) = (false, false) := by decide +kernel
-- mmaf-target-80
example : (mmaOn ⟨7, 0⟩ 80, mmaOn ⟨9, 2⟩ 120) = (true, true) := by decide +kernel

/-! ### What the bound allows

`0x3c00` is 1 and `0x4000` is 2 in half precision; `0x3f800000` is 1, `0x40000000` is 2 and
`0x40000001` the next number in single precision. -/

-- An input the bound speaks of: a zero, or a number that is not subnormal.
example : (regular .binary16 0x3c00, regular .binary16 0x8000, regular .binary16 0x0001,
    regular .binary16 0x7c00, regular .binary16 0x7e00)
    = (some 1, some 0, none, none, none) := by decide +kernel
-- The terms 1 and 1: the sum is 2 and the sum of the magnitudes is 2. With the bound 0
-- only 2 is allowed; with `2^-22` the next number is too, which is `2^-22` away.
example : (within 0 [1, 1] 0x40000000, within 0 [1, 1] 0x40000001,
    within (1 / 2 ^ 22) [1, 1] 0x40000001, within (1 / 2 ^ 22) [1, 1] 0x40000003)
    = (true, false, true, false) := by decide +kernel
-- The scale is the sum of the magnitudes: with `2^30 - 2^30 + 1` that sum is `2^31 + 1`,
-- and the bound `2^-21` allows 0, which is what the device gives, as well as 1, and
-- not 2048 (`0x45000000`).
example : (within (1 / 2 ^ 21) [2 ^ 30, -2 ^ 30, 1] 0, within (1 / 2 ^ 21) [2 ^ 30, -2 ^ 30, 1] 0x3f800000,
    within (1 / 2 ^ 21) [2 ^ 30, -2 ^ 30, 1] 0x45000000)
    = (true, true, false) := by decide +kernel
-- A NaN and an infinity are not within a bound; where the sum of the magnitudes could
-- leave the format the bound says nothing.
example : (within 1 [1, 1] 0x7fc00000, within 1 [1, 1] 0x7f800000,
    within 1 [2 ^ 127, 2 ^ 127] 0x7f800000) = (false, false, true) := by decide +kernel
-- With no bound listed, or with an input the bound does not speak of, anything is allowed.
example : (allowed none (some [1, 1]) 0x7fc00000, allowed (some 0) none 0x12345678,
    allowed (some 0) (some [1, 1]) 0x12345678) = (true, true, false) := by decide +kernel

/-! ### A kernel

The registers are `%t` (`.u32`) and `%a0` to `%a3`, `%b0`, `%b1`, `%c0` to `%c3` and `%d0`
to `%d3` (`.b32`, in this order: `%a0` is register 1 and `%d0` register 11). Every thread
computes its fragments from its number, so that every half of a register of A and B and
every accumulator is a number that is not subnormal:

```
0   mov.u32 %t, %tid.x
1   add.u32 %a0, %t, 0x40003c00      5   add.u32 %b0, %t, 0x3c00c000
2   add.u32 %a1, %t, 0xc1003e00      6   add.u32 %b1, %t, 0x45003a00
3   add.u32 %a2, %t, 0x38004400      7   add.u32 %c0, %t, 0x41200000
4   add.u32 %a3, %t, 0xbc004200      8   add.u32 %c1, %t, 0xc2c80000
                                     9   add.u32 %c2, %t, 0x3dcccccd
                                     10  add.u32 %c3, %t, 0x49742400
11  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%d0, ..}, {%a0, ..}, {%b0, %b1}, {%c0, ..}
``` -/

def regs : List Stmt :=
  reg u32 "%t" ::
    ["%a0", "%a1", "%a2", "%a3", "%b0", "%b1", "%c0", "%c1", "%c2", "%c3", "%d0", "%d1", "%d2",
     "%d3"].map (reg b32)

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0],
   ins "add" ["u32"] [r "%a0", r "%t", n 0x40003c00], ins "add" ["u32"] [r "%a1", r "%t", n 0xc1003e00],
   ins "add" ["u32"] [r "%a2", r "%t", n 0x38004400], ins "add" ["u32"] [r "%a3", r "%t", n 0xbc004200],
   ins "add" ["u32"] [r "%b0", r "%t", n 0x3c00c000], ins "add" ["u32"] [r "%b1", r "%t", n 0x45003a00],
   ins "add" ["u32"] [r "%c0", r "%t", n 0x41200000], ins "add" ["u32"] [r "%c1", r "%t", n 0xc2c80000],
   ins "add" ["u32"] [r "%c2", r "%t", n 0x3dcccccd], ins "add" ["u32"] [r "%c3", r "%t", n 0x49742400]]

/-- The names are written out: the kernel of Lean does not compute with strings. -/
def mma (d0 : String := "%d0") : Stmt :=
  ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"]
    [.braces [.ident d0, .ident "%d1", .ident "%d2", .ident "%d3"],
     .braces [.ident "%a0", .ident "%a1", .ident "%a2", .ident "%a3"],
     .braces [.ident "%b0", .ident "%b1"],
     .braces [.ident "%c0", .ident "%c1", .ident "%c2", .ident "%c3"]]

abbrev IForm := PTX.Instructions.Form

/-- The kernel with this body after the prologue, on a block of 32 threads whose launch
lists `bounds` about the device, after the schedule `ids` with the oracle `answers`. -/
def after (body : List Stmt) (ids : List Nat) (bounds : List (String × Rat) := [])
    (answers : List Nat := []) : Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨32, 1, 1⟩, accuracy := bounds,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [List.replicate 32 []] }).map (m, ·)).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m (ids.map fun t => ⟨0, t⟩) ⟨M, answers⟩

/-- Every thread has taken its first `k` steps. -/
def each (k : Nat) : List Nat := (List.range 32).flatMap (List.replicate k)

/-- Register `k` (`.b32`) of every thread. -/
def column (k : Nat) (s : Exec) : List (Option Nat) :=
  (List.range 32).map fun t =>
    (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨k, ⟨b32, 1⟩⟩).map BitVec.toNat

/-- The registers `k` to `k + 3` of every thread: the four elements of a fragment. -/
def fragment (k : Nat) (s : Exec) : List (List (Option Nat)) :=
  (List.range 4).map fun i => column (k + i) s

/-- What an RTX 5090 gave for the kernel (`model-f16` of `scripts/probes/mma.py`): element
0 of every lane, then elements 1, 2 and 3. -/
def gpu : List (List Nat) :=
  [[1107297792, 1107297792, 1107297792, 1107297792, 1107301889, 1107301889, 1107301889, 1107301889, 1107305986, 1107305986, 1107305986, 1107305986, 1107310083, 1107310083, 1107310083, 1107310083, 1107314180, 1107314180, 1107314180, 1107314180, 1107318277, 1107318277, 1107318277, 1107318277, 1107322374, 1107322374, 1107322374, 1107322374, 1107326471, 1107326471, 1107326471, 1107326471],
   [3265002752, 3265002753, 3265002754, 3265002755, 3265000708, 3265000709, 3265000710, 3265000711, 3264998664, 3264998665, 3264998666, 3264998667, 3264996620, 3264996621, 3264996622, 3264996623, 3264994576, 3264994577, 3264994578, 3264994579, 3264992532, 3264992533, 3264992534, 3264992535, 3264990488, 3264990489, 3264990490, 3264990491, 3264988444, 3264988445, 3264988446, 3264988447],
   [3255018909, 3255031209, 3255043509, 3255055809, 3255020963, 3255033295, 3255045627, 3255057959, 3255023017, 3255035381, 3255047745, 3255060109, 3255025071, 3255037467, 3255049863, 3255062259, 3255027125, 3255039553, 3255051981, 3255064409, 3255029179, 3255041639, 3255054099, 3255066559, 3255031233, 3255043725, 3255056217, 3255068709, 3255033287, 3255045811, 3255058335, 3255070859],
   [1232347631, 1232347631, 1232347632, 1232347632, 1232347635, 1232347635, 1232347635, 1232347636, 1232347639, 1232347639, 1232347639, 1232347639, 1232347643, 1232347643, 1232347643, 1232347643, 1232347647, 1232347647, 1232347647, 1232347647, 1232347650, 1232347651, 1232347651, 1232347651, 1232347654, 1232347654, 1232347655, 1232347655, 1232347658, 1232347658, 1232347659, 1232347659]]

/-- The same as the oracle gives them: the four elements of lane 0, then those of lane 1,
and so on. -/
def answers : List Nat :=
  (List.range 32).flatMap fun lane => (List.range 4).map fun i => (gpu.getD i []).getD lane 0

/-- The bound the device is taken to keep for this form, as a launch lists it. -/
def bound : Rat := 1 / 2 ^ 21

/-- What lane `l` brings, in a state: its ten registers of A, B and C. -/
def brought (s : Exec) (l : Nat) : Option (List Nat) :=
  if l < 32 then some ((List.range 10).map fun k => ((column (1 + k) s).getD l none).getD 0)
  else none

/-- Whether every element of `d` is a result the bound `β` allows in the state before the
instruction. -/
def allAllowed (β : Option Rat) (d : List (List Nat)) (s : Exec) : Bool :=
  (List.range 32).all fun lane => (List.range 4).all fun i =>
    allowed β (terms? lane ((brought s lane).getD []) (brought s) i) ((d.getD i []).getD lane 0)

-- With the device's results as the answers of the oracle, one step of the warp writes
-- them to `%d0` to `%d3` of every lane and uses up exactly those 128 answers.
example : (after [mma] (each 11 ++ [0]) [(contract, bound)] (answers ++ [7])).bind
    (fun r => r.toOption.map fun s => (fragment 11 s == gpu.map (·.map some), s.oracle))
    = some (true, [7]) := by decide +kernel
-- Every one of them is a result the bound `2^-21` allows, for the registers the model
-- computes. With `2^-26` listed some are not: the bound says something.
example : (after [mma] (each 11)).bind
    (fun r => r.toOption.map fun s => (allAllowed (some bound) gpu s, allAllowed (some (1 / 2 ^ 26)) gpu s,
      allAllowed none gpu s))
    = some (true, false, true) := by decide +kernel
-- A result that is 1 off in the fourth hex digit is not allowed.
example : (after [mma] (each 11)).bind
    (fun r => r.toOption.map fun s =>
      allAllowed (some bound) (gpu.map fun row => row.map (· + 0x10000)) s)
    = some false := by decide +kernel
-- A destination twice is undefined behaviour (6.4.3).
example : (after [mma "%d1"] (each 11 ++ [0]) [] answers).bind
    (fun r => match r with | .error e => some e | .ok _ => none)
    = some (.failed (.undefined (.violated
        "a vector destination with the same register twice"))) := by decide +kernel

end PTX.Tests.Instructions.MmaFloat
