module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mma.sync`, and for the step of an aligned warp

What the decoder of `PTXLean/Instructions/Mma.lean` says, with one example for each probe
on `mma` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and kernels on a warp in which
the 32 threads take the step together (`Step.alignedAt`), with what an RTX 5090 computed
for the same kernels and what it did when not all of the warp took part
(`scripts/probes/mma.py`).
-/

namespace PTX.Tests.Instructions.Mma

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- mma-s8
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-u8
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "u8", "u8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-s8-u8
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "u8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-u8-s8
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "u8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-satfinite
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "satfinite", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-satfinite-last
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32", "satfinite"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-satfinite-first
example : verdict (ins "mma" ["satfinite", "sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-satfinite-twice: STRICTER: the syntax of the spec has `.satfinite` once (9.7.16.5.14)
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "satfinite", "satfinite", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-sync-twice: STRICTER: the syntax of the spec has `.sync` once
example : verdict (ins "mma" ["sync", "sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-sat
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "sat", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-rounding
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "rn", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-unknown-modifier
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "wide", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-in-place
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-guard
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]] (gd "%p"))
    = .accepted := by decide +kernel
-- mma-d-b32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-c-b32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"]])
    = .accepted := by decide +kernel
-- mma-d-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-c-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%r", .ident "%r", .ident "%r", .ident "%r"]])
    = .accepted := by decide +kernel
-- mma-d-f32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-c-f32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mma-d-u64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-c-u64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%d", .ident "%d", .ident "%d", .ident "%d"]])
    = .invalid := by decide +kernel
-- mma-d-u16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-c-u16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%h", .ident "%h", .ident "%h", .ident "%h"]])
    = .invalid := by decide +kernel
-- mma-d-float-among
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%br", .ident "%r", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-c-float-among
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%br", .ident "%r", .ident "%f"]])
    = .invalid := by decide +kernel
-- mma-d-mixed-integers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%r", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-c-mixed-integers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%r", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-d-three
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-d-bucket: PART: the bit bucket as a destination
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.bucket, .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-d-component: PART: a write to a component was not compared with the device for this instruction
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%vb" (some 0), .ident "%vb" (some 1), .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-d-constant
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.imm (.int 1), .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-d-vector: PART: a whole vector register in place of a list of registers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.atom (.ident "%v"), .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-d-plain
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.atom (.ident "%s"), .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%r", .ident "%r"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-a-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%s", .ident "%s"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-a-f32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%f", .ident "%f"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-a-b64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%bd", .ident "%bd"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-u16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%h", .ident "%h"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-packed
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%hx", .ident "%hx"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-a-pred: STRICTER: the spec has `.b32` registers for the elements; a predicate register has one bit
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%p", .ident "%p"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-mixed
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%f"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-a-constant
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.imm (.int 1), .imm (.int 2)], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-component
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%vb" (some 0), .ident "%vb" (some 1)], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-a-one
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-three
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-a-vector: PART: a whole vector register in place of a list of registers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .atom (.ident "%vb"), .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-a-bucket
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.bucket, .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-b-plain
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .atom (.ident "%br"), .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-b-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%r"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-b-f32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-b-constant
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.imm (.int 1)], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-b-plain-constant
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .atom (.imm (.int 1)), .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-b-two
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-b-b64
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%bd"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-b-component
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%vb" (some 1)], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-c-constants
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.imm (.int 0), .imm (.int 0), .imm (.int 0), .imm (.int 0)]])
    = .accepted := by decide +kernel
-- mma-c-constant-among
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .imm (.int 0), .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-c-constant-negative
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.imm (.un .neg (.int 1)), .imm (.int 0), .imm (.int 0), .imm (.int 0)]])
    = .accepted := by decide +kernel
-- mma-c-constant-wide
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.imm (.int 4294967296), .imm (.int 0), .imm (.int 0), .imm (.int 0)]])
    = .accepted := by decide +kernel
-- mma-c-constant-float
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.imm (.float 1.0), .imm (.int 0), .imm (.int 0), .imm (.int 0)]])
    = .invalid := by decide +kernel
-- mma-c-three
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-c-vector: PART: a whole vector register in place of a list of registers
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .atom (.ident "%v")])
    = .undefined := by decide +kernel
-- mma-c-component
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%v" (some 0), .ident "%v" (some 1), .ident "%v" (some 2), .ident "%v" (some 3)]])
    = .accepted := by decide +kernel
-- mma-three-operands
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"]])
    = .invalid := by decide +kernel
-- mma-five-operands
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-no-sync
example : verdict (ins "mma" ["aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-no-aligned
example : verdict (ins "mma" ["sync", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-col-row
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "col", "row", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-row-row
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "row", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-no-layout
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-one-layout
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-layout-apart
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "col", "s32", "s8", "s8", "s32", "row"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-no-shape
example : verdict (ins "mma" ["sync", "aligned", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-two-shapes
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-order-aligned-first
example : verdict (ins "mma" ["aligned", "sync", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-order-shape-last
example : verdict (ins "mma" ["sync", "aligned", "row", "col", "s32", "s8", "s8", "s32", "m16n8k16"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-order-types-first
example : verdict (ins "mma" ["s32", "s8", "s8", "s32", "sync", "aligned", "m16n8k16", "row", "col"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .accepted := by decide +kernel
-- mma-types-u32-s8-s8-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "u32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s32-s8-s8-u32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "u32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s32-s16-s8-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s16", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s32-s8-s8
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s8-s8-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s32-s8-s8-s32-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-b32-s8-s8-b32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "b32", "s8", "s8", "b32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s8-s32-s32-s8
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s8", "s32", "s32", "s8"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-types-s32-s32-s8-s32
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s32", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- mma-satfinite-float
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "satfinite", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel
-- mma-m8n8k16: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m8n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s"], .braces [.ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-m16n8k32: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k32", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-u4: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k32", "row", "col", "s32", "u4", "u4", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-f16
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .accepted := by decide +kernel
-- mma-f16-f16: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f16", "f16", "f16", "f16"] [.braces [.ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"]])
    = .undefined := by decide +kernel
-- mma-bf16: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "bf16", "bf16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mma-f16-m16n8k8: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k8", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mma-tf32: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k8", "row", "col", "f32", "tf32", "tf32", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br", .ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mma-f64: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m8n8k4", "row", "col", "f64", "f64", "f64", "f64"] [.braces [.ident "%fd", .ident "%fd"], .braces [.ident "%fd"], .braces [.ident "%fd"], .braces [.ident "%fd", .ident "%fd"]])
    = .undefined := by decide +kernel
-- mma-f64-rz: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m8n8k4", "row", "col", "rz", "f64", "f64", "f64", "f64"] [.braces [.ident "%fd", .ident "%fd"], .braces [.ident "%fd"], .braces [.ident "%fd"], .braces [.ident "%fd", .ident "%fd"]])
    = .undefined := by decide +kernel
-- mma-b1: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k128", "row", "col", "s32", "b1", "b1", "s32", "xor", "popc"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-e4m3: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "e4m3", "e4m3", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .undefined := by decide +kernel
-- mma-sp: PART: another shape or type of `mma`, not defined yet
example : verdict (ins "mma" ["sp", "sync", "aligned", "m16n8k32", "row", "col", "s32", "u8", "u8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .atom (.ident "%r"), .atom (.imm (.int 1))])
    = .undefined := by decide +kernel
-- mma-m16n8k16-wrong-count: COARSE: a form of another shape is not looked at further; this one has the operands of `.m16n8k16`
example : verdict (ins "mma" ["sync", "aligned", "m8n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]])
    = .undefined := by decide +kernel
-- mma-f16-wrong-count
example : verdict (ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] [.braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%f", .ident "%f", .ident "%f", .ident "%f"]])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

"`.u8`/`.s8` integer type `mma` operation with `.m16n8k16` and `.m16n8k32` shapes
introduced in PTX ISA version 7.0", and they require "`sm_80` or higher". -/

def tableMma : FeatureTable := fun f =>
  if f == PTX.Instructions.Mma.feature then some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else table f

def mmaOn (version : Version) (sm : Nat) : Bool :=
  (check tableMma PTX.Instructions.decoder
    (modOf [kernel [reg b32 "%x",
      ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"]
        [.braces (List.replicate 4 (.ident "%x")), .braces (List.replicate 2 (.ident "%x")),
         .braces [.ident "%x"], .braces (List.replicate 4 (.ident "%x"))], ret]] version sm)).toOption.isSome

-- mma-target-75: TARGET: `sm_80` or higher
example : (mmaOn ⟨7, 0⟩ 75, mmaOn ⟨9, 2⟩ 75) = (false, false) := by decide +kernel
-- mma-target-80
example : (mmaOn ⟨7, 0⟩ 80, mmaOn ⟨9, 2⟩ 120) = (true, true) := by decide +kernel

/-! ### Kernels

The registers are `%t`, `%a0`, `%a1`, `%b`, `%c0` to `%c3` and `%d0` to `%d3` (`.u32`, in
this order, so that `%c0` is register 4 and `%d0` register 8) and `%p` and `%even`
(`.pred`). Every thread begins with nine instructions that compute its fragments from
its number:

```
0   mov.u32 %t, %tid.x
1   add.u32 %a0, %t, 0x7f80fe03
2   add.u32 %a1, %a0, %a0
3   add.u32 %b, %t, 0x05fb8102
4   add.u32 %b, %b, %a1
5   add.u32 %c0, %t, 100
6   add.u32 %c1, %c0, %c0
7   add.u32 %c2, %t, 0x7ffffff0
8   add.u32 %c3, %t, 0xfffffffb
```

A kernel with a guard or a branch sets a predicate first: `%even` for lane 0 alone
(`lane0`), or `%p` for every lane (`all`).

A schedule is given as the threads that step, by their number. -/

def launch (threads : Nat) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def regs : List Stmt :=
  ["%t", "%a0", "%a1", "%b", "%c0", "%c1", "%c2", "%c3", "%d0", "%d1", "%d2", "%d3"].map (reg u32) ++
    [reg pred "%p", reg pred "%even"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0],
   ins "add" ["u32"] [r "%a0", r "%t", n 0x7f80fe03], ins "add" ["u32"] [r "%a1", r "%a0", r "%a0"],
   ins "add" ["u32"] [r "%b", r "%t", n 0x05fb8102], ins "add" ["u32"] [r "%b", r "%b", r "%a1"],
   ins "add" ["u32"] [r "%c0", r "%t", n 100], ins "add" ["u32"] [r "%c1", r "%c0", r "%c0"],
   ins "add" ["u32"] [r "%c2", r "%t", n 0x7ffffff0], ins "add" ["u32"] [r "%c3", r "%t", n 0xfffffffb]]

/-- `@%even mov.u32 %t, 1`: after `lane0`, for lane 0 alone. -/
def lane0' : Stmt := ins "mov" ["u32"] [r "%t", n 1] (gd "%even")

/-- `setp.eq.u32 %even, %t, 0`: true for lane 0 alone. -/
def lane0 : Stmt := ins "setp" ["eq", "u32"] [r "%even", r "%t", n 0]
/-- `setp.ne.u32 %p, %t, 99`: true for every lane. -/
def all : Stmt := ins "setp" ["ne", "u32"] [r "%p", r "%t", n 99]

abbrev IForm := PTX.Instructions.Form

/-- The kernel with this body after the prologue, on a block of `threads` threads, after
the schedule `ids`. -/
def after (threads : Nat) (body : List Stmt) (ids : List Nat) :
    Option (LModule IForm × Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m (launch threads)
      { shared := [[]], frames := [List.replicate threads []] }).map (m, ·)).map fun (m, M) =>
    (m, Run.exec PTX.Instructions.semantics m (ids.map fun t => ⟨0, t⟩) ⟨M, []⟩)

/-- Every thread has taken its first `k` steps. -/
def each (threads k : Nat) : List Nat := (List.range threads).flatMap (List.replicate k)

/-- Register `k` (`.u32`) of every thread. -/
def column (k threads : Nat) (s : Exec) : List (Option Nat) :=
  (List.range threads).map fun t =>
    (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

/-- The registers `k` to `k + 3` of every thread: the four elements of a fragment. -/
def fragment (k : Nat) (s : Exec) : List (List (Option Nat)) :=
  (List.range 4).map fun i => column (k + i) 32 s

def see {β : Type} (threads : Nat) (body : List Stmt) (ids : List Nat) (g : Exec → β) : Option β :=
  (after threads body ids).bind fun (_, r) => r.toOption.map g

/-- Why the run stopped, if it did. -/
def stop (threads : Nat) (body : List Stmt) (ids : List Nat) : Option Stop :=
  (after threads body ids).bind fun (_, r) =>
    match r with
    | .error e => some e
    | .ok _    => none

/-- Whether each of the threads `ts` can step, and how many threads its step advances,
after a schedule. -/
def can (threads : Nat) (body : List Stmt) (ids : List Nat) (ts : List Nat) :
    Option (List (Bool × Nat)) :=
  (after threads body ids).bind fun (m, r) =>
    r.toOption.map fun s => ts.map fun t =>
      (Step.ready PTX.Instructions.semantics m ⟨0, t⟩ s,
       (Step.movers PTX.Instructions.semantics m ⟨0, t⟩ s).length)

/-- Where every thread is: the position in the kernel, or nothing if it has exited. -/
def pcs (threads : Nat) (s : Exec) : List (Option Nat) :=
  (List.range threads).map fun t => ((s.machine.thread? ⟨0, t⟩).bind (·.top?)).map (·.pc)

/-- The names are written out: the kernel of Lean does not compute with strings. -/
def fragD : Operand := .braces [.ident "%d0", .ident "%d1", .ident "%d2", .ident "%d3"]
def fragC : Operand := .braces [.ident "%c0", .ident "%c1", .ident "%c2", .ident "%c3"]

/-- `mma.sync.aligned.m16n8k16.row.col{.satfinite}.s32.atype.btype.s32 d, {%a0, %a1}, {%b},
{%c0, ..., %c3}`, with the destinations `%d0` to `%d3`, or the accumulators themselves. -/
def mma (types : List String) (sat : Bool := false) (inPlace : Bool := false)
    (g : Option Guard := none) : Stmt :=
  ins "mma" (["sync", "aligned", "m16n8k16", "row", "col"] ++ (if sat then ["satfinite"] else []) ++
      ["s32"] ++ types ++ ["s32"])
    [if inPlace then fragC else fragD, .braces [.ident "%a0", .ident "%a1"], .braces [.ident "%b"],
     fragC] g

/-- What an RTX 5090 gave for the kernels `model-*` of `scripts/probes/mma.py`: element 0
of every lane, then elements 1, 2 and 3. -/
def gpuS8S8 : List (List Nat) :=
 [[2908, 3341, 3774, 4207, 3112, 3929, 4746, 5563, 3316, 4517, 5718, 6919, 3520, 5105, 6690, 8275, 3724, 5693, 7662, 9631, 3928, 6281, 8634, 10987, 4132, 6869, 9606, 12343, 4336, 7457, 10578, 13699],
 [3224, 3658, 4092, 4526, 3624, 4442, 5260, 6078, 4024, 5226, 6428, 7630, 4424, 6010, 7596, 9182, 4824, 6794, 8764, 10734, 5224, 7578, 9932, 12286, 5624, 8362, 11100, 13838, 6024, 9146, 12268, 15390],
 [2147482084, 2147482949, 2147483814, 2147484679, 2147482488, 2147484121, 2147485754, 2147487387, 2147482892, 2147485293, 2147487694, 2147490095, 2147483296, 2147486465, 2147489634, 2147492803, 2147483700, 2147487637, 2147491574, 2147495511, 2147484104, 2147488809, 2147493514, 2147498219, 2147484508, 2147489981, 2147495454, 2147500927, 2147484912, 2147491153, 2147497394, 2147503635],
 [4294966175, 4294967040, 609, 1474, 4294966963, 1300, 2933, 4566, 455, 2856, 5257, 7658, 1243, 4412, 7581, 10750, 2031, 5968, 9905, 13842, 2819, 7524, 12229, 16934, 3607, 9080, 14553, 20026, 4395, 10636, 16877, 23118]]

def gpuU8S8Sat : List (List Nat) :=
 [[127836, 128269, 128702, 129135, 128040, 128857, 129674, 130491, 128244, 129445, 130646, 131847, 128448, 130033, 131618, 133203, 128652, 130621, 132590, 134559, 128856, 131209, 133562, 135915, 129060, 131797, 134534, 137271, 129264, 132385, 135506, 138627],
 [128152, 128586, 129020, 129454, 128552, 129370, 130188, 131006, 128952, 130154, 131356, 132558, 129352, 130938, 132524, 134110, 129752, 131722, 133692, 135662, 130152, 132506, 134860, 137214, 130552, 133290, 136028, 138766, 130952, 134074, 137196, 140318],
 [2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147483647, 2147615796, 2147619733, 2147623670, 2147627607, 2147616200, 2147620905, 2147625610, 2147630315, 2147616604, 2147622077, 2147627550, 2147633023, 2147617008, 2147623249, 2147629490, 2147635731],
 [130975, 131840, 132705, 133570, 131763, 133396, 135029, 136662, 132551, 134952, 137353, 139754, 133339, 136508, 139677, 142846, 134127, 138064, 142001, 145938, 134915, 139620, 144325, 149030, 135703, 141176, 146649, 152122, 136491, 142732, 148973, 155214]]

def gpuS8U8InPlace : List (List Nat) :=
 [[4294839132, 4294839565, 4294839998, 4294840431, 4294839336, 4294840153, 4294840970, 4294841787, 4294839540, 4294840741, 4294841942, 4294843143, 4294839744, 4294841329, 4294842914, 4294844499, 4294839948, 4294841917, 4294843886, 4294845855, 4294840152, 4294842505, 4294844858, 4294847211, 4294840356, 4294843093, 4294845830, 4294848567, 4294840560, 4294843681, 4294846802, 4294849923],
 [4294839448, 4294839882, 4294840316, 4294840750, 4294839848, 4294840666, 4294841484, 4294842302, 4294840248, 4294841450, 4294842652, 4294843854, 4294840648, 4294842234, 4294843820, 4294845406, 4294841048, 4294843018, 4294844988, 4294846958, 4294841448, 4294843802, 4294846156, 4294848510, 4294841848, 4294844586, 4294847324, 4294850062, 4294842248, 4294845370, 4294848492, 4294851614],
 [2147483108, 2147483973, 2147484838, 2147485703, 2147483512, 2147485145, 2147486778, 2147488411, 2147483916, 2147486317, 2147488718, 2147491119, 2147484320, 2147487489, 2147490658, 2147493827, 2147484724, 2147488661, 2147492598, 2147496535, 2147485128, 2147489833, 2147494538, 2147499243, 2147485532, 2147491005, 2147496478, 2147501951, 2147485936, 2147492177, 2147498418, 2147504659],
 [4294967199, 768, 1633, 2498, 691, 2324, 3957, 5590, 1479, 3880, 6281, 8682, 2267, 5436, 8605, 11774, 3055, 6992, 10929, 14866, 3843, 8548, 13253, 17958, 4631, 10104, 15577, 21050, 5419, 11660, 17901, 24142]]

def gpuU8U8 : List (List Nat) :=
 [[258908, 259341, 259774, 260207, 259112, 259929, 260746, 261563, 259316, 260517, 261718, 262919, 259520, 261105, 262690, 264275, 259724, 261693, 263662, 265631, 259928, 262281, 264634, 266987, 260132, 262869, 265606, 268343, 260336, 263457, 266578, 269699],
 [259224, 259658, 260092, 260526, 259624, 260442, 261260, 262078, 260024, 261226, 262428, 263630, 260424, 262010, 263596, 265182, 260824, 262794, 264764, 266734, 261224, 263578, 265932, 268286, 261624, 264362, 267100, 269838, 262024, 265146, 268268, 271390],
 [2147615204, 2147616069, 2147616934, 2147617799, 2147615608, 2147617241, 2147618874, 2147620507, 2147616012, 2147618413, 2147620814, 2147623215, 2147616416, 2147619585, 2147622754, 2147625923, 2147616820, 2147620757, 2147624694, 2147628631, 2147617224, 2147621929, 2147626634, 2147631339, 2147617628, 2147623101, 2147628574, 2147634047, 2147618032, 2147624273, 2147630514, 2147636755],
 [131999, 132864, 133729, 134594, 132787, 134420, 136053, 137686, 133575, 135976, 138377, 140778, 134363, 137532, 140701, 143870, 135151, 139088, 143025, 146962, 135939, 140644, 145349, 150054, 136727, 142200, 147673, 153146, 137515, 143756, 149997, 156238]]

def somes (t : List (List Nat)) : List (List (Option Nat)) := t.map (·.map some)

/-! #### What a warp computes

Each kernel is the prologue and one `mma.sync`. One step, named by any thread, advances
all 32, and the four elements of D of every lane are those of the device. -/

-- `model-s8-s8`. Every thread is then at the instruction after; and whichever of them the
-- schedule names, here 0 or 17, the state afterwards is the same.
example : see 32 [mma ["s8", "s8"]] (each 32 9 ++ [0])
    (fun s => (fragment 8 s == somes gpuS8S8, pcs 32 s,
      some s == see 32 [mma ["s8", "s8"]] (each 32 9 ++ [17]) id))
    = some (true, List.replicate 32 (some 10), true) := by decide +kernel
-- `model-u8-s8-satfinite`: the sums that leave the range of `.s32` are limited
example : see 32 [mma ["u8", "s8"] true] (each 32 9 ++ [5])
    (fun s => fragment 8 s == somes gpuU8S8Sat) = some true := by decide +kernel
-- `model-s8-u8-in-place`: the accumulators are the destinations (registers 4 to 7)
example : see 32 [mma ["s8", "u8"] false true] (each 32 9 ++ [31])
    (fun s => fragment 4 s == somes gpuS8U8InPlace) = some true := by decide +kernel
-- `model-u8-u8`
example : see 32 [mma ["u8", "u8"]] (each 32 9 ++ [0]) (fun s => fragment 8 s == somes gpuU8U8)
    = some true := by decide +kernel
-- Every thread can name the step, and it advances all 32.
example : can 32 [mma ["s8", "s8"]] (each 32 9) [0, 17] = some [(true, 32), (true, 32)] := by
  decide +kernel

/-! #### Who takes part -/

-- `late`: while thread 31 is one instruction behind, no other can step; it can, alone.
example : can 32 [mma ["s8", "s8"]] (each 31 9 ++ List.replicate 8 31) [0, 31]
    = some [(false, 1), (true, 1)] := by decide +kernel

/-- Lane 0 is at one `mma.sync` and the other lanes are at another with the same text. -/
def twoSites : List Stmt :=
  [lane0, ins "bra" [] [r "other"] (gd "%even" true), mma ["s8", "s8"], ins "bra" [] [r "done"],
   L "other", mma ["s8", "s8"], L "done"]

-- `two-sites`: **two instructions of the same text do not meet.** Lane 0 is at
-- instruction 11 and the others are at 13. They do not execute the same instruction: the
-- behaviour is undefined, whoever steps. On the device the kernel does not end.
example : see 32 twoSites (each 32 11) (pcs 32)
    = some (some 11 :: List.replicate 31 (some 13)) := by decide +kernel
example : (stop 32 twoSites (each 32 11 ++ [0]), stop 32 twoSites (each 32 11 ++ [1]))
    = (some (.failed (.undefined (.violated
        "threads of a warp that execute different aligned collective instructions"))),
       some (.failed (.undefined (.violated
        "threads of a warp that execute different aligned collective instructions")))) := by
  decide +kernel

/-- As `twoSites`, with `.s8` elements at one and `.u8` at the other. -/
def twoTypes : List Stmt :=
  [lane0, ins "bra" [] [r "other"] (gd "%even" true), mma ["s8", "s8"], ins "bra" [] [r "done"],
   L "other", mma ["u8", "u8"], L "done"]

-- "The behavior of `mma` instruction is undefined if all threads in the same warp do not
-- use the same qualifiers". (Found in a review: these threads waited for ever.)
example : stop 32 twoTypes (each 32 11 ++ [5])
    = some (.failed (.undefined (.violated
        "threads of a warp that execute different aligned collective instructions"))) := by
  decide +kernel

-- `partial`: a warp of 16 threads. The model has no meaning for it.
example : stop 16 [mma ["s8", "s8"]] (each 16 9 ++ [0])
    = some (.failed (.unsupported
        "an aligned collective instruction in a warp of fewer than 32 threads")) := by
  decide +kernel

/-- Lane 0 branches past the instruction and returns. -/
def oneLeaves : List Stmt :=
  [lane0, ins "bra" [] [r "out"] (gd "%even"), mma ["s8", "s8"], L "out"]

-- `exited`: while lane 0 has not returned the others wait; once it has, the behaviour is
-- undefined.
example : can 32 oneLeaves (each 32 11) [1] = some [(false, 1)] := by decide +kernel
example : stop 32 oneLeaves (each 32 11 ++ [0, 1])
    = some (.failed (.undefined (.violated
        "an aligned collective instruction in a warp of which a thread has exited"))) := by
  decide +kernel

/-! #### Under a guard

A thread whose guard fails does not execute the instruction and goes on alone. The
behaviour is undefined where a thread whose guard fails and one whose guard holds are at
the instruction on the same visit: having passed it equally often before
(`Step.position?`). In a loop that tells one round from the next (`rounds`). -/

-- `guard-true`: it holds for every lane.
example : see 32 [all, mma ["s8", "s8"] false false (gd "%p")] (each 32 10 ++ [3])
    (fun s => fragment 8 s == somes gpuS8S8) = some true := by decide +kernel
-- `guard-false`: the guard fails for every lane. Each skips the instruction by a step of
-- its own, also while another is behind, and nothing is written.
example : see 32 [all, mma ["s8", "s8"] false false (gd "%p" true)] (each 32 11)
    (fun s => (column 8 32 s == List.replicate 32 none, pcs 32 s))
    = some (true, List.replicate 32 (some 11)) := by decide +kernel
example : can 32 [all, mma ["s8", "s8"] false false (gd "%p" true)]
    (each 31 10 ++ List.replicate 9 31) [0] = some [(true, 1)] := by decide +kernel
-- `guard-mixed`: the guard holds for lane 0 alone, and all are at the instruction.
-- Undefined, whether the step is named by a thread whose guard holds or by one whose
-- guard fails.
example : (stop 32 [lane0, mma ["s8", "s8"] false false (gd "%even")] (each 32 10 ++ [0]),
    stop 32 [lane0, mma ["s8", "s8"] false false (gd "%even")] (each 32 10 ++ [1]))
    = (some (.failed (.undefined (.violated
        "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically"))),
       some (.failed (.undefined (.violated
        "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically")))) := by
  decide +kernel
-- The same kernel when the lanes whose guard fails have gone past the instruction before
-- lane 0 comes to it: they passed it on the visit on which lane 0 executes it, so the step
-- of lane 0 is undefined, as it is when they are still there. (Before visits were told
-- apart, lane 0 waited until they had returned.)
example : (can 32 [lane0, mma ["s8", "s8"] false false (gd "%even")]
      ((List.range' 1 31).flatMap (List.replicate 11) ++ List.replicate 10 0) [0],
    stop 32 [lane0, mma ["s8", "s8"] false false (gd "%even")]
      ((List.range' 1 31).flatMap (List.replicate 11) ++ List.replicate 10 0 ++ [0]))
    = (some [(true, 1)], some (.failed (.undefined (.violated
        "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically")))) := by
  decide +kernel

/-- Two rounds of a loop, counted in `%t`: the guard of the `mma.sync` fails for every
lane in the first round and holds for every lane in the second.

```
9   mov.u32 %t, 0
10  setp.ne.u32 %p, %t, 0            (loop)
11  @%p mma.sync ...
12  add.u32 %t, %t, 1
13  setp.lt.u32 %even, %t, 2
14  @%even bra loop
```
-/
def rounds : List Stmt :=
  [ins "mov" ["u32"] [r "%t", n 0], L "loop",
   ins "setp" ["ne", "u32"] [r "%p", r "%t", n 0],
   mma ["s8", "s8"] false false (gd "%p"),
   ins "add" ["u32"] [r "%t", r "%t", n 1],
   ins "setp" ["lt", "u32"] [r "%even", r "%t", n 2],
   ins "bra" [] [r "loop"] (gd "%even")]

/-- How often every thread has passed the instruction at position 11 without executing
it. -/
def passed (threads : Nat) (s : Exec) : List Nat :=
  (List.range threads).map fun t => Step.passes s.machine ⟨0, t⟩ (0, 11)

-- `rounds`: **the rounds of a loop are told apart.** (Found in a review: the condition is
-- evaluated identically, yet the kernel was undefined under this schedule.) All come to
-- the instruction in the first round; lane 0 passes it and comes to it again, in its
-- second round, with a guard that holds, beside 31 lanes in their first with a guard that
-- fails. They are on different visits and are not compared: lane 0 waits, and lane 1 can
-- pass.
example : (see 32 rounds (each 32 11 ++ List.replicate 5 0) (fun s => (pcs 32 s, passed 32 s)),
    can 32 rounds (each 32 11 ++ List.replicate 5 0) [0, 1],
    stop 32 rounds (each 32 11 ++ List.replicate 5 0 ++ [1]))
    = (some (List.replicate 32 (some 11), 1 :: List.replicate 31 0),
       some [(false, 1), (true, 1)], none) := by decide +kernel
-- When the others have come round too, the warp executes it, named by any lane: every
-- lane holds what the device gave for the instruction alone, and is one further.
example : see 32 rounds
      (each 32 11 ++ List.replicate 5 0 ++ (List.range' 1 31).flatMap (List.replicate 5) ++ [7])
      (fun s => (fragment 8 s == somes gpuS8S8, pcs 32 s, passed 32 s))
    = some (true, List.replicate 32 (some 12), List.replicate 32 1) := by decide +kernel
-- And so it is when they go round together.
example : see 32 rounds (each 32 11 ++ each 32 1 ++ each 32 4 ++ [0])
      (fun s => (fragment 8 s == somes gpuS8S8, pcs 32 s))
    = some (true, List.replicate 32 (some 12)) := by decide +kernel

/-- As `rounds`, but lane 0 begins the count at 1: its guard holds in its first round,
which is its last. The `mma.sync` is at position 13. -/
def roundsApart : List Stmt :=
  [lane0, ins "mov" ["u32"] [r "%t", n 0], lane0', L "loop",
   ins "setp" ["ne", "u32"] [r "%p", r "%t", n 0],
   mma ["s8", "s8"] false false (gd "%p"),
   ins "add" ["u32"] [r "%t", r "%t", n 1],
   ins "setp" ["lt", "u32"] [r "%even", r "%t", n 2],
   ins "bra" [] [r "loop"] (gd "%even")]

-- The condition is not evaluated identically: on its first visit the guard of lane 0
-- holds and that of the others fails. Undefined when a lane whose guard fails steps
-- beside lane 0, and when lane 0 steps after such a lane has passed the instruction and
-- come to it again with a guard that holds, which before could meet lane 0 there.
example : (stop 32 roundsApart (each 32 13 ++ [1]),
    see 32 roundsApart
      ((List.range' 1 31).flatMap (List.replicate 18) ++ List.replicate 13 0) (pcs 32),
    stop 32 roundsApart
      ((List.range' 1 31).flatMap (List.replicate 18) ++ List.replicate 13 0 ++ [0]))
    = (some (.failed (.undefined (.violated
        "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically"))),
       some (List.replicate 32 (some 13)),
       some (.failed (.undefined (.violated
        "an aligned collective instruction under a condition that the threads of the warp do not evaluate identically")))) := by
  decide +kernel

/-- Lane 0 branches around an `mma.sync` whose guard fails for every lane; then the warp
exchanges `%a0` with `shfl.sync`. -/
def skippedThenShuffle : List Stmt :=
  [lane0, all, ins "bra" [] [r "around"] (gd "%even"),
   mma ["s8", "s8"] false false (gd "%p" true), L "around",
   ins "shfl" ["sync", "bfly", "b32"] [r "%d0", r "%a0", n 1, n 31, n 0xffffffff]]

-- `skip-then-shfl`: the lanes at the `mma.sync` skip it, one by one, and the exchange is
-- done: every lane has the `%a0` of its neighbour. (Found in a review: a warp whose
-- guards all failed waited at the instruction for lane 0, which waited at the
-- `shfl.sync` for the warp.)
example : see 32 skippedThenShuffle (each 32 12 ++ List.range' 1 31 ++ [0]) (column 8 32)
    = some ((List.range 32).map fun i => some (((i ^^^ 1) + 0x7f80fe03) % 2 ^ 32)) := by
  decide +kernel

/-! #### A destination twice -/

-- "When specified as destination operand, all elements in vector expression must be
-- unique, otherwise behavior is undefined" (6.4.3). (Found in a review: the second
-- element overwrote the first, and the law said so.)
example : stop 32
    [ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"]
      [.braces [.ident "%d0", .ident "%d0", .ident "%d2", .ident "%d3"],
       .braces [.ident "%a0", .ident "%a1"], .braces [.ident "%b"], fragC]]
    (each 32 9 ++ [0])
    = some (.failed (.undefined (.violated
        "a vector destination with the same register twice"))) := by decide +kernel

end PTX.Tests.Instructions.Mma
