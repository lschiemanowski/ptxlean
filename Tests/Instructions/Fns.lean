module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `fns` (9.7.1.18)

What the decoder of `PTXLean/Instructions/Fns.lean` says, with one example for each probe on
`fns` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the form computes, at the
cases the text of the section names and at the edges of `base` and `offset`; when the
instruction is there; and a kernel, stepped.

What the device gives, for ten masks, every `base` from 0 to 31 and every `offset` from -33
to 33 and more, is in `Tests/Instructions/FnsVectors.lean`, which
`scripts/probes/fns-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Fns

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- A `.v4 .s32` register `%vs`, which the kernel of the probes does not have; the probes
that name it declare it too (`EXTRA`). -/
def vs : Stmt := .decl { decl .reg s32 "%vs" with type := .data ⟨s32, 4⟩ }

/-! ### The type: `fns.b32`, one modifier -/

-- fns-b32
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-example-1: the four examples of the section, `d = 3`, `3`, `3`, `1` (`scripts/probes/fns.py` runs them on the device as written)
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, n 3, n 1])
    = .accepted := by decide +kernel
-- fns-example-2
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, n 3, neg 1])
    = .accepted := by decide +kernel
-- fns-example-3
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, n 2, n 1])
    = .accepted := by decide +kernel
-- fns-example-4
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, n 2, neg 1])
    = .accepted := by decide +kernel
-- fns-u32: not the type of the syntax: "Unexpected instruction types specified for 'fns'"
example : verdict (ins "fns" ["u32"] [r "%r", r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-s32
example : verdict (ins "fns" ["s32"] [r "%s", r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-b64
example : verdict (ins "fns" ["b64"] [r "%bd", r "%bd", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-b16
example : verdict (ins "fns" ["b16"] [r "%bh", r "%bh", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-f32
example : verdict (ins "fns" ["f32"] [r "%f", r "%f", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-no-type
example : verdict (ins "fns" [] [r "%br", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-type-twice
example : verdict (ins "fns" ["b32", "b32"] [r "%br", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-two-types
example : verdict (ins "fns" ["b32", "u32"] [r "%br", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-sat
example : verdict (ins "fns" ["sat", "b32"] [r "%br", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-vector-modifier
example : verdict (ins "fns" ["v2", "b32"] [r "%vb", r "%vb", r "%r", r "%s"])
    = .invalid := by decide +kernel

/-! ### `d`: "Destination d has type .b32" -/

-- fns-destination-component
example : verdict (ins "fns" ["b32"] [sel "%vb" 1, r "%br", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-destination-u32: STRICTER: a `.u32` register as `d`, which the section gives the type `.b32`
example : verdict (ins "fns" ["b32"] [r "%r", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-destination-s32: STRICTER: the same with `.s32`
example : verdict (ins "fns" ["b32"] [r "%s", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-destination-f32: STRICTER: the same with `.f32`
example : verdict (ins "fns" ["b32"] [r "%f", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-destination-half-pair: STRICTER: the same with `.f16x2`
example : verdict (ins "fns" ["b32"] [r "%hx", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-destination-u32-component: STRICTER: a component of a `.v4 .u32` register as `d`
example : verdict (ins "fns" ["b32"] [sel "%v" 1, r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-destination-64
example : verdict (ins "fns" ["b32"] [r "%bd", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-destination-16
example : verdict (ins "fns" ["b32"] [r "%bh", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-bucket: "Result discard mode is not allowed for instruction 'fns'"
example : verdict (ins "fns" ["b32"] [.atom .bucket, r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-constant-destination
example : verdict (ins "fns" ["b32"] [n 0, r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-vector-register
example : verdict (ins "fns" ["b32"] [r "%vb", r "%br", r "%r", r "%s"])
    = .invalid := by decide +kernel

/-! ### `mask`: "Operand mask has a 32-bit type": a register of any type of 32 bits, or a constant of `.b32` -/

-- fns-mask-u32
example : verdict (ins "fns" ["b32"] [r "%br", r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-s32
example : verdict (ins "fns" ["b32"] [r "%br", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-f32
example : verdict (ins "fns" ["b32"] [r "%br", r "%f", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-half-pair
example : verdict (ins "fns" ["b32"] [r "%br", r "%hx", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-component
example : verdict (ins "fns" ["b32"] [r "%br", sel "%v" 3, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-float-component
example : verdict (ins "fns" ["b32"] [r "%br", sel "%vf" 1, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-64
example : verdict (ins "fns" ["b32"] [r "%br", r "%d", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-b64
example : verdict (ins "fns" ["b32"] [r "%br", r "%bd", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-16
example : verdict (ins "fns" ["b32"] [r "%br", r "%h", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-pred
example : verdict (ins "fns" ["b32"] [r "%br", r "%p", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-not-pred
example : verdict (ins "fns" ["b32"] [r "%br", .atom (.not "%p"), r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-special-register: "Special register argument not allowed for instruction 'fns'"
example : verdict (ins "fns" ["b32"] [r "%br", r "%laneid", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-constant
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-negative
example : verdict (ins "fns" ["b32"] [r "%br", neg 1, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-wide: an integer constant is read as its low 32 bits (4.5.1)
example : verdict (ins "fns" ["b32"] [r "%br", n 0x1aaaaaaaa, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-single: STRICTER: a floating-point literal is no value of the section's types; `mask` is an integer constant (`Fns.intConstant`)
example : verdict (ins "fns" ["b32"] [r "%br", .const (.f32Bits 0x3F800000), r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-warp-size
example : verdict (ins "fns" ["b32"] [r "%br", .const .warpSize, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- fns-mask-double
example : verdict (ins "fns" ["b32"] [r "%br", .const (.f64Bits 0x3FF0000000000000), r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-decimal
example : verdict (ins "fns" ["b32"] [r "%br", dec 1.5, r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-variable
example : verdict (ins "fns" ["b32"] [r "%br", r "g", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "fns" ["b32"] [r "%br", .atom (.sum "g" (.int 4)), r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "fns" ["b32"] [r "%br", r "inc", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-kernel: STRICTER: the same, the entry function
example : verdict (ins "fns" ["b32"] [r "%br", r "k", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-address
example : verdict (ins "fns" ["b32"] [r "%br", .brackets [.atom (.ident "%r")], r "%r", r "%s"])
    = .invalid := by decide +kernel
-- fns-mask-vector-operand
example : verdict (ins "fns" ["b32"] [r "%br", .braces [.ident "%r", .ident "%r2"], r "%r", r "%s"])
    = .invalid := by decide +kernel

/-! ### `base`: ".b32, .u32 or .s32 type"; a value above 31 has no defined behaviour, at run time -/

-- fns-base-b32
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%br", r "%s"])
    = .accepted := by decide +kernel
-- fns-base-s32
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- fns-base-component
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", sel "%v" 2, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-b32-component
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", sel "%vb" 1, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-f32: STRICTER: an `.f32` register as `base`, which the section gives `.b32`, `.u32` or `.s32`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- fns-base-half-pair: STRICTER: the same with `.f16x2`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%hx", r "%s"])
    = .invalid := by decide +kernel
-- fns-base-float-component: STRICTER: the same with a component of a `.v4 .f32` register
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", sel "%vf" 0, r "%s"])
    = .invalid := by decide +kernel
-- fns-base-64
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%d", r "%s"])
    = .invalid := by decide +kernel
-- fns-base-16
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%h", r "%s"])
    = .invalid := by decide +kernel
-- fns-base-pred
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%p", r "%s"])
    = .invalid := by decide +kernel
-- fns-base-special-register
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%laneid", r "%s"])
    = .invalid := by decide +kernel
-- fns-base-constant
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", n 3, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-31
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", n 31, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-32: a constant above 31 decodes; the program has no defined behaviour when it runs (`Fns.baseReason`)
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", n 32, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-negative
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", neg 1, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-wide: its low 32 bits, 3
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", n 0x100000003, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-single: STRICTER: the same as `base`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", .const (.f32Bits 0x3F800000), r "%s"])
    = .invalid := by decide +kernel
-- fns-base-single-small: STRICTER: the same, the literal of the review (its bits would be the base 1)
example : verdict (ins "fns" ["b32"] [r "%br", n 2, .const (.f32Bits 0x00000001), n 0])
    = .invalid := by decide +kernel
-- fns-base-double
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", .const (.f64Bits 0x3FF0000000000000), r "%s"])
    = .invalid := by decide +kernel
-- fns-base-warp-size
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", .const .warpSize, r "%s"])
    = .accepted := by decide +kernel
-- fns-base-decimal
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", dec 1.5, r "%s"])
    = .invalid := by decide +kernel
-- fns-base-variable-offset: STRICTER: the same as `mask`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", .atom (.sum "g" (.int 4)), r "%s"])
    = .invalid := by decide +kernel
-- fns-base-function: STRICTER: the same as `mask`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "inc", r "%s"])
    = .invalid := by decide +kernel

/-! ### `offset`: ".s32 type"; a constant is read as its low 32 bits -/

-- fns-offset-component
example : verdictOf [vs, ins "fns" ["b32"] [r "%br", r "%br", r "%r", sel "%vs" 3]]
    = .accepted := by decide +kernel
-- fns-offset-u32: STRICTER: a `.u32` register as `offset`, which the section gives `.s32`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- fns-offset-b32: STRICTER: the same with `.b32`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- fns-offset-f32: STRICTER: the same with `.f32`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- fns-offset-half-pair: STRICTER: the same with `.f16x2`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- fns-offset-u32-component: STRICTER: the same with a component of a `.v4 .u32` register
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", sel "%v" 0])
    = .invalid := by decide +kernel
-- fns-offset-64
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- fns-offset-16
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%sh"])
    = .invalid := by decide +kernel
-- fns-offset-pred
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- fns-offset-special-register
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- fns-offset-constant
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", neg 1])
    = .accepted := by decide +kernel
-- fns-offset-smallest: DEVICE: D35. The device gives 0 where the block gives 0xffffffff; the decoder refuses a constant whose value as an `.s32` is -2147483648, a register stops at run time (`scripts/probes/fns.py`)
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", neg 2147483648])
    = .undefined := by decide +kernel
-- fns-offset-outside: DEVICE: D35. Outside `.s32`: its low 32 bits, -2147483648, as on the device
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", n 2147483648])
    = .undefined := by decide +kernel
-- fns-offset-smallest-hex: DEVICE: D35. The same, written in hexadecimal
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", n 0x80000000])
    = .undefined := by decide +kernel
-- fns-guard-smallest: DEVICE: D35. Refused before the guard is looked at
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, n 5, neg 2147483648] (gd "%p"))
    = .undefined := by decide +kernel
-- fns-offset-all-ones: its low 32 bits, -1
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", n 0xffffffff])
    = .accepted := by decide +kernel
-- fns-offset-wide
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", n 0x100000001])
    = .accepted := by decide +kernel
-- fns-offset-below
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", neg 2147483649])
    = .accepted := by decide +kernel
-- fns-offset-unsigned
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", .const (.int 5 true)])
    = .accepted := by decide +kernel
-- fns-offset-warp-size
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- fns-offset-single: STRICTER: a single-precision constant is no value of `.s32`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- fns-offset-decimal
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- fns-offset-double
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- fns-offset-variable-offset: STRICTER: the same as `mask`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- fns-offset-kernel: STRICTER: the same as `mask`
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- fns-components
example : verdictOf [vs, ins "fns" ["b32"] [sel "%vb" 0, sel "%vb" 1, sel "%v" 2, sel "%vs" 3]]
    = .accepted := by decide +kernel
-- fns-same-registers
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%br", r "%s"])
    = .accepted := by decide +kernel
-- fns-three-operands
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- fns-five-operands
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- fns-guard
example : verdict (ins "fns" ["b32"] [r "%br", r "%br", r "%r", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- fns-guard-negated
example : verdict (ins "fns" ["b32"] [r "%br", n 0xaaaaaaaa, n 3, neg 1] (gd "%p" true))
    = .accepted := by decide +kernel
-- fns-guard-component-source
example : verdict (ins "fns" ["b32"] [r "%br", sel "%vb" 0, sel "%v" 1, r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- fns-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/fns.py`).
example : verdict (ins "fns" ["b32"] [sel "%vb" 1, r "%br", r "%r", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- fns-guard-first-component: DEVICE: D1. The first component is refused with the others (`Sem.guardSafe`).
example : verdict (ins "fns" ["b32"] [sel "%vb" 0, r "%br", r "%r", r "%s"] (gd "%p" true))
    = .undefined := by decide +kernel
-- fns-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "fns" ["b32"] [sel "%vb" 1, r "%d", r "%r", r "%s"] (gd "%p"))
    = .invalid := by decide +kernel
-- fns-guard-stricter: STRICTER: the same with a `.u32` register as `offset`
example : verdict (ins "fns" ["b32"] [sel "%vb" 1, r "%br", r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the form computes

`block` is the semantics block as it is written, with the walk (`Fns.walk`) for 32 passes;
`closed` is the closed form (`Fns.block_eq_closed`). -/

open PTX.Instructions.Fns

-- The four examples of the section: `d = 3`, `3`, `3`, `1`.
example : [block 0xaaaaaaaa 3 1, block 0xaaaaaaaa 3 (-1), block 0xaaaaaaaa 2 1,
    block 0xaaaaaaaa 2 (-1)] = [3, 3, 3, 1] := by decide +kernel

-- `offset == 0`: `base` where its bit is set, else `0xffffffff`; `offset` 1 and -1 give
-- `base` where its bit is set, and the next set bit above or below otherwise.
example : [block 0xaaaaaaaa 3 0, block 0xaaaaaaaa 2 0, block 0x10000 16 1,
    block 0x10000 16 (-1), block 0x10000 15 1, block 0x10000 17 (-1), block 0x10000 15 (-1)]
    = [3, 0xffffffff, 16, 16, 16, 16, 0xffffffff] := by decide +kernel

-- The `n`-th set bit: with all bits set, `base + n - 1` up to 31 and `base - n + 1` down
-- to 0; one more is not found.
example : [block 0xffffffff 0 32, block 0xffffffff 0 33, block 0xffffffff 31 (-32),
    block 0xffffffff 31 (-33), block 0xffffffff 10 22, block 0xffffffff 10 23,
    block 0xffffffff 10 (-11), block 0xffffffff 10 (-12)]
    = [31, 0xffffffff, 0, 0xffffffff, 31, 0xffffffff, 0, 0xffffffff] := by decide +kernel

-- An `offset` beyond 32 in magnitude finds nothing; so does -2147483648, whose `count` is
-- `2^31 - 1` and does not wrap (the device gives 0 there: D35, and the program stops,
-- below); and 2147483647.
example : [block 0xffffffff 0 64, block 0xffffffff 31 (-64), block 0xffffffff 0 (-2147483648),
    block 0xffffffff 31 (-2147483648), block 0 5 (-2147483648), block 0xffffffff 0 2147483647,
    block 0xffffffff 16 (-2147483647)]
    = [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff] := by
  decide +kernel

-- No set bit: not found, whatever `base` and `offset`.
example : [block 0 0 1, block 0 31 (-1), block 0 7 0]
    = [0xffffffff, 0xffffffff, 0xffffffff] := by decide +kernel

-- The edges of `base`: bit 0 downward, bit 31 upward.
example : [block 0x80000001 0 (-1), block 0x80000001 0 2, block 0x80000001 31 1,
    block 0x80000001 31 (-2), block 0x80000001 31 (-3)]
    = [0, 31, 31, 0, 0xffffffff] := by decide +kernel

-- The closed form gives the same (`Fns.block_eq_closed`).
example : [closed 0xaaaaaaaa 2 (-1), closed 0xffffffff 31 (-32), closed 0xf0f0f0f0 31 (-5),
    closed 0x12345678 17 0, closed 0 5 (-2147483648)]
    = [1, 0, 23, 0xffffffff, 0xffffffff] := by decide +kernel

-- `base` is read as an unsigned number, and `offset` as a signed one (`Fns.value`).
example : [value 0xaaaaaaaa 3 0xffffffff, value 0xffff0000 31 0xfffffff0] = [3, 16] := by
  decide +kernel

-- A constant `offset` is read as its low 32 bits first; the decoder refuses it where that
-- is -2147483648 (D35), and nothing else.
example : [smallestConstant (.imm (.s64 (-2147483648))), smallestConstant (.imm (.u64 2147483648)),
    smallestConstant (.imm (.u64 0x180000000)), smallestConstant (.imm (.s64 (-2147483647))),
    smallestConstant (.imm (.s64 (-2147483649))), smallestConstant (.imm (.f32 0x80000000))]
    = [true, true, true, false, false, false] := by decide +kernel

-- `smallest` is -2147483648, and nothing else.
example : [smallest 0x80000000, smallest 0x80000001, smallest 0x7fffffff, smallest 0]
    = [true, false, false, false] := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 6.0", "fns requires sm_30 or higher": the form names the
feature `fns`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

example : features ⟨.bucket, .bucket, .bucket, .bucket⟩ = [⟨".b32"⟩, ⟨"fns"⟩] := by
  decide +kernel

/-- A kernel with `fns.b32 %r, %r, %r, %s` is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%r", reg s32 "%s",
        ins "fns" ["b32"] [r "%r", r "%r", r "%r", r "%s"], ret]] version
      with target := { arch } }).toOption.isSome

-- fns-ptx50: "Feature 'fns' requires PTX ISA .version 6.0 or later"
example : validOn ⟨5, 0⟩ ⟨30, .base⟩ = false := by decide +kernel
-- fns-ptx50-sm20
example : validOn ⟨5, 0⟩ ⟨20, .base⟩ = false := by decide +kernel
-- fns-ptx60-sm30
example : validOn ⟨6, 0⟩ ⟨30, .base⟩ = true := by decide +kernel
-- fns-ptx60-sm20: "Instruction 'fns' requires .target sm_30 or higher"
example : validOn ⟨6, 0⟩ ⟨20, .base⟩ = false := by decide +kernel
-- fns-ptx70-sm20
example : validOn ⟨7, 0⟩ ⟨20, .base⟩ = false := by decide +kernel
-- fns-ptx70-sm30
example : validOn ⟨7, 0⟩ ⟨30, .base⟩ = true := by decide +kernel

-- From the text of the spec only beyond these: later versions and targets.
example : ([(⟨5, 2⟩, ⟨75, .base⟩), (⟨6, 3⟩, ⟨75, .base⟩), (⟨8, 3⟩, ⟨90, .a⟩),
      (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map fun (v, a) => validOn v a)
    = [false, true, true, true, true] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %m, 0xaaaaaaaa
1  mov.u32 %b, 3
2  mov.s32 %o, -1
3  fns.b32 %d1, %m, %b, %o           // 3
4  fns.b32 %d2, %m, 2, %o            // 1
5  fns.b32 %d3, 0xaaaaaaaa, 2, 1     // 3
6  fns.b32 %d4, %m, 31, -16          // the 16th set bit down from 31: 1
7  fns.b32 %d5, %m, 0, 17            // there are 16: 0xffffffff
8  fns.b32 %d6, %m, 4, 0             // bit 4 is clear: 0xffffffff
9  setp.eq.b32 %q, %d1, 3            // true
10 @!%q fns.b32 %d1, %m, 1, 1        // not executed
```
-/

def regs : List Stmt :=
  [reg b32 "%m", reg u32 "%b", reg s32 "%o", reg b32 "%d1", reg b32 "%d2", reg b32 "%d3",
   reg b32 "%d4", reg b32 "%d5", reg b32 "%d6", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%m", n 0xaaaaaaaa], ins "mov" ["u32"] [r "%b", n 3],
   ins "mov" ["s32"] [r "%o", neg 1],
   ins "fns" ["b32"] [r "%d1", r "%m", r "%b", r "%o"],
   ins "fns" ["b32"] [r "%d2", r "%m", n 2, r "%o"],
   ins "fns" ["b32"] [r "%d3", n 0xaaaaaaaa, n 2, n 1],
   ins "fns" ["b32"] [r "%d4", r "%m", n 31, neg 16],
   ins "fns" ["b32"] [r "%d5", r "%m", n 0, n 17],
   ins "fns" ["b32"] [r "%d6", r "%m", n 4, n 0],
   ins "setp" ["eq", "b32"] [r "%q", r "%d1", n 3],
   ins "fns" ["b32"] [r "%d1", r "%m", n 1, n 1] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 8 (`%m` to `%d6`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 9).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[b32, u32, s32, b32, b32, b32, b32, b32, b32].getD k b32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0xaaaaaaaa, some 3, some 0xffffffff, some 3, some 1, some 3,
    some 1, some 0xffffffff, some 0xffffffff] := by
  decide +kernel

/-! ### `base` above 31, and `offset` -2147483648

The form decodes in both cases. With `base` above 31, read as an unsigned number, the
program has no defined behaviour (`Fns.baseReason`, `Fns.behaves_exec_undefined`), also for
a negative number in an `.s32` register; with `offset` -2147483648 it stops as unsupported
(D35, `Fns.behaves_exec_smallest`).

```
0  mov.b32 %m, 0xffffffff
1  mov.s32 %b, B
2  mov.s32 %o, O
3  fns.b32 %d, %m, %b, %o
```
-/

/-- The module with `base` and `offset` in registers. -/
def edgeModule (b o : Int) : Module :=
  let k (x : Int) : Operand := if x < 0 then neg x.natAbs else n x.natAbs
  modOf [kernel [reg b32 "%m", reg s32 "%b", reg s32 "%o", reg b32 "%d",
    ins "mov" ["b32"] [r "%m", n 0xffffffff], ins "mov" ["s32"] [r "%b", k b],
    ins "mov" ["s32"] [r "%o", k o], ins "fns" ["b32"] [r "%d", r "%m", r "%b", r "%o"], ret]]

/-- How the run ended: with this value in `%d`, with no defined behaviour, or stopped as
unsupported. -/
inductive Outcome where
  | value (v : Nat)
  | undefined
  | stopped
deriving DecidableEq

def edgeResult (b o : Int) : Option Outcome :=
  ((PTX.Instructions.checkModule (edgeModule b o)).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (List.replicate 4 ⟨0, 0⟩) ⟨M, []⟩ with
    | .ok s => ((s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨3, ⟨b32, 1⟩⟩).map fun v => .value v.toNat)
    | .error (.failed (.undefined _)) => some .undefined
    | .error (.failed (.unsupported _)) => some .stopped
    | .error _ => none

-- `base` 31 is defined; 32 and -1 (in an `.s32` register) are not; `offset` -2147483648
-- stops, and -2147483647 finds nothing.
example : [edgeResult 31 (-1), edgeResult 32 1, edgeResult (-1) 1, edgeResult 0 (-2147483648),
    edgeResult 0 (-2147483647), edgeResult 40 (-2147483648)]
    = [some (.value 31), some .undefined, some .undefined, some .stopped,
       some (.value 0xffffffff), some .undefined] := by decide +kernel

end PTX.Tests.Instructions.Fns
