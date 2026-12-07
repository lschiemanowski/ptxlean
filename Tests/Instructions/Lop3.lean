module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `lop3` (9.7.9.6)

What the decoder of `PTXLean/Instructions/Lop3.lean` says, with one example for each probe
on `lop3` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/Lop3Vectors.lean`, which
`scripts/probes/lop3-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Lop3

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The pair `d|p` of two registers. -/
def pair (d p : String) : Operand := .alt (.ident d) (.ident p)

/-- The pair `_|p`. -/
def sink (p : String) : Operand := .alt .bucket (.ident p)

/-- `((0xF0 & 0xCC) | 0xAA) ^ 0xF0`, an example of the section: `0x1A`. -/
def lutExpr : Operand :=
  .const (.bin .bxor (.bin .bor (.bin .band (.int 0xF0) (.int 0xCC)) (.int 0xAA)) (.int 0xF0))

/-! ### Types and modifiers

`.b32` and no other type; `.BoolOp` is `.or` or `.and`, and comes with the pair `d|p` and
`q`. -/

-- lop3-b32: an example of the section, `lop3.b32 d, a, b, c, 0x40;`
example : verdict (ins "lop3" ["b32"] [r "%br", r "%br", r "%br", r "%br", n 0x40])
    = .accepted := by decide +kernel
-- lop3-b16
example : verdict (ins "lop3" ["b16"] [r "%bh", r "%bh", r "%bh", r "%bh", n 0x40])
    = .invalid := by decide +kernel
-- lop3-b64
example : verdict (ins "lop3" ["b64"] [r "%bd", r "%bd", r "%bd", r "%bd", n 0x40])
    = .invalid := by decide +kernel
-- lop3-u32
example : verdict (ins "lop3" ["u32"] [r "%r", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-f32
example : verdict (ins "lop3" ["f32"] [r "%f", r "%f", r "%f", r "%f", n 0x40])
    = .invalid := by decide +kernel
-- lop3-pred
example : verdict (ins "lop3" ["pred"] [r "%p", r "%p", r "%p", r "%p", n 0x40])
    = .invalid := by decide +kernel
-- lop3-no-type
example : verdict (ins "lop3" [] [r "%r", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-type-twice
example : verdict (ins "lop3" ["b32", "b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-sat
example : verdict (ins "lop3" ["sat", "b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-cc
example : verdict (ins "lop3" ["cc", "b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-vector-modifier
example : verdict (ins "lop3" ["v2", "b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel

/-! ### Registers

A `.b32` operand is a register of any fundamental type of 32 bits, or a component of a
vector register of such a type. -/

-- lop3-unsigned-registers
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r2", r "%r", n 0x80])
    = .accepted := by decide +kernel
-- lop3-mixed-registers
example : verdict (ins "lop3" ["b32"] [r "%f", r "%s", r "%r", r "%br", n 0x96])
    = .accepted := by decide +kernel
-- lop3-half-pair-register
example : verdict (ins "lop3" ["b32"] [r "%hx", r "%hx", r "%r", r "%r", n 0x96])
    = .accepted := by decide +kernel
-- lop3-component-destination
example : verdict (ins "lop3" ["b32"] [sel "%v" 1, r "%r", r "%r", r "%r", n 0x40])
    = .accepted := by decide +kernel
-- lop3-component-sources
example : verdict (ins "lop3" ["b32"] [r "%r", sel "%v" 0, sel "%vb" 1, sel "%v" 3, n 0x40])
    = .accepted := by decide +kernel
-- lop3-wider-source
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%d", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-narrower-source
example : verdict (ins "lop3" ["b32"] [r "%r", r "%bh", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-wider-destination
example : verdict (ins "lop3" ["b32"] [r "%d", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-predicate-source
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%p", n 0x40])
    = .invalid := by decide +kernel
-- lop3-predicate-destination
example : verdict (ins "lop3" ["b32"] [r "%p", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-vector-register
example : verdict (ins "lop3" ["b32"] [r "%w", r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-special-register: special registers are "accessed through mov or cvt instructions" (chapter 10)
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%laneid", n 0x40])
    = .invalid := by decide +kernel
-- lop3-not-source
example : verdict (ins "lop3" ["b32"] [r "%r", .atom (.not "%p"), r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-bucket: STRICTER: "the sink symbol '_' may be used in place of the destination
--   operand d when .BoolOp qualifier is specified"
example : verdict (ins "lop3" ["b32"] [.atom .bucket, r "%r", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel

/-! ### Constants as sources

An integer constant is cut to 32 bits; a floating-point constant is a source where it has
32 bits (`0f...`). -/

-- lop3-constants
example : verdict (ins "lop3" ["b32"] [r "%r", n 1, n 2, n 3, n 0x80]) = .accepted := by
  decide +kernel
-- lop3-negative-constant
example : verdict (ins "lop3" ["b32"] [r "%r", neg 1, r "%r", r "%r", n 0x80])
    = .accepted := by decide +kernel
-- lop3-wide-constant
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", n 0x100000001, r "%r", n 0x80])
    = .accepted := by decide +kernel
-- lop3-warp-size
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", .const .warpSize, n 0x80])
    = .accepted := by decide +kernel
-- lop3-single-constant
example : verdict (ins "lop3" ["b32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%r",
    n 0x80]) = .accepted := by decide +kernel
-- lop3-double-constant
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r",
    .const (.f64Bits 0x3FF0000000000000), n 0x40]) = .invalid := by decide +kernel
-- lop3-decimal-constant
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", dec 1.5, n 0x40])
    = .invalid := by decide +kernel

/-! ### `immLut`

"immLut is an integer constant that can take values from 0 to 255". A constant expression
is a constant (4.5), and so is `WARP_SZ`. -/

-- lop3-lut-0
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0]) = .accepted := by
  decide +kernel
-- lop3-lut-255
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 255])
    = .accepted := by decide +kernel
-- lop3-lut-unsigned
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", .const (.int 0x80 true)])
    = .accepted := by decide +kernel
-- lop3-lut-expression
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", lutExpr])
    = .accepted := by decide +kernel
-- lop3-lut-warp-size
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- lop3-lut-256: STRICTER: "immLut is an integer constant that can take values from 0 to 255"
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 256])
    = .invalid := by decide +kernel
-- lop3-lut-negative: STRICTER
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", neg 1])
    = .invalid := by decide +kernel
-- lop3-lut-wide: STRICTER
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0x100000040])
    = .invalid := by decide +kernel
-- lop3-lut-register
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- lop3-lut-decimal-float
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- lop3-lut-single
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", .const (.f32Bits 0x40)])
    = .invalid := by decide +kernel
-- lop3-lut-variable
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "g"])
    = .invalid := by decide +kernel
-- lop3-lut-predicate
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- lop3-four-operands
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", n 0x40]) = .invalid := by
  decide +kernel
-- lop3-six-operands
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40, n 0x40])
    = .invalid := by decide +kernel
-- lop3-address-operand
example : verdict (ins "lop3" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r", r "%r",
    n 0x40]) = .invalid := by decide +kernel
-- lop3-vector-operand
example : verdict (ins "lop3" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r",
    r "%r", n 0x40]) = .invalid := by decide +kernel
-- lop3-variable
example : verdict (ins "lop3" ["b32"] [r "%r", r "g", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "lop3" ["b32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "lop3" ["b32"] [r "%r", r "inc", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel
-- lop3-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "lop3" ["b32"] [r "%r", r "k", r "%r", r "%r", n 0x40])
    = .invalid := by decide +kernel

/-! ### `.BoolOp`

`lop3.BoolOp.b32 d|p, a, b, c, immLut, q`: `d` a register of 32 bits or the bit bucket, `p`
a predicate register, `q` a predicate register or a constant read as a predicate (4.5). -/

-- lop3-or: an example of the section, `lop3.or.b32 d|p, a, b, c, 0x3f, q;`
example : verdict (ins "lop3" ["or", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .accepted := by decide +kernel
-- lop3-and
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .accepted := by decide +kernel
-- lop3-and-bucket: an example of the section, `lop3.and.b32 _|p, a, b, c, 0x3f, q;`
example : verdict (ins "lop3" ["and", "b32"] [sink "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .accepted := by decide +kernel
-- lop3-or-type-first: STRICTER: the syntax of 9.7.9.6 has `lop3.BoolOp.b32`, the Boolean
--   operation before the type, and no example of the section has it after
example : verdict (ins "lop3" ["b32", "or"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-type-first: STRICTER
example : verdict (ins "lop3" ["b32", "and"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-type-twice
example : verdict (ins "lop3" ["and", "b32", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-type-and-type
example : verdict (ins "lop3" ["b32", "and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-type-and
example : verdict (ins "lop3" ["and", "b32", "and"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-or-twice-after-type
example : verdict (ins "lop3" ["b32", "or", "or"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-xor
example : verdict (ins "lop3" ["xor", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-or
example : verdict (ins "lop3" ["and", "or", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-twice
example : verdict (ins "lop3" ["and", "and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-ftz
example : verdict (ins "lop3" ["and", "ftz", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-b16
example : verdict (ins "lop3" ["and", "b16"] [pair "%bh" "%p", r "%bh", r "%bh", r "%bh",
    n 0x3f, r "%p"]) = .invalid := by decide +kernel
-- lop3-and-no-type
example : verdict (ins "lop3" ["and"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f, r "%p2"])
    = .invalid := by decide +kernel
-- lop3-and-predicate-bucket
example : verdict (ins "lop3" ["and", "b32"] [.alt (.ident "%r") .bucket, r "%r", r "%r", r "%r",
    n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-one-destination
example : verdict (ins "lop3" ["and", "b32"] [r "%r", r "%r", r "%r", r "%r", n 0x3f, r "%p2"])
    = .invalid := by decide +kernel
-- lop3-and-bucket-alone
example : verdict (ins "lop3" ["and", "b32"] [.atom .bucket, r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-no-q
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f])
    = .invalid := by decide +kernel
-- lop3-and-two-q
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2", r "%p2"]) = .invalid := by decide +kernel
-- lop3-pair-without-boolop
example : verdict (ins "lop3" ["b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f, r "%p2"])
    = .invalid := by decide +kernel
-- lop3-pair-without-q
example : verdict (ins "lop3" ["b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f])
    = .invalid := by decide +kernel
-- lop3-q-without-boolop
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0x3f, r "%p2"])
    = .invalid := by decide +kernel
-- lop3-and-component-pair: `ptxas`: "Parsing error near '|'"
example : verdict (ins "lop3" ["and", "b32"] [.alt (.ident "%v" (some 1)) (.ident "%p"), r "%r",
    r "%r", r "%r", n 0x3f, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-pred-pair
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%r2", r "%r", r "%r", r "%r", n 0x3f,
    r "%p"]) = .invalid := by decide +kernel
-- lop3-and-two-predicates
example : verdict (ins "lop3" ["and", "b32"] [pair "%p" "%p2", r "%r", r "%r", r "%r", n 0x3f,
    r "%p"]) = .invalid := by decide +kernel
-- lop3-and-swapped-pair
example : verdict (ins "lop3" ["and", "b32"] [pair "%p2" "%r", r "%r", r "%r", r "%r", n 0x3f,
    r "%p"]) = .invalid := by decide +kernel
-- lop3-and-wider-destination
example : verdict (ins "lop3" ["and", "b32"] [pair "%d" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-float-destination
example : verdict (ins "lop3" ["and", "b32"] [pair "%f" "%p", r "%f", r "%f", r "%f", n 0x3f,
    r "%p"]) = .accepted := by decide +kernel
-- lop3-and-half-pair-destination
example : verdict (ins "lop3" ["and", "b32"] [pair "%hx" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p"]) = .accepted := by decide +kernel
-- lop3-and-component-sources
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", sel "%v" 0, sel "%vb" 1, r "%r",
    n 0x3f, r "%p2"]) = .accepted := by decide +kernel
-- lop3-and-narrower-source
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%bh", r "%r", r "%r", n 0x3f,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-constants
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", n 1, n 2, n 3, n 0x3f, r "%p2"])
    = .accepted := by decide +kernel
-- lop3-and-q-is-p
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p"]) = .accepted := by decide +kernel
-- lop3-and-q-constant
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    n 1]) = .accepted := by decide +kernel
-- lop3-and-q-zero
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    n 0]) = .accepted := by decide +kernel
-- lop3-and-q-wide: the device reads it as true, as the spec says (`scripts/probes/lop3.py`)
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    n 0x100000000]) = .accepted := by decide +kernel
-- lop3-and-q-negative
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    neg 1]) = .accepted := by decide +kernel
-- lop3-and-q-warp-size
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    .const .warpSize]) = .accepted := by decide +kernel
-- lop3-and-q-decimal
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    dec 1.5]) = .invalid := by decide +kernel
-- lop3-and-q-single
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    .const (.f32Bits 0x3F800000)]) = .invalid := by decide +kernel
-- lop3-and-q-u32
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%r"]) = .invalid := by decide +kernel
-- lop3-and-q-component
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    sel "%v" 0]) = .invalid := by decide +kernel
-- lop3-and-q-variable
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "g"]) = .invalid := by decide +kernel
-- lop3-and-q-special-register
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%is_explicit_cluster"]) = .invalid := by decide +kernel
-- lop3-and-not-q: STRICTER: the syntax of 9.7.9.6 has no `{!}` before q, which the spec
--   writes where a complement is an operand (`setp`, `vote`)
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    .atom (.not "%p2")]) = .invalid := by decide +kernel
-- lop3-and-lut-256: STRICTER: "immLut is an integer constant that can take values from 0 to 255"
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 256,
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-lut-wide: STRICTER
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r",
    n 0x100000040, r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-lut-register
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", r "%r",
    r "%p2"]) = .invalid := by decide +kernel
-- lop3-and-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p", .atom (.sum "g" (.int 4)), r "%r",
    r "%r", n 0x3f, r "%p2"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- lop3-guard
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40] (gd "%p"))
    = .accepted := by decide +kernel
-- lop3-guard-negated
example : verdict (ins "lop3" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0x40] (gd "%p" true))
    = .accepted := by decide +kernel
-- lop3-guard-component: DEVICE: D1. Where the guard is false the second component gets the
--   value of the first (`scripts/probes/lop3.py`).
example : verdict (ins "lop3" ["b32"] [sel "%v" 1, r "%r", r "%r", r "%r", n 0x40] (gd "%p"))
    = .undefined := by decide +kernel
-- lop3-guard-first-component: DEVICE: D1. The first component keeps its value on the device,
--   as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "lop3" ["b32"] [sel "%v" 0, r "%r", r "%r", r "%r", n 0x40] (gd "%p"))
    = .undefined := by decide +kernel
-- lop3-and-guard
example : verdict (ins "lop3" ["and", "b32"] [pair "%r" "%p2", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"] (gd "%p")) = .accepted := by decide +kernel
-- lop3-and-guard-bucket: unlike `setp` (A11), `ptxas` assembles it, and the device runs it
--   as the spec says (`scripts/probes/lop3.py`)
example : verdict (ins "lop3" ["and", "b32"] [sink "%p2", r "%r", r "%r", r "%r", n 0x3f,
    r "%p2"] (gd "%p")) = .accepted := by decide +kernel
-- lop3-or-guard-is-p
example : verdict (ins "lop3" ["or", "b32"] [pair "%r" "%p", r "%r", r "%r", r "%r", n 0x3f,
    r "%p"] (gd "%p" true)) = .accepted := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "lop3" ["b32"] [sel "%v" i, r "%r", r "%r", r "%r", n 0x96] (gd "%p")),
       verdict (ins "lop3" ["b32"] [sel "%v" i, r "%r", r "%r", r "%r", n 0x96])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined.
example : (verdict (ins "lop3" ["b32"] [sel "%v" 1, r "%r", r "%r", r "%r", n 256] (gd "%p")),
    verdict (ins "lop3" ["b32"] [sel "%v" 1, r "%d", r "%r", r "%r", n 0x40] (gd "%p")),
    verdict (ins "lop3" ["u32"] [sel "%v" 1, r "%r", r "%r", r "%r", n 0x40] (gd "%p")))
    = (.invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute -/

open PTX.Instructions.Lop3

/- "immLut = F(ta, tb, tc)" with `ta = 0xF0`, `tb = 0xCC`, `tc = 0xAA`: applied to those
three, every one of the 256 tables gives itself. -/
example : ((List.range 256).all fun k =>
      value (BitVec.ofNat 8 k) (0xF0 : BitVec 8) 0xCC 0xAA == BitVec.ofNat 8 k) = true := by
  decide +kernel

/-- Some patterns of 32 bits, for the examples below. -/
def pats : List (BitVec 32) :=
  [0, 0xffffffff, 0xf0f0f0f0, 0xcccccccc, 0xaaaaaaaa, 0x01234567, 0x89abcdef, 0xdeadbeef,
   0x80000001]

/- The examples of the section: `0x80` is `a & b & c`, `0xFE` is `a | b | c`, `0x40` is
`a & b & ~c`, `0x1A` is `(a & b | c) ^ a`; and `0x00` and `0xFF` are false and true. -/
example : (pats.all fun x => pats.all fun y => pats.all fun z =>
      value 0x80 x y z == (x &&& y &&& z) && value 0xFE x y z == (x ||| y ||| z) &&
      value 0x40 x y z == (x &&& y &&& ~~~z) && value 0x1A x y z == ((x &&& y ||| z) ^^^ x) &&
      value 0x00 x y z == 0 && value 0xFF x y z == 0xffffffff) = true := by
  decide +kernel

/- Bit by bit: bit `i` of the result is bit `4·aᵢ + 2·bᵢ + cᵢ` of `immLut`, for sixteen
tables and the patterns. -/
example : ([0x01, 0x16, 0x2b, 0x40, 0x55, 0x6a, 0x7f, 0x80, 0x96, 0xab, 0xc0, 0xca, 0xd5, 0xe8,
      0xfe, 0x17].all fun (k : Nat) => [pats[5]!, pats[6]!, pats[7]!].all fun x =>
        [pats[8]!, pats[2]!].all fun y => (List.range 32).all fun i =>
          (value (BitVec.ofNat 8 k) x y (x ^^^ y)).getLsbD i ==
            (BitVec.ofNat 8 k).getLsbD
              (4 * (x.getLsbD i).toNat + 2 * (y.getLsbD i).toNat + ((x ^^^ y).getLsbD i).toNat))
    = true := by
  decide +kernel

/- "p = (d != 0) BoolOp q". -/
example : (predicate .and 0 true, predicate .and 1 true, predicate .and 0x80000000 false,
    predicate .or 0 false, predicate .or 0 true, predicate .or 0xffffffff false)
    = (false, true, false, false, true, true) := by decide +kernel

/-! ### Availability

`lop3` was "introduced in PTX ISA version 4.3" and "requires `sm_50` or higher"; `.BoolOp`
was introduced in PTX 8.2 and "requires `sm_70` or higher". Here with the feature table of
the instruction set (`PTXLean/Instructions/Features.lean`); `scripts/probes/lop3-targets.py`
asks `ptxas` the same grid. -/

/-- A kernel with one `lop3` is valid for the version and the target: without `.BoolOp`,
or with it. -/
def validOn (bool : Bool) (version : Version) (arch : Arch) : Bool :=
  let i := if bool then
      ins "lop3" ["or", "b32"] [pair "%x" "%p", r "%x", r "%x", r "%x", n 0x3f, r "%p"]
    else ins "lop3" ["b32"] [r "%x", r "%x", r "%x", r "%x", n 0x40]
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", reg pred "%p", i, ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : (Lop3.features ⟨.bucket, .bucket, .bucket, .bucket, 0, none⟩,
    Lop3.features ⟨.bucket, .bucket, .bucket, .bucket, 0, some (.and, .bucket, .bucket)⟩)
    = ([⟨".b32"⟩, ⟨"lop3"⟩], [⟨".b32"⟩, ⟨"lop3"⟩, ⟨"lop3.BoolOp"⟩]) := by decide +kernel

/-- The grid of `scripts/probes/lop3-targets.py`: the versions, the targets, and for each
version a row of what `ptxas` answered, without `.BoolOp` and with it. -/
def versions : List Version := [⟨4, 2⟩, ⟨4, 3⟩, ⟨7, 0⟩, ⟨8, 1⟩, ⟨8, 2⟩, ⟨9, 2⟩]
def targets : List Arch :=
  [⟨37, .base⟩, ⟨50, .base⟩, ⟨52, .base⟩, ⟨60, .base⟩, ⟨70, .base⟩, ⟨75, .base⟩, ⟨90, .base⟩,
   ⟨120, .base⟩]

def grid (bool : Bool) : List (List Bool) :=
  versions.map fun v => targets.map fun a => validOn bool v a

example : grid false =
    [[false, false, false, false, false, false, false, false],
     [false, true,  true,  false, false, false, false, false],
     [false, true,  true,  true,  true,  true,  false, false],
     [false, true,  true,  true,  true,  true,  true,  false],
     [false, true,  true,  true,  true,  true,  true,  false],
     [false, true,  true,  true,  true,  true,  true,  true ]] := by decide +kernel
example : grid true =
    [[false, false, false, false, false, false, false, false],
     [false, false, false, false, false, false, false, false],
     [false, false, false, false, false, false, false, false],
     [false, false, false, false, false, false, false, false],
     [false, false, false, false, true,  true,  true,  false],
     [false, false, false, false, true,  true,  true,  true ]] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0xf0f0f0f0
1  mov.b32 %b, 0xcccccccc
2  mov.b32 %c, 0xaaaaaaaa
3  lop3.b32 %x, %a, %b, %c, 0x40                        // a & b & ~c: 0x40404040
4  lop3.b32 %y, %a, %b, %c, ((0xF0 & 0xCC) | 0xAA) ^ 0xF0   // 0x1a1a1a1a
5  lop3.b32 %a, %a, %b, %c, 0x96                        // a ^ b ^ c, into a source: 0x96969696
6  lop3.or.b32 %z|%p, %b, %b, %b, 0, 0                  // z = 0, p = false
7  lop3.and.b32 _|%q, %x, 0, 0, 0xff, 0x100000000       // d is not zero, q is true: q = true
8  @%p lop3.b32 %z, 1, 2, 3, 0xff                       // not executed
9  @%q lop3.and.b32 %w|%p, %c, %c, %c, 0x80, %q         // w = 0xaaaaaaaa, p = true
10 lop3.b32 %f, %a, %b, 0f3F800000, 0xaa                // c itself, into an `.f32` register
``` -/

def regs : List (String × DataType) :=
  [("%a", b32), ("%b", b32), ("%c", b32), ("%x", b32), ("%y", b32), ("%z", b32), ("%w", b32),
   ("%f", f32), ("%p", pred), ("%q", pred)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0xf0f0f0f0],
   ins "mov" ["b32"] [r "%b", n 0xcccccccc],
   ins "mov" ["b32"] [r "%c", n 0xaaaaaaaa],
   ins "lop3" ["b32"] [r "%x", r "%a", r "%b", r "%c", n 0x40],
   ins "lop3" ["b32"] [r "%y", r "%a", r "%b", r "%c", lutExpr],
   ins "lop3" ["b32"] [r "%a", r "%a", r "%b", r "%c", n 0x96],
   ins "lop3" ["or", "b32"] [pair "%z" "%p", r "%b", r "%b", r "%b", n 0, n 0],
   ins "lop3" ["and", "b32"] [sink "%q", r "%x", n 0, n 0, n 0xff, n 0x100000000],
   ins "lop3" ["b32"] [r "%z", n 1, n 2, n 3, n 0xff] (gd "%p"),
   ins "lop3" ["and", "b32"] [pair "%w" "%p", r "%c", r "%c", r "%c", n 0x80, r "%q"] (gd "%q"),
   ins "lop3" ["b32"] [r "%f", r "%a", r "%b", .const (.f32Bits 0x3F800000), n 0xaa]]

def kernelModule : Module :=
  modOf [kernel (regs.map (fun (name, t) => reg t name) ++ body ++ [ret])]

/-- The registers after the body, run by one thread; nothing if the module is not valid or
a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range regs.length).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨(regs.map (·.2))[k]?.getD b32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0x96969696, some 0xcccccccc, some 0xaaaaaaaa, some 0x40404040,
    some 0x1a1a1a1a, some 0, some 0xaaaaaaaa, some 0x3f800000, some 1, some 1] := by
  decide +kernel

end PTX.Tests.Instructions.Lop3
