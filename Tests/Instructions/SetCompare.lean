module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `set`

What the decoder of `PTXLean/Instructions/SetCompare.lean` says, with one example for each
probe on `set` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what `set` writes, also where it
agrees with `setp`; the packed types; and from which version and on which targets the forms
are there.
-/

namespace PTX.Tests.Instructions.SetCompare

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions


/-! ### Set: the types -/

-- set-u32-u32
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-dtype-s32
example : verdict (ins "set" ["lt", "s32", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- set-dtype-f32
example : verdict (ins "set" ["lt", "f32", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- set-b16
example : verdict (ins "set" ["eq", "u32", "b16"] [r "%r", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- set-b32
example : verdict (ins "set" ["ne", "u32", "b32"] [r "%r", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- set-b64
example : verdict (ins "set" ["eq", "s32", "b64"] [r "%s", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- set-u16
example : verdict (ins "set" ["hi", "u32", "u16"] [r "%r", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- set-u64
example : verdict (ins "set" ["lo", "f32", "u64"] [r "%f", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- set-s16
example : verdict (ins "set" ["ge", "s32", "s16"] [r "%s", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- set-s64
example : verdict (ins "set" ["lt", "u32", "s64"] [r "%r", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- set-f64
example : verdict (ins "set" ["nan", "u32", "f64"] [r "%r", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- set-u8
example : verdict (ins "set" ["eq", "u32", "u8"] [r "%r", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- set-pred-type
example : verdict (ins "set" ["eq", "u32", "pred"] [r "%r", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- set-b128
example : verdict (ins "set" ["eq", "u32", "b128"] [r "%r", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- set-dtype-b32
example : verdict (ins "set" ["eq", "b32", "u32"] [r "%br", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dtype-u64
example : verdict (ins "set" ["eq", "u64", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dtype-f64
example : verdict (ins "set" ["eq", "f64", "u32"] [r "%fd", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dtype-u16: `.u16` is a destination type of half-precision `set` only, with `.f16` or `.bf16`
example : verdict (ins "set" ["eq", "u16", "u32"] [r "%h", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-one-type
example : verdict (ins "set" ["lt", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-three-types
example : verdict (ins "set" ["lt", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Set: comparisons -/

-- set-lt-b32
example : verdict (ins "set" ["lt", "u32", "b32"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- set-lo-s32
example : verdict (ins "set" ["lo", "u32", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- set-lo-f32
example : verdict (ins "set" ["lo", "u32", "f32"] [r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- set-equ-u32
example : verdict (ins "set" ["equ", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-num-f64
example : verdict (ins "set" ["num", "f32", "f64"] [r "%f", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- set-no-cmp
example : verdict (ins "set" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-two-cmps
example : verdict (ins "set" ["lt", "gt", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-ftz-f32
example : verdict (ins "set" ["lt", "ftz", "u32", "f32"] [r "%r", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- set-ftz-f64
example : verdict (ins "set" ["lt", "ftz", "u32", "f64"] [r "%r", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- set-ftz-u32
example : verdict (ins "set" ["eq", "ftz", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-ftz-twice
example : verdict (ins "set" ["lt", "ftz", "ftz", "f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- set-rn
example : verdict (ins "set" ["lt", "rn", "u32", "f32"] [r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- set-sat
example : verdict (ins "set" ["lt", "sat", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Set: the order of the modifiers, set.CmpOp.BoolOp{.ftz}.dtype.stype -/

-- set-bool-first: STRICTER
example : verdict (ins "set" ["and", "lt", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- set-type-first: STRICTER
example : verdict (ins "set" ["u32", "lt", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-ftz-first: STRICTER
example : verdict (ins "set" ["ftz", "lt", "u32", "f32"] [r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- set-ftz-before-bool: STRICTER
example : verdict (ins "set" ["lt", "ftz", "and", "u32", "f32"] [r "%r", r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- set-ftz-last: STRICTER
example : verdict (ins "set" ["lt", "u32", "f32", "ftz"] [r "%r", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- set-bool-after-type: STRICTER
example : verdict (ins "set" ["lt", "u32", "and", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- set-pred-mod: STRICTER: the syntax has no `.pred` among the modifiers
example : verdict (ins "set" ["lt", "pred", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Set: the Boolean operators and the third source -/

-- set-and
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .accepted := by decide +kernel
-- set-or
example : verdict (ins "set" ["lt", "or", "s32", "u32"] [r "%s", r "%r", r "%r2", r "%p"])
    = .accepted := by decide +kernel
-- set-xor
example : verdict (ins "set" ["lt", "xor", "f32", "u32"] [r "%f", r "%r", r "%r2", .atom (.not "%p")])
    = .accepted := by decide +kernel
-- set-two-bools
example : verdict (ins "set" ["lt", "and", "or", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- set-bool-no-c
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-c-no-bool
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- set-not-c-no-bool
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%r", r "%r2", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- set-c-u32
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- set-c-var-offset
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- set-c-float
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", dec (3/2)])
    = .invalid := by decide +kernel
-- set-c-sreg
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", sel "%tid" 0])
    = .invalid := by decide +kernel
-- set-five-operands
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- set-c-const-zero
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", n 0])
    = .accepted := by decide +kernel
-- set-c-const-32
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", n 0xffffffff])
    = .accepted := by decide +kernel
-- set-c-const-low-bits
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", n 0x100000001])
    = .accepted := by decide +kernel
-- set-c-const-high-only: DEVICE: D4, true by the spec and false on the device
example : verdict (ins "set" ["lt", "and", "u32", "u32"] [r "%r", r "%r", r "%r2", n 0x100000000])
    = .undefined := by decide +kernel
-- set-c-const-high-negative: DEVICE: D4
example : verdict (ins "set" ["lt", "or", "u32", "u32"] [r "%r", r "%r", r "%r2", neg 0x100000000])
    = .undefined := by decide +kernel

/-! ### Set: the destination -/

-- set-dst-b32
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%br", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-dst-s32
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%s", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-dst-f32-int
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%f", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-b32-f32
example : verdict (ins "set" ["eq", "f32", "u32"] [r "%br", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-dst-u32-f32
example : verdict (ins "set" ["eq", "f32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-wide: a register wider than the destination type is not a destination (5.2.1)
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-wide-b64
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%bd", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-f64
example : verdict (ins "set" ["eq", "f32", "u32"] [r "%fd", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-narrow
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%h", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-pred
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-bucket
example : verdict (ins "set" ["eq", "u32", "u32"] [.atom .bucket, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-comp
example : verdict (ins "set" ["eq", "u32", "u32"] [sel "%v" 0, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-dst-comp-f32
example : verdict (ins "set" ["eq", "f32", "u32"] [sel "%vf" 1, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-dst-vector
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%w", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-f16x2: STRICTER: `.f16x2` is not compatible with `.s32` (5.2.1)
example : verdict (ins "set" ["eq", "s32", "u32"] [r "%hx", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-dst-f16x2-f32
example : verdict (ins "set" ["eq", "f32", "f32"] [r "%hx", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- set-two-operands
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### Set: the sources -/

-- set-const
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", n 5, r "%r2"])
    = .accepted := by decide +kernel
-- set-consts
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", n 3, n 5])
    = .accepted := by decide +kernel
-- set-hexfloat
example : verdict (ins "set" ["lt", "u32", "f32"] [r "%r", .const (.f32Bits 0x3f800000), r "%f"])
    = .accepted := by decide +kernel
-- set-double-const-f32
example : verdict (ins "set" ["eq", "u32", "f32"] [r "%r", .const (.f64Bits 0x3ff0000000000000), r "%f"])
    = .accepted := by decide +kernel
-- set-decimal-f64
example : verdict (ins "set" ["lt", "f32", "f64"] [r "%f", dec (3/2), r "%fd"])
    = .accepted := by decide +kernel
-- set-single-const-f64: STRICTER: a single-precision constant where `.f64` is expected
example : verdict (ins "set" ["lt", "f32", "f64"] [r "%f", .const (.f32Bits 0x3f800000), r "%fd"])
    = .invalid := by decide +kernel
-- set-float-const-u32
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%r", .const (.f32Bits 0x3f800000), r "%r2"])
    = .invalid := by decide +kernel
-- set-float-const-b32
example : verdict (ins "set" ["eq", "u32", "b32"] [r "%r", .const (.f32Bits 0x3f800000), r "%br"])
    = .accepted := by decide +kernel
-- set-int-const-f32
example : verdict (ins "set" ["lt", "u32", "f32"] [r "%r", r "%f", n 1])
    = .invalid := by decide +kernel
-- set-src-f16x2: STRICTER: `.f16x2` is not compatible with `.u32` (5.2.1)
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- set-src-b32-f32
example : verdict (ins "set" ["lt", "u32", "f32"] [r "%r", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- set-src-u32-f32
example : verdict (ins "set" ["lt", "u32", "f32"] [r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- set-src-f32-u32
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- set-src-narrow
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%h", r "%r2"])
    = .invalid := by decide +kernel
-- set-src-comp
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", sel "%v" 0, r "%r2"])
    = .accepted := by decide +kernel
-- set-sreg
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", sel "%tid" 0, r "%r2"])
    = .invalid := by decide +kernel
-- set-vector
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%w", r "%r2"])
    = .invalid := by decide +kernel
-- set-var
example : verdict (ins "set" ["lt", "u32", "u64"] [r "%r", r "g", r "%d"])
    = .invalid := by decide +kernel
-- set-var-offset: STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r2"])
    = .invalid := by decide +kernel
-- set-func: STRICTER: a function name is an operand of `call` and `mov` (6.4.4)
example : verdict (ins "set" ["lt", "u32", "u64"] [r "%r", r "inc", r "%d"])
    = .invalid := by decide +kernel
-- set-kernel: STRICTER
example : verdict (ins "set" ["eq", "u32", "u64"] [r "%r", r "k", r "%d"])
    = .invalid := by decide +kernel

/-! ### Set: guards -/

-- set-guarded
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%r", r "%r", r "%r2"] (gd "%p"))
    = .accepted := by decide +kernel
-- set-guarded-negated
example : verdict (ins "set" ["lt", "s32", "s64"] [r "%s", r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- set-guarded-f32: DEVICE: D27, the destination type `.f32`
example : verdict (ins "set" ["lt", "f32", "u32"] [r "%f", r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- set-guarded-f32-f64: DEVICE: D27
example : verdict (ins "set" ["lt", "f32", "f64"] [r "%br", r "%fd", r "%fd"] (gd "%p" true))
    = .undefined := by decide +kernel
-- set-guarded-u16: DEVICE: D27, a 16-bit source type
example : verdict (ins "set" ["lt", "u32", "u16"] [r "%r", r "%h", r "%h"] (gd "%p"))
    = .undefined := by decide +kernel
-- set-guarded-b16: DEVICE: D27
example : verdict (ins "set" ["eq", "s32", "b16"] [r "%s", r "%bh", r "%bh"] (gd "%p"))
    = .undefined := by decide +kernel
-- set-guarded-comp: DEVICE: D1
example : verdict (ins "set" ["lt", "u32", "u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- set-guarded-invalid: a form that is not PTX is invalid under a guard too
example : verdict (ins "set" ["lt", "u32", "u32"] [r "%d", r "%r", r "%r2"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### Set: the examples of the section -/

-- set-example-and: DEVICE: D27, a guard with the destination type `.f32`
example : verdict (ins "set" ["lt", "and", "f32", "s32"] [r "%f", r "%s", r "%s", r "%p2"] (gd "%p"))
    = .undefined := by decide +kernel
-- set-example-eq
example : verdict (ins "set" ["eq", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-example-packed: TARGET: from PTX 9.4 on `sm_107f` (9.7.7.1); this ptxas takes `.version 9.2` at most. The decoder accepts it and names the feature `set.s16x2`
example : verdict (ins "set" ["ge", "s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel

/-! ### Set: the packed types, from PTX 9.4 on sm_107f, which this ptxas does not know -/

-- set-packed-u16x2: TARGET
example : verdict (ins "set" ["lt", "u16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- set-packed-u8x4: TARGET
example : verdict (ins "set" ["hs", "u8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- set-packed-s8x4: TARGET
example : verdict (ins "set" ["ne", "s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- set-packed-comp: TARGET
example : verdict (ins "set" ["lt", "u16x2"] [sel "%vb" 0, sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- set-packed-lo-s16x2: `lo`, `ls`, `hi`, `hs` are for unsigned values (Integer Notes)
example : verdict (ins "set" ["lo", "s16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- set-packed-ltu
example : verdict (ins "set" ["ltu", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- set-packed-ftz
example : verdict (ins "set" ["lt", "ftz", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- set-packed-bool
example : verdict (ins "set" ["lt", "and", "u16x2"] [r "%br", r "%br", r "%br", r "%p"])
    = .invalid := by decide +kernel
-- set-packed-dtype
example : verdict (ins "set" ["ge", "u32", "s16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- set-packed-type-first
example : verdict (ins "set" ["u16x2", "lt"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- set-packed-u32-reg: "all operands must be of type .b32"
example : verdict (ins "set" ["lt", "u16x2"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-packed-constant: TARGET. A constant is an operand of type `.b32` (4.5), read as its
-- 32-bit value; from the text only (`ptxas` refuses a constant with `add.u16x2`,
-- addp-constant, and does not know the packed `set`)
example : verdict (ins "set" ["lt", "u16x2"] [r "%br", r "%br", n 1])
    = .accepted := by decide +kernel
-- set-packed-constants
example : verdict (ins "set" ["ge", "s8x4"] [r "%br", neg 1, .const (.f32Bits 0x3f800000)])
    = .accepted := by decide +kernel
-- A constant is not a destination, and a register of another type is not a source.
example : verdict (ins "set" ["lt", "u16x2"] [n 1, r "%br", r "%br"])
    = .invalid := by decide +kernel
example : verdict (ins "set" ["lt", "u16x2"] [r "%br", r "%r", n 1])
    = .invalid := by decide +kernel
-- set-packed-guarded-comp: TARGET; under a guard a component is not defined (D1)
example : verdict (ins "set" ["lt", "u16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel

/-! ### Set: half precision (9.7.8.1)

Decided by the decoder of `PTXLean/Instructions/SetHalf.lean`; its own cases are in
`Tests/Instructions/SetHalf.lean`. -/

-- set-half-f16-dtype
example : verdict (ins "set" ["eq", "f16", "u32"] [r "%fh", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- set-half-u32-f16
example : verdict (ins "set" ["eq", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- set-half-u16-f16
example : verdict (ins "set" ["eq", "u16", "f16"] [r "%h", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- set-half-f16x2
example : verdict (ins "set" ["eq", "f16x2", "f16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- set-half-ftz
example : verdict (ins "set" ["lt", "ftz", "u32", "f16"] [r "%r", r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- set-half-and
example : verdict (ins "set" ["eq", "and", "u32", "f16"] [r "%r", r "%fh", r "%fh", .atom (.not "%p")])
    = .accepted := by decide +kernel
-- set-half-f32-f16
example : verdict (ins "set" ["eq", "f32", "f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- set-half-const
example : verdict (ins "set" ["eq", "u32", "f16"] [r "%r", r "%fh", dec 1])
    = .invalid := by decide +kernel
-- set-half-u32-reg
example : verdict (ins "set" ["eq", "u32", "f16"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- set-half-lo: STRICTER: the comparisons of 9.7.8.1 are those for floating point
example : verdict (ins "set" ["lo", "f16", "u32"] [r "%fh", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### What `set` writes

"If this result is True, 1.0f is written for floating-point destination types, and
0xffffffff is written for integer destination types. Otherwise, 0x00000000 is written." -/

open PTX.Instructions.SetCompare in
section

example : (value u32 true, value s32 true, value f32 true) =
    (0xffffffff, 0xffffffff, 0x3f800000) := by decide +kernel
example : (value u32 false, value s32 false, value f32 false) = (0, 0, 0) := by
  decide +kernel

/-- `set.cmp{.op}{.ftz}.dt.st` with operands that do not matter for its result. -/
def f (cmp : PTX.Instructions.Setp.Cmp) (op : Option PTX.Instructions.Setp.BoolOp) (ftz : Bool)
    (dt st : DataType) : Form :=
  ⟨cmp, ftz, dt, st, .bucket, .bucket, .bucket, op.map (·, .bucket)⟩

-- Signed and unsigned: `0xffffffff` is -1 as `.s32` and the largest `.u32`.
example : value s32 (result (f .lt none false s32 s32) (0xffffffff : BitVec 32) 1 false) = 0xffffffff := by
  decide +kernel
example : value s32 (result (f .lt none false s32 u32) (0xffffffff : BitVec 32) 1 false) = 0 := by
  decide +kernel
-- A NaN: an ordered comparison is false, an unordered one true, also with `.f32` as the
-- destination type.
example : value f32 (result (f .eq none false f32 f32) (0x7fc00000 : BitVec 32) 0x7fc00000 false) = 0 := by
  decide +kernel
example : value f32 (result (f .neu none false f32 f32) (0x7fc00000 : BitVec 32) 0x7fc00000 false)
    = 0x3f800000 := by decide +kernel
-- `.ftz`: the smallest subnormal number is above zero, and with `.ftz` it is zero.
example : value u32 (result (f .gt none false u32 f32) (0x00000001 : BitVec 32) 0 false) = 0xffffffff := by
  decide +kernel
example : value u32 (result (f .gt none true u32 f32) (0x00000001 : BitVec 32) 0 false) = 0 := by
  decide +kernel
-- The Boolean operators: `BoolOp(t, c)`. With `.xor` and `c` true a comparison that holds
-- gives 0.
example : value u32 (result (f .lt (some .and) false u32 u64) (1 : BitVec 64) 2 false) = 0 := by
  decide +kernel
example : value u32 (result (f .lt (some .or) false u32 u64) (2 : BitVec 64) 1 true) = 0xffffffff := by
  decide +kernel
example : value u32 (result (f .lt (some .xor) false u32 u64) (1 : BitVec 64) 2 true) = 0 := by
  decide +kernel
-- Without a Boolean operator the third value is not read.
example : result (f .lt none false u32 u32) (1 : BitVec 32) 2 false = result (f .lt none false u32 u32) (1 : BitVec 32) 2 true := by
  decide +kernel

-- `set` and `setp`: the result of `set` is the first result of the `setp` with the same
-- comparison, `.ftz`, type and sources (`result_eq_setp`), and what `set` writes is all
-- ones or 1.0 exactly where that is true (`value_eq_true_iff_setp`).
example (x y : BitVec 32) (c : Bool) :
    result (f .ltu (some .xor) true f32 f32) x y c =
      (PTX.Instructions.Setp.results (f .ltu (some .xor) true f32 f32).toSetp x y c).1 :=
  result_eq_setp (f .ltu (some .xor) true f32 f32) x y c
example (x y : BitVec 16) (c : Bool) :
    value s32 (result (f .lt (some .or) false s32 s16) x y c) = value s32 true ↔
      (PTX.Instructions.Setp.results (f .lt (some .or) false s32 s16).toSetp x y c).1 = true :=
  value_eq_true_iff_setp (f .lt (some .or) false s32 s16) (by decide) x y c

end

/-! ### The packed types

"For .u16x2, .s16x2 instruction types, forms input vectors by half word values from source
operands. Half-word operands are then compared in parallel. If the result is True, 0xffff
is written to the destination register at a bit-position corresponding to input half word
values. Otherwise, 0x0000 is written"; the same with quarter words and 0xff for `.u8x4`
and `.s8x4`. From the text of the spec only: the `ptxas` at hand does not know them. -/

open PTX.Instructions.SetCompare in
section

-- The low half word: 1 < 2; the high one: 0xffff is -1 as `.s16x2` and the largest `.u16x2`.
example : lanes .lt u16x2 (0xffff0001 : BitVec 32) 0x00010002 = 0x0000ffff := by decide +kernel
example : lanes .lt s16x2 (0xffff0001 : BitVec 32) 0x00010002 = 0xffffffff := by decide +kernel
example : lanes .hi u16x2 (0xffff0001 : BitVec 32) 0x00010002 = 0xffff0000 := by decide +kernel
-- Quarter words: each one alone.
example : lanes .ge s8x4 (0x80ff017f : BitVec 32) 0x7f0001ff = 0x0000ffff := by decide +kernel
example : lanes .ge u8x4 (0x80ff017f : BitVec 32) 0x7f0001ff = 0xffffff00 := by decide +kernel
example : lanes .eq u8x4 (0x12345678 : BitVec 32) 0x12005600 = 0xff00ff00 := by decide +kernel
example : lanes .ne s16x2 (0x12345678 : BitVec 32) 0x12345678 = 0 := by decide +kernel
-- `set.lt.u16x2 d, 0, 1`: a constant is its 32-bit value, `0x00000001`: `0 < 1` in the low
-- half word, `0 < 0` in the high one.
example : lanes .lt u16x2 (0 : BitVec 32) 1 = 0x0000ffff := by decide +kernel

end

/-! ### Availability

"Introduced in PTX ISA version 1.0", "set with .f64 source type requires sm_13 or higher":
a form names its two types, and nothing else. "set with .u8x4, .s8x4, .u16x2, .s16x2
introduced in PTX ISA version 9.4", "supported on following family-specific
architectures: sm_107f or higher in the same family": a packed form names its feature,
`set.u16x2` and so on (`Instructions/Features.lean`). -/

open PTX.Instructions in
example : (SetCompare.features ⟨.lt, true, f32, f32, .bucket, .bucket, .bucket, none⟩,
    SetCompare.features ⟨.nan, false, u32, f64, .bucket, .bucket, .bucket, some (.xor, .bucket)⟩,
    SetCompare.packedFeatures ⟨.lt, u8x4, .bucket, .bucket, .bucket⟩)
    = ([⟨".f32"⟩], [⟨".f64"⟩, ⟨".u32"⟩], [⟨"set.u8x4"⟩]) := by decide +kernel

/-- A kernel with one `set` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) (dt st : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg pred "%p", reg dt "%d", reg st "%x",
        ins "set" mods ([r "%d", r "%x", r "%x"] ++ (if mods.length > 3 then [r "%p"] else [])),
        ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨75, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 5⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lt", "s32", "s16"] s32 s16, validOn v a ["ltu", "or", "f32", "f64"] f32 f64,
       validOn v a ["gt", "and", "ftz", "u32", "f32"] u32 f32))
    = List.replicate 3 (true, true, true) := by decide +kernel

-- The packed types: from PTX 9.4, on `sm_107f` and the higher targets of its family; not
-- with PTX 9.2 or 9.3, not on `sm_107` without the suffix, and not in another family.
example : (validOn ⟨9, 4⟩ ⟨107, .f⟩ ["lt", "u16x2"] b32 b32,
    validOn ⟨9, 5⟩ ⟨107, .a⟩ ["ge", "s8x4"] b32 b32,
    validOn ⟨9, 3⟩ ⟨107, .f⟩ ["lt", "u16x2"] b32 b32,
    validOn ⟨9, 4⟩ ⟨107, .base⟩ ["lt", "u16x2"] b32 b32,
    validOn ⟨9, 4⟩ ⟨120, .f⟩ ["lt", "u16x2"] b32 b32,
    validOn ⟨9, 2⟩ ⟨120, .base⟩ ["eq", "s16x2"] b32 b32)
    = (true, true, false, false, false, false) := by decide +kernel

end PTX.Tests.Instructions.SetCompare
