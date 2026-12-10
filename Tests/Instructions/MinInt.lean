module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `min` (9.7.1.13)

What the decoder of `PTXLean/Instructions/MinInt.lean` says, with one example for each probe
on integer `min` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `min` is integer `min`; what
the forms compute; when they are there; and a kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/MinIntVectors.lean`, which `scripts/probes/min-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MinInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### What `ptxas` says, and the decoder

`.type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }`, and `{.relu}` with
`.type2 = { .s16x2, .s32, .s8x4 }`; for the packed types "operands d, a and b have type
.b32". The packed types of four quarter words are probed with the target `sm_120f`; the
decoder does not look at the target, the feature table does (below). -/

-- minint-u16
example : verdict (ins "min" ["u16"] [r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- minint-u32
example : verdict (ins "min" ["u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- minint-u64
example : verdict (ins "min" ["u64"] [r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- minint-s16
example : verdict (ins "min" ["s16"] [r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- minint-s32: the example of the section, `min.s32 r0,a,b;`
example : verdict (ins "min" ["s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- minint-s64
example : verdict (ins "min" ["s64"] [r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- minint-u16x2
example : verdict (ins "min" ["u16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-s16x2
example : verdict (ins "min" ["s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-relu-s16x2
example : verdict (ins "min" ["relu", "s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-s16x2-relu: the example of the section, `min.s16x2.relu u,v,w;`: `.relu` after the type
example : verdict (ins "min" ["s16x2", "relu"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-relu-s32
example : verdict (ins "min" ["relu", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- minint-s32-relu
example : verdict (ins "min" ["s32", "relu"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- minint-u8x4: the packed types of four quarter words: PTX 9.2, on sm_120f and higher in its family; the example of the section, `min.u8x4 p, q, r;`
example : verdict (ins "min" ["u8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-s8x4
example : verdict (ins "min" ["s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-relu-s8x4
example : verdict (ins "min" ["relu", "s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-s8x4-relu
example : verdict (ins "min" ["s8x4", "relu"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-u8x4-base-target: TARGET: the decoder accepts them, and the feature table decides
example : verdict (ins "min" ["u8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-relu-s8x4-base-target: TARGET
example : verdict (ins "min" ["relu", "s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minint-relu-u16: `.relu` goes with `.type2` only
example : verdict (ins "min" ["relu", "u16"] [r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- minint-relu-u32
example : verdict (ins "min" ["relu", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-relu-u64
example : verdict (ins "min" ["relu", "u64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- minint-relu-s16
example : verdict (ins "min" ["relu", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- minint-relu-s64
example : verdict (ins "min" ["relu", "s64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- minint-relu-u16x2
example : verdict (ins "min" ["relu", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-u16x2-relu
example : verdict (ins "min" ["u16x2", "relu"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-relu-u8x4
example : verdict (ins "min" ["relu", "u8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-u32-relu
example : verdict (ins "min" ["u32", "relu"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-relu-twice: STRICTER: the syntax has `.relu` once
example : verdict (ins "min" ["relu", "relu", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-relu-around: STRICTER
example : verdict (ins "min" ["relu", "s32", "relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-relu-twice-after: STRICTER
example : verdict (ins "min" ["s32", "relu", "relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-relu-only
example : verdict (ins "min" ["relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-pred-modifier: STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but `.relu`
example : verdict (ins "min" ["pred", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-pred-after: STRICTER
example : verdict (ins "min" ["s32", "pred"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-no-type
example : verdict (ins "min" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-b16
example : verdict (ins "min" ["b16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- minint-b32
example : verdict (ins "min" ["b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-b64
example : verdict (ins "min" ["b64"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- minint-u8
example : verdict (ins "min" ["u8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- minint-s8
example : verdict (ins "min" ["s8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- minint-pred
example : verdict (ins "min" ["pred"] [r "%p", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- minint-u128
example : verdict (ins "min" ["u128"] [r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- minint-b16x2
example : verdict (ins "min" ["b16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-two-types
example : verdict (ins "min" ["u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-type-twice
example : verdict (ins "min" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-sat
example : verdict (ins "min" ["sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-ftz
example : verdict (ins "min" ["ftz", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-rounded
example : verdict (ins "min" ["rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-cc
example : verdict (ins "min" ["cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-nan
example : verdict (ins "min" ["NaN", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-xorsign
example : verdict (ins "min" ["xorsign", "abs", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-float-and-integer
example : verdict (ins "min" ["u32", "f32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-integer-and-half
example : verdict (ins "min" ["f16", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- minint-bits-registers: the operands: a register of an integer or bit-size type of the size (5.2.1)
example : verdict (ins "min" ["u32"] [r "%br", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- minint-signed-unsigned
example : verdict (ins "min" ["s32"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- minint-unsigned-signed-16
example : verdict (ins "min" ["u16"] [r "%sh", r "%bh", r "%h"])
    = .accepted := by decide +kernel
-- minint-relu-unsigned-registers
example : verdict (ins "min" ["relu", "s32"] [r "%r", r "%br", r "%r2"])
    = .accepted := by decide +kernel
-- minint-narrow-source
example : verdict (ins "min" ["u32"] [r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- minint-wide-source
example : verdict (ins "min" ["u32"] [r "%r", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- minint-wide-destination
example : verdict (ins "min" ["u32"] [r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- minint-byte-register
example : verdict (ins "min" ["u16"] [r "%h", r "%b", r "%h"])
    = .invalid := by decide +kernel
-- minint-predicate-source
example : verdict (ins "min" ["u32"] [r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- minint-float-register
example : verdict (ins "min" ["s32"] [r "%s", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- minint-float-destination
example : verdict (ins "min" ["u32"] [r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- minint-double-register
example : verdict (ins "min" ["s64"] [r "%d", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- minint-half-register
example : verdict (ins "min" ["u16"] [r "%h", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- minint-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "min" ["u32"] [r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- minint-half-pair-destination: STRICTER
example : verdict (ins "min" ["s32"] [r "%hx", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-constants
example : verdict (ins "min" ["u32"] [r "%r", n 3, n 5])
    = .accepted := by decide +kernel
-- minint-constant-first
example : verdict (ins "min" ["s64"] [r "%d", neg 7, r "%d"])
    = .accepted := by decide +kernel
-- minint-negative-constant
example : verdict (ins "min" ["u32"] [r "%r", r "%r", neg 1])
    = .accepted := by decide +kernel
-- minint-constant-too-big
example : verdict (ins "min" ["u16"] [r "%h", r "%h", n 70000])
    = .accepted := by decide +kernel
-- minint-relu-constant
example : verdict (ins "min" ["relu", "s32"] [r "%s", r "%s", neg 5])
    = .accepted := by decide +kernel
-- minint-warp-size
example : verdict (ins "min" ["u32"] [r "%r", .const .warpSize, r "%r"])
    = .accepted := by decide +kernel
-- minint-float-constant
example : verdict (ins "min" ["u32"] [r "%r", r "%r", dec 1.0])
    = .invalid := by decide +kernel
-- minint-single-constant
example : verdict (ins "min" ["s32"] [r "%s", r "%s", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- minint-double-constant
example : verdict (ins "min" ["u64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), r "%d"])
    = .invalid := by decide +kernel
-- minint-component-source
example : verdict (ins "min" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- minint-component-destination
example : verdict (ins "min" ["s32"] [sel "%v" 3, r "%s", r "%s"])
    = .accepted := by decide +kernel
-- minint-16-component
example : verdict (ins "min" ["u16"] [sel "%vh" 1, sel "%vh" 0, n 7])
    = .accepted := by decide +kernel
-- minint-64-component
example : verdict (ins "min" ["s64"] [sel "%vd" 0, sel "%vd" 1, r "%d"])
    = .accepted := by decide +kernel
-- minint-bucket
example : verdict (ins "min" ["u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- minint-special-register
example : verdict (ins "min" ["u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- minint-not-predicate
example : verdict (ins "min" ["u32"] [r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- minint-two-operands
example : verdict (ins "min" ["u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- minint-four-operands
example : verdict (ins "min" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- minint-address-operand
example : verdict (ins "min" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- minint-vector-operand
example : verdict (ins "min" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- minint-vector-register
example : verdict (ins "min" ["u32"] [r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- minint-variable
example : verdict (ins "min" ["u64"] [r "%d", r "%d", r "g"])
    = .invalid := by decide +kernel
-- minint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "min" ["u64"] [r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- minint-variable-offset-32: STRICTER
example : verdict (ins "min" ["u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- minint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "min" ["u64"] [r "%d", r "inc", r "%d"])
    = .invalid := by decide +kernel
-- minint-kernel: STRICTER
example : verdict (ins "min" ["u32"] [r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel
-- minint-packed-u32-register: the packed types: "operands d, a and b have type .b32", registers
example : verdict (ins "min" ["u16x2"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- minint-packed-s32-register
example : verdict (ins "min" ["s16x2"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- minint-packed-u32-destination
example : verdict (ins "min" ["u16x2"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-u32-source
example : verdict (ins "min" ["relu", "s16x2"] [r "%br", r "%br", r "%s"])
    = .invalid := by decide +kernel
-- minint-packed-float-register
example : verdict (ins "min" ["u16x2"] [r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-narrow
example : verdict (ins "min" ["s16x2"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-wide
example : verdict (ins "min" ["u16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-constant: a packed type takes no constant
example : verdict (ins "min" ["u16x2"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- minint-packed-two-constants
example : verdict (ins "min" ["s16x2"] [r "%br", n 1, n 2])
    = .invalid := by decide +kernel
-- minint-packed-relu-constant
example : verdict (ins "min" ["relu", "s16x2"] [r "%br", neg 1, r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-warp-size
example : verdict (ins "min" ["s16x2"] [r "%br", r "%br", .const .warpSize])
    = .invalid := by decide +kernel
-- minint-packed-8-constant
example : verdict (ins "min" ["u8x4"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- minint-packed-component
example : verdict (ins "min" ["s16x2"] [sel "%vb" 0, sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- minint-packed-integer-component
example : verdict (ins "min" ["u16x2"] [r "%br", sel "%v" 0, r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-bucket
example : verdict (ins "min" ["u16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-special-register
example : verdict (ins "min" ["u16x2"] [r "%br", r "%laneid", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-half-pair: STRICTER: `.f16x2` registers where the spec has `.b32`
example : verdict (ins "min" ["u16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- minint-packed-half-pair-source: STRICTER
example : verdict (ins "min" ["relu", "s16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- minint-packed-8-half-pair: STRICTER
example : verdict (ins "min" ["s8x4"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- minint-guard
example : verdict (ins "min" ["u32"] [r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- minint-guard-u16: the example of the section, `@p min.u16 h,i,j;`
example : verdict (ins "min" ["u16"] [r "%h", r "%h", r "%h"] (gd "%p"))
    = .accepted := by decide +kernel
-- minint-guard-negated
example : verdict (ins "min" ["relu", "s32"] [r "%s", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- minint-guard-packed
example : verdict (ins "min" ["s16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- minint-guard-component-source
example : verdict (ins "min" ["s32"] [r "%s", sel "%v" 0, r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- minint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/min.py`).
example : verdict (ins "min" ["u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- minint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "min" ["s32"] [sel "%v" 0, r "%s", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- minint-guard-packed-component: DEVICE: D1
example : verdict (ins "min" ["relu", "s16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- minint-guard-64-component: DEVICE: D1
example : verdict (ins "min" ["u64"] [sel "%vd" 1, r "%d", r "%d"] (gd "%p"))
    = .undefined := by decide +kernel
-- minint-guard-not-ptx: the operands and `.relu` are checked before the guard
example : verdict (ins "min" ["u32"] [sel "%v" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- minint-guard-relu-not-ptx
example : verdict (ins "min" ["relu", "u32"] [sel "%v" 1, r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- minint-f32: the other instructions with the opcode: floating point (9.7.3.11,
-- `Instructions/MinFloat.lean`), half precision (9.7.4.7), which no file defines yet
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minint-f64
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- minint-nan-f32
example : verdict (ins "min" ["NaN", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minint-f16: PART
example : verdict (ins "min" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- minint-bf16x2: PART
example : verdict (ins "min" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- minint-relu-f32: not PTX, for the decoder of floating-point `min`
example : verdict (ins "min" ["relu", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minint-relu-f16x2: COARSE: not PTX, and not seen as that until a file defines half-precision `min`
example : verdict (ins "min" ["relu", "f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .undefined := by decide +kernel

/-! ### Which `min` is integer `min`

A `min` that names an integer type, scalar or packed, or no floating-point type. One that
names a floating-point type and no integer type is floating-point or half-precision `min`
(9.7.3.11, `Instructions/MinFloat.lean`; 9.7.4.7, which no file defines yet). -/

open PTX.Instructions in
example : ([["u32"], ["relu", "s32"], ["s16x2", "relu"], ["u8x4"], ["b32"], [], ["relu"],
      ["sat", "s32"], ["u32", "f32"], ["f16", "s16"], ["f32"], ["NaN", "f32"], ["f64"],
      ["relu", "f32"], ["ftz", "f16x2"], ["bf16x2"], ["xorsign", "abs", "bf16"]].map fun mods =>
        MinInt.claims { opcode := "min", mods })
    = [true, true, true, true, true, true, true, true, true, true, false, false, false, false,
       false, false, false] := by decide +kernel
open PTX.Instructions in
example : (MinInt.claims { opcode := "max", mods := ["u32"] },
    MinInt.claims { opcode := "vmin", mods := ["u32", "u32", "u32"] }) = (false, false) := by
  decide +kernel

/-! ### What the forms compute

`d = (a < b) ? a : b`, "signed and unsigned differ"; for a packed type each element
alone, `d[i] = (iA[i] < iB[i]) ? iA[i] : iB[i]`; `.relu` "clamps the result to 0 if
negative". -/

/-- The value of `min{.relu}.t` for two operands. -/
def value (relu : Bool) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.MinInt.value relu t x y

-- The type says whether the comparison is signed: `0xffffffff` is -1 for `.s32`, and the
-- largest number for `.u32`.
example : (value false s32 (0xffffffff : BitVec 32) 5, value false u32 (0xffffffff : BitVec 32) 5,
    value false s16 (0x8000 : BitVec 16) 0x7fff, value false u16 (0x8000 : BitVec 16) 0x7fff,
    value false s64 (0x8000000000000000 : BitVec 64) 0, value false u64 (0x8000000000000000 : BitVec 64) 0)
    = (0xffffffff, 5, 0x8000, 0x7fff, 0x8000000000000000, 0) := by decide +kernel
-- Equal operands give their value; the order of the operands does not matter.
example : (value false u32 (7 : BitVec 32) 7, value false s64 (3 : BitVec 64) 0xfffffffffffffffe,
    value false s64 (0xfffffffffffffffe : BitVec 64) 3, value false u16 (0xffff : BitVec 16) 0xfffe)
    = (7, 0xfffffffffffffffe, 0xfffffffffffffffe, 0xfffe) := by decide +kernel
-- `.relu.s32`: the minimum, and 0 where it is negative.
example : (value true s32 (0xffffffff : BitVec 32) 5, value true s32 (7 : BitVec 32) 5,
    value true s32 (0x80000000 : BitVec 32) 0x7fffffff, value true s32 (0 : BitVec 32) 0x7fffffff)
    = (0, 5, 0, 0) := by decide +kernel

-- The packed types: each element alone, signed for `.s16x2` and `.s8x4`.
example : (value false s16x2 (0x7fff8000 : BitVec 32) 0x00010001,
    value false u16x2 (0x7fff8000 : BitVec 32) 0x00010001,
    value true s16x2 (0x7fff8000 : BitVec 32) 0x00010001,
    value false s16x2 (0xffff0005 : BitVec 32) 0x0003fff0,
    value true s16x2 (0xffff0005 : BitVec 32) 0x0003fff0)
    = (0x00018000, 0x00010001, 0x00010000, 0xfffffff0, 0) := by decide +kernel
example : (value false s8x4 (0x0000807f : BitVec 32) 0x00007f80,
    value false u8x4 (0x0000807f : BitVec 32) 0x00007f80,
    value true s8x4 (0x01ff807f : BitVec 32) 0x02fe7f80,
    value false s8x4 (0x01ff807f : BitVec 32) 0x02fe7f80,
    value false u8x4 (0xff7f8001 : BitVec 32) 0x017f80ff)
    = (0x00008080, 0x00007f7f, 0x01000000, 0x01fe8080, 0x017f8001) := by decide +kernel
-- No element reaches into the next: the smallest in each.
example : (value false u8x4 (0x00ff00ff : BitVec 32) 0xff00ff00,
    value false u16x2 (0x0000ffff : BitVec 32) 0xffff0000)
    = (0, 0) := by decide +kernel

/-! ### Availability

"min.u16x2, min{.relu}.s16x2 and min.relu.s32 introduced in PTX ISA version 8.0" and
"require sm_90 or higher"; "min.u8x4, min{.relu}.s8x4 introduced in PTX ISA version 9.2"
and "supported on following family-specific architectures: sm_107f or higher in the same
family, sm_120f or higher in the same family"; the rest "introduced in PTX ISA version
1.0", "supported on all target architectures". Here with the feature table of the
instruction set (`PTXLean/Instructions/Features.lean`). An architecture-specific target has
the features of its family (`TargetRule.family`), as `ptxas` has it (`scripts/probes/min.py`
asks it the eight forms under sixteen pairs of version and target). The family of `sm_107f`
is from the spec only: this `ptxas` does not know the target, which is one from PTX 9.4. -/

open PTX.Instructions in
example : (MinInt.features ⟨false, ⟨u32, .bucket, .bucket, .bucket⟩⟩,
    MinInt.features ⟨true, ⟨s32, .bucket, .bucket, .bucket⟩⟩,
    MinInt.features ⟨false, ⟨u16x2, .bucket, .bucket, .bucket⟩⟩,
    MinInt.features ⟨true, ⟨s16x2, .bucket, .bucket, .bucket⟩⟩,
    MinInt.features ⟨true, ⟨s8x4, .bucket, .bucket, .bucket⟩⟩)
    = ([⟨".u32"⟩], [⟨".s32"⟩, ⟨"min.relu"⟩], [⟨".u16x2"⟩, ⟨"min.u16x2"⟩],
       [⟨".s16x2"⟩, ⟨"min.s16x2"⟩, ⟨"min.relu"⟩], [⟨".s8x4"⟩, ⟨"min.s8x4"⟩, ⟨"min.relu"⟩]) := by
  decide +kernel
-- The feature table has the five features.
open PTX.Instructions in
example : ([MinMax.packedFeature .min u16x2, MinMax.packedFeature .min s16x2,
    MinMax.packedFeature .min u8x4, MinMax.packedFeature .min s8x4, MinMax.reluFeature .min].all
      fun f => (PTX.Instructions.table f).isSome) = true := by decide +kernel

/-- A kernel with one `min` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg s32 "%s",
        ins "min" mods (if mods.contains "s32" then [r "%s", r "%s", r "%s"]
                        else [r "%x", r "%x", r "%x"]), ret]] version
      with target := { arch } }).toOption.isSome

/-- The forms of PTX 8.0 and `sm_90`. -/
def forms80 : List (List String) := [["u16x2"], ["s16x2"], ["relu", "s16x2"], ["relu", "s32"]]

/-- The forms of PTX 9.2 and the families. -/
def forms92 : List (List String) := [["u8x4"], ["s8x4"], ["relu", "s8x4"], ["s8x4", "relu"]]

-- PTX 8.0 and `sm_90` or higher, `sm_90a` among them.
example : ([(⟨8, 0⟩, ⟨90, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨8, 8⟩, ⟨120, .f⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 2⟩, ⟨100, .f⟩)].map fun (v, a) => forms80.map (validOn v a))
    = List.replicate 5 [true, true, true, true] := by decide +kernel
-- Not before PTX 8.0, and not below `sm_90`.
example : ([(⟨7, 8⟩, ⟨90, .base⟩), (⟨8, 0⟩, ⟨89, .base⟩), (⟨8, 0⟩, ⟨80, .base⟩),
      (⟨9, 2⟩, ⟨75, .base⟩)].map fun (v, a) => forms80.map (validOn v a))
    = List.replicate 4 [false, false, false, false] := by decide +kernel
-- PTX 9.2: `sm_120f`, `sm_120a`, `sm_121f` and `sm_121a`.
example : ([⟨120, .f⟩, ⟨120, .a⟩, ⟨121, .f⟩, ⟨121, .a⟩].map fun a => forms92.map (validOn ⟨9, 2⟩ a))
    = List.replicate 4 [true, true, true, true] := by decide +kernel
-- Not `sm_120` and `sm_121`, not the other families, and not before PTX 9.2.
example : ([(⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 2⟩, ⟨121, .base⟩), (⟨9, 2⟩, ⟨100, .f⟩),
      (⟨9, 2⟩, ⟨110, .f⟩), (⟨9, 2⟩, ⟨90, .base⟩), (⟨9, 1⟩, ⟨120, .f⟩), (⟨8, 8⟩, ⟨120, .f⟩)].map
        fun (v, a) => forms92.map (validOn v a))
    = List.replicate 7 [false, false, false, false] := by decide +kernel
-- `sm_107f` (a target from PTX 9.4) and `sm_107a`, and not `sm_107`.
example : (validOn ⟨9, 4⟩ ⟨107, .f⟩ ["u8x4"], validOn ⟨9, 5⟩ ⟨107, .a⟩ ["relu", "s8x4"],
    validOn ⟨9, 5⟩ ⟨107, .base⟩ ["s8x4"])
    = (true, true, false) := by decide +kernel
-- The other forms need no such target and no such version.
example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      [["u32"], ["s32"]].map (validOn v a))
    = List.replicate 3 [true, true] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, 5
2  min.s32 %c, %a, %b             // -1
3  min.u32 %d, %a, %b             // 5
4  min.relu.s32 %e, %a, %b        // -1, clamped to 0
5  mov.b32 %f, 0x7fff8000
6  mov.b32 %g, 0x00010001
7  min.s16x2 %h, %f, %g           // 0x0001 and 0x8000
8  min.s16x2.relu %i, %f, %g      // 0x0001 and 0
9  min.u32 %b, %b, -1             // the destination is a source: 5
10 setp.eq.u32 %q, %d, 5          // true
11 @!%q min.u32 %d, %d, 0         // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg s32 "%e", reg b32 "%f",
   reg b32 "%g", reg b32 "%h", reg b32 "%i", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", n 5],
   ins "min" ["s32"] [r "%c", r "%a", r "%b"],
   ins "min" ["u32"] [r "%d", r "%a", r "%b"],
   ins "min" ["relu", "s32"] [r "%e", r "%a", r "%b"],
   ins "mov" ["b32"] [r "%f", n 0x7fff8000], ins "mov" ["b32"] [r "%g", n 0x00010001],
   ins "min" ["s16x2"] [r "%h", r "%f", r "%g"],
   ins "min" ["s16x2", "relu"] [r "%i", r "%f", r "%g"],
   ins "min" ["u32"] [r "%b", r "%b", neg 1],
   ins "setp" ["eq", "u32"] [r "%q", r "%d", n 5],
   ins "min" ["u32"] [r "%d", r "%d", n 0] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 8 (`%a` to `%i`) after the body, run by one thread; nothing if the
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
          (th.readReg ⟨k, ⟨[u32, s32, s32, u32, s32, b32, b32, b32, b32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0xffffffff, some 5, some 0xffffffff, some 5, some 0,
    some 0x7fff8000, some 0x00010001, some 0x00018000, some 0x00010000] := by
  decide +kernel

-- The module is not valid for `sm_89`: `min.s16x2` and `.relu` need `sm_90`.
example : (PTX.Instructions.checkModule (modOf [kernel (regs ++ body ++ [ret])] (sm := 89))).toOption.isSome
    = false := by decide +kernel

end PTX.Tests.Instructions.MinInt
