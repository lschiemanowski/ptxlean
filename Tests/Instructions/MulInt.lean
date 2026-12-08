module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `mul` (9.7.1.3)

What the decoder of `PTXLean/Instructions/MulInt.lean` says, with one example for each probe
on integer `mul` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `mul` is integer `mul`; what
the forms compute; and a kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/MulIntVectors.lean`, which `scripts/probes/mul-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MulInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modes and types

`.mode = { .hi, .lo, .wide }` and `.type = { .u16, .u32, .u64, .s16, .s32, .s64 }`, a mode and then a type; `.wide` "is supported only for 16- and 32-bit integer types". -/

-- mulint-hi-u16
example : verdict (ins "mul" ["hi", "u16"] [r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- mulint-hi-u32
example : verdict (ins "mul" ["hi", "u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mulint-hi-u64
example : verdict (ins "mul" ["hi", "u64"] [r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- mulint-hi-s16
example : verdict (ins "mul" ["hi", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- mulint-hi-s32
example : verdict (ins "mul" ["hi", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mulint-hi-s64
example : verdict (ins "mul" ["hi", "s64"] [r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- mulint-lo-u16
example : verdict (ins "mul" ["lo", "u16"] [r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- mulint-lo-u32
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mulint-lo-u64
example : verdict (ins "mul" ["lo", "u64"] [r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- mulint-lo-s16: the example of the section, `mul.lo.s16 fa,fxs,fys;`
example : verdict (ins "mul" ["lo", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- mulint-lo-s32
example : verdict (ins "mul" ["lo", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mulint-lo-s64
example : verdict (ins "mul" ["lo", "s64"] [r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- mulint-wide-u16
example : verdict (ins "mul" ["wide", "u16"] [r "%r", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- mulint-wide-u32
example : verdict (ins "mul" ["wide", "u32"] [r "%d", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mulint-wide-s16: the example of the section, `mul.wide.s16 fa,fxs,fys;`
example : verdict (ins "mul" ["wide", "s16"] [r "%s", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- mulint-wide-s32: the example of the section, `mul.wide.s32 z,x,y;`
example : verdict (ins "mul" ["wide", "s32"] [r "%d", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- mulint-wide-u64: "The .wide suffix is supported only for 16- and 32-bit integer types"
example : verdict (ins "mul" ["wide", "u64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- mulint-wide-s64
example : verdict (ins "mul" ["wide", "s64"] [r "%bd", r "%bd", r "%d"])
    = .invalid := by decide +kernel
-- mulint-wide-u64-pair
example : verdict (ins "mul" ["wide", "u64"] [r "%q", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- mulint-no-mode
example : verdict (ins "mul" ["u32"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mulint-no-mode-s16
example : verdict (ins "mul" ["s16"] [r "%sh", r "%sh", r "%sh"]) = .invalid := by decide +kernel
-- mulint-no-type
example : verdict (ins "mul" ["lo"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mulint-no-type-wide
example : verdict (ins "mul" ["wide"] [r "%d", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mulint-no-modifier
example : verdict (ins "mul" [] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- mulint-type-first
example : verdict (ins "mul" ["u32", "lo"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-type-first-wide
example : verdict (ins "mul" ["s32", "wide"] [r "%d", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mulint-two-modes
example : verdict (ins "mul" ["lo", "hi", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-mode-twice
example : verdict (ins "mul" ["lo", "lo", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-type-twice
example : verdict (ins "mul" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-two-types
example : verdict (ins "mul" ["lo", "u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-wide-after-type
example : verdict (ins "mul" ["hi", "u32", "wide"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-b16
example : verdict (ins "mul" ["lo", "b16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- mulint-b32
example : verdict (ins "mul" ["lo", "b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulint-b64
example : verdict (ins "mul" ["hi", "b64"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- mulint-wide-b32
example : verdict (ins "mul" ["wide", "b32"] [r "%bd", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulint-u8
example : verdict (ins "mul" ["lo", "u8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- mulint-s8
example : verdict (ins "mul" ["lo", "s8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- mulint-pred
example : verdict (ins "mul" ["lo", "pred"] [r "%p", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- mulint-u128
example : verdict (ins "mul" ["lo", "u128"] [r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- mulint-u16x2
example : verdict (ins "mul" ["lo", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulint-s16x2
example : verdict (ins "mul" ["lo", "s16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulint-u8x4
example : verdict (ins "mul" ["lo", "u8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- mulint-sat
example : verdict (ins "mul" ["lo", "sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mulint-hi-sat: `mad` has `.hi.sat.s32`, `mul` does not
example : verdict (ins "mul" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mulint-cc
example : verdict (ins "mul" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-rounded
example : verdict (ins "mul" ["lo", "rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-ftz
example : verdict (ins "mul" ["lo", "ftz", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-not-a-mode
example : verdict (ins "mul" ["sync", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-integer-and-float
example : verdict (ins "mul" ["lo", "u32", "f32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-float-and-integer
example : verdict (ins "mul" ["f32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-lo-mixed
example : verdict (ins "mul" ["lo", "f32", "f16"] [r "%f", r "%fh", r "%fh"])
    = .invalid := by decide +kernel

/-! ### Operands

"The type of the operation represents the types of the a and b operands"; the destination has that type for `.hi` and `.lo`, and the type twice as wide for `.wide`. A register of an integer or bit-size type of the size goes with it (5.2.1). -/

-- mulint-bits-registers
example : verdict (ins "mul" ["lo", "u32"] [r "%br", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- mulint-signed-unsigned
example : verdict (ins "mul" ["hi", "s32"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- mulint-unsigned-signed-16
example : verdict (ins "mul" ["hi", "u16"] [r "%sh", r "%bh", r "%h"])
    = .accepted := by decide +kernel
-- mulint-wide-bits-destination
example : verdict (ins "mul" ["wide", "u32"] [r "%bd", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- mulint-wide-u16-bits-destination
example : verdict (ins "mul" ["wide", "u16"] [r "%br", r "%h", r "%bh"])
    = .accepted := by decide +kernel
-- mulint-wide-unsigned-destination
example : verdict (ins "mul" ["wide", "s16"] [r "%r", r "%sh", r "%h"])
    = .accepted := by decide +kernel
-- mulint-wide-narrow-destination
example : verdict (ins "mul" ["wide", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- mulint-wide-u16-64
example : verdict (ins "mul" ["wide", "u16"] [r "%d", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mulint-wide-u16-16
example : verdict (ins "mul" ["wide", "u16"] [r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mulint-wide-wide-source
example : verdict (ins "mul" ["wide", "u32"] [r "%d", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- mulint-wide-wide-second-source
example : verdict (ins "mul" ["wide", "u32"] [r "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- mulint-wide-b128
example : verdict (ins "mul" ["wide", "u32"] [r "%q", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mulint-hi-wide-destination
example : verdict (ins "mul" ["hi", "u32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- mulint-narrow-source
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%h", r "%r"]) = .invalid := by decide +kernel
-- mulint-byte-register
example : verdict (ins "mul" ["lo", "u16"] [r "%h", r "%b", r "%h"]) = .invalid := by decide +kernel
-- mulint-b128-register
example : verdict (ins "mul" ["lo", "u64"] [r "%q", r "%d", r "%d"]) = .invalid := by decide +kernel
-- mulint-predicate-source
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%p", r "%r"]) = .invalid := by decide +kernel
-- mulint-float-register
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%f", r "%r"]) = .invalid := by decide +kernel
-- mulint-float-destination
example : verdict (ins "mul" ["lo", "u32"] [r "%f", r "%r", r "%r"]) = .invalid := by decide +kernel
-- mulint-double-register
example : verdict (ins "mul" ["lo", "u64"] [r "%d", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- mulint-half-register
example : verdict (ins "mul" ["lo", "u16"] [r "%h", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- mulint-half-destination
example : verdict (ins "mul" ["lo", "u16"] [r "%fh", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mulint-wide-double-destination
example : verdict (ins "mul" ["wide", "u32"] [r "%fd", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mulint-wide-single-destination
example : verdict (ins "mul" ["wide", "u16"] [r "%f", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mulint-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- mulint-half-pair-destination: STRICTER
example : verdict (ins "mul" ["hi", "s32"] [r "%hx", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- mulint-wide-half-pair-destination: STRICTER
example : verdict (ins "mul" ["wide", "u16"] [r "%hx", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- mulint-constants
example : verdict (ins "mul" ["lo", "u32"] [r "%r", n 3, n 5]) = .accepted := by decide +kernel
-- mulint-constant-first
example : verdict (ins "mul" ["hi", "s64"] [r "%d", neg 7, r "%d"]) = .accepted := by decide +kernel
-- mulint-negative-constant: the low 32 bits: `0xffffffff`
example : verdict (ins "mul" ["wide", "u32"] [r "%d", r "%r", neg 1])
    = .accepted := by decide +kernel
-- mulint-constant-too-big: a constant is cut to the type
example : verdict (ins "mul" ["lo", "u16"] [r "%h", r "%h", n 70000])
    = .accepted := by decide +kernel
-- mulint-wide-constant-too-big
example : verdict (ins "mul" ["wide", "u32"] [r "%d", r "%r", n 0x100000001])
    = .accepted := by decide +kernel
-- mulint-wide-signed-constant
example : verdict (ins "mul" ["wide", "s16"] [r "%s", r "%sh", n 65535])
    = .accepted := by decide +kernel
-- mulint-warp-size
example : verdict (ins "mul" ["lo", "u32"] [r "%r", .const .warpSize, r "%r"])
    = .accepted := by decide +kernel
-- mulint-float-constant
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- mulint-single-constant
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- mulint-double-constant
example : verdict (ins "mul" ["lo", "u64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), r "%d"])
    = .invalid := by decide +kernel
-- mulint-component-source
example : verdict (ins "mul" ["lo", "u32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- mulint-component-destination
example : verdict (ins "mul" ["hi", "u32"] [sel "%v" 3, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- mulint-wide-component-destination
example : verdict (ins "mul" ["wide", "u32"] [sel "%vd" 0, sel "%v" 1, r "%r"])
    = .accepted := by decide +kernel
-- mulint-wide-16-component
example : verdict (ins "mul" ["wide", "u16"] [sel "%v" 1, sel "%vh" 0, n 7])
    = .accepted := by decide +kernel
-- mulint-wide-component-source-narrow
example : verdict (ins "mul" ["wide", "u32"] [r "%d", sel "%vd" 0, r "%r"])
    = .invalid := by decide +kernel
-- mulint-bucket
example : verdict (ins "mul" ["lo", "u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mulint-wide-bucket
example : verdict (ins "mul" ["wide", "u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mulint-special-register
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- mulint-not-predicate
example : verdict (ins "mul" ["lo", "u32"] [r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- mulint-two-operands
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- mulint-four-operands
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- mulint-address-operand
example : verdict (ins "mul" ["lo", "u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- mulint-vector-operand
example : verdict (ins "mul" ["lo", "u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- mulint-vector-register
example : verdict (ins "mul" ["lo", "u32"] [r "%w", r "%w", r "%w"]) = .invalid := by decide +kernel
-- mulint-variable
example : verdict (ins "mul" ["lo", "u64"] [r "%d", r "%d", r "g"]) = .invalid := by decide +kernel
-- mulint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "mul" ["lo", "u64"] [r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- mulint-variable-offset-32: STRICTER
example : verdict (ins "mul" ["lo", "u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- mulint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "mul" ["lo", "u64"] [r "%d", r "inc", r "%d"])
    = .invalid := by decide +kernel
-- mulint-kernel: STRICTER
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- mulint-guard
example : verdict (ins "mul" ["lo", "u32"] [r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- mulint-guard-negated
example : verdict (ins "mul" ["wide", "s32"] [r "%d", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- mulint-guard-component-source
example : verdict (ins "mul" ["hi", "u32"] [r "%r", sel "%v" 0, r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- mulint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/mul.py`).
example : verdict (ins "mul" ["lo", "u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- mulint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "mul" ["hi", "u32"] [sel "%v" 0, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- mulint-guard-wide-component: DEVICE: D1
example : verdict (ins "mul" ["wide", "u32"] [sel "%vd" 1, r "%r", r "%r2"] (gd "%p" true))
    = .undefined := by decide +kernel
-- mulint-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "mul" ["lo", "u32"] [sel "%v" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### The other instructions with the opcode `mul` -/

-- mulint-mixed-precision: PART: mixed-precision `mul` (9.7.5.4), an instruction no file defines yet; from PTX 9.4, which this ptxas does not know
example : verdict (ins "mul" ["bf16x2", "bf16x2", "f16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel

-- Which instruction a `mul` is: integer `mul`, unless floating-point or half-precision
-- `mul` claims it, or it has the shape of mixed-precision `mul` (floating-point types and
-- neither a mode nor an integer type).
open PTX.Instructions in
example : ([["lo", "u32"], ["wide", "s16"], ["u32"], ["lo"], [], ["b32"], ["lo", "u32", "f32"],
      ["lo", "f32", "f16"], ["f32", "u32"], ["hi", "f32"], ["rn", "f32"], ["lo", "f16x2"],
      ["bf16"], ["bf16x2", "bf16x2", "f16x2"], ["rn", "f32", "f16"]].map fun mods =>
        MulInt.claims { opcode := "mul", mods })
    = [true, true, true, true, true, true, true, true, true, false, false, false, false, false,
       false] := by decide +kernel
open PTX.Instructions in
example : (MulInt.claims { opcode := "mul24", mods := ["lo", "u32"] },
    MulInt.claims { opcode := "mad", mods := ["lo", "u32"] }) = (false, false) := by decide +kernel
-- `mul.hi.f32` is floating-point `mul`'s, which says it is not PTX.
example : verdict (ins "mul" ["hi", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel

/-! ### What the forms compute

"t = a * b; n = bitwidth of type; d = t; // for .wide; d = t<2n-1..n>; // for .hi variant;
d = t<n-1..0>; // for .lo variant". The type says whether `a` and `b` are signed. -/

/-- The value of `mul.mode.t` for two operands. -/
def value (mode : PTX.Instructions.IntArith.Mode) (t : DataType) (x y : BitVec t.width) :
    BitVec (mode.dstType t).width :=
  PTX.Instructions.MulInt.value ⟨mode, t, .bucket, .bucket, .bucket⟩ x y

-- The destination is twice as wide for `.wide` only, with the signedness of the type.
open PTX.Instructions.IntArith in
example : ([u16, u32, s16, s32].map (Mode.dstType .wide), [u16, u64, s64].map (Mode.dstType .hi),
    [u32, s16].map (Mode.dstType .lo))
    = ([u32, u64, s32, s64], [u16, u64, s64], [u32, s16]) := by decide +kernel

-- `.lo`: the low half, the same bits for a signed and an unsigned type.
example : (value .lo u32 (0xffffffff : BitVec 32) 0xffffffff, value .lo s32 (0xffffffff : BitVec 32) 0xffffffff,
    value .lo u16 (300 : BitVec 16) 300, value .lo s16 (0x8000 : BitVec 16) 0xffff,
    value .lo u64 (0xffffffffffffffff : BitVec 64) 3, value .lo s64 (0x8000000000000000 : BitVec 64) 2)
    = (1, 1, 0x5f90, 0x8000, 0xfffffffffffffffd, 0) := by decide +kernel

-- `.hi`: the high half of the exact product. `(-1) * (-1) = 1` has the high half 0; the
-- same bits unsigned, `(2^32 - 1)^2`, have `2^32 - 2`.
example : (value .hi s32 (0xffffffff : BitVec 32) 0xffffffff, value .hi u32 (0xffffffff : BitVec 32) 0xffffffff)
    = (0, 0xfffffffe) := by decide +kernel
-- A negative times a positive: `-1 * 2 = -2` has the high half all ones; unsigned the same
-- bits give 1.
example : (value .hi s16 (0xffff : BitVec 16) 2, value .hi u16 (0xffff : BitVec 16) 2)
    = (0xffff, 1) := by decide +kernel
-- The smallest signed number: times itself `2^(2n-2)`, high half `2^(n-2)`; times -1 the
-- product `2^(n-1)` is no value of the type, and is exact in `2n` bits.
example : (value .hi s16 (0x8000 : BitVec 16) 0x8000, value .hi s32 (0x80000000 : BitVec 32) 0xffffffff,
    value .lo s32 (0x80000000 : BitVec 32) 0xffffffff,
    value .hi s64 (0x8000000000000000 : BitVec 64) 0x8000000000000000,
    value .hi s64 (0x8000000000000000 : BitVec 64) 0xffffffffffffffff)
    = (0x4000, 0, 0x80000000, 0x4000000000000000, 0) := by decide +kernel
-- 64 bits: the high half of `(2^64 - 1)^2` is `2^64 - 2`, and of
-- `0xdeadbeefcafef00d * 0x0123456789abcdef` it is `0xfd5bdeeeb2a05a`.
example : (value .hi u64 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff,
    value .hi u64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef,
    value .hi s64 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff)
    = (0xfffffffffffffffe, 0xfd5bdeeeb2a05a, 0) := by decide +kernel
-- Small products have the high half 0, or all ones where the product is negative.
example : (value .hi u32 (7 : BitVec 32) 6, value .hi s32 (0xfffffff9 : BitVec 32) 6)
    = (0, 0xffffffff) := by decide +kernel

-- `.wide`: the whole product, twice as wide, signed for a signed type.
example : (value .wide u16 (0xffff : BitVec 16) 0xffff, value .wide s16 (0xffff : BitVec 16) 0xffff,
    value .wide s16 (0x8000 : BitVec 16) 0x7fff, value .wide u16 (0x8000 : BitVec 16) 0x7fff,
    value .wide s16 (0x8000 : BitVec 16) 0x8000)
    = (0xfffe0001, 1, 0xc0008000, 0x3fff8000, 0x40000000) := by decide +kernel
example : (value .wide u32 (0xffffffff : BitVec 32) 0xffffffff,
    value .wide s32 (0xffffffff : BitVec 32) 0xffffffff,
    value .wide s32 (0x80000000 : BitVec 32) 0x80000000,
    value .wide s32 (0x80000001 : BitVec 32) 0x7fffffff,
    value .wide s32 (0xfffffffe : BitVec 32) 3)
    = (0xfffffffe00000001, 1, 0x4000000000000000, 0xc0000000ffffffff, 0xfffffffffffffffa) := by
  decide +kernel
-- `.hi` and `.lo` are the two halves of `.wide`.
example : (value .hi s32 (0x80000001 : BitVec 32) 0x7fffffff, value .lo s32 (0x80000001 : BitVec 32) 0x7fffffff,
    value .hi u16 (0xf00d : BitVec 16) 0x8003, value .lo u16 (0xf00d : BitVec 16) 0x8003,
    value .wide u16 (0xf00d : BitVec 16) 0x8003)
    = (0xc0000000, 0xffffffff, 0x7809, 0x5027, 0x78095027) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : (MulInt.features ⟨.wide, s32, .bucket, .bucket, .bucket⟩,
    MulInt.features ⟨.hi, u64, .bucket, .bucket, .bucket⟩)
    = ([⟨".s32"⟩], [⟨".u64"⟩]) := by decide +kernel

/-- A kernel with one `mul` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", reg u64 "%y",
        ins "mul" mods (if mods.contains "wide" then [r "%y", r "%x", r "%x"]
                        else [r "%x", r "%x", r "%x"]), ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lo", "u32"], validOn v a ["hi", "s32"], validOn v a ["wide", "u32"]))
    = List.replicate 3 (true, true, true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, -2
2  mul.hi.s32 %c, %a, %b           // (-1) * (-2) = 2: high half 0
3  mul.hi.u32 %d, %a, %b           // (2^32 - 1) * (2^32 - 2): high half 2^32 - 3
4  mul.wide.s32 %e, %a, %b         // 2
5  mul.wide.u32 %f, %a, %b         // 0xfffffffd00000002
6  mul.lo.u32 %a, %a, %a           // the destination is a source: 1
7  mul.wide.u16 %g, %h, 65535      // 0xfffe * 0xffff, a constant
8  setp.eq.u32 %q, %a, 0           // false
9  @%q mul.lo.u32 %a, %a, 7        // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg s64 "%e", reg u64 "%f",
   reg u32 "%g", reg u16 "%h", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", neg 2],
   ins "mul" ["hi", "s32"] [r "%c", r "%a", r "%b"],
   ins "mul" ["hi", "u32"] [r "%d", r "%a", r "%b"],
   ins "mul" ["wide", "s32"] [r "%e", r "%a", r "%b"],
   ins "mul" ["wide", "u32"] [r "%f", r "%a", r "%b"],
   ins "mul" ["lo", "u32"] [r "%a", r "%a", r "%a"],
   ins "mul" ["wide", "u16"] [r "%g", r "%h", n 65535],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "mul" ["lo", "u32"] [r "%a", r "%a", n 7] (gd "%q")]

def kernelModule : Module := modOf [kernel (regs ++ [ins "mov" ["u16"] [r "%h", n 0xfffe]] ++ body ++ [ret])]

/-- The registers 0 to 7 (`%a` to `%h`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate (body.length + 1) ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 8).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, s32, s32, u32, s64, u64, u32, u16].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 1, some 0xfffffffe, some 0, some 0xfffffffd, some 2,
    some 0xfffffffd00000002, some 0xfffd0002, some 0xfffe] := by
  decide +kernel

end PTX.Tests.Instructions.MulInt
