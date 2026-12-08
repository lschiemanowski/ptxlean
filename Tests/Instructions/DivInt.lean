module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `div` (9.7.1.9)

What the decoder of `PTXLean/Instructions/DivInt.lean` says, with one example for each probe
on integer `div` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `div` is integer `div`; what
the forms compute where the text determines it, where it leaves the result between the two
quotients, and where the oracle is asked for any value of the type; and kernels, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/DivIntVectors.lean`, which `scripts/probes/div-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.DivInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .u16, .u32, .u64, .s16, .s32, .s64 }`, one modifier and no other. -/

-- divint-u16
example : verdict (ins "div" ["u16"] [r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- divint-u32
example : verdict (ins "div" ["u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- divint-u64
example : verdict (ins "div" ["u64"] [r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- divint-s16
example : verdict (ins "div" ["s16"] [r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- divint-s32: the example of the section, `div.s32 b,n,i;`
example : verdict (ins "div" ["s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- divint-s64
example : verdict (ins "div" ["s64"] [r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- divint-no-type
example : verdict (ins "div" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-type-twice
example : verdict (ins "div" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-two-types
example : verdict (ins "div" ["u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-b16
example : verdict (ins "div" ["b16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- divint-b32
example : verdict (ins "div" ["b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- divint-b64
example : verdict (ins "div" ["b64"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- divint-u8
example : verdict (ins "div" ["u8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- divint-s8
example : verdict (ins "div" ["s8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- divint-pred
example : verdict (ins "div" ["pred"] [r "%p", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- divint-u128
example : verdict (ins "div" ["u128"] [r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- divint-u16x2
example : verdict (ins "div" ["u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- divint-s16x2
example : verdict (ins "div" ["s16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- divint-u8x4
example : verdict (ins "div" ["u8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- divint-s8x4
example : verdict (ins "div" ["s8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- divint-lo
example : verdict (ins "div" ["lo", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-hi
example : verdict (ins "div" ["hi", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- divint-wide
example : verdict (ins "div" ["wide", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-sat
example : verdict (ins "div" ["sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- divint-cc
example : verdict (ins "div" ["cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-rounded
example : verdict (ins "div" ["rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-rz
example : verdict (ins "div" ["rz", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- divint-full
example : verdict (ins "div" ["full", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-approx
example : verdict (ins "div" ["approx", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-ftz
example : verdict (ins "div" ["ftz", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-type-first
example : verdict (ins "div" ["u32", "rn"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-integer-and-float
example : verdict (ins "div" ["u32", "f32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-float-and-integer
example : verdict (ins "div" ["f32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- divint-rounded-integer-and-float
example : verdict (ins "div" ["rn", "f32", "s32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### Operands

The destination and the two sources have the type of the instruction; a register of an
integer or bit-size type of the size goes with it (5.2.1), and a constant is cut to the
type. With a 64-bit type `ptxas` takes no component of a vector register. -/

-- divint-bits-registers
example : verdict (ins "div" ["u32"] [r "%br", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- divint-signed-unsigned
example : verdict (ins "div" ["s32"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- divint-unsigned-signed-16
example : verdict (ins "div" ["u16"] [r "%sh", r "%bh", r "%h"])
    = .accepted := by decide +kernel
-- divint-signed-bits-64
example : verdict (ins "div" ["s64"] [r "%d", r "%bd", r "%d"])
    = .accepted := by decide +kernel
-- divint-wide-destination
example : verdict (ins "div" ["u32"] [r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- divint-wide-source
example : verdict (ins "div" ["u64"] [r "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- divint-narrow-source
example : verdict (ins "div" ["u32"] [r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- divint-byte-register
example : verdict (ins "div" ["u16"] [r "%h", r "%b", r "%h"])
    = .invalid := by decide +kernel
-- divint-b128-register
example : verdict (ins "div" ["u64"] [r "%q", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- divint-predicate-source
example : verdict (ins "div" ["u32"] [r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- divint-float-register
example : verdict (ins "div" ["u32"] [r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- divint-float-destination
example : verdict (ins "div" ["u32"] [r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- divint-double-register
example : verdict (ins "div" ["u64"] [r "%d", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- divint-half-register
example : verdict (ins "div" ["u16"] [r "%h", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- divint-half-destination
example : verdict (ins "div" ["s16"] [r "%fh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- divint-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "div" ["u32"] [r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- divint-half-pair-destination: STRICTER
example : verdict (ins "div" ["s32"] [r "%hx", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- divint-constants
example : verdict (ins "div" ["u32"] [r "%r", n 7, n 2])
    = .accepted := by decide +kernel
-- divint-constant-first
example : verdict (ins "div" ["s64"] [r "%d", neg 7, r "%d"])
    = .accepted := by decide +kernel
-- divint-negative-constant: the low 32 bits: `0xffffffff`
example : verdict (ins "div" ["u32"] [r "%r", r "%r", neg 1])
    = .accepted := by decide +kernel
-- divint-constant-too-big: a constant is cut to the type: 70000 is 4464 as a `.u16`
example : verdict (ins "div" ["u16"] [r "%h", r "%h", n 70000])
    = .accepted := by decide +kernel
-- divint-constant-cut-to-zero: the low 16 bits of 65536 are zero: a division by zero
example : verdict (ins "div" ["u16"] [r "%h", r "%h", n 65536])
    = .accepted := by decide +kernel
-- divint-constant-zero: a constant divisor of zero is assembled, also with a constant dividend
example : verdict (ins "div" ["u32"] [r "%r", r "%r", n 0])
    = .accepted := by decide +kernel
-- divint-constants-by-zero
example : verdict (ins "div" ["s64"] [r "%d", n 7, n 0])
    = .accepted := by decide +kernel
-- divint-constant-overflow: the smallest signed number and -1, as constants
example : verdict (ins "div" ["s32"] [r "%s", neg 2147483648, neg 1])
    = .accepted := by decide +kernel
-- divint-signed-constant
example : verdict (ins "div" ["s16"] [r "%sh", n 65535, r "%sh"])
    = .accepted := by decide +kernel
-- divint-warp-size
example : verdict (ins "div" ["u32"] [r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- divint-float-constant
example : verdict (ins "div" ["u32"] [r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- divint-single-constant
example : verdict (ins "div" ["u32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r"])
    = .invalid := by decide +kernel
-- divint-double-constant
example : verdict (ins "div" ["u64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), r "%d"])
    = .invalid := by decide +kernel
-- divint-component-source
example : verdict (ins "div" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- divint-bits-component-source
example : verdict (ins "div" ["u32"] [r "%r", sel "%vb" 0, sel "%v" 2])
    = .accepted := by decide +kernel
-- divint-component-destination
example : verdict (ins "div" ["u32"] [sel "%v" 3, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- divint-16-component
example : verdict (ins "div" ["u16"] [sel "%vh" 1, sel "%vh" 0, n 7])
    = .accepted := by decide +kernel
-- divint-64-component-destination: with a 64-bit type ptxas takes no component: its `<builtin>` subroutine does not parse it
example : verdict (ins "div" ["u64"] [sel "%vd" 0, r "%d", r "%d"])
    = .invalid := by decide +kernel
-- divint-64-component-source
example : verdict (ins "div" ["s64"] [r "%d", r "%d", sel "%vd" 1])
    = .invalid := by decide +kernel
-- divint-64-component-dividend
example : verdict (ins "div" ["u64"] [r "%d", sel "%vd" 0, r "%bd"])
    = .invalid := by decide +kernel
-- divint-64-guard-component
example : verdict (ins "div" ["u64"] [sel "%vd" 1, r "%d", r "%d"] (gd "%p"))
    = .invalid := by decide +kernel
-- divint-64-u64-component-destination
example : verdictOf [.decl { decl .reg u64 "%vu" with type := .data ⟨u64, 2⟩ },
    ins "div" ["u64"] [sel "%vu" 1, r "%d", r "%d"]] = .invalid := by decide +kernel
-- divint-64-u64-component-source
example : verdictOf [.decl { decl .reg u64 "%vu" with type := .data ⟨u64, 2⟩ },
    ins "div" ["u64"] [r "%d", sel "%vu" 0, r "%d"]] = .invalid := by decide +kernel
-- divint-64-s64-component-source
example : verdictOf [.decl { decl .reg s64 "%vs" with type := .data ⟨s64, 2⟩ },
    ins "div" ["s64"] [r "%d", r "%d", sel "%vs" 0]] = .invalid := by decide +kernel
-- divint-64-s64-guard-component
example : verdictOf [.decl { decl .reg s64 "%vs" with type := .data ⟨s64, 2⟩ },
    ins "div" ["s64"] [sel "%vs" 0, r "%d", r "%d"] (gd "%p" true)] = .invalid := by decide +kernel
-- divint-bucket
example : verdict (ins "div" ["u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- divint-special-register
example : verdict (ins "div" ["u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- divint-not-predicate
example : verdict (ins "div" ["u32"] [r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- divint-two-operands
example : verdict (ins "div" ["u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- divint-four-operands
example : verdict (ins "div" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- divint-address-operand
example : verdict (ins "div" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- divint-vector-operand
example : verdict (ins "div" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- divint-vector-register
example : verdict (ins "div" ["u32"] [r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- divint-variable
example : verdict (ins "div" ["u64"] [r "%d", r "%d", r "g"])
    = .invalid := by decide +kernel
-- divint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "div" ["u32"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- divint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "div" ["u32"] [r "%r", r "inc", r "%r"])
    = .invalid := by decide +kernel
-- divint-kernel: STRICTER
example : verdict (ins "div" ["u32"] [r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- divint-guard
example : verdict (ins "div" ["u32"] [r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- divint-guard-negated
example : verdict (ins "div" ["s64"] [r "%d", r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- divint-guard-component-source
example : verdict (ins "div" ["u32"] [r "%r", sel "%v" 0, r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- divint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/div.py`).
example : verdict (ins "div" ["u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- divint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "div" ["s32"] [sel "%v" 0, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- divint-guard-16-component: DEVICE: D1
example : verdict (ins "div" ["u16"] [sel "%vh" 1, r "%h", r "%h"] (gd "%p" true))
    = .undefined := by decide +kernel
-- divint-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "div" ["u32"] [sel "%v" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### The other instruction with the opcode `div`

A `div` that names a floating-point type and no integer type is floating-point `div`
(9.7.3.8), which no file defines yet. -/

-- divint-float: PART: floating-point `div` (9.7.3.8), an instruction no file defines yet
example : verdict (ins "div" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- divint-float-full: PART: floating-point `div` (9.7.3.8)
example : verdict (ins "div" ["full", "f32"] [r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- divint-float-approx: PART: floating-point `div` (9.7.3.8)
example : verdict (ins "div" ["approx", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- divint-double: PART: floating-point `div` (9.7.3.8)
example : verdict (ins "div" ["rn", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .undefined := by decide +kernel
-- divint-float-no-rounding: PART: floating-point `div` (9.7.3.8), whose unit says which of its forms are PTX: this ptxas asks for a rounding modifier or `.approx`
example : verdict (ins "div" ["f32"] [r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel

-- Which instruction a `div` is: integer `div`, unless it names a floating-point type and
-- no integer type.
open PTX.Instructions in
example : ([["u32"], ["s64"], [], ["b32"], ["lo", "u32"], ["u32", "f32"], ["f32", "u32"],
      ["rn", "f32", "s32"], ["rn", "f32"], ["full", "f32"], ["approx", "ftz", "f32"],
      ["rn", "f64"], ["f32"], ["rn", "f16"], ["rn"]].map fun mods =>
        DivInt.claims { opcode := "div", mods })
    = [true, true, true, true, true, true, true, true, false, false, false, false, false,
       false, true] := by decide +kernel
open PTX.Instructions in
example : (DivInt.claims { opcode := "rem", mods := ["u32"] },
    DivInt.claims { opcode := "mul", mods := ["lo", "u32"] }) = (false, false) := by decide +kernel

/-! ### What the forms compute

"d = a / b;", of the two read as signed numbers for a signed type and as unsigned ones for
an unsigned type. Read with the Notes of `rem` (9.7.1.10), "the behavior for negative
numbers is machine-dependent and depends on whether divide rounds toward zero or negative
infinity": the quotient rounded toward zero (the `/` of C) and the quotient rounded toward
negative infinity. Where they differ the oracle chooses; the harness answers with the first,
which the device gives (`scripts/probes/div.py`). -/

/-- The quotient rounded toward zero. -/
def truncated (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.DivInt.truncated t x y

/-- The quotient rounded toward negative infinity. -/
def floored (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.DivInt.floored t x y

/-- Whether the two differ, and the oracle chooses. -/
def twoWays (t : DataType) (x y : BitVec t.width) : Bool :=
  PTX.Instructions.DivInt.twoWays t x y

/-- Whether the oracle is not asked for any value of the type. -/
def determined (t : DataType) (x y : BitVec t.width) : Bool :=
  PTX.Instructions.DivRem.determined t x y

-- Every combination of signs. 7 / 2 = 3 and -7 / -2 = 3, one value each; -7 by 2 is -3
-- (toward zero) or -4 (toward negative infinity), 7 by -2 is -3 or -4.
example : ((truncated s32 (7 : BitVec 32) 2, floored s32 (7 : BitVec 32) 2),
    (truncated s32 (0xfffffff9 : BitVec 32) 0xfffffffe, floored s32 (0xfffffff9 : BitVec 32) 0xfffffffe),
    (truncated s32 (0xfffffff9 : BitVec 32) 2, floored s32 (0xfffffff9 : BitVec 32) 2),
    (truncated s32 (7 : BitVec 32) 0xfffffffe, floored s32 (7 : BitVec 32) 0xfffffffe))
    = ((3, 3), (3, 3), (0xfffffffd, 0xfffffffc), (0xfffffffd, 0xfffffffc)) := by decide +kernel
example : [twoWays s32 (7 : BitVec 32) 2, twoWays s32 (0xfffffff9 : BitVec 32) 0xfffffffe,
    twoWays s32 (0xfffffff9 : BitVec 32) 2, twoWays s32 (7 : BitVec 32) 0xfffffffe]
    = [false, false, true, true] := by decide +kernel
-- 16 bits: -7 by 3 is -2 or -3, -1 by 7 is 0 or -1; an exact division has one quotient,
-- whatever the signs: 6 / -3 = -2, -6 / -3 = 2, 1 / -1 = -1.
example : ((truncated s16 (0xfff9 : BitVec 16) 3, floored s16 (0xfff9 : BitVec 16) 3),
    (truncated s16 (0xffff : BitVec 16) 7, floored s16 (0xffff : BitVec 16) 7),
    truncated s16 (6 : BitVec 16) 0xfffd, truncated s16 (0xfffa : BitVec 16) 0xfffd,
    truncated s16 (1 : BitVec 16) 0xffff)
    = ((0xfffe, 0xfffd), (0, 0xffff), 0xfffe, 2, 0xffff) := by decide +kernel
example : [twoWays s16 (0xfff9 : BitVec 16) 3, twoWays s16 (0xffff : BitVec 16) 7,
    twoWays s16 (6 : BitVec 16) 0xfffd, twoWays s16 (0xfffa : BitVec 16) 0xfffd,
    twoWays s16 (1 : BitVec 16) 0xffff]
    = [true, true, false, false, false] := by decide +kernel
-- The type says whether the operands are signed: the same bits unsigned, one quotient.
example : (truncated u32 (0xfffffff9 : BitVec 32) 2, floored u32 (0xfffffff9 : BitVec 32) 2,
    truncated u32 (7 : BitVec 32) 0xfffffffe, truncated u32 (0xfffffff9 : BitVec 32) 0xfffffffe,
    truncated u16 (0xfff9 : BitVec 16) 3, twoWays u32 (0xfffffff9 : BitVec 32) 2,
    twoWays u64 (0xfffffffffffffff9 : BitVec 64) 2)
    = (0x7ffffffc, 0x7ffffffc, 0, 0, 0x5553, false, false) := by decide +kernel
-- The example of the section, `div.s32 b,n,i;`, with -123 and 10: -12 or -13.
example : (truncated s32 (0xffffff85 : BitVec 32) 10, floored s32 (0xffffff85 : BitVec 32) 10,
    twoWays s32 (0xffffff85 : BitVec 32) 10)
    = (0xfffffff4, 0xfffffff3, true) := by decide +kernel
-- 64 bits, unsigned, and signed with a negative dividend that is not divided exactly.
example : (truncated u64 (0xffffffffffffffff : BitVec 64) 3,
    truncated u64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef,
    truncated s64 (0xdeadbeefcafef00d : BitVec 64) 0x2b5,
    floored s64 (0xdeadbeefcafef00d : BitVec 64) 0x2b5)
    = (0x5555555555555555, 0xc3, 0xfff3b0da4c058a23, 0xfff3b0da4c058a22) := by decide +kernel

-- The edges of each signed type, where the two quotients differ: the smallest number but
-- one by 2, the largest by -2, the smallest by 3 and by 7, the largest by the smallest
-- (0 or -1), the smallest by the largest (-1 or -2), -1 by the largest and 1 by the
-- smallest (0 or -1). The first of each pair is the harness's answer, the device's.
example : [(truncated s16 (0x8001 : BitVec 16) 2, floored s16 (0x8001 : BitVec 16) 2),
    (truncated s16 (0x7fff : BitVec 16) 0xfffe, floored s16 (0x7fff : BitVec 16) 0xfffe),
    (truncated s16 (0x8000 : BitVec 16) 3, floored s16 (0x8000 : BitVec 16) 3),
    (truncated s16 (0x8000 : BitVec 16) 7, floored s16 (0x8000 : BitVec 16) 7),
    (truncated s16 (0x7fff : BitVec 16) 0x8000, floored s16 (0x7fff : BitVec 16) 0x8000),
    (truncated s16 (0x8000 : BitVec 16) 0x7fff, floored s16 (0x8000 : BitVec 16) 0x7fff),
    (truncated s16 (0xffff : BitVec 16) 0x7fff, floored s16 (0xffff : BitVec 16) 0x7fff),
    (truncated s16 (1 : BitVec 16) 0x8000, floored s16 (1 : BitVec 16) 0x8000)]
    = [(0xc001, 0xc000), (0xc001, 0xc000), (0xd556, 0xd555), (0xedb7, 0xedb6), (0, 0xffff),
       (0xffff, 0xfffe), (0, 0xffff), (0, 0xffff)] := by decide +kernel
example : [(truncated s32 (0x80000001 : BitVec 32) 2, floored s32 (0x80000001 : BitVec 32) 2),
    (truncated s32 (0x7fffffff : BitVec 32) 0xfffffffe, floored s32 (0x7fffffff : BitVec 32) 0xfffffffe),
    (truncated s32 (0x80000000 : BitVec 32) 3, floored s32 (0x80000000 : BitVec 32) 3),
    (truncated s32 (0x80000000 : BitVec 32) 7, floored s32 (0x80000000 : BitVec 32) 7),
    (truncated s32 (0x7fffffff : BitVec 32) 0x80000000, floored s32 (0x7fffffff : BitVec 32) 0x80000000),
    (truncated s32 (0x80000000 : BitVec 32) 0x7fffffff, floored s32 (0x80000000 : BitVec 32) 0x7fffffff),
    (truncated s32 (0xffffffff : BitVec 32) 0x7fffffff, floored s32 (0xffffffff : BitVec 32) 0x7fffffff),
    (truncated s32 (1 : BitVec 32) 0x80000000, floored s32 (1 : BitVec 32) 0x80000000)]
    = [(0xc0000001, 0xc0000000), (0xc0000001, 0xc0000000), (0xd5555556, 0xd5555555),
       (0xedb6db6e, 0xedb6db6d), (0, 0xffffffff), (0xffffffff, 0xfffffffe), (0, 0xffffffff),
       (0, 0xffffffff)] := by decide +kernel
example : [(truncated s64 (0x8000000000000001 : BitVec 64) 2,
      floored s64 (0x8000000000000001 : BitVec 64) 2),
    (truncated s64 (0x7fffffffffffffff : BitVec 64) 0xfffffffffffffffe,
      floored s64 (0x7fffffffffffffff : BitVec 64) 0xfffffffffffffffe),
    (truncated s64 (0x8000000000000000 : BitVec 64) 3,
      floored s64 (0x8000000000000000 : BitVec 64) 3),
    (truncated s64 (0x8000000000000000 : BitVec 64) 7,
      floored s64 (0x8000000000000000 : BitVec 64) 7),
    (truncated s64 (0x7fffffffffffffff : BitVec 64) 0x8000000000000000,
      floored s64 (0x7fffffffffffffff : BitVec 64) 0x8000000000000000),
    (truncated s64 (0x8000000000000000 : BitVec 64) 0x7fffffffffffffff,
      floored s64 (0x8000000000000000 : BitVec 64) 0x7fffffffffffffff),
    (truncated s64 (0xffffffffffffffff : BitVec 64) 0x7fffffffffffffff,
      floored s64 (0xffffffffffffffff : BitVec 64) 0x7fffffffffffffff),
    (truncated s64 (1 : BitVec 64) 0x8000000000000000,
      floored s64 (1 : BitVec 64) 0x8000000000000000)]
    = [(0xc000000000000001, 0xc000000000000000), (0xc000000000000001, 0xc000000000000000),
       (0xd555555555555556, 0xd555555555555555), (0xedb6db6db6db6db7, 0xedb6db6db6db6db6),
       (0, 0xffffffffffffffff), (0xffffffffffffffff, 0xfffffffffffffffe),
       (0, 0xffffffffffffffff), (0, 0xffffffffffffffff)] := by decide +kernel
-- The edges where they agree: the smallest number by 2, by itself, by 1 and by -2, the
-- largest by -1, -1 by -1, and the smallest number but one by -1. Unsigned, the same bits
-- have one quotient.
example : [twoWays s16 (0x8000 : BitVec 16) 2, twoWays s16 (0x8000 : BitVec 16) 0x8000,
    twoWays s16 (0x8000 : BitVec 16) 1, twoWays s16 (0x8000 : BitVec 16) 0xfffe,
    twoWays s16 (0x7fff : BitVec 16) 0xffff, twoWays s16 (0xffff : BitVec 16) 0xffff,
    twoWays s16 (0x8001 : BitVec 16) 0xffff, twoWays u16 (0x8001 : BitVec 16) 2]
    = [false, false, false, false, false, false, false, false] := by decide +kernel
example : [twoWays s32 (0x80000000 : BitVec 32) 2, twoWays s32 (0x80000000 : BitVec 32) 0x80000000,
    twoWays s32 (0x80000000 : BitVec 32) 1, twoWays s32 (0x80000000 : BitVec 32) 0xfffffffe,
    twoWays s32 (0x7fffffff : BitVec 32) 0xffffffff, twoWays s32 (0xffffffff : BitVec 32) 0xffffffff,
    twoWays s32 (0x80000001 : BitVec 32) 0xffffffff, twoWays u32 (0x80000001 : BitVec 32) 2]
    = [false, false, false, false, false, false, false, false] := by decide +kernel
example : [twoWays s64 (0x8000000000000000 : BitVec 64) 2,
    twoWays s64 (0x8000000000000000 : BitVec 64) 0x8000000000000000,
    twoWays s64 (0x8000000000000000 : BitVec 64) 1,
    twoWays s64 (0x8000000000000000 : BitVec 64) 0xfffffffffffffffe,
    twoWays s64 (0x7fffffffffffffff : BitVec 64) 0xffffffffffffffff,
    twoWays s64 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff,
    twoWays s64 (0x8000000000000001 : BitVec 64) 0xffffffffffffffff,
    twoWays u64 (0x8000000000000001 : BitVec 64) 2]
    = [false, false, false, false, false, false, false, false] := by decide +kernel
example : (truncated s16 (0x8000 : BitVec 16) 1, truncated s16 (0x7fff : BitVec 16) 0xffff,
    truncated s16 (0x8000 : BitVec 16) 0xfffe, truncated u16 (0x8000 : BitVec 16) 0xffff,
    truncated s32 (0x80000000 : BitVec 32) 0xfffffffe,
    truncated s64 (0x8000000000000000 : BitVec 64) 2,
    truncated s64 (0x8000000000000001 : BitVec 64) 0xffffffffffffffff)
    = (0x8000, 0x8001, 0x4000, 0, 0x40000000, 0xc000000000000000, 0x7fffffffffffffff) := by
  decide +kernel

-- What the text determines: not a divisor of zero, and not the smallest signed number and
-- -1. The same bits unsigned are determined.
example : [determined u32 (5 : BitVec 32) 0, determined s32 (0 : BitVec 32) 0,
    determined s16 (0x8000 : BitVec 16) 0xffff, determined s32 (0x80000000 : BitVec 32) 0xffffffff,
    determined s64 (0x8000000000000000 : BitVec 64) 0xffffffffffffffff]
    = [false, false, false, false, false] := by decide +kernel
example : [determined u16 (0x8000 : BitVec 16) 0xffff, determined s16 (0x8001 : BitVec 16) 0xffff,
    determined s16 (0x8000 : BitVec 16) 1, determined s16 (0xffff : BitVec 16) 0xffff,
    determined u64 (0 : BitVec 64) 7]
    = [true, true, true, true, true] := by decide +kernel

-- The pair that has no defined behaviour: a signed type, the smallest number and -1.
example : [PTX.Instructions.DivRem.overflows s16 (0x8000 : BitVec 16) 0xffff,
    PTX.Instructions.DivRem.overflows s64 (0x8000000000000000 : BitVec 64) 0xffffffffffffffff,
    PTX.Instructions.DivRem.overflows u32 (0x80000000 : BitVec 32) 0xffffffff,
    PTX.Instructions.DivRem.overflows s32 (0x80000000 : BitVec 32) 0,
    PTX.Instructions.DivRem.overflows s32 (0x80000001 : BitVec 32) 0xffffffff]
    = [true, true, false, false, false] := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : (DivInt.features ⟨s32, .bucket, .bucket, .bucket⟩,
    DivInt.features ⟨u64, .bucket, .bucket, .bucket⟩)
    = ([⟨".s32"⟩], [⟨".u64"⟩]) := by decide +kernel

/-- A kernel with one `div` of type `t`, whose operands are the register `x`, is valid for
the version and the target. -/
def validOn (version : Version) (arch : Arch) (t x : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u16 "%h", reg s32 "%x", reg u64 "%y",
        ins "div" [t] [r x, r x, r x], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      [("u16", "%h"), ("u32", "%x"), ("u64", "%y"), ("s16", "%h"), ("s32", "%x"),
       ("s64", "%y")].map fun (t, x) => validOn v a t x)
    = List.replicate 3 (List.replicate 6 true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread, with the answers `-3` (the
harness's: what the device gives), `0x1234` and `0x9abc` for the oracle:

```
0  mov.s32 %a, -7
1  mov.s32 %b, 2
2  div.s32 %c, %a, %b              // -3 or -4: the first answer of the oracle, -3
3  div.u32 %d, %a, %b              // 0xfffffff9 / 2 = 0x7ffffffc: not asked
4  div.s32 %e, %a, 0               // by zero: the second answer
5  mov.s32 %f, -2147483647
6  div.s32 %f, %f, -1              // the smallest number but one by -1: 2147483647, exact
7  div.u16 %h, %h, 65539           // 0xfffe / 3, the constant cut to 16 bits
8  div.s32 %b, %b, %b              // the destination is a source: 1
9  setp.eq.s32 %q, %a, 0           // false
10 @%q div.s32 %a, %a, 0           // not executed: the oracle is not asked
```

The third answer is left. On the device the instruction at 2 writes -3, the quotient of C,
and the one at 4 all ones (`scripts/probes/div.py`); the model leaves both to the oracle,
the first among the two quotients. With the answer -4 at 2, the quotient rounded toward
negative infinity, the run is the same but for `%c`.
-/

def regs : List Stmt :=
  [reg s32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg s32 "%e", reg s32 "%f",
   reg u16 "%h", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 7], ins "mov" ["s32"] [r "%b", n 2],
   ins "div" ["s32"] [r "%c", r "%a", r "%b"],
   ins "div" ["u32"] [r "%d", r "%a", r "%b"],
   ins "div" ["s32"] [r "%e", r "%a", n 0],
   ins "mov" ["s32"] [r "%f", neg 2147483647],
   ins "div" ["s32"] [r "%f", r "%f", neg 1],
   ins "div" ["u16"] [r "%h", r "%h", n 65539],
   ins "div" ["s32"] [r "%b", r "%b", r "%b"],
   ins "setp" ["eq", "s32"] [r "%q", r "%a", n 0],
   ins "div" ["s32"] [r "%a", r "%a", n 0] (gd "%q")]

def kernelModule : Module :=
  modOf [kernel (regs ++ [ins "mov" ["u16"] [r "%h", n 0xfffe]] ++ body ++ [ret])]

/-- The registers 0 to 6 (`%a` to `%h`) after the body, run by one thread with the answers
`answers` for the oracle, and the answers that are left; nothing if the module is not valid
or a step stops. -/
def results (answers : List Nat) : Option (List (Option Nat) × List Nat) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate (body.length + 1) ⟨0, 0⟩)
      ⟨M, answers⟩).toOption.map fun s =>
      ((List.range 7).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[s32, s32, s32, u32, s32, s32, u16].getD k u32, 1⟩⟩).map
            BitVec.toNat, s.oracle)

example : results [0xfffffffd, 0x1234, 0x9abc] = some ([some 0xfffffff9, some 1,
    some 0xfffffffd, some 0x7ffffffc, some 0x1234, some 0x7fffffff, some 0x5554], [0x9abc]) := by
  decide +kernel
example : results [0xfffffffc, 0x1234, 0x9abc] = some ([some 0xfffffff9, some 1,
    some 0xfffffffc, some 0x7ffffffc, some 0x1234, some 0x7fffffff, some 0x5554], [0x9abc]) := by
  decide +kernel

/-! ### The smallest signed number divided by -1

has no defined behaviour: a thread that comes to it stops with undefined behaviour, for the
reason `DivRem.overflowReason`, whatever the oracle could answer. Here with `.s16`, from
registers, and with `.s64`, from constants:

```
0  mov.s16 %h, -32768
1  mov.s16 %m, -1
2  div.s16 %h, %h, %m
```
-/

/-- How the run of one thread of a kernel with these registers and this body ends: in
which step it stops and why, or `none` if every step of it is taken; nothing if the module
is not valid. -/
def stops (decls body : List Stmt) : Option (Option (Nat × Stop)) :=
  (PTX.Instructions.checkModule (modOf [kernel (decls ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map fun M =>
    let rec go : Nat → Exec → Option (Nat × Stop)
      | 0, _ => none
      | k + 1, s =>
        match Run.exec PTX.Instructions.semantics m [⟨0, 0⟩] s with
        | .ok s'   => go k s'
        | .error e => some (body.length + 1 - (k + 1), e)
    go (body.length + 1) ⟨M, [0x1234, 0x5678]⟩

example : stops [reg s16 "%h", reg s16 "%m"]
      [ins "mov" ["s16"] [r "%h", neg 32768], ins "mov" ["s16"] [r "%m", neg 1],
       ins "div" ["s16"] [r "%h", r "%h", r "%m"]]
    = some (some (2, .failed (.undefined (PTX.Instructions.DivRem.overflowReason "div")))) := by
  decide +kernel
example : stops [reg s64 "%d"] [ins "div" ["s64"] [r "%d", neg 9223372036854775808, neg 1]]
    = some (some (0, .failed (.undefined (PTX.Instructions.DivRem.overflowReason "div")))) := by
  decide +kernel
-- The same bits unsigned, and the smallest number but one: defined, and the run goes on.
example : stops [reg u16 "%h", reg s16 "%s"]
      [ins "div" ["u16"] [r "%h", n 32768, n 65535], ins "div" ["s16"] [r "%s", neg 32767, neg 1]]
    = some none := by
  decide +kernel

end PTX.Tests.Instructions.DivInt
