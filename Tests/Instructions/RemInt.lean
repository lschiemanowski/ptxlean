module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `rem` (9.7.1.10)

What the decoder of `PTXLean/Instructions/RemInt.lean` says, with one example for each probe
on integer `rem` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); that every `rem` is integer
`rem`; what the forms compute where the text determines it, where it leaves the result
between the two remainders, and where the oracle is asked for any value of the type; and
kernels, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/RemIntVectors.lean`, which `scripts/probes/rem-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.RemInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .u16, .u32, .u64, .s16, .s32, .s64 }`, one modifier and no other. -/

-- remint-u16
example : verdict (ins "rem" ["u16"] [r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- remint-u32
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- remint-u64
example : verdict (ins "rem" ["u64"] [r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- remint-s16
example : verdict (ins "rem" ["s16"] [r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- remint-s32
example : verdict (ins "rem" ["s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- remint-example: the example of the section, `rem.s32 x,x,8;`
example : verdict (ins "rem" ["s32"] [r "%s", r "%s", n 8])
    = .accepted := by decide +kernel
-- remint-s64
example : verdict (ins "rem" ["s64"] [r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- remint-no-type
example : verdict (ins "rem" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-type-twice
example : verdict (ins "rem" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-two-types
example : verdict (ins "rem" ["u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-b16
example : verdict (ins "rem" ["b16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- remint-b32
example : verdict (ins "rem" ["b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- remint-b64
example : verdict (ins "rem" ["b64"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- remint-u8
example : verdict (ins "rem" ["u8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- remint-s8
example : verdict (ins "rem" ["s8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- remint-pred
example : verdict (ins "rem" ["pred"] [r "%p", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- remint-u128
example : verdict (ins "rem" ["u128"] [r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- remint-u16x2
example : verdict (ins "rem" ["u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- remint-s16x2
example : verdict (ins "rem" ["s16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- remint-u8x4
example : verdict (ins "rem" ["u8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- remint-s8x4
example : verdict (ins "rem" ["s8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- remint-lo
example : verdict (ins "rem" ["lo", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-hi
example : verdict (ins "rem" ["hi", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- remint-wide
example : verdict (ins "rem" ["wide", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-sat
example : verdict (ins "rem" ["sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- remint-cc
example : verdict (ins "rem" ["cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-rounded
example : verdict (ins "rem" ["rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-rz
example : verdict (ins "rem" ["rz", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- remint-full
example : verdict (ins "rem" ["full", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-approx
example : verdict (ins "rem" ["approx", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-ftz
example : verdict (ins "rem" ["ftz", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-type-first
example : verdict (ins "rem" ["u32", "rn"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-integer-and-float
example : verdict (ins "rem" ["u32", "f32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-float-and-integer
example : verdict (ins "rem" ["f32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- remint-rounded-integer-and-float
example : verdict (ins "rem" ["rn", "f32", "s32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel

/-! ### Operands

The destination and the two sources have the type of the instruction; a register of an
integer or bit-size type of the size goes with it (5.2.1), and a constant is cut to the
type. With a 64-bit type `ptxas` takes no component of a vector register. -/

-- remint-bits-registers
example : verdict (ins "rem" ["u32"] [r "%br", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- remint-signed-unsigned
example : verdict (ins "rem" ["s32"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- remint-unsigned-signed-16
example : verdict (ins "rem" ["u16"] [r "%sh", r "%bh", r "%h"])
    = .accepted := by decide +kernel
-- remint-signed-bits-64
example : verdict (ins "rem" ["s64"] [r "%d", r "%bd", r "%d"])
    = .accepted := by decide +kernel
-- remint-wide-destination
example : verdict (ins "rem" ["u32"] [r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- remint-wide-source
example : verdict (ins "rem" ["u64"] [r "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- remint-narrow-source
example : verdict (ins "rem" ["u32"] [r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- remint-byte-register
example : verdict (ins "rem" ["u16"] [r "%h", r "%b", r "%h"])
    = .invalid := by decide +kernel
-- remint-b128-register
example : verdict (ins "rem" ["u64"] [r "%q", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- remint-predicate-source
example : verdict (ins "rem" ["u32"] [r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- remint-float-register
example : verdict (ins "rem" ["u32"] [r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- remint-float-destination
example : verdict (ins "rem" ["u32"] [r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- remint-double-register
example : verdict (ins "rem" ["u64"] [r "%d", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- remint-half-register
example : verdict (ins "rem" ["u16"] [r "%h", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- remint-half-destination
example : verdict (ins "rem" ["s16"] [r "%fh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- remint-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "rem" ["u32"] [r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- remint-half-pair-destination: STRICTER
example : verdict (ins "rem" ["s32"] [r "%hx", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- remint-constants
example : verdict (ins "rem" ["u32"] [r "%r", n 7, n 2])
    = .accepted := by decide +kernel
-- remint-constant-first
example : verdict (ins "rem" ["s64"] [r "%d", neg 7, r "%d"])
    = .accepted := by decide +kernel
-- remint-negative-constant: the low 32 bits: `0xffffffff`
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", neg 1])
    = .accepted := by decide +kernel
-- remint-constant-too-big: a constant is cut to the type: 70000 is 4464 as a `.u16`
example : verdict (ins "rem" ["u16"] [r "%h", r "%h", n 70000])
    = .accepted := by decide +kernel
-- remint-constant-cut-to-zero: the low 16 bits of 65536 are zero: a remainder by zero
example : verdict (ins "rem" ["u16"] [r "%h", r "%h", n 65536])
    = .accepted := by decide +kernel
-- remint-constant-zero: a constant divisor of zero is assembled, also with a constant dividend
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", n 0])
    = .accepted := by decide +kernel
-- remint-constants-by-zero
example : verdict (ins "rem" ["s64"] [r "%d", n 7, n 0])
    = .accepted := by decide +kernel
-- remint-constant-overflow: the smallest signed number and -1, as constants
example : verdict (ins "rem" ["s32"] [r "%s", neg 2147483648, neg 1])
    = .accepted := by decide +kernel
-- remint-signed-constant
example : verdict (ins "rem" ["s16"] [r "%sh", n 65535, r "%sh"])
    = .accepted := by decide +kernel
-- remint-warp-size
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- remint-float-constant
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- remint-single-constant
example : verdict (ins "rem" ["u32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r"])
    = .invalid := by decide +kernel
-- remint-double-constant
example : verdict (ins "rem" ["u64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), r "%d"])
    = .invalid := by decide +kernel
-- remint-component-source
example : verdict (ins "rem" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- remint-bits-component-source
example : verdict (ins "rem" ["u32"] [r "%r", sel "%vb" 0, sel "%v" 2])
    = .accepted := by decide +kernel
-- remint-component-destination
example : verdict (ins "rem" ["u32"] [sel "%v" 3, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- remint-16-component
example : verdict (ins "rem" ["u16"] [sel "%vh" 1, sel "%vh" 0, n 7])
    = .accepted := by decide +kernel
-- remint-64-component-destination: with a 64-bit type ptxas takes no component: its `<builtin>` subroutine does not parse it, as for `div`
example : verdict (ins "rem" ["u64"] [sel "%vd" 0, r "%d", r "%d"])
    = .invalid := by decide +kernel
-- remint-64-component-source
example : verdict (ins "rem" ["s64"] [r "%d", r "%d", sel "%vd" 1])
    = .invalid := by decide +kernel
-- remint-64-component-dividend
example : verdict (ins "rem" ["u64"] [r "%d", sel "%vd" 0, r "%bd"])
    = .invalid := by decide +kernel
-- remint-64-guard-component
example : verdict (ins "rem" ["u64"] [sel "%vd" 1, r "%d", r "%d"] (gd "%p"))
    = .invalid := by decide +kernel
-- remint-64-u64-component-destination
example : verdictOf [.decl { decl .reg u64 "%vu" with type := .data ⟨u64, 2⟩ },
    ins "rem" ["u64"] [sel "%vu" 1, r "%d", r "%d"]] = .invalid := by decide +kernel
-- remint-64-u64-component-source
example : verdictOf [.decl { decl .reg u64 "%vu" with type := .data ⟨u64, 2⟩ },
    ins "rem" ["u64"] [r "%d", sel "%vu" 0, r "%d"]] = .invalid := by decide +kernel
-- remint-64-s64-component-source
example : verdictOf [.decl { decl .reg s64 "%vs" with type := .data ⟨s64, 2⟩ },
    ins "rem" ["s64"] [r "%d", r "%d", sel "%vs" 0]] = .invalid := by decide +kernel
-- remint-64-s64-guard-component
example : verdictOf [.decl { decl .reg s64 "%vs" with type := .data ⟨s64, 2⟩ },
    ins "rem" ["s64"] [sel "%vs" 0, r "%d", r "%d"] (gd "%p" true)] = .invalid := by decide +kernel
-- remint-bucket
example : verdict (ins "rem" ["u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- remint-special-register
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- remint-not-predicate
example : verdict (ins "rem" ["u32"] [r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- remint-two-operands
example : verdict (ins "rem" ["u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- remint-four-operands
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- remint-address-operand
example : verdict (ins "rem" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- remint-vector-operand
example : verdict (ins "rem" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- remint-vector-register
example : verdict (ins "rem" ["u32"] [r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- remint-variable
example : verdict (ins "rem" ["u64"] [r "%d", r "%d", r "g"])
    = .invalid := by decide +kernel
-- remint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- remint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "rem" ["u32"] [r "%r", r "inc", r "%r"])
    = .invalid := by decide +kernel
-- remint-kernel: STRICTER
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- remint-guard
example : verdict (ins "rem" ["u32"] [r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- remint-guard-negated
example : verdict (ins "rem" ["s64"] [r "%d", r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- remint-guard-component-source
example : verdict (ins "rem" ["u32"] [r "%r", sel "%v" 0, r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- remint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/rem.py`).
example : verdict (ins "rem" ["u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- remint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "rem" ["s32"] [sel "%v" 0, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- remint-guard-16-component: DEVICE: D1
example : verdict (ins "rem" ["u16"] [sel "%vh" 1, r "%h", r "%h"] (gd "%p" true))
    = .undefined := by decide +kernel
-- remint-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "rem" ["u32"] [sel "%v" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### No floating-point `rem`

Chapter 9.7 has no floating-point `rem`, and `ptxas` refuses one: a floating-point type is no
type of `rem`, and every `rem` is integer `rem`. -/

-- remint-float: `rem` has no floating-point form in chapter 9.7: a floating-point type is no type of it
example : verdict (ins "rem" ["f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- remint-float-rounded
example : verdict (ins "rem" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- remint-double
example : verdict (ins "rem" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- remint-half
example : verdict (ins "rem" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- remint-float-approx
example : verdict (ins "rem" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- remint-integer-registers-float-type
example : verdict (ins "rem" ["f32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel

open PTX.Instructions in
example : ([["u32"], ["s64"], [], ["f32"], ["rn", "f32"], ["lo", "u32"]].map fun mods =>
        RemInt.claims { opcode := "rem", mods })
    = [true, true, true, true, true, true] := by decide +kernel
open PTX.Instructions in
example : (RemInt.claims { opcode := "div", mods := ["u32"] },
    RemInt.claims { opcode := "mul", mods := ["lo", "u32"] }) = (false, false) := by decide +kernel

/-! ### What the forms compute

"d = a % b;", of the two read as signed numbers for a signed type and as unsigned ones for
an unsigned type. "The behavior for negative numbers is machine-dependent and depends on
whether divide rounds toward zero or negative infinity": the remainder of the quotient
rounded toward zero has the sign of the dividend (the `%` of C), that of the quotient
rounded toward negative infinity the sign of the divisor. -/

/-- The remainder of the quotient rounded toward zero. -/
def truncated (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.RemInt.truncated t x y

/-- The remainder of the quotient rounded toward negative infinity. -/
def floored (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.RemInt.floored t x y

/-- Whether the two differ, and the oracle chooses. -/
def twoWays (t : DataType) (x y : BitVec t.width) : Bool :=
  PTX.Instructions.RemInt.twoWays t x y

/-- Whether the oracle is not asked for any value of the type. -/
def determined (t : DataType) (x y : BitVec t.width) : Bool :=
  PTX.Instructions.DivRem.determined t x y

-- Every combination of signs. 7 % 2 = 1 and -7 % -2 = -1, one value each; -7 by 2 is -1
-- (toward zero) or 1 (toward negative infinity), 7 by -2 is 1 or -1.
example : ((truncated s32 (7 : BitVec 32) 2, floored s32 (7 : BitVec 32) 2),
    (truncated s32 (0xfffffff9 : BitVec 32) 0xfffffffe, floored s32 (0xfffffff9 : BitVec 32) 0xfffffffe),
    (truncated s32 (0xfffffff9 : BitVec 32) 2, floored s32 (0xfffffff9 : BitVec 32) 2),
    (truncated s32 (7 : BitVec 32) 0xfffffffe, floored s32 (7 : BitVec 32) 0xfffffffe))
    = ((1, 1), (0xffffffff, 0xffffffff), (0xffffffff, 1), (1, 0xffffffff)) := by decide +kernel
example : [twoWays s32 (7 : BitVec 32) 2, twoWays s32 (0xfffffff9 : BitVec 32) 0xfffffffe,
    twoWays s32 (0xfffffff9 : BitVec 32) 2, twoWays s32 (7 : BitVec 32) 0xfffffffe]
    = [false, false, true, true] := by decide +kernel
-- -6 by 4: -2 or 2; an exact division has one remainder, 0, whatever the signs.
example : (truncated s16 (0xfffa : BitVec 16) 4, floored s16 (0xfffa : BitVec 16) 4,
    twoWays s16 (0xfffa : BitVec 16) 4, twoWays s16 (0xfffa : BitVec 16) 3,
    truncated s16 (0xfffa : BitVec 16) 3, twoWays s64 (6 : BitVec 64) 0xfffffffffffffffd)
    = (0xfffe, 2, true, false, 0, false) := by decide +kernel
-- The type says whether the operands are signed: the same bits unsigned, one remainder.
example : (truncated u32 (0xfffffff9 : BitVec 32) 2, floored u32 (0xfffffff9 : BitVec 32) 2,
    twoWays u32 (0xfffffff9 : BitVec 32) 2, truncated u16 (0xfff9 : BitVec 16) 3,
    twoWays u64 (0xfffffffffffffff9 : BitVec 64) 2)
    = (1, 1, false, 0, false) := by decide +kernel
-- The example of the section, `rem.s32 x,x,8;`: 123 gives 3; -123 gives -3 or 5.
example : (truncated s32 (123 : BitVec 32) 8, twoWays s32 (123 : BitVec 32) 8,
    truncated s32 (0xffffff85 : BitVec 32) 8, floored s32 (0xffffff85 : BitVec 32) 8)
    = (3, false, 0xfffffffd, 5) := by decide +kernel
-- 64 bits, and the edges.
example : (truncated u64 (0xffffffffffffffff : BitVec 64) 10,
    truncated s64 (0x8000000000000000 : BitVec 64) 3,
    floored s64 (0x8000000000000000 : BitVec 64) 3,
    truncated s64 (0x8000000000000001 : BitVec 64) 0xffffffffffffffff,
    truncated u64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef,
    truncated s16 (0x7fff : BitVec 16) 0x8000, floored s16 (0x7fff : BitVec 16) 0x8000)
    = (5, 0xfffffffffffffffe, 1, 0, 0xcfe111ed211300, 0x7fff, 0xffff) := by decide +kernel

-- What the oracle is not asked for any value of the type: not a divisor of zero, and not
-- the smallest signed number and -1. Both remainders there are 0, and `twoWays` is false.
example : [determined u32 (5 : BitVec 32) 0, determined s32 (0 : BitVec 32) 0,
    determined s16 (0x8000 : BitVec 16) 0xffff,
    determined s64 (0x8000000000000000 : BitVec 64) 0xffffffffffffffff,
    twoWays s16 (0x8000 : BitVec 16) 0xffff]
    = [false, false, false, false, false] := by decide +kernel
example : [determined u16 (0x8000 : BitVec 16) 0xffff, determined s16 (0x8001 : BitVec 16) 0xffff,
    determined s16 (0x8000 : BitVec 16) 1, determined u64 (0 : BitVec 64) 7]
    = [true, true, true, true] := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : (RemInt.features ⟨s32, .bucket, .bucket, .bucket⟩,
    RemInt.features ⟨u64, .bucket, .bucket, .bucket⟩)
    = ([⟨".s32"⟩], [⟨".u64"⟩]) := by decide +kernel

/-- A kernel with one `rem` of type `t`, whose operands are the register `x`, is valid for
the version and the target. -/
def validOn (version : Version) (arch : Arch) (t x : String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u16 "%h", reg s32 "%x", reg u64 "%y",
        ins "rem" [t] [r x, r x, r x], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      [("u16", "%h"), ("u32", "%x"), ("u64", "%y"), ("s16", "%h"), ("s32", "%x"),
       ("s64", "%y")].map fun (t, x) => validOn v a t x)
    = List.replicate 3 (List.replicate 6 true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread, with the answers `1`, `0x1234`
and `0x9abc` for the oracle:

```
0  mov.s32 %a, -7
1  mov.s32 %b, 2
2  rem.s32 %c, %a, %b              // -1 or 1: the first answer of the oracle, 1
3  rem.u32 %d, %a, %b              // 0xfffffff9 mod 2 = 1: not asked
4  rem.s32 %e, %a, 0               // by zero: the second answer
5  rem.s32 %f, %a, -2              // -7 % -2 = -1, one remainder: not asked
6  rem.u16 %h, %h, 65539           // 0xfffe mod 3 = 2, the constant cut to 16 bits
7  rem.s32 %b, %b, %b              // the destination is a source: 0
8  setp.eq.s32 %q, %a, 0           // false
9  @%q rem.s32 %a, %a, 0           // not executed: the oracle is not asked
```

The third answer is left. On the device the instruction at 2 writes -1, the remainder of C,
and the one at 4 all ones (`scripts/probes/rem.py`); the model leaves both to the oracle,
the first among the two remainders.
-/

def regs : List Stmt :=
  [reg s32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg s32 "%e", reg s32 "%f",
   reg u16 "%h", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 7], ins "mov" ["s32"] [r "%b", n 2],
   ins "rem" ["s32"] [r "%c", r "%a", r "%b"],
   ins "rem" ["u32"] [r "%d", r "%a", r "%b"],
   ins "rem" ["s32"] [r "%e", r "%a", n 0],
   ins "rem" ["s32"] [r "%f", r "%a", neg 2],
   ins "rem" ["u16"] [r "%h", r "%h", n 65539],
   ins "rem" ["s32"] [r "%b", r "%b", r "%b"],
   ins "setp" ["eq", "s32"] [r "%q", r "%a", n 0],
   ins "rem" ["s32"] [r "%a", r "%a", n 0] (gd "%q")]

def kernelModule : Module :=
  modOf [kernel (regs ++ [ins "mov" ["u16"] [r "%h", n 0xfffe]] ++ body ++ [ret])]

/-- The registers 0 to 6 (`%a` to `%h`) after the body, run by one thread, and the answers
of the oracle that are left; nothing if the module is not valid or a step stops. -/
def results : Option (List (Option Nat) × List Nat) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate (body.length + 1) ⟨0, 0⟩)
      ⟨M, [1, 0x1234, 0x9abc]⟩).toOption.map fun s =>
      ((List.range 7).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[s32, s32, s32, u32, s32, s32, u16].getD k u32, 1⟩⟩).map
            BitVec.toNat, s.oracle)

example : results = some ([some 0xfffffff9, some 0, some 1, some 1, some 0x1234,
    some 0xffffffff, some 2], [0x9abc]) := by
  decide +kernel

/-! ### The smallest signed number by -1

has no defined behaviour: a thread that comes to it stops with undefined behaviour, for the
reason `DivRem.overflowReason "rem"`, whatever the oracle could answer. Both remainders are 0
there, and the device gives 0; the model keeps the pair undefined, as `a % b` is in C where
`a / b` cannot be represented. Here with `.s16`, from registers, and with `.s64`, from
constants:

```
0  mov.s16 %h, -32768
1  mov.s16 %m, -1
2  rem.s16 %h, %h, %m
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
       ins "rem" ["s16"] [r "%h", r "%h", r "%m"]]
    = some (some (2, .failed (.undefined (PTX.Instructions.DivRem.overflowReason "rem")))) := by
  decide +kernel
example : stops [reg s64 "%d"] [ins "rem" ["s64"] [r "%d", neg 9223372036854775808, neg 1]]
    = some (some (0, .failed (.undefined (PTX.Instructions.DivRem.overflowReason "rem")))) := by
  decide +kernel
-- The same bits unsigned, and the smallest number but one: defined, and the run goes on.
example : stops [reg u16 "%h", reg s16 "%s"]
      [ins "rem" ["u16"] [r "%h", n 32768, n 65535], ins "rem" ["s16"] [r "%s", neg 32767, neg 1]]
    = some none := by
  decide +kernel

end PTX.Tests.Instructions.RemInt
