module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `bfind` (9.7.1.17)

What the decoder of `PTXLean/Instructions/Bfind.lean` says, with one example for each probe
on `bfind` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute at the
edges of the types, at every single bit and every single bit complemented, and that this is
what the count of `clz` says for an unsigned type; when they are there; and a kernel,
stepped.

What the device gives for the eight forms is in `Tests/Instructions/BfindVectors.lean`,
which `scripts/probes/bfind-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Bfind

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The forms: `bfind.type` and `bfind.shiftamt.type`, `.type = { .u32, .u64, .s32, .s64 }` -/

-- bfind-u32: the example of the section, `bfind.u32  d, a;`
example : verdict (ins "bfind" ["u32"] [r "%r", r "%r2"]) = .accepted := by decide +kernel
-- bfind-s32
example : verdict (ins "bfind" ["s32"] [r "%r", r "%s"]) = .accepted := by decide +kernel
-- bfind-u64
example : verdict (ins "bfind" ["u64"] [r "%r", r "%d"]) = .accepted := by decide +kernel
-- bfind-s64
example : verdict (ins "bfind" ["s64"] [r "%r", r "%d"]) = .accepted := by decide +kernel
-- bfind-shiftamt-u32
example : verdict (ins "bfind" ["shiftamt", "u32"] [r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bfind-shiftamt-s32
example : verdict (ins "bfind" ["shiftamt", "s32"] [r "%s", r "%s"])
    = .accepted := by decide +kernel
-- bfind-shiftamt-u64
example : verdict (ins "bfind" ["shiftamt", "u64"] [r "%r", r "%d"])
    = .accepted := by decide +kernel
-- bfind-shiftamt-s64: the example of the section, `bfind.shiftamt.s64  cnt, X;  // cnt is .u32`
example : verdict (ins "bfind" ["shiftamt", "s64"] [r "%r", r "%d"])
    = .accepted := by decide +kernel
-- bfind-u32-shiftamt: STRICTER: the syntax has `.shiftamt` before the type
example : verdict (ins "bfind" ["u32", "shiftamt"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-s64-shiftamt: STRICTER
example : verdict (ins "bfind" ["s64", "shiftamt"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- bfind-shiftamt-twice: STRICTER: the syntax has `.shiftamt` once
example : verdict (ins "bfind" ["shiftamt", "shiftamt", "u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfind-shiftamt-around: STRICTER
example : verdict (ins "bfind" ["shiftamt", "u32", "shiftamt"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfind-b32
example : verdict (ins "bfind" ["b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-b64
example : verdict (ins "bfind" ["b64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- bfind-shiftamt-b32
example : verdict (ins "bfind" ["shiftamt", "b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-shiftamt-b64
example : verdict (ins "bfind" ["shiftamt", "b64"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- bfind-u16
example : verdict (ins "bfind" ["u16"] [r "%r", r "%h"]) = .invalid := by decide +kernel
-- bfind-u16-16
example : verdict (ins "bfind" ["u16"] [r "%h", r "%h"]) = .invalid := by decide +kernel
-- bfind-s16
example : verdict (ins "bfind" ["s16"] [r "%r", r "%sh"]) = .invalid := by decide +kernel
-- bfind-b16
example : verdict (ins "bfind" ["b16"] [r "%r", r "%bh"]) = .invalid := by decide +kernel
-- bfind-shiftamt-u16
example : verdict (ins "bfind" ["shiftamt", "u16"] [r "%r", r "%h"]) = .invalid := by decide +kernel
-- bfind-shiftamt-s16
example : verdict (ins "bfind" ["shiftamt", "s16"] [r "%r", r "%sh"])
    = .invalid := by decide +kernel
-- bfind-shiftamt-b16
example : verdict (ins "bfind" ["shiftamt", "b16"] [r "%r", r "%bh"])
    = .invalid := by decide +kernel
-- bfind-shiftamt-u8
example : verdict (ins "bfind" ["shiftamt", "u8"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- bfind-shiftamt-s8
example : verdict (ins "bfind" ["shiftamt", "s8"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- bfind-shiftamt-b128
example : verdict (ins "bfind" ["shiftamt", "b128"] [r "%r", r "%q"])
    = .invalid := by decide +kernel
-- bfind-shiftamt-f32
example : verdict (ins "bfind" ["shiftamt", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- bfind-shiftamt-f64
example : verdict (ins "bfind" ["shiftamt", "f64"] [r "%r", r "%fd"])
    = .invalid := by decide +kernel
-- bfind-shiftamt-pred
example : verdict (ins "bfind" ["shiftamt", "pred"] [r "%r", r "%p"])
    = .invalid := by decide +kernel
-- bfind-u8
example : verdict (ins "bfind" ["u8"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- bfind-s8
example : verdict (ins "bfind" ["s8"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- bfind-b128
example : verdict (ins "bfind" ["b128"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- bfind-f32
example : verdict (ins "bfind" ["f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- bfind-f64
example : verdict (ins "bfind" ["f64"] [r "%r", r "%fd"]) = .invalid := by decide +kernel
-- bfind-pred
example : verdict (ins "bfind" ["pred"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- bfind-no-type
example : verdict (ins "bfind" [] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-shiftamt-no-type
example : verdict (ins "bfind" ["shiftamt"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-type-twice
example : verdict (ins "bfind" ["u32", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-two-types
example : verdict (ins "bfind" ["u32", "s32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-shiftamt-two-types
example : verdict (ins "bfind" ["shiftamt", "u32", "s32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfind-pred-and-type
example : verdict (ins "bfind" ["pred", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-type-and-pred
example : verdict (ins "bfind" ["u32", "pred"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-sat
example : verdict (ins "bfind" ["sat", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-sat-after
example : verdict (ins "bfind" ["u32", "sat"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-shiftamt-sat
example : verdict (ins "bfind" ["shiftamt", "sat", "u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfind-shift
example : verdict (ins "bfind" ["shift", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-cc
example : verdict (ins "bfind" ["cc", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-ftz
example : verdict (ins "bfind" ["ftz", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-rounded
example : verdict (ins "bfind" ["rn", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-hi
example : verdict (ins "bfind" ["hi", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-wide
example : verdict (ins "bfind" ["wide", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-sync
example : verdict (ins "bfind" ["sync", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-vector-modifier
example : verdict (ins "bfind" ["v2", "u32"] [r "%w", r "%w"]) = .invalid := by decide +kernel

/-! ### `d`: "destination d has type .u32", a register of `.u32`, `.s32` or `.b32`, whatever the type -/

-- bfind-signed-destination
example : verdict (ins "bfind" ["u32"] [r "%s", r "%r"]) = .accepted := by decide +kernel
-- bfind-bits-destination
example : verdict (ins "bfind" ["s32"] [r "%br", r "%s"]) = .accepted := by decide +kernel
-- bfind-u64-signed-destination
example : verdict (ins "bfind" ["u64"] [r "%s", r "%d"]) = .accepted := by decide +kernel
-- bfind-u64-bits-destination
example : verdict (ins "bfind" ["shiftamt", "s64"] [r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- bfind-wide-destination
example : verdict (ins "bfind" ["u32"] [r "%d", r "%r"]) = .invalid := by decide +kernel
-- bfind-u64-wide-destination
example : verdict (ins "bfind" ["u64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- bfind-u64-bits64-destination
example : verdict (ins "bfind" ["s64"] [r "%bd", r "%d"]) = .invalid := by decide +kernel
-- bfind-16-destination
example : verdict (ins "bfind" ["u32"] [r "%h", r "%r"]) = .invalid := by decide +kernel
-- bfind-float-destination
example : verdict (ins "bfind" ["u32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- bfind-double-destination
example : verdict (ins "bfind" ["u64"] [r "%fd", r "%d"]) = .invalid := by decide +kernel
-- bfind-predicate-destination
example : verdict (ins "bfind" ["u32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- bfind-half-pair-destination
example : verdict (ins "bfind" ["u32"] [r "%hx", r "%r"]) = .invalid := by decide +kernel

/-! ### `a`: "Operand a has the instruction type", a register of an integer or bit-size type of the size (5.2.1) -/

-- bfind-signed-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%s"]) = .accepted := by decide +kernel
-- bfind-unsigned-source
example : verdict (ins "bfind" ["s32"] [r "%r", r "%r"]) = .accepted := by decide +kernel
-- bfind-bits-source
example : verdict (ins "bfind" ["s32"] [r "%r", r "%br"]) = .accepted := by decide +kernel
-- bfind-u64-bits-source
example : verdict (ins "bfind" ["u64"] [r "%r", r "%bd"]) = .accepted := by decide +kernel
-- bfind-wide-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%d"]) = .invalid := by decide +kernel
-- bfind-wide-bits-source
example : verdict (ins "bfind" ["s32"] [r "%r", r "%bd"]) = .invalid := by decide +kernel
-- bfind-u64-32-source
example : verdict (ins "bfind" ["u64"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- bfind-16-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%h"]) = .invalid := by decide +kernel
-- bfind-s16-source
example : verdict (ins "bfind" ["s32"] [r "%r", r "%sh"]) = .invalid := by decide +kernel
-- bfind-8-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%b"]) = .invalid := by decide +kernel
-- bfind-float-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- bfind-s32-float-source
example : verdict (ins "bfind" ["s32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- bfind-double-source
example : verdict (ins "bfind" ["s64"] [r "%r", r "%fd"]) = .invalid := by decide +kernel
-- bfind-half-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%fh"]) = .invalid := by decide +kernel
-- bfind-b128-source
example : verdict (ins "bfind" ["u64"] [r "%r", r "%q"]) = .invalid := by decide +kernel
-- bfind-predicate-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%p"]) = .invalid := by decide +kernel
-- bfind-not-predicate
example : verdict (ins "bfind" ["u32"] [r "%r", .atom (.not "%p")]) = .invalid := by decide +kernel
-- bfind-half-pair-source: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "bfind" ["u32"] [r "%r", r "%hx"]) = .invalid := by decide +kernel
-- bfind-s32-half-pair-source: STRICTER
example : verdict (ins "bfind" ["s32"] [r "%r", r "%hx"]) = .invalid := by decide +kernel
-- bfind-shiftamt-half-pair-source: STRICTER
example : verdict (ins "bfind" ["shiftamt", "u32"] [r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- bfind-u64-half-pair-source: an `.f16x2` register has 32 bits: not a source of the 64-bit types
example : verdict (ins "bfind" ["u64"] [r "%r", r "%hx"]) = .invalid := by decide +kernel

/-! ### Constants: an integer constant, its low bits (4.5.1) -/

-- bfind-constant
example : verdict (ins "bfind" ["u32"] [r "%r", n 5]) = .accepted := by decide +kernel
-- bfind-negative-constant: the low 32 bits, `0xffffffff`: no non-sign bit, `0xffffffff` (`scripts/probes/bfind.py`)
example : verdict (ins "bfind" ["s32"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- bfind-u32-negative-constant
example : verdict (ins "bfind" ["u32"] [r "%r", neg 1]) = .accepted := by decide +kernel
-- bfind-constant-too-big
example : verdict (ins "bfind" ["u32"] [r "%r", n 0x100000000]) = .accepted := by decide +kernel
-- bfind-most-negative-constant: the most negative number: complemented `0x7fffffff`, bit 30
example : verdict (ins "bfind" ["s32"] [r "%r", neg 2147483648]) = .accepted := by decide +kernel
-- bfind-u64-constant
example : verdict (ins "bfind" ["u64"] [r "%r", n 0xffffffffffffffff])
    = .accepted := by decide +kernel
-- bfind-s64-most-negative-constant
example : verdict (ins "bfind" ["shiftamt", "s64"] [r "%r", neg 9223372036854775808])
    = .accepted := by decide +kernel
-- bfind-constant-expression
example : verdict (ins "bfind" ["u32"] [r "%r", .const (.bin .add (.int 1) (.int 2))])
    = .accepted := by decide +kernel
-- bfind-warp-size
example : verdict (ins "bfind" ["u32"] [r "%r", .const .warpSize]) = .accepted := by decide +kernel
-- bfind-single-constant
example : verdict (ins "bfind" ["u32"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- bfind-double-constant
example : verdict (ins "bfind" ["u64"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- bfind-decimal-constant
example : verdict (ins "bfind" ["u32"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- bfind-u64-decimal-constant
example : verdict (ins "bfind" ["u64"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- bfind-s32-single-constant
example : verdict (ins "bfind" ["s32"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- bfind-s64-double-constant
example : verdict (ins "bfind" ["s64"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- bfind-double-constant-32
example : verdict (ins "bfind" ["u32"] [r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- bfind-single-constant-64
example : verdict (ins "bfind" ["u64"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- bfind-shiftamt-single-constant
example : verdict (ins "bfind" ["shiftamt", "u32"] [r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- bfind-s32-decimal-constant
example : verdict (ins "bfind" ["s32"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- bfind-s64-decimal-constant
example : verdict (ins "bfind" ["s64"] [r "%r", dec 1.5]) = .invalid := by decide +kernel
-- bfind-shiftamt-decimal-constant
example : verdict (ins "bfind" ["shiftamt", "s64"] [r "%r", dec 1.5])
    = .invalid := by decide +kernel

/-! ### Components of a vector register: `a` in each is read as the section says (`scripts/probes/bfind.py`) -/

-- bfind-component-source
example : verdict (ins "bfind" ["u32"] [r "%r", sel "%v" 3]) = .accepted := by decide +kernel
-- bfind-component-source-y
example : verdict (ins "bfind" ["s32"] [r "%r", sel "%vb" 1]) = .accepted := by decide +kernel
-- bfind-u64-component-source
example : verdict (ins "bfind" ["s64"] [r "%r", sel "%vd" 1]) = .accepted := by decide +kernel
-- bfind-component-destination
example : verdict (ins "bfind" ["u32"] [sel "%v" 2, r "%r"]) = .accepted := by decide +kernel
-- bfind-u64-component-destination
example : verdict (ins "bfind" ["shiftamt", "u64"] [sel "%v" 1, sel "%vd" 0])
    = .accepted := by decide +kernel
-- bfind-bits-component-destination
example : verdict (ins "bfind" ["s32"] [sel "%vb" 1, r "%s"]) = .accepted := by decide +kernel
-- bfind-wide-component-destination
example : verdict (ins "bfind" ["u64"] [sel "%vd" 0, r "%d"]) = .invalid := by decide +kernel
-- bfind-half-component-source
example : verdict (ins "bfind" ["u32"] [r "%r", sel "%vh" 0]) = .invalid := by decide +kernel

/-! ### Other operands -/

-- bfind-same-register
example : verdict (ins "bfind" ["u32"] [r "%r", r "%r"]) = .accepted := by decide +kernel
-- bfind-bucket: `ptxas`: "Result discard mode is not allowed for instruction 'bfind'"
example : verdict (ins "bfind" ["u32"] [.atom .bucket, r "%r"]) = .invalid := by decide +kernel
-- bfind-constant-destination
example : verdict (ins "bfind" ["u32"] [n 5, r "%r"]) = .invalid := by decide +kernel
-- bfind-special-register
example : verdict (ins "bfind" ["u32"] [r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- bfind-vector-register
example : verdict (ins "bfind" ["u32"] [r "%w", r "%r"]) = .invalid := by decide +kernel
-- bfind-vector-register-source
example : verdict (ins "bfind" ["u32"] [r "%r", r "%w"]) = .invalid := by decide +kernel
-- bfind-address-operand
example : verdict (ins "bfind" ["u32"] [r "%r", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- bfind-vector-operand
example : verdict (ins "bfind" ["u32"] [r "%r", .braces [.ident "%r"]])
    = .invalid := by decide +kernel
-- bfind-variable
example : verdict (ins "bfind" ["u64"] [r "%r", r "g"]) = .invalid := by decide +kernel
-- bfind-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "bfind" ["u64"] [r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- bfind-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "bfind" ["u64"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- bfind-function-32: STRICTER
example : verdict (ins "bfind" ["u32"] [r "%r", r "inc"]) = .invalid := by decide +kernel
-- bfind-kernel: STRICTER
example : verdict (ins "bfind" ["u64"] [r "%r", r "k"]) = .invalid := by decide +kernel
-- bfind-one-operand
example : verdict (ins "bfind" ["u32"] [r "%r"]) = .invalid := by decide +kernel
-- bfind-three-operands
example : verdict (ins "bfind" ["u32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- bfind-guard
example : verdict (ins "bfind" ["u32"] [r "%r", r "%r2"] (gd "%p")) = .accepted := by decide +kernel
-- bfind-guard-negated
example : verdict (ins "bfind" ["shiftamt", "s64"] [r "%s", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- bfind-guard-same-register
example : verdict (ins "bfind" ["s32"] [r "%r", r "%r"] (gd "%p")) = .accepted := by decide +kernel
-- bfind-guard-component-source
example : verdict (ins "bfind" ["s32"] [r "%r", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- bfind-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bfind.py`).
example : verdict (ins "bfind" ["u32"] [sel "%v" 1, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- bfind-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "bfind" ["shiftamt", "s32"] [sel "%v" 0, r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- bfind-guard-u64-component: DEVICE: D1
example : verdict (ins "bfind" ["u64"] [sel "%v" 1, r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- bfind-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "bfind" ["u32"] [sel "%v" 1, r "%h"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

"For unsigned integers, bfind returns the bit position of the most significant 1. For
signed integers, bfind returns the bit position of the most significant 0 for negative
inputs and the most significant 1 for non-negative inputs. If .shiftamt is specified, bfind
returns the shift amount needed to left-shift the found bit into the most-significant bit
position. bfind returns 0xffffffff if no non-sign bit is found." Each edge below is a case
of `scripts/probes/bfind.py`, from a register and as a constant. -/

open PTX.Instructions in
/-- The result of `bfind{.shiftamt}.t` for the bits `x`. -/
def value (s : Bool) (t : DataType) (x : Nat) : Nat :=
  (PTX.Instructions.Bfind.value s t (BitVec.ofNat _ x)).toNat

-- The edges of `.u32`: `0`, `-1` (all ones), the most negative number `0x80000000`, `1`,
-- the largest positive `0x7fffffff`; with `.shiftamt` the shift, and `0xffffffff` where no
-- bit is found, which the block leaves as it is.
example : ([0, 0xffffffff, 0x80000000, 1, 0x7fffffff].map (value false u32),
    [0, 0xffffffff, 0x80000000, 1, 0x7fffffff].map (value true u32))
    = ([0xffffffff, 31, 31, 0, 30], [0xffffffff, 0, 0, 31, 1]) := by decide +kernel
-- `.s32`: `-1` has no non-sign bit; the most negative number, complemented `0x7fffffff`,
-- has bit 30.
example : ([0, 0xffffffff, 0x80000000, 1, 0x7fffffff].map (value false s32),
    [0, 0xffffffff, 0x80000000, 1, 0x7fffffff].map (value true s32))
    = ([0xffffffff, 0xffffffff, 30, 0, 30], [0xffffffff, 0xffffffff, 1, 31, 1]) := by decide +kernel
-- `.u64`, and `2^40 + 5`, whose highest bit is above bit 31.
example : ([0, 0xffffffffffffffff, 0x8000000000000000, 1, 0x7fffffffffffffff,
      0x10000000005].map (value false u64),
    [0, 0xffffffffffffffff, 0x8000000000000000, 1, 0x7fffffffffffffff,
      0x10000000005].map (value true u64))
    = ([0xffffffff, 63, 63, 0, 62, 40], [0xffffffff, 0, 0, 63, 1, 23]) := by decide +kernel
-- `.s64`: the same, and the complement of `2^40 + 5`, negative, whose highest 0 is bit 40.
example : ([0, 0xffffffffffffffff, 0x8000000000000000, 1, 0x7fffffffffffffff,
      0x10000000005, 0xfffffefffffffffa].map (value false s64),
    [0, 0xffffffffffffffff, 0x8000000000000000, 1, 0x7fffffffffffffff,
      0x10000000005, 0xfffffefffffffffa].map (value true s64))
    = ([0xffffffff, 0xffffffff, 62, 0, 62, 40, 40],
       [0xffffffff, 0xffffffff, 1, 63, 1, 23, 23]) := by decide +kernel
-- The examples of the section: `bfind.u32 d, a;` and `bfind.shiftamt.s64 cnt, X;` with the
-- values `scripts/probes/bfind.py` runs them with. `0xfffffff00000000f` is negative, its
-- complement `0x0000000ffffffff0` has bit 35, and the shift is 63 - 35.
example : (value false u32 0x00f00000, value true s64 0xfffffff00000000f) = (23, 28) := by
  decide +kernel

-- Every single bit `2^p` and every single bit complemented `~2^p`. Unsigned: the position,
-- and the shift `msb - p`; the complement has bit `msb` set, except that of `2^msb`.
-- Signed: `2^p` is non-negative below `msb`, and `2^msb` is the most negative number,
-- whose highest 0 is `msb - 1`; `~2^p` is negative except for `p = msb`, and its highest 0
-- is `p`, while `~2^msb` is the largest positive number.
example : ((List.range 32).all fun p =>
      value false u32 (2 ^ p) == p && value true u32 (2 ^ p) == 31 - p &&
      value false u32 (0xffffffff ^^^ 2 ^ p) == (if p == 31 then 30 else 31) &&
      value false s32 (2 ^ p) == (if p == 31 then 30 else p) &&
      value false s32 (0xffffffff ^^^ 2 ^ p) == (if p == 31 then 30 else p) &&
      value true s32 (0xffffffff ^^^ 2 ^ p) == (if p == 31 then 1 else 31 - p)) = true := by
  decide +kernel
example : ((List.range 64).all fun p =>
      value false u64 (2 ^ p) == p && value true u64 (2 ^ p) == 63 - p &&
      value false u64 (0xffffffffffffffff ^^^ 2 ^ p) == (if p == 63 then 62 else 63) &&
      value false s64 (2 ^ p) == (if p == 63 then 62 else p) &&
      value false s64 (0xffffffffffffffff ^^^ 2 ^ p) == (if p == 63 then 62 else p) &&
      value true s64 (0xffffffffffffffff ^^^ 2 ^ p) == (if p == 63 then 1 else 63 - p)) = true := by
  decide +kernel

open PTX.Instructions in
-- For an unsigned type `bfind` is `msb - clz a` and `bfind.shiftamt` is `clz a`
-- (`Bfind.value_unsigned`, `Bfind.value_shiftamt_unsigned`, proved); here at the highest
-- set bit at every position with the bits below it set, with `Clz.value` of `clz.b32`.
example : ((List.range 32).all fun p =>
      value false u32 (2 ^ (p + 1) - 1) ==
        31 - (PTX.Instructions.Clz.value b32 (BitVec.ofNat 32 (2 ^ (p + 1) - 1))).toNat &&
      value true u32 (2 ^ (p + 1) - 1) ==
        (PTX.Instructions.Clz.value b32 (BitVec.ofNat 32 (2 ^ (p + 1) - 1))).toNat) = true := by decide +kernel

open PTX.Instructions in
-- The destination is a `.u32` whatever the type.
example : (PTX.Instructions.Bfind.dstType.width,
    (PTX.Instructions.Bfind.value false u64 (0 : BitVec 64)).toNat)
    = (32, 0xffffffff) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "requires `sm_20` or higher": a form names its type and
the feature `bfind`, which the feature table has as the section says. Every version and
target in the range of the project (PTX 7.0 to 9.5) has it, so the row decides nothing
there; a module of an older version or target is checked against it too.
`scripts/probes/bfind.py` asks `ptxas` the eight forms at eight pairs of version and target
from PTX 7.0 and `sm_75`, and it takes each. -/

open PTX.Instructions in
example : (PTX.Instructions.Bfind.features ⟨false, u32, .bucket, .bucket⟩,
    PTX.Instructions.Bfind.features ⟨true, s64, .bucket, .bucket⟩)
    = ([⟨".u32"⟩, ⟨"bfind"⟩], [⟨".s64"⟩, ⟨"bfind"⟩]) := by decide +kernel
open PTX.Instructions in
example : (PTX.Instructions.table PTX.Instructions.Bfind.feature).isSome = true := by
  decide +kernel

/-- Whether `bfind` is there for a version and a target. -/
def there (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } PTX.Instructions.Bfind.feature

example : ([(⟨2, 0⟩, ⟨20, .base⟩), (⟨1, 4⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩),
      (⟨7, 0⟩, ⟨75, .base⟩), (⟨7, 0⟩, ⟨80, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 2⟩, ⟨120, .f⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map there)
    = [true, false, false, true, true, true, true, true] := by decide +kernel

/-- A kernel with one `bfind` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%r", reg u64 "%x",
        ins "bfind" mods [r "%r", if mods.getLast? == some "u32" || mods.getLast? == some "s32"
          then r "%r" else r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨75, .base⟩), (⟨7, 8⟩, ⟨90, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 2⟩, ⟨120, .f⟩)].map fun (v, a) =>
        [["u32"], ["s32"], ["u64"], ["s64"], ["shiftamt", "u32"], ["shiftamt", "s32"],
         ["shiftamt", "u64"], ["shiftamt", "s64"]].map (validOn v a))
    = List.replicate 4 (List.replicate 8 true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0x00f00000
1  bfind.u32 %c, %a                      // 23
2  mov.b64 %x, 0xfffffff00000000f
3  bfind.shiftamt.s64 %d, %x             // 28, to a .s32 register
4  bfind.s32 %e, -1                      // 0xffffffff
5  bfind.shiftamt.u64 %f, 0              // 0xffffffff
6  bfind.s32 %a, %a                      // the destination is the source: 23
7  setp.eq.u32 %q, %c, 23                // true
8  @!%q bfind.u32 %c, %e                 // not executed: %c stays 23
```
-/

def regs : List Stmt :=
  [reg b32 "%a", reg u32 "%c", reg b64 "%x", reg s32 "%d", reg b32 "%e", reg u32 "%f",
   reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0x00f00000],
   ins "bfind" ["u32"] [r "%c", r "%a"],
   ins "mov" ["b64"] [r "%x", n 0xfffffff00000000f],
   ins "bfind" ["shiftamt", "s64"] [r "%d", r "%x"],
   ins "bfind" ["s32"] [r "%e", neg 1],
   ins "bfind" ["shiftamt", "u64"] [r "%f", n 0],
   ins "bfind" ["s32"] [r "%a", r "%a"],
   ins "setp" ["eq", "u32"] [r "%q", r "%c", n 23],
   ins "bfind" ["u32"] [r "%c", r "%e"] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 5 (`%a` to `%f`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 6).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[b32, u32, b64, s32, b32, u32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results
    = some [some 23, some 23, some 0xfffffff00000000f, some 28, some 0xffffffff, some 0xffffffff] := by
  decide +kernel

end PTX.Tests.Instructions.Bfind
