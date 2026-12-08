module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `bfe` (9.7.1.20)

What the decoder of `PTXLean/Instructions/Bfe.lean` says, with one example for each probe on
`bfe` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
cases the text of the section names; when the instruction is there; and a kernel, stepped.

What the device gives for the forms, at every start and many lengths, is in
`Tests/Instructions/BfeVectors.lean`, which `scripts/probes/bfe-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Bfe

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The types: `.type = { .u32, .u64, .s32, .s64 }`, one modifier -/

-- bfe-u32
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- bfe-s32
example : verdict (ins "bfe" ["s32"] [r "%s", r "%s", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bfe-u64
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", n 3, n 4])
    = .accepted := by decide +kernel
-- bfe-s64
example : verdict (ins "bfe" ["s64"] [r "%d", r "%bd", n 60, n 8])
    = .accepted := by decide +kernel
-- bfe-u64-registers: with `.u64` and `.s64` a register `b` or `c` above 255 has no meaning in the model, at run time: the device reads all of its bits (D18, `scripts/probes/bfe.py`)
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bfe-s64-registers
example : verdict (ins "bfe" ["s64"] [r "%bd", r "%bd", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-u64-register-start
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", r "%r", n 8])
    = .accepted := by decide +kernel
-- bfe-s64-register-length
example : verdict (ins "bfe" ["s64"] [r "%d", r "%d", n 8, r "%s"])
    = .accepted := by decide +kernel
-- bfe-u64-bits-registers
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- bfe-s64-component-start: with the 64-bit types `b` in any component is read as the section says (D20 is of the 32-bit types)
example : verdict (ins "bfe" ["s64"] [r "%d", r "%d", sel "%v" 2, n 4])
    = .accepted := by decide +kernel
-- bfe-u64-zero-length: the witness of the review: the length 0, and a start in a register
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", r "%r", n 0])
    = .accepted := by decide +kernel
-- bfe-example: the example of the section, `bfe.b32 d,a,start,len;`: `.b32` is no type of the syntax
example : verdict (ins "bfe" ["b32"] [r "%br", r "%br", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- bfe-b64
example : verdict (ins "bfe" ["b64"] [r "%bd", r "%bd", n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-b16
example : verdict (ins "bfe" ["b16"] [r "%bh", r "%bh", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-u16
example : verdict (ins "bfe" ["u16"] [r "%h", r "%h", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-s16
example : verdict (ins "bfe" ["s16"] [r "%sh", r "%sh", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-u8
example : verdict (ins "bfe" ["u8"] [r "%b", r "%b", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-u128
example : verdict (ins "bfe" ["u128"] [r "%q", r "%q", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-f32
example : verdict (ins "bfe" ["f32"] [r "%f", r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-pred
example : verdict (ins "bfe" ["pred"] [r "%p", r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-no-type
example : verdict (ins "bfe" [] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-type-twice
example : verdict (ins "bfe" ["u32", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-two-types
example : verdict (ins "bfe" ["u32", "s32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-sat
example : verdict (ins "bfe" ["sat", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-cc
example : verdict (ins "bfe" ["cc", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-wrap
example : verdict (ins "bfe" ["wrap", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-vector-modifier
example : verdict (ins "bfe" ["v2", "u32"] [r "%w", r "%w", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### `a` and `d`: a register of an integer or bit-size type of the size (5.2.1) -/

-- bfe-bits-registers
example : verdict (ins "bfe" ["u32"] [r "%br", r "%br", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-signed-unsigned
example : verdict (ins "bfe" ["u32"] [r "%s", r "%s", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-unsigned-signed
example : verdict (ins "bfe" ["s32"] [r "%r", r "%br", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-64-bits
example : verdict (ins "bfe" ["s64"] [r "%bd", r "%d", n 1, n 2])
    = .accepted := by decide +kernel
-- bfe-float-destination
example : verdict (ins "bfe" ["u32"] [r "%f", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-float-source
example : verdict (ins "bfe" ["u32"] [r "%r", r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-double-source
example : verdict (ins "bfe" ["u64"] [r "%d", r "%fd", n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-double-destination
example : verdict (ins "bfe" ["s64"] [r "%fd", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-wider-source
example : verdict (ins "bfe" ["u32"] [r "%r", r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-wider-destination
example : verdict (ins "bfe" ["u32"] [r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-narrower-destination
example : verdict (ins "bfe" ["u64"] [r "%r", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-narrower-source
example : verdict (ins "bfe" ["u32"] [r "%r", r "%h", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-predicate-source
example : verdict (ins "bfe" ["u32"] [r "%r", r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-half-pair-destination: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "bfe" ["u32"] [r "%hx", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-half-pair-source: STRICTER
example : verdict (ins "bfe" ["s32"] [r "%r", r "%hx", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### `b` and `c`: "type .u32", a 32-bit integer register -/

-- bfe-start-s32
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- bfe-start-b32
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- bfe-length-s32
example : verdict (ins "bfe" ["s32"] [r "%s", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- bfe-length-b32
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%br"])
    = .accepted := by decide +kernel
-- bfe-start-u16
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-u16
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%h"])
    = .invalid := by decide +kernel
-- bfe-start-b16
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%bh", r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-u8
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%b", r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-u64
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- bfe-u64-start-u64
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- bfe-u64-length-b64
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", n 1, r "%bd"])
    = .invalid := by decide +kernel
-- bfe-start-f32
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-f32
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- bfe-start-half-pair
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-half-pair
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- bfe-start-pred
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-not-pred
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-special-register
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%laneid", r "%r"])
    = .invalid := by decide +kernel
-- bfe-special-register
example : verdict (ins "bfe" ["u32"] [r "%r", r "%laneid", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-vector
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%w", r "%r"])
    = .invalid := by decide +kernel

/-! ### Constants: `a` any integer constant, its low bits; `b` and `c` "restricted to the 8-bit value range 0..255" -/

-- bfe-constants
example : verdict (ins "bfe" ["u32"] [r "%r", n 1, n 2, n 3])
    = .accepted := by decide +kernel
-- bfe-constant-source
example : verdict (ins "bfe" ["u32"] [r "%r", n 5, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-negative-source
example : verdict (ins "bfe" ["s32"] [r "%s", neg 1, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-constant-too-big
example : verdict (ins "bfe" ["u32"] [r "%r", n 0x100000001, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-warp-size
example : verdict (ins "bfe" ["u32"] [r "%r", .const .warpSize, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-field-warp-size
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const .warpSize, .const .warpSize])
    = .accepted := by decide +kernel
-- bfe-field-255
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", n 255, n 255])
    = .accepted := by decide +kernel
-- bfe-field-zero
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", n 0, n 0])
    = .accepted := by decide +kernel
-- bfe-start-256
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", n 256, r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-256
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", n 256])
    = .invalid := by decide +kernel
-- bfe-length-300
example : verdict (ins "bfe" ["s32"] [r "%s", r "%s", r "%r", n 300])
    = .invalid := by decide +kernel
-- bfe-start-negative
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", neg 1, r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-negative
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", neg 1])
    = .invalid := by decide +kernel
-- bfe-start-wide
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", n 0x100000001, r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-sign
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", n 0x80000000, r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-65536
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", n 65536, n 8])
    = .invalid := by decide +kernel
-- bfe-length-65535
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", n 65535])
    = .invalid := by decide +kernel
-- bfe-start-all-ones
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", n 0xffffffffffffffff, r "%r"])
    = .invalid := by decide +kernel
-- bfe-u64-start-wide
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", n 0x100000003, n 4])
    = .invalid := by decide +kernel
-- bfe-start-expression
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.bin .sub (.int 256) (.int 1)), r "%r"])
    = .accepted := by decide +kernel
-- bfe-start-negative-zero
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", neg 0, r "%r"])
    = .accepted := by decide +kernel
-- bfe-start-unsigned
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.int 5 true), r "%r"])
    = .accepted := by decide +kernel
-- bfe-start-masked
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.bin .band (.bin .sub (.int 0) (.int 1)) (.int 255)), r "%r"])
    = .accepted := by decide +kernel
-- bfe-start-unsigned-cast
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.un .toU64 (.int 5)), r "%r"])
    = .accepted := by decide +kernel
-- bfe-start-shift
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.bin .shl (.int 1) (.int 8)), r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-complement
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.un .compl (.int 0xffffff00)), r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-signed-cast
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .const (.un .toS64 (.un .neg (.int 1))), r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-decimal
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", dec 1.0, r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-single
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- bfe-single-source
example : verdict (ins "bfe" ["u32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-double-constant
example : verdict (ins "bfe" ["u64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-decimal-source
example : verdict (ins "bfe" ["u64"] [r "%d", dec 1.5, n 1, n 2])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- bfe-components: DEVICE: D20. `b` in a component other than the first is read as 0, and `c` with it (`scripts/probes/bfe.py`).
example : verdict (ins "bfe" ["u32"] [sel "%v" 0, sel "%v" 1, sel "%v" 2, sel "%v" 3])
    = .undefined := by decide +kernel
-- bfe-components-start-first
example : verdict (ins "bfe" ["u32"] [sel "%v" 1, sel "%v" 2, sel "%v" 0, sel "%v" 3])
    = .accepted := by decide +kernel
-- bfe-64-component
example : verdict (ins "bfe" ["s64"] [sel "%vd" 0, sel "%vd" 1, n 3, n 7])
    = .accepted := by decide +kernel
-- bfe-component-start: DEVICE: D20
example : verdict (ins "bfe" ["s32"] [r "%s", r "%s", sel "%vb" 1, r "%r"])
    = .undefined := by decide +kernel
-- bfe-component-start-w: DEVICE: D20
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", sel "%v" 3, n 8])
    = .undefined := by decide +kernel
-- bfe-component-start-first
example : verdict (ins "bfe" ["s32"] [r "%s", r "%s", sel "%vb" 0, r "%r"])
    = .accepted := by decide +kernel
-- bfe-component-length
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", sel "%v" 3])
    = .accepted := by decide +kernel
-- bfe-same-registers
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfe-bucket
example : verdict (ins "bfe" ["u32"] [.atom .bucket, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-constant-destination
example : verdict (ins "bfe" ["u32"] [n 0, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-vector-register
example : verdict (ins "bfe" ["u32"] [r "%w", r "%w", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-three-operands
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-five-operands
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-address-operand
example : verdict (ins "bfe" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-address
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- bfe-vector-operand
example : verdict (ins "bfe" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-variable
example : verdict (ins "bfe" ["u64"] [r "%d", r "g", n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "bfe" ["u64"] [r "%d", .atom (.sum "g" (.int 4)), n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-start-variable-offset: STRICTER: the same as `b`
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-variable-offset: STRICTER: the same as `c`
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- bfe-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "bfe" ["u64"] [r "%d", r "inc", n 1, n 2])
    = .invalid := by decide +kernel
-- bfe-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "bfe" ["u32"] [r "%r", r "k", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfe-start-function
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "inc", r "%r"])
    = .invalid := by decide +kernel
-- bfe-length-kernel
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- bfe-guard
example : verdict (ins "bfe" ["u32"] [r "%r", r "%r", r "%r", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- bfe-guard-negated
example : verdict (ins "bfe" ["s64"] [r "%d", r "%d", n 1, n 2] (gd "%p" true))
    = .accepted := by decide +kernel
-- bfe-guard-component-source
example : verdict (ins "bfe" ["s32"] [r "%s", sel "%v" 0, r "%r", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- bfe-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bfe.py`).
example : verdict (ins "bfe" ["u32"] [sel "%v" 1, r "%r", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- bfe-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "bfe" ["s32"] [sel "%v" 0, r "%s", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- bfe-guard-64-component: DEVICE: D1
example : verdict (ins "bfe" ["u64"] [sel "%vd" 1, r "%d", n 1, n 2] (gd "%p" true))
    = .undefined := by decide +kernel
-- bfe-guard-not-ptx: the operands are checked before the guard and before D20
example : verdict (ins "bfe" ["u32"] [sel "%v" 1, r "%f", r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- bfe-guard-constant-not-ptx
example : verdict (ins "bfe" ["u32"] [sel "%v" 1, r "%r", n 256, r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- bfe-u64-register-not-ptx
example : verdict (ins "bfe" ["u64"] [r "%d", r "%d", r "%r", n 256])
    = .invalid := by decide +kernel

/-! ### What the forms compute

The semantics block, bit by bit (`Bfe.value`): `pos = b & 0xff`, `len = c & 0xff`, the sign
bit `sbit` 0 for the unsigned types and for a length of zero, else `a[min(pos+len-1,msb)]`,
and `d[i] = (i<len && pos+i<=msb) ? a[pos+i] : sbit`. -/

/-- The value of `bfe.t` for `a`, `b` and `c`. -/
def value (t : DataType) (x : BitVec t.width) (b c : BitVec 32) : BitVec t.width :=
  PTX.Instructions.Bfe.value t x b c

-- "If the bit field length is zero, the result is zero", also for the signed types.
example : (value u32 (0xcafef00d : BitVec 32) 4 0, value s32 (0xcafef00d : BitVec 32) 4 0,
    value s64 (0x8000000000000000 : BitVec 64) 63 0) = (0, 0, 0) := by decide +kernel

-- "If the start position is beyond the msb of the input, the destination d is filled with
-- the replicated sign bit of the extracted field": 0 for the unsigned types; for the signed
-- ones the bit at `min(pos+len-1, msb)`, which is the msb of `a`.
example : (value u32 (0xcafef00d : BitVec 32) 32 8, value s32 (0xcafef00d : BitVec 32) 32 8,
    value s32 (0x4afef00d : BitVec 32) 40 1, value u64 (0xdeadbeefcafef00d : BitVec 64) 64 255,
    value s64 (0xdeadbeefcafef00d : BitVec 64) 200 3)
    = (0, 0xffffffff, 0, 0, 0xffffffffffffffff) := by decide +kernel

-- A field that runs beyond the msb: the bits of `a` from `pos` to the msb, and above them
-- zeros for the unsigned types and the msb of `a` for the signed ones (the sign bit "msb of
-- input a if the extracted field extends beyond the msb of a").
example : (value u32 (0xcafef00d : BitVec 32) 28 8, value s32 (0xcafef00d : BitVec 32) 28 8,
    value u64 (0xdeadbeefcafef00d : BitVec 64) 60 255,
    value s64 (0xdeadbeefcafef00d : BitVec 64) 60 255)
    = (0xc, 0xfffffffc, 0xd, 0xfffffffffffffffd) := by decide +kernel

-- A field within the type: zero-extended for the unsigned types, and for the signed ones
-- extended with its own top bit ("msb of extracted field, otherwise").
example : (value u32 (0xcafef00d : BitVec 32) 0 4, value s32 (0xcafef00d : BitVec 32) 0 4,
    value s32 (0xcafef00d : BitVec 32) 8 4, value s32 (0xcafef00d : BitVec 32) 12 4,
    value s32 (0xcafef00d : BitVec 32) 16 16)
    = (0xd, 0xfffffffd, 0, 0xffffffff, 0xffffcafe) := by decide +kernel

-- The field of one bit at the msb, of two bits ending there, and the whole value.
example : (value s32 (0xcafef00d : BitVec 32) 31 1, value u32 (0xcafef00d : BitVec 32) 31 1,
    value s32 (0xcafef00d : BitVec 32) 30 2, value u32 (0xcafef00d : BitVec 32) 0 32,
    value s32 (0xcafef00d : BitVec 32) 0 255, value s64 (0xdeadbeefcafef00d : BitVec 64) 0 64)
    = (0xffffffff, 1, 0xffffffff, 0xcafef00d, 0xcafef00d, 0xdeadbeefcafef00d) := by
  decide +kernel

-- Only the low 8 bits of `b` and `c` count ("pos = b & 0xff", "len = c & 0xff"). With
-- `.u64` and `.s64` the device does not drop the others (`docs/deviations.md`, D18), and the
-- program stops there (below); the value is the section's.
example : (value u32 (0xcafef00d : BitVec 32) 0x100 0x108,
    value s32 (0xcafef00d : BitVec 32) 0x1004 0xffffff04,
    value u64 (0xdeadbeefcafef00d : BitVec 64) 0x100 0x108) = (0xd, 0, 0xd) := by
  decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "`bfe` requires `sm_20` or higher": every form names the
feature `bfe`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Bfe.features ⟨u32, .bucket, .bucket, .bucket, .bucket⟩,
    Bfe.features ⟨s64, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".u32"⟩, ⟨"bfe"⟩], [⟨".s64"⟩, ⟨"bfe"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨1, 4⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
      (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map
      (there PTX.Instructions.Bfe.feature))
    = [false, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `bfe` of this type and these operands is valid for the version and
the target. -/
def validOn (version : Version) (arch : Arch) (t : String) (ops : List Operand) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", reg u64 "%y", ins "bfe" [t] ops, ret]] version
      with target := { arch } }).toOption.isSome

example : ([("u32", [r "%x", r "%x", r "%x", r "%x"]), ("s32", [r "%x", r "%x", r "%x", n 7]),
      ("u64", [r "%y", r "%y", n 3, n 4]), ("s64", [r "%y", r "%y", n 60, n 8])].all fun (t, ops) =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t ops && validOn ⟨8, 3⟩ ⟨90, .a⟩ t ops &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t ops && validOn ⟨9, 5⟩ ⟨121, .a⟩ t ops) = true := by
  decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xcafef00d
1  mov.u32 %b, 0x108              // the start 8, with a bit above the low 8
2  bfe.u32 %c, %a, %b, 8          // 0xf0
3  bfe.s32 %d, %a, %b, 8          // the field 0xf0, its top bit set: 0xfffffff0
4  bfe.s32 %e, %a, 28, 8          // beyond the msb: the sign of %a above 0xc, 0xfffffffc
5  mov.u64 %f, 0xdeadbeefcafef00d
6  bfe.u64 %f, %f, 60, 8          // 0xd
7  bfe.s64 %g, %f, 0, 4           // 0b1101, its top bit set: 0xfffffffffffffffd
8  bfe.u32 %h, %a, 40, 255        // the start beyond the msb: 0
9  setp.eq.u32 %q, %h, 0          // true
10 @!%q bfe.u32 %h, %a, 0, 32     // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg u32 "%b", reg u32 "%c", reg s32 "%d", reg s32 "%e", reg u64 "%f",
   reg s64 "%g", reg u32 "%h", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xcafef00d], ins "mov" ["u32"] [r "%b", n 0x108],
   ins "bfe" ["u32"] [r "%c", r "%a", r "%b", n 8],
   ins "bfe" ["s32"] [r "%d", r "%a", r "%b", n 8],
   ins "bfe" ["s32"] [r "%e", r "%a", n 28, n 8],
   ins "mov" ["u64"] [r "%f", n 0xdeadbeefcafef00d],
   ins "bfe" ["u64"] [r "%f", r "%f", n 60, n 8],
   ins "bfe" ["s64"] [r "%g", r "%f", n 0, n 4],
   ins "bfe" ["u32"] [r "%h", r "%a", n 40, n 255],
   ins "setp" ["eq", "u32"] [r "%q", r "%h", n 0],
   ins "bfe" ["u32"] [r "%h", r "%a", n 0, n 32] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 7 (`%a` to `%h`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 8).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, u32, u32, s32, s32, u64, s64, u32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0xcafef00d, some 0x108, some 0xf0, some 0xfffffff0,
    some 0xfffffffc, some 0xd, some 0xfffffffffffffffd, some 0] := by
  decide +kernel

/-! ### `.u64` and `.s64` with `b` or `c` above 255 (D18)

The form decodes; its program stops as unsupported where `b` or `c`, read as `.u32`, is above
255 with a 64-bit type (`Bfe.outside`, `Bfe.behaves_exec_outside`), and gives the section's
result otherwise. With the 32-bit types it never stops.

```
0  mov.u64 %f, 0xdeadbeefcafef00d
1  mov.u32 %b, B
2  bfe.u64 %f, %f, %b, 8
```
-/

open PTX.Instructions in
example : (Bfe.outside u64 0x100 8, Bfe.outside s64 3 0x105, Bfe.outside u64 255 255,
    Bfe.outside u32 0x100 0xffffffff, Bfe.outside s32 0x80000000 0x80000000)
    = (true, true, false, false, false) := by decide +kernel

/-- The module with the start `start` in a register. -/
def wideModule (start : Nat) : Module :=
  modOf [kernel [reg u64 "%f", reg u32 "%b",
    ins "mov" ["u64"] [r "%f", n 0xdeadbeefcafef00d], ins "mov" ["u32"] [r "%b", n start],
    ins "bfe" ["u64"] [r "%f", r "%f", r "%b", n 8], ret]]

/-- How the run ended: with this value in `%f`, or stopped as unsupported. -/
inductive Outcome where
  | value (v : Nat)
  | stopped
deriving DecidableEq

/-- After the three instructions, run by one thread: `%f`, or `stopped` if the program
stopped as unsupported; nothing if the module is not valid or the run stops otherwise. -/
def wideResult (start : Nat) : Option Outcome :=
  ((PTX.Instructions.checkModule (wideModule start)).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (List.replicate 3 ⟨0, 0⟩) ⟨M, []⟩ with
    | .ok s => ((s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨0, ⟨u64, 1⟩⟩).map fun v => .value v.toNat)
    | .error (.failed (.unsupported _)) => some .stopped
    | .error _ => none

-- From 60: `0xd`; from 255, beyond the msb: 0; from 256 and `0x13c`: no meaning, where the
-- section would start at 0 and at 60 and the device starts at 256 and 316.
example : (wideResult 60, wideResult 255, wideResult 0x100, wideResult 0x13c)
    = (some (.value 0xd), some (.value 0), some .stopped, some .stopped) := by decide +kernel

end PTX.Tests.Instructions.Bfe
