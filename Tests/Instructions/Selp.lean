module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `selp` (9.7.7.3)

What the decoder of `PTXLean/Instructions/Selp.lean` says, with one example for each probe
on `selp` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from
which version and on which targets they are there; what the selection of
`PTXLean/Instructions/CompareSelect.lean` (`Select`) says for another type of `c`; and a
kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/SelpVectors.lean`, which
`scripts/probes/selp-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Selp

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64 }`, and no
other modifier. -/

-- selp-b16
example : verdict (ins "selp" ["b16"] [r "%bh", r "%bh", r "%bh", r "%p"]) = .accepted := by decide +kernel
-- selp-b32
example : verdict (ins "selp" ["b32"] [r "%br", r "%br", r "%br", r "%p"]) = .accepted := by decide +kernel
-- selp-b64
example : verdict (ins "selp" ["b64"] [r "%bd", r "%bd", r "%bd", r "%p"]) = .accepted := by decide +kernel
-- selp-u16
example : verdict (ins "selp" ["u16"] [r "%h", r "%h", r "%h", r "%p"]) = .accepted := by decide +kernel
-- selp-u32
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", r "%p"]) = .accepted := by decide +kernel
-- selp-u64
example : verdict (ins "selp" ["u64"] [r "%d", r "%d", r "%d", r "%p"]) = .accepted := by decide +kernel
-- selp-s16
example : verdict (ins "selp" ["s16"] [r "%sh", r "%sh", r "%sh", r "%p"]) = .accepted := by decide +kernel
-- selp-s32
example : verdict (ins "selp" ["s32"] [r "%s", r "%s", r "%s", r "%p"]) = .accepted := by decide +kernel
-- selp-s64
example : verdict (ins "selp" ["s64"] [r "%d", r "%d", r "%d", r "%p"]) = .accepted := by decide +kernel
-- selp-f32
example : verdict (ins "selp" ["f32"] [r "%f", r "%f", r "%f", r "%p"]) = .accepted := by decide +kernel
-- selp-f64
example : verdict (ins "selp" ["f64"] [r "%fd", r "%fd", r "%fd", r "%p"]) = .accepted := by decide +kernel
-- selp-example: the example of the section, `selp.s32 r0,r,g,p;`
example : verdict (ins "selp" ["s32"] [r "%s", r "%s", r "%r", r "%p"]) = .accepted := by decide +kernel
-- selp-example-guard: the example of the section, `@q selp.f32 f0,t,x,xp;`
example : verdict (ins "selp" ["f32"] [r "%f", r "%f", r "%f", r "%p"] (gd "%p2"))
    = .accepted := by decide +kernel
-- selp-u8
example : verdict (ins "selp" ["u8"] [r "%b", r "%b", r "%b", r "%p"]) = .invalid := by decide +kernel
-- selp-b8
example : verdict (ins "selp" ["b8"] [r "%b", r "%b", r "%b", r "%p"]) = .invalid := by decide +kernel
-- selp-pred
example : verdict (ins "selp" ["pred"] [r "%p", r "%p", r "%p2", r "%p"]) = .invalid := by decide +kernel
-- selp-f16
example : verdict (ins "selp" ["f16"] [r "%fh", r "%fh", r "%fh", r "%p"]) = .invalid := by decide +kernel
-- selp-f16x2
example : verdict (ins "selp" ["f16x2"] [r "%hx", r "%hx", r "%hx", r "%p"])
    = .invalid := by decide +kernel
-- selp-bf16
example : verdict (ins "selp" ["bf16"] [r "%bh", r "%bh", r "%bh", r "%p"])
    = .invalid := by decide +kernel
-- selp-b128
example : verdict (ins "selp" ["b128"] [r "%q", r "%q", r "%q", r "%p"]) = .invalid := by decide +kernel
-- selp-no-type
example : verdict (ins "selp" [] [r "%r", r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-type-twice
example : verdict (ins "selp" ["u32", "u32"] [r "%r", r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- selp-two-types
example : verdict (ins "selp" ["s32", "u32"] [r "%s", r "%s", r "%s", r "%p"])
    = .invalid := by decide +kernel
-- selp-ftz
example : verdict (ins "selp" ["ftz", "f32"] [r "%f", r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- selp-sat
example : verdict (ins "selp" ["sat", "s32"] [r "%s", r "%s", r "%s", r "%p"])
    = .invalid := by decide +kernel
-- selp-vector-modifier
example : verdict (ins "selp" ["v2", "u32"] [r "%w", r "%w", r "%w", r "%p"])
    = .invalid := by decide +kernel
-- selp-not-a-type
example : verdict (ins "selp" ["sync"] [r "%r", r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel

/-! ### The destination and the sources `a` and `b`

"Operands d, a, and b must be of the same type": by the rule of 5.2.1, a register of a type
compatible with the instruction type. -/

-- selp-mixed-registers
example : verdict (ins "selp" ["u32"] [r "%s", r "%r", r "%br", r "%p"]) = .accepted := by decide +kernel
-- selp-bit-float-registers
example : verdict (ins "selp" ["b32"] [r "%f", r "%br", r "%r", r "%p"]) = .accepted := by decide +kernel
-- selp-float-bit-registers
example : verdict (ins "selp" ["f32"] [r "%br", r "%f", r "%br", r "%p"]) = .accepted := by decide +kernel
-- selp-double-bit-registers
example : verdict (ins "selp" ["f64"] [r "%bd", r "%fd", r "%bd", r "%p"]) = .accepted := by decide +kernel
-- selp-half-registers
example : verdict (ins "selp" ["b16"] [r "%fh", r "%sh", r "%h", r "%p"]) = .accepted := by decide +kernel
-- selp-half-pair-register
example : verdict (ins "selp" ["b32"] [r "%hx", r "%br", r "%hx", r "%p"]) = .accepted := by decide +kernel
-- selp-float-unsigned
example : verdict (ins "selp" ["f32"] [r "%f", r "%r", r "%f", r "%p"]) = .invalid := by decide +kernel
-- selp-unsigned-float
example : verdict (ins "selp" ["u32"] [r "%r", r "%f", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-unsigned-float-destination
example : verdict (ins "selp" ["u32"] [r "%f", r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-half-unsigned
example : verdict (ins "selp" ["u16"] [r "%h", r "%fh", r "%h", r "%p"]) = .invalid := by decide +kernel
-- selp-double-unsigned
example : verdict (ins "selp" ["u64"] [r "%d", r "%fd", r "%d", r "%p"]) = .invalid := by decide +kernel
-- selp-f32-half-pair-source
example : verdict (ins "selp" ["f32"] [r "%f", r "%hx", r "%f", r "%p"]) = .invalid := by decide +kernel
-- selp-f32-half-pair-destination
example : verdict (ins "selp" ["f32"] [r "%hx", r "%f", r "%f", r "%p"]) = .invalid := by decide +kernel
-- selp-unsigned-half-pair: STRICTER: an `.f16x2` register is not compatible with an integer type (5.2.1)
example : verdict (ins "selp" ["u32"] [r "%r", r "%hx", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-signed-half-pair-destination: STRICTER: the same as the destination
example : verdict (ins "selp" ["s32"] [r "%hx", r "%s", r "%s", r "%p"]) = .invalid := by decide +kernel
-- selp-component-source
example : verdict (ins "selp" ["u32"] [r "%r", sel "%v" 0, sel "%w" 1, r "%p"])
    = .accepted := by decide +kernel
-- selp-component-destination
example : verdict (ins "selp" ["u32"] [sel "%v" 1, r "%r", r "%r", r "%p"])
    = .accepted := by decide +kernel
-- selp-component-float
example : verdict (ins "selp" ["f32"] [sel "%vf" 0, sel "%vf" 1, r "%f", r "%p"])
    = .accepted := by decide +kernel
-- selp-component-bits
example : verdict (ins "selp" ["b64"] [sel "%vd" 0, sel "%vd" 1, r "%bd", r "%p"])
    = .accepted := by decide +kernel
-- selp-wider-source
example : verdict (ins "selp" ["u32"] [r "%r", r "%d", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-wider-destination
example : verdict (ins "selp" ["u32"] [r "%d", r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-narrower-source
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%h", r "%p"]) = .invalid := by decide +kernel
-- selp-narrower-type
example : verdict (ins "selp" ["u16"] [r "%h", r "%r", r "%h", r "%p"]) = .invalid := by decide +kernel
-- selp-predicate-source
example : verdict (ins "selp" ["u32"] [r "%r", r "%p", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-predicate-destination
example : verdict (ins "selp" ["u32"] [r "%p", r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-vector-register
example : verdict (ins "selp" ["u32"] [r "%w", r "%w", r "%w", r "%p"]) = .invalid := by decide +kernel
-- selp-vector-source
example : verdict (ins "selp" ["b32"] [r "%br", r "%vb", r "%br", r "%p"]) = .invalid := by decide +kernel
-- selp-special-register
example : verdict (ins "selp" ["u32"] [r "%r", r "%laneid", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-special-register-b
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", sel "%tid" 0, r "%p"])
    = .invalid := by decide +kernel
-- selp-bucket
example : verdict (ins "selp" ["u32"] [.atom .bucket, r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- selp-constant-destination
example : verdict (ins "selp" ["u32"] [n 0, r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel

/-! ### Constants as `a` and `b`

An integer constant goes with the integer and bit-size types, and is cut to the type; a
floating-point one with `.f32` and `.f64`, and as its bits with the bit-size type of its
size. -/

-- selp-constants
example : verdict (ins "selp" ["u32"] [r "%r", n 1, n 0, r "%p"]) = .accepted := by decide +kernel
-- selp-negative-constant
example : verdict (ins "selp" ["s32"] [r "%s", neg 1, r "%s", r "%p"]) = .accepted := by decide +kernel
-- selp-constant-too-big
example : verdict (ins "selp" ["b16"] [r "%bh", n 70000, r "%bh", r "%p"]) = .accepted := by decide +kernel
-- selp-constant-wide
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", n 0x100000005, r "%p"])
    = .accepted := by decide +kernel
-- selp-constant-warp-size
example : verdict (ins "selp" ["u32"] [r "%r", .const .warpSize, r "%r", r "%p"])
    = .accepted := by decide +kernel
-- selp-single-constant
example : verdict (ins "selp" ["f32"] [r "%f", .const (.f32Bits 0x3F800000), r "%f", r "%p"])
    = .accepted := by decide +kernel
-- selp-single-constant-b32
example : verdict (ins "selp" ["b32"] [r "%br", r "%br", .const (.f32Bits 0x7FC00001), r "%p"])
    = .accepted := by decide +kernel
-- selp-double-constant
example : verdict (ins "selp" ["f64"] [r "%fd", .const (.f64Bits 0x3FF0000000000000), r "%fd", r "%p"])
    = .accepted := by decide +kernel
-- selp-double-constant-b64
example : verdict (ins "selp" ["b64"] [r "%bd", .const (.f64Bits 0x7FF0000000000001), r "%bd", r "%p"])
    = .accepted := by decide +kernel
-- selp-decimal-constants
example : verdict (ins "selp" ["f64"] [r "%fd", dec 1.5, .const (.un .neg (.float 2.5)), r "%p"])
    = .accepted := by decide +kernel
-- selp-decimal-constant-f32
example : verdict (ins "selp" ["f32"] [r "%f", dec 0.1, r "%f", r "%p"]) = .accepted := by decide +kernel
-- selp-double-constant-f32
example : verdict (ins "selp" ["f32"] [r "%f", r "%f", .const (.f64Bits 0x3FB999999999999A), r "%p"])
    = .accepted := by decide +kernel
-- selp-decimal-constant-b64
example : verdict (ins "selp" ["b64"] [r "%bd", dec 1.5, r "%bd", r "%p"]) = .accepted := by decide +kernel
-- selp-single-constant-f64: STRICTER: a single-precision constant where a double is expected; ptxas zero-extends the 32 bits
example : verdict (ins "selp" ["f64"] [r "%fd", .const (.f32Bits 0x3F800000), r "%fd", r "%p"])
    = .invalid := by decide +kernel
-- selp-integer-constant-f32
example : verdict (ins "selp" ["f32"] [r "%f", n 1, r "%f", r "%p"]) = .invalid := by decide +kernel
-- selp-integer-constant-f64
example : verdict (ins "selp" ["f64"] [r "%fd", r "%fd", n 0, r "%p"]) = .invalid := by decide +kernel
-- selp-single-constant-u32
example : verdict (ins "selp" ["u32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%p"])
    = .invalid := by decide +kernel
-- selp-decimal-constant-b32
example : verdict (ins "selp" ["b32"] [r "%br", dec 1.5, r "%br", r "%p"]) = .invalid := by decide +kernel
-- selp-double-constant-b32
example : verdict (ins "selp" ["b32"] [r "%br", .const (.f64Bits 0x3FF0000000000000), r "%br", r "%p"])
    = .invalid := by decide +kernel
-- selp-single-constant-b64
example : verdict (ins "selp" ["b64"] [r "%bd", .const (.f32Bits 0x3F800000), r "%bd", r "%p"])
    = .invalid := by decide +kernel
-- selp-single-constant-b16
example : verdict (ins "selp" ["b16"] [r "%bh", .const (.f32Bits 0x3F800000), r "%bh", r "%p"])
    = .invalid := by decide +kernel
-- selp-decimal-constant-s64
example : verdict (ins "selp" ["s64"] [r "%d", dec 1.5, r "%d", r "%p"]) = .invalid := by decide +kernel

/-! ### `c`

"Operand c is a predicate": a predicate register, or an integer constant, which is true if
it is not zero (4.5.3). Not its complement: the syntax has no `{!}` before `c`. -/

-- selp-c-not-pred: STRICTER: the syntax of 9.7.7.3 has no {!} before c
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- selp-c-constant
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", n 1]) = .accepted := by decide +kernel
-- selp-c-zero
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", n 0]) = .accepted := by decide +kernel
-- selp-c-wide
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", n 0x100000000])
    = .accepted := by decide +kernel
-- selp-c-negative
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", neg 1]) = .accepted := by decide +kernel
-- selp-c-warp-size
example : verdict (ins "selp" ["f32"] [r "%f", r "%f", r "%f", .const .warpSize])
    = .accepted := by decide +kernel
-- selp-c-single
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- selp-c-decimal
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", dec 1.0]) = .invalid := by decide +kernel
-- selp-c-u32
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", r "%r"]) = .invalid := by decide +kernel
-- selp-c-u16
example : verdict (ins "selp" ["u16"] [r "%h", r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- selp-c-b32
example : verdict (ins "selp" ["b32"] [r "%br", r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- selp-c-component
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", sel "%v" 0]) = .invalid := by decide +kernel
-- selp-c-special-register
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", r "%is_explicit_cluster"])
    = .invalid := by decide +kernel
-- selp-c-bucket
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", .atom .bucket])
    = .invalid := by decide +kernel
-- selp-c-variable
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", r "g"]) = .invalid := by decide +kernel
-- selp-c-address
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- selp-three-operands
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- selp-five-operands
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r", r "%p", r "%p"])
    = .invalid := by decide +kernel
-- selp-pair-destination
example : verdict (ins "selp" ["u32"] [.alt (.ident "%r") (.ident "%p"), r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- selp-address-operand
example : verdict (ins "selp" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r", r "%p"])
    = .invalid := by decide +kernel
-- selp-vector-operand
example : verdict (ins "selp" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r", r "%p"])
    = .invalid := by decide +kernel
-- selp-variable
example : verdict (ins "selp" ["u64"] [r "%d", r "g", r "%d", r "%p"]) = .invalid := by decide +kernel
-- selp-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "selp" ["u64"] [r "%d", .atom (.sum "g" (.int 4)), r "%d", r "%p"])
    = .invalid := by decide +kernel
-- selp-variable-offset-b: STRICTER: the same as `b`, with `.u32`
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", .atom (.sum "g" (.int 4)), r "%p"])
    = .invalid := by decide +kernel
-- selp-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "selp" ["u64"] [r "%d", r "inc", r "%d", r "%p"]) = .invalid := by decide +kernel
-- selp-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "selp" ["u64"] [r "%d", r "%d", r "k", r "%p"]) = .invalid := by decide +kernel
-- selp-kernel-b32: STRICTER: the same with `.b32`
example : verdict (ins "selp" ["b32"] [r "%br", r "k", r "%br", r "%p"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- selp-guard
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", r "%p"] (gd "%p2"))
    = .accepted := by decide +kernel
-- selp-guard-negated
example : verdict (ins "selp" ["f64"] [r "%fd", r "%fd", r "%fd", r "%p"] (gd "%p" true))
    = .accepted := by decide +kernel
-- selp-guard-same-predicate
example : verdict (ins "selp" ["u32"] [r "%r", r "%r", r "%r2", r "%p"] (gd "%p"))
    = .accepted := by decide +kernel
-- selp-guard-component-source
example : verdict (ins "selp" ["u32"] [r "%r", sel "%v" 0, r "%r", r "%p2"] (gd "%p"))
    = .accepted := by decide +kernel
-- selp-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/selp.py`).
example : verdict (ins "selp" ["u32"] [sel "%v" 1, r "%r", r "%r", r "%p2"] (gd "%p"))
    = .undefined := by decide +kernel
-- selp-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "selp" ["u32"] [sel "%v" 0, r "%r", r "%r", r "%p2"] (gd "%p"))
    = .undefined := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "selp" ["u32"] [sel "%v" i, r "%r", r "%r", r "%p"] (gd "%p2")),
       verdict (ins "selp" ["u32"] [sel "%v" i, r "%r", r "%r", r "%p"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other types, with a `.v2` or `.v4` register of a type they take.
example : (verdict (ins "selp" ["b16"] [sel "%vh" 1, r "%bh", n 3, r "%p"] (gd "%p2" true)),
    verdict (ins "selp" ["f64"] [sel "%vd" 1, r "%fd", r "%bd", n 1] (gd "%p")),
    verdict (ins "selp" ["f32"] [sel "%vf" 3, r "%f", r "%f", r "%p"] (gd "%p")),
    verdict (ins "selp" ["s32"] [sel "%vb" 0, r "%s", r "%s", r "%p"] (gd "%p")),
    verdict (ins "selp" ["b16"] [sel "%vh" 1, r "%bh", n 3, r "%p"]),
    verdict (ins "selp" ["f64"] [sel "%vd" 0, sel "%vd" 1, r "%fd", r "%p"]))
    = (.undefined, .undefined, .undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined. `c` is
-- checked before the guard.
example : (verdict (ins "selp" ["pred"] [sel "%v" 1, r "%r", r "%r", r "%p"] (gd "%p")),
    verdict (ins "selp" ["u32"] [sel "%v" 1, r "%d", r "%r", r "%p"] (gd "%p")),
    verdict (ins "selp" ["u32"] [sel "%v" 1, r "%r", r "%f", r "%p"] (gd "%p")),
    verdict (ins "selp" ["u32"] [sel "%v" 1, r "%r", r "%r", r "%r"] (gd "%p")),
    verdict (ins "selp" ["u32"] [sel "%v" 1, r "%r", r "%r", .atom (.not "%p")] (gd "%p")),
    verdict (ins "selp" ["u32"] [sel "%v" 1, r "%r", r "%p"] (gd "%p")))
    = (.invalid, .invalid, .invalid, .invalid, .invalid, .invalid) := by decide +kernel

/-! ### What the forms compute

"If c is True, a is stored in d, b otherwise": the bits of the source chosen, whatever the
type, and a predicate is true if it is not zero. -/

open PTX.Instructions.Selp in
example : (value b16 pred (0xf00d : BitVec 16) 0x1234 1, value b16 pred (0xf00d : BitVec 16) 0x1234 0,
    value u32 pred (0xcafef00d : BitVec 32) 7 1, value s32 pred (0xcafef00d : BitVec 32) 7 0,
    value s64 pred (0xdeadbeefcafef00d : BitVec 64) 1 1, value u64 pred (0 : BitVec 64) 1 0)
    = (0xf00d, 0x1234, 0xcafef00d, 7, 0xdeadbeefcafef00d, 1) := by decide +kernel
-- A NaN with a payload, a negative zero and a subnormal number are moved bit for bit.
open PTX.Instructions.Selp in
example : (value f32 pred (0x7f800001 : BitVec 32) 0x80000000 1,
    value f32 pred (0x7f800001 : BitVec 32) 0x80000000 0,
    value f64 pred (0xfff8000000000001 : BitVec 64) 0x000fffffffffffff 1,
    value f64 pred (0xfff8000000000001 : BitVec 64) 0x000fffffffffffff 0)
    = (0x7f800001, 0x80000000, 0xfff8000000000001, 0x000fffffffffffff) := by decide +kernel
-- For every value of 8 bits as `a` and `b` and both values of `c`.
open PTX.Instructions.Selp in
example : ((List.range 256).all fun a => (List.range 256).all fun b =>
      (value b16 pred (BitVec.ofNat 16 (a * 257)) (BitVec.ofNat 16 b) 1).toNat == a * 257 &&
      (value b16 pred (BitVec.ofNat 16 (a * 257)) (BitVec.ofNat 16 b) 0).toNat == b)
    = true := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0"; "`selp.f64` requires `sm_13` or higher", which is the
feature of the type `.f64`: a form names its type and nothing else. Here with the feature
table of the instruction set (`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `selp` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", reg pred "%c",
        ins "selp" [t.name?.getD ""] [r "%x", r "%x", r "%x", r "%c"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([b16, u32, s64, f32, f64].map fun t =>
      Selp.features ⟨t, pred, .bucket, .bucket, .bucket, .bucket⟩)
    = [[⟨".b16"⟩], [⟨".u32"⟩], [⟨".s64"⟩], [⟨".f32"⟩], [⟨".f64"⟩]] := by decide +kernel
example : (PTX.Instructions.Selp.types.all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### The selection of the group (`CompareSelect.Select`)

`selp` uses it with `c` read as `.pred`. Here the check of its operands for another opcode
and another type of `c`, `.s32`, which is the shape of `slct.dtype.s32` (9.7.7.4): `c` is
then a register of a type compatible with `.s32` or an integer constant, and a predicate is
refused. -/

open PTX.Instructions CompareSelect in
example : ([⟨0, ⟨s32, 1⟩⟩, ⟨1, ⟨u32, 1⟩⟩, ⟨2, ⟨pred, 1⟩⟩, ⟨3, ⟨f32, 1⟩⟩].map fun (c : RegRef) =>
      (Select.make "slct" f32 s32 false (.reg ⟨4, ⟨f32, 1⟩⟩ none) (.reg ⟨4, ⟨f32, 1⟩⟩ none)
        (.imm (.f32 0x3F800000)) (.reg c none) "c").toOption.map (·.ct))
    = [some s32, some s32, none, none] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 7
1  mov.u32 %b, 9
2  setp.eq.u32 %p, %a, 7                       // true
3  setp.ne.u32 %q, %a, 7                       // false
4  selp.u32 %x, %a, %b, %p                     // 7
5  selp.u32 %y, %a, %b, %q                     // 9
6  selp.s16 %h, -1, 70000, 0x100000000         // c is true: the low 16 bits of -1
7  selp.f32 %f, 0f7FC00001, 0f80000000, %p     // the NaN, with its payload
8  selp.f64 %d, 1.5, 0d8000000000000000, 0     // c is false: -0
9  selp.b32 %z, 0f3F800000, %a, %q             // 7, into a `.b32` register
10 @%q selp.u32 %x, %b, %b, %p                 // not executed
11 @%p selp.u32 %b, %b, %a, %q                 // executed: 7
``` -/

def regs : List (String × DataType) :=
  [("%a", u32), ("%b", u32), ("%p", pred), ("%q", pred), ("%x", u32), ("%y", u32), ("%h", s16),
   ("%f", f32), ("%d", f64), ("%z", b32)]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 7],
   ins "mov" ["u32"] [r "%b", n 9],
   ins "setp" ["eq", "u32"] [r "%p", r "%a", n 7],
   ins "setp" ["ne", "u32"] [r "%q", r "%a", n 7],
   ins "selp" ["u32"] [r "%x", r "%a", r "%b", r "%p"],
   ins "selp" ["u32"] [r "%y", r "%a", r "%b", r "%q"],
   ins "selp" ["s16"] [r "%h", neg 1, n 70000, n 0x100000000],
   ins "selp" ["f32"] [r "%f", .const (.f32Bits 0x7FC00001), .const (.f32Bits 0x80000000), r "%p"],
   ins "selp" ["f64"] [r "%d", dec 1.5, .const (.f64Bits 0x8000000000000000), n 0],
   ins "selp" ["b32"] [r "%z", .const (.f32Bits 0x3F800000), r "%a", r "%q"],
   ins "selp" ["u32"] [r "%x", r "%b", r "%b", r "%p"] (gd "%q"),
   ins "selp" ["u32"] [r "%b", r "%b", r "%a", r "%q"] (gd "%p")]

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

example : results = some [some 7, some 7, some 1, some 0, some 7, some 9, some 0xffff,
    some 0x7fc00001, some 0x8000000000000000, some 7] := by
  decide +kernel

end PTX.Tests.Instructions.Selp
