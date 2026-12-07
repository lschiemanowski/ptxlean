module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `shl` (9.7.9.8)

What the decoder of `PTXLean/Instructions/Shl.lean` says, with one example for each probe
on `shl` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the shift amount; from which version and on which targets they are there; what
the shift of `PTXLean/Instructions/LogicShift.lean` (`Shift`) says for another list of
types; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/ShlVectors.lean`, which
`scripts/probes/shl-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Shl

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b16, .b32, .b64 }`, and no other modifier. -/

-- shl-b16
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%r"]) = .accepted := by decide +kernel
-- shl-b32
example : verdict (ins "shl" ["b32"] [r "%br", r "%br", r "%r"]) = .accepted := by decide +kernel
-- shl-b64
example : verdict (ins "shl" ["b64"] [r "%bd", r "%bd", r "%r"]) = .accepted := by decide +kernel
-- shl-example: the example of the section, `shl.b32 q,a,2;`
example : verdict (ins "shl" ["b32"] [r "%br", r "%br", n 2]) = .accepted := by decide +kernel
-- shl-b8
example : verdict (ins "shl" ["b8"] [r "%b", r "%b", r "%r"]) = .invalid := by decide +kernel
-- shl-b128
example : verdict (ins "shl" ["b128"] [r "%q", r "%q", r "%r"]) = .invalid := by decide +kernel
-- shl-pred
example : verdict (ins "shl" ["pred"] [r "%p", r "%p", r "%r"]) = .invalid := by decide +kernel
-- shl-u16
example : verdict (ins "shl" ["u16"] [r "%h", r "%h", r "%r"]) = .invalid := by decide +kernel
-- shl-u32
example : verdict (ins "shl" ["u32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- shl-s32
example : verdict (ins "shl" ["s32"] [r "%s", r "%s", r "%r"]) = .invalid := by decide +kernel
-- shl-u64
example : verdict (ins "shl" ["u64"] [r "%d", r "%d", r "%r"]) = .invalid := by decide +kernel
-- shl-f32
example : verdict (ins "shl" ["f32"] [r "%f", r "%f", r "%r"]) = .invalid := by decide +kernel
-- shl-no-type
example : verdict (ins "shl" [] [r "%br", r "%br", r "%r"]) = .invalid := by decide +kernel
-- shl-type-twice
example : verdict (ins "shl" ["b32", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shl-two-types
example : verdict (ins "shl" ["b32", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shl-sat
example : verdict (ins "shl" ["sat", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shl-wrap
example : verdict (ins "shl" ["wrap", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shl-clamp
example : verdict (ins "shl" ["clamp", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shl-cc
example : verdict (ins "shl" ["cc", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shl-vector-modifier
example : verdict (ins "shl" ["v2", "b32"] [r "%w", r "%w", r "%r"]) = .invalid := by decide +kernel
-- shl-not-a-type
example : verdict (ins "shl" ["sync"] [r "%br", r "%br", r "%r"]) = .invalid := by decide +kernel

/-! ### The destination and the first source

"The sizes of the destination and first source operand must match, but not necessarily the
type": a register of any fundamental type of the size. -/

-- shl-unsigned-registers
example : verdict (ins "shl" ["b32"] [r "%r", r "%r2", r "%r"]) = .accepted := by decide +kernel
-- shl-mixed-registers
example : verdict (ins "shl" ["b32"] [r "%s", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- shl-float-registers
example : verdict (ins "shl" ["b32"] [r "%f", r "%f", r "%r"]) = .accepted := by decide +kernel
-- shl-half-registers
example : verdict (ins "shl" ["b16"] [r "%fh", r "%sh", r "%r"]) = .accepted := by decide +kernel
-- shl-half-pair-register
example : verdict (ins "shl" ["b32"] [r "%hx", r "%br", r "%r"]) = .accepted := by decide +kernel
-- shl-double-registers
example : verdict (ins "shl" ["b64"] [r "%fd", r "%d", r "%r"]) = .accepted := by decide +kernel
-- shl-component-source
example : verdict (ins "shl" ["b32"] [r "%r", sel "%v" 0, r "%r"]) = .accepted := by decide +kernel
-- shl-component-destination
example : verdict (ins "shl" ["b32"] [sel "%v" 1, r "%r", r "%r"]) = .accepted := by decide +kernel
-- shl-component-bits
example : verdict (ins "shl" ["b64"] [sel "%vd" 0, sel "%vd" 1, r "%r"])
    = .accepted := by decide +kernel
-- shl-wider-source
example : verdict (ins "shl" ["b32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- shl-wider-destination
example : verdict (ins "shl" ["b32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- shl-narrower-type
example : verdict (ins "shl" ["b16"] [r "%bh", r "%r", r "%r"]) = .invalid := by decide +kernel
-- shl-narrower-source
example : verdict (ins "shl" ["b32"] [r "%r", r "%b", r "%r"]) = .invalid := by decide +kernel
-- shl-predicate-source
example : verdict (ins "shl" ["b32"] [r "%r", r "%p", r "%r"]) = .invalid := by decide +kernel
-- shl-predicate-destination
example : verdict (ins "shl" ["b32"] [r "%p", r "%r", r "%r"]) = .invalid := by decide +kernel
-- shl-vector-register
example : verdict (ins "shl" ["b32"] [r "%w", r "%w", r "%r"]) = .invalid := by decide +kernel
-- shl-vector-source
example : verdict (ins "shl" ["b32"] [r "%br", r "%vb", r "%r"]) = .invalid := by decide +kernel
-- shl-special-register
example : verdict (ins "shl" ["b32"] [r "%r", r "%laneid", r "%r"]) = .invalid := by decide +kernel
-- shl-bucket
example : verdict (ins "shl" ["b32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shl-constant-destination
example : verdict (ins "shl" ["b32"] [n 0, r "%r", r "%r"]) = .invalid := by decide +kernel

/-! ### The shift amount: registers

"The b operand must be a 32-bit value, regardless of the instruction type", "unsigned
32-bit value": a register of a type compatible with `.u32` (`.u32`, `.s32`, `.b32`), with
every type of the instruction, and no other. -/

-- shl-amount-s32
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%s"]) = .accepted := by decide +kernel
-- shl-amount-b32
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%br"]) = .accepted := by decide +kernel
-- shl-amount-same
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%r"]) = .accepted := by decide +kernel
-- shl-amount-b16-type
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%s"]) = .accepted := by decide +kernel
-- shl-amount-b64-type: DEVICE: D17. A `.b32` register as the amount of `.b64`: where a floating-point instruction wrote it, the assembler converts it as a float (`scripts/probes/shl.py`).
example : verdict (ins "shl" ["b64"] [r "%d", r "%d", r "%br"]) = .undefined := by decide +kernel
-- shl-amount-component
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", sel "%v" 2]) = .accepted := by decide +kernel
-- shl-amount-component-bits: DEVICE: D17. The same with a component of a `.b32` vector register.
example : verdict (ins "shl" ["b64"] [r "%d", r "%d", sel "%vb" 1]) = .undefined := by decide +kernel
-- shl-amount-b16
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- shl-amount-u16
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%h"]) = .invalid := by decide +kernel
-- shl-amount-s16
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%sh"]) = .invalid := by decide +kernel
-- shl-amount-f16
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%fh"]) = .invalid := by decide +kernel
-- shl-amount-u64
example : verdict (ins "shl" ["b64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- shl-amount-b64
example : verdict (ins "shl" ["b64"] [r "%bd", r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- shl-amount-u8
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%b"]) = .invalid := by decide +kernel
-- shl-amount-f32
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%f"]) = .invalid := by decide +kernel
-- shl-amount-f16x2
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%hx"]) = .invalid := by decide +kernel
-- shl-amount-pred
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- shl-amount-not-pred
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- shl-amount-vector
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%w"]) = .invalid := by decide +kernel
-- shl-amount-special-register
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel

/-! ### The shift amount: constants

An integer constant gives its low 32 bits. With `.b16` a constant of `2^16` or more, as a
32-bit value, is not defined (`docs/deviations.md`, D16). -/

-- shl-amount-constant
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", n 2]) = .accepted := by decide +kernel
-- shl-amount-width
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", n 32]) = .accepted := by decide +kernel
-- shl-amount-beyond
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", n 33]) = .accepted := by decide +kernel
-- shl-amount-max
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", n 0xffffffff])
    = .accepted := by decide +kernel
-- shl-amount-negative
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", neg 1]) = .accepted := by decide +kernel
-- shl-amount-wide
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", n 0x100000001])
    = .accepted := by decide +kernel
-- shl-amount-warp-size
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- shl-amount-single
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", .const (.f32Bits 0x40000000)])
    = .invalid := by decide +kernel
-- shl-amount-double
example : verdict (ins "shl" ["b64"] [r "%d", r "%d", .const (.f64Bits 0x4000000000000000)])
    = .invalid := by decide +kernel
-- shl-amount-decimal
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", dec 2.0]) = .invalid := by decide +kernel
-- shl-b16-amount-constant
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 15]) = .accepted := by decide +kernel
-- shl-b16-amount-width
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 16]) = .accepted := by decide +kernel
-- shl-b16-amount-big
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 65535]) = .accepted := by decide +kernel
-- shl-b16-amount-wide
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0x100000001])
    = .accepted := by decide +kernel
-- shl-b16-amount-65536: DEVICE: D16. The assembler takes the constant amount of `.b16` as 16 bits: this shifts by none (`scripts/probes/shl.py`).
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 65536]) = .undefined := by decide +kernel
-- shl-b16-amount-sign: DEVICE: D16. This shifts by none.
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0x80000000])
    = .undefined := by decide +kernel
-- shl-b16-amount-negative: DEVICE: D16. The 16 bits of `-1` give the result of the section, and the constant is refused with the others.
example : verdict (ins "shl" ["b16"] [r "%bh", r "%bh", neg 1]) = .undefined := by decide +kernel
-- shl-b64-amount-sign
example : verdict (ins "shl" ["b64"] [r "%d", r "%d", n 0x80000000])
    = .accepted := by decide +kernel

/-! ### The first source: constants

An integer constant is cut to the type; a floating-point constant goes with the bit-size
type of its size. -/

-- shl-constant-source
example : verdict (ins "shl" ["b32"] [r "%r", n 1, r "%r"]) = .accepted := by decide +kernel
-- shl-constants
example : verdict (ins "shl" ["b32"] [r "%r", n 1, n 2]) = .accepted := by decide +kernel
-- shl-negative-constant
example : verdict (ins "shl" ["b32"] [r "%r", neg 1, n 4]) = .accepted := by decide +kernel
-- shl-constant-too-big
example : verdict (ins "shl" ["b16"] [r "%bh", n 70000, n 1]) = .accepted := by decide +kernel
-- shl-single-constant
example : verdict (ins "shl" ["b32"] [r "%br", .const (.f32Bits 0x3F800000), n 1])
    = .accepted := by decide +kernel
-- shl-double-constant
example : verdict (ins "shl" ["b64"] [r "%bd", .const (.f64Bits 0x3FF0000000000000), n 1])
    = .accepted := by decide +kernel
-- shl-decimal-constant
example : verdict (ins "shl" ["b64"] [r "%bd", dec 1.5, n 1]) = .accepted := by decide +kernel
-- shl-negative-decimal-constant
example : verdict (ins "shl" ["b64"] [r "%d", .const (.un .neg (.float 2.5)), n 1])
    = .accepted := by decide +kernel
-- shl-decimal-constant-b32
example : verdict (ins "shl" ["b32"] [r "%br", dec 1.5, n 1]) = .invalid := by decide +kernel
-- shl-double-constant-b32
example : verdict (ins "shl" ["b32"] [r "%br", .const (.f64Bits 0x3FF0000000000000), n 1])
    = .invalid := by decide +kernel
-- shl-single-constant-b64
example : verdict (ins "shl" ["b64"] [r "%bd", .const (.f32Bits 0x3F800000), n 1])
    = .invalid := by decide +kernel
-- shl-single-constant-b16
example : verdict (ins "shl" ["b16"] [r "%bh", .const (.f32Bits 0x3F800000), n 1])
    = .invalid := by decide +kernel
-- shl-single-constants
example : verdict (ins "shl" ["b32"] [r "%r", .const (.f32Bits 0x3F800000), .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- shl-two-operands
example : verdict (ins "shl" ["b32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- shl-four-operands
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shl-address-operand
example : verdict (ins "shl" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- shl-amount-address
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- shl-vector-operand
example : verdict (ins "shl" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- shl-variable
example : verdict (ins "shl" ["b64"] [r "%d", r "g", r "%r"]) = .invalid := by decide +kernel
-- shl-amount-variable
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "g"]) = .invalid := by decide +kernel
-- shl-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "shl" ["b64"] [r "%d", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- shl-amount-variable-offset: STRICTER: the same as the amount
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- shl-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "shl" ["b64"] [r "%d", r "inc", r "%r"]) = .invalid := by decide +kernel
-- shl-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "shl" ["b64"] [r "%d", r "k", r "%r"]) = .invalid := by decide +kernel
-- shl-kernel-b32: STRICTER: the same with `.b32`
example : verdict (ins "shl" ["b32"] [r "%r", r "k", r "%r"]) = .invalid := by decide +kernel
-- shl-amount-function
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "inc"]) = .invalid := by decide +kernel
-- shl-amount-kernel
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- shl-guard
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", n 1] (gd "%p"))
    = .accepted := by decide +kernel
-- shl-guard-negated
example : verdict (ins "shl" ["b64"] [r "%d", r "%d", r "%r"] (gd "%p" true))
    = .accepted := by decide +kernel
-- shl-guard-amount-component
example : verdict (ins "shl" ["b32"] [r "%r", r "%r", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- shl-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/shl.py`).
example : verdict (ins "shl" ["b32"] [sel "%v" 1, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel
-- shl-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "shl" ["b32"] [sel "%v" 0, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "shl" ["b32"] [sel "%v" i, r "%r", r "%r"] (gd "%p")),
       verdict (ins "shl" ["b32"] [sel "%v" i, r "%r", r "%r"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other types, with a `.v2` register of the type.
example : (verdict (ins "shl" ["b16"] [sel "%vh" 1, r "%bh", n 3] (gd "%p" true)),
    verdict (ins "shl" ["b64"] [sel "%vd" 1, r "%bd", r "%r"] (gd "%p")),
    verdict (ins "shl" ["b16"] [sel "%vh" 1, r "%bh", n 3]),
    verdict (ins "shl" ["b64"] [sel "%vd" 0, sel "%vd" 1, sel "%v" 0]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined. The amount
-- is checked before the guard.
example : (verdict (ins "shl" ["u32"] [sel "%v" 1, r "%r", r "%r"] (gd "%p")),
    verdict (ins "shl" ["b32"] [sel "%v" 1, r "%d", r "%r"] (gd "%p")),
    verdict (ins "shl" ["b32"] [sel "%v" 1, r "%r", r "%d"] (gd "%p")),
    verdict (ins "shl" ["b32"] [sel "%v" 1, r "%r", r "%f"] (gd "%p")),
    verdict (ins "shl" ["b32"] [sel "%v" 1, r "%r"] (gd "%p")))
    = (.invalid, .invalid, .invalid, .invalid, .invalid) := by decide +kernel

/-! ### D16: a constant amount of `.b16`

Refused: with `.b16`, a constant amount whose value as `.u32` is `2^16` or more. Below it,
with the other types, and with a register as the amount, the form is defined. -/

example : [verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0xffff]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0x10000]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0x10001]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", neg 16]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0x100000010]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", n 0x8000000000000000]),
    verdict (ins "shl" ["b16"] [r "%bh", n 1, n 0x10000]),
    verdict (ins "shl" ["b32"] [r "%r", r "%r", n 0x10000]),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", n 0xffffffff]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%r"])]
    = [.accepted, .undefined, .undefined, .undefined, .accepted, .accepted, .undefined,
       .accepted, .accepted, .accepted] := by decide +kernel

/-! ### D17: a `.b32` register as the amount of `.b64`

Refused: with `.b64`, a `.b32` register or a component of a `.b32` vector register as the
amount. With `.b16` and `.b32`, and with `.u32` and `.s32` registers and constants, the form
is defined. A form that is not PTX is invalid, and not called undefined. -/

example : [verdict (ins "shl" ["b64"] [r "%bd", r "%bd", r "%br"]),
    verdict (ins "shl" ["b64"] [r "%d", n 1, r "%br"]),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", sel "%vb" 0]),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", r "%br"] (gd "%p")),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", r "%r"]),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", r "%s"]),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", sel "%v" 3]),
    verdict (ins "shl" ["b64"] [r "%d", r "%d", n 3]),
    verdict (ins "shl" ["b32"] [r "%r", r "%r", r "%br"]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", r "%br"]),
    verdict (ins "shl" ["b16"] [r "%bh", r "%bh", sel "%vb" 1]),
    verdict (ins "shl" ["u64"] [r "%d", r "%d", r "%br"]),
    verdict (ins "shl" ["b64"] [r "%r", r "%d", r "%br"])]
    = [.undefined, .undefined, .undefined, .undefined, .accepted, .accepted, .accepted,
       .accepted, .accepted, .accepted, .accepted, .invalid, .invalid] := by decide +kernel

/-! ### What the forms compute

"d = a << b", zeros shifted in on the right; "shift amounts greater than the register width
N are clamped to N", which moves every bit out. -/

open PTX.Instructions.Shl in
example : ([0, 1, 15, 16, 17, 31, 32, 0x80000000, 0xffffffff].map fun k =>
      (value b16 (0xf00d : BitVec 16) (BitVec.ofNat 32 k)).toNat)
    = [0xf00d, 0xe01a, 0x8000, 0, 0, 0, 0, 0, 0] := by decide +kernel
open PTX.Instructions.Shl in
example : ([0, 1, 4, 31, 32, 33, 63, 64, 0x80000000, 0xffffffff].map fun k =>
      (value b32 (0xcafef00d : BitVec 32) (BitVec.ofNat 32 k)).toNat)
    = [0xcafef00d, 0x95fde01a, 0xafef00d0, 0x80000000, 0, 0, 0, 0, 0, 0] := by decide +kernel
open PTX.Instructions.Shl in
example : ([0, 1, 4, 32, 63, 64, 65, 128, 0x80000000, 0xffffffff].map fun k =>
      (value b64 (0xdeadbeefcafef00d : BitVec 64) (BitVec.ofNat 32 k)).toNat)
    = [0xdeadbeefcafef00d, 0xbd5b7ddf95fde01a, 0xeadbeefcafef00d0, 0xcafef00d00000000,
       0x8000000000000000, 0, 0, 0, 0, 0] := by decide +kernel
-- The amount is clamped to the width, and only then shifts.
open PTX.Instructions.LogicShift in
example : (Shift.clamp b16 0xffffffff, Shift.clamp b32 31, Shift.clamp b32 0x80000000,
    Shift.clamp b64 64, Shift.clamp b64 65, Shift.clamp u64 0) = (16, 31, 32, 64, 64, 0) := by
  decide +kernel
-- Bit by bit: bit `i` of the result is bit `i - k` of the value where `k ≤ i`, and clear
-- where `i < k`; for 16 values of 16 bits and every amount from 0 to 40.
open PTX.Instructions.Shl in
example : ((List.range 16).all fun a =>
      (List.range 41).all fun k =>
        (List.range 16).all fun i =>
          let x := BitVec.ofNat 16 (a * 4111 + 0x8001)
          (value b16 x (BitVec.ofNat 32 k)).getLsbD i == (decide (k ≤ i) && x.getLsbD (i - k)))
    = true := by decide +kernel
-- As a number: the value times `2^k`, cut to the width, for every amount below the width
-- and 0 from there on.
open PTX.Instructions.Shl in
example : ((List.range 70).all fun k =>
      (value b32 (0x12345679 : BitVec 32) (BitVec.ofNat 32 k)).toNat
        == if k < 32 then 0x12345679 * 2 ^ k % 2 ^ 32 else 0)
    = true := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `shl` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", reg u32 "%k",
        ins "shl" [t.name?.getD ""] [r "%x", r "%x", r "%k"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([b16, b32, b64].map fun t => Shl.features ⟨t, .bucket, .bucket, .bucket⟩)
    = [[⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩]] := by decide +kernel
example : ([b16, b32, b64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### The shift of the group (`LogicShift.Shift`)

`shl` uses it with its own types. Here its decoder for another opcode and the list of
types of `shr` (9.7.9.9), with the signed and unsigned ones: the types of the list are
taken and no other, the destination and the first source follow the rule of the type,
and the amount is read as `.u32` whatever the type. -/

def shrTypes : List DataType := [b16, b32, b64, u16, u32, u64, s16, s32, s64]

open PTX.Instructions LogicShift in
example : ([b16, s16, u32, s32, b64, s64, pred, f32].map fun t =>
      let x : LOperand := .atom (.reg ⟨0, ⟨t, 1⟩⟩)
      let k : LOperand := .atom (.reg ⟨1, ⟨s32, 1⟩⟩)
      (Shift.decode "shr" shrTypes
        { opcode := "shr", mods := [t.name?.getD ""], operands := [x, x, k] }).toOption.map (·.t))
    = [some b16, some s16, some u32, some s32, some b64, some s64, none, none] := by
  decide +kernel
-- With `.s16` the amount is still a 32-bit register: a 16-bit one is refused.
open PTX.Instructions LogicShift in
example : (let x : LOperand := .atom (.reg ⟨0, ⟨s16, 1⟩⟩)
    (Shift.decode "shr" shrTypes
      { opcode := "shr", mods := ["s16"], operands := [x, x, x] }).toOption.isSome) = false := by
  decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xcafef00d
1  mov.u32 %n, 4
2  shl.b32 %y, %x, %n              // 0xafef00d0
3  shl.b32 %z, %x, 32              // the width: 0
4  shl.b32 %w, %x, 0x100000001     // the low 32 bits of the constant: by 1
5  mov.s32 %s, -1
6  shl.b16 %h, 0xf00d, %s          // the amount 0xffffffff, clamped to 16: 0
7  shl.b64 %d, 1, 63               // 0x8000000000000000
8  shl.b32 %f, 0f3F800000, 1       // the bits of 1.0, shifted, into an `.f32` register
9  setp.eq.u32 %p, %z, 0           // true
10 @!%p shl.b32 %y, %y, 1          // not executed
11 @%p shl.b32 %n, %n, %n          // executed: 4 shifted by 4
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%n", u32), ("%y", b32), ("%z", b32), ("%w", b32), ("%s", s32), ("%h", b16),
   ("%d", b64), ("%f", f32), ("%p", pred)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xcafef00d],
   ins "mov" ["u32"] [r "%n", n 4],
   ins "shl" ["b32"] [r "%y", r "%x", r "%n"],
   ins "shl" ["b32"] [r "%z", r "%x", n 32],
   ins "shl" ["b32"] [r "%w", r "%x", n 0x100000001],
   ins "mov" ["s32"] [r "%s", neg 1],
   ins "shl" ["b16"] [r "%h", n 0xf00d, r "%s"],
   ins "shl" ["b64"] [r "%d", n 1, n 63],
   ins "shl" ["b32"] [r "%f", .const (.f32Bits 0x3F800000), n 1],
   ins "setp" ["eq", "u32"] [r "%p", r "%z", n 0],
   ins "shl" ["b32"] [r "%y", r "%y", n 1] (gd "%p" true),
   ins "shl" ["b32"] [r "%n", r "%n", r "%n"] (gd "%p")]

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

example : results = some [some 0xcafef00d, some 0x40, some 0xafef00d0, some 0, some 0x95fde01a,
    some 0xffffffff, some 0, some 0x8000000000000000, some 0x7f000000, some 1] := by
  decide +kernel

end PTX.Tests.Instructions.Shl
