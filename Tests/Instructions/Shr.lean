module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `shr` (9.7.9.9)

What the decoder of `PTXLean/Instructions/Shr.lean` says, with one example for each probe
on `shr` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the shift amount and of the sign, for each kind of type; from which version and
on which targets they are there; and a kernel, stepped.

The registers of the probes have no `.s64` one: a 64-bit signed shift takes the `.u64`
register `%d`, which is compatible with it (5.2.1). What the device gives for the forms
is in `Tests/Instructions/ShrVectors.lean`, which `scripts/probes/shr-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Shr

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`.type = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64 }`, and no other
modifier. -/

-- shr-b16
example : verdict (ins "shr" ["b16"] [r "%bh", r "%bh", r "%r"]) = .accepted := by decide +kernel
-- shr-b32
example : verdict (ins "shr" ["b32"] [r "%br", r "%br", r "%r"]) = .accepted := by decide +kernel
-- shr-b64
example : verdict (ins "shr" ["b64"] [r "%bd", r "%bd", r "%r"]) = .accepted := by decide +kernel
-- shr-u16
example : verdict (ins "shr" ["u16"] [r "%h", r "%h", r "%r"]) = .accepted := by decide +kernel
-- shr-u32
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%r"]) = .accepted := by decide +kernel
-- shr-u64
example : verdict (ins "shr" ["u64"] [r "%d", r "%d", r "%r"]) = .accepted := by decide +kernel
-- shr-s16
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", r "%r"]) = .accepted := by decide +kernel
-- shr-s32
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", r "%r"]) = .accepted := by decide +kernel
-- shr-s64
example : verdict (ins "shr" ["s64"] [r "%d", r "%d", r "%r"]) = .accepted := by decide +kernel
-- the examples of the section, `shr.u16 c,a,2;`, `shr.s32 i,i,1;`, `shr.b16 k,i,j;`
-- shr-example-u16
example : verdict (ins "shr" ["u16"] [r "%h", r "%h", n 2]) = .accepted := by decide +kernel
-- shr-example-s32
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", n 1]) = .accepted := by decide +kernel
-- shr-example-b16
example : verdict (ins "shr" ["b16"] [r "%bh", r "%sh", r "%s"]) = .accepted := by decide +kernel
-- shr-b8
example : verdict (ins "shr" ["b8"] [r "%b", r "%b", r "%r"]) = .invalid := by decide +kernel
-- shr-u8
example : verdict (ins "shr" ["u8"] [r "%b", r "%b", r "%r"]) = .invalid := by decide +kernel
-- shr-s8
example : verdict (ins "shr" ["s8"] [r "%b", r "%b", r "%r"]) = .invalid := by decide +kernel
-- shr-b128
example : verdict (ins "shr" ["b128"] [r "%q", r "%q", r "%r"]) = .invalid := by decide +kernel
-- shr-pred
example : verdict (ins "shr" ["pred"] [r "%p", r "%p", r "%r"]) = .invalid := by decide +kernel
-- shr-f16
example : verdict (ins "shr" ["f16"] [r "%fh", r "%fh", r "%r"]) = .invalid := by decide +kernel
-- shr-f32
example : verdict (ins "shr" ["f32"] [r "%f", r "%f", r "%r"]) = .invalid := by decide +kernel
-- shr-f64
example : verdict (ins "shr" ["f64"] [r "%fd", r "%fd", r "%r"]) = .invalid := by decide +kernel
-- shr-no-type
example : verdict (ins "shr" [] [r "%br", r "%br", r "%r"]) = .invalid := by decide +kernel
-- shr-type-twice
example : verdict (ins "shr" ["u32", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shr-two-types
example : verdict (ins "shr" ["u32", "s32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shr-bit-and-signed
example : verdict (ins "shr" ["b32", "s32"] [r "%s", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- shr-sat
example : verdict (ins "shr" ["sat", "s32"] [r "%s", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- shr-wrap
example : verdict (ins "shr" ["wrap", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shr-clamp
example : verdict (ins "shr" ["clamp", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shr-direction
example : verdict (ins "shr" ["r", "b32"] [r "%br", r "%br", r "%r"])
    = .invalid := by decide +kernel
-- shr-cc
example : verdict (ins "shr" ["cc", "u32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- shr-vector-modifier
example : verdict (ins "shr" ["v2", "u32"] [r "%w", r "%w", r "%r"]) = .invalid := by decide +kernel
-- shr-not-a-type
example : verdict (ins "shr" ["sync"] [r "%br", r "%br", r "%r"]) = .invalid := by decide +kernel

/-! ### The destination and the first source

"The sizes of the destination and first source operand must match, but not necessarily the
type": a register of a type compatible with the type of the instruction (5.2.1). With a
bit-size type that is every fundamental type of the size; with an integer type the integer
types of the size and the bit-size one, and no floating-point type, which `ptxas` refuses
too ("Arguments mismatch"). An `.f16x2` register `ptxas` takes with `.u32` and `.s32`, and
5.2.1 does not. -/

-- shr-unsigned-registers
example : verdict (ins "shr" ["b32"] [r "%r", r "%r2", r "%r"]) = .accepted := by decide +kernel
-- shr-mixed-registers
example : verdict (ins "shr" ["s32"] [r "%r", r "%s", r "%r2"]) = .accepted := by decide +kernel
-- shr-mixed-registers-unsigned
example : verdict (ins "shr" ["u32"] [r "%s", r "%br", r "%r"]) = .accepted := by decide +kernel
-- shr-mixed-registers-half
example : verdict (ins "shr" ["s16"] [r "%h", r "%bh", r "%r"]) = .accepted := by decide +kernel
-- shr-float-registers
example : verdict (ins "shr" ["b32"] [r "%f", r "%f", r "%r"]) = .accepted := by decide +kernel
-- shr-half-registers
example : verdict (ins "shr" ["b16"] [r "%fh", r "%sh", r "%r"]) = .accepted := by decide +kernel
-- shr-half-pair-register
example : verdict (ins "shr" ["b32"] [r "%hx", r "%br", r "%r"]) = .accepted := by decide +kernel
-- shr-double-registers
example : verdict (ins "shr" ["b64"] [r "%fd", r "%d", r "%r"]) = .accepted := by decide +kernel
-- shr-unsigned-float-registers
example : verdict (ins "shr" ["u32"] [r "%f", r "%f", r "%r"]) = .invalid := by decide +kernel
-- shr-signed-float-source
example : verdict (ins "shr" ["s32"] [r "%s", r "%f", r "%r"]) = .invalid := by decide +kernel
-- shr-signed-float-destination
example : verdict (ins "shr" ["s32"] [r "%f", r "%s", r "%r"]) = .invalid := by decide +kernel
-- shr-unsigned-half-registers
example : verdict (ins "shr" ["u16"] [r "%fh", r "%fh", r "%r"]) = .invalid := by decide +kernel
-- shr-signed-half-source
example : verdict (ins "shr" ["s16"] [r "%sh", r "%fh", r "%r"]) = .invalid := by decide +kernel
-- shr-unsigned-double-registers
example : verdict (ins "shr" ["u64"] [r "%fd", r "%fd", r "%r"]) = .invalid := by decide +kernel
-- shr-signed-double-source
example : verdict (ins "shr" ["s64"] [r "%d", r "%fd", r "%r"]) = .invalid := by decide +kernel
-- shr-unsigned-half-pair-register: STRICTER: an `.f16x2` register is not compatible with an integer type (5.2.1)
example : verdict (ins "shr" ["u32"] [r "%hx", r "%hx", r "%r"]) = .invalid := by decide +kernel
-- shr-signed-half-pair-source: STRICTER: the same with `.s32`, as the source
example : verdict (ins "shr" ["s32"] [r "%s", r "%hx", r "%r"]) = .invalid := by decide +kernel
-- shr-component-source
example : verdict (ins "shr" ["s32"] [r "%s", sel "%v" 0, r "%r"]) = .accepted := by decide +kernel
-- shr-component-destination
example : verdict (ins "shr" ["u32"] [sel "%v" 1, r "%r", r "%r"]) = .accepted := by decide +kernel
-- shr-component-bits
example : verdict (ins "shr" ["s64"] [sel "%vd" 0, sel "%vd" 1, r "%r"])
    = .accepted := by decide +kernel
-- shr-component-half
example : verdict (ins "shr" ["u16"] [sel "%vh" 0, sel "%vh" 1, r "%r"])
    = .accepted := by decide +kernel
-- shr-wider-source
example : verdict (ins "shr" ["u32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- shr-wider-destination
example : verdict (ins "shr" ["s32"] [r "%d", r "%s", r "%r"]) = .invalid := by decide +kernel
-- shr-narrower-type
example : verdict (ins "shr" ["s16"] [r "%sh", r "%s", r "%r"]) = .invalid := by decide +kernel
-- shr-narrower-source
example : verdict (ins "shr" ["u32"] [r "%r", r "%h", r "%r"]) = .invalid := by decide +kernel
-- shr-byte-source
example : verdict (ins "shr" ["u16"] [r "%h", r "%b", r "%r"]) = .invalid := by decide +kernel
-- shr-predicate-source
example : verdict (ins "shr" ["s32"] [r "%s", r "%p", r "%r"]) = .invalid := by decide +kernel
-- shr-predicate-destination
example : verdict (ins "shr" ["u32"] [r "%p", r "%r", r "%r"]) = .invalid := by decide +kernel
-- shr-vector-register
example : verdict (ins "shr" ["u32"] [r "%w", r "%w", r "%r"]) = .invalid := by decide +kernel
-- shr-vector-source
example : verdict (ins "shr" ["b32"] [r "%br", r "%vb", r "%r"]) = .invalid := by decide +kernel
-- shr-special-register
example : verdict (ins "shr" ["u32"] [r "%r", r "%laneid", r "%r"]) = .invalid := by decide +kernel
-- shr-bucket
example : verdict (ins "shr" ["s32"] [.atom .bucket, r "%s", r "%r"])
    = .invalid := by decide +kernel
-- shr-constant-destination
example : verdict (ins "shr" ["u32"] [n 0, r "%r", r "%r"]) = .invalid := by decide +kernel

/-! ### The shift amount: registers

"The b operand must be a 32-bit value, regardless of the instruction type", "unsigned
32-bit value": a register of a type compatible with `.u32` (`.u32`, `.s32`, `.b32`), with
every type of the instruction, and no other; with a 64-bit type not a `.b32` one
(`docs/deviations.md`, D17). -/

-- shr-amount-s32
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%s"]) = .accepted := by decide +kernel
-- shr-amount-b32
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", r "%br"]) = .accepted := by decide +kernel
-- shr-amount-same
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", r "%s"]) = .accepted := by decide +kernel
-- shr-amount-u16-type
example : verdict (ins "shr" ["u16"] [r "%h", r "%h", r "%s"]) = .accepted := by decide +kernel
-- shr-amount-s16-type
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", r "%br"]) = .accepted := by decide +kernel
-- shr-amount-s64-type
example : verdict (ins "shr" ["s64"] [r "%d", r "%d", r "%s"]) = .accepted := by decide +kernel
-- shr-amount-b64-bits: DEVICE: D17. A `.b32` register as the amount of a 64-bit type: where a floating-point instruction wrote it, the assembler converts it as a float (`scripts/probes/shr.py`).
example : verdict (ins "shr" ["b64"] [r "%bd", r "%bd", r "%br"]) = .undefined := by decide +kernel
-- shr-amount-u64-bits: DEVICE: D17. The same with `.u64`.
example : verdict (ins "shr" ["u64"] [r "%d", r "%d", r "%br"]) = .undefined := by decide +kernel
-- shr-amount-s64-bits: DEVICE: D17. The same with `.s64`, which converts to a signed integer.
example : verdict (ins "shr" ["s64"] [r "%d", r "%d", r "%br"]) = .undefined := by decide +kernel
-- shr-amount-component
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", sel "%v" 2]) = .accepted := by decide +kernel
-- shr-amount-component-bits: DEVICE: D17. The same with a component of a `.b32` vector register.
example : verdict (ins "shr" ["s64"] [r "%d", r "%d", sel "%vb" 1])
    = .undefined := by decide +kernel
-- shr-amount-component-bits-b32
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", sel "%vb" 1]) = .accepted := by decide +kernel
-- shr-amount-b16
example : verdict (ins "shr" ["b16"] [r "%bh", r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- shr-amount-u16
example : verdict (ins "shr" ["u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- shr-amount-s16
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", r "%sh"]) = .invalid := by decide +kernel
-- shr-amount-f16
example : verdict (ins "shr" ["b16"] [r "%bh", r "%bh", r "%fh"]) = .invalid := by decide +kernel
-- shr-amount-u64
example : verdict (ins "shr" ["u64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- shr-amount-b64
example : verdict (ins "shr" ["s64"] [r "%bd", r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- shr-amount-u8
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%b"]) = .invalid := by decide +kernel
-- shr-amount-f32
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%f"]) = .invalid := by decide +kernel
-- shr-amount-f16x2
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", r "%hx"]) = .invalid := by decide +kernel
-- shr-amount-pred
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%p"]) = .invalid := by decide +kernel
-- shr-amount-not-pred
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- shr-amount-vector
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%w"]) = .invalid := by decide +kernel
-- shr-amount-special-register
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel

/-! ### The shift amount: constants

An integer constant gives its low 32 bits. With a 16-bit type a constant of `2^16` or
more, as a 32-bit value, is not defined (`docs/deviations.md`, D16). -/

-- shr-amount-constant
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", n 2]) = .accepted := by decide +kernel
-- shr-amount-width
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", n 32]) = .accepted := by decide +kernel
-- shr-amount-beyond
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", n 33]) = .accepted := by decide +kernel
-- shr-amount-max
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", n 0xffffffff])
    = .accepted := by decide +kernel
-- shr-amount-negative
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", neg 1]) = .accepted := by decide +kernel
-- shr-amount-wide
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", n 0x100000001])
    = .accepted := by decide +kernel
-- shr-amount-warp-size
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", .const .warpSize])
    = .accepted := by decide +kernel
-- shr-amount-single
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", .const (.f32Bits 0x40000000)])
    = .invalid := by decide +kernel
-- shr-amount-double
example : verdict (ins "shr" ["s64"] [r "%d", r "%d", .const (.f64Bits 0x4000000000000000)])
    = .invalid := by decide +kernel
-- shr-amount-decimal
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", dec 2.0]) = .invalid := by decide +kernel
-- shr-16-amount-constant
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", n 15]) = .accepted := by decide +kernel
-- shr-16-amount-width
example : verdict (ins "shr" ["u16"] [r "%h", r "%h", n 16]) = .accepted := by decide +kernel
-- shr-16-amount-big
example : verdict (ins "shr" ["b16"] [r "%bh", r "%bh", n 65535]) = .accepted := by decide +kernel
-- shr-16-amount-wide
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", n 0x100000001])
    = .accepted := by decide +kernel
-- shr-b16-amount-65536: DEVICE: D16. The assembler takes the constant amount of a 16-bit shift as 16 bits: this shifts by none (`scripts/probes/shr.py`).
example : verdict (ins "shr" ["b16"] [r "%bh", r "%bh", n 65536]) = .undefined := by decide +kernel
-- shr-u16-amount-65537: DEVICE: D16. This shifts by one.
example : verdict (ins "shr" ["u16"] [r "%h", r "%h", n 65537]) = .undefined := by decide +kernel
-- shr-s16-amount-sign: DEVICE: D16. This shifts by none, where the section fills with the sign.
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", n 0x80000000])
    = .undefined := by decide +kernel
-- shr-s16-amount-negative: DEVICE: D16. The 16 bits of `-1` give the result of the section, and the constant is refused with the others.
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", neg 1]) = .undefined := by decide +kernel
-- shr-s64-amount-sign
example : verdict (ins "shr" ["s64"] [r "%d", r "%d", n 0x80000000])
    = .accepted := by decide +kernel

/-! ### The first source: constants

An integer constant is cut to the type; a floating-point constant goes with the bit-size
type of its size, and with no integer type. -/

-- shr-constant-source
example : verdict (ins "shr" ["u32"] [r "%r", n 1, r "%r"]) = .accepted := by decide +kernel
-- shr-constants
example : verdict (ins "shr" ["s32"] [r "%s", neg 8, n 2]) = .accepted := by decide +kernel
-- shr-negative-constant
example : verdict (ins "shr" ["s32"] [r "%s", neg 1, n 4]) = .accepted := by decide +kernel
-- shr-constant-too-big
example : verdict (ins "shr" ["s16"] [r "%sh", n 70000, n 1]) = .accepted := by decide +kernel
-- shr-single-constant
example : verdict (ins "shr" ["b32"] [r "%br", .const (.f32Bits 0x3F800000), n 1])
    = .accepted := by decide +kernel
-- shr-double-constant
example : verdict (ins "shr" ["b64"] [r "%bd", .const (.f64Bits 0x3FF0000000000000), n 1])
    = .accepted := by decide +kernel
-- shr-decimal-constant
example : verdict (ins "shr" ["b64"] [r "%bd", dec 1.5, n 1]) = .accepted := by decide +kernel
-- shr-negative-decimal-constant
example : verdict (ins "shr" ["b64"] [r "%d", .const (.un .neg (.float 2.5)), n 1])
    = .accepted := by decide +kernel
-- shr-single-constant-u32
example : verdict (ins "shr" ["u32"] [r "%r", .const (.f32Bits 0x3F800000), n 1])
    = .invalid := by decide +kernel
-- shr-single-constant-s32
example : verdict (ins "shr" ["s32"] [r "%s", .const (.f32Bits 0x3F800000), n 1])
    = .invalid := by decide +kernel
-- shr-double-constant-s64
example : verdict (ins "shr" ["s64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), n 1])
    = .invalid := by decide +kernel
-- shr-decimal-constant-u64
example : verdict (ins "shr" ["u64"] [r "%d", dec 1.5, n 1]) = .invalid := by decide +kernel
-- shr-decimal-constant-b32
example : verdict (ins "shr" ["b32"] [r "%br", dec 1.5, n 1]) = .invalid := by decide +kernel
-- shr-single-constant-b64
example : verdict (ins "shr" ["b64"] [r "%bd", .const (.f32Bits 0x3F800000), n 1])
    = .invalid := by decide +kernel
-- shr-single-constant-b16
example : verdict (ins "shr" ["b16"] [r "%bh", .const (.f32Bits 0x3F800000), n 1])
    = .invalid := by decide +kernel
-- shr-single-constants
example : verdict (ins "shr" ["b32"] [r "%r", .const (.f32Bits 0x3F800000), .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- shr-two-operands
example : verdict (ins "shr" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- shr-four-operands
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- shr-address-operand
example : verdict (ins "shr" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- shr-amount-address
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- shr-vector-operand
example : verdict (ins "shr" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- shr-variable
example : verdict (ins "shr" ["u64"] [r "%d", r "g", r "%r"]) = .invalid := by decide +kernel
-- shr-amount-variable
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "g"]) = .invalid := by decide +kernel
-- shr-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "shr" ["s64"] [r "%d", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- shr-amount-variable-offset: STRICTER: the same as the amount
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- shr-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "shr" ["u64"] [r "%d", r "inc", r "%r"]) = .invalid := by decide +kernel
-- shr-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "shr" ["s64"] [r "%d", r "k", r "%r"]) = .invalid := by decide +kernel
-- shr-kernel-s32: STRICTER: the same with `.s32`
example : verdict (ins "shr" ["s32"] [r "%s", r "k", r "%r"]) = .invalid := by decide +kernel
-- shr-amount-function
example : verdict (ins "shr" ["u32"] [r "%r", r "%r", r "inc"]) = .invalid := by decide +kernel
-- shr-amount-kernel
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", r "k"]) = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- shr-guard
example : verdict (ins "shr" ["s32"] [r "%s", r "%s", n 1] (gd "%p"))
    = .accepted := by decide +kernel
-- shr-guard-negated
example : verdict (ins "shr" ["u64"] [r "%d", r "%d", r "%r"] (gd "%p" true))
    = .accepted := by decide +kernel
-- shr-guard-amount-component
example : verdict (ins "shr" ["s16"] [r "%sh", r "%sh", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- shr-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/shr.py`).
example : verdict (ins "shr" ["s32"] [sel "%v" 1, r "%s", n 1] (gd "%p"))
    = .undefined := by decide +kernel
-- shr-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "shr" ["u32"] [sel "%v" 0, r "%r", n 1] (gd "%p"))
    = .undefined := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "shr" ["s32"] [sel "%v" i, r "%r", r "%r"] (gd "%p")),
       verdict (ins "shr" ["u32"] [sel "%v" i, r "%r", r "%r"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel
-- The same for the other sizes, with a `.v2` register of the size.
example : (verdict (ins "shr" ["s16"] [sel "%vh" 1, r "%sh", n 3] (gd "%p" true)),
    verdict (ins "shr" ["u64"] [sel "%vd" 1, r "%bd", r "%r"] (gd "%p")),
    verdict (ins "shr" ["u16"] [sel "%vh" 1, r "%bh", n 3]),
    verdict (ins "shr" ["s64"] [sel "%vd" 0, sel "%vd" 1, sel "%v" 0]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- A form that is not PTX is invalid under a guard too, and is not called undefined: the
-- decoder says which form it has before it says that the form is not defined. The amount
-- is checked before the guard.
example : (verdict (ins "shr" ["f32"] [sel "%v" 1, r "%r", r "%r"] (gd "%p")),
    verdict (ins "shr" ["s32"] [sel "%v" 1, r "%d", r "%r"] (gd "%p")),
    verdict (ins "shr" ["u32"] [sel "%v" 1, r "%r", r "%d"] (gd "%p")),
    verdict (ins "shr" ["s32"] [sel "%v" 1, r "%r", r "%f"] (gd "%p")),
    verdict (ins "shr" ["u32"] [sel "%v" 1, r "%r"] (gd "%p")))
    = (.invalid, .invalid, .invalid, .invalid, .invalid) := by decide +kernel

/-! ### D16: a constant amount of a 16-bit type

Refused: with `.b16`, `.u16` and `.s16`, a constant amount whose value as `.u32` is `2^16`
or more. Below it, with the other types, and with a register as the amount, the form is
defined. -/

example : ([b16, u16, s16].map fun t =>
      let x := r (if t == s16 then "%sh" else if t == u16 then "%h" else "%bh")
      [verdict (ins "shr" [t.name?.getD ""] [x, x, n 0xffff]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, n 0x10000]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, n 0x10001]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, neg 16]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, n 0x100000010]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, n 0x8000000000000000]),
       verdict (ins "shr" [t.name?.getD ""] [x, n 1, n 0x10000]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, r "%r"]),
       verdict (ins "shr" [t.name?.getD ""] [x, x, n 0xffff] (gd "%p"))])
    = List.replicate 3 [.accepted, .undefined, .undefined, .undefined, .accepted, .accepted,
        .undefined, .accepted, .accepted] := by decide +kernel
example : [verdict (ins "shr" ["u32"] [r "%r", r "%r", n 0x10000]),
    verdict (ins "shr" ["s32"] [r "%s", r "%s", n 0x80000000]),
    verdict (ins "shr" ["s64"] [r "%d", r "%d", n 0xffffffff]),
    verdict (ins "shr" ["b64"] [r "%bd", r "%bd", n 0x10001])]
    = [.accepted, .accepted, .accepted, .accepted] := by decide +kernel

/-! ### D17: a `.b32` register as the amount of a 64-bit type

Refused: with `.b64`, `.u64` and `.s64`, a `.b32` register or a component of a `.b32`
vector register as the amount. With the 16- and 32-bit types, and with `.u32` and `.s32`
registers and constants, the form is defined. A form that is not PTX is invalid, and not
called undefined. -/

example : ([b64, u64, s64].map fun t =>
      [verdict (ins "shr" [t.name?.getD ""] [r "%bd", r "%bd", r "%br"]),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", n 1, r "%br"]),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", r "%d", sel "%vb" 0]),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", r "%d", r "%br"] (gd "%p")),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", r "%d", r "%r"]),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", r "%d", r "%s"]),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", r "%d", sel "%v" 3]),
       verdict (ins "shr" [t.name?.getD ""] [r "%d", r "%d", n 3]),
       verdict (ins "shr" [t.name?.getD ""] [r "%r", r "%d", r "%br"])])
    = List.replicate 3 [.undefined, .undefined, .undefined, .undefined, .accepted, .accepted,
        .accepted, .accepted, .invalid] := by decide +kernel
example : [verdict (ins "shr" ["u32"] [r "%r", r "%r", r "%br"]),
    verdict (ins "shr" ["s32"] [r "%s", r "%s", sel "%vb" 1]),
    verdict (ins "shr" ["b32"] [r "%br", r "%br", r "%br"]),
    verdict (ins "shr" ["s16"] [r "%sh", r "%sh", r "%br"]),
    verdict (ins "shr" ["u16"] [r "%h", r "%h", sel "%vb" 1]),
    verdict (ins "shr" ["b16"] [r "%bh", r "%bh", r "%br"])]
    = [.accepted, .accepted, .accepted, .accepted, .accepted, .accepted] := by decide +kernel

/-! ### What the forms compute

"d = a >> b"; "signed shifts fill with the sign bit, unsigned and untyped shifts fill with
0"; "shift amounts greater than the register width N are clamped to N", which moves every
bit out: 0, or for a signed type with a negative value all ones. The type decides, and not
the register the value came from. -/

open PTX.Instructions.Shr in
example : ([0, 1, 15, 16, 17, 31, 32, 0x80000000, 0xffffffff].map fun k =>
      ((value b16 (0xf00d : BitVec 16) (BitVec.ofNat 32 k)).toNat,
       (value u16 (0xf00d : BitVec 16) (BitVec.ofNat 32 k)).toNat,
       (value s16 (0xf00d : BitVec 16) (BitVec.ofNat 32 k)).toNat,
       (value s16 (0x7fff : BitVec 16) (BitVec.ofNat 32 k)).toNat))
    = [(0xf00d, 0xf00d, 0xf00d, 0x7fff), (0x7806, 0x7806, 0xf806, 0x3fff),
       (1, 1, 0xffff, 0), (0, 0, 0xffff, 0), (0, 0, 0xffff, 0), (0, 0, 0xffff, 0),
       (0, 0, 0xffff, 0), (0, 0, 0xffff, 0), (0, 0, 0xffff, 0)] := by decide +kernel
open PTX.Instructions.Shr in
example : ([0, 1, 4, 31, 32, 33, 63, 64, 0x80000000, 0xffffffff].map fun k =>
      ((value u32 (0xcafef00d : BitVec 32) (BitVec.ofNat 32 k)).toNat,
       (value s32 (0xcafef00d : BitVec 32) (BitVec.ofNat 32 k)).toNat,
       (value s32 (0x4afef00d : BitVec 32) (BitVec.ofNat 32 k)).toNat))
    = [(0xcafef00d, 0xcafef00d, 0x4afef00d), (0x657f7806, 0xe57f7806, 0x257f7806),
       (0xcafef00, 0xfcafef00, 0x4afef00), (1, 0xffffffff, 0), (0, 0xffffffff, 0),
       (0, 0xffffffff, 0), (0, 0xffffffff, 0), (0, 0xffffffff, 0), (0, 0xffffffff, 0),
       (0, 0xffffffff, 0)] := by decide +kernel
open PTX.Instructions.Shr in
example : ([0, 1, 4, 32, 63, 64, 65, 128, 0x80000000, 0xffffffff].map fun k =>
      ((value b64 (0xdeadbeefcafef00d : BitVec 64) (BitVec.ofNat 32 k)).toNat,
       (value s64 (0xdeadbeefcafef00d : BitVec 64) (BitVec.ofNat 32 k)).toNat,
       (value s64 (0x5eadbeefcafef00d : BitVec 64) (BitVec.ofNat 32 k)).toNat))
    = [(0xdeadbeefcafef00d, 0xdeadbeefcafef00d, 0x5eadbeefcafef00d),
       (0x6f56df77e57f7806, 0xef56df77e57f7806, 0x2f56df77e57f7806),
       (0xdeadbeefcafef00, 0xfdeadbeefcafef00, 0x5eadbeefcafef00),
       (0xdeadbeef, 0xffffffffdeadbeef, 0x5eadbeef), (1, 0xffffffffffffffff, 0),
       (0, 0xffffffffffffffff, 0), (0, 0xffffffffffffffff, 0), (0, 0xffffffffffffffff, 0),
       (0, 0xffffffffffffffff, 0), (0, 0xffffffffffffffff, 0)] := by decide +kernel
-- The unsigned and the bit-size type of a size give the same, for every value tried.
open PTX.Instructions.Shr in
example : ((List.range 16).all fun a => (List.range 40).all fun k =>
      let x := BitVec.ofNat 32 (a * 0x11111111 + 0x80000001)
      value u32 x (BitVec.ofNat 32 k) == value b32 x (BitVec.ofNat 32 k)) = true := by
  decide +kernel
-- Bit by bit: bit `i` of the result is bit `i + k` of the value where that is a bit of the
-- type, and else the sign bit for `.s16` and 0 for `.u16`; for 16 values of 16 bits and
-- every amount from 0 to 40.
open PTX.Instructions.Shr in
example : ((List.range 16).all fun a =>
      (List.range 41).all fun k =>
        (List.range 16).all fun i =>
          let x := BitVec.ofNat 16 (a * 4111 + 0x8001)
          (value s16 x (BitVec.ofNat 32 k)).getLsbD i
              == (if i + k < 16 then x.getLsbD (i + k) else x.msb) &&
            (value u16 x (BitVec.ofNat 32 k)).getLsbD i
              == (decide (i + k < 16) && x.getLsbD (i + k)))
    = true := by decide +kernel
-- As a number: for `.s32` the value divided by `2^k`, rounded down, and for `.u32` the same
-- of the value read unsigned, for every amount below the width; from there on 0, or -1
-- for a negative `.s32`.
open PTX.Instructions.Shr in
example : ([0x92345679, 0x12345679].all fun v =>
      (List.range 70).all fun k =>
        let x := BitVec.ofNat 32 v
        (value s32 x (BitVec.ofNat 32 k)).toInt
            == (if k < 32 then x.toInt / 2 ^ k else if x.toInt < 0 then -1 else 0) &&
          (value u32 x (BitVec.ofNat 32 k)).toNat
            == (if k < 32 then x.toNat / 2 ^ k else 0))
    = true := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "supported on all target architectures": a form
names its type and nothing else. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `shr` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", reg u32 "%k",
        ins "shr" [t.name?.getD ""] [r "%x", r "%x", r "%k"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : (Shr.types.map fun t => Shr.features ⟨t, .bucket, .bucket, .bucket⟩)
    = [[⟨".b16"⟩], [⟨".b32"⟩], [⟨".b64"⟩], [⟨".u16"⟩], [⟨".u32"⟩], [⟨".u64"⟩], [⟨".s16"⟩],
       [⟨".s32"⟩], [⟨".s64"⟩]] := by decide +kernel
example : (PTX.Instructions.Shr.types.all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %x, 0xcafef00d
1  mov.u32 %n, 4
2  shr.u32 %y, %x, %n              // 0x0cafef00
3  shr.s32 %z, %x, %n              // 0xfcafef00: the sign shifted in
4  shr.s32 %w, %x, 32              // the width: all ones
5  shr.b32 %u, %x, 0x100000001     // the low 32 bits of the constant: by 1
6  mov.s32 %s, -1
7  shr.s16 %h, 0xf00d, %s          // the amount 0xffffffff, clamped to 16: all ones
8  shr.u16 %g, 0xf00d, %s          // the same, unsigned: 0
9  shr.s64 %d, 0x8000000000000000, 63   // all ones
10 shr.b64 %e, 0x8000000000000000, 63   // 1
11 shr.b32 %f, 0fBF800000, 1       // the bits of -1.0, shifted, into an `.f32` register
12 setp.eq.s32 %p, %w, -1          // true
13 @!%p shr.s32 %z, %z, 1          // not executed
14 @%p shr.u32 %n, %x, %n          // executed: 0xcafef00d shifted by 4
``` -/

def regs : List (String × DataType) :=
  [("%x", b32), ("%n", u32), ("%y", u32), ("%z", s32), ("%w", s32), ("%u", b32), ("%s", s32),
   ("%h", s16), ("%g", u16), ("%d", s64), ("%e", b64), ("%f", f32), ("%p", pred)]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%x", n 0xcafef00d],
   ins "mov" ["u32"] [r "%n", n 4],
   ins "shr" ["u32"] [r "%y", r "%x", r "%n"],
   ins "shr" ["s32"] [r "%z", r "%x", r "%n"],
   ins "shr" ["s32"] [r "%w", r "%x", n 32],
   ins "shr" ["b32"] [r "%u", r "%x", n 0x100000001],
   ins "mov" ["s32"] [r "%s", neg 1],
   ins "shr" ["s16"] [r "%h", n 0xf00d, r "%s"],
   ins "shr" ["u16"] [r "%g", n 0xf00d, r "%s"],
   ins "shr" ["s64"] [r "%d", n 0x8000000000000000, n 63],
   ins "shr" ["b64"] [r "%e", n 0x8000000000000000, n 63],
   ins "shr" ["b32"] [r "%f", .const (.f32Bits 0xBF800000), n 1],
   ins "setp" ["eq", "s32"] [r "%p", r "%w", neg 1],
   ins "shr" ["s32"] [r "%z", r "%z", n 1] (gd "%p" true),
   ins "shr" ["u32"] [r "%n", r "%x", r "%n"] (gd "%p")]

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

example : results = some [some 0xcafef00d, some 0xcafef00, some 0xcafef00, some 0xfcafef00,
    some 0xffffffff, some 0x657f7806, some 0xffffffff, some 0xffff, some 0,
    some 0xffffffffffffffff, some 1, some 0x5fc00000, some 1] := by
  decide +kernel

end PTX.Tests.Instructions.Shr
