module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `bfi` (9.7.1.21)

What the decoder of `PTXLean/Instructions/Bfi.lean` says, with one example for each probe on
`bfi` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
cases the text of the section names; when the instruction is there; and a kernel, stepped.

What the device gives for the forms, at every start and every length from 0 to 70 and more,
is in `Tests/Instructions/BfiVectors.lean`, which `scripts/probes/bfi-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Bfi

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The types: `.type = { .b32, .b64 }`, one modifier -/

-- bfi-b32
example : verdict (ins "bfi" ["b32"] [r "%br", r "%br", r "%br", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bfi-b64
example : verdict (ins "bfi" ["b64"] [r "%bd", r "%bd", r "%bd", n 3, n 4])
    = .accepted := by decide +kernel
-- bfi-example: the example of the section, `bfi.b32 d,a,b,start,len;`
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r2", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bfi-b64-registers: with `.b64` a register `c` or `d` above 255 has no meaning in the model, at run time: the device reads all of its bits (D25, `scripts/probes/bfi.py`)
example : verdict (ins "bfi" ["b64"] [r "%bd", r "%bd", r "%d", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bfi-b64-register-start
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", r "%r", n 8])
    = .accepted := by decide +kernel
-- bfi-b64-register-length
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", n 8, r "%s"])
    = .accepted := by decide +kernel
-- bfi-b64-zero-length
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", r "%r", n 0])
    = .accepted := by decide +kernel
-- bfi-b64-component-start: with `.b64` `c` in any component is read as the section says (D26 is of `.b32`)
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", sel "%v" 2, n 4])
    = .accepted := by decide +kernel
-- bfi-u32: not a `.type` of the syntax: "Unexpected instruction types specified for 'bfi'"
example : verdict (ins "bfi" ["u32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-s32
example : verdict (ins "bfi" ["s32"] [r "%s", r "%s", r "%s", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-u64
example : verdict (ins "bfi" ["u64"] [r "%d", r "%d", r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-s64
example : verdict (ins "bfi" ["s64"] [r "%d", r "%d", r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-b16
example : verdict (ins "bfi" ["b16"] [r "%bh", r "%bh", r "%bh", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-u16
example : verdict (ins "bfi" ["u16"] [r "%h", r "%h", r "%h", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-b8
example : verdict (ins "bfi" ["b8"] [r "%b", r "%b", r "%b", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-b128
example : verdict (ins "bfi" ["b128"] [r "%q", r "%q", r "%q", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-f32
example : verdict (ins "bfi" ["f32"] [r "%f", r "%f", r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-f64
example : verdict (ins "bfi" ["f64"] [r "%fd", r "%fd", r "%fd", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-pred
example : verdict (ins "bfi" ["pred"] [r "%p", r "%p", r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-no-type
example : verdict (ins "bfi" [] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-type-twice
example : verdict (ins "bfi" ["b32", "b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-two-types
example : verdict (ins "bfi" ["b32", "b64"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-sat
example : verdict (ins "bfi" ["sat", "b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-cc
example : verdict (ins "bfi" ["cc", "b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-vector-modifier
example : verdict (ins "bfi" ["v2", "b32"] [r "%w", r "%w", r "%w", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### `f`, `a` and `b`: a register of the size (5.2.1) -/

-- bfi-unsigned-registers
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-signed-registers
example : verdict (ins "bfi" ["b32"] [r "%s", r "%s", r "%s", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-64-registers
example : verdict (ins "bfi" ["b64"] [r "%d", r "%bd", r "%d", n 1, n 2])
    = .accepted := by decide +kernel
-- bfi-float-destination: `.b32` and `.b64` are bit-size types: a register of any fundamental type of the size (5.2.1)
example : verdict (ins "bfi" ["b32"] [r "%f", r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-float-source
example : verdict (ins "bfi" ["b32"] [r "%r", r "%f", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-float-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%f", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-double-source
example : verdict (ins "bfi" ["b64"] [r "%d", r "%fd", r "%d", n 1, n 2])
    = .accepted := by decide +kernel
-- bfi-double-base
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%fd", n 1, n 2])
    = .accepted := by decide +kernel
-- bfi-double-destination
example : verdict (ins "bfi" ["b64"] [r "%fd", r "%d", r "%d", n 1, n 2])
    = .accepted := by decide +kernel
-- bfi-half-pair-destination
example : verdict (ins "bfi" ["b32"] [r "%hx", r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-half-pair-source
example : verdict (ins "bfi" ["b32"] [r "%r", r "%hx", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-half-pair-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%hx", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-half-destination
example : verdict (ins "bfi" ["b32"] [r "%fh", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-wider-source
example : verdict (ins "bfi" ["b32"] [r "%r", r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-wider-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-wider-destination
example : verdict (ins "bfi" ["b32"] [r "%d", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-narrower-destination
example : verdict (ins "bfi" ["b64"] [r "%r", r "%d", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-narrower-source
example : verdict (ins "bfi" ["b32"] [r "%r", r "%h", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-narrower-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%bh", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-narrower-64-source
example : verdict (ins "bfi" ["b64"] [r "%d", r "%r", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-predicate-source
example : verdict (ins "bfi" ["b32"] [r "%r", r "%p", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-predicate-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-b128-source
example : verdict (ins "bfi" ["b64"] [r "%d", r "%q", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-start-s32: `c` and `d`: "type .u32", a 32-bit integer register
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-b32
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- bfi-length-s32
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- bfi-length-b32
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", r "%r", r "%br"])
    = .accepted := by decide +kernel
-- bfi-start-u16
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-u16
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%h"])
    = .invalid := by decide +kernel
-- bfi-start-b16
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%bh", r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-u8
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%b", r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-u64
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- bfi-b64-start-u64
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- bfi-b64-length-b64
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", n 1, r "%bd"])
    = .invalid := by decide +kernel
-- bfi-start-f32
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-f32
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- bfi-start-half-pair
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-half-pair
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- bfi-start-pred
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-pred
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- bfi-start-not-pred
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- bfi-source-not-pred
example : verdict (ins "bfi" ["b32"] [r "%r", .atom (.not "%p"), r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-special-register
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%laneid", r "%r"])
    = .invalid := by decide +kernel
-- bfi-special-register
example : verdict (ins "bfi" ["b32"] [r "%r", r "%laneid", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-base-special-register
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%laneid", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-vector
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%w", r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-vector
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%w"])
    = .invalid := by decide +kernel

/-! ### Constants -/


/-! ### Constants: `a` and `b` any constant of the size, its low bits; `c` and `d` "restricted to the 8-bit value range 0..255" -/

-- bfi-constants
example : verdict (ins "bfi" ["b32"] [r "%r", n 1, n 2, n 3, n 4])
    = .accepted := by decide +kernel
-- bfi-constant-source
example : verdict (ins "bfi" ["b32"] [r "%r", n 5, r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-constant-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", n 5, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-64-constants
example : verdict (ins "bfi" ["b64"] [r "%d", n 0xdeadbeefcafef00d, neg 1, n 60, n 8])
    = .accepted := by decide +kernel
-- bfi-negative-source
example : verdict (ins "bfi" ["b32"] [r "%r", neg 1, r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-constant-too-big
example : verdict (ins "bfi" ["b32"] [r "%r", n 0x100000001, r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-base-too-big
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", n 0x100000001, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-warp-size
example : verdict (ins "bfi" ["b32"] [r "%r", .const .warpSize, .const .warpSize, r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-field-warp-size
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const .warpSize, .const .warpSize])
    = .accepted := by decide +kernel
-- bfi-field-255
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", n 255, n 255])
    = .accepted := by decide +kernel
-- bfi-field-zero
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", n 0, n 0])
    = .accepted := by decide +kernel
-- bfi-start-256
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", n 256, r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-256
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 256])
    = .invalid := by decide +kernel
-- bfi-b64-start-256
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", n 256, n 8])
    = .invalid := by decide +kernel
-- bfi-length-300
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", r "%r", n 300])
    = .invalid := by decide +kernel
-- bfi-start-negative
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", neg 1, r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-negative
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", neg 1])
    = .invalid := by decide +kernel
-- bfi-start-wide
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", n 0x100000001, r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-sign
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", n 0x80000000, r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-all-ones
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", n 0xffffffff, r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-287
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", n 0x11f])
    = .invalid := by decide +kernel
-- bfi-start-expression
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.bin .sub (.int 256) (.int 1)), r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-negative-zero
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", neg 0, r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-unsigned
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.int 5 true), r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-unsigned-cast
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.un .toU64 (.int 5)), r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-shift
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.bin .shl (.int 1) (.int 8)), r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-decimal
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", dec 1.0, r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-single
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- bfi-single-source
example : verdict (ins "bfi" ["b32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-single-base
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-double-constant
example : verdict (ins "bfi" ["b64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), r "%d", n 1, n 2])
    = .accepted := by decide +kernel
-- bfi-decimal-source
example : verdict (ins "bfi" ["b64"] [r "%d", dec 1.5, r "%d", n 1, n 2])
    = .accepted := by decide +kernel

/-! ### Other operands -/

-- bfi-components: DEVICE: D26. With `.b32` the device gives `b` where `c` is in a component other than the first (`scripts/probes/bfi.py`).
example : verdict (ins "bfi" ["b32"] [sel "%v" 0, sel "%v" 1, sel "%v" 2, sel "%v" 3, sel "%v" 0])
    = .undefined := by decide +kernel
-- bfi-components-start-first
example : verdict (ins "bfi" ["b32"] [sel "%v" 1, sel "%v" 2, sel "%v" 3, sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- bfi-64-component
example : verdict (ins "bfi" ["b64"] [sel "%vd" 0, sel "%vd" 1, sel "%vd" 0, n 3, n 7])
    = .accepted := by decide +kernel
-- bfi-component-start: DEVICE: D26
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", sel "%vb" 1, r "%r"])
    = .undefined := by decide +kernel
-- bfi-component-start-w: DEVICE: D26
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", sel "%v" 3, n 8])
    = .undefined := by decide +kernel
-- bfi-component-start-first
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", sel "%vb" 0, r "%r"])
    = .accepted := by decide +kernel
-- bfi-component-length
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", sel "%v" 3])
    = .accepted := by decide +kernel
-- bfi-start-64-component: `c` and `d` in a component of a vector register of another size: not a `.u32` operand
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", sel "%vd" 1, r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-64-component
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", sel "%vd" 0])
    = .invalid := by decide +kernel
-- bfi-start-16-component
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", sel "%vh" 1, r "%r"])
    = .invalid := by decide +kernel
-- bfi-b64-start-64-component
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", sel "%vd" 0, r "%r"])
    = .invalid := by decide +kernel
-- bfi-same-registers
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-bucket
example : verdict (ins "bfi" ["b32"] [.atom .bucket, r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-constant-destination
example : verdict (ins "bfi" ["b32"] [n 0, r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-vector-register
example : verdict (ins "bfi" ["b32"] [r "%w", r "%w", r "%w", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-four-operands
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-six-operands
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-address-operand
example : verdict (ins "bfi" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-address
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- bfi-vector-operand
example : verdict (ins "bfi" ["b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-variable
example : verdict (ins "bfi" ["b64"] [r "%d", r "g", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "bfi" ["b64"] [r "%d", .atom (.sum "g" (.int 4)), r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-base-variable-offset: STRICTER: the same as `b`
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", .atom (.sum "g" (.int 4)), n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-start-variable-offset: STRICTER: the same as `c`
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-variable-offset: STRICTER: the same as `d`
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- bfi-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "bfi" ["b64"] [r "%d", r "inc", r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-base-function: STRICTER: the same as `b`
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "inc", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "bfi" ["b32"] [r "%r", r "k", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-function
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "inc", r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-kernel
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- bfi-guard
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- bfi-guard-negated
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", n 1, n 2] (gd "%p" true))
    = .accepted := by decide +kernel
-- bfi-guard-component-source
example : verdict (ins "bfi" ["b32"] [r "%r", sel "%v" 0, sel "%v" 1, r "%r", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- bfi-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bfi.py`).
example : verdict (ins "bfi" ["b32"] [sel "%v" 1, r "%r", r "%r", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- bfi-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "bfi" ["b32"] [sel "%v" 0, r "%r", r "%r", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- bfi-guard-64-component: DEVICE: D1
example : verdict (ins "bfi" ["b64"] [sel "%vd" 1, r "%d", r "%d", n 1, n 2] (gd "%p" true))
    = .undefined := by decide +kernel
-- bfi-guard-not-ptx: the operands are checked before the guard and before D26
example : verdict (ins "bfi" ["b32"] [sel "%v" 1, r "%d", r "%r", r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- bfi-guard-constant-not-ptx
example : verdict (ins "bfi" ["b32"] [sel "%v" 1, r "%r", r "%r", n 256, r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- bfi-guard-component-start: DEVICE: D1 and D26
example : verdict (ins "bfi" ["b32"] [sel "%v" 0, r "%r", r "%r", sel "%v" 1, r "%r"] (gd "%p"))
    = .undefined := by decide +kernel

/-! ### More constants and registers: floating-point constants of another size, floating-point registers, expressions as `c` -/

-- bfi-decimal-b32
example : verdict (ins "bfi" ["b32"] [r "%r", dec 1.5, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-double-constant-b32
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", .const (.f64Bits 0x3FF0000000000000), r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bfi-single-constant-b64
example : verdict (ins "bfi" ["b64"] [r "%d", .const (.f32Bits 0x3F800000), r "%d", n 1, n 2])
    = .invalid := by decide +kernel
-- bfi-double-registers
example : verdict (ins "bfi" ["b64"] [r "%fd", r "%fd", r "%fd", n 1, n 2])
    = .accepted := by decide +kernel
-- bfi-float-registers
example : verdict (ins "bfi" ["b32"] [r "%f", r "%f", r "%f", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-masked
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.bin .band (.bin .sub (.int 0) (.int 1)) (.int 255)), r "%r"])
    = .accepted := by decide +kernel
-- bfi-start-complement
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.un .compl (.int 0xffffff00)), r "%r"])
    = .invalid := by decide +kernel
-- bfi-start-signed-cast
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", .const (.un .toS64 (.un .neg (.int 1))), r "%r"])
    = .invalid := by decide +kernel
-- bfi-length-double
example : verdict (ins "bfi" ["b64"] [r "%d", r "%d", r "%d", n 1, .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- bfi-start-float-component
example : verdict (ins "bfi" ["b32"] [r "%r", r "%r", r "%r", sel "%vf" 0, r "%r"])
    = .invalid := by decide +kernel
-- bfi-a-vector-component-float
example : verdict (ins "bfi" ["b32"] [r "%r", sel "%vf" 1, r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bfi-half-component-source
example : verdict (ins "bfi" ["b32"] [r "%r", sel "%vh" 0, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### What the forms compute

The semantics block (`Bfi.value`, the loop as it is written): `pos = c & 0xff`,
`len = d & 0xff`, `f = b`, and `f[pos+i] = a[i]` for `i < len` with `pos+i <= msb`. Here
`a` is `0xcafef00d` (or `0xdeadbeefcafef00d`) and `b` is `0x12345678` (or
`0x0123456789abcdef`). -/

/-- The value of `bfi.t` for `a`, `b`, `c` and `d`. -/
def value (t : DataType) (x y : BitVec t.width) (c d : BitVec 32) : BitVec t.width :=
  PTX.Instructions.Bfi.value t x y c d

-- "If the bit field length is zero, the result is b"; also where the low 8 bits of `d` are 0.
example : (value b32 (0xcafef00d : BitVec 32) 0x12345678 4 0,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 60 0,
    value b32 (0xcafef00d : BitVec 32) 0x12345678 0x100 0x100)
    = (0x12345678, 0x0123456789abcdef, 0x12345678) := by decide +kernel

-- "If the start position is beyond the msb of the input, the result is b".
example : (value b32 (0xcafef00d : BitVec 32) 0x12345678 32 8,
    value b32 (0xcafef00d : BitVec 32) 0x12345678 255 255,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 64 1,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 200 3)
    = (0x12345678, 0x12345678, 0x0123456789abcdef, 0x0123456789abcdef) := by decide +kernel

-- A field that runs past the msb is cut there (`pos+i<=msb`): the low bits of `a` up to it.
example : (value b32 (0xcafef00d : BitVec 32) 0x12345678 28 8,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 60 255,
    value b32 (0xcafef00d : BitVec 32) 0x12345678 31 2)
    = (0xd2345678, 0xd123456789abcdef, 0x92345678) := by decide +kernel

-- The length 255 from 0 inserts every bit of `a`, and no more: the result is `a`. So do the
-- width and more; one less keeps the msb of `b`.
example : (value b32 (0xcafef00d : BitVec 32) 0x12345678 0 255,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 0 255,
    value b32 (0xcafef00d : BitVec 32) 0x12345678 0 32,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 0 64,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 0 63)
    = (0xcafef00d, 0xdeadbeefcafef00d, 0xcafef00d, 0xdeadbeefcafef00d, 0x5eadbeefcafef00d) := by
  decide +kernel

-- A field within the type: the low `len` bits of `a` at `pos`, `b` around them.
example : (value b32 (0xcafef00d : BitVec 32) 0x12345678 8 8,
    value b32 (0xcafef00d : BitVec 32) 0x12345678 4 12,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 16 16,
    value b32 (0xffffffff : BitVec 32) 0 3 5, value b32 (0 : BitVec 32) 0xffffffff 3 5)
    = (0x12340d78, 0x123400d8, 0x01234567f00dcdef, 0xf8, 0xffffff07) := by decide +kernel

-- Only the low 8 bits of `c` and `d` count ("pos = c & 0xff", "len = d & 0xff"). With
-- `.b64` the device does not drop the others (`docs/deviations.md`, D25), and the program
-- stops there (below); the value is the section's.
example : (value b32 (0xcafef00d : BitVec 32) 0x12345678 0x108 0x104,
    value b32 (0xcafef00d : BitVec 32) 0x12345678 0xffffff04 0x80000008,
    value b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 0x100 8)
    = (0x12345d78, 0x123450d8, 0x0123456789abcd0d) := by decide +kernel

-- The closed form, a mask and a shift, gives the same (`Bfi.value_eq_closed`).
open PTX.Instructions in
example : (Bfi.closed b32 (0xcafef00d : BitVec 32) 0x12345678 28 8,
    Bfi.closed b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 0 255,
    Bfi.closed b32 (0xcafef00d : BitVec 32) 0x12345678 40 255,
    Bfi.closed b64 (0xdeadbeefcafef00d : BitVec 64) 0x0123456789abcdef 16 16)
    = (0xd2345678, 0xdeadbeefcafef00d, 0x12345678, 0x01234567f00dcdef) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "`bfi` requires `sm_20` or higher": every form names the
feature `bfi`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Bfi.features ⟨b32, .bucket, .bucket, .bucket, .bucket, .bucket⟩,
    Bfi.features ⟨b64, .bucket, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".b32"⟩, ⟨"bfi"⟩], [⟨".b64"⟩, ⟨"bfi"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨1, 4⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
      (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map
      (there PTX.Instructions.Bfi.feature))
    = [false, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `bfi` of this type and these operands is valid for the version and
the target. -/
def validOn (version : Version) (arch : Arch) (t : String) (ops : List Operand) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg b64 "%y", reg u32 "%z", ins "bfi" [t] ops, ret]] version
      with target := { arch } }).toOption.isSome

example : ([("b32", [r "%x", r "%x", r "%x", r "%z", r "%z"]),
      ("b32", [r "%x", r "%x", n 5, n 7, r "%z"]),
      ("b64", [r "%y", r "%y", r "%y", n 3, n 4]), ("b64", [r "%y", n 1, r "%y", r "%z", n 8])].all
      fun (t, ops) =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t ops && validOn ⟨8, 3⟩ ⟨90, .a⟩ t ops &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t ops && validOn ⟨9, 5⟩ ⟨121, .a⟩ t ops) = true := by
  decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0xcafef00d
1  mov.b32 %b, 0x12345678
2  mov.u32 %c, 0x108                 // the start 8, with a bit above the low 8
3  bfi.b32 %e, %a, %b, %c, 8         // 0x12340d78
4  bfi.b32 %g, %a, %b, 28, 8         // cut at the msb: 0xd2345678
5  mov.b64 %f, 0xdeadbeefcafef00d
6  mov.b64 %h, 0x0123456789abcdef
7  bfi.b64 %i, %f, %h, 60, 8         // 0xd123456789abcdef
8  bfi.b64 %f, %f, %h, 0, 255        // every bit of a: 0xdeadbeefcafef00d
9  bfi.b32 %j, %a, %b, 40, 255       // the start beyond the msb: b
10 setp.eq.b32 %q, %j, %b            // true
11 @!%q bfi.b32 %j, %a, %b, 0, 32    // not executed
```
-/

def regs : List Stmt :=
  [reg b32 "%a", reg b32 "%b", reg u32 "%c", reg b32 "%e", reg b32 "%g", reg b64 "%f",
   reg b64 "%h", reg b64 "%i", reg b32 "%j", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0xcafef00d], ins "mov" ["b32"] [r "%b", n 0x12345678],
   ins "mov" ["u32"] [r "%c", n 0x108],
   ins "bfi" ["b32"] [r "%e", r "%a", r "%b", r "%c", n 8],
   ins "bfi" ["b32"] [r "%g", r "%a", r "%b", n 28, n 8],
   ins "mov" ["b64"] [r "%f", n 0xdeadbeefcafef00d],
   ins "mov" ["b64"] [r "%h", n 0x0123456789abcdef],
   ins "bfi" ["b64"] [r "%i", r "%f", r "%h", n 60, n 8],
   ins "bfi" ["b64"] [r "%f", r "%f", r "%h", n 0, n 255],
   ins "bfi" ["b32"] [r "%j", r "%a", r "%b", n 40, n 255],
   ins "setp" ["eq", "b32"] [r "%q", r "%j", r "%b"],
   ins "bfi" ["b32"] [r "%j", r "%a", r "%b", n 0, n 32] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 8 (`%a` to `%j`) after the body, run by one thread; nothing if the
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
          (th.readReg ⟨k, ⟨[b32, b32, u32, b32, b32, b64, b64, b64, b32].getD k b32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0xcafef00d, some 0x12345678, some 0x108, some 0x12340d78,
    some 0xd2345678, some 0xdeadbeefcafef00d, some 0x0123456789abcdef,
    some 0xd123456789abcdef, some 0x12345678] := by
  decide +kernel

/-! ### `.b64` with `c` or `d` above 255 (D25)

The form decodes; its program stops as unsupported where `c` or `d`, read as `.u32`, is above
255 with `.b64` (`Bfi.outside`, `Bfi.behaves_exec_outside`), and gives the section's result
otherwise. With `.b32` it never stops.

```
0  mov.b64 %f, 0xdeadbeefcafef00d
1  mov.b64 %h, 0x0123456789abcdef
2  mov.u32 %c, C
3  bfi.b64 %f, %f, %h, %c, 8
```
-/

open PTX.Instructions in
example : (Bfi.outside b64 0x100 8, Bfi.outside b64 3 0x105, Bfi.outside b64 255 255,
    Bfi.outside b32 0x100 0xffffffff, Bfi.outside b32 0x80000000 0x80000000)
    = (true, true, false, false, false) := by decide +kernel

/-- The module with the start `start` in a register. -/
def wideModule (start : Nat) : Module :=
  modOf [kernel [reg b64 "%f", reg b64 "%h", reg u32 "%c",
    ins "mov" ["b64"] [r "%f", n 0xdeadbeefcafef00d],
    ins "mov" ["b64"] [r "%h", n 0x0123456789abcdef], ins "mov" ["u32"] [r "%c", n start],
    ins "bfi" ["b64"] [r "%f", r "%f", r "%h", r "%c", n 8], ret]]

/-- How the run ended: with this value in `%f`, or stopped as unsupported. -/
inductive Outcome where
  | value (v : Nat)
  | stopped
deriving DecidableEq

/-- After the four instructions, run by one thread: `%f`, or `stopped` if the program
stopped as unsupported; nothing if the module is not valid or the run stops otherwise. -/
def wideResult (start : Nat) : Option Outcome :=
  ((PTX.Instructions.checkModule (wideModule start)).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (List.replicate 4 ⟨0, 0⟩) ⟨M, []⟩ with
    | .ok s => ((s.machine.thread? ⟨0, 0⟩).bind fun th =>
        (th.readReg ⟨0, ⟨b64, 1⟩⟩).map fun v => .value v.toNat)
    | .error (.failed (.unsupported _)) => some .stopped
    | .error _ => none

-- At 60: `0xd123456789abcdef`; at 255, beyond the msb: `b`; at 256 and `0x13c`: no meaning,
-- where the section would insert at 0 and at 60 and the device gives `b` for both.
example : (wideResult 60, wideResult 255, wideResult 0x100, wideResult 0x13c)
    = (some (.value 0xd123456789abcdef), some (.value 0x0123456789abcdef), some .stopped,
       some .stopped) := by decide +kernel

end PTX.Tests.Instructions.Bfi
