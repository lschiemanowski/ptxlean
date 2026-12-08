module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `mad` (9.7.1.4)

What the decoder of `PTXLean/Instructions/MadInt.lean` says, with one example for each probe
on integer `mad` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `mad` is integer `mad`; what
the forms compute; and a kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/MadIntVectors.lean`, which `scripts/probes/mad-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MadInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modes and types

`.mode = { .hi, .lo, .wide }` and `.type = { .u16, .u32, .u64, .s16, .s32, .s64 }`, a mode and then a type, and `mad.hi.sat.s32`; `.wide` "is supported only for 16-bit and 32-bit integer types", and `.sat` "applies only to .s32 type in .hi mode". -/

-- madint-hi-u16
example : verdict (ins "mad" ["hi", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- madint-hi-u32
example : verdict (ins "mad" ["hi", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madint-hi-u64
example : verdict (ins "mad" ["hi", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madint-hi-s16
example : verdict (ins "mad" ["hi", "s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- madint-hi-s32
example : verdict (ins "mad" ["hi", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madint-hi-s64
example : verdict (ins "mad" ["hi", "s64"] [r "%bd", r "%d", r "%bd", r "%d"])
    = .accepted := by decide +kernel
-- madint-lo-u16
example : verdict (ins "mad" ["lo", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- madint-lo-u32
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madint-lo-u64
example : verdict (ins "mad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madint-lo-s16
example : verdict (ins "mad" ["lo", "s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- madint-lo-s32
example : verdict (ins "mad" ["lo", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madint-lo-s64
example : verdict (ins "mad" ["lo", "s64"] [r "%bd", r "%d", r "%bd", r "%d"])
    = .accepted := by decide +kernel
-- madint-wide-u16
example : verdict (ins "mad" ["wide", "u16"] [r "%r", r "%h", r "%h", r "%r"])
    = .accepted := by decide +kernel
-- madint-wide-u32
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%r2", r "%d"])
    = .accepted := by decide +kernel
-- madint-wide-s16
example : verdict (ins "mad" ["wide", "s16"] [r "%s", r "%sh", r "%sh", r "%s"])
    = .accepted := by decide +kernel
-- madint-wide-s32
example : verdict (ins "mad" ["wide", "s32"] [r "%bd", r "%s", r "%s", r "%bd"])
    = .accepted := by decide +kernel
-- madint-hi-sat-s32
example : verdict (ins "mad" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madint-example: the example of the section, `mad.lo.s32 r,p,q,r;`
example : verdict (ins "mad" ["lo", "s32"] [r "%s", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- madint-example-guard: the example of the section, `@p mad.lo.s32 d,a,b,c;`
example : verdict (ins "mad" ["lo", "s32"] [r "%s", r "%s", r "%s", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- madint-wide-u64: "The .wide suffix is supported only for 16-bit and 32-bit integer types"
example : verdict (ins "mad" ["wide", "u64"] [r "%q", r "%d", r "%d", r "%q"])
    = .invalid := by decide +kernel
-- madint-wide-s64
example : verdict (ins "mad" ["wide", "s64"] [r "%q", r "%d", r "%d", r "%q"])
    = .invalid := by decide +kernel
-- madint-wide-u64-narrow
example : verdict (ins "mad" ["wide", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madint-hi-sat-u32: `.sat` "applies only to .s32 type in .hi mode"
example : verdict (ins "mad" ["hi", "sat", "u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-hi-sat-s64
example : verdict (ins "mad" ["hi", "sat", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madint-hi-sat-s16
example : verdict (ins "mad" ["hi", "sat", "s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- madint-hi-sat-u16
example : verdict (ins "mad" ["hi", "sat", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- madint-lo-sat
example : verdict (ins "mad" ["lo", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-wide-sat
example : verdict (ins "mad" ["wide", "sat", "s32"] [r "%d", r "%s", r "%s", r "%d"])
    = .invalid := by decide +kernel
-- madint-sat-first
example : verdict (ins "mad" ["sat", "hi", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-sat-no-mode
example : verdict (ins "mad" ["sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-sat-last: STRICTER: the syntax has `.sat` between the mode and the type
example : verdict (ins "mad" ["hi", "s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-sat-twice: STRICTER: the syntax has `.sat` once
example : verdict (ins "mad" ["hi", "sat", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-sat-twice-last: STRICTER
example : verdict (ins "mad" ["hi", "sat", "s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-no-mode
example : verdict (ins "mad" ["u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-no-mode-s16
example : verdict (ins "mad" ["s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- madint-no-type
example : verdict (ins "mad" ["lo"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-no-type-hi-sat
example : verdict (ins "mad" ["hi", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-no-modifier
example : verdict (ins "mad" [] [r "%r", r "%r", r "%r2", r "%r"]) = .invalid := by decide +kernel
-- madint-type-first
example : verdict (ins "mad" ["u32", "lo"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-type-first-wide
example : verdict (ins "mad" ["s32", "wide"] [r "%d", r "%s", r "%s", r "%d"])
    = .invalid := by decide +kernel
-- madint-two-modes
example : verdict (ins "mad" ["lo", "hi", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-mode-twice
example : verdict (ins "mad" ["lo", "lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-type-twice
example : verdict (ins "mad" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-two-types
example : verdict (ins "mad" ["lo", "u32", "s32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-b16
example : verdict (ins "mad" ["lo", "b16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- madint-b32
example : verdict (ins "mad" ["lo", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- madint-b64
example : verdict (ins "mad" ["hi", "b64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- madint-u8
example : verdict (ins "mad" ["lo", "u8"] [r "%b", r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- madint-s8
example : verdict (ins "mad" ["lo", "s8"] [r "%b", r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- madint-pred
example : verdict (ins "mad" ["lo", "pred"] [r "%p", r "%p", r "%p2", r "%p"])
    = .invalid := by decide +kernel
-- madint-u16x2
example : verdict (ins "mad" ["lo", "u16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- madint-s16x2
example : verdict (ins "mad" ["lo", "s16x2"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- madint-rounded
example : verdict (ins "mad" ["lo", "rn", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-ftz
example : verdict (ins "mad" ["lo", "ftz", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-not-a-mode
example : verdict (ins "mad" ["sync", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-hi-f32: a mode makes the `mad` integer `mad`
example : verdict (ins "mad" ["hi", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madint-lo-f64
example : verdict (ins "mad" ["lo", "f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- madint-integer-and-float
example : verdict (ins "mad" ["lo", "u32", "f32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-float-and-integer
example : verdict (ins "mad" ["f32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madint-float: PART: floating-point `mad` (9.7.3.7), an instruction no file defines yet
example : verdict (ins "mad" ["rn", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madint-float-sat: PART: floating-point `mad` (9.7.3.7)
example : verdict (ins "mad" ["rn", "sat", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .undefined := by decide +kernel
-- madint-cc: PART: `mad.cc` (9.7.2.5), an instruction no file defines yet
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .undefined := by decide +kernel
-- madint-hi-cc: PART: `mad.cc` (9.7.2.5)
example : verdict (ins "mad" ["hi", "cc", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .undefined := by decide +kernel
-- madint-cc-sat: PART: a `mad` with `.cc` is left to `mad.cc` (9.7.2.5), which no file defines yet; ptxas refuses this one ("Modifier '.cc' cannot be combined with modifier '.sat'"), which is for that unit to say
example : verdict (ins "mad" ["hi", "sat", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .undefined := by decide +kernel
-- madint-cc-u16: PART: left to `mad.cc` (9.7.2.5); ptxas refuses it ("Modifier '.cc' applies only to mad.lo integer types")
example : verdict (ins "mad" ["lo", "cc", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .undefined := by decide +kernel

/-! ### Operands

"The type of the operation represents the types of the a and b operands"; `c` and the destination have that type for `.hi` and `.lo`, and the type twice as wide for `.wide`. A register of an integer or bit-size type of the size goes with a type (5.2.1). -/

-- madint-bits-registers
example : verdict (ins "mad" ["lo", "u32"] [r "%br", r "%br", r "%r", r "%br"])
    = .accepted := by decide +kernel
-- madint-signed-unsigned
example : verdict (ins "mad" ["hi", "s32"] [r "%r", r "%r", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- madint-unsigned-signed-16
example : verdict (ins "mad" ["hi", "u16"] [r "%sh", r "%bh", r "%h", r "%sh"])
    = .accepted := by decide +kernel
-- madint-wide-bits
example : verdict (ins "mad" ["wide", "u32"] [r "%bd", r "%r", r "%br", r "%bd"])
    = .accepted := by decide +kernel
-- madint-wide-u16-bits
example : verdict (ins "mad" ["wide", "u16"] [r "%br", r "%h", r "%bh", r "%br"])
    = .accepted := by decide +kernel
-- madint-wide-unsigned-addend
example : verdict (ins "mad" ["wide", "s16"] [r "%r", r "%sh", r "%h", r "%s"])
    = .accepted := by decide +kernel
-- madint-sat-unsigned-registers
example : verdict (ins "mad" ["hi", "sat", "s32"] [r "%r", r "%r", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- madint-wide-narrow-addend
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-wide-u16-narrow-addend
example : verdict (ins "mad" ["wide", "u16"] [r "%r", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- madint-wide-u16-64-addend
example : verdict (ins "mad" ["wide", "u16"] [r "%r", r "%h", r "%h", r "%d"])
    = .invalid := by decide +kernel
-- madint-wide-narrow-destination
example : verdict (ins "mad" ["wide", "u32"] [r "%r", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madint-wide-u16-64
example : verdict (ins "mad" ["wide", "u16"] [r "%d", r "%h", r "%h", r "%d"])
    = .invalid := by decide +kernel
-- madint-wide-wide-source
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madint-wide-wide-second-source
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madint-wide-b128
example : verdict (ins "mad" ["wide", "u32"] [r "%q", r "%r", r "%r", r "%q"])
    = .invalid := by decide +kernel
-- madint-hi-wide-addend
example : verdict (ins "mad" ["hi", "u32"] [r "%r", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madint-hi-wide-destination
example : verdict (ins "mad" ["hi", "u32"] [r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-lo-narrow-addend
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%h"])
    = .invalid := by decide +kernel
-- madint-narrow-source
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%h", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-byte-addend
example : verdict (ins "mad" ["lo", "u16"] [r "%h", r "%h", r "%h", r "%b"])
    = .invalid := by decide +kernel
-- madint-b128-register
example : verdict (ins "mad" ["lo", "u64"] [r "%q", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madint-predicate-addend
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- madint-float-addend
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- madint-float-register
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-float-destination
example : verdict (ins "mad" ["lo", "u32"] [r "%f", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-double-addend
example : verdict (ins "mad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%fd"])
    = .invalid := by decide +kernel
-- madint-half-addend
example : verdict (ins "mad" ["lo", "u16"] [r "%h", r "%h", r "%h", r "%fh"])
    = .invalid := by decide +kernel
-- madint-wide-single-addend
example : verdict (ins "mad" ["wide", "u16"] [r "%r", r "%h", r "%h", r "%f"])
    = .invalid := by decide +kernel
-- madint-wide-double-addend
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%r", r "%fd"])
    = .invalid := by decide +kernel
-- madint-wide-double-destination
example : verdict (ins "mad" ["wide", "u32"] [r "%fd", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madint-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%hx", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-half-pair-addend: STRICTER
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- madint-half-pair-destination: STRICTER
example : verdict (ins "mad" ["hi", "s32"] [r "%hx", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madint-wide-half-pair-destination: STRICTER
example : verdict (ins "mad" ["wide", "u16"] [r "%hx", r "%h", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- madint-wide-half-pair-addend: STRICTER
example : verdict (ins "mad" ["wide", "u16"] [r "%r", r "%h", r "%h", r "%hx"])
    = .invalid := by decide +kernel
-- madint-constants
example : verdict (ins "mad" ["lo", "u32"] [r "%r", n 3, n 5, n 7]) = .accepted := by decide +kernel
-- madint-constant-addend
example : verdict (ins "mad" ["hi", "s64"] [r "%d", r "%d", r "%d", neg 7])
    = .accepted := by decide +kernel
-- madint-constant-first
example : verdict (ins "mad" ["lo", "s16"] [r "%sh", neg 7, r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- madint-wide-constant-addend: `c` is read with the type of the destination: `2^32 + 1`
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%r", n 0x100000001])
    = .accepted := by decide +kernel
-- madint-wide-u16-constant-addend: cut to 32 bits: 1
example : verdict (ins "mad" ["wide", "u16"] [r "%r", r "%h", r "%h", n 0x100000001])
    = .accepted := by decide +kernel
-- madint-sat-constant: the low 32 bits: `-2^31`
example : verdict (ins "mad" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", n 2147483648])
    = .accepted := by decide +kernel
-- madint-negative-constant
example : verdict (ins "mad" ["lo", "u16"] [r "%h", neg 1, r "%h", r "%h"])
    = .accepted := by decide +kernel
-- madint-warp-size
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- madint-float-constant
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- madint-single-constant
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- madint-double-constant
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%r", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- madint-component-sources
example : verdict (ins "mad" ["lo", "u32"] [r "%r", sel "%v" 0, sel "%v" 1, sel "%v" 2])
    = .accepted := by decide +kernel
-- madint-component-destination
example : verdict (ins "mad" ["hi", "u32"] [sel "%v" 3, r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madint-wide-component
example : verdict (ins "mad" ["wide", "u32"] [sel "%vd" 0, sel "%v" 1, r "%r", sel "%vd" 1])
    = .accepted := by decide +kernel
-- madint-wide-16-component
example : verdict (ins "mad" ["wide", "u16"] [sel "%v" 1, sel "%vh" 0, n 7, sel "%vb" 0])
    = .accepted := by decide +kernel
-- madint-wide-component-addend-narrow
example : verdict (ins "mad" ["wide", "u32"] [r "%d", r "%r", r "%r", sel "%v" 0])
    = .invalid := by decide +kernel
-- madint-wide-component-source-wide
example : verdict (ins "mad" ["wide", "u32"] [r "%d", sel "%vd" 0, r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madint-sat-component-sources
example : verdict (ins "mad" ["hi", "sat", "s32"] [r "%s", sel "%v" 0, sel "%v" 1, sel "%vb" 0])
    = .accepted := by decide +kernel
-- madint-sat-component: DEVICE: D2. With a component as destination the device does not limit the sum (`scripts/probes/mad.py`).
example : verdict (ins "mad" ["hi", "sat", "s32"] [sel "%vb" 1, r "%s", r "%s", r "%s"])
    = .undefined := by decide +kernel
-- madint-sat-first-component: DEVICE: D2. The first component is not limited either.
example : verdict (ins "mad" ["hi", "sat", "s32"] [sel "%v" 0, r "%s", r "%s", r "%s"])
    = .undefined := by decide +kernel
-- madint-bucket
example : verdict (ins "mad" ["lo", "u32"] [.atom .bucket, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-wide-bucket
example : verdict (ins "mad" ["wide", "u32"] [.atom .bucket, r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madint-special-register
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- madint-not-predicate
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- madint-three-operands
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- madint-five-operands
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-address-operand
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel
-- madint-vector-operand
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", .braces [.ident "%r", .ident "%r2"]])
    = .invalid := by decide +kernel
-- madint-vector-register
example : verdict (ins "mad" ["lo", "u32"] [r "%w", r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- madint-variable
example : verdict (ins "mad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "g"])
    = .invalid := by decide +kernel
-- madint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "mad" ["lo", "u64"] [r "%d", r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- madint-variable-offset-32: STRICTER
example : verdict (ins "mad" ["lo", "u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "mad" ["lo", "u64"] [r "%d", r "%d", r "inc", r "%d"])
    = .invalid := by decide +kernel
-- madint-kernel: STRICTER
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- madint-guard
example : verdict (ins "mad" ["lo", "u32"] [r "%r", r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- madint-guard-negated
example : verdict (ins "mad" ["wide", "s32"] [r "%d", r "%s", r "%s", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- madint-guard-sat
example : verdict (ins "mad" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- madint-guard-component-source
example : verdict (ins "mad" ["hi", "u32"] [r "%r", sel "%v" 0, r "%r", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- madint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/mad.py`).
example : verdict (ins "mad" ["lo", "u32"] [sel "%v" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- madint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "mad" ["hi", "u32"] [sel "%v" 0, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- madint-guard-wide-component: DEVICE: D1
example : verdict (ins "mad" ["wide", "u32"] [sel "%vd" 1, r "%r", r "%r2", sel "%vd" 0] (gd "%p" true))
    = .undefined := by decide +kernel
-- madint-guard-sat-component: DEVICE: D1 and D2
example : verdict (ins "mad" ["hi", "sat", "s32"] [sel "%vb" 1, r "%s", r "%s", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- madint-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "mad" ["lo", "u32"] [sel "%v" 1, r "%r", r "%r", r "%f"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### The other instructions with the opcode `mad` -/

-- Which instruction a `mad` is: integer `mad`, unless it has `.cc` (`mad.cc`, 9.7.2.5) or
-- the shape of floating-point `mad` (9.7.3.7: floating-point types and neither a mode nor
-- an integer type).
open PTX.Instructions in
example : ([["lo", "u32"], ["hi", "sat", "s32"], ["wide", "s16"], ["u32"], ["lo"], [],
      ["b32"], ["hi", "f32"], ["lo", "u32", "f32"], ["f32", "u32"], ["rn", "f32"], ["f32"],
      ["rn", "ftz", "sat", "f32"], ["rn", "f64"], ["lo", "cc", "u32"], ["hi", "sat", "cc", "s32"],
      ["cc", "u32"], ["lo", "u32", "cc"]].map fun mods => MadInt.claims { opcode := "mad", mods })
    = [true, true, true, true, true, true, true, true, true, true, false, false, false, false,
       false, false, false, false] := by decide +kernel
open PTX.Instructions in
example : (MadInt.claims { opcode := "mad24", mods := ["lo", "u32"] },
    MadInt.claims { opcode := "madc", mods := ["lo", "u32"] },
    MadInt.claims { opcode := "mul", mods := ["lo", "u32"] }) = (false, false, false) := by
  decide +kernel

/-! ### What the forms compute

"t = a * b; n = bitwidth of type; d = t + c; // for .wide; d = t<2n-1..n> + c; // for .hi
variant; d = t<n-1..0> + c; // for .lo variant". The type says whether `a` and `b` are
signed; `c` is added in the size of the destination, and a carry out of it is lost. -/

/-- The value of `mad.mode{.sat}.t` for three operands. -/
def value (mode : PTX.Instructions.IntArith.Mode) (sat : Bool) (t : DataType)
    (x y : BitVec t.width) (z : BitVec (mode.dstType t).width) : BitVec (mode.dstType t).width :=
  PTX.Instructions.MadInt.value ⟨mode, sat, t, .bucket, .bucket, .bucket, .bucket⟩ x y z

-- `.lo`: the low half plus `c`; the carry out of the low half is lost.
example : (value .lo false u32 (0xffffffff : BitVec 32) 1 1, value .lo false s32 (0xffffffff : BitVec 32) 0xffffffff 5,
    value .lo false u16 (300 : BitVec 16) 300 0xa070, value .lo false u64 (0xffffffffffffffff : BitVec 64) 3 4,
    value .lo false s64 (0x8000000000000000 : BitVec 64) 2 7)
    = (0, 6, 0, 1, 7) := by decide +kernel

-- `.hi`: the high half plus `c`, with no carry from the low half. `(2^32 - 1)^2` has the
-- high half `2^32 - 2`, and 3 more is 1; `(-1) * (-1) = 1` has the high half 0.
example : (value .hi false u32 (0xffffffff : BitVec 32) 0xffffffff 3,
    value .hi false s32 (0xffffffff : BitVec 32) 0xffffffff 5,
    value .hi false u16 (0xffff : BitVec 16) 0xffff 0x0001,
    value .hi false s16 (0xffff : BitVec 16) 2 1,
    value .hi false u64 (0xffffffffffffffff : BitVec 64) 0xffffffffffffffff 2,
    value .hi false s64 (0x8000000000000000 : BitVec 64) 0x8000000000000000 0xc000000000000000)
    = (1, 5, 0xffff, 0, 0, 0) := by decide +kernel
-- The low half does not carry into the high half: `0xffff * 0xffff` is `0xfffe0001`, and
-- `.hi` with `c` = 1 is `0xffff`, as above, whatever the low half is.
example : (value .hi false u32 (0x10000 : BitVec 32) 0xffff 0, value .hi false u32 (0x10000 : BitVec 32) 0x10000 0)
    = (0, 1) := by decide +kernel

-- `.wide`: the whole product plus `c`, twice as wide, cut to that width.
example : (value .wide false u16 (0xffff : BitVec 16) 0xffff 0xffffffff,
    value .wide false s16 (0xffff : BitVec 16) 0xffff 0xffffffff,
    value .wide false u32 (0xffffffff : BitVec 32) 0xffffffff 0x1ffffffff,
    value .wide false s32 (0x80000000 : BitVec 32) 0x80000000 0xc000000000000000,
    value .wide false s32 (0xfffffffe : BitVec 32) 3 6)
    = (0xfffe0000, 0, 0, 0, 0) := by decide +kernel

-- `.sat`: the high half and `c` as signed numbers, added, and limited to `-2^31 .. 2^31 - 1`.
-- Above the range: `2^30 + 2^31 - 1`, and `1 + 2^31 - 1`; at its top: `1 + 2^31 - 2`.
example : (value .hi true s32 (0x80000000 : BitVec 32) 0x80000000 0x7fffffff,
    value .hi true s32 (0x10000 : BitVec 32) 0x10000 0x7fffffff,
    value .hi true s32 (0x10000 : BitVec 32) 0x10000 0x7ffffffe)
    = (0x7fffffff, 0x7fffffff, 0x7fffffff) := by decide +kernel
-- Below the range: `-2^30 - 2^31`, and `-1 - 2^31`; at its bottom: `-1 - (2^31 - 1)`.
example : (value .hi true s32 (0x80000000 : BitVec 32) 0x7fffffff 0x80000000,
    value .hi true s32 (0xffffffff : BitVec 32) 1 0x80000000,
    value .hi true s32 (0xffffffff : BitVec 32) 1 0x80000001)
    = (0x80000000, 0x80000000, 0x80000000) := by decide +kernel
-- Within the range the sum is that of `mad.hi.s32`; without `.sat` the sum above the
-- range is cut to 32 bits, which is what the device writes to a component (D2).
example : (value .hi true s32 (0xfffffff9 : BitVec 32) 6 0x7fffffff, value .hi false s32 (0xfffffff9 : BitVec 32) 6 0x7fffffff,
    value .hi false s32 (0x80000000 : BitVec 32) 0x80000000 0x7fffffff)
    = (0x7ffffffe, 0x7ffffffe, 0xbfffffff) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 1.0", "supported on all target architectures": a form names
its type, and nothing else. -/

open PTX.Instructions in
example : (MadInt.features ⟨.wide, false, s32, .bucket, .bucket, .bucket, .bucket⟩,
    MadInt.features ⟨.hi, true, s32, .bucket, .bucket, .bucket, .bucket⟩,
    MadInt.features ⟨.lo, false, u64, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".s32"⟩], [⟨".s32"⟩], [⟨".u64"⟩]) := by decide +kernel

/-- A kernel with one `mad` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg u32 "%x", reg u64 "%y",
        ins "mad" mods (if mods.contains "wide" then [r "%y", r "%x", r "%x", r "%y"]
                        else [r "%x", r "%x", r "%x", r "%x"]), ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lo", "u32"], validOn v a ["hi", "sat", "s32"], validOn v a ["wide", "u32"]))
    = List.replicate 3 (true, true, true) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, -2
2  mov.u32 %c, 7
3  mad.lo.s32 %c, %a, %b, %c        // the example of the section: (-1) * (-2) + 7 = 9
4  mad.hi.u32 %d, %a, %b, 3         // (2^32 - 1) * (2^32 - 2): high half 2^32 - 3, plus 3: 0
5  mov.u64 %e, 0xffffffff00000000
6  mad.wide.u32 %e, %a, %a, %e      // 0xfffffffe00000001 + %e: 0xfffffffd00000001
7  mad.hi.sat.s32 %f, %h, %h, %h    // %h = 0x80000000: 2^30 - 2^31 = -2^30
8  mad.hi.sat.s32 %g, %h, %h, 0x7fffffff  // 2^30 + 2^31 - 1: limited to 2^31 - 1
9  setp.eq.u32 %q, %d, 1             // false
10 @%q mad.lo.u32 %d, %d, %d, %d     // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg u64 "%e", reg s32 "%f",
   reg s32 "%g", reg s32 "%h", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", neg 2],
   ins "mov" ["u32"] [r "%c", n 7],
   ins "mad" ["lo", "s32"] [r "%c", r "%a", r "%b", r "%c"],
   ins "mad" ["hi", "u32"] [r "%d", r "%a", r "%b", n 3],
   ins "mov" ["u64"] [r "%e", n 0xffffffff00000000],
   ins "mad" ["wide", "u32"] [r "%e", r "%a", r "%a", r "%e"],
   ins "mad" ["hi", "sat", "s32"] [r "%f", r "%h", r "%h", r "%h"],
   ins "mad" ["hi", "sat", "s32"] [r "%g", r "%h", r "%h", n 0x7fffffff],
   ins "setp" ["eq", "u32"] [r "%q", r "%d", n 1],
   ins "mad" ["lo", "u32"] [r "%d", r "%d", r "%d", r "%d"] (gd "%q")]

def kernelModule : Module :=
  modOf [kernel (regs ++ [ins "mov" ["s32"] [r "%h", neg 0x80000000]] ++ body ++ [ret])]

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
          (th.readReg ⟨k, ⟨[u32, s32, s32, u32, u64, s32, s32, s32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0xffffffff, some 0xfffffffe, some 9, some 0,
    some 0xfffffffd00000001, some 0xc0000000, some 0x7fffffff, some 0x80000000] := by
  decide +kernel

end PTX.Tests.Instructions.MadInt
