module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `slct` (9.7.7.4)

What the decoder of `PTXLean/Instructions/Slct.lean` says, with one example for each probe
on `slct` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of `.s32` and `.f32` and with each kind of NaN; `slct` beside `setp.ge` and `selp`;
from which version and on which targets the forms are there; and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/SlctVectors.lean`, which
`scripts/probes/slct-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Slct

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Types

`slct.dtype.s32` and `slct{.ftz}.dtype.f32`, with the eleven `.dtype`; the modifiers in
the order of the syntax. -/

-- slct-b16-s32
example : verdict (ins "slct" ["b16", "s32"] [r "%bh", r "%bh", r "%bh", r "%s"])
    = .accepted := by decide +kernel
-- slct-b32-s32
example : verdict (ins "slct" ["b32", "s32"] [r "%br", r "%br", r "%br", r "%s"])
    = .accepted := by decide +kernel
-- slct-b64-s32
example : verdict (ins "slct" ["b64", "s32"] [r "%bd", r "%bd", r "%bd", r "%s"])
    = .accepted := by decide +kernel
-- slct-u16-s32
example : verdict (ins "slct" ["u16", "s32"] [r "%h", r "%h", r "%h", r "%s"])
    = .accepted := by decide +kernel
-- slct-u32-s32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- slct-u64-s32
example : verdict (ins "slct" ["u64", "s32"] [r "%d", r "%d", r "%d", r "%s"])
    = .accepted := by decide +kernel
-- slct-s16-s32
example : verdict (ins "slct" ["s16", "s32"] [r "%sh", r "%sh", r "%sh", r "%s"])
    = .accepted := by decide +kernel
-- slct-s32-s32
example : verdict (ins "slct" ["s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- slct-s64-s32
example : verdict (ins "slct" ["s64", "s32"] [r "%d", r "%d", r "%d", r "%s"])
    = .accepted := by decide +kernel
-- slct-f32-s32
example : verdict (ins "slct" ["f32", "s32"] [r "%f", r "%f", r "%f", r "%s"])
    = .accepted := by decide +kernel
-- slct-f64-s32
example : verdict (ins "slct" ["f64", "s32"] [r "%fd", r "%fd", r "%fd", r "%s"])
    = .accepted := by decide +kernel
-- slct-b16-f32
example : verdict (ins "slct" ["b16", "f32"] [r "%bh", r "%bh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- slct-b32-f32
example : verdict (ins "slct" ["b32", "f32"] [r "%br", r "%br", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- slct-b64-f32
example : verdict (ins "slct" ["b64", "f32"] [r "%bd", r "%bd", r "%bd", r "%f"])
    = .accepted := by decide +kernel
-- slct-u16-f32
example : verdict (ins "slct" ["u16", "f32"] [r "%h", r "%h", r "%h", r "%f"])
    = .accepted := by decide +kernel
-- slct-u32-f32
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r", r "%f"])
    = .accepted := by decide +kernel
-- slct-u64-f32
example : verdict (ins "slct" ["u64", "f32"] [r "%d", r "%d", r "%d", r "%f"])
    = .accepted := by decide +kernel
-- slct-s16-f32
example : verdict (ins "slct" ["s16", "f32"] [r "%sh", r "%sh", r "%sh", r "%f"])
    = .accepted := by decide +kernel
-- slct-s32-f32
example : verdict (ins "slct" ["s32", "f32"] [r "%s", r "%s", r "%s", r "%f"])
    = .accepted := by decide +kernel
-- slct-s64-f32
example : verdict (ins "slct" ["s64", "f32"] [r "%d", r "%d", r "%d", r "%f"])
    = .accepted := by decide +kernel
-- slct-f32-f32
example : verdict (ins "slct" ["f32", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- slct-f64-f32
example : verdict (ins "slct" ["f64", "f32"] [r "%fd", r "%fd", r "%fd", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-b16-f32
example : verdict (ins "slct" ["ftz", "b16", "f32"] [r "%bh", r "%bh", r "%bh", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-b32-f32
example : verdict (ins "slct" ["ftz", "b32", "f32"] [r "%br", r "%br", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-b64-f32
example : verdict (ins "slct" ["ftz", "b64", "f32"] [r "%bd", r "%bd", r "%bd", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-u16-f32
example : verdict (ins "slct" ["ftz", "u16", "f32"] [r "%h", r "%h", r "%h", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-u32-f32
example : verdict (ins "slct" ["ftz", "u32", "f32"] [r "%r", r "%r", r "%r", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-u64-f32
example : verdict (ins "slct" ["ftz", "u64", "f32"] [r "%d", r "%d", r "%d", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-s16-f32
example : verdict (ins "slct" ["ftz", "s16", "f32"] [r "%sh", r "%sh", r "%sh", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-s32-f32
example : verdict (ins "slct" ["ftz", "s32", "f32"] [r "%s", r "%s", r "%s", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-s64-f32
example : verdict (ins "slct" ["ftz", "s64", "f32"] [r "%d", r "%d", r "%d", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-f32-f32
example : verdict (ins "slct" ["ftz", "f32", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- slct-ftz-f64-f32
example : verdict (ins "slct" ["ftz", "f64", "f32"] [r "%fd", r "%fd", r "%fd", r "%f"])
    = .accepted := by decide +kernel
-- slct-example: the example of the section, `slct.u32.s32 x, y, z, val;`
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- slct-example-ftz: the example of the section, `slct.ftz.u64.f32 A, B, C, fval;`
example : verdict (ins "slct" ["ftz", "u64", "f32"] [r "%d", r "%d", r "%d", r "%f"])
    = .accepted := by decide +kernel
-- slct-u8
example : verdict (ins "slct" ["u8", "s32"] [r "%b", r "%b", r "%b", r "%s"])
    = .invalid := by decide +kernel
-- slct-pred
example : verdict (ins "slct" ["pred", "s32"] [r "%p", r "%p", r "%p2", r "%s"])
    = .invalid := by decide +kernel
-- slct-f16
example : verdict (ins "slct" ["f16", "s32"] [r "%fh", r "%fh", r "%fh", r "%s"])
    = .invalid := by decide +kernel
-- slct-f16x2
example : verdict (ins "slct" ["f16x2", "s32"] [r "%hx", r "%hx", r "%hx", r "%s"])
    = .invalid := by decide +kernel
-- slct-b128
example : verdict (ins "slct" ["b128", "s32"] [r "%q", r "%q", r "%q", r "%s"])
    = .invalid := by decide +kernel
-- slct-second-u32
example : verdict (ins "slct" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- slct-second-b32
example : verdict (ins "slct" ["u32", "b32"] [r "%r", r "%r", r "%r2", r "%br"])
    = .invalid := by decide +kernel
-- slct-second-s64
example : verdict (ins "slct" ["u64", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- slct-second-f64
example : verdict (ins "slct" ["u32", "f64"] [r "%r", r "%r", r "%r2", r "%fd"])
    = .invalid := by decide +kernel
-- slct-second-s16
example : verdict (ins "slct" ["u32", "s16"] [r "%r", r "%r", r "%r2", r "%sh"])
    = .invalid := by decide +kernel
-- slct-second-f16
example : verdict (ins "slct" ["u32", "f16"] [r "%r", r "%r", r "%r2", r "%fh"])
    = .invalid := by decide +kernel
-- slct-unsigned-second
example : verdict (ins "slct" ["s32", "u32"] [r "%s", r "%s", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- slct-one-type
example : verdict (ins "slct" ["u32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel
-- slct-no-type
example : verdict (ins "slct" [] [r "%r", r "%r", r "%r2", r "%s"]) = .invalid := by decide +kernel
-- slct-three-types
example : verdict (ins "slct" ["u32", "s32", "s32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel
-- slct-types-swapped
example : verdict (ins "slct" ["s32", "u32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel
-- slct-ftz-s32
example : verdict (ins "slct" ["ftz", "u32", "s32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel
-- slct-ftz-twice
example : verdict (ins "slct" ["ftz", "ftz", "u32", "f32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- slct-ftz-only
example : verdict (ins "slct" ["ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- slct-sat
example : verdict (ins "slct" ["sat", "u32", "s32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel
-- slct-rn
example : verdict (ins "slct" ["rn", "u32", "f32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- slct-ftz-middle: STRICTER: the syntax is `slct{.ftz}.dtype.f32`, .ftz first
example : verdict (ins "slct" ["u32", "ftz", "f32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- slct-ftz-last: STRICTER: the same, .ftz last
example : verdict (ins "slct" ["u32", "f32", "ftz"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- slct-ftz-middle-s32
example : verdict (ins "slct" ["u32", "ftz", "s32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel

/-! ### The destination and the sources `a` and `b`

"Operands d, a, and b are treated as a bitsize type of the same width as the first
instruction type": `ptxas` takes the registers of a type compatible with `.dtype` (5.2.1),
which is narrower than every register of the width, and the decoder follows it. -/

-- slct-mixed-registers
example : verdict (ins "slct" ["u32", "s32"] [r "%s", r "%r", r "%br", r "%s"])
    = .accepted := by decide +kernel
-- slct-bit-float-registers
example : verdict (ins "slct" ["b32", "s32"] [r "%f", r "%br", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- slct-float-bit-registers
example : verdict (ins "slct" ["f32", "f32"] [r "%br", r "%f", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- slct-double-bit-registers
example : verdict (ins "slct" ["f64", "s32"] [r "%bd", r "%fd", r "%bd", r "%s"])
    = .accepted := by decide +kernel
-- slct-half-registers
example : verdict (ins "slct" ["b16", "f32"] [r "%fh", r "%sh", r "%h", r "%f"])
    = .accepted := by decide +kernel
-- slct-signed-unsigned-16
example : verdict (ins "slct" ["u16", "s32"] [r "%h", r "%sh", r "%h", r "%s"])
    = .accepted := by decide +kernel
-- slct-half-pair-register
example : verdict (ins "slct" ["b32", "s32"] [r "%hx", r "%br", r "%hx", r "%s"])
    = .accepted := by decide +kernel
-- slct-float-unsigned: ptxas narrower than "treated as a bitsize type"
example : verdict (ins "slct" ["f32", "s32"] [r "%f", r "%r", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- slct-unsigned-float: the same
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%f", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-unsigned-float-destination: the same
example : verdict (ins "slct" ["u32", "s32"] [r "%f", r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-float-signed-destination: the same
example : verdict (ins "slct" ["f32", "f32"] [r "%s", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- slct-half-unsigned: the same
example : verdict (ins "slct" ["u16", "s32"] [r "%h", r "%fh", r "%h", r "%s"])
    = .invalid := by decide +kernel
-- slct-double-unsigned: the same
example : verdict (ins "slct" ["u64", "s32"] [r "%d", r "%fd", r "%d", r "%s"])
    = .invalid := by decide +kernel
-- slct-f32-half-pair-source
example : verdict (ins "slct" ["f32", "s32"] [r "%f", r "%hx", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- slct-unsigned-half-pair: "treated as a bitsize type of the same width": an `.f16x2` register with `.u32` and `.s32`, which ptxas takes
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%hx", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- slct-signed-half-pair-destination
example : verdict (ins "slct" ["s32", "f32"] [r "%hx", r "%s", r "%s", r "%f"])
    = .accepted := by decide +kernel
-- slct-signed-half-pair-b
example : verdict (ins "slct" ["s32", "s32"] [r "%s", r "%s", r "%hx", r "%s"])
    = .accepted := by decide +kernel
-- slct-double-signed: ptxas is narrower than "treated as a bitsize type": it refuses these registers of the width
example : verdict (ins "slct" ["s64", "s32"] [r "%d", r "%fd", r "%d", r "%s"])
    = .invalid := by decide +kernel
-- slct-half-signed
example : verdict (ins "slct" ["s16", "s32"] [r "%sh", r "%fh", r "%sh", r "%s"])
    = .invalid := by decide +kernel
-- slct-float-signed-b
example : verdict (ins "slct" ["s32", "f32"] [r "%s", r "%s", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- slct-signed-float-destination
example : verdict (ins "slct" ["f32", "s32"] [r "%s", r "%f", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- slct-half-pair-f32-destination
example : verdict (ins "slct" ["f32", "f32"] [r "%hx", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- slct-wider-destination
example : verdict (ins "slct" ["u32", "s32"] [r "%d", r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-narrower-destination
example : verdict (ins "slct" ["u16", "s32"] [r "%r", r "%h", r "%h", r "%s"])
    = .invalid := by decide +kernel
-- slct-wider-source
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%d", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-narrower-source
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%h", r "%f"])
    = .invalid := by decide +kernel
-- slct-component-source
example : verdict (ins "slct" ["u32", "s32"] [r "%r", sel "%v" 0, sel "%w" 1, r "%s"])
    = .accepted := by decide +kernel
-- slct-component-destination
example : verdict (ins "slct" ["u32", "s32"] [sel "%v" 1, r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- slct-component-float
example : verdict (ins "slct" ["f32", "f32"] [sel "%vf" 0, sel "%vf" 1, r "%f", sel "%vf" 2])
    = .accepted := by decide +kernel
-- slct-component-bits
example : verdict (ins "slct" ["b64", "s32"] [sel "%vd" 0, sel "%vd" 1, r "%bd", r "%s"])
    = .accepted := by decide +kernel
-- slct-predicate-source
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%p", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-predicate-destination
example : verdict (ins "slct" ["u32", "s32"] [r "%p", r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-vector-register
example : verdict (ins "slct" ["u32", "s32"] [r "%w", r "%w", r "%w", r "%s"])
    = .invalid := by decide +kernel
-- slct-special-register
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%laneid", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-bucket
example : verdict (ins "slct" ["u32", "s32"] [.atom .bucket, r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-constant-destination
example : verdict (ins "slct" ["u32", "s32"] [n 0, r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel

/-! ### Constants as `a` and `b`

An integer constant goes with the integer and bit-size types, and is cut to the type; a
floating-point one with `.f32` and `.f64`, and as its bits with the bit-size type of its
size. -/

-- slct-constants
example : verdict (ins "slct" ["u32", "s32"] [r "%r", n 1, n 0, r "%s"])
    = .accepted := by decide +kernel
-- slct-negative-constant
example : verdict (ins "slct" ["s32", "f32"] [r "%s", neg 1, r "%s", r "%f"])
    = .accepted := by decide +kernel
-- slct-constant-too-big
example : verdict (ins "slct" ["b16", "s32"] [r "%bh", n 70000, r "%bh", r "%s"])
    = .accepted := by decide +kernel
-- slct-constant-wide
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", n 0x100000005, r "%f"])
    = .accepted := by decide +kernel
-- slct-constant-warp-size
example : verdict (ins "slct" ["u32", "s32"] [r "%r", .const .warpSize, r "%r", r "%s"])
    = .accepted := by decide +kernel
-- slct-single-constant
example : verdict (ins "slct" ["f32", "s32"] [r "%f", .const (.f32Bits 0x3F800000), r "%f", r "%s"])
    = .accepted := by decide +kernel
-- slct-single-constant-b32
example : verdict (ins "slct" ["b32", "f32"] [r "%br", r "%br", .const (.f32Bits 0x7FC00001), r "%f"])
    = .accepted := by decide +kernel
-- slct-double-constant
example : verdict (ins "slct" ["f64", "s32"] [r "%fd", .const (.f64Bits 0x3FF0000000000000), r "%fd", r "%s"])
    = .accepted := by decide +kernel
-- slct-decimal-constant-f32
example : verdict (ins "slct" ["ftz", "f32", "f32"] [r "%f", dec 0.1, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- slct-decimal-constant-b64
example : verdict (ins "slct" ["b64", "s32"] [r "%bd", dec 1.5, r "%bd", r "%s"])
    = .accepted := by decide +kernel
-- slct-integer-constant-f32
example : verdict (ins "slct" ["f32", "s32"] [r "%f", n 1, r "%f", r "%s"])
    = .invalid := by decide +kernel
-- slct-integer-constant-f64
example : verdict (ins "slct" ["f64", "f32"] [r "%fd", r "%fd", n 0, r "%f"])
    = .invalid := by decide +kernel
-- slct-single-constant-u32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-decimal-constant-b32
example : verdict (ins "slct" ["b32", "s32"] [r "%br", dec 1.5, r "%br", r "%s"])
    = .invalid := by decide +kernel
-- slct-single-constant-f64: STRICTER: a single-precision constant where a double is expected; ptxas accepts it, and what it makes of it was not looked at
example : verdict (ins "slct" ["f64", "s32"] [r "%fd", .const (.f32Bits 0x3F800000), r "%fd", r "%s"])
    = .invalid := by decide +kernel

/-! ### `c`

"operand c must match the second instruction type (.s32 or .f32)": a register of a type
compatible with it, a component of one, or a constant that has a value of the type. -/

-- slct-c-u32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- slct-c-b32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- slct-c-b32-f32
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- slct-c-component
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", sel "%vb" 1])
    = .accepted := by decide +kernel
-- slct-c-float-s32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- slct-c-signed-f32
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", r "%s"])
    = .invalid := by decide +kernel
-- slct-c-unsigned-f32
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- slct-c-u16
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%h"])
    = .invalid := by decide +kernel
-- slct-c-s16
example : verdict (ins "slct" ["s16", "s32"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- slct-c-u64
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- slct-c-f64
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", r "%fd"])
    = .invalid := by decide +kernel
-- slct-c-pred
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- slct-c-not-pred
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- slct-c-constant
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", neg 5])
    = .accepted := by decide +kernel
-- slct-c-zero
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", n 0])
    = .accepted := by decide +kernel
-- slct-c-wide
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", n 0x100000000])
    = .accepted := by decide +kernel
-- slct-c-warp-size
example : verdict (ins "slct" ["f32", "s32"] [r "%f", r "%f", r "%f", .const .warpSize])
    = .accepted := by decide +kernel
-- slct-c-single
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x80000001)])
    = .accepted := by decide +kernel
-- slct-c-double
example : verdict (ins "slct" ["ftz", "u32", "f32"] [r "%r", r "%r", r "%r2", .const (.f64Bits 0xB6A0000000000000)])
    = .accepted := by decide +kernel
-- slct-c-decimal
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", dec 1.5])
    = .accepted := by decide +kernel
-- slct-c-negative-decimal
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", .const (.un .neg (.float 2.5))])
    = .accepted := by decide +kernel
-- slct-c-single-s32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- slct-c-decimal-s32
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", dec 1.0])
    = .invalid := by decide +kernel
-- slct-c-integer-f32
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", n 1])
    = .invalid := by decide +kernel
-- slct-c-special-register
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- slct-c-bucket
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", .atom .bucket])
    = .invalid := by decide +kernel
-- slct-c-variable
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- slct-c-variable-offset: STRICTER: the address of a variable with an offset as `c`, which ptxas takes with `slct` and not with `selp` (6.4.1, 9.7.10.3)
example : verdict (ins "slct" ["u64", "s32"] [r "%d", r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- slct-c-function: STRICTER: the address of a function as `c` (9.7.10.3)
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", r "%r2", r "inc"])
    = .invalid := by decide +kernel
-- slct-c-kernel: STRICTER: the address of the entry function as `c` (9.7.10.3)
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "k"])
    = .invalid := by decide +kernel
-- slct-c-address
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", .brackets [.atom (.ident "%r")]])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- slct-three-operands
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-five-operands
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- slct-pair-destination
example : verdict (ins "slct" ["u32", "s32"] [.alt (.ident "%r") (.ident "%p"), r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-address-operand
example : verdict (ins "slct" ["u32", "s32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-vector-operand
example : verdict (ins "slct" ["u32", "s32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r", r "%s"])
    = .invalid := by decide +kernel
-- slct-variable
example : verdict (ins "slct" ["u64", "s32"] [r "%d", r "g", r "%d", r "%s"])
    = .invalid := by decide +kernel
-- slct-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "slct" ["u64", "s32"] [r "%d", .atom (.sum "g" (.int 4)), r "%d", r "%s"])
    = .invalid := by decide +kernel
-- slct-variable-offset-b: STRICTER: the same as `b`, with `.u32`
example : verdict (ins "slct" ["u32", "f32"] [r "%r", r "%r", .atom (.sum "g" (.int 4)), r "%f"])
    = .invalid := by decide +kernel
-- slct-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "slct" ["u64", "s32"] [r "%d", r "inc", r "%d", r "%s"])
    = .invalid := by decide +kernel
-- slct-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "slct" ["u64", "f32"] [r "%d", r "%d", r "k", r "%f"])
    = .invalid := by decide +kernel
-- slct-kernel-b32: STRICTER: the same with `.b32`
example : verdict (ins "slct" ["b32", "s32"] [r "%br", r "k", r "%br", r "%s"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register

Under a guard every form is defined but a component as destination (D1): the device
keeps the destination where the guard does not hold also with `.f32` as `.dtype` and with
the 16-bit types, where `set` does not (D27). -/

-- slct-guard
example : verdict (ins "slct" ["u32", "s32"] [r "%r", r "%r", r "%r2", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- slct-guard-negated
example : verdict (ins "slct" ["ftz", "f64", "f32"] [r "%fd", r "%fd", r "%fd", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel
-- slct-guard-f32
example : verdict (ins "slct" ["f32", "f32"] [r "%f", r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- slct-guard-16
example : verdict (ins "slct" ["s16", "s32"] [r "%sh", r "%sh", r "%sh", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- slct-guard-ftz-16
example : verdict (ins "slct" ["ftz", "b16", "f32"] [r "%bh", r "%bh", r "%bh", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- slct-guard-component-source
example : verdict (ins "slct" ["u32", "s32"] [r "%r", sel "%v" 0, r "%r", sel "%vb" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- slct-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/slct.py`).
example : verdict (ins "slct" ["u32", "s32"] [sel "%v" 1, r "%r", r "%r", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- slct-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "slct" ["u32", "f32"] [sel "%v" 0, r "%r", r "%r", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- slct-guard-64-component: DEVICE: D1
example : verdict (ins "slct" ["f64", "s32"] [sel "%vd" 1, r "%fd", r "%fd", r "%s"] (gd "%p" true))
    = .undefined := by decide +kernel
-- slct-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "slct" ["u32", "s32"] [sel "%v" 1, r "%f", r "%r", r "%s"] (gd "%p"))
    = .invalid := by decide +kernel
-- slct-guard-c-not-ptx: and `c` too
example : verdict (ins "slct" ["u32", "s32"] [sel "%v" 1, r "%r", r "%r", r "%f"] (gd "%p"))
    = .invalid := by decide +kernel

-- A guarded write to any component is refused, with each `.dtype` and second type, and
-- without a guard a component is a destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "slct" ["u32", "s32"] [sel "%v" i, r "%r", r "%r", r "%s"] (gd "%p")),
       verdict (ins "slct" ["ftz", "u32", "f32"] [sel "%v" i, r "%r", r "%r", r "%f"] (gd "%p" true)),
       verdict (ins "slct" ["u32", "s32"] [sel "%v" i, r "%r", r "%r", r "%s"])))
    = List.replicate 4 (.undefined, .undefined, .accepted) := by decide +kernel
example : (verdict (ins "slct" ["b16", "f32"] [sel "%vh" 1, r "%bh", n 3, r "%f"] (gd "%p")),
    verdict (ins "slct" ["f32", "s32"] [sel "%vf" 2, r "%f", r "%f", n 0] (gd "%p")),
    verdict (ins "slct" ["b16", "f32"] [sel "%vh" 1, r "%bh", n 3, r "%f"]),
    verdict (ins "slct" ["f64", "f32"] [sel "%vd" 0, sel "%vd" 1, r "%fd", r "%f"]))
    = (.undefined, .undefined, .accepted, .accepted) := by decide +kernel
-- Every other form is defined under a guard: each `.dtype` with each kind of second type.
example : ([(b16, "%bh"), (b32, "%br"), (b64, "%bd"), (u16, "%h"), (u32, "%r"), (u64, "%d"),
      (s16, "%sh"), (s32, "%s"), (s64, "%d"), (f32, "%f"), (f64, "%fd")].all fun (t, x) =>
      let tn := t.name?.getD ""
      verdict (ins "slct" [tn, "s32"] [r x, r x, r x, r "%s"] (gd "%p")) == .accepted &&
      verdict (ins "slct" [tn, "f32"] [r x, r x, r x, r "%f"] (gd "%p" true)) == .accepted &&
      verdict (ins "slct" ["ftz", tn, "f32"] [r x, r x, r x, r "%f"] (gd "%p")) == .accepted)
    = true := by decide +kernel

/-! ### What the forms compute

"If c >= 0, a is stored in d, otherwise b is stored in d", and "The selected input is
copied to the output without modification": the bits of the source chosen, whatever
`.dtype` is. -/

section Values
open PTX.Instructions.Slct

-- `.s32`: the sign of the signed value.
example : ([0, 1, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff].map fun c =>
      value false b16 s32 (0xf00d : BitVec 16) 0x1234 (BitVec.ofNat 32 c))
    = [0xf00d, 0xf00d, 0xf00d, 0x1234, 0x1234, 0x1234, 0x1234] := by decide +kernel
-- `.f32` without `.ftz`: both zeros select `a`; a negative subnormal number, a negative
-- number and minus infinity `b`; every NaN, quiet or signalling, of either sign, `b`.
example : ([0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000,
      0x80800000, 0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
      0x7fc00000, 0xffc00000, 0x7fc00001, 0xffffffff, 0x7f800001, 0x7fbfffff, 0xff800001,
      0xffbfffff].map fun c => value false u32 f32 (7 : BitVec 32) 9 (BitVec.ofNat 32 c))
    = [7, 7, 7, 9, 7, 9, 7, 9, 7, 9, 7, 9, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9] := by decide +kernel
-- With `.ftz` a subnormal number is a zero of its sign, and selects `a`; the rest as without.
example : ([0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000,
      0x80800000, 0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
      0x7fc00000, 0xffc00000, 0x7fc00001, 0xffffffff, 0x7f800001, 0x7fbfffff, 0xff800001,
      0xffbfffff].map fun c => value true u32 f32 (7 : BitVec 32) 9 (BitVec.ofNat 32 c))
    = [7, 7, 7, 7, 7, 7, 7, 9, 7, 9, 7, 9, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9] := by decide +kernel
-- `.ftz` changes nothing with `.s32` (the decoder refuses it there).
example : value true s32 s32 (1 : BitVec 32) 2 0x80000000 = 2 := by decide +kernel
-- A NaN with a payload, a negative zero and a subnormal number are moved bit for bit, with
-- `.f32` and `.f64` as `.dtype`.
example : (value false f32 s32 (0x7f800001 : BitVec 32) 0x80000000 0,
    value false f32 s32 (0x7f800001 : BitVec 32) 0x80000000 0xffffffff,
    value true f64 f32 (0xfff8000000000001 : BitVec 64) 0x000fffffffffffff 0x80000001,
    value false f64 f32 (0xfff8000000000001 : BitVec 64) 0x000fffffffffffff 0x80000001)
    = (0x7f800001, 0x80000000, 0xfff8000000000001, 0x000fffffffffffff) := by decide +kernel
-- For every value of 8 bits as `a` and `b`, with `c` not negative and negative.
example : ((List.range 256).all fun a => (List.range 256).all fun b =>
      (value false b16 s32 (BitVec.ofNat 16 (a * 257)) (BitVec.ofNat 16 b) 5).toNat == a * 257 &&
      (value false b16 s32 (BitVec.ofNat 16 (a * 257)) (BitVec.ofNat 16 b) 0xfffffffb).toNat == b)
    = true := by decide +kernel

end Values

/-! ### `slct`, `setp.ge` and `selp`

`slct{.ftz}.dtype.ct d, a, b, c` gives what `setp.ge{.ftz}.ct p, c, 0; selp.dtype d, a, b,
p` gives (`Slct.value_eq_selp`, proved); with `.s32`, `c >= 0` is the comparison of the
signed value (`Slct.nonneg_s32`). Here the theorem used for one form, and the two programs
side by side on a kernel below. -/

open PTX.Instructions in
example (x y : BitVec 32) (v : BitVec 32) :
    Slct.value false u32 s32 x y v = Selp.value u32 pred x y (BitVec.ofBool (decide (0 ≤ v.toInt))) := by
  rw [← Slct.nonneg_s32]
  exact Slct.value_eq_selp ⟨false, u32, ⟨u32, s32, .bucket, .bucket, .bucket, .bucket⟩⟩ x y v

/-! ### Availability

"Introduced in PTX ISA version 1.0"; "`slct.f64` requires `sm_13` or higher", which is the
feature of the type `.f64`: a form names its `.dtype` and nothing else. Here with the
feature table of the instruction set (`PTXLean/Instructions/Features.lean`). -/

/-- A kernel with one `slct` of this `.dtype` and second type is valid for the version and
the target. -/
def validOn (version : Version) (arch : Arch) (t ct : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg t "%x", reg ct "%c",
        ins "slct" [t.name?.getD "", ct.name?.getD ""] [r "%x", r "%x", r "%x", r "%c"], ret]] version
      with target := { arch } }).toOption.isSome

open PTX.Instructions in
example : ([(b16, s32), (u32, f32), (s64, s32), (f32, f32), (f64, s32)].map fun (t, ct) =>
      Slct.features ⟨false, t, ⟨Slct.bitType t, ct, .bucket, .bucket, .bucket, .bucket⟩⟩)
    = [[⟨".b16"⟩], [⟨".u32"⟩], [⟨".s64"⟩], [⟨".f32"⟩], [⟨".f64"⟩]] := by decide +kernel
example : (PTX.Instructions.Slct.types.all fun t => [s32, f32].all fun ct =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t ct && validOn ⟨7, 0⟩ ⟨80, .base⟩ t ct &&
      validOn ⟨8, 3⟩ ⟨90, .a⟩ t ct && validOn ⟨9, 2⟩ ⟨120, .base⟩ t ct &&
      validOn ⟨9, 5⟩ ⟨121, .a⟩ t ct)
    = true := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread, and beside two of them the
same choice made by `setp.ge` and `selp`:

```
0  mov.s32 %c, -1
1  mov.f32 %f, 0f80000001                     // the negative subnormal number nearest 0
2  slct.u32.s32 %x, 7, 9, %c                  // 9
3  slct.u32.f32 %y, 7, 9, %f                  // 9: less than zero
4  slct.ftz.u32.f32 %z, 7, 9, %f              // 7: flushed to -0
5  slct.f32.s32 %g, 0f7FC00001, 0f3F800000, 0 // the NaN, with its payload
6  slct.u64.f32 %d, 1, 2, 0f7FC00000          // 2: a NaN selects b
7  slct.b16.f32 %h, 70000, -1, 0f80000000     // -0 selects a: 70000 cut to 16 bits
8  setp.ge.s32 %p, %c, 0                      // false
9  selp.u32 %w, 7, 9, %p                      // 9, as at 2
10 setp.ge.ftz.f32 %q, %f, 0f00000000         // true
11 selp.u32 %v, 7, 9, %q                      // 7, as at 4
12 @%p slct.u32.s32 %x, 1, 1, 0               // not executed
13 @!%p slct.s32.s32 %c, %c, 5, %c            // executed: 5
14 slct.ftz.f32.f32 %e, 0.1, 0f00000000, %f   // 0.1 rounded to single precision
``` -/

def regs : List (String × DataType) :=
  [("%c", s32), ("%f", f32), ("%x", u32), ("%y", u32), ("%z", u32), ("%g", f32), ("%d", u64),
   ("%h", b16), ("%p", pred), ("%w", u32), ("%q", pred), ("%v", u32), ("%e", f32)]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%c", neg 1],
   ins "mov" ["f32"] [r "%f", .const (.f32Bits 0x80000001)],
   ins "slct" ["u32", "s32"] [r "%x", n 7, n 9, r "%c"],
   ins "slct" ["u32", "f32"] [r "%y", n 7, n 9, r "%f"],
   ins "slct" ["ftz", "u32", "f32"] [r "%z", n 7, n 9, r "%f"],
   ins "slct" ["f32", "s32"] [r "%g", .const (.f32Bits 0x7FC00001), .const (.f32Bits 0x3F800000), n 0],
   ins "slct" ["u64", "f32"] [r "%d", n 1, n 2, .const (.f32Bits 0x7FC00000)],
   ins "slct" ["b16", "f32"] [r "%h", n 70000, neg 1, .const (.f32Bits 0x80000000)],
   ins "setp" ["ge", "s32"] [r "%p", r "%c", n 0],
   ins "selp" ["u32"] [r "%w", n 7, n 9, r "%p"],
   ins "setp" ["ge", "ftz", "f32"] [r "%q", r "%f", .const (.f32Bits 0)],
   ins "selp" ["u32"] [r "%v", n 7, n 9, r "%q"],
   ins "slct" ["u32", "s32"] [r "%x", n 1, n 1, n 0] (gd "%p"),
   ins "slct" ["s32", "s32"] [r "%c", r "%c", n 5, r "%c"] (gd "%p" true),
   ins "slct" ["ftz", "f32", "f32"] [r "%e", dec 0.1, .const (.f32Bits 0), r "%f"]]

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

example : results = some [some 5, some 0x80000001, some 9, some 9, some 7, some 0x7fc00001,
    some 2, some 0x1170, some 0, some 9, some 1, some 7, some 0x3dcccccd] := by
  decide +kernel

end PTX.Tests.Instructions.Slct
