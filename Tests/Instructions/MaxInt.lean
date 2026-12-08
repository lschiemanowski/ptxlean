module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `max` (9.7.1.14)

What the decoder of `PTXLean/Instructions/MaxInt.lean` says, with one example for each probe
on integer `max` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `max` is integer `max`; what
the forms compute; when they are there; and a kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/MaxIntVectors.lean`, which `scripts/probes/max-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MaxInt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### What `ptxas` says, and the decoder

`.type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }`, and `{.relu}` with
`.type2 = { .s16x2, .s32, .s8x4 }`; for the packed types "operands d, a and b have type
.b32". The packed types of four quarter words are probed with the target `sm_120f`; the
decoder does not look at the target, the feature table does (below). -/

-- maxint-u16
example : verdict (ins "max" ["u16"] [r "%h", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- maxint-u32: the example of the section, `max.u32 d,a,b;`
example : verdict (ins "max" ["u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- maxint-u64
example : verdict (ins "max" ["u64"] [r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- maxint-s16
example : verdict (ins "max" ["s16"] [r "%sh", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- maxint-s32
example : verdict (ins "max" ["s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- maxint-s32-zero: the example of the section, `max.s32 q,q,0;`: a constant
example : verdict (ins "max" ["s32"] [r "%s", r "%s", n 0])
    = .accepted := by decide +kernel
-- maxint-s64
example : verdict (ins "max" ["s64"] [r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- maxint-u16x2
example : verdict (ins "max" ["u16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-s16x2
example : verdict (ins "max" ["s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-relu-s16x2: the example of the section, `max.relu.s16x2 t,t,u;`
example : verdict (ins "max" ["relu", "s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-relu-s32
example : verdict (ins "max" ["relu", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- maxint-s16x2-relu: STRICTER: `.relu` after the type. The syntax of 9.7.1.14 has `max{.relu}.type2` and its example `max.relu.s16x2 t,t,u;`, `.relu` before the type and nowhere after it
example : verdict (ins "max" ["s16x2", "relu"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-s32-relu: STRICTER
example : verdict (ins "max" ["s32", "relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-u8x4: the packed types of four quarter words: PTX 9.2, on sm_120f and higher in its family; the example of the section, `max.u8x4 p, q, r;`
example : verdict (ins "max" ["u8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-s8x4
example : verdict (ins "max" ["s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-relu-s8x4
example : verdict (ins "max" ["relu", "s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-s8x4-relu: STRICTER: `.relu` after the type
example : verdict (ins "max" ["s8x4", "relu"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-u8x4-base-target: TARGET: the decoder accepts them, and the feature table decides
example : verdict (ins "max" ["u8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-relu-s8x4-base-target: TARGET
example : verdict (ins "max" ["relu", "s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- maxint-relu-u16: `.relu` goes with `.type2` only
example : verdict (ins "max" ["relu", "u16"] [r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- maxint-relu-u32
example : verdict (ins "max" ["relu", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-relu-u64
example : verdict (ins "max" ["relu", "u64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- maxint-relu-s16
example : verdict (ins "max" ["relu", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- maxint-relu-s64
example : verdict (ins "max" ["relu", "s64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- maxint-relu-u16x2
example : verdict (ins "max" ["relu", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-u16x2-relu
example : verdict (ins "max" ["u16x2", "relu"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-relu-u8x4
example : verdict (ins "max" ["relu", "u8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-u32-relu
example : verdict (ins "max" ["u32", "relu"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-relu-twice: STRICTER: the syntax has `.relu` once, before the type
example : verdict (ins "max" ["relu", "relu", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-relu-around: STRICTER
example : verdict (ins "max" ["relu", "s32", "relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-relu-twice-after: STRICTER
example : verdict (ins "max" ["s32", "relu", "relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-relu-only
example : verdict (ins "max" ["relu"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-pred-modifier: STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but `.relu`
example : verdict (ins "max" ["pred", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-pred-after: STRICTER
example : verdict (ins "max" ["s32", "pred"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-no-type
example : verdict (ins "max" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-b16
example : verdict (ins "max" ["b16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- maxint-b32
example : verdict (ins "max" ["b32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-b64
example : verdict (ins "max" ["b64"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- maxint-u8
example : verdict (ins "max" ["u8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- maxint-s8
example : verdict (ins "max" ["s8"] [r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- maxint-pred
example : verdict (ins "max" ["pred"] [r "%p", r "%p", r "%p2"])
    = .invalid := by decide +kernel
-- maxint-u128
example : verdict (ins "max" ["u128"] [r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- maxint-b16x2
example : verdict (ins "max" ["b16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-two-types
example : verdict (ins "max" ["u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-type-twice
example : verdict (ins "max" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-sat
example : verdict (ins "max" ["sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-ftz
example : verdict (ins "max" ["ftz", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-rounded
example : verdict (ins "max" ["rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-cc
example : verdict (ins "max" ["cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-nan
example : verdict (ins "max" ["NaN", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-xorsign
example : verdict (ins "max" ["xorsign", "abs", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-float-and-integer
example : verdict (ins "max" ["u32", "f32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-integer-and-half
example : verdict (ins "max" ["f16", "s16"] [r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- maxint-bits-registers: the operands: a register of an integer or bit-size type of the size (5.2.1)
example : verdict (ins "max" ["u32"] [r "%br", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- maxint-signed-unsigned
example : verdict (ins "max" ["s32"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- maxint-unsigned-signed-16
example : verdict (ins "max" ["u16"] [r "%sh", r "%bh", r "%h"])
    = .accepted := by decide +kernel
-- maxint-relu-unsigned-registers
example : verdict (ins "max" ["relu", "s32"] [r "%r", r "%br", r "%r2"])
    = .accepted := by decide +kernel
-- maxint-narrow-source
example : verdict (ins "max" ["u32"] [r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- maxint-wide-source
example : verdict (ins "max" ["u32"] [r "%r", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- maxint-wide-destination
example : verdict (ins "max" ["u32"] [r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- maxint-byte-register
example : verdict (ins "max" ["u16"] [r "%h", r "%b", r "%h"])
    = .invalid := by decide +kernel
-- maxint-predicate-source
example : verdict (ins "max" ["u32"] [r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- maxint-float-register
example : verdict (ins "max" ["s32"] [r "%s", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- maxint-float-destination
example : verdict (ins "max" ["u32"] [r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- maxint-double-register
example : verdict (ins "max" ["s64"] [r "%d", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- maxint-half-register
example : verdict (ins "max" ["u16"] [r "%h", r "%fh", r "%h"])
    = .invalid := by decide +kernel
-- maxint-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "max" ["u32"] [r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- maxint-half-pair-destination: STRICTER
example : verdict (ins "max" ["s32"] [r "%hx", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-constants
example : verdict (ins "max" ["u32"] [r "%r", n 3, n 5])
    = .accepted := by decide +kernel
-- maxint-constant-first
example : verdict (ins "max" ["s64"] [r "%d", neg 7, r "%d"])
    = .accepted := by decide +kernel
-- maxint-negative-constant
example : verdict (ins "max" ["u32"] [r "%r", r "%r", neg 1])
    = .accepted := by decide +kernel
-- maxint-constant-too-big
example : verdict (ins "max" ["u16"] [r "%h", r "%h", n 70000])
    = .accepted := by decide +kernel
-- maxint-relu-constant
example : verdict (ins "max" ["relu", "s32"] [r "%s", r "%s", neg 5])
    = .accepted := by decide +kernel
-- maxint-warp-size
example : verdict (ins "max" ["u32"] [r "%r", .const .warpSize, r "%r"])
    = .accepted := by decide +kernel
-- maxint-float-constant
example : verdict (ins "max" ["u32"] [r "%r", r "%r", dec 1.0])
    = .invalid := by decide +kernel
-- maxint-single-constant
example : verdict (ins "max" ["s32"] [r "%s", r "%s", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- maxint-double-constant
example : verdict (ins "max" ["u64"] [r "%d", .const (.f64Bits 0x3FF0000000000000), r "%d"])
    = .invalid := by decide +kernel
-- maxint-component-source
example : verdict (ins "max" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- maxint-component-destination
example : verdict (ins "max" ["s32"] [sel "%v" 3, r "%s", r "%s"])
    = .accepted := by decide +kernel
-- maxint-16-component
example : verdict (ins "max" ["u16"] [sel "%vh" 1, sel "%vh" 0, n 7])
    = .accepted := by decide +kernel
-- maxint-64-component
example : verdict (ins "max" ["s64"] [sel "%vd" 0, sel "%vd" 1, r "%d"])
    = .accepted := by decide +kernel
-- maxint-bucket
example : verdict (ins "max" ["u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- maxint-special-register
example : verdict (ins "max" ["u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- maxint-not-predicate
example : verdict (ins "max" ["u32"] [r "%r", .atom (.not "%p"), r "%r"])
    = .invalid := by decide +kernel
-- maxint-two-operands
example : verdict (ins "max" ["u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- maxint-four-operands
example : verdict (ins "max" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- maxint-address-operand
example : verdict (ins "max" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- maxint-vector-operand
example : verdict (ins "max" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- maxint-vector-register
example : verdict (ins "max" ["u32"] [r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- maxint-variable
example : verdict (ins "max" ["u64"] [r "%d", r "%d", r "g"])
    = .invalid := by decide +kernel
-- maxint-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "max" ["u64"] [r "%d", r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- maxint-variable-offset-32: STRICTER
example : verdict (ins "max" ["u32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- maxint-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "max" ["u64"] [r "%d", r "inc", r "%d"])
    = .invalid := by decide +kernel
-- maxint-kernel: STRICTER
example : verdict (ins "max" ["u32"] [r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel
-- maxint-packed-u32-register: the packed types: "operands d, a and b have type .b32", registers
example : verdict (ins "max" ["u16x2"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- maxint-packed-s32-register
example : verdict (ins "max" ["s16x2"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- maxint-packed-u32-destination
example : verdict (ins "max" ["u16x2"] [r "%r", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-u32-source
example : verdict (ins "max" ["relu", "s16x2"] [r "%br", r "%br", r "%s"])
    = .invalid := by decide +kernel
-- maxint-packed-float-register
example : verdict (ins "max" ["u16x2"] [r "%br", r "%f", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-narrow
example : verdict (ins "max" ["s16x2"] [r "%br", r "%bh", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-wide
example : verdict (ins "max" ["u16x2"] [r "%br", r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-constant: a packed type takes no constant
example : verdict (ins "max" ["u16x2"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- maxint-packed-two-constants
example : verdict (ins "max" ["s16x2"] [r "%br", n 1, n 2])
    = .invalid := by decide +kernel
-- maxint-packed-relu-constant
example : verdict (ins "max" ["relu", "s16x2"] [r "%br", neg 1, r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-warp-size
example : verdict (ins "max" ["s16x2"] [r "%br", r "%br", .const .warpSize])
    = .invalid := by decide +kernel
-- maxint-packed-8-constant
example : verdict (ins "max" ["u8x4"] [r "%br", r "%br", n 1])
    = .invalid := by decide +kernel
-- maxint-packed-component
example : verdict (ins "max" ["s16x2"] [sel "%vb" 0, sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- maxint-packed-integer-component
example : verdict (ins "max" ["u16x2"] [r "%br", sel "%v" 0, r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-bucket
example : verdict (ins "max" ["u16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-special-register
example : verdict (ins "max" ["u16x2"] [r "%br", r "%laneid", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-half-pair: STRICTER: `.f16x2` registers where the spec has `.b32`
example : verdict (ins "max" ["u16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- maxint-packed-half-pair-source: STRICTER
example : verdict (ins "max" ["relu", "s16x2"] [r "%br", r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- maxint-packed-8-half-pair: STRICTER
example : verdict (ins "max" ["s8x4"] [r "%br", r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- maxint-guard
example : verdict (ins "max" ["u32"] [r "%r", r "%r", n 3] (gd "%p"))
    = .accepted := by decide +kernel
-- maxint-guard-u16
example : verdict (ins "max" ["u16"] [r "%h", r "%h", r "%h"] (gd "%p"))
    = .accepted := by decide +kernel
-- maxint-guard-negated
example : verdict (ins "max" ["relu", "s32"] [r "%s", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- maxint-guard-packed
example : verdict (ins "max" ["s16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- maxint-guard-component-source
example : verdict (ins "max" ["s32"] [r "%s", sel "%v" 0, r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- maxint-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/max.py`).
example : verdict (ins "max" ["u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- maxint-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "max" ["s32"] [sel "%v" 0, r "%s", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- maxint-guard-packed-component: DEVICE: D1
example : verdict (ins "max" ["relu", "s16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- maxint-guard-64-component: DEVICE: D1
example : verdict (ins "max" ["u64"] [sel "%vd" 1, r "%d", r "%d"] (gd "%p"))
    = .undefined := by decide +kernel
-- maxint-guard-not-ptx: the operands and `.relu` are checked before the guard
example : verdict (ins "max" ["u32"] [sel "%v" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- maxint-guard-relu-not-ptx
example : verdict (ins "max" ["relu", "u32"] [sel "%v" 1, r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- maxint-guard-relu-after: STRICTER: `.relu` after the type is refused under a guard too
example : verdict (ins "max" ["s32", "relu"] [r "%s", r "%s", r "%s"] (gd "%p"))
    = .invalid := by decide +kernel
-- maxint-f32: the other instructions with the opcode: floating point (9.7.3.12,
-- `Instructions/MaxFloat.lean`), half precision (9.7.4.8), which no file defines yet
example : verdict (ins "max" ["f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- maxint-f64
example : verdict (ins "max" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- maxint-nan-f32
example : verdict (ins "max" ["NaN", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- maxint-f16: PART
example : verdict (ins "max" ["f16"] [r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- maxint-bf16x2: PART
example : verdict (ins "max" ["bf16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- maxint-relu-f32: not PTX, for the decoder of floating-point `max`
example : verdict (ins "max" ["relu", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- maxint-relu-f16x2: COARSE: not PTX, and not seen as that until a file defines half-precision `max`
example : verdict (ins "max" ["relu", "f16x2"] [r "%hx", r "%hx", r "%hx"])
    = .undefined := by decide +kernel

/-! ### Which `max` is integer `max`

A `max` that names an integer type, scalar or packed, or no floating-point type. One that
names a floating-point type and no integer type is floating-point or half-precision `max`
(9.7.3.12, `Instructions/MaxFloat.lean`; 9.7.4.8, which no file defines yet). -/

open PTX.Instructions in
example : ([["u32"], ["relu", "s32"], ["s16x2", "relu"], ["u8x4"], ["b32"], [], ["relu"],
      ["sat", "s32"], ["u32", "f32"], ["f16", "s16"], ["f32"], ["NaN", "f32"], ["f64"],
      ["relu", "f32"], ["ftz", "f16x2"], ["bf16x2"], ["xorsign", "abs", "bf16"]].map fun mods =>
        MaxInt.claims { opcode := "max", mods })
    = [true, true, true, true, true, true, true, true, true, true, false, false, false, false,
       false, false, false] := by decide +kernel
open PTX.Instructions in
example : (MaxInt.claims { opcode := "min", mods := ["u32"] },
    MaxInt.claims { opcode := "vmax", mods := ["u32", "u32", "u32"] }) = (false, false) := by
  decide +kernel
-- The floating-point forms are left to the files of 9.7.3.12 and 9.7.4.8. Single and
-- double precision are floating-point `max` (`.f64` with `.f32` registers is not PTX); the
-- half-precision types no line of the decoder claims, so the instruction set says "not
-- defined yet".
example : ([["f32"], ["ftz", "f32"], ["NaN", "f32"], ["f64"], ["f16"], ["NaN", "f16x2"],
      ["bf16"], ["bf16x2"], ["xorsign", "abs", "f32"]].map fun mods =>
        verdict (ins "max" mods [r "%f", r "%f", r "%f"]))
    = [.accepted, .accepted, .accepted, .invalid, .undefined, .undefined, .undefined, .undefined,
       .accepted] := by decide +kernel
-- `.relu` after the type is `min`'s, not `max`'s: the decoder of `min` takes it.
example : (verdict (ins "min" ["s32", "relu"] [r "%s", r "%s", r "%s"]),
    verdict (ins "max" ["s32", "relu"] [r "%s", r "%s", r "%s"]),
    verdict (ins "min" ["s8x4", "relu"] [r "%br", r "%br", r "%br"]),
    verdict (ins "max" ["s8x4", "relu"] [r "%br", r "%br", r "%br"]))
    = (.accepted, .invalid, .accepted, .invalid) := by decide +kernel

/-! ### What the forms compute

`d = (a > b) ? a : b`, "signed and unsigned differ"; for a packed type each element
alone, `d[i] = (iA[i] > iB[i]) ? iA[i] : iB[i]`; `.relu` "clamps the result to 0 if
negative", which for `max` is where both are negative. -/

/-- The value of `max{.relu}.t` for two operands. -/
def value (relu : Bool) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.MaxInt.value relu t x y

-- The type says whether the comparison is signed: `0xffffffff` is -1 for `.s32`, and the
-- largest number for `.u32`.
example : (value false s32 (0xffffffff : BitVec 32) 5, value false u32 (0xffffffff : BitVec 32) 5,
    value false s16 (0x8000 : BitVec 16) 0x7fff, value false u16 (0x8000 : BitVec 16) 0x7fff,
    value false s64 (0x8000000000000000 : BitVec 64) 0, value false u64 (0x8000000000000000 : BitVec 64) 0)
    = (5, 0xffffffff, 0x7fff, 0x8000, 0, 0x8000000000000000) := by decide +kernel
-- Equal operands give their value; the order of the operands does not matter.
example : (value false u32 (7 : BitVec 32) 7, value false s64 (3 : BitVec 64) 0xfffffffffffffffe,
    value false s64 (0xfffffffffffffffe : BitVec 64) 3, value false u16 (0xffff : BitVec 16) 0xfffe)
    = (7, 3, 3, 0xffff) := by decide +kernel
-- The maximum, and not the minimum.
example : (value false u32 (3 : BitVec 32) 5, PTX.Instructions.MinInt.value false u32 (3 : BitVec 32) 5,
    value false s16 (0xfffd : BitVec 16) 0xfffb, PTX.Instructions.MinInt.value false s16 (0xfffd : BitVec 16) 0xfffb)
    = (5, 3, 0xfffd, 0xfffb) := by decide +kernel
-- `.relu.s32`: the maximum, and 0 where it is negative, which is where both are.
example : (value true s32 (0xffffffff : BitVec 32) 5, value true s32 (7 : BitVec 32) 5,
    value true s32 (0x80000000 : BitVec 32) 0x7fffffff, value true s32 (0xffffffff : BitVec 32) 0x80000000,
    value true s32 (0x80000000 : BitVec 32) 0xfffffffe, value true s32 (0 : BitVec 32) 0x80000000)
    = (5, 7, 0x7fffffff, 0, 0, 0) := by decide +kernel

-- The packed types: each element alone, signed for `.s16x2` and `.s8x4`.
example : (value false s16x2 (0x7fff8000 : BitVec 32) 0x00010001,
    value false u16x2 (0x7fff8000 : BitVec 32) 0x00010001,
    value true s16x2 (0x7fff8000 : BitVec 32) 0x00010001,
    value false s16x2 (0xffff0005 : BitVec 32) 0x0003fff0,
    value false s16x2 (0xffff8000 : BitVec 32) 0xfffe0005,
    value true s16x2 (0xffff8000 : BitVec 32) 0xfffe0005)
    = (0x7fff0001, 0x7fff8000, 0x7fff0001, 0x00030005, 0xffff0005, 0x00000005) := by decide +kernel
example : (value false s8x4 (0x0000807f : BitVec 32) 0x00007f80,
    value false u8x4 (0x0000807f : BitVec 32) 0x00007f80,
    value true s8x4 (0x01ff807f : BitVec 32) 0x02fe7f80,
    value false s8x4 (0x01ff807f : BitVec 32) 0x02fe7f80,
    value false u8x4 (0xff7f8001 : BitVec 32) 0x017f80ff)
    = (0x00007f7f, 0x00008080, 0x02007f7f, 0x02ff7f7f, 0xff7f80ff) := by decide +kernel
-- No element reaches into the next: the largest in each.
example : (value false u8x4 (0x00ff00ff : BitVec 32) 0xff00ff00,
    value false u16x2 (0x0000ffff : BitVec 32) 0xffff0000)
    = (0xffffffff, 0xffffffff) := by decide +kernel

/-! ### Availability

"max.u16x2, max{.relu}.s16x2 and max.relu.s32 introduced in PTX ISA version 8.0" and
"require sm_90 or higher"; "max.u8x4, max{.relu}.s8x4 introduced in PTX ISA version 9.2"
and "supported on following family-specific architectures: sm_107f or higher in the same
family, sm_120f or higher in the same family"; the rest "introduced in PTX ISA version
1.0", "supported on all target architectures". Here with the feature table of the
instruction set (`PTXLean/Instructions/Features.lean`). An architecture-specific target has
the features of its family (`TargetRule.family`), as `ptxas` has it (`scripts/probes/max.py`
asks it the eight forms under sixteen pairs of version and target). The family of `sm_107f`
is from the spec only: this `ptxas` does not know the target, which is one from PTX 9.4. -/

open PTX.Instructions in
example : (MaxInt.features ⟨false, ⟨u32, .bucket, .bucket, .bucket⟩⟩,
    MaxInt.features ⟨true, ⟨s32, .bucket, .bucket, .bucket⟩⟩,
    MaxInt.features ⟨false, ⟨u16x2, .bucket, .bucket, .bucket⟩⟩,
    MaxInt.features ⟨true, ⟨s16x2, .bucket, .bucket, .bucket⟩⟩,
    MaxInt.features ⟨true, ⟨s8x4, .bucket, .bucket, .bucket⟩⟩)
    = ([⟨".u32"⟩], [⟨".s32"⟩, ⟨"max.relu"⟩], [⟨".u16x2"⟩, ⟨"max.u16x2"⟩],
       [⟨".s16x2"⟩, ⟨"max.s16x2"⟩, ⟨"max.relu"⟩], [⟨".s8x4"⟩, ⟨"max.s8x4"⟩, ⟨"max.relu"⟩]) := by
  decide +kernel
-- The feature table has the five features.
open PTX.Instructions in
example : ([MinMax.packedFeature .max u16x2, MinMax.packedFeature .max s16x2,
    MinMax.packedFeature .max u8x4, MinMax.packedFeature .max s8x4, MinMax.reluFeature .max].all
      fun f => (PTX.Instructions.table f).isSome) = true := by decide +kernel

/-- A kernel with one `max` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg s32 "%s",
        ins "max" mods (if mods.contains "s32" then [r "%s", r "%s", r "%s"]
                        else [r "%x", r "%x", r "%x"]), ret]] version
      with target := { arch } }).toOption.isSome

/-- The forms of PTX 8.0 and `sm_90`. -/
def forms80 : List (List String) := [["u16x2"], ["s16x2"], ["relu", "s16x2"], ["relu", "s32"]]

/-- The forms of PTX 9.2 and the families. -/
def forms92 : List (List String) := [["u8x4"], ["s8x4"], ["relu", "s8x4"]]

-- PTX 8.0 and `sm_90` or higher, `sm_90a` among them.
example : ([(⟨8, 0⟩, ⟨90, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨8, 8⟩, ⟨120, .f⟩), (⟨9, 2⟩, ⟨120, .base⟩),
      (⟨9, 2⟩, ⟨100, .f⟩)].map fun (v, a) => forms80.map (validOn v a))
    = List.replicate 5 [true, true, true, true] := by decide +kernel
-- Not before PTX 8.0, and not below `sm_90`.
example : ([(⟨7, 8⟩, ⟨90, .base⟩), (⟨8, 0⟩, ⟨89, .base⟩), (⟨8, 0⟩, ⟨80, .base⟩),
      (⟨9, 2⟩, ⟨75, .base⟩)].map fun (v, a) => forms80.map (validOn v a))
    = List.replicate 4 [false, false, false, false] := by decide +kernel
-- PTX 9.2: `sm_120f`, `sm_120a`, `sm_121f` and `sm_121a`.
example : ([⟨120, .f⟩, ⟨120, .a⟩, ⟨121, .f⟩, ⟨121, .a⟩].map fun a => forms92.map (validOn ⟨9, 2⟩ a))
    = List.replicate 4 [true, true, true] := by decide +kernel
-- Not `sm_120` and `sm_121`, not the other families, and not before PTX 9.2.
example : ([(⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 2⟩, ⟨121, .base⟩), (⟨9, 2⟩, ⟨100, .f⟩),
      (⟨9, 2⟩, ⟨110, .f⟩), (⟨9, 2⟩, ⟨90, .base⟩), (⟨9, 1⟩, ⟨120, .f⟩), (⟨8, 8⟩, ⟨120, .f⟩)].map
        fun (v, a) => forms92.map (validOn v a))
    = List.replicate 7 [false, false, false] := by decide +kernel
-- `sm_107f` (a target from PTX 9.4) and `sm_107a`, and not `sm_107`.
example : (validOn ⟨9, 4⟩ ⟨107, .f⟩ ["u8x4"], validOn ⟨9, 5⟩ ⟨107, .a⟩ ["relu", "s8x4"],
    validOn ⟨9, 5⟩ ⟨107, .base⟩ ["s8x4"])
    = (true, true, false) := by decide +kernel
-- The other forms need no such target and no such version.
example : ([(⟨7, 0⟩, ⟨80, .base⟩), (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      [["u32"], ["s32"]].map (validOn v a))
    = List.replicate 3 [true, true] := by decide +kernel
-- `.relu` after the type is not PTX for `max`, on any target.
example : (validOn ⟨9, 2⟩ ⟨120, .f⟩ ["s32", "relu"], validOn ⟨9, 2⟩ ⟨120, .f⟩ ["s8x4", "relu"])
    = (false, false) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, 5
2  max.s32 %c, %a, %b             // 5
3  max.u32 %d, %a, %b             // 0xffffffff
4  max.relu.s32 %e, %a, %a        // -1, clamped to 0
5  mov.b32 %f, 0x7fff8000
6  mov.b32 %g, 0x00010001
7  max.s16x2 %h, %f, %g           // 0x7fff and 0x0001
8  max.relu.s16x2 %i, %f, %f      // 0x7fff and 0x8000, clamped to 0
9  max.s32 %b, %b, 0              // the example of the section, `max.s32 q,q,0;`: 5
10 setp.eq.u32 %q, %d, 0xffffffff // true
11 @!%q max.u32 %d, %d, 0         // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg s32 "%c", reg u32 "%d", reg s32 "%e", reg b32 "%f",
   reg b32 "%g", reg b32 "%h", reg b32 "%i", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", n 5],
   ins "max" ["s32"] [r "%c", r "%a", r "%b"],
   ins "max" ["u32"] [r "%d", r "%a", r "%b"],
   ins "max" ["relu", "s32"] [r "%e", r "%a", r "%a"],
   ins "mov" ["b32"] [r "%f", n 0x7fff8000], ins "mov" ["b32"] [r "%g", n 0x00010001],
   ins "max" ["s16x2"] [r "%h", r "%f", r "%g"],
   ins "max" ["relu", "s16x2"] [r "%i", r "%f", r "%f"],
   ins "max" ["s32"] [r "%b", r "%b", n 0],
   ins "setp" ["eq", "u32"] [r "%q", r "%d", n 0xffffffff],
   ins "max" ["u32"] [r "%d", r "%d", n 0] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 8 (`%a` to `%i`) after the body, run by one thread; nothing if the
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
          (th.readReg ⟨k, ⟨[u32, s32, s32, u32, s32, b32, b32, b32, b32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0xffffffff, some 5, some 5, some 0xffffffff, some 0,
    some 0x7fff8000, some 0x00010001, some 0x7fff0001, some 0x7fff0000] := by
  decide +kernel

-- The module is not valid for `sm_89`: `max.s16x2` and `.relu` need `sm_90`.
example : (PTX.Instructions.checkModule (modOf [kernel (regs ++ body ++ [ret])] (sm := 89))).toOption.isSome
    = false := by decide +kernel

end PTX.Tests.Instructions.MaxInt
