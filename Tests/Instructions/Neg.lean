module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `neg` (9.7.1.12)

What the decoder of `PTXLean/Instructions/Neg.lean` says, with one example for each probe
on integer `neg` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `neg` is integer `neg`; what
the forms compute; when they are there; and a kernel, stepped.

What the device gives for the forms, at the edges of the types, is in
`Tests/Instructions/NegVectors.lean`, which `scripts/probes/neg-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Neg

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### What `ptxas` says, and the decoder

`.type = { .s8x4, .s16, .s32, .s64 }`, "only for signed integers"; for `.s8x4` "operands d
and a have type .b32". The probes of `.s8x4` have the target `sm_120f`; the decoder does not
look at the target, the feature table does (below). -/

-- neg-s16
example : verdict (ins "neg" ["s16"] [r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- neg-s32: the example of the section, `neg.s32 r0,a;`
example : verdict (ins "neg" ["s32"] [r "%s", r "%s"])
    = .accepted := by decide +kernel
-- neg-s64
example : verdict (ins "neg" ["s64"] [r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- neg-s8x4: `.s8x4`: PTX 9.2, on sm_120f and higher in its family; the example of the section, `neg.s8x4 p, q;`
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- neg-s8x4-base-target: TARGET: the decoder accepts it, and the feature table decides
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- neg-u16: "Only for signed integers": "Instruction 'neg' applies only to signed numeric types"
example : verdict (ins "neg" ["u16"] [r "%h", r "%h"])
    = .invalid := by decide +kernel
-- neg-u32
example : verdict (ins "neg" ["u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- neg-u64
example : verdict (ins "neg" ["u64"] [r "%d", r "%d"])
    = .invalid := by decide +kernel
-- neg-b16
example : verdict (ins "neg" ["b16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- neg-b32
example : verdict (ins "neg" ["b32"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- neg-b64
example : verdict (ins "neg" ["b64"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- neg-s8
example : verdict (ins "neg" ["s8"] [r "%b", r "%b"])
    = .invalid := by decide +kernel
-- neg-u8
example : verdict (ins "neg" ["u8"] [r "%b", r "%b"])
    = .invalid := by decide +kernel
-- neg-u8x4
example : verdict (ins "neg" ["u8x4"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- neg-s16x2: STRICTER: the syntax of the section has no `.s16x2`
example : verdict (ins "neg" ["s16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- neg-u16x2: STRICTER: nor `.u16x2`, which is not signed
example : verdict (ins "neg" ["u16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- neg-pred
example : verdict (ins "neg" ["pred"] [r "%p", r "%p"])
    = .invalid := by decide +kernel
-- neg-b128
example : verdict (ins "neg" ["b128"] [r "%q", r "%q"])
    = .invalid := by decide +kernel
-- neg-no-type
example : verdict (ins "neg" [] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-type-twice
example : verdict (ins "neg" ["s32", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-two-types
example : verdict (ins "neg" ["s32", "s16"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-pred-modifier: STRICTER: ptxas accepts `.pred` as a modifier; the syntax has none but the type
example : verdict (ins "neg" ["pred", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-pred-after: STRICTER
example : verdict (ins "neg" ["s32", "pred"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-pred-twice: STRICTER
example : verdict (ins "neg" ["pred", "pred", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-pred-s8x4: STRICTER
example : verdict (ins "neg" ["pred", "s8x4"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- neg-sat
example : verdict (ins "neg" ["sat", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-ftz
example : verdict (ins "neg" ["ftz", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-rounded
example : verdict (ins "neg" ["rn", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-cc
example : verdict (ins "neg" ["cc", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-relu
example : verdict (ins "neg" ["relu", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-abs
example : verdict (ins "neg" ["abs", "s32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-vector-modifier
example : verdict (ins "neg" ["v2", "s32"] [r "%w", r "%w"])
    = .invalid := by decide +kernel
-- neg-float-and-integer
example : verdict (ins "neg" ["s32", "f32"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-integer-and-half
example : verdict (ins "neg" ["f16", "s16"] [r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- neg-unsigned-registers: the operands: a register of an integer or bit-size type of the size (5.2.1)
example : verdict (ins "neg" ["s32"] [r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- neg-bits-registers
example : verdict (ins "neg" ["s32"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- neg-signed-unsigned
example : verdict (ins "neg" ["s32"] [r "%s", r "%r"])
    = .accepted := by decide +kernel
-- neg-unsigned-16
example : verdict (ins "neg" ["s16"] [r "%h", r "%bh"])
    = .accepted := by decide +kernel
-- neg-unsigned-64
example : verdict (ins "neg" ["s64"] [r "%d", r "%d"])
    = .accepted := by decide +kernel
-- neg-narrow-source
example : verdict (ins "neg" ["s32"] [r "%s", r "%sh"])
    = .invalid := by decide +kernel
-- neg-wide-source
example : verdict (ins "neg" ["s32"] [r "%s", r "%d"])
    = .invalid := by decide +kernel
-- neg-wide-destination
example : verdict (ins "neg" ["s32"] [r "%d", r "%s"])
    = .invalid := by decide +kernel
-- neg-byte-register
example : verdict (ins "neg" ["s16"] [r "%sh", r "%b"])
    = .invalid := by decide +kernel
-- neg-predicate-source
example : verdict (ins "neg" ["s32"] [r "%s", r "%p"])
    = .invalid := by decide +kernel
-- neg-predicate-destination
example : verdict (ins "neg" ["s32"] [r "%p", r "%s"])
    = .invalid := by decide +kernel
-- neg-float-register
example : verdict (ins "neg" ["s32"] [r "%s", r "%f"])
    = .invalid := by decide +kernel
-- neg-float-destination
example : verdict (ins "neg" ["s32"] [r "%f", r "%s"])
    = .invalid := by decide +kernel
-- neg-double-register
example : verdict (ins "neg" ["s64"] [r "%d", r "%fd"])
    = .invalid := by decide +kernel
-- neg-half-register
example : verdict (ins "neg" ["s16"] [r "%sh", r "%fh"])
    = .invalid := by decide +kernel
-- neg-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type (`DataType.compatible`)
example : verdict (ins "neg" ["s32"] [r "%s", r "%hx"])
    = .invalid := by decide +kernel
-- neg-half-pair-destination: STRICTER
example : verdict (ins "neg" ["s32"] [r "%hx", r "%s"])
    = .invalid := by decide +kernel
-- neg-constant
example : verdict (ins "neg" ["s32"] [r "%s", n 1])
    = .accepted := by decide +kernel
-- neg-negative-constant
example : verdict (ins "neg" ["s32"] [r "%s", neg 1])
    = .accepted := by decide +kernel
-- neg-smallest-constant: the smallest number, written as a negative number and as its bits
example : verdict (ins "neg" ["s32"] [r "%s", neg 2147483648])
    = .accepted := by decide +kernel
-- neg-smallest-bits
example : verdict (ins "neg" ["s32"] [r "%s", n 0x80000000])
    = .accepted := by decide +kernel
-- neg-constant-too-big
example : verdict (ins "neg" ["s16"] [r "%sh", n 70000])
    = .accepted := by decide +kernel
-- neg-wide-constant
example : verdict (ins "neg" ["s32"] [r "%s", n 0x100000001])
    = .accepted := by decide +kernel
-- neg-64-constant
example : verdict (ins "neg" ["s64"] [r "%d", n 18446744073709551615])
    = .accepted := by decide +kernel
-- neg-warp-size
example : verdict (ins "neg" ["s32"] [r "%s", .const .warpSize])
    = .accepted := by decide +kernel
-- neg-float-constant
example : verdict (ins "neg" ["s32"] [r "%s", dec 1.0])
    = .invalid := by decide +kernel
-- neg-single-constant
example : verdict (ins "neg" ["s32"] [r "%s", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- neg-double-constant
example : verdict (ins "neg" ["s64"] [r "%d", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- neg-constant-destination
example : verdict (ins "neg" ["s32"] [n 1, r "%s"])
    = .invalid := by decide +kernel
-- neg-component-source
example : verdict (ins "neg" ["s32"] [r "%s", sel "%v" 0])
    = .accepted := by decide +kernel
-- neg-component-destination
example : verdict (ins "neg" ["s32"] [sel "%v" 1, sel "%v" 0])
    = .accepted := by decide +kernel
-- neg-16-component
example : verdict (ins "neg" ["s16"] [sel "%vh" 1, sel "%vh" 0])
    = .accepted := by decide +kernel
-- neg-64-component
example : verdict (ins "neg" ["s64"] [sel "%vd" 0, sel "%vd" 1])
    = .accepted := by decide +kernel
-- neg-bucket
example : verdict (ins "neg" ["s32"] [.atom .bucket, r "%s"])
    = .invalid := by decide +kernel
-- neg-special-register
example : verdict (ins "neg" ["s32"] [r "%s", r "%laneid"])
    = .invalid := by decide +kernel
-- neg-not-predicate
example : verdict (ins "neg" ["s32"] [r "%s", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- neg-one-operand
example : verdict (ins "neg" ["s32"] [r "%s"])
    = .invalid := by decide +kernel
-- neg-three-operands
example : verdict (ins "neg" ["s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-address-operand
example : verdict (ins "neg" ["s32"] [r "%s", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- neg-vector-operand
example : verdict (ins "neg" ["s32"] [r "%s", .braces [.ident "%s", .ident "%s"]])
    = .invalid := by decide +kernel
-- neg-vector-register
example : verdict (ins "neg" ["s32"] [r "%w", r "%w"])
    = .invalid := by decide +kernel
-- neg-variable
example : verdict (ins "neg" ["s64"] [r "%d", r "g"])
    = .invalid := by decide +kernel
-- neg-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "neg" ["s64"] [r "%d", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- neg-variable-offset-32: STRICTER
example : verdict (ins "neg" ["s32"] [r "%s", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- neg-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "neg" ["s64"] [r "%d", r "inc"])
    = .invalid := by decide +kernel
-- neg-kernel: STRICTER
example : verdict (ins "neg" ["s32"] [r "%s", r "k"])
    = .invalid := by decide +kernel
-- neg-s8x4-u32-register: `.s8x4`: "operands d and a have type .b32", registers
example : verdict (ins "neg" ["s8x4"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- neg-s8x4-s32-register
example : verdict (ins "neg" ["s8x4"] [r "%s", r "%s"])
    = .invalid := by decide +kernel
-- neg-s8x4-s32-source
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%s"])
    = .invalid := by decide +kernel
-- neg-s8x4-u32-destination
example : verdict (ins "neg" ["s8x4"] [r "%r", r "%br"])
    = .invalid := by decide +kernel
-- neg-s8x4-float-register
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%f"])
    = .invalid := by decide +kernel
-- neg-s8x4-narrow
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%bh"])
    = .invalid := by decide +kernel
-- neg-s8x4-wide
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%bd"])
    = .invalid := by decide +kernel
-- neg-s8x4-constant: `.s8x4` takes no constant
example : verdict (ins "neg" ["s8x4"] [r "%br", n 1])
    = .invalid := by decide +kernel
-- neg-s8x4-negative-constant
example : verdict (ins "neg" ["s8x4"] [r "%br", neg 1])
    = .invalid := by decide +kernel
-- neg-s8x4-warp-size
example : verdict (ins "neg" ["s8x4"] [r "%br", .const .warpSize])
    = .invalid := by decide +kernel
-- neg-s8x4-single-constant
example : verdict (ins "neg" ["s8x4"] [r "%br", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- neg-s8x4-component
example : verdict (ins "neg" ["s8x4"] [sel "%vb" 1, sel "%vb" 0])
    = .accepted := by decide +kernel
-- neg-s8x4-integer-component
example : verdict (ins "neg" ["s8x4"] [r "%br", sel "%v" 0])
    = .invalid := by decide +kernel
-- neg-s8x4-bucket
example : verdict (ins "neg" ["s8x4"] [.atom .bucket, r "%br"])
    = .invalid := by decide +kernel
-- neg-s8x4-special-register
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%laneid"])
    = .invalid := by decide +kernel
-- neg-s8x4-variable-offset
example : verdict (ins "neg" ["s8x4"] [r "%br", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- neg-s8x4-half-pair: STRICTER: `.f16x2` registers where the spec has `.b32`
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%hx"])
    = .invalid := by decide +kernel
-- neg-s8x4-half-pair-destination: STRICTER
example : verdict (ins "neg" ["s8x4"] [r "%hx", r "%br"])
    = .invalid := by decide +kernel
-- neg-s8x4-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "neg" ["s8x4"] [r "%br", r "inc"])
    = .invalid := by decide +kernel
-- neg-s8x4-kernel: STRICTER
example : verdict (ins "neg" ["s8x4"] [r "%br", r "k"])
    = .invalid := by decide +kernel
-- neg-guard
example : verdict (ins "neg" ["s32"] [r "%s", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- neg-guard-negated
example : verdict (ins "neg" ["s16"] [r "%sh", r "%sh"] (gd "%p" true))
    = .accepted := by decide +kernel
-- neg-guard-s8x4
example : verdict (ins "neg" ["s8x4"] [r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- neg-guard-component-source
example : verdict (ins "neg" ["s32"] [r "%s", sel "%v" 0] (gd "%p"))
    = .accepted := by decide +kernel
-- neg-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/neg.py`).
example : verdict (ins "neg" ["s32"] [sel "%v" 1, r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- neg-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "neg" ["s32"] [sel "%v" 0, r "%s"] (gd "%p"))
    = .undefined := by decide +kernel
-- neg-guard-s8x4-component: DEVICE: D1
example : verdict (ins "neg" ["s8x4"] [sel "%vb" 1, r "%br"] (gd "%p" true))
    = .undefined := by decide +kernel
-- neg-guard-64-component: DEVICE: D1
example : verdict (ins "neg" ["s64"] [sel "%vd" 1, r "%d"] (gd "%p"))
    = .undefined := by decide +kernel
-- neg-guard-not-ptx: the operands and the type are checked before the guard
example : verdict (ins "neg" ["s32"] [sel "%v" 1, r "%f"] (gd "%p"))
    = .invalid := by decide +kernel
-- neg-guard-unsigned-not-ptx
example : verdict (ins "neg" ["u32"] [sel "%v" 1, r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- neg-f32: the other instructions with the opcode: floating point (9.7.3.10, `NegFloat.lean`), half precision (9.7.4.5)
example : verdict (ins "neg" ["f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- neg-ftz-f32
example : verdict (ins "neg" ["ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- neg-f64
example : verdict (ins "neg" ["f64"] [r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- neg-f16: half precision (9.7.4.5, `NegHalf.lean`)
example : verdict (ins "neg" ["f16"] [r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- neg-f16x2: STRICTER: the operands of `neg.f16x2` "have `.b32` type" (9.7.4.5)
example : verdict (ins "neg" ["f16x2"] [r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- neg-bf16
example : verdict (ins "neg" ["bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- neg-bf16x2
example : verdict (ins "neg" ["bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- neg-sat-f32: not PTX, and floating-point `neg` says so
example : verdict (ins "neg" ["sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- neg-relu-f32
example : verdict (ins "neg" ["relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel

-- A guarded write to any component is refused, and without a guard a component is a
-- destination like any other.
example : ([0, 1, 2, 3].map fun (i : Fin 4) =>
      (verdict (ins "neg" ["s32"] [sel "%v" i, r "%s"] (gd "%p")),
       verdict (ins "neg" ["s32"] [sel "%v" i, r "%s"])))
    = List.replicate 4 (.undefined, .accepted) := by decide +kernel

/-! ### Which `neg` is integer `neg`

A `neg` that names an integer type, scalar or packed, or no floating-point type. One that
names a floating-point type and no integer type is floating-point `neg` (9.7.3.10,
`NegFloat.lean`) or half-precision `neg` (9.7.4.5), which no file defines yet. -/

open PTX.Instructions in
example : ([["s32"], ["s8x4"], ["u32"], ["b32"], ["s16x2"], [], ["pred", "s32"], ["sat", "s32"],
      ["s32", "f32"], ["f16", "s16"], ["f32"], ["ftz", "f32"], ["f64"], ["f16"], ["f16x2"],
      ["bf16"], ["bf16x2"], ["sat", "f32"], ["relu", "f32"]].map fun mods =>
        Neg.claims { opcode := "neg", mods })
    = [true, true, true, true, true, true, true, true, true, true, false, false, false, false,
       false, false, false, false, false] := by decide +kernel
open PTX.Instructions in
example : (Neg.claims { opcode := "not", mods := ["s32"] },
    Neg.claims { opcode := "abs", mods := ["s32"] }) = (false, false) := by
  decide +kernel

/-! ### What the forms compute

`d = -a`, and for `.s8x4` each quarter word alone, `d[i] = -iA[i]`. The negation of the
smallest number of the type, or of an element, is that number: the result is cut to the
type, as the difference of zero and `a` is (the header of `Neg.lean` says why). -/

/-- The value of `neg.t` for an operand. -/
def value (t : DataType) (x : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.Neg.value t x

example : (value s16 (1 : BitVec 16), value s32 (5 : BitVec 32), value s64 (0 : BitVec 64),
    value s32 (0xffffffff : BitVec 32), value s16 (0x7fff : BitVec 16),
    value s64 (0x8000000000000001 : BitVec 64))
    = (0xffff, 0xfffffffb, 0, 1, 0x8001, 0x7fffffffffffffff) := by decide +kernel
-- The smallest number of each type.
example : (value s16 (0x8000 : BitVec 16), value s32 (0x80000000 : BitVec 32),
    value s64 (0x8000000000000000 : BitVec 64), value s8x4 (0x80808080 : BitVec 32))
    = (0x8000, 0x80000000, 0x8000000000000000, 0x80808080) := by decide +kernel
-- `.s8x4`: each element alone, with no borrow from one into the next: the example of the
-- section's form, and a zero below a one, where a borrow would show.
example : (value s8x4 (0x7f80ff01 : BitVec 32), value s8x4 (0x01000100 : BitVec 32),
    value s8x4 (0x00000001 : BitVec 32), value s8x4 (0x80000080 : BitVec 32))
    = (0x818001ff, 0xff00ff00, 0x000000ff, 0x80000080) := by decide +kernel
-- The value of `neg` is that of `sub` with zero as the first source (`Sub.value` of zero
-- and `a`), for 256 words of `.s8x4` and 256 values of each scalar type. As instructions:
-- `sub.t d, 0, a` for a scalar type, and for `.s8x4` `sub.s8x4 d, z, a` with `z` a `.b32`
-- register that holds zero (packed `sub` takes no constant).
open PTX.Instructions in
example : ((List.range 256).all fun k =>
      let x := BitVec.ofNat 32 (k * 0x01010101 + k / 3)
      value s8x4 x == Sub.value ⟨s8x4, false, .bucket, .bucket, .bucket⟩ 0 x)
    = true := by decide +kernel
open PTX.Instructions in
example : ((List.range 256).all fun k =>
      let a := BitVec.ofNat 16 (k * 257 + k / 5)
      let b := BitVec.ofNat 32 (k * 0x01000193 + 0x7fffff80)
      let c := BitVec.ofNat 64 (k * 0x0100000001b3 + 0x7fffffffffffff80)
      value s16 a == Sub.value ⟨s16, false, .bucket, .bucket, .bucket⟩ 0 a &&
      value s32 b == Sub.value ⟨s32, false, .bucket, .bucket, .bucket⟩ 0 b &&
      value s64 c == Sub.value ⟨s64, false, .bucket, .bucket, .bucket⟩ 0 c)
    = true := by decide +kernel

/-! ### Availability

"neg.s8x4 introduced in PTX ISA version 9.2", and "neg.s8x4 is supported on following
family-specific architectures: sm_107f or higher in the same family, sm_120f or higher in
the same family"; the rest "introduced in PTX ISA version 1.0", "supported on all target
architectures". Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). An architecture-specific target has the features of
its family (`TargetRule.family`), as `ptxas` has it (`scripts/probes/neg.py` asks it four
forms under sixteen pairs of version and target). The family of `sm_107f` is from the spec
only: this `ptxas` does not know the target, which is one from PTX 9.4. -/

open PTX.Instructions in
example : ([s16, s32, s64, s8x4].map fun t => Neg.features ⟨t, .bucket, .bucket⟩)
    = [[⟨".s16"⟩], [⟨".s32"⟩], [⟨".s64"⟩], [⟨".s8x4"⟩, ⟨"neg.s8x4"⟩]] := by decide +kernel
-- The feature table has it.
example : (PTX.Instructions.table PTX.Instructions.Neg.packedFeature).isSome = true := by
  decide +kernel

/-- A kernel with one `neg` of this type is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg (if t == s8x4 then b32 else t) "%x",
        ins "neg" [t.name?.getD ""] [r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

-- The scalar types everywhere.
example : ([s16, s32, s64].all fun t =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ t && validOn ⟨7, 0⟩ ⟨80, .base⟩ t && validOn ⟨8, 3⟩ ⟨90, .a⟩ t &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ t && validOn ⟨9, 2⟩ ⟨120, .f⟩ t && validOn ⟨9, 5⟩ ⟨121, .a⟩ t)
    = true := by decide +kernel
-- `.s8x4`: PTX 9.2, `sm_120f`, `sm_120a`, `sm_121f` and `sm_121a`.
example : ([⟨120, .f⟩, ⟨120, .a⟩, ⟨121, .f⟩, ⟨121, .a⟩].map fun a => validOn ⟨9, 2⟩ a s8x4)
    = [true, true, true, true] := by decide +kernel
-- Not `sm_120` and `sm_121`, not the other families, and not before PTX 9.2.
example : ([(⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 2⟩, ⟨121, .base⟩), (⟨9, 2⟩, ⟨100, .f⟩),
      (⟨9, 2⟩, ⟨110, .f⟩), (⟨9, 2⟩, ⟨90, .base⟩), (⟨9, 1⟩, ⟨120, .f⟩), (⟨8, 8⟩, ⟨120, .f⟩)].map
        fun (v, a) => validOn v a s8x4)
    = List.replicate 7 false := by decide +kernel
-- `sm_107f` (a target from PTX 9.4) and `sm_107a`, and not `sm_107`.
example : (validOn ⟨9, 4⟩ ⟨107, .f⟩ s8x4, validOn ⟨9, 5⟩ ⟨107, .a⟩ s8x4,
    validOn ⟨9, 5⟩ ⟨107, .base⟩ s8x4)
    = (true, true, false) := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread, with the target `sm_120f`:

```
0  mov.s32 %a, -2147483648
1  neg.s32 %b, %a                 // the smallest number: 0x80000000
2  mov.s32 %c, 5
3  neg.s32 %c, %c                 // the destination is the source: -5
4  neg.s16 %h, 70000              // a constant cut to 16 bits, 4464, negated: 0xee90
5  neg.s64 %d, -9223372036854775808  // 0x8000000000000000
6  mov.b32 %w, 0x7f80ff01
7  neg.s8x4 %y, %w                // 0x818001ff
8  setp.eq.s32 %q, %b, %a         // true
9  @!%q neg.s32 %b, 1             // not executed
10 @%q neg.s32 %z, %w             // executed, from a `.b32` register: 0x807f00ff
```
-/

def regs : List Stmt :=
  [reg s32 "%a", reg s32 "%b", reg s32 "%c", reg s16 "%h", reg s64 "%d", reg b32 "%w",
   reg b32 "%y", reg u32 "%z", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 2147483648],
   ins "neg" ["s32"] [r "%b", r "%a"],
   ins "mov" ["s32"] [r "%c", n 5],
   ins "neg" ["s32"] [r "%c", r "%c"],
   ins "neg" ["s16"] [r "%h", n 70000],
   ins "neg" ["s64"] [r "%d", neg 9223372036854775808],
   ins "mov" ["b32"] [r "%w", n 0x7f80ff01],
   ins "neg" ["s8x4"] [r "%y", r "%w"],
   ins "setp" ["eq", "s32"] [r "%q", r "%b", r "%a"],
   ins "neg" ["s32"] [r "%b", n 1] (gd "%q" true),
   ins "neg" ["s32"] [r "%z", r "%w"] (gd "%q")]

def kernelModule : Module :=
  { modOf [kernel (regs ++ body ++ [ret])] with target := { arch := ⟨120, .f⟩ } }

/-- The registers 0 to 7 (`%a` to `%z`) after the body, run by one thread; nothing if the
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
          (th.readReg ⟨k, ⟨[s32, s32, s32, s16, s64, b32, b32, u32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0x80000000, some 0x80000000, some 0xfffffffb, some 0xee90,
    some 0x8000000000000000, some 0x7f80ff01, some 0x818001ff, some 0x807f00ff] := by
  decide +kernel

-- The module is not valid for `sm_120`: `neg.s8x4` needs `sm_120f`.
example : (PTX.Instructions.checkModule (modOf [kernel (regs ++ body ++ [ret])])).toOption.isSome
    = false := by decide +kernel

end PTX.Tests.Instructions.Neg
