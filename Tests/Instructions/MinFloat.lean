module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `min`

What the decoder of `PTXLean/Instructions/MinFloat.lean` says, with one example for each
probe on floating-point `min` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); that integer `min` decodes as before
and half-precision `min` is not taken for it; the features of `.NaN`, `.xorsign.abs` and three
sources; what `min` computes; and a kernel in which the oracle chooses a NaN, with `.NaN` and
without. What the device gives is in `Tests/Instructions/MinFloatVectors.lean`.
-/

namespace PTX.Tests.Instructions.MinFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- minf-f32: the forms of the section, and its examples `min.f64 a,b,c;`, `min.NaN.f32 f0,f1,f2;`
-- and `min.xorsign.abs.f32 Rd, Ra, Rb;` (`@p min.ftz.f32 z,z,x;` is minf-example-guard)
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-ftz
example : verdict (ins "min" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-nan
example : verdict (ins "min" ["NaN", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-ftz-nan
example : verdict (ins "min" ["ftz", "NaN", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-xorsign-abs
example : verdict (ins "min" ["xorsign", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-ftz-xorsign-abs
example : verdict (ins "min" ["ftz", "xorsign", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-nan-xorsign-abs
example : verdict (ins "min" ["NaN", "xorsign", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-all
example : verdict (ins "min" ["ftz", "NaN", "xorsign", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-three
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-three-abs
example : verdict (ins "min" ["abs", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-three-nan
example : verdict (ins "min" ["NaN", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-three-all
example : verdict (ins "min" ["ftz", "NaN", "abs", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-f64
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- minf-abs-two: modifiers that do not go together, or not with the type
example : verdict (ins "min" ["abs", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-ftz-abs-two
example : verdict (ins "min" ["ftz", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-xorsign-alone
example : verdict (ins "min" ["xorsign", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-three-xorsign
example : verdict (ins "min" ["xorsign", "abs", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-f64-ftz
example : verdict (ins "min" ["ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- minf-f64-nan
example : verdict (ins "min" ["NaN", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- minf-f64-abs
example : verdict (ins "min" ["xorsign", "abs", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- minf-f64-three
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- minf-ftz-twice
example : verdict (ins "min" ["ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-abs-twice
example : verdict (ins "min" ["xorsign", "abs", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-xorsign-twice
example : verdict (ins "min" ["xorsign", "xorsign", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-nan-lower-case
example : verdict (ins "min" ["nan", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-rounding
example : verdict (ins "min" ["rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-sat
example : verdict (ins "min" ["sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-cc
example : verdict (ins "min" ["cc", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-two-types
example : verdict (ins "min" ["f32", "f64"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-half-and-single
example : verdict (ins "min" ["f16", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-bits-register: operands
example : verdict (ins "min" ["f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- minf-f64-bits-register
example : verdict (ins "min" ["f64"] [r "%fd", r "%bd", r "%fd"])
    = .accepted := by decide +kernel
-- minf-constant
example : verdict (ins "min" ["f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- minf-decimal-constant
example : verdict (ins "min" ["f32"] [r "%f", r "%f", dec (3/2)])
    = .accepted := by decide +kernel
-- minf-double-constant
example : verdict (ins "min" ["f32"] [r "%f", r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000))])
    = .accepted := by decide +kernel
-- minf-constants
example : verdict (ins "min" ["f32"] [r "%f", dec (3/2), dec (5/2), .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- minf-three-constant
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f", dec (3/2)])
    = .accepted := by decide +kernel
-- minf-f64-decimal-constant
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", dec (3/2)])
    = .accepted := by decide +kernel
-- minf-f64-double-constant
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .accepted := by decide +kernel
-- minf-integer-constant
example : verdict (ins "min" ["f32"] [r "%f", r "%f", n 1])
    = .invalid := by decide +kernel
-- minf-f64-integer-constant
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", n 1])
    = .invalid := by decide +kernel
-- minf-component-source
example : verdict (ins "min" ["f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- minf-components
example : verdict (ins "min" ["f32"] [sel "%vf" 1, sel "%vf" 0, sel "%vf" 2, sel "%vf" 3])
    = .accepted := by decide +kernel
-- minf-component-destination
example : verdict (ins "min" ["NaN", "f32"] [sel "%vb" 1, r "%f", r "%f"])
    = .accepted := by decide +kernel
-- minf-integer-register
example : verdict (ins "min" ["f32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- minf-double-register
example : verdict (ins "min" ["f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- minf-half-register
example : verdict (ins "min" ["f32"] [r "%f", r "%fh", r "%f"])
    = .invalid := by decide +kernel
-- minf-three-double-register
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f", r "%fd"])
    = .invalid := by decide +kernel
-- minf-f64-u64-register
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- minf-predicate
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel
-- minf-not-predicate
example : verdict (ins "min" ["f32"] [r "%f", r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- minf-special-register
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- minf-variable
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "g"])
    = .invalid := by decide +kernel
-- minf-variable-offset
example : verdict (ins "min" ["f32"] [r "%f", r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- minf-bucket
example : verdict (ins "min" ["f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-two-operands
example : verdict (ins "min" ["f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-five-operands
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-guard: guards
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- minf-three-guard
example : verdict (ins "min" ["abs", "f32"] [r "%f", r "%f", r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel
-- minf-example-guard: the first example of the section, `@p min.ftz.f32 z,z,x;`: a guard, and the destination the first source
example : verdict (ins "min" ["ftz", "f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- minf-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/min-float.py`).
example : verdict (ins "min" ["f32"] [sel "%vf" 1, r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- minf-guard-first-component: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "min" ["NaN", "f32"] [sel "%vb" 0, r "%f", r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- minf-f64-guard-component: DEVICE: D1
example : verdict (ins "min" ["f64"] [sel "%vd" 1, r "%fd", r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- minf-three-guard-component: DEVICE: D1
example : verdict (ins "min" ["ftz", "abs", "f32"] [sel "%vf" 3, r "%f", r "%f", r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- minf-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "min" ["f32"] [sel "%vf" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- minf-nan-before-ftz: STRICTER: the modifiers in another order than the syntax's, `.ftz`, `.NaN`, `.xorsign`, `.abs`, the type
example : verdict (ins "min" ["NaN", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-abs-before-xorsign: STRICTER
example : verdict (ins "min" ["abs", "xorsign", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-xorsign-abs-before-nan: STRICTER
example : verdict (ins "min" ["xorsign", "abs", "NaN", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-nan-between: STRICTER: ptxas takes `.NaN` between `.xorsign` and `.abs`
example : verdict (ins "min" ["xorsign", "NaN", "abs", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-ftz-after-type: STRICTER
example : verdict (ins "min" ["f32", "ftz"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-nan-after-type: STRICTER
example : verdict (ins "min" ["f32", "NaN"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-three-abs-after-type: STRICTER
example : verdict (ins "min" ["f32", "abs"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-three-abs-before-ftz: STRICTER
example : verdict (ins "min" ["abs", "ftz", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-nan-twice: STRICTER: `.NaN` twice; the syntax has it once
example : verdict (ins "min" ["NaN", "NaN", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-pred-modifier: STRICTER: `.pred` is no modifier of the section
example : verdict (ins "min" ["pred", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- minf-single-constant-f64: STRICTER: a single-precision constant in `min.f64`; the device reads its 32 bits extended with zeros (`scripts/probes/min-float.py`)
example : verdict (ins "min" ["f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- minf-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "min" ["f32"] [r "%f", r "%f", r "inc"])
    = .invalid := by decide +kernel
-- minf-kernel: STRICTER: the same with the kernel and `.f64`
example : verdict (ins "min" ["f64"] [r "%fd", r "k", r "%fd"])
    = .invalid := by decide +kernel

/-! ### Which `min` is floating-point `min`

A `min` that names `.f32` or `.f64` and no integer type. One that names an integer type is
integer `min` (9.7.1.13), which decodes as before (`Tests/Instructions/MinInt.lean`); one that
names a half-precision type and neither `.f32` nor `.f64` is half-precision `min` (9.7.4.7,
`Instructions/MinHalf.lean`), with or without the modifiers of floating-point `min`. -/

open PTX.Instructions in
example : ([["f32"], ["ftz", "NaN", "xorsign", "abs", "f32"], ["f64"], ["relu", "f32"],
      ["f16", "f32"], ["u32", "f32"], ["f16"], ["bf16x2"], ["NaN", "f16x2"], ["u32"], []].map
        fun mods => MinFloat.claims { opcode := "min", mods })
    = [true, true, true, true, true, false, false, false, false, false, false] := by
  decide +kernel
open PTX.Instructions in
example : (MinFloat.claims { opcode := "max", mods := ["f32"] },
    MinFloat.claims { opcode := "vmin", mods := ["f32"] },
    MaxFloat.claims { opcode := "min", mods := ["f32"] }) = (false, false, false) := by
  decide +kernel
-- Integer `min` keeps its forms, and floating-point `min` takes none of them.
example : (verdict (ins "min" ["u32"] [r "%r", r "%r", r "%r2"]),
    verdict (ins "min" ["relu", "s32"] [r "%s", r "%s", r "%s"]),
    verdict (ins "min" ["s16x2"] [r "%br", r "%br", r "%br"]),
    verdict (ins "min" ["u32", "f32"] [r "%r", r "%r", r "%r2"]),
    verdict (ins "min" ["relu", "f32"] [r "%f", r "%f", r "%f"]))
    = (.accepted, .accepted, .accepted, .invalid, .invalid) := by decide +kernel
-- Half precision is not taken for floating-point `min`: its forms are those of
-- `Instructions/MinHalf.lean`, and three sources are not among them.
example : (verdict (ins "min" ["f16"] [r "%fh", r "%fh", r "%fh"]),
    verdict (ins "min" ["ftz", "NaN", "f16"] [r "%fh", r "%fh", r "%fh"]),
    verdict (ins "min" ["f16x2"] [r "%hx", r "%hx", r "%hx"]),
    verdict (ins "min" ["NaN", "xorsign", "abs", "bf16x2"] [r "%br", r "%br", r "%br"]),
    verdict (ins "min" ["bf16"] [r "%bh", r "%bh", r "%bh"]),
    verdict (ins "min" ["f16"] [r "%fh", r "%fh", r "%fh", r "%fh"]))
    = (.accepted, .accepted, .accepted, .accepted, .accepted, .invalid) := by
  decide +kernel

/-! ### Versions and targets

"`min.NaN` introduced in PTX ISA version 7.0", "requires `sm_80` or higher";
"`min.xorsign.abs` introduced in PTX ISA version 7.2", "requires `sm_86` or higher"; "`min`
with three input arguments introduced in PTX ISA version 8.8", "requires `sm_100` or
higher". `min.f32` is there on every target, and `min.f64` on every one the model has. -/

def minOn (major minor sm : Nat) (mods : List String) (three : Bool := false) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "min" mods
      ([r "%f", r "%f", r "%f"] ++ (if three then [r "%f"] else []))
      , ret]] ⟨major, minor⟩ sm)).toOption.isSome

example : (minOn 7 0 75 ["f32"], minOn 7 0 75 ["ftz", "f32"], minOn 7 0 75 ["f32"] true)
    = (true, true, false) := by decide +kernel
example : (minOn 6 4 80 ["NaN", "f32"], minOn 7 0 75 ["NaN", "f32"], minOn 7 0 80 ["NaN", "f32"],
    minOn 9 2 120 ["ftz", "NaN", "f32"]) = (false, false, true, true) := by decide +kernel
example : (minOn 7 1 86 ["xorsign", "abs", "f32"], minOn 7 2 80 ["xorsign", "abs", "f32"],
    minOn 7 2 86 ["xorsign", "abs", "f32"], minOn 9 2 90 ["xorsign", "abs", "f32"])
    = (false, false, true, true) := by decide +kernel
example : (minOn 8 7 100 ["f32"] true, minOn 8 8 90 ["abs", "f32"] true,
    minOn 8 8 100 ["abs", "f32"] true, minOn 9 2 120 ["NaN", "abs", "f32"] true)
    = (false, false, true, true) := by decide +kernel
-- Three sources with `.NaN` need both: PTX 8.8 and `sm_100` for three, `sm_80` for `.NaN`.
example : (minOn 8 8 100 ["NaN", "f32"] true, minOn 8 6 100 ["NaN", "f32"] true)
    = (true, false) := by decide +kernel
-- The features are those of `min`, not of `max`: named with the opcode, after that of the type.
open PTX.Instructions in
example : (MinFloat.features ⟨true, true, true, true, f32, .bucket, .bucket, .bucket, none⟩ ++
      MinFloat.features ⟨false, false, false, false, f32, .bucket, .bucket, .bucket, some .bucket⟩).map
        (·.name)
    = [".f32", "min.NaN", "min.xorsign.abs", ".f32", "min with three input arguments"] := by
  decide +kernel


/-! ### What `min` computes

The operands and the result as encodings: `some` the bits; `none` a NaN the oracle chooses,
with `.NaN` or without (the spec gives no encoding of a single-precision canonical NaN, so the
model fixes none). `greater` is the same with the direction of `max`, beside it where the two
differ. -/

open PTX.Instructions in
/-- The encoding of a single-precision `min{.ftz}{.NaN}{.xorsign.abs | .abs}` of two or
three encodings, through `MinFloat.value`. -/
def single (ftz nan xs abs : Bool) (a b : Nat) (c : Option Nat := none) : Option Nat :=
  let f : MinFloat.Form := ⟨ftz, nan, xs, abs, f32, .bucket, .bucket, .bucket, c.map fun _ => .bucket⟩
  match MinFloat.value f ([BitVec.ofNat 32 a, BitVec.ofNat 32 b] ++ (c.map (BitVec.ofNat 32)).toList) with
  | .nan => none
  | v    => FloatFormat.binary32.encode? v

open PTX.Instructions in
/-- The same with the comparison of `max`. -/
def greater (ftz nan xs abs : Bool) (a b : Nat) (c : Option Nat := none) : Option Nat :=
  let f : MaxFloat.Form := ⟨ftz, nan, xs, abs, f32, .bucket, .bucket, .bucket, c.map fun _ => .bucket⟩
  match MaxFloat.value f ([BitVec.ofNat 32 a, BitVec.ofNat 32 b] ++ (c.map (BitVec.ofNat 32)).toList) with
  | .nan => none
  | v    => FloatFormat.binary32.encode? v

open PTX.Instructions in
/-- The same for `min.f64`. -/
def double (a b : Nat) : Option Nat :=
  let f : MinFloat.Form := ⟨false, false, false, false, f64, .bucket, .bucket, .bucket, none⟩
  match MinFloat.value f [BitVec.ofNat 64 a, BitVec.ofNat 64 b] with
  | .nan => none
  | v    => FloatFormat.binary64.encode? v

-- The lesser number; "-0.0 < +0.0 here": `-0` from `+0` and `-0` in either order, where `max`
--   gives `+0`.
example : [single false false false false 0x3f800000 0xbf800000,
    single false false false false 0xff800000 0x7f7fffff,
    single false false false false 0x00000000 0x80000000,
    single false false false false 0x80000000 0x00000000,
    single false false false false 0x00000000 0x00000000,
    single false false false false 0x80000000 0x80000000,
    single false false false false 0x7f800000 0x7f7fffff,
    greater false false false false 0x00000000 0x80000000,
    greater false false false false 0x80000000 0x00000000]
  = [some 0xbf800000, some 0xff800000, some 0x80000000, some 0x80000000, some 0x00000000,
     some 0x80000000, some 0x7f7fffff, some 0x00000000, some 0x00000000] := by decide +kernel

-- A NaN and a number: the number, also for a signalling NaN and for one of either sign; two
--   NaNs: a NaN, which the oracle chooses. With `.NaN`: a NaN where either is one, the
--   oracle's too (the device gives `0x7fffffff`).
example : [single false false false false 0x7fc00000 0xbf800000,
    single false false false false 0xbf800000 0xff800001,
    single false false false false 0x7f800001 0x00000001,
    single false false false false 0xffc00000 0x7f800000,
    single false false false false 0x7fc00000 0xff8abcde,
    single false true false false 0x7fc00000 0xbf800000,
    single false true false false 0x3f800000 0x7f800001,
    single false true false false 0x3f800000 0xbf800000,
    single false true false false 0x00000000 0x80000000]
  = [some 0xbf800000, some 0xbf800000, some 0x00000001, some 0x7f800000, none, none, none,
     some 0xbf800000, some 0x80000000] := by decide +kernel

-- `.ftz`: a subnormal source is a zero of its sign. The negative subnormal `0x80000001` and
--   `+0` give `-0` with it and the number without; the section's example `min.ftz.f32 z,z,x`
--   on `0x00400000` and `0x80000001` gives `-0`, and without `.ftz` the second; the smallest
--   normal number and the largest subnormal one give `+0` with it.
example : [single true false false false 0x80000001 0x00000000,
    single false false false false 0x80000001 0x00000000,
    single true false false false 0x00400000 0x80000001,
    single false false false false 0x00400000 0x80000001,
    single true false false false 0x00000001 0x00000000,
    single true false false false 0x00800000 0x007fffff,
    single false false false false 0x00800000 0x007fffff]
  = [some 0x80000000, some 0x80000001, some 0x80000000, some 0x80000001, some 0x00000000,
     some 0x00000000, some 0x007fffff] := by decide +kernel

-- `.xorsign.abs`: the lesser magnitude, with the exclusive or of the two signs. `-3` and
--   `2` give `-2`; `-3` and `-2` give `2`; `-0` and `+0` give `-0`. The sign bit of a NaN
--   source counts: a negative NaN and `2` give `-2`. A NaN result is a NaN, whatever the
--   signs, the oracle's, with `.NaN` and without. With `.ftz` a negative subnormal number
--   and `1` give `-0`.
example : [single false false true true 0xc0400000 0x40000000,
    single false false true true 0xc0400000 0xc0000000,
    single false false true true 0x80000000 0x00000000,
    single false false true true 0xffc00000 0x40000000,
    single false false true true 0x7fc00000 0x40000000,
    single false false true true 0xffc00000 0xff800001,
    single false true true true 0xffc00000 0x40000000,
    single true false true true 0x80000001 0x3f800000,
    greater false false true true 0xc0400000 0x40000000]
  = [some 0xc0000000, some 0x40000000, some 0x80000000, some 0xc0000000, some 0x40000000, none,
     none, some 0x80000000, some 0xc0400000] := by decide +kernel

-- Three sources: the least; a NaN only where all three are, the first two giving way to
--   the third; with `.abs` the least magnitude; with `.NaN` a NaN where any is one; `-0`
--   wherever a zero of each sign meets, in any place.
example : [single false false false false 0x3f800000 0x40000000 (some 0xc0400000),
    single false false false false 0x7fc00000 0xff800001 (some 0x00000001),
    single false false false false 0x7fc00000 0xff800001 (some 0xff800001),
    single false false false true 0xc0a00000 0x40000000 (some 0xc0400000),
    single false true false true 0xc0a00000 0x40000000 (some 0x7fc00000),
    single false false false false 0x00000000 0x00000000 (some 0x80000000),
    single false false false false 0x80000000 0x00000000 (some 0x00000000),
    single false false false true 0x80000000 0xbf800000 (some 0x3f800000),
    greater false false false false 0x80000000 0x80000000 (some 0x00000000)]
  = [some 0xc0400000, some 0x00000001, none, some 0x40000000, none, some 0x80000000,
     some 0x80000000, some 0x00000000, some 0x00000000] := by decide +kernel

-- Double precision: the same comparison, and any NaN for two NaNs.
example : [double 0x3ff0000000000000 0xc000000000000000,
    double 0x0000000000000000 0x8000000000000000,
    double 0x7ff8000000000000 0x0000000000000001,
    double 0x7ff0000000000001 0xfff0000000000000,
    double 0x7ff8000000000000 0xfff0000000000001]
  = [some 0xc000000000000000, some 0x8000000000000000, some 0x0000000000000001,
     some 0xfff0000000000000, none] := by decide +kernel

/-! ### A NaN result: the oracle chooses, with `.NaN` and without

```
0  mov.b32 %a, 0x7fc00000              // a quiet NaN
1  mov.b32 %b, 0xff800001              // a signalling NaN
2  mov.f32 %c, 0f3f800000
3  min.f32 %d, %a, %b                  // two NaNs: a NaN the oracle chooses
4  min.f32 %e, %a, %c                  // 1, and nothing is asked
5  min.NaN.f32 %d, %a, %c              // a NaN the oracle chooses
``` -/

def kernelNaN : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["b32"] [r "%a", n 0x7fc00000],
   ins "mov" ["b32"] [r "%b", n 0xff800001],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "min" ["f32"] [r "%d", r "%a", r "%b"],
   ins "min" ["f32"] [r "%e", r "%a", r "%c"],
   ins "min" ["NaN", "f32"] [r "%d", r "%a", r "%c"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the three `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 3 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨3, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's NaN is the result: the device's, or another.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc00123] 1 = some (.inr (some 0xffc00123, none, [])) := by decide +kernel
-- The second `min` has a number as result and asks nothing: the answer stays.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0x3f800000, [5])) := by
  decide +kernel
-- The third, with `.NaN`, a NaN and 1, asks the oracle as the first does: its answer is the
-- result, and the next answer stays. The device gives `0x7fffffff` there; the model takes
-- another NaN all the same (review round 1, finding 1).
example : withOracle [0xffc00123, 0x7fc00001, 5] 3
    = some (.inr (some 0x7fc00001, some 0x3f800000, [5])) := by decide +kernel
example : withOracle [0x7fffffff, 0x7fffffff] 3
    = some (.inr (some 0x7fffffff, some 0x3f800000, [])) := by decide +kernel
-- What the oracle may answer is a NaN (`MinMinFloat.behaves_exec_nan`; the step itself takes
-- any bits, and an answer that is not a NaN is no behaviour, `not_behaves_exec_nan`).
open PTX.Instructions in
example : [0x7fffffff, 0x7fc00001, 0xff800001, 0x3f800000, 0x7f800000].map
      (fun x => isNaNBits .f32 (BitVec.ofNat 32 x))
    = [true, true, true, false, false] := by decide +kernel

end PTX.Tests.Instructions.MinFloat
