module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `vmad` (9.7.20.1.3)

What the decoder of `PTXLean/Instructions/Vmad.lean` says, with one example for each probe
on `vmad` in `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the types and of 64 bits; the meaning with the negates, which the model's syntax
cannot write; where the model stops (`Vmad.outsideOf`); and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/VmadVectors.lean`, which
`scripts/probes/vmad-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Vmad

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.Vmad (Neg)

/-! ### Types and modifiers -/

-- vmad-u32-u32-u32
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vmad-s32-u32-s32
example : verdict (ins "vmad" ["s32", "u32", "s32"] [r "%s", r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmad-s32-s32-u32
example : verdict (ins "vmad" ["s32", "s32", "u32"] [r "%s", r "%s", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- vmad-s32-s32-s32
example : verdict (ins "vmad" ["s32", "s32", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmad-u32-s32-s32
example : verdict (ins "vmad" ["u32", "s32", "s32"] [r "%r", r "%s", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- vmad-s32-u32-u32
example : verdict (ins "vmad" ["s32", "u32", "u32"] [r "%s", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- vmad-po
example : verdict (ins "vmad" ["u32", "u32", "u32", "po"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vmad-sat
example : verdict (ins "vmad" ["s32", "s32", "u32", "sat"] [r "%s", r "%s", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- vmad-shr7
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr7"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vmad-shr15
example : verdict (ins "vmad" ["s32", "u32", "s32", "shr15"] [r "%s", r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmad-sat-shr7
example : verdict (ins "vmad" ["u32", "u32", "s32", "sat", "shr7"] [r "%r", r "%r", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- vmad-po-sat
example : verdict (ins "vmad" ["s32", "s32", "s32", "po", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmad-po-shr15
example : verdict (ins "vmad" ["u32", "u32", "u32", "po", "shr15"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vmad-po-sat-shr15
example : verdict (ins "vmad" ["u32", "s32", "u32", "po", "sat", "shr15"] [r "%r", r "%s", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- vmad-section-example
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr15"] [r "%r", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- vmad-shr7-before-sat: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr7", "sat"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-sat-before-po: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32", "sat", "po"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-shr15-before-po: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr15", "po"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-po-before-types: STRICTER
example : verdict (ins "vmad" ["po", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-sat-before-types: STRICTER
example : verdict (ins "vmad" ["sat", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-shr7-between-types: STRICTER
example : verdict (ins "vmad" ["u32", "shr7", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-sat-twice: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32", "sat", "sat"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-po-twice
example : verdict (ins "vmad" ["u32", "u32", "u32", "po", "po"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-shr7-shr15
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr7", "shr15"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-shr7-twice
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr7", "shr7"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-shr16
example : verdict (ins "vmad" ["u32", "u32", "u32", "shr16"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-add
example : verdict (ins "vmad" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-two-types
example : verdict (ins "vmad" ["u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-no-type
example : verdict (ins "vmad" [] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-four-types
example : verdict (ins "vmad" ["u32", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-b32
example : verdict (ins "vmad" ["b32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-u64
example : verdict (ins "vmad" ["u64", "u64", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- vmad-f32
example : verdict (ins "vmad" ["f32", "f32", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- vmad-lo
example : verdict (ins "vmad" ["u32", "u32", "u32", "lo"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-selector-modifier
example : verdict (ins "vmad" ["u32", "u32", "u32", "b0"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel

/-! ### Operands -/

-- vmad-three-operands
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vmad-five-operands
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vmad-signed-registers
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmad-bits-registers
example : verdict (ins "vmad" ["s32", "s32", "s32", "sat"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- vmad-wide-destination
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%d", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-wide-source
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%d", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-wide-c
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%bd"])
    = .invalid := by decide +kernel
-- vmad-narrow-source
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%h", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-float-source
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%f", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-float-c
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- vmad-predicate-source
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%p", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-half-pair-register: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- vmad-constant-a: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", n 1, r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-constant-b: STRICTER
example : verdict (ins "vmad" ["s32", "s32", "s32"] [r "%s", r "%s", neg 2, r "%s"])
    = .invalid := by decide +kernel
-- vmad-constant-c: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", n 3])
    = .invalid := by decide +kernel
-- vmad-constant-destination
example : verdict (ins "vmad" ["u32", "u32", "u32"] [n 1, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-component-source
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", sel "%v" 1, r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-component-c
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", sel "%vb" 1])
    = .invalid := by decide +kernel
-- vmad-component-destination
example : verdict (ins "vmad" ["u32", "u32", "u32"] [sel "%v" 0, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-bucket
example : verdict (ins "vmad" ["u32", "u32", "u32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-special-register
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- vmad-not-predicate
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", .atom (.not "%p"), r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-variable
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- vmad-function: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "inc"])
    = .invalid := by decide +kernel
-- vmad-kernel: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "k", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmad-variable-offset
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- vmad-variable-offset-c: STRICTER
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel

/-! ### Guards -/

-- vmad-guard
example : verdict (ins "vmad" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- vmad-guard-negated
example : verdict (ins "vmad" ["s32", "u32", "s32", "po", "sat", "shr7"] [r "%s", r "%r", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- vmad-guard-component
example : verdict (ins "vmad" ["u32", "u32", "u32"] [sel "%w" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

`a` and `b` extended by their types and multiplied; `c` extended by `signedFinal` (`.atype`
or `.btype` is `.s32`); 1 more with `.po`; with `.scale` the shift towards minus infinity; the
low 64 bits read by `signedFinal`; with `.sat` the clamp by `signedFinal`, whatever `.dtype`
is; the low 32 bits. -/

/-- `vmad.dt.ta.tb{.po}{.sat}` shifted by `k`, of `a`, `b`, `c`, with the negates `ng`, as a
number. -/
def v (dt ta tb : DataType) (po sat : Bool) (k : Nat) (a b c : Nat) (ng : Neg := Neg.none) :
    Nat :=
  (PTX.Instructions.Vmad.valueOf dt ta tb po sat k ng (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)).toNat

/-- Whether the device differs from the section for these sources (`Vmad.outsideOf`). -/
def stops (dt ta tb : DataType) (po sat : Bool) (k : Nat) (a b c : Nat) : Bool :=
  PTX.Instructions.Vmad.outsideOf dt ta tb po sat k (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)

/-- Whether the text and the pseudocode give two answers (`Vmad.twoReadings`). -/
def two (dt ta tb : DataType) (po sat : Bool) (k : Nat) (a b c : Nat) (ng : Neg) : Bool :=
  PTX.Instructions.Vmad.twoReadings dt ta tb po sat k ng (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)

-- Each source by its own type: `0xffffffff * 2 + 1` is `2^33 - 1` with `.u32` and -1 with
-- `.s32` (the same low 32 bits); shifted by 15, `(2^32 - 1)^2 + 2^32 - 1` and `1 - 1`; by 7,
-- `2^33 - 2` with `.u32` and -2 with `.s32`.
example : (v u32 u32 u32 false false 0 0xFFFFFFFF 2 1, v s32 s32 s32 false false 0 0xFFFFFFFF 2 1,
    v u32 u32 u32 false false 15 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF,
    v s32 s32 s32 false false 15 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF,
    v u32 u32 s32 false false 7 0xFFFFFFFF 2 0, v s32 s32 u32 false false 7 0xFFFFFFFF 2 0)
    = (0xFFFFFFFF, 0xFFFFFFFF, 0xFFFE0000, 0, 0x3FFFFFF, 0xFFFFFFFF) := by decide +kernel

-- `c` by `signedFinal`, not by `.dtype`: zero-extended with two `.u32` sources, sign-extended
-- with a `.s32` source, whatever `.dtype` is.
example : (v u32 u32 u32 false true 0 0 0 0xFFFFFFFF, v u32 s32 u32 false true 0 0 0 0xFFFFFFFF,
    v s32 u32 u32 false false 15 0 0 0x80000000, v s32 u32 s32 false false 15 0 0 0x80000000)
    = (0xFFFFFFFF, 0xFFFFFFFF, 0x10000, 0xFFFF0000) := by decide +kernel

-- `.po`: 1 more, before the shift.
example : (v u32 u32 u32 true false 0 3 5 7, v u32 u32 u32 true false 7 0x7F 1 0,
    v u32 u32 u32 false false 7 0x7F 1 0, v s32 s32 s32 true false 15 0xFFFFFFFF 1 0,
    v s32 s32 s32 false false 15 0xFFFFFFFF 1 0)
    = (0x17, 1, 0, 0, 0xFFFFFFFF) := by decide +kernel

-- `.sat` by the sign of the final result: `0x7fffffff^2` is above `U32_MAX` and `S32_MAX`;
-- `(2^32 - 1) * -2^31 - 2^31` is `-2^63`; -1 as `.s32` times 1 is negative, and `.dtype =
-- .u32` does not make it unsigned; `.po` with the sum above `S32_MAX` after the shift.
example : (v u32 u32 u32 false true 0 0x7FFFFFFF 0x7FFFFFFF 0, v u32 s32 s32 false true 0 0x7FFFFFFF 0x7FFFFFFF 0,
    v s32 u32 s32 false true 0 0xFFFFFFFF 0x80000000 0x80000000, v u32 s32 s32 false true 0 0xFFFFFFFF 1 0,
    v u32 u32 u32 false true 0 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF, v s32 s32 s32 true true 7 0x80000000 0x80000000 0x7FFFFFFF)
    = (0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF) := by decide +kernel

-- At the edges of 64 bits: the largest sum, `2^64 - 2^32 + 1` with `.po`, shifted and not;
-- the smallest, `-2^63`, shifted, with and without `.sat`; the largest unsigned, saturated.
example : (v u32 u32 u32 true false 15 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF,
    v u32 u32 u32 true false 0 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF,
    v s32 u32 s32 false false 15 0xFFFFFFFF 0x80000000 0x80000000,
    v s32 u32 s32 false true 15 0xFFFFFFFF 0x80000000 0x80000000,
    v u32 u32 u32 false true 15 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF)
    = (0xFFFE0000, 1, 0, 0x80000000, 0xFFFFFFFF) := by decide +kernel

-- The examples of the section without their selectors: `vmad.u32.u32.u32.shr15 r0, r1, r2,
-- r3` of `0xffff`, `0xffff` and `0x1234`; and `vmad.s32.s32.u32.sat r0, r1, r2, -r3` (a negate,
-- outside this version) of `0x12345678`, `0x100`, `0x64`.
example : (v u32 u32 u32 false false 15 0xFFFF 0xFFFF 0x1234,
    v s32 s32 u32 false true 0 0x12345678 0x100 0x64 ⟨false, false, true⟩)
    = (0x1FFFC, 0x7FFFFFFF) := by decide +kernel

/-! ### The negates

Outside this version: the model's syntax has no negated register. The rules of the text are
stated all the same, and checked here. -/

-- The combinations the section supports: at most one of `(a*b)` and `c` negated, and none
-- with `.po`; `-a, -b` is the product not negated.
example : ([Neg.none, ⟨true, false, false⟩, ⟨false, true, false⟩, ⟨false, false, true⟩,
      ⟨true, true, false⟩, ⟨true, true, true⟩, ⟨true, false, true⟩, ⟨false, true, true⟩].map
      (PTX.Instructions.Vmad.Neg.supported false),
    [Neg.none, ⟨true, false, false⟩, ⟨false, false, true⟩, ⟨true, true, false⟩].map
      (PTX.Instructions.Vmad.Neg.supported true))
    = ([true, true, true, true, true, true, false, false], [true, false, false, false]) := by
  decide +kernel

-- `signedFinal`: unsigned only with two `.u32` sources and neither `(a*b)` nor `c` negated.
example : [PTX.Instructions.Vmad.signedFinal u32 u32 Neg.none,
    PTX.Instructions.Vmad.signedFinal u32 u32 ⟨true, true, false⟩,
    PTX.Instructions.Vmad.signedFinal u32 u32 ⟨true, false, false⟩,
    PTX.Instructions.Vmad.signedFinal u32 u32 ⟨false, false, true⟩,
    PTX.Instructions.Vmad.signedFinal s32 u32 Neg.none,
    PTX.Instructions.Vmad.signedFinal u32 s32 Neg.none]
    = [false, false, true, true, true, true] := by decide +kernel

-- `3 * 5` and `7` with each negate: `-15 + 7`, `-15 + 7`, `15 + 7`, `15 - 7`, `15 - 7`; with
-- `.sat`, `-8` signed and `22` unsigned; `-(0x10000 * 0x10000)` ... `2^32 - 0x7fffffff` shifted.
example : [v u32 u32 u32 false false 0 3 5 7 ⟨true, false, false⟩,
    v u32 u32 u32 false false 0 3 5 7 ⟨false, true, false⟩,
    v u32 u32 u32 false false 0 3 5 7 ⟨true, true, false⟩,
    v u32 u32 u32 false false 0 3 5 7 ⟨false, false, true⟩,
    v u32 u32 u32 false false 0 3 5 7 ⟨true, true, true⟩,
    v u32 u32 u32 false true 0 3 5 7 ⟨true, false, false⟩,
    v u32 u32 u32 false true 0 3 5 7 ⟨true, true, false⟩,
    v s32 u32 u32 false true 7 0x10000 0x10000 0x7FFFFFFF ⟨false, false, true⟩]
    = [0xFFFFFFF8, 0xFFFFFFF8, 0x16, 8, 8, 0xFFFFFFF8, 0x16, 0x1000000] := by decide +kernel

-- Where the text and the pseudocode differ, the section gives two answers: `(u32 * u32) -
-- u32` with `c` from `2^31` on, where it changes the result (with `.sat` or a shift, not in
-- the low 32 bits alone), and a sum outside 64 bits with `.sat`, without a shift.
example : [two u32 u32 u32 false true 0 1 1 0x80000000 ⟨false, false, true⟩,
    two u32 u32 u32 false false 7 0 0 0x80000000 ⟨false, false, true⟩,
    two u32 u32 u32 false false 0 0 0 0x80000000 ⟨false, false, true⟩,
    two u32 u32 u32 false true 0 1 1 0x7FFFFFFF ⟨false, false, true⟩,
    two u32 u32 u32 false true 0 0xFFFFFFFF 0xFFFFFFFF 0x80000000 ⟨true, false, false⟩,
    two u32 u32 u32 false true 7 0xFFFFFFFF 0xFFFFFFFF 0x80000000 ⟨true, false, false⟩,
    two u32 u32 u32 false true 0 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF ⟨false, false, true⟩,
    two s32 s32 u32 false true 0 0x12345678 0x100 0x64 ⟨false, false, true⟩]
    = [true, true, false, false, true, false, true, false] := by decide +kernel

-- Without a negate the two readings agree, here at the edges.
example : [two u32 u32 u32 true true 0 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF Neg.none,
    two u32 u32 u32 false true 15 0xFFFFFFFF 0xFFFFFFFF 0x80000000 Neg.none,
    two s32 u32 s32 false true 0 0xFFFFFFFF 0x80000000 0x80000000 Neg.none,
    two s32 s32 s32 true true 7 0x80000000 0x80000000 0x7FFFFFFF Neg.none]
    = [false, false, false, false] := by decide +kernel

/-! ### Where the model stops

Where the device differs from the section (`Vmad.outsideOf`: what the device computes,
`Vmad.deviceOf`, with every source sign-extended, differs from it): the cases of `BOUNDARY`
in `scripts/probes/vmad.py`, on each side of each edge. -/

example : [stops u32 u32 u32 false true 0 0x7fffffff 0x7fffffff 0x0,
    stops u32 u32 u32 false true 0 0x7fffffff 0x2 0x7fffffff,
    stops u32 u32 u32 false true 0 0x0 0x0 0x7fffffff,
    stops u32 u32 u32 false true 0 0x0 0x0 0x80000000,
    stops u32 u32 u32 false true 0 0x1 0x80000000 0x0,
    stops u32 u32 u32 false false 0 0xffffffff 0xffffffff 0xffffffff,
    stops u32 u32 u32 false false 15 0x1 0x7fffffff 0x0,
    stops u32 u32 u32 false false 15 0x1 0x80000000 0x0,
    stops u32 u32 u32 true false 15 0x7fffffff 0x7fffffff 0x7fffffff,
    stops u32 u32 u32 true false 15 0xffffffff 0xffffffff 0xffffffff]
    = [false, false, false, true, true, false, false, true, false, true] := by decide +kernel

example : [stops s32 s32 u32 false false 7 0x1 0x7fffffff 0x0,
    stops s32 s32 u32 false false 7 0x1 0x80000000 0x0,
    stops s32 s32 u32 false false 7 0xffffffff 0x7fffffff 0x80000000,
    stops s32 s32 s32 true true 7 0x80000000 0x80000000 0x7fffffff,
    stops s32 s32 s32 false true 0 0x80000000 0x7fffffff 0x80000000,
    stops u32 s32 s32 false true 15 0x80000000 0x80000000 0x7fffffff,
    stops s32 u32 s32 false true 0 0xffffffff 0x80000000 0x80000000,
    stops s32 u32 s32 false true 0 0x7fffffff 0x80000000 0x80000000,
    stops u32 s32 u32 true true 15 0x80000000 0x7fffffff 0xffffffff]
    = [false, true, false, false, false, false, true, false, false] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, 0x7fffffff
2  vmad.u32.u32.u32 %c, %a, %a, %a              // (2^32 - 1) * 2^32: 0
3  vmad.s32.s32.s32.sat %d, %b, %b, %b          // clamped: 0x7fffffff
4  vmad.u32.u32.s32.po.shr15 %e, %b, %b, %b     // (2^62 - 2^31 + 1) >> 15: 0xffff0000
5  setp.ne.u32 %q, %c, 0                        // false
6  @%q vmad.u32.u32.u32.shr7 %a, %b, %b, %b     // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg u32 "%c", reg s32 "%d", reg b32 "%e", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", n 0x7fffffff],
   ins "vmad" ["u32", "u32", "u32"] [r "%c", r "%a", r "%a", r "%a"],
   ins "vmad" ["s32", "s32", "s32", "sat"] [r "%d", r "%b", r "%b", r "%b"],
   ins "vmad" ["u32", "u32", "s32", "po", "shr15"] [r "%e", r "%b", r "%b", r "%b"],
   ins "setp" ["ne", "u32"] [r "%q", r "%c", n 0],
   ins "vmad" ["u32", "u32", "u32", "shr7"] [r "%a", r "%b", r "%b", r "%b"] (gd "%q")]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 4 (`%a` to `%e`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 5).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, s32, u32, s32, b32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0xffffffff, some 0x7fffffff, some 0, some 0x7fffffff,
    some 0xffff0000] := by
  decide +kernel

end PTX.Tests.Instructions.Vmad
