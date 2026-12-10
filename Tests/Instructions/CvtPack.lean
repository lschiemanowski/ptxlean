module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cvt.pack` (9.7.10.25)

What the decoder of `PTXLean/Instructions/CvtPack.lean` says, with one example for each probe
on `cvt.pack` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
examples of the section and the edges of the types; when the instruction is there; and a
kernel, stepped.

What the device gives for the forms, at each pair of 61 values at the edges of the types, is
in `Tests/Instructions/CvtPackVectors.lean`, which `scripts/probes/cvt-pack-vectors.py`
writes.
-/

namespace PTX.Tests.Instructions.CvtPack

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The decoder -/

-- cvtpack-u16
example : verdict (ins "cvt" ["pack", "sat", "u16", "s32"] [r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- cvtpack-s16
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- cvtpack-u8
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-s8
example : verdict (ins "cvt" ["pack", "sat", "s8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-u4
example : verdict (ins "cvt" ["pack", "sat", "u4", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-s4
example : verdict (ins "cvt" ["pack", "sat", "s4", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-u2
example : verdict (ins "cvt" ["pack", "sat", "u2", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-s2
example : verdict (ins "cvt" ["pack", "sat", "s2", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-example-s16
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- cvtpack-example-u8-zero
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%r2", r "%r", n 0])
    = .accepted := by decide +kernel
-- cvtpack-no-sat
example : verdict (ins "cvt" ["pack", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-sat-first
example : verdict (ins "cvt" ["sat", "pack", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-sat-after-type: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "s16", "sat", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-sat-twice: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "sat", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-pack-twice
example : verdict (ins "cvt" ["pack", "pack", "sat", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-types-swapped
example : verdict (ins "cvt" ["pack", "sat", "s32", "s16"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-u32
example : verdict (ins "cvt" ["pack", "sat", "u32", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-b16
example : verdict (ins "cvt" ["pack", "sat", "b16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-s32-u32
example : verdict (ins "cvt" ["pack", "sat", "s16", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- cvtpack-f16
example : verdict (ins "cvt" ["pack", "sat", "f16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-s16-ctype
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-u8-no-ctype
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-u8-ctype-u32
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "u32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-u8-ctype-twice
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-u8-types-swapped
example : verdict (ins "cvt" ["pack", "sat", "u8", "b32", "s32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-no-type
example : verdict (ins "cvt" ["pack", "sat"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-rounding
example : verdict (ins "cvt" ["pack", "rn", "sat", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-ftz
example : verdict (ins "cvt" ["pack", "sat", "ftz", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-relu
example : verdict (ins "cvt" ["pack", "sat", "relu", "s16", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-s16-four-operands
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-u8-three-operands
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-two-operands
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-registers-u32
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- cvtpack-registers-b32
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-destination-s32
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%s", r "%s", r "%s", r "%br"])
    = .accepted := by decide +kernel
-- cvtpack-destination-64: a destination of more than 32 bits (D37)
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%d", r "%s", r "%s"])
    = .undefined := by decide +kernel
-- cvtpack-destination-b64: the same (D37)
example : verdict (ins "cvt" ["pack", "sat", "u4", "s32", "b32"] [r "%bd", r "%s", r "%s", r "%br"])
    = .undefined := by decide +kernel
-- cvtpack-destination-b128: the same (D37)
example : verdict (ins "cvt" ["pack", "sat", "s8", "s32", "b32"] [r "%q", r "%s", r "%s", r "%br"])
    = .undefined := by decide +kernel
-- cvtpack-destination-16
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%h", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-b16
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%bh", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-f32
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%f", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-f64
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%fd", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-half-pair: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%hx", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-pred
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-bucket
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [.atom .bucket, r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-constant
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [n 1, r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-destination-component
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [sel "%v" 1, r "%s", r "%s"])
    = .accepted := by decide +kernel
-- cvtpack-destination-vector
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%v", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-64
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- cvtpack-source-b128: a `.b128` register as `a` (D38)
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%q", r "%s"])
    = .undefined := by decide +kernel
-- cvtpack-source-b128-b: as `b` of `.s16`, where no operand follows it, read as its low 32 bits
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s", r "%q"])
    = .accepted := by decide +kernel
-- cvtpack-u8-source-b128-b: as `b` of a form with `c` (D38)
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%q", r "%br"])
    = .undefined := by decide +kernel
-- cvtpack-source-16
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%h", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-8
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s", r "%b"])
    = .invalid := by decide +kernel
-- cvtpack-source-f32
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%f", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-half-pair: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%hx", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-pred
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%p", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-components
example : verdict (ins "cvt" ["pack", "sat", "s8", "s32", "b32"] [r "%r", sel "%v" 0, sel "%v" 3, sel "%v" 2])
    = .accepted := by decide +kernel
-- cvtpack-source-vector
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%v", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-constants
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", n 5, neg 7])
    = .accepted := by decide +kernel
-- cvtpack-source-constant-33
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", n 0x1ffffffff, r "%s"])
    = .accepted := by decide +kernel
-- cvtpack-source-float-constant
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", .const (.f32Bits 0x3F800000), r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-decimal
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", dec 1.5, r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-sreg
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", .atom (.ident "%tid" (some 0)), r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-sreg-c
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%laneid"])
    = .invalid := by decide +kernel
-- cvtpack-source-variable
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "g", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-variable-offset: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", .atom (.sum "g" (.int 4)), r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-function: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s", r "inc"])
    = .invalid := by decide +kernel
-- cvtpack-source-kernel: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "k", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-pred-modifier: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "u16", "pred", "s32"] [r "%r", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-source-not
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", .atom (.not "%p"), r "%s"])
    = .invalid := by decide +kernel
-- cvtpack-c-u32
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- cvtpack-c-s32
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- cvtpack-c-f32
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%f"])
    = .accepted := by decide +kernel
-- cvtpack-c-64
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%d"])
    = .accepted := by decide +kernel
-- cvtpack-c-f64
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%fd"])
    = .accepted := by decide +kernel
-- cvtpack-c-half-pair
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%hx"])
    = .accepted := by decide +kernel
-- cvtpack-c-b128: read as its low 32 bits, as the section says
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%q"])
    = .accepted := by decide +kernel
-- cvtpack-c-16
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%h"])
    = .invalid := by decide +kernel
-- cvtpack-c-pred
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", r "%p"])
    = .invalid := by decide +kernel
-- cvtpack-c-component
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", sel "%vf" 1])
    = .accepted := by decide +kernel
-- cvtpack-c-constant
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", n 0xffffffff])
    = .accepted := by decide +kernel
-- cvtpack-c-constant-negative
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", neg 1])
    = .accepted := by decide +kernel
-- cvtpack-c-constant-33
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", n 0x1ffffffff])
    = .accepted := by decide +kernel
-- cvtpack-c-float-constant
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- cvtpack-c-decimal
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", dec 1.5])
    = .invalid := by decide +kernel
-- cvtpack-c-double-constant
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", .const (.f64Bits 0x3FF0000000000000)])
    = .invalid := by decide +kernel
-- cvtpack-c-variable-offset: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "sat", "u8", "s32", "b32"] [r "%r", r "%s", r "%s", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- cvtpack-u8-sat-last: STRICTER, `ptxas` takes it
example : verdict (ins "cvt" ["pack", "u8", "s32", "b32", "sat"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-sat-before-pack-u4
example : verdict (ins "cvt" ["sat", "pack", "u4", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"])
    = .invalid := by decide +kernel
-- cvtpack-guard
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [r "%r", r "%s", r "%s"] (gd "%p"))
    = .accepted := by decide +kernel
-- cvtpack-guard-negated
example : verdict (ins "cvt" ["pack", "sat", "u2", "s32", "b32"] [r "%r", r "%s", r "%s", r "%br"] (gd "%p" true))
    = .accepted := by decide +kernel
-- cvtpack-guard-component: a guarded write to a component of a vector register (D1)
example : verdict (ins "cvt" ["pack", "sat", "s16", "s32"] [sel "%v" 1, r "%s", r "%s"] (gd "%p"))
    = .undefined := by decide +kernel

/-! ### What the forms compute

`CvtPack.value t a b c`: `b` limited to the range of `t` in the low `size` bits, `a` limited in
the next `size`, and `c` above them. The cases of `scripts/probes/cvt-pack.py` with `a` = -300,
`b` = 70000, `c` = `0xdeadbeef`, as the device gave them. -/

open PTX.Instructions in
example : [CvtPack.value u16 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef,
    CvtPack.value s16 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef,
    CvtPack.value u8 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef,
    CvtPack.value s8 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef,
    CvtPack.value u4 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef,
    CvtPack.value s4 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef,
    CvtPack.value u2 (BitVec.ofInt 32 (-300)) 70000 0xffffffff,
    CvtPack.value s2 (BitVec.ofInt 32 (-300)) 70000 0xdeadbeef]
    = [0x0000ffff, 0xfed47fff, 0xbeef00ff, 0xbeef807f, 0xadbeef0f, 0xadbeef87, 0xfffffff3,
       0xeadbeef9] := by decide +kernel

-- A source below `MIN` is limited to `MIN` (the Description; the semantics block read
-- literally would pack the low bits of -300, `0xd4`, and the device does not).
open PTX.Instructions in
example : (CvtPack.value u8 (BitVec.ofInt 32 (-300)) 0 0,
    CvtPack.value s4 (BitVec.ofInt 32 (-9)) (BitVec.ofInt 32 (-8)) 0,
    CvtPack.value u16 (BitVec.ofInt 32 (-1)) 0x10000 0,
    CvtPack.value s16 0x80000000 0x7fffffff 0)
    = (0x0000, 0x88, 0x0000ffff, 0x80007fff) := by decide +kernel

-- The limits themselves, and within them the values as they are.
open PTX.Instructions in
example : (CvtPack.value s2 1 (BitVec.ofInt 32 (-2)) 0, CvtPack.value u2 3 4 0,
    CvtPack.value s8 (BitVec.ofInt 32 (-128)) 127 0x1, CvtPack.value u4 15 16 0x10000000)
    = (0x6, 0xf, 0x1807f, 0x000000ff) := by decide +kernel

-- The examples of the section: `cvt.pack.sat.u8.s32.b32 %r4, %r5, %r6, 0;` and then
-- `cvt.pack.sat.u8.s32.b32 %r7, %r8, %r9, %r4;`, "%r7 = { %r5, %r6, %r8, %r9 }" (from the
-- high byte), here with 5, 6, 8, 9.
open PTX.Instructions in
example : (CvtPack.value u8 5 6 0, CvtPack.value u8 8 9 (CvtPack.value u8 5 6 0))
    = (0x0506, 0x05060809) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 6.5", "Requires `sm_72` or higher", "Sub byte types
(.u4/.s4 and .u2/.s2) requires `sm_75` or higher". -/

open PTX.Instructions in
example : (CvtPack.features ⟨u16, .bucket, .bucket, .bucket, none⟩,
    CvtPack.features ⟨s8, .bucket, .bucket, .bucket, some .bucket⟩,
    CvtPack.features ⟨u4, .bucket, .bucket, .bucket, some .bucket⟩,
    CvtPack.features ⟨s2, .bucket, .bucket, .bucket, some .bucket⟩)
    = ([CvtPack.feature], [CvtPack.feature], [CvtPack.feature, CvtPack.subByteFeature],
       [CvtPack.feature, CvtPack.subByteFeature]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨6, 4⟩, ⟨75, .base⟩), (⟨6, 5⟩, ⟨70, .base⟩), (⟨6, 5⟩, ⟨72, .base⟩),
      (⟨6, 5⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map
      (there PTX.Instructions.CvtPack.feature))
    = [false, false, true, true, true] := by decide +kernel
example : ([(⟨6, 4⟩, ⟨75, .base⟩), (⟨6, 5⟩, ⟨72, .base⟩), (⟨6, 5⟩, ⟨75, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩)].map
      (there PTX.Instructions.CvtPack.subByteFeature))
    = [false, false, true, true] := by decide +kernel

/-! ### A kernel, stepped

```
0  mov.s32 %a, -300
1  mov.s32 %b, 70000
2  mov.b32 %c, 0xdeadbeef
3  cvt.pack.sat.s8.s32.b32 %d, %a, %b, %c      // 0xbeef807f
4  cvt.pack.sat.u16.s32 %e, %a, %b             // 0x0000ffff
5  mov.b32 %w, -1
6  cvt.pack.sat.s16.s32 %w, %b, %a             // 0x7ffffed4
7  cvt.pack.sat.u2.s32.b32 %d, %d, %a, %c      // %d is negative: 0xeadbeef0
```
-/

def regs : List Stmt :=
  [reg s32 "%a", reg s32 "%b", reg b32 "%c", reg u32 "%d", reg u32 "%e", reg b32 "%w"]

def body : List Stmt :=
  [ins "mov" ["s32"] [r "%a", neg 300], ins "mov" ["s32"] [r "%b", n 70000],
   ins "mov" ["b32"] [r "%c", n 0xdeadbeef],
   ins "cvt" ["pack", "sat", "s8", "s32", "b32"] [r "%d", r "%a", r "%b", r "%c"],
   ins "cvt" ["pack", "sat", "u16", "s32"] [r "%e", r "%a", r "%b"],
   ins "mov" ["b32"] [r "%w", n 0xffffffff],
   ins "cvt" ["pack", "sat", "s16", "s32"] [r "%w", r "%b", r "%a"],
   ins "cvt" ["pack", "sat", "u2", "s32", "b32"] [r "%d", r "%d", r "%a", r "%c"]]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers `%c` to `%w` after the body, run by one thread; nothing if the module is
not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      [(2, b32), (3, u32), (4, u32), (5, b32)].map fun (k, t) =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨k, ⟨t, 1⟩⟩).map BitVec.toNat

example : results = some [some 0xdeadbeef, some 0xeadbeef0, some 0x0000ffff,
    some 0x7ffffed4] := by
  decide +kernel

end PTX.Tests.Instructions.CvtPack
