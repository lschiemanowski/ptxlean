module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for integer `add`

What the decoder of `PTXLean/Instructions/Add.lean` says, with one example for each probe
on `add` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and what `.sat` computes.
-/

namespace PTX.Tests.Instructions.Add

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

-- add-u32
example : verdict (ins "add" ["u32"] [r "%r", r "%r", r "%r2"]) = .accepted := by decide +kernel
-- add-s64
example : verdict (ins "add" ["s64"] [r "%d", r "%d", n 1]) = .accepted := by decide +kernel
-- add-u8
example : verdict (ins "add" ["u8"] [r "%b", r "%b", r "%b"]) = .invalid := by decide +kernel
-- add-bits-type
example : verdict (ins "add" ["b32"] [r "%br", r "%br", r "%br"]) = .invalid := by decide +kernel
-- add-pred
example : verdict (ins "add" ["pred"] [r "%p", r "%p", r "%p2"]) = .invalid := by decide +kernel
-- add-sat-s32
example : verdict (ins "add" ["sat", "s32"] [r "%s", r "%s", n 1]) = .accepted := by decide +kernel
-- add-s32-sat: modifiers come in any order.
example : verdict (ins "add" ["s32", "sat"] [r "%s", r "%s", n 1]) = .accepted := by decide +kernel
-- add-sat-constants: DEVICE: D14. Assembled without the optimizer, the device does not
--   give the limited sum where the first of two constants is `-2^31`.
example : verdict (ins "add" ["sat", "s32"] [r "%s", neg 2147483648, n 1]) = .undefined := by
  decide +kernel
example : verdict (ins "add" ["sat", "s32"] [r "%s", n 5, n 7]) = .undefined := by decide +kernel
-- Review round 1: the pair of `scripts/probes/add-sat-constants.py` that gives 1 at `-O0`,
--   also a case of `scripts/probes/add.py`.
example : verdict (ins "add" ["sat", "s32"] [r "%s", neg 2147483648, neg 2147483647])
    = .undefined := by decide +kernel
-- add-sat-constant-first: with a register as either source it is defined, and so is the
--   unsigned form with two constants.
example : verdict (ins "add" ["sat", "s32"] [r "%s", neg 2147483648, r "%s"]) = .accepted := by
  decide +kernel
example : verdict (ins "add" ["sat", "u32"] [r "%r", n 5, n 7]) = .accepted := by decide +kernel
-- add-sat-s16
example : verdict (ins "add" ["sat", "s16"] [r "%sh", r "%sh", n 1]) = .invalid := by decide +kernel
-- add-sat-s64
example : verdict (ins "add" ["sat", "s64"] [r "%d", r "%d", n 1]) = .invalid := by decide +kernel
-- add-sat-u32: TARGET (PTX 9.2, on `sm_107f` and `sm_120f` and higher in their families;
--   `ptxas` rejects it for `sm_120`). The decoder accepts it; the feature table decides,
--   as below for add-sat-u32-family, add-sat-u32-arch, add-sat-u32-higher and
--   add-sat-u32-other-family.
example : verdict (ins "add" ["sat", "u32"] [r "%r", r "%r", n 1]) = .accepted := by decide +kernel
-- add-sat-u32-modifier-last
example : verdict (ins "add" ["u32", "sat"] [r "%r", r "%r", r "%r2"]) = .accepted := by
  decide +kernel
-- add-sat-u16
example : verdict (ins "add" ["sat", "u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- add-sat-u64
example : verdict (ins "add" ["sat", "u64"] [r "%d", r "%d", r "%d"]) = .invalid := by decide +kernel
-- add-sat-u32-component: DEVICE: D2
example : verdict (ins "add" ["sat", "u32"] [sel "%v" 0, r "%r", r "%r2"]) = .undefined := by
  decide +kernel
-- add-f32: without a rounding modifier, the assembler may fuse it (`Tests/Instructions/Mul.lean`)
example : verdict (ins "add" ["f32"] [r "%f", r "%f", r "%f"]) = .accepted := by decide +kernel
-- add-rounded: floating-point `add` (`Tests/Instructions/AddFloat.lean`)
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%f"]) = .accepted := by decide +kernel
-- add-packed
example : verdict (ins "add" ["u16x2"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- add-bits-register: a `.b32` register goes with every 32-bit type.
example : verdict (ins "add" ["u32"] [r "%br", r "%br", r "%r"]) = .accepted := by decide +kernel
-- add-signed-unsigned
example : verdict (ins "add" ["s32"] [r "%r", r "%r", r "%s"]) = .accepted := by decide +kernel
-- add-constants
example : verdict (ins "add" ["u32"] [r "%r", n 1, n 2]) = .accepted := by decide +kernel
-- add-negative-constant
example : verdict (ins "add" ["u16"] [r "%h", r "%h", neg 1]) = .accepted := by decide +kernel
-- add-constant-too-big: a constant is cut to the type.
example : verdict (ins "add" ["u16"] [r "%h", r "%h", n 70000]) = .accepted := by decide +kernel
-- add-component-source
example : verdict (ins "add" ["u32"] [r "%r", sel "%v" 0, sel "%v" 1]) = .accepted := by decide +kernel
-- add-component-destination
example : verdict (ins "add" ["u32"] [sel "%v" 0, r "%r", r "%r2"]) = .accepted := by decide +kernel
-- add-wider-source
example : verdict (ins "add" ["u32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- add-wider-destination
example : verdict (ins "add" ["u32"] [r "%d", r "%r", r "%r"]) = .invalid := by decide +kernel
-- add-float-constant
example : verdict (ins "add" ["u32"] [r "%r", r "%r", dec 1]) = .invalid := by decide +kernel
-- add-bucket
example : verdict (ins "add" ["u32"] [.atom .bucket, r "%r", r "%r"]) = .invalid := by decide +kernel
-- add-special-register
example : verdict (ins "add" ["u32"] [r "%r", r "%r", r "%laneid"]) = .invalid := by decide +kernel
-- guard-negated
example : verdict (ins "add" ["u32"] [r "%r", r "%r", n 1] (gd "%p" true)) = .accepted := by
  decide +kernel
-- guard-component-add: DEVICE
example : verdict (ins "add" ["u32"] [sel "%v" 1, r "%r", n 1] (gd "%p")) = .undefined := by
  decide +kernel
-- sat-component: DEVICE. The device does not limit the sum.
example : verdict (ins "add" ["sat", "s32"] [sel "%v" 1, r "%s", n 1]) = .undefined := by
  decide +kernel

/-! ### Saturating addition -/

-- The sum of two signed numbers, limited to the range of the type (9.7.1.1).
example : PTX.Instructions.Add.satAdd (0x7fffffff : BitVec 32) 5 = 0x7fffffff := by decide +kernel
example : PTX.Instructions.Add.satAdd (0x80000000 : BitVec 32) 0xffffffff = 0x80000000 := by decide +kernel
example : PTX.Instructions.Add.satAdd (0x7fffffff : BitVec 32) 0x80000004 = 3 := by decide +kernel
example : PTX.Instructions.Add.satAdd (5 : BitVec 32) 0xfffffffe = 3 := by decide +kernel

/-! `add.sat.u32`: the sum of the two unsigned numbers, limited to `2^32 - 1`. The values
are those of `scripts/probes/add-sat-u32.ptx`, as an RTX 5090 gave them. -/

open PTX.Instructions.Add in
example : (satAddU (0xfffffff0 : BitVec 32) 0x20, satAddU (5 : BitVec 32) 7,
    satAddU (0xfffffff0 : BitVec 32) 15, satAddU (0xfffffff0 : BitVec 32) 16,
    satAddU (0xfffffff0 : BitVec 32) 0xffffffff, satAddU (0xfffffff0 : BitVec 32) 0xfffffff0)
    = (0xffffffff, 12, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff) := by decide +kernel

/-- The value of `add.sat.t` for two numbers. -/
def satValue (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.Add.value ⟨t, true, .bucket, .bucket, .bucket⟩ x y

-- The same bits are limited as signed numbers by `.s32` and as unsigned ones by `.u32`.
example : (satValue s32 (0x7fffffff : BitVec 32) 5, satValue u32 (0x7fffffff : BitVec 32) 5)
    = (0x7fffffff, 0x80000004) := by decide +kernel
example : (satValue s32 (0xfffffff0 : BitVec 32) 0x20, satValue u32 (0xfffffff0 : BitVec 32) 0x20)
    = (0x10, 0xffffffff) := by decide +kernel

/-! ### Availability of `add.sat.u32`

From PTX 9.2, on `sm_107f` or higher in its family and `sm_120f` or higher in its family
(9.7.1.1). An architecture-specific target has the features of its family
(`TargetRule.family`), as `ptxas` has it: `sm_120a` takes the form, `sm_120` and `sm_100f`
do not. -/

def tableSat : FeatureTable := fun f =>
  if f == PTX.Instructions.Add.satU32Feature then
    some [{ since := ⟨9, 2⟩, rule := .family 107 }, { since := ⟨9, 2⟩, rule := .family 120 }]
  else table f

def satOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (check tableSat PTX.Instructions.decoder
    { modOf [kernel [reg u32 "%r", reg s32 "%s", ins "add" mods [r "%r", r "%r", n 1], ret]]
        version with target := { arch } }).toOption.isSome

-- add-sat-u32-family, add-sat-u32-arch, add-sat-u32-higher
example : (satOn ⟨9, 2⟩ ⟨120, .f⟩ ["sat", "u32"], satOn ⟨9, 2⟩ ⟨120, .a⟩ ["sat", "u32"],
    satOn ⟨9, 2⟩ ⟨121, .f⟩ ["sat", "u32"]) = (true, true, true) := by decide +kernel
-- add-sat-u32 on `sm_120`, add-sat-u32-other-family, and before PTX 9.2
example : (satOn ⟨9, 2⟩ ⟨120, .base⟩ ["sat", "u32"], satOn ⟨9, 2⟩ ⟨100, .f⟩ ["sat", "u32"],
    satOn ⟨9, 1⟩ ⟨120, .f⟩ ["sat", "u32"]) = (false, false, false) := by decide +kernel
-- `add.u32` and `add.sat.s32` need no such target.
example : (satOn ⟨9, 2⟩ ⟨120, .base⟩ ["u32"], satOn ⟨9, 2⟩ ⟨100, .f⟩ ["u32"])
    = (true, true) := by decide +kernel

/-! ### More forms, valid and malformed

A decoder says `invalid` only of what is not PTX, and `undefined` only of what is. -/

-- add-rounded-integer
example : verdict (ins "add" ["rn", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- add-ftz-integer
example : verdict (ins "add" ["ftz", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- add-mixed-precision: without a rounding modifier (9.7.5.1, `Tests/Instructions/AddMixed.lean`)
example : verdict (ins "add" ["f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- add-mixed-precision-rounded
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- add-two-types
example : verdict (ins "add" ["f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- add-f16: half-precision `add` (`Tests/Instructions/AddHalf.lean`)
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "%fh"]) = .accepted := by decide +kernel
-- add-f32-modifiers
example : verdict (ins "add" ["rz", "ftz", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- add-f64-ftz
example : verdict (ins "add" ["ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- add-f64-sat
example : verdict (ins "add" ["sat", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- add-two-rounding-modes
example : verdict (ins "add" ["rn", "rz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- add-sat-twice: STRICTER: the syntax of the spec has `.sat` once (9.7.1.1)
example : verdict (ins "add" ["sat", "sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- add-two-operands
example : verdict (ins "add" ["u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- add-four-operands
example : verdict (ins "add" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- add-address-operand
example : verdict (ins "add" ["u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- add-vector-operand
example : verdict (ins "add" ["u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- add-no-type
example : verdict (ins "add" [] [r "%r", r "%r", r "%r"]) = .invalid := by decide +kernel
-- add-f32x2: floating-point `add` (`Tests/Instructions/AddFloat.lean`)
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- add-f32x2-ftz
example : verdict (ins "add" ["rn", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- add-f32x2-unrounded
example : verdict (ins "add" ["f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- add-f32x2-sat
example : verdict (ins "add" ["rn", "sat", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- add-f32x2-f64-register
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%fd", r "%bd"])
    = .invalid := by decide +kernel
-- add-f32x2-constant
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", dec 1.0])
    = .invalid := by decide +kernel
-- add-f32x2-component-source: a component of a `.v2 .b64` register is a `.b64` register
-- like any other
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", sel "%vd" 0, sel "%vd" 1])
    = .accepted := by decide +kernel
-- add-f32x2-component-destination: without a guard
example : verdict (ins "add" ["rn", "f32x2"] [sel "%vd" 0, r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- add-f32x2-component-narrow
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", sel "%vb" 0, r "%bd"])
    = .invalid := by decide +kernel
-- add-f32x2-vector
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%vd", r "%bd"])
    = .invalid := by decide +kernel

/-! ### The packed integer types

What the decoder says of them, with one example for each probe of the section `add: the
packed integer types` of `scripts/probes/instructions.sh`. Half-precision `add` has its
examples in `Tests/Instructions/AddHalf.lean`, and `add.cc` in
`Tests/Instructions/Addc.lean`. -/

-- addp-s16x2
example : verdict (ins "add" ["s16x2"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- addp-u8x4
example : verdict (ins "add" ["u8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- addp-s8x4
example : verdict (ins "add" ["s8x4"] [r "%br", r "%br", r "%br"]) = .accepted := by decide +kernel
-- addp-sat
example : verdict (ins "add" ["sat", "u16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-sat-s16x2
example : verdict (ins "add" ["sat", "s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-sat-u8x4
example : verdict (ins "add" ["sat", "u8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-sat-s8x4
example : verdict (ins "add" ["sat", "s8x4"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-s8x4-sat: the example of the section, with `.sat` after the type
example : verdict (ins "add" ["s8x4", "sat"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-u16x2-sat
example : verdict (ins "add" ["u16x2", "sat"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-u16x2-target, addp-sat-base-target, addp-s8x4-base-target,
-- addp-u8x4-other-family: TARGET. The decoder accepts them; the feature table decides,
-- as below under availability.
example : verdict (ins "add" ["sat", "s16x2"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addp-u32-register: the operands of a packed type are `.b32` registers
example : verdict (ins "add" ["u16x2"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- addp-s32-register
example : verdict (ins "add" ["s16x2"] [r "%s", r "%s", r "%s"]) = .invalid := by decide +kernel
-- addp-u32-destination
example : verdict (ins "add" ["u16x2"] [r "%r", r "%br", r "%br"]) = .invalid := by decide +kernel
-- addp-u32-register-x4
example : verdict (ins "add" ["u8x4"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- addp-single-register
example : verdict (ins "add" ["u16x2"] [r "%br", r "%f", r "%br"]) = .invalid := by decide +kernel
-- addp-narrow
example : verdict (ins "add" ["u16x2"] [r "%br", r "%bh", r "%br"]) = .invalid := by decide +kernel
-- addp-wide
example : verdict (ins "add" ["u16x2"] [r "%br", r "%bd", r "%br"]) = .invalid := by decide +kernel
-- addp-constant
example : verdict (ins "add" ["u16x2"] [r "%br", r "%br", n 1]) = .invalid := by decide +kernel
-- addp-constant-x4
example : verdict (ins "add" ["s8x4"] [r "%br", n 1, r "%br"]) = .invalid := by decide +kernel
-- addp-component
example : verdict (ins "add" ["u16x2"] [sel "%vb" 0, sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- addp-integer-component
example : verdict (ins "add" ["u16x2"] [r "%br", sel "%v" 0, sel "%v" 1])
    = .invalid := by decide +kernel
-- addp-bucket
example : verdict (ins "add" ["u16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-special-register
example : verdict (ins "add" ["u16x2"] [r "%br", r "%laneid", r "%br"])
    = .invalid := by decide +kernel
-- addp-rounded
example : verdict (ins "add" ["rn", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-ftz
example : verdict (ins "add" ["ftz", "s16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-cc
example : verdict (ins "add" ["cc", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-two-types
example : verdict (ins "add" ["u16x2", "u32"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "add" ["sat", "sat", "u8x4"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-f16x2-register: STRICTER: "operands d, a and b have type .b32"
example : verdict (ins "add" ["u16x2"] [r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- addp-guard
example : verdict (ins "add" ["u16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .accepted := by decide +kernel
-- addp-guard-sat
example : verdict (ins "add" ["sat", "s8x4"] [r "%br", r "%br", r "%br"] (gd "%p" true))
    = .accepted := by decide +kernel
-- addp-guard-component: DEVICE: D1
example : verdict (ins "add" ["u16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- addp-guard-first-component: refused with the other components (`Sem.guardSafe`), though
--   the device keeps its value
example : verdict (ins "add" ["s8x4"] [sel "%vb" 0, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- addp-sat-component: DEVICE: D2. The device does not limit the sum of an element.
example : verdict (ins "add" ["sat", "u16x2"] [sel "%vb" 1, r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addp-sat-first-component: DEVICE: D2
example : verdict (ins "add" ["sat", "s8x4"] [sel "%vb" 0, r "%br", r "%br"])
    = .undefined := by decide +kernel
-- Review round 1: under a guard that holds, the device gives the limited sum where the
--   destination is a component (`docs/deviations.md`, D2), but a guard with a component as
--   destination is refused for D1 all the same, with `.sat` or without.
example : verdict (ins "add" ["sat", "u16x2"] [sel "%vb" 1, r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
example : verdict (ins "add" ["sat", "u32"] [sel "%v" 1, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel

/-! ### What the packed types compute

Each element is the sum of the two elements, cut to its width, with no carry into the
next; with `.sat` limited to the range of the element, signed or unsigned. Each value below
is a case of `scripts/probes/add.py` that an RTX 5090 ran, with the result written here
(`Tests/Instructions/AddIntVectors.lean` has the row of each). -/

/-- The value of `add{.sat}.t` for two words. -/
def packedValue (sat : Bool) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  PTX.Instructions.Add.value ⟨t, sat, .bucket, .bucket, .bucket⟩ x y

-- The example of the section, `add.u16x2 u,v,w;`: `0xffff + 0x0003` and `0x0005 + 0xffff`
-- wrap in their half words.
example : packedValue false u16x2 (0xffff0005 : BitVec 32) 0x0003ffff = 0x00020004 := by
  decide +kernel
-- No carry from one element into the next: the low half word wraps, the high one is 0.
example : (packedValue false u16x2 (0x0000ffff : BitVec 32) 1,
    packedValue false s16x2 (0x0000ffff : BitVec 32) 1) = (0, 0) := by decide +kernel
-- With `.sat`: limited to 0..0xffff, or to -0x8000..0x7fff.
example : (packedValue true u16x2 (0xffff0001 : BitVec 32) 0x00020001,
    packedValue true s16x2 (0x7fff8000 : BitVec 32) 0x0001ffff) = (0xffff0002, 0x7fff8000) := by
  decide +kernel
-- The example of the section, `add.s8x4.sat p, q, r;`: `0x7f + 0x01`, `-0x80 + -0x01`,
-- `-0x01 + -0x80` and `0x01 + 0x7f` are limited, as signed numbers.
example : packedValue true s8x4 (0x7f80ff01 : BitVec 32) 0x01ff807f = 0x7f80807f := by
  decide +kernel
-- The same bits as unsigned elements, and without `.sat`.
example : (packedValue true u8x4 (0x7f80ff01 : BitVec 32) 0x01ff807f,
    packedValue false u8x4 (0x7f80ff01 : BitVec 32) 0x01ff807f,
    packedValue false s8x4 (0x7f80ff01 : BitVec 32) 0x01ff807f)
    = (0x80ffff80, 0x807f7f80, 0x807f7f80) := by decide +kernel

/-! ### Availability of the packed types

`add.u16x2` and `add.s16x2` from PTX 8.0 on `sm_90` or higher; `add{.sat}.u8x4`,
`add{.sat}.s8x4`, `add.sat.u16x2` and `add.sat.s16x2` from PTX 9.2 on `sm_107f` and `sm_120f`
or higher in their families (9.7.1.1), with the feature table of the instruction set
(`Instructions/Features.lean`). -/

def packedOn (version : Version) (arch : Arch) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    { modOf [kernel [reg b32 "%br", ins "add" mods [r "%br", r "%br", r "%br"], ret]]
        version with target := { arch } }).toOption.isSome

-- addp-s16x2, and `.u16x2` from PTX 8.0 on `sm_90`; addp-u16x2-target: not on `sm_89`, and
-- not before PTX 8.0
example : (packedOn ⟨9, 2⟩ ⟨120, .base⟩ ["s16x2"], packedOn ⟨8, 0⟩ ⟨90, .base⟩ ["u16x2"],
    packedOn ⟨9, 2⟩ ⟨89, .base⟩ ["u16x2"], packedOn ⟨7, 8⟩ ⟨90, .base⟩ ["u16x2"])
    = (true, true, false, false) := by decide +kernel
-- addp-u8x4, addp-sat, addp-s8x4-sat on `sm_120f`, `sm_120a` and `sm_121f`
example : (packedOn ⟨9, 2⟩ ⟨120, .f⟩ ["u8x4"], packedOn ⟨9, 2⟩ ⟨120, .a⟩ ["sat", "u16x2"],
    packedOn ⟨9, 2⟩ ⟨121, .f⟩ ["s8x4", "sat"]) = (true, true, true) := by decide +kernel
-- addp-sat-base-target, addp-s8x4-base-target, addp-u8x4-other-family, and before PTX 9.2
example : (packedOn ⟨9, 2⟩ ⟨120, .base⟩ ["sat", "s16x2"], packedOn ⟨9, 2⟩ ⟨120, .base⟩ ["s8x4"],
    packedOn ⟨9, 2⟩ ⟨100, .f⟩ ["u8x4"], packedOn ⟨9, 1⟩ ⟨120, .f⟩ ["sat", "u8x4"])
    = (false, false, false, false) := by decide +kernel

end PTX.Tests.Instructions.Add
