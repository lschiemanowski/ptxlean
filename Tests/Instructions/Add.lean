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
-- add-cc: PART
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%r", r "%r2"]) = .undefined := by decide +kernel
-- add-packed: PART
example : verdict (ins "add" ["u16x2"] [r "%br", r "%br", r "%br"]) = .undefined := by decide +kernel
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
-- add-mixed-precision: PART (9.7.5.1): without a rounding modifier
example : verdict (ins "add" ["f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .undefined := by decide +kernel
-- add-mixed-precision-rounded
example : verdict (ins "add" ["rn", "f32", "f16"] [r "%f", r "%fh", r "%f"])
    = .accepted := by decide +kernel
-- add-two-types
example : verdict (ins "add" ["f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- add-cc-u16
example : verdict (ins "add" ["cc", "u16"] [r "%h", r "%h", r "%h"]) = .invalid := by decide +kernel
-- add-cc-sat
example : verdict (ins "add" ["cc", "sat", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- add-cc-float
example : verdict (ins "add" ["cc", "f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- add-f16: PART
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "%fh"]) = .undefined := by decide +kernel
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
-- add-f32x2: PART
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- add-f32x2-ftz: PART
example : verdict (ins "add" ["rn", "ftz", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- add-f32x2-unrounded: PART
example : verdict (ins "add" ["f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- add-f32x2-sat
example : verdict (ins "add" ["rn", "sat", "f32x2"] [r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- add-f32x2-f64-register
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%fd", r "%bd"])
    = .invalid := by decide +kernel
-- add-f32x2-constant
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%bd", dec 1.0])
    = .invalid := by decide +kernel
-- add-f32x2-component-source: PART: a component of a `.v2 .b64` register is a `.b64`
-- register like any other
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", sel "%vd" 0, sel "%vd" 1])
    = .undefined := by decide +kernel
-- add-f32x2-component-destination: PART
example : verdict (ins "add" ["rn", "f32x2"] [sel "%vd" 0, r "%bd", r "%bd"])
    = .undefined := by decide +kernel
-- add-f32x2-component-narrow
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", sel "%vb" 0, r "%bd"])
    = .invalid := by decide +kernel
-- add-f32x2-vector
example : verdict (ins "add" ["rn", "f32x2"] [r "%bd", r "%vd", r "%bd"])
    = .invalid := by decide +kernel

/-! ### Half precision, the packed integer types and `add.cc`

None of them is defined, and each is an instruction or a family of its own in the spec.
What is said of them here is which forms are PTX: the modifiers that go with the type, and
operands that are registers of a type that fits (a `.b32` register for a packed type;
for `add.cc` also a constant as a source). -/

-- addh-bits-register: PART
example : verdict (ins "add" ["f16"] [r "%bh", r "%bh", r "%bh"]) = .undefined := by decide +kernel
-- addh-rn: PART
example : verdict (ins "add" ["rn", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- addh-modifiers: PART
example : verdict (ins "add" ["rn", "ftz", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- addh-rz: `.rn` is the only rounding mode
example : verdict (ins "add" ["rz", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-single-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "%f"]) = .invalid := by decide +kernel
-- addh-single-destination
example : verdict (ins "add" ["f16"] [r "%f", r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- addh-u16-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%h", r "%fh"]) = .invalid := by decide +kernel
-- addh-constant
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", dec 1.0]) = .invalid := by decide +kernel
-- addh-component-source: PART
example : verdict (ins "add" ["f16"] [r "%fh", sel "%vh" 0, sel "%vh" 1])
    = .undefined := by decide +kernel
-- addh-component-destination: PART
example : verdict (ins "add" ["f16"] [sel "%vh" 0, r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- addh-special-register
example : verdict (ins "add" ["f16"] [r "%fh", r "%fh", r "%laneid"])
    = .invalid := by decide +kernel
-- addh-bucket
example : verdict (ins "add" ["f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-cc
example : verdict (ins "add" ["cc", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "add" ["sat", "sat", "f16"] [r "%fh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- addh-f16x2: PART
example : verdict (ins "add" ["f16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addh-f16x2-modifiers: PART
example : verdict (ins "add" ["rn", "ftz", "sat", "f16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addh-f16x2-single-register
example : verdict (ins "add" ["f16x2"] [r "%br", r "%f", r "%br"]) = .invalid := by decide +kernel
-- addh-f16x2-u32-register
example : verdict (ins "add" ["f16x2"] [r "%br", r "%r", r "%br"]) = .invalid := by decide +kernel
-- addh-f16x2-component: PART
example : verdict (ins "add" ["f16x2"] [r "%br", sel "%vb" 0, r "%br"])
    = .undefined := by decide +kernel
-- addh-bf16: PART
example : verdict (ins "add" ["bf16"] [r "%bh", r "%bh", r "%bh"]) = .undefined := by decide +kernel
-- addh-bf16-f16-register
example : verdict (ins "add" ["bf16"] [r "%bh", r "%fh", r "%bh"]) = .invalid := by decide +kernel
-- addh-bf16-sat
example : verdict (ins "add" ["rn", "sat", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-ftz
example : verdict (ins "add" ["rn", "ftz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16-rz
example : verdict (ins "add" ["rz", "bf16"] [r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- addh-bf16x2: PART
example : verdict (ins "add" ["rn", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addh-bf16x2-wide
example : verdict (ins "add" ["bf16x2"] [r "%br", r "%bd", r "%br"]) = .invalid := by decide +kernel
-- addh-bf16x2-sat
example : verdict (ins "add" ["sat", "bf16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-s16x2: PART
example : verdict (ins "add" ["s16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addp-u8x4: PART
example : verdict (ins "add" ["u8x4"] [r "%br", r "%br", r "%br"]) = .undefined := by decide +kernel
-- addp-sat: PART
example : verdict (ins "add" ["sat", "u16x2"] [r "%br", r "%br", r "%br"])
    = .undefined := by decide +kernel
-- addp-u32-register: the operands of a packed type are `.b32` registers
example : verdict (ins "add" ["u16x2"] [r "%r", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- addp-single-register
example : verdict (ins "add" ["u16x2"] [r "%br", r "%f", r "%br"]) = .invalid := by decide +kernel
-- addp-narrow
example : verdict (ins "add" ["u16x2"] [r "%br", r "%bh", r "%br"]) = .invalid := by decide +kernel
-- addp-constant
example : verdict (ins "add" ["u16x2"] [r "%br", r "%br", n 1]) = .invalid := by decide +kernel
-- addp-component: PART
example : verdict (ins "add" ["u16x2"] [sel "%vb" 0, sel "%vb" 1, r "%br"])
    = .undefined := by decide +kernel
-- addp-integer-component
example : verdict (ins "add" ["u16x2"] [r "%br", sel "%v" 0, sel "%v" 1])
    = .invalid := by decide +kernel
-- addp-bucket
example : verdict (ins "add" ["u16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-rounded
example : verdict (ins "add" ["rn", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-cc
example : verdict (ins "add" ["cc", "u16x2"] [r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- addp-guard: PART
example : verdict (ins "add" ["u16x2"] [r "%br", r "%br", r "%br"] (gd "%p"))
    = .undefined := by decide +kernel
-- add-cc-constant: PART
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%r", n 1]) = .undefined := by decide +kernel
-- add-cc-constants: PART
example : verdict (ins "add" ["cc", "u32"] [r "%r", n 1, n 2]) = .undefined := by decide +kernel
-- add-cc-single-register
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%r", r "%f"]) = .invalid := by decide +kernel
-- add-cc-single-destination
example : verdict (ins "add" ["cc", "u32"] [r "%f", r "%r", r "%r"]) = .invalid := by decide +kernel
-- add-cc-wide-register
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%d", r "%r"]) = .invalid := by decide +kernel
-- add-cc-signed: PART
example : verdict (ins "add" ["cc", "s32"] [r "%r", r "%s", r "%r"])
    = .undefined := by decide +kernel
-- add-cc-bits: PART
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%br", r "%r"])
    = .undefined := by decide +kernel
-- add-cc-component: PART
example : verdict (ins "add" ["cc", "u32"] [sel "%v" 0, r "%r", sel "%v" 1])
    = .undefined := by decide +kernel
-- add-cc-bucket
example : verdict (ins "add" ["cc", "u32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- add-cc-special-register
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- add-cc-u64: PART
example : verdict (ins "add" ["cc", "u64"] [r "%d", r "%d", r "%d"])
    = .undefined := by decide +kernel
-- add-cc-u64-narrow
example : verdict (ins "add" ["cc", "s64"] [r "%d", r "%d", r "%r"]) = .invalid := by decide +kernel
-- add-cc-guard: PART
example : verdict (ins "add" ["cc", "u32"] [r "%r", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel

end PTX.Tests.Instructions.Add
