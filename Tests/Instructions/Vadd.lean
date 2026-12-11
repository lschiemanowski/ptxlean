module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` (9.7.20.1.1)

What the decoder of `PTXLean/Instructions/Vadd.lean` says, with one example for each probe
on these instructions in `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the types; where the model stops (`Vadd.outsideOf`); and a kernel, stepped.

What the device gives for the forms is in `Tests/Instructions/VaddVectors.lean`, which
`scripts/probes/vadd-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Vadd

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.Vadd (Op)
open PTX.Instructions.Video (SecOp)

/-! ### Types and modifiers -/

-- vadd-u32-u32-u32
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vsub-s32-u32-s32
example : verdict (ins "vsub" ["s32", "u32", "s32"] [r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- vabsdiff-u32-s32-s32
example : verdict (ins "vabsdiff" ["u32", "s32", "s32"] [r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmin-s32-s32-s32
example : verdict (ins "vmin" ["s32", "s32", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vmax-u32-u32-s32
example : verdict (ins "vmax" ["u32", "u32", "s32"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- vadd-s32-s32-u32-sat
example : verdict (ins "vadd" ["s32", "s32", "u32", "sat"] [r "%s", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- vsub-u32-u32-u32-add
example : verdict (ins "vsub" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vabsdiff-s32-u32-u32-min
example : verdict (ins "vabsdiff" ["s32", "u32", "u32", "min"] [r "%s", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- vmin-u32-s32-u32-max
example : verdict (ins "vmin" ["u32", "s32", "u32", "max"] [r "%r", r "%s", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vmax-s32-s32-s32-sat-add
example : verdict (ins "vmax" ["s32", "s32", "s32", "sat", "add"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vadd-u32-u32-u32-sat-min
example : verdict (ins "vadd" ["u32", "u32", "u32", "sat", "min"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vsub-s32-s32-u32-sat-max
example : verdict (ins "vsub" ["s32", "s32", "u32", "sat", "max"] [r "%s", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- vmin-section-example
example : verdict (ins "vmin" ["s32", "s32", "s32", "sat", "add"] [r "%s", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- vadd-merge-without-selector: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%br"])
    = .invalid := by decide +kernel
-- vabsdiff-merge-sat-without-selector: STRICTER
example : verdict (ins "vabsdiff" ["s32", "s32", "s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- vadd-merge-not-ptx
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- vadd-sat-before-types: STRICTER
example : verdict (ins "vadd" ["sat", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vmax-sat-between-types: STRICTER
example : verdict (ins "vmax" ["u32", "u32", "sat", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vmax-add-before-types: STRICTER
example : verdict (ins "vmax" ["add", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmax-add-between-types: STRICTER
example : verdict (ins "vmax" ["u32", "add", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmax-min-before-sat: STRICTER
example : verdict (ins "vmax" ["u32", "u32", "u32", "min", "sat"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vadd-sat-twice: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32", "sat", "sat"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vmax-sat-twice-add: STRICTER
example : verdict (ins "vmax" ["u32", "u32", "u32", "sat", "sat", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vsub-two-secops
example : verdict (ins "vsub" ["u32", "u32", "u32", "add", "min"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vmax-add-twice
example : verdict (ins "vmax" ["u32", "u32", "u32", "add", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vadd-two-types
example : verdict (ins "vadd" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-one-type
example : verdict (ins "vadd" ["u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-no-type
example : verdict (ins "vadd" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-four-types
example : verdict (ins "vadd" ["u32", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-b32
example : verdict (ins "vadd" ["b32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-s16
example : verdict (ins "vadd" ["s16", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-u64
example : verdict (ins "vadd" ["u64", "u64", "u64"] [r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- vadd-f32
example : verdict (ins "vadd" ["f32", "f32", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- vmax-lo
example : verdict (ins "vmax" ["u32", "u32", "u32", "lo"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vmax-ftz
example : verdict (ins "vmax" ["u32", "u32", "u32", "ftz"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vmax-selector-modifier
example : verdict (ins "vmax" ["u32", "u32", "u32", "b0"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Operands -/

-- vadd-secop-three-operands
example : verdict (ins "vmax" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-five-operands
example : verdict (ins "vmax" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vadd-two-operands
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vadd-signed-registers
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vadd-bits-registers
example : verdict (ins "vadd" ["s32", "s32", "s32", "add"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- vadd-unsigned-registers
example : verdict (ins "vsub" ["s32", "s32", "s32", "min"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vadd-wide-destination
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-wide-source
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%d", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-wide-c
example : verdict (ins "vadd" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", r "%bd"])
    = .invalid := by decide +kernel
-- vadd-narrow-source
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%h", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-b16-source
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%bh"])
    = .invalid := by decide +kernel
-- vadd-float-source
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%f", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-float-destination
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%f", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-float-c
example : verdict (ins "vadd" ["u32", "u32", "u32", "max"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- vadd-predicate-source
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%p", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-half-pair-register: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- vadd-constant-a: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", n 1, r "%r2"])
    = .invalid := by decide +kernel
-- vadd-constant-b: STRICTER
example : verdict (ins "vadd" ["s32", "s32", "s32"] [r "%s", r "%s", neg 2])
    = .invalid := by decide +kernel
-- vadd-constant-c: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", n 3])
    = .invalid := by decide +kernel
-- vadd-warp-size: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", .const .warpSize, r "%r2"])
    = .invalid := by decide +kernel
-- vadd-float-constant
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- vadd-constant-destination
example : verdict (ins "vadd" ["u32", "u32", "u32"] [n 1, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-component-source
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", sel "%v" 1, r "%r2"])
    = .invalid := by decide +kernel
-- vadd-component-first
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", sel "%w" 0])
    = .invalid := by decide +kernel
-- vadd-component-destination
example : verdict (ins "vadd" ["u32", "u32", "u32"] [sel "%v" 0, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-component-c
example : verdict (ins "vadd" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", sel "%vb" 1])
    = .invalid := by decide +kernel
-- vadd-vector-register
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%w", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-bucket
example : verdict (ins "vadd" ["u32", "u32", "u32"] [.atom .bucket, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-special-register
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- vadd-special-register-c
example : verdict (ins "vadd" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- vadd-not-predicate
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", .atom (.not "%p"), r "%r2"])
    = .invalid := by decide +kernel
-- vadd-address-operand
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r2"])
    = .invalid := by decide +kernel
-- vadd-variable
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "g"])
    = .invalid := by decide +kernel
-- vadd-function: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "inc"])
    = .invalid := by decide +kernel
-- vadd-kernel: STRICTER
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "k", r "%r2"])
    = .invalid := by decide +kernel
-- vadd-variable-offset
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- vadd-variable-offset-c: STRICTER
example : verdict (ins "vmin" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- vadd-merge-variable-offset: STRICTER
example : verdict (ins "vmin" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel

/-! ### Guards -/

-- vadd-guard
example : verdict (ins "vadd" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2"] (gd "%p"))
    = .accepted := by decide +kernel
-- vmax-guard-negated
example : verdict (ins "vmax" ["s32", "u32", "s32", "sat", "min"] [r "%s", r "%r", r "%s", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- vadd-guard-component
example : verdict (ins "vadd" ["u32", "u32", "u32"] [sel "%w" 1, r "%r", r "%r2"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

`ta` and `tb` the whole words, sign-extended for `.s32` and zero-extended for `.u32`; the
primary operation on the numbers; with `.sat` the clamp to the range of `.dtype`; the
secondary operation with `c` extended by `.dtype`; the low 32 bits. -/

/-- `op.dt.ta.tb{.sat}{.sec}` of `a`, `b`, `c`, as a number. -/
def v (op : Op) (dt ta tb : DataType) (sat : Bool) (sec : Option SecOp) (a b c : Nat) : Nat :=
  (PTX.Instructions.Vadd.valueOf op dt ta tb sat sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)).toNat

/-- Whether the device differs from the section for these sources (`Vadd.outsideOf`, D39). -/
def stops (op : Op) (dt ta tb : DataType) (sat : Bool) (sec : Option SecOp) (a b c : Nat) : Bool :=
  PTX.Instructions.Vadd.outsideOf op dt ta tb sat sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)

-- Each source by its own type: 0xffffffff is 4294967295 as `.u32` and -1 as `.s32`.
example : (v .vadd u32 u32 u32 false none 0xFFFFFFFF 1 0, v .vadd s32 s32 u32 false none 0xFFFFFFFF 1 0,
    v .vmin s32 u32 s32 false none 0xFFFFFFFF 1 0, v .vmin s32 s32 s32 false none 0xFFFFFFFF 1 0,
    v .vmax u32 s32 u32 false none 0x80000000 1 0, v .vmax u32 u32 u32 false none 0x80000000 1 0)
    = (0, 0, 1, 0xFFFFFFFF, 1, 0x80000000) := by decide +kernel

-- The difference as a number, and its absolute value: -2^31 - (2^31 - 1) is -(2^32 - 1),
-- whose low 32 bits are 1, and whose absolute value is 2^32 - 1.
example : (v .vsub s32 s32 s32 false none 0x80000000 0x7FFFFFFF 0,
    v .vabsdiff s32 s32 s32 false none 0x80000000 0x7FFFFFFF 0,
    v .vabsdiff u32 u32 s32 false none 0 0xFFFFFFFF 0,
    v .vabsdiff u32 u32 u32 false none 0 0xFFFFFFFF 0)
    = (1, 0xFFFFFFFF, 1, 0xFFFFFFFF) := by decide +kernel

-- `.sat` clamps to the range of `.dtype`: `.s32` at both ends, `.u32` at 0 (above
-- `U32_MAX` the model stops, below).
example : (v .vadd s32 s32 s32 true none 0x7FFFFFFF 1 0, v .vadd s32 s32 s32 true none 0x80000000 0xFFFFFFFF 0,
    v .vsub u32 u32 u32 true none 0 1 0, v .vabsdiff s32 s32 s32 true none 0x80000000 0x7FFFFFFF 0,
    v .vmin u32 s32 u32 true none 0xFFFFFFFF 1 0, v .vadd s32 u32 u32 true none 0xFFFFFFFF 0xFFFFFFFF 0)
    = (0x7FFFFFFF, 0x80000000, 0, 0x7FFFFFFF, 0, 0x7FFFFFFF) := by decide +kernel

-- The secondary operation, `c` by `.dtype`: `.add` after `.sat`, not clamped again (the
-- pseudocode, and the device); `.min` and `.max` with `c` as a `.s32` and as a `.u32`.
example : (v .vadd s32 s32 s32 true (some .add) 0x7FFFFFFF 1 1, v .vmax s32 s32 s32 false (some .add) 3 5 10,
    v .vmin s32 s32 s32 false (some .max) 3 5 0xFFFFFFFF, v .vmin u32 u32 u32 false (some .max) 3 5 0xFFFFFFFF,
    v .vsub s32 s32 s32 false (some .min) 3 5 0xFFFFFFF0, v .vabsdiff u32 s32 s32 false (some .min) 3 0xFFFFFFFB 5)
    = (0x80000000, 15, 3, 0xFFFFFFFF, 0xFFFFFFF0, 5) := by decide +kernel

-- The example of the section without its selectors, `vmin.s32.s32.s32.sat.add r1, r2, r3, c`:
-- MIN(0x12345678, -0x1234568) + 100.
example : v .vmin s32 s32 s32 true (some .add) 0x12345678 0xFEDCBA98 100 = 0xFEDCBAFC := by
  decide +kernel

/-! ### Where the model stops

Where the section gives no value (`Vadd.openOf`, `Video.openWidth`: `.min` or `.max` without
`.sat`, `tmp` outside 33 bits), and where it gives one and the device another (`Vadd.outsideOf`:
what the device computes, `Vadd.deviceOf`, differs from it; D39): the cases of `BOUNDARY` in
`scripts/probes/vadd.py`, on each side of each edge. -/

/-- Whether the section gives no value for these sources (`Vadd.openOf`). -/
def opens (op : Op) (ta tb : DataType) (sat : Bool) (sec : Option SecOp) (a b : Nat) : Bool :=
  PTX.Instructions.Vadd.openOf op ta tb sat sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)

example : [opens .vadd u32 u32 true none 0x7fffffff 0x80000000,
    opens .vadd u32 u32 true none 0x80000000 0x80000000,
    opens .vadd u32 u32 true none 0xffffffff 0xfffffffe,
    opens .vsub u32 s32 true none 0xffffffff 0xffffffff,
    opens .vabsdiff u32 s32 true none 0x7fffffff 0x80000000,
    opens .vabsdiff u32 s32 true none 0x80000000 0x80000000,
    opens .vsub u32 u32 true none 0x0 0x1,
    opens .vsub s32 u32 true (some .add) 0x80000000 0x1]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vadd u32 u32 true (some .add) 0x80000000 0x7fffffff,
    opens .vadd u32 u32 true (some .add) 0x80000000 0x80000000,
    opens .vadd u32 u32 true none 0xffffffff 0xffffffff,
    opens .vadd s32 s32 false (some .min) 0x7fffffff 0x0,
    opens .vadd s32 s32 false (some .min) 0x7fffffff 0x1,
    opens .vadd s32 s32 false (some .max) 0x7fffffff 0x1,
    opens .vadd s32 s32 false (some .min) 0x7fffffff 0x1,
    opens .vadd s32 s32 false (some .min) 0x7fffffff 0x1]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vsub s32 s32 false (some .max) 0x80000000 0x0,
    opens .vsub s32 s32 false (some .max) 0x80000000 0x1,
    opens .vsub s32 s32 false (some .max) 0x80000000 0x1,
    opens .vsub s32 s32 false (some .min) 0x80000000 0x1,
    opens .vadd s32 s32 true (some .min) 0x7fffffff 0x1,
    opens .vmin s32 s32 false (some .min) 0x0 0x1,
    opens .vmin s32 s32 false (some .min) 0xffffffff 0x0,
    opens .vmin s32 s32 false (some .min) 0xffffffff 0x0]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vmax s32 s32 false (some .max) 0xffffffff 0xfffffffe,
    opens .vmax s32 s32 false (some .max) 0xffffffff 0xfffffffe,
    opens .vmin s32 s32 true (some .min) 0xffffffff 0x0,
    opens .vmin u32 u32 false (some .max) 0xffffffff 0xffffffff,
    opens .vadd u32 u32 false (some .min) 0x7fffffff 0x0,
    opens .vadd u32 u32 false (some .min) 0x80000000 0x0,
    opens .vadd u32 u32 false (some .min) 0x80000000 0x0,
    opens .vadd u32 u32 false (some .min) 0x80000000 0x0]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vadd u32 u32 false (some .max) 0x80000000 0x0,
    opens .vadd u32 u32 false (some .min) 0xffffffff 0x1,
    opens .vadd u32 u32 false (some .min) 0xffffffff 0x1,
    opens .vadd u32 u32 false (some .max) 0xffffffff 0x80000001,
    opens .vsub u32 u32 false (some .max) 0x0 0x1,
    opens .vsub u32 u32 false (some .max) 0x0 0x1,
    opens .vsub s32 u32 false (some .min) 0x80000000 0x1,
    opens .vsub s32 u32 false (some .min) 0x80000000 0x1]
    = [false, true, true, true, false, false, false, false] := by decide +kernel

example : [opens .vadd u32 u32 true (some .max) 0x7fffffff 0x1,
    opens .vabsdiff u32 s32 false (some .min) 0x7fffffff 0x80000000,
    opens .vabsdiff u32 s32 false (some .max) 0xffffffff 0x1,
    opens .vadd u32 u32 false (some .max) 0xffffffff 0x0,
    opens .vadd u32 u32 false (some .max) 0xffffffff 0x1,
    opens .vadd u32 u32 false (some .min) 0xffffffff 0xffffffff,
    opens .vsub s32 u32 false (some .max) 0x80000000 0x80000000,
    opens .vsub s32 u32 false (some .max) 0x80000000 0x80000001]
    = [false, false, false, false, true, true, false, true] := by decide +kernel

example : [opens .vabsdiff s32 u32 false (some .min) 0x80000000 0x7fffffff,
    opens .vabsdiff s32 u32 false (some .min) 0x80000000 0x80000000,
    opens .vabsdiff u32 s32 false (some .min) 0xffffffff 0x80000000,
    opens .vabsdiff u32 s32 true (some .min) 0xffffffff 0x80000000,
    opens .vadd u32 u32 false (some .add) 0xffffffff 0xffffffff]
    = [false, true, true, false, false] := by decide +kernel

example : [stops .vadd u32 u32 u32 true none 0x7fffffff 0x80000000 0x0,
    stops .vadd u32 u32 u32 true none 0x80000000 0x80000000 0x0,
    stops .vadd u32 u32 u32 true none 0xffffffff 0xfffffffe 0x0,
    stops .vsub u32 u32 s32 true none 0xffffffff 0xffffffff 0x0,
    stops .vabsdiff u32 u32 s32 true none 0x7fffffff 0x80000000 0x0,
    stops .vabsdiff u32 u32 s32 true none 0x80000000 0x80000000 0x0,
    stops .vsub u32 u32 u32 true none 0x0 0x1 0x0,
    stops .vsub u32 s32 u32 true (some .add) 0x80000000 0x1 0x7]
    = [false, true, true, true, false, true, false, false] := by decide +kernel

example : [stops .vadd u32 u32 u32 true (some .add) 0x80000000 0x7fffffff 0x1,
    stops .vadd u32 u32 u32 true (some .add) 0x80000000 0x80000000 0x1,
    stops .vadd s32 u32 u32 true none 0xffffffff 0xffffffff 0x0,
    stops .vadd s32 s32 s32 false (some .min) 0x7fffffff 0x0 0x0,
    stops .vadd s32 s32 s32 false (some .min) 0x7fffffff 0x1 0x0,
    stops .vadd s32 s32 s32 false (some .max) 0x7fffffff 0x1 0x0,
    stops .vadd s32 s32 s32 false (some .min) 0x7fffffff 0x1 0x80000000,
    stops .vadd s32 s32 s32 false (some .min) 0x7fffffff 0x1 0x80000001]
    = [false, true, false, false, true, true, false, true] := by decide +kernel

example : [stops .vsub s32 s32 s32 false (some .max) 0x80000000 0x0 0x0,
    stops .vsub s32 s32 s32 false (some .max) 0x80000000 0x1 0x0,
    stops .vsub s32 s32 s32 false (some .max) 0x80000000 0x1 0x7fffffff,
    stops .vsub s32 s32 s32 false (some .min) 0x80000000 0x1 0x7ffffffe,
    stops .vadd s32 s32 s32 true (some .min) 0x7fffffff 0x1 0x0,
    stops .vmin u32 s32 s32 false (some .min) 0x0 0x1 0x5,
    stops .vmin u32 s32 s32 false (some .min) 0xffffffff 0x0 0x5,
    stops .vmin u32 s32 s32 false (some .min) 0xffffffff 0x0 0xffffffff]
    = [false, true, false, true, false, false, true, false] := by decide +kernel

example : [stops .vmax u32 s32 s32 false (some .max) 0xffffffff 0xfffffffe 0x5,
    stops .vmax u32 s32 s32 false (some .max) 0xffffffff 0xfffffffe 0xffffffff,
    stops .vmin u32 s32 s32 true (some .min) 0xffffffff 0x0 0x5,
    stops .vmin s32 u32 u32 false (some .max) 0xffffffff 0xffffffff 0x5,
    stops .vadd u32 u32 u32 false (some .min) 0x7fffffff 0x0 0xffffffff,
    stops .vadd u32 u32 u32 false (some .min) 0x80000000 0x0 0x80000001,
    stops .vadd u32 u32 u32 false (some .min) 0x80000000 0x0 0x80000000,
    stops .vadd u32 u32 u32 false (some .min) 0x80000000 0x0 0x7fffffff]
    = [true, false, false, false, false, true, false, false] := by decide +kernel

example : [stops .vadd u32 u32 u32 false (some .max) 0x80000000 0x0 0x80000001,
    stops .vadd u32 u32 u32 false (some .min) 0xffffffff 0x1 0x1,
    stops .vadd u32 u32 u32 false (some .min) 0xffffffff 0x1 0x0,
    stops .vadd u32 u32 u32 false (some .max) 0xffffffff 0x80000001 0x1,
    stops .vsub u32 u32 u32 false (some .max) 0x0 0x1 0x5,
    stops .vsub u32 u32 u32 false (some .max) 0x0 0x1 0xffffffff,
    stops .vsub u32 s32 u32 false (some .min) 0x80000000 0x1 0x7ffffffe,
    stops .vsub u32 s32 u32 false (some .min) 0x80000000 0x1 0x80000000]
    = [true, false, false, false, true, false, true, false] := by decide +kernel

example : [stops .vadd u32 u32 u32 true (some .max) 0x7fffffff 0x1 0x80000001,
    stops .vabsdiff u32 u32 s32 false (some .min) 0x7fffffff 0x80000000 0xfffffff0,
    stops .vabsdiff s32 u32 s32 false (some .max) 0xffffffff 0x1 0x7fffffff,
    stops .vadd u32 u32 u32 false (some .max) 0xffffffff 0x0 0x5,
    stops .vadd u32 u32 u32 false (some .max) 0xffffffff 0x1 0x5,
    stops .vadd s32 u32 u32 false (some .min) 0xffffffff 0xffffffff 0x1,
    stops .vsub s32 s32 u32 false (some .max) 0x80000000 0x80000000 0x5,
    stops .vsub s32 s32 u32 false (some .max) 0x80000000 0x80000001 0x5]
    = [true, false, false, false, false, false, false, false] := by decide +kernel

example : [stops .vabsdiff u32 s32 u32 false (some .min) 0x80000000 0x7fffffff 0xfffffff0,
    stops .vabsdiff u32 s32 u32 false (some .min) 0x80000000 0x80000000 0xfffffff0,
    stops .vabsdiff s32 u32 s32 false (some .min) 0xffffffff 0x80000000 0x7ffffff0,
    stops .vabsdiff s32 u32 s32 true (some .min) 0xffffffff 0x80000000 0x7ffffff0,
    stops .vadd u32 u32 u32 false (some .add) 0xffffffff 0xffffffff 0x5]
    = [false, false, false, false, false] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, 0x7fffffff
2  vadd.u32.u32.u32 %c, %a, %a              // 0x1fffffffe: 0xfffffffe
3  vadd.s32.s32.s32.sat %d, %b, %b          // clamped: 0x7fffffff
4  vabsdiff.u32.s32.u32.add %e, %a, %b, %b  // |-1 - 0x7fffffff| + 0x7fffffff: 0xffffffff
5  vmin.s32.u32.s32.max %a, %a, %b, %b      // MAX(MIN(0xffffffff, 0x7fffffff), 0x7fffffff)
6  setp.eq.u32 %q, %a, 0                    // false
7  @%q vsub.u32.u32.u32 %a, %a, %a          // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg u32 "%c", reg s32 "%d", reg b32 "%e", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", n 0x7fffffff],
   ins "vadd" ["u32", "u32", "u32"] [r "%c", r "%a", r "%a"],
   ins "vadd" ["s32", "s32", "s32", "sat"] [r "%d", r "%b", r "%b"],
   ins "vabsdiff" ["u32", "s32", "u32", "add"] [r "%e", r "%a", r "%b", r "%b"],
   ins "vmin" ["s32", "u32", "s32", "max"] [r "%a", r "%a", r "%b", r "%b"],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "vsub" ["u32", "u32", "u32"] [r "%a", r "%a", r "%a"] (gd "%q")]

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

example : results = some [some 0x7fffffff, some 0x7fffffff, some 0xfffffffe, some 0x7fffffff,
    some 0xffffffff] := by
  decide +kernel

end PTX.Tests.Instructions.Vadd
