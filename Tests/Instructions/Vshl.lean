module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `vshl`, `vshr` (9.7.20.1.2)

What the decoder of `PTXLean/Instructions/Vshl.lean` says, with one example for each probe
on these instructions in `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the shift amount and of the types; where the model stops (`Vshl.openOf`,
`Vshl.outsideOf`), on each case of `BOUNDARY` in `scripts/probes/vshl.py`; and a kernel,
stepped.

What the device gives for the forms is in `Tests/Instructions/VshlVectors.lean`, which
`scripts/probes/vshl-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Vshl

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.Vshl (Op Mode)
open PTX.Instructions.Video (SecOp)

/-! ### Types and modifiers -/

-- vshl-u32-u32-u32-clamp
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vshr-s32-s32-u32-wrap
example : verdict (ins "vshr" ["s32", "s32", "u32", "wrap"] [r "%s", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- vshl-s32-u32-u32-sat-clamp
example : verdict (ins "vshl" ["s32", "u32", "u32", "sat", "clamp"] [r "%s", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vshr-u32-s32-u32-sat-wrap
example : verdict (ins "vshr" ["u32", "s32", "u32", "sat", "wrap"] [r "%r", r "%s", r "%r2"])
    = .accepted := by decide +kernel
-- vshl-u32-u32-u32-wrap-add
example : verdict (ins "vshl" ["u32", "u32", "u32", "wrap", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vshr-s32-u32-u32-clamp-min
example : verdict (ins "vshr" ["s32", "u32", "u32", "clamp", "min"] [r "%s", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- vshl-u32-s32-u32-sat-wrap-max
example : verdict (ins "vshl" ["u32", "s32", "u32", "sat", "wrap", "max"] [r "%r", r "%s", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vshr-s32-s32-u32-sat-clamp-add
example : verdict (ins "vshr" ["s32", "s32", "u32", "sat", "clamp", "add"] [r "%s", r "%s", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- vshl-section-example
example : verdict (ins "vshl" ["s32", "u32", "u32", "clamp"] [r "%s", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vshl-merge-without-selector: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%r2", r "%br"])
    = .invalid := by decide +kernel
-- vshr-merge-sat-without-selector: STRICTER
example : verdict (ins "vshr" ["s32", "s32", "u32", "sat", "wrap"] [r "%s", r "%s", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- vshl-no-mode
example : verdict (ins "vshl" ["u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-no-mode-sat
example : verdict (ins "vshl" ["u32", "u32", "u32", "sat"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-no-mode-add
example : verdict (ins "vshl" ["u32", "u32", "u32", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vshl-two-modes
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "wrap"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-mode-twice
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "clamp"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-mode-before-sat: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "sat"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-mode-before-types: STRICTER
example : verdict (ins "vshl" ["clamp", "u32", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-mode-between-types: STRICTER
example : verdict (ins "vshl" ["u32", "wrap", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-sat-before-types: STRICTER
example : verdict (ins "vshl" ["sat", "u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-add-before-mode: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "add", "clamp"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vshl-sat-twice: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "sat", "sat", "clamp"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-btype-s32
example : verdict (ins "vshl" ["u32", "u32", "s32", "clamp"] [r "%r", r "%r", r "%s"])
    = .invalid := by decide +kernel
-- vshr-btype-b32
example : verdict (ins "vshr" ["u32", "u32", "b32", "wrap"] [r "%r", r "%r", r "%br"])
    = .invalid := by decide +kernel
-- vshl-two-types
example : verdict (ins "vshl" ["u32", "u32", "clamp"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-four-types
example : verdict (ins "vshl" ["u32", "u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-b32
example : verdict (ins "vshl" ["b32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-u64
example : verdict (ins "vshl" ["u64", "u64", "u32", "clamp"] [r "%d", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- vshl-two-secops
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "add", "min"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vshl-ftz
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "ftz"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-selector-modifier
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "b0"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-shr-mode
example : verdict (ins "vshr" ["u32", "u32", "u32", "lo"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
/-! ### Operands -/

-- vshl-secop-three-operands
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "add"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-five-operands
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "add"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vshl-two-operands
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vshl-signed-registers
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vshl-bits-registers
example : verdict (ins "vshr" ["s32", "s32", "u32", "wrap", "add"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- vshl-wide-destination
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-wide-shift
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- vshl-narrow-shift
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%h"])
    = .invalid := by decide +kernel
-- vshl-wide-c
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "add"] [r "%r", r "%r", r "%r2", r "%bd"])
    = .invalid := by decide +kernel
-- vshl-float-source
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%f", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-float-shift
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- vshl-predicate-shift
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- vshl-half-pair-shift: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- vshl-constant-a: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", n 1, r "%r2"])
    = .invalid := by decide +kernel
-- vshl-constant-shift: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "wrap"] [r "%r", r "%r", n 3])
    = .invalid := by decide +kernel
-- vshl-constant-c: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "add"] [r "%r", r "%r", r "%r2", n 3])
    = .invalid := by decide +kernel
-- vshl-component-source
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", sel "%v" 1, r "%r2"])
    = .invalid := by decide +kernel
-- vshl-component-shift
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", sel "%w" 0])
    = .invalid := by decide +kernel
-- vshl-component-destination
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [sel "%v" 0, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-component-c
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "add"] [r "%r", r "%r", r "%r2", sel "%vb" 1])
    = .invalid := by decide +kernel
-- vshl-bucket
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [.atom .bucket, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-special-register
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- vshl-variable
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "g"])
    = .invalid := by decide +kernel
-- vshl-function: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "inc"])
    = .invalid := by decide +kernel
-- vshl-kernel: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "k", r "%r2"])
    = .invalid := by decide +kernel
-- vshl-variable-offset
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- vshl-variable-offset-c: STRICTER
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp", "min"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
/-! ### Guards -/

-- vshl-guard
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%r", r "%r", r "%r2"] (gd "%p"))
    = .accepted := by decide +kernel
-- vshr-guard-negated
example : verdict (ins "vshr" ["s32", "u32", "u32", "sat", "wrap", "min"] [r "%s", r "%r", r "%r2", r "%s"] (gd "%p" true))
    = .accepted := by decide +kernel
-- vshl-guard-component
example : verdict (ins "vshl" ["u32", "u32", "u32", "clamp"] [sel "%w" 1, r "%r", r "%r2"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

`ta` the whole word, sign-extended for `.s32` and zero-extended for `.u32`; `tb` the whole
word as `.u32`, at most 32 with `.clamp` and modulo 32 with `.wrap`; `ta * 2^tb` for `vshl`
and `floor(ta / 2^tb)` for `vshr`; with `.sat` the clamp to the range of `.dtype`; the
secondary operation with `c` extended by `.dtype`; the low 32 bits. -/

/-- `op.dt.ta.u32{.sat}.mode{.sec}` of `a`, `b`, `c`, as a number. -/
def v (op : Op) (dt ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp)
    (a b c : Nat) : Nat :=
  (PTX.Instructions.Vshl.valueOf op dt ta sat mode sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)).toNat

-- The shift amount: `.clamp` shifts by 32 for an amount of 32 or more, `.wrap` by the
-- amount modulo 32.
example : (v .vshl u32 u32 false .clamp none 1 31 0, v .vshl u32 u32 false .clamp none 1 32 0,
    v .vshl u32 u32 false .clamp none 3 0xFFFFFFFF 0, v .vshl u32 u32 false .wrap none 1 32 0)
    = (0x80000000, 0, 0, 1) := by decide +kernel
example : (v .vshl u32 u32 false .wrap none 1 33 0, v .vshl u32 u32 false .wrap none 1 0xFFFFFFFF 0,
    v .vshl u32 u32 false .wrap none 1 256 0)
    = (2, 0x80000000, 1) := by decide +kernel

-- `vshr` fills with the sign bit where `.atype` is `.s32`, with zero where it is `.u32`;
-- by 32 or more with `.clamp`, 0 or -1.
example : (v .vshr s32 s32 false .clamp none 0x80000000 0xFFFFFFFF 0,
    v .vshr u32 u32 false .clamp none 0x80000000 0xFFFFFFFF 0,
    v .vshr s32 s32 false .wrap none 0x80000000 63 0, v .vshr u32 u32 false .wrap none 0x80000000 4 0)
    = (0xFFFFFFFF, 0, 0xFFFFFFFF, 0x08000000) := by decide +kernel
example : (v .vshr u32 s32 false .wrap none 0x80000000 4 0, v .vshr u32 u32 false .clamp none 0xFFFFFFFF 1 0,
    v .vshr u32 s32 false .clamp none 0xFFFFFFFF 1 0, v .vshr s32 s32 false .clamp none 0x7FFFFFFF 32 0)
    = (0xF8000000, 0x7FFFFFFF, 0xFFFFFFFF, 0) := by decide +kernel

-- `.sat` clamps the shifted number to the range of `.dtype`, within 34 bits.
example : (v .vshl u32 u32 true .clamp none 1 32 0, v .vshl s32 u32 true .wrap none 1 31 0,
    v .vshl s32 s32 true .clamp none 0xFFFFFFFE 32 0, v .vshr u32 s32 true .clamp none 0xFFFFFFFF 0 0,
    v .vshl u32 u32 true .clamp none 3 31 0, v .vshl s32 s32 true .wrap none 0x40000000 1 0)
    = (0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 0, 0xFFFFFFFF, 0x7FFFFFFF) := by decide +kernel

-- The secondary operation, after `.sat` and not clamped again; `c` by `.dtype`. Without
-- `.sat` and with `.add`, the low 32 bits of `tmp` whatever its width.
example : (v .vshl s32 u32 true .wrap (some .add) 3 31 1, v .vshr s32 s32 false .clamp (some .min) 0xFFFFFFFF 0 5,
    v .vshr u32 u32 false .clamp (some .max) 0x80000000 1 0xFFFFFFFF,
    v .vshr s32 u32 false .clamp (some .max) 0x80000000 1 0xFFFFFFFF,
    v .vshl u32 u32 false .clamp (some .add) 1 32 5, v .vshl u32 u32 false .clamp (some .add) 0xFFFFFFFF 32 5)
    = (0x80000000, 0xFFFFFFFF, 0xFFFFFFFF, 0x40000000, 5, 5) := by decide +kernel

-- The examples of the section, the second without its selector:
-- `vshl.s32.u32.u32.clamp r1, r2, r3` and `vshr.u32.u32.u32.wrap r1, r2, r3`.
example : (v .vshl s32 u32 false .clamp none 0x12345 7 0, v .vshr u32 u32 false .wrap none 0x89ABCDEF 0x24 0)
    = (0x91A280, 0x089ABCDE) := by decide +kernel

/-! ### Where the model stops

Where the section gives no value (`Vshl.openOf`: `.min` or `.max` without `.sat` and `tmp`
outside 33 bits, `.sat` and `tmp` outside 34 bits), and where it gives one and the device
another (`Vshl.outsideOf`: what the device computes, `Vshl.deviceOf`, differs from it; D43):
the cases of `BOUNDARY` in `scripts/probes/vshl.py`, on each side of each edge. -/

/-- Whether the section gives no value for these sources (`Vshl.openOf`). -/
def opens (op : Op) (ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp) (a b : Nat) :
    Bool :=
  PTX.Instructions.Vshl.openOf op ta sat mode sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)

/-- Whether the device differs from the section for these sources (`Vshl.outsideOf`). -/
def stops (op : Op) (dt ta : DataType) (sat : Bool) (mode : Mode) (sec : Option SecOp)
    (a b c : Nat) : Bool :=
  PTX.Instructions.Vshl.outsideOf op dt ta sat mode sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)

example : [opens .vshl u32 false .clamp none 0x1 0x1f,
    opens .vshl u32 false .clamp none 0x1 0x20,
    opens .vshl u32 false .clamp none 0x3 0xffffffff,
    opens .vshl u32 false .wrap none 0x1 0x1f,
    opens .vshl u32 false .wrap none 0x1 0x20,
    opens .vshl u32 false .wrap none 0x1 0x21,
    opens .vshr s32 false .clamp none 0x80000000 0xffffffff,
    opens .vshr u32 false .clamp none 0x80000000 0xffffffff]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vshr s32 false .wrap none 0x80000000 0x3f,
    opens .vshr s32 false .wrap none 0x80000000 0x40,
    opens .vshl u32 true .clamp none 0x1 0x20,
    opens .vshl u32 true .clamp none 0x2 0x20,
    opens .vshl u32 true .clamp none 0x3 0x1f,
    opens .vshl u32 true .clamp none 0x4 0x1f,
    opens .vshl s32 true .clamp none 0xfffffffe 0x20,
    opens .vshl s32 true .clamp none 0xfffffffd 0x20]
    = [false, false, false, true, false, true, false, true] := by decide +kernel

example : [opens .vshl u32 true .wrap none 0x1 0x1f,
    opens .vshl u32 true .wrap (some .add) 0x3 0x1f,
    opens .vshl u32 true .wrap (some .add) 0x4 0x1f,
    opens .vshl u32 false .clamp (some .max) 0xffffffff 0x0,
    opens .vshl u32 false .clamp (some .max) 0x1 0x20,
    opens .vshl s32 false .wrap (some .min) 0xfffffffe 0x1f,
    opens .vshl s32 false .wrap (some .min) 0xfffffffd 0x1f,
    opens .vshl u32 false .clamp (some .add) 0x1 0x20]
    = [false, false, true, false, true, false, true, false] := by decide +kernel

example : [opens .vshr s32 false .clamp (some .min) 0x0 0x0,
    opens .vshr s32 false .clamp (some .min) 0xffffffff 0x0,
    opens .vshr s32 false .clamp (some .min) 0xffffffff 0x0,
    opens .vshl s32 false .wrap (some .max) 0xffffffff 0x1,
    opens .vshl s32 false .wrap (some .max) 0xffffffff 0x1,
    opens .vshl u32 true .clamp (some .min) 0x7fffffff 0x0,
    opens .vshl u32 true .clamp (some .min) 0x80000000 0x0,
    opens .vshl u32 true .clamp (some .min) 0x80000000 0x0]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vshl u32 true .clamp (some .min) 0x80000000 0x0,
    opens .vshl u32 true .wrap (some .max) 0x80000001 0x0,
    opens .vshl u32 true .clamp (some .min) 0x1 0x20,
    opens .vshl u32 true .clamp (some .max) 0x1 0x20,
    opens .vshr u32 true .wrap (some .max) 0x80000000 0x20,
    opens .vshl u32 true .clamp (some .add) 0x1 0x20,
    opens .vshr s32 false .clamp (some .min) 0xffffffff 0x0,
    opens .vshl s32 true .wrap (some .max) 0x7fffffff 0x1]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [opens .vshl u32 true .clamp (some .min) 0x80000000 0x1]
    = [false] := by decide +kernel

example : [stops .vshl u32 u32 false .clamp none 0x1 0x1f 0x0,
    stops .vshl u32 u32 false .clamp none 0x1 0x20 0x0,
    stops .vshl u32 u32 false .clamp none 0x3 0xffffffff 0x0,
    stops .vshl u32 u32 false .wrap none 0x1 0x1f 0x0,
    stops .vshl u32 u32 false .wrap none 0x1 0x20 0x0,
    stops .vshl u32 u32 false .wrap none 0x1 0x21 0x0,
    stops .vshr s32 s32 false .clamp none 0x80000000 0xffffffff 0x0,
    stops .vshr u32 u32 false .clamp none 0x80000000 0xffffffff 0x0]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [stops .vshr s32 s32 false .wrap none 0x80000000 0x3f 0x0,
    stops .vshr s32 s32 false .wrap none 0x80000000 0x40 0x0,
    stops .vshl u32 u32 true .clamp none 0x1 0x20 0x0,
    stops .vshl u32 u32 true .clamp none 0x2 0x20 0x0,
    stops .vshl u32 u32 true .clamp none 0x3 0x1f 0x0,
    stops .vshl u32 u32 true .clamp none 0x4 0x1f 0x0,
    stops .vshl s32 s32 true .clamp none 0xfffffffe 0x20 0x0,
    stops .vshl s32 s32 true .clamp none 0xfffffffd 0x20 0x0]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [stops .vshl s32 u32 true .wrap none 0x1 0x1f 0x0,
    stops .vshl s32 u32 true .wrap (some .add) 0x3 0x1f 0x1,
    stops .vshl s32 u32 true .wrap (some .add) 0x4 0x1f 0x1,
    stops .vshl u32 u32 false .clamp (some .max) 0xffffffff 0x0 0x5,
    stops .vshl u32 u32 false .clamp (some .max) 0x1 0x20 0x5,
    stops .vshl s32 s32 false .wrap (some .min) 0xfffffffe 0x1f 0x5,
    stops .vshl s32 s32 false .wrap (some .min) 0xfffffffd 0x1f 0x5,
    stops .vshl u32 u32 false .clamp (some .add) 0x1 0x20 0x5]
    = [false, false, false, false, false, false, false, false] := by decide +kernel

example : [stops .vshr u32 s32 false .clamp (some .min) 0x0 0x0 0x5,
    stops .vshr u32 s32 false .clamp (some .min) 0xffffffff 0x0 0x5,
    stops .vshr u32 s32 false .clamp (some .min) 0xffffffff 0x0 0xffffffff,
    stops .vshl u32 s32 false .wrap (some .max) 0xffffffff 0x1 0x5,
    stops .vshl u32 s32 false .wrap (some .max) 0xffffffff 0x1 0xfffffffe,
    stops .vshl u32 u32 true .clamp (some .min) 0x7fffffff 0x0 0xc0000000,
    stops .vshl u32 u32 true .clamp (some .min) 0x80000000 0x0 0xc0000000,
    stops .vshl u32 u32 true .clamp (some .min) 0x80000000 0x0 0x80000000]
    = [false, true, false, true, false, false, true, false] := by decide +kernel

example : [stops .vshl u32 u32 true .clamp (some .min) 0x80000000 0x0 0x7fffffff,
    stops .vshl u32 u32 true .wrap (some .max) 0x80000001 0x0 0x80000005,
    stops .vshl u32 u32 true .clamp (some .min) 0x1 0x20 0x5,
    stops .vshl u32 u32 true .clamp (some .max) 0x1 0x20 0x5,
    stops .vshr u32 u32 true .wrap (some .max) 0x80000000 0x20 0xfffffff0,
    stops .vshl u32 u32 true .clamp (some .add) 0x1 0x20 0x1,
    stops .vshr s32 s32 false .clamp (some .min) 0xffffffff 0x0 0x5,
    stops .vshl s32 s32 true .wrap (some .max) 0x7fffffff 0x1 0x5]
    = [false, true, false, false, true, false, false, false] := by decide +kernel

example : [stops .vshl s32 u32 true .clamp (some .min) 0x80000000 0x1 0x80000000]
    = [false] := by decide +kernel


/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0x80000000
1  mov.s32 %b, 33
2  vshl.u32.u32.u32.wrap %c, %a, %b              // by 1: 0x100000000, low bits 0
3  vshr.s32.s32.u32.clamp %d, %a, %b             // by 32: -1
4  vshr.u32.u32.u32.sat.wrap.add %e, %a, %b, %b  // 0x40000000 + 33
5  setp.eq.u32 %q, %a, 0                         // false
6  @%q vshl.u32.u32.u32.clamp %a, %a, %a         // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg u32 "%c", reg s32 "%d", reg b32 "%e", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0x80000000], ins "mov" ["s32"] [r "%b", n 33],
   ins "vshl" ["u32", "u32", "u32", "wrap"] [r "%c", r "%a", r "%b"],
   ins "vshr" ["s32", "s32", "u32", "clamp"] [r "%d", r "%a", r "%b"],
   ins "vshr" ["u32", "u32", "u32", "sat", "wrap", "add"] [r "%e", r "%a", r "%b", r "%b"],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 0],
   ins "vshl" ["u32", "u32", "u32", "clamp"] [r "%a", r "%a", r "%a"] (gd "%q")]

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

example : results = some [some 0x80000000, some 33, some 0, some 0xffffffff,
    some 0x40000021] := by
  decide +kernel

end PTX.Tests.Instructions.Vshl
