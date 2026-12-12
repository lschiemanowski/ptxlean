module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `madc` (9.7.2.6)

What the decoder of `madc` in `PTXLean/Instructions/Madc.lean` says, with one example for
each probe on `madc` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); that `madc` is its own opcode; the
feature rows; what the forms compute with the carry in at the edges of the carry; and
kernels of one thread in which `madc` reads the flag `add.cc` and `mad.cc` wrote, an `addc`
reads the flag after it, and the long multiplication of the section gives the exact product.

What the device gives for the forms is in `Tests/Instructions/MadcVectors.lean`, which
`scripts/probes/madc-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MadcForms

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms

`madc{.hi,.lo}{.cc}.type` with `.type = { .u32, .s32, .u64, .s64 }`: sixteen forms, each
accepted; the mode is not optional (`madc-no-mode`), and what is not in the syntax is
invalid, also where `ptxas` takes it (STRICTER). -/

-- madc-lo-u32
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madc-hi-u32
example : verdict (ins "madc" ["hi", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madc-lo-s32
example : verdict (ins "madc" ["lo", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madc-hi-s32
example : verdict (ins "madc" ["hi", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madc-lo-u64
example : verdict (ins "madc" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madc-hi-u64
example : verdict (ins "madc" ["hi", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madc-lo-s64
example : verdict (ins "madc" ["lo", "s64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- madc-hi-s64
example : verdict (ins "madc" ["hi", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madc-lo-cc-u32
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madc-hi-cc-u32
example : verdict (ins "madc" ["hi", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madc-lo-cc-s32
example : verdict (ins "madc" ["lo", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madc-hi-cc-s32
example : verdict (ins "madc" ["hi", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madc-lo-cc-u64
example : verdict (ins "madc" ["lo", "cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madc-hi-cc-u64
example : verdict (ins "madc" ["hi", "cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madc-lo-cc-s64
example : verdict (ins "madc" ["lo", "cc", "s64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- madc-hi-cc-s64
example : verdict (ins "madc" ["hi", "cc", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madc-no-mode
example : verdict (ins "madc" ["u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-cc-no-mode
example : verdict (ins "madc" ["cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-no-mode-s64
example : verdict (ins "madc" ["s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madc-cc-no-mode-u64
example : verdict (ins "madc" ["cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madc-cc-before-mode
example : verdict (ins "madc" ["cc", "lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-cc-before-mode-hi
example : verdict (ins "madc" ["cc", "hi", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-wide
example : verdict (ins "madc" ["wide", "u32"] [r "%d", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- madc-b32
example : verdict (ins "madc" ["lo", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- madc-f32
example : verdict (ins "madc" ["lo", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madc-u8
example : verdict (ins "madc" ["lo", "u8"] [r "%b", r "%b", r "%b", r "%b"])
    = .invalid := by decide +kernel
-- madc-cc-u16
example : verdict (ins "madc" ["lo", "cc", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- madc-cc-s16
example : verdict (ins "madc" ["lo", "cc", "s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- madc-two-modes
example : verdict (ins "madc" ["hi", "lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-two-types
example : verdict (ins "madc" ["lo", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-rounding
example : verdict (ins "madc" ["lo", "rn", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-ftz
example : verdict (ins "madc" ["lo", "ftz", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-cc-pred-modifier
example : verdict (ins "madc" ["lo", "cc", "pred", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-sat-cc
example : verdict (ins "madc" ["hi", "sat", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madc-cc-sat
example : verdict (ins "madc" ["hi", "cc", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madc-lo-sat
example : verdict (ins "madc" ["lo", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madc-sat-u32
example : verdict (ins "madc" ["hi", "sat", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-sat-before-mode
example : verdict (ins "madc" ["sat", "hi", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madc-f16x2-type
example : verdict (ins "madc" ["hi", "cc", "f16x2"] [r "%hx", r "%hx", r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- madc-after-type: STRICTER: the syntax of 9.7.2.6 is `madc{.hi,.lo}{.cc}.type`
example : verdict (ins "madc" ["lo", "u32", "cc"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-after-type-hi-s64: STRICTER
example : verdict (ins "madc" ["hi", "s64", "cc"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madc-twice: STRICTER: the syntax of 9.7.2.6 has `.cc` once
example : verdict (ins "madc" ["lo", "cc", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-twice-hi-u64: STRICTER
example : verdict (ins "madc" ["hi", "cc", "cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madc-u16: STRICTER: `.type = { .u32, .s32, .u64, .s64 }`
example : verdict (ins "madc" ["lo", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- madc-hi-u16: STRICTER
example : verdict (ins "madc" ["hi", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- madc-s16: STRICTER
example : verdict (ins "madc" ["lo", "s16"] [r "%sh", r "%sh", r "%sh", r "%sh"])
    = .invalid := by decide +kernel
-- madc-sat: STRICTER: the syntax of 9.7.2.6 has no `.sat`
example : verdict (ins "madc" ["hi", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madc-sat-after-type: STRICTER
example : verdict (ins "madc" ["hi", "s32", "sat"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madc-sat-twice: STRICTER
example : verdict (ins "madc" ["hi", "sat", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel

/-! ### Operands

`d` and `c` have the type of `a` and `b`: a register of an integer or bit-size type of its
width (5.2.1), a component of a vector register of such a type, and as a source an integer
constant, of which the instruction reads the low bits. The bit bucket is not a destination
of `madc`: 9.2 allows `_` for "some instructions" without naming them, the section gives a
destination register and does not make it optional, and `ptxas` refuses it ("Result
discard mode is not allowed for instruction 'madc.lo'"). -/

-- madc-signed-bits
example : verdict (ins "madc" ["lo", "cc", "s32"] [r "%r", r "%s", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- madc-constants
example : verdict (ins "madc" ["lo", "u32"] [r "%r", neg 1, n 0xffffffffff, .const .warpSize])
    = .accepted := by decide +kernel
-- madc-constant-c-s64
example : verdict (ins "madc" ["hi", "cc", "s64"] [r "%d", r "%d", r "%d", neg 1])
    = .accepted := by decide +kernel
-- madc-float-constant
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", dec 1])
    = .invalid := by decide +kernel
-- madc-single-constant
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- madc-float-register
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%f", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-float-destination
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%f", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-wide-c
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- madc-narrow-b
example : verdict (ins "madc" ["hi", "cc", "u64"] [r "%d", r "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madc-narrow-c
example : verdict (ins "madc" ["hi", "u64"] [r "%d", r "%d", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- madc-component
example : verdict (ins "madc" ["lo", "cc", "u32"] [sel "%v" 0, sel "%v" 1, sel "%w" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- madc-component-64
example : verdict (ins "madc" ["hi", "u64"] [sel "%vd" 0, r "%d", sel "%vd" 1, r "%d"])
    = .accepted := by decide +kernel
-- madc-special-register
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- madc-predicate
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- madc-not-predicate
example : verdict (ins "madc" ["lo", "u32"] [r "%r", .atom (.not "%p"), r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-variable
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- madc-vector-register
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%w", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-three-operands
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- madc-five-operands
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madc-bucket
example : verdict (ins "madc" ["lo", "u32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-cc-bucket
example : verdict (ins "madc" ["lo", "cc", "u32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-bucket-u64
example : verdict (ins "madc" ["hi", "u64"] [.atom .bucket, r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madc-cc-bucket-s64
example : verdict (ins "madc" ["hi", "cc", "s64"] [.atom .bucket, r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madc-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%hx", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-half-pair-destination: STRICTER
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%hx", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-variable-offset: STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- madc-function: STRICTER: a function name is an operand of `call` and of `mov` only (6.4.4)
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%r", r "inc", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madc-kernel: STRICTER
example : verdict (ins "madc" ["hi", "u32"] [r "%r", r "%r", r "k", r "%r"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- madc-guard
example : verdict (ins "madc" ["lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- madc-guard-negated
example : verdict (ins "madc" ["hi", "cc", "s64"] [r "%d", r "%d", r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- madc-guard-component-source
example : verdict (ins "madc" ["hi", "cc", "u32"] [r "%r", sel "%v" 0, r "%r2", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- madc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "madc" ["lo", "u32"] [sel "%v" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- madc-cc-guard-component: PART
example : verdict (ins "madc" ["hi", "cc", "u64"] [sel "%vd" 1, r "%d", r "%d", r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- madc-guard-not-ptx: a form that is not PTX is invalid under a guard too
example : verdict (ins "madc" ["lo", "u32"] [sel "%v" 1, r "%f", r "%r2", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### The `madc` lines of the example of the section -/

-- madc-example-hi: `madc.hi.u32 r2,r5,r6,0;`
example : verdict (ins "madc" ["hi", "u32"] [r "%r2", r "%r", r "%r2", n 0])
    = .accepted := by decide +kernel
-- madc-example-hi-cc: `madc.hi.cc.u32 r2,r4,r7,r2;`
example : verdict (ins "madc" ["hi", "cc", "u32"] [r "%r2", r "%r", r "%r2", r "%r2"])
    = .accepted := by decide +kernel
/-! ### Which instructions are `madc`

`madc` has an opcode of its own; `mad.cc` (`Madc.claims`), integer `mad` and floating-point
`mad` claim none of its spellings. -/

open PTX.Instructions in
example : ([["lo", "u32"], ["hi", "cc", "s64"], ["cc", "u32"], ["lo", "u32", "cc"], ["lo", "f32"]].map
      fun mods => (Madc.claimsMadc { opcode := "madc", mods }, Madc.claims { opcode := "madc", mods },
        MadInt.claims { opcode := "madc", mods }, MadFloat.claims { opcode := "madc", mods }))
    = [(true, false, false, false), (true, false, false, false), (true, false, false, false),
       (true, false, false, false), (true, false, false, false)] := by decide +kernel
open PTX.Instructions in
example : (Madc.claimsMadc { opcode := "mad", mods := ["lo", "cc", "u32"] },
    Madc.claimsMadc { opcode := "addc", mods := ["cc", "u32"] }) = (false, false) := by
  decide +kernel
/-! ### The instruction is a feature

"32-bit `madc` introduced in PTX ISA version 3.0", "64-bit `madc` introduced in PTX ISA
version 4.3", and it "requires target `sm_20` or higher": the rows of `mad.cc`. -/

open PTX.Instructions in
example : (Madc.features ⟨true, u32, true, false, .bucket, .bucket, .bucket, .bucket⟩,
    Madc.features ⟨false, s64, true, true, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".u32"⟩, Madc.feature], [⟨".s64"⟩, Madc.feature, Madc.wideFeature]) := by decide +kernel

/-- Whether a kernel with `madc.lo{.cc}.t` checks under the version and for the target. -/
def on (version : Version) (sm : Nat) (t : DataType) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg t "%x", ins "madc" mods [r "%x", r "%x", r "%x", r "%x"], ret]]
      version sm)).toOption.isSome

example : (on ⟨3, 0⟩ 20 u32 ["lo", "u32"], on ⟨2, 3⟩ 20 u32 ["lo", "u32"],
    on ⟨3, 0⟩ 13 s32 ["hi", "cc", "s32"], on ⟨7, 0⟩ 75 s32 ["hi", "cc", "s32"])
    = (true, false, false, true) := by decide +kernel
example : (on ⟨4, 3⟩ 20 u64 ["lo", "cc", "u64"], on ⟨4, 2⟩ 20 s64 ["hi", "s64"],
    on ⟨4, 3⟩ 13 u64 ["hi", "u64"], on ⟨9, 2⟩ 120 s64 ["lo", "cc", "s64"])
    = (true, false, false, true) := by decide +kernel

/-! ### The carry in and the carry out

"`d = t<63..32> + c + CC.CF;` for .hi variant, `d = t<31..0> + c + CC.CF;` for .lo variant",
and "if .cc specified, carry-out from addition is written to CC.CF": the half of the
product, `c` and the flag are added as unsigned numbers of the width of the type, and the
carry is 1 where the sum does not fit. -/

section Values

open PTX.Instructions

def f (hi : Bool) (t : DataType) : Madc.Form := ⟨hi, t, true, true, .bucket, .bucket, .bucket, .bucket⟩

/-- The result and the carry of `madc.{hi,lo}.cc.t` on three values and a carry in. -/
def eval (hi : Bool) (t : DataType) (a b c : Nat) (cin : Bool) : Nat × Bool :=
  ((Madc.value (f hi t) (.ofNat _ a) (.ofNat _ b) (.ofNat _ c) cin).toNat,
   Madc.carry (f hi t) (.ofNat _ a) (.ofNat _ b) (.ofNat _ c) cin)

-- Only the carry in makes it carry: `.lo` of `0xffffffff * 1` is all ones, and `c` 0.
example : (eval false u32 0xffffffff 1 0 false, eval false u32 0xffffffff 1 0 true)
    = ((0xffffffff, false), (0, true)) := by decide +kernel
-- The half and `c` carry alone: `.hi` of `0xffffffff * 0xffffffff` is `0xfffffffe`, plus 2;
-- with the carry in as well (both would) the sum is `2^32 + 1`.
example : (eval true u32 0xffffffff 0xffffffff 2 false, eval true u32 0xffffffff 0xffffffff 2 true)
    = ((0, true), (1, true)) := by decide +kernel
-- The largest sum: a half and `c` all ones and the carry in, `2^33 - 1`.
example : (eval false u32 0xffffffff 1 0xffffffff true, eval true s64 0xffffffffffffffff 1
      0xffffffffffffffff true)
    = ((0xffffffff, true), (0xffffffffffffffff, true)) := by decide +kernel
-- `.hi` with a signed type: `-1 * 1` has the high half all ones; unsigned it is 0.
example : (eval true s32 0xffffffff 1 0 true, eval true u32 0xffffffff 1 0 true)
    = ((0, true), (1, false)) := by decide +kernel
-- 64 bits: `.lo` of all ones by all ones is 1, and `c` `2^64 - 2` with the carry in.
example : (eval false u64 0xffffffffffffffff 0xffffffffffffffff 0xfffffffffffffffe true,
    eval false u64 0xffffffffffffffff 0xffffffffffffffff 0xfffffffffffffffd true)
    = ((0, true), (0xffffffffffffffff, false)) := by decide +kernel

end Values

/-! ### Kernels

One thread. The registers are `%a`, `%b`, `%c`, `%d`, `%e`, `%one`, `%zero`, `%max`, `%r4`,
`%r5`, `%r6` and `%r7` (`.u32`, in this order), `%x0` to `%x7` (`.u64`) and `%p` and `%q`
(`.pred`). Every kernel begins with

```
mov.u32 %one, 1
mov.u32 %zero, 0
mov.u32 %max, 0xffffffff
setp.eq.u32 %p, %one, 1         // true
setp.eq.u32 %q, %one, 0         // false
mov.u32 %a, 0xdead              // and %b, %c, %d the same
```

`set1` is `add.cc.u32 %e, %max, %one`, which leaves the carry 1, and `set0` is
`add.cc.u32 %e, %one, %one`, which leaves it 0; `mad1` is `mad.lo.cc.u32 %e, %max, %max,
%max` (the low half 1, plus all ones), which leaves it 1, and `mad0` is `mad.lo.cc.u32 %e,
%one, %one, %one`, which leaves it 0. `carryTo d` is `addc.u32 d, %zero, %zero`: it puts the
carry in a register. These are kernels of `scripts/probes/madc.py` in small. -/

def regs : List Stmt :=
  ["%a", "%b", "%c", "%d", "%e", "%one", "%zero", "%max", "%r4", "%r5", "%r6", "%r7"].map (reg u32) ++
    ["%x0", "%x1", "%x2", "%x3", "%x4", "%x5", "%x6", "%x7"].map (reg u64) ++
    [reg pred "%p", reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%one", n 1], ins "mov" ["u32"] [r "%zero", n 0],
   ins "mov" ["u32"] [r "%max", n 0xffffffff],
   ins "setp" ["eq", "u32"] [r "%p", r "%one", n 1], ins "setp" ["eq", "u32"] [r "%q", r "%one", n 0]] ++
  ["%a", "%b", "%c", "%d"].map fun x => ins "mov" ["u32"] [r x, n 0xdead]

def set1 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%max", r "%one"]
def set0 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%one", r "%one"]
def mad1 : Stmt := ins "mad" ["lo", "cc", "u32"] [r "%e", r "%max", r "%max", r "%max"]
def mad0 : Stmt := ins "mad" ["lo", "cc", "u32"] [r "%e", r "%one", r "%one", r "%one"]
def setB1 : Stmt := ins "sub" ["cc", "u32"] [r "%e", r "%zero", r "%one"]
def carryTo (d : String) : Stmt := ins "addc" ["u32"] [r d, r "%zero", r "%zero"]

/-- The instructions among statements. -/
def instructions (body : List Stmt) : Nat :=
  (body.filter fun st => match st with | .instr _ => true | _ => false).length

/-- The kernel with this body after the prologue, run by one thread up to its `ret`: the
state, or why it stopped. -/
def run (body : List Stmt) : Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m
      (List.replicate (prologue.length + instructions body) ⟨0, 0⟩) ⟨M, []⟩

/-- The registers with these numbers and this type at the end. -/
def regsOf (t : DataType) (ks : List Nat) (body : List Stmt) : Option (List (Option Nat)) :=
  (run body).bind fun r => r.toOption.map fun s =>
    ks.map fun k => (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨k, ⟨t, 1⟩⟩).map BitVec.toNat

/-- `%a` to `%d` at the end. -/
def results (body : List Stmt) : Option (List (Option Nat)) := regsOf u32 [0, 1, 2, 3] body

/-- Why the kernel stopped before its `ret`, if it did. -/
def stop (body : List Stmt) : Option Stop :=
  (run body).bind fun r => match r with | .error e => some e | .ok _ => none

-- `only the carry in`: `.lo` of `0xffffffff * 1` plus 0 is all ones; with the flag 1 the
-- sum is `2^32`, and `madc.cc` leaves a carry.
example : results [set1, ins "madc" ["lo", "cc", "u32"] [r "%a", r "%max", r "%one", r "%zero"],
      carryTo "%b", set0, ins "madc" ["lo", "cc", "u32"] [r "%c", r "%max", r "%one", r "%zero"],
      carryTo "%d"]
    = some [some 0, some 1, some 0xffffffff, some 0] := by decide +kernel
-- `half and c carry`: the high half `0xfffffffe` plus 2 carries with the flag 0; with the
-- flag 1 as well (both would) it is 1 and a carry.
example : results [set0, ins "madc" ["hi", "cc", "u32"] [r "%a", r "%max", r "%max", n 2],
      carryTo "%b", set1, ins "madc" ["hi", "cc", "u32"] [r "%c", r "%max", r "%max", n 2],
      carryTo "%d"]
    = some [some 0, some 1, some 1, some 1] := by decide +kernel
-- `without .cc the flag is kept`: `1 + 0xffffffff + 1` is `2^32 + 1`, and the flag stays 1;
-- `0xffffffff + 1 + 0` is `2^32`, and the flag stays 0.
example : results [set1, ins "madc" ["lo", "u32"] [r "%a", r "%max", r "%max", r "%max"], carryTo "%b",
      set0, ins "madc" ["lo", "u32"] [r "%c", r "%max", r "%one", r "%one"], carryTo "%d"]
    = some [some 1, some 1, some 0, some 0] := by decide +kernel
-- `flag from mad.cc`: `madc` adds the carry `mad.lo.cc` left, 1 and 0.
example : results [mad1, ins "madc" ["lo", "u32"] [r "%a", r "%one", r "%one", r "%zero"], carryTo "%b",
      mad0, ins "madc" ["hi", "cc", "s32"] [r "%c", r "%max", r "%one", r "%zero"], carryTo "%d"]
    = some [some 2, some 1, some 0xffffffff, some 0] := by decide +kernel
-- `flag from madc.cc`: a chain of two `madc.cc`, the second adding the carry of the first.
example : results [set1, ins "madc" ["lo", "cc", "u32"] [r "%a", r "%max", r "%one", r "%zero"],
      ins "madc" ["lo", "cc", "u32"] [r "%b", r "%max", r "%one", r "%zero"], carryTo "%c"]
    = some [some 0, some 0, some 1, some 0xdead] := by decide +kernel
-- `guard false`: a `madc.cc` whose guard fails neither writes nor reads nor sets the flag.
example : results [set1, ins "madc" ["lo", "cc", "u32"] [r "%a", r "%one", r "%one", r "%one"] (gd "%q"),
      carryTo "%b", set0, ins "madc" ["lo", "cc", "u32"] [r "%c", r "%max", r "%max", r "%max"] (gd "%q"),
      carryTo "%d"]
    = some [some 0xdead, some 1, some 0xdead, some 0] := by decide +kernel
-- `64 bits`: `madc.lo.cc.u64` of all ones by 1, plus 0 and the flag 1.
example : results [ins "mov" ["u64"] [r "%x0", n 0xffffffffffffffff], ins "mov" ["u64"] [r "%x1", n 1],
      set1, ins "madc" ["lo", "cc", "u64"] [r "%x2", r "%x0", r "%x1", n 0], carryTo "%a",
      ins "cvt" ["u32", "u64"] [r "%b", r "%x2"]]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `after sub.cc`: the device keeps the flag of a subtraction the other way round
-- (`docs/deviations.md`, D15), and the model gives `madc` that reads it no meaning.
example : stop [setB1, ins "madc" ["lo", "u32"] [r "%a", r "%one", r "%one", r "%one"]]
    = some (.failed (.unsupported
        "a carry flag that an addition wrote and a subtraction reads, or the other way round")) := by
  decide +kernel

/-! #### The long multiplication of the section

"extended-precision multiply: `[r3,r2,r1,r0] = [r5,r4] * [r7,r6]`", the ten instructions of
the example as written, with `%a`, `%b`, `%c`, `%d` for `r0` to `r3`; and the same with
words of 64 bits (`madc.hi.u64`, `madc.hi.cc.u64`) and `%x0` to `%x3`, `%x4` to `%x7`. The
result is the exact product, of 128 and of 256 bits. -/

/-- The example of the section on the words of type `ty`, the result in `w0` to `w3` and
the factors in `w4`, `w5` and `w6`, `w7`. -/
def chain (ty : String) (w : Nat → String) : List Stmt :=
  [ins "mul" ["lo", ty] [r (w 0), r (w 4), r (w 6)],
   ins "mul" ["hi", ty] [r (w 1), r (w 4), r (w 6)],
   ins "mad" ["lo", "cc", ty] [r (w 1), r (w 5), r (w 6), r (w 1)],
   ins "madc" ["hi", ty] [r (w 2), r (w 5), r (w 6), n 0],
   ins "mad" ["lo", "cc", ty] [r (w 1), r (w 4), r (w 7), r (w 1)],
   ins "madc" ["hi", "cc", ty] [r (w 2), r (w 4), r (w 7), r (w 2)],
   ins "addc" [ty] [r (w 3), n 0, n 0],
   ins "mad" ["lo", "cc", ty] [r (w 2), r (w 5), r (w 7), r (w 2)],
   ins "madc" ["hi", ty] [r (w 3), r (w 5), r (w 7), r (w 3)]]

def w32 : Nat → String
  | 0 => "%a" | 1 => "%b" | 2 => "%c" | 3 => "%d" | 4 => "%r4" | 5 => "%r5" | 6 => "%r6" | _ => "%r7"
def w64 : Nat → String
  | 0 => "%x0" | 1 => "%x1" | 2 => "%x2" | 3 => "%x3" | 4 => "%x4" | 5 => "%x5" | 6 => "%x6" | _ => "%x7"

/-- The product of `[x5, x4]` and `[x7, x6]` in words of 32 bits. -/
def product32 (x4 x5 x6 x7 : Nat) : Option (List (Option Nat)) :=
  results ([ins "mov" ["u32"] [r "%r4", n x4], ins "mov" ["u32"] [r "%r5", n x5],
    ins "mov" ["u32"] [r "%r6", n x6], ins "mov" ["u32"] [r "%r7", n x7]] ++ chain "u32" w32)

/-- The same in words of 64 bits. -/
def product64 (x4 x5 x6 x7 : Nat) : Option (List (Option Nat)) :=
  regsOf u64 [12, 13, 14, 15] ([ins "mov" ["u64"] [r "%x4", n x4], ins "mov" ["u64"] [r "%x5", n x5],
    ins "mov" ["u64"] [r "%x6", n x6], ins "mov" ["u64"] [r "%x7", n x7]] ++ chain "u64" w64)

-- `(2^64 - 1)^2 = 2^128 - 2^65 + 1`.
example : product32 0xffffffff 0xffffffff 0xffffffff 0xffffffff
    = some [some 1, some 0, some 0xfffffffe, some 0xffffffff] := by decide +kernel
-- `0x123456789abcdef0 * 0xfedcba9876543210`.
example : product32 0x9abcdef0 0x12345678 0x76543210 0xfedcba98
    = some [some 0x5618cf00, some 0x236d88fe, some 0xd77d7422, some 0x121fa00a] := by decide +kernel
-- `(2^128 - 1)^2`, in words of 64 bits.
example : product64 0xffffffffffffffff 0xffffffffffffffff 0xffffffffffffffff 0xffffffffffffffff
    = some [some 1, some 0, some 0xfffffffffffffffe, some 0xffffffffffffffff] := by decide +kernel
-- `0x0123456789abcdeffedcba9876543210 * 0xfffffffffffffffe0000000000000003`.
example : product64 0xfedcba9876543210 0x123456789abcdef 0x3 0xfffffffffffffffe
    = some [some 0xfc962fc962fc9630, some 0x5b05b05b05b05af, some 0xfc962fc962fc9630,
      some 0x123456789abcdef] := by decide +kernel

end PTX.Tests.Instructions.MadcForms
