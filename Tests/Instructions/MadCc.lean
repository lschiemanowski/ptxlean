module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mad.cc` (9.7.2.5)

What the decoder of `PTXLean/Instructions/Madc.lean` says, with one example for each probe
on `mad.cc` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `mad` is `mad.cc`; the
feature rows; what the forms compute at the edges of the carry; and kernels of one thread
in which an `addc` reads the carry `mad.cc` wrote.

What the device gives for the forms is in `Tests/Instructions/MadCcVectors.lean`, which
`scripts/probes/mad-cc-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.MadCc

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms

`mad{.hi,.lo}.cc.type` with `.type = { .u32, .s32, .u64, .s64 }`. -/

-- madcc-lo-u32
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madcc-hi-u32
example : verdict (ins "mad" ["hi", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- madcc-lo-s32
example : verdict (ins "mad" ["lo", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madcc-hi-s32
example : verdict (ins "mad" ["hi", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- madcc-lo-u64
example : verdict (ins "mad" ["lo", "cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madcc-hi-u64
example : verdict (ins "mad" ["hi", "cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madcc-lo-s64
example : verdict (ins "mad" ["lo", "cc", "s64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- madcc-hi-s64
example : verdict (ins "mad" ["hi", "cc", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- madcc-no-mode: the block writes the mode in braces; `ptxas` refuses a `mad.cc` without one,
-- and the semantics gives a result only for `.hi` and for `.lo`
example : verdict (ins "mad" ["cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-no-mode-s64
example : verdict (ins "mad" ["cc", "s64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madcc-wide
example : verdict (ins "mad" ["wide", "cc", "u32"] [r "%d", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- madcc-u16
example : verdict (ins "mad" ["lo", "cc", "u16"] [r "%h", r "%h", r "%h", r "%h"])
    = .invalid := by decide +kernel
-- madcc-b32
example : verdict (ins "mad" ["lo", "cc", "b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- madcc-f32
example : verdict (ins "mad" ["lo", "cc", "f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- madcc-sat
example : verdict (ins "mad" ["hi", "sat", "cc", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madcc-sat-after-cc
example : verdict (ins "mad" ["hi", "cc", "sat", "s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- madcc-before-mode
example : verdict (ins "mad" ["cc", "lo", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-two-modes
example : verdict (ins "mad" ["hi", "lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-two-types
example : verdict (ins "mad" ["lo", "cc", "u32", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-ftz
example : verdict (ins "mad" ["lo", "ftz", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-rounding
example : verdict (ins "mad" ["lo", "cc", "rn", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-pred-modifier
example : verdict (ins "mad" ["lo", "cc", "pred", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-after-type: STRICTER: the syntax of 9.7.2.5 is `mad{.hi,.lo}.cc.type`
example : verdict (ins "mad" ["lo", "u32", "cc"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-after-type-hi-s64: STRICTER
example : verdict (ins "mad" ["hi", "s64", "cc"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- madcc-twice: STRICTER: the syntax of 9.7.2.5 has `.cc` once
example : verdict (ins "mad" ["lo", "cc", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel

/-! ### Operands

`d` and `c` have the type of `a` and `b`: a register of an integer or bit-size type of its
width (5.2.1), a component of a vector register of such a type, and as a source an integer
constant, of which the instruction reads the low bits. -/

-- madcc-signed-bits
example : verdict (ins "mad" ["lo", "cc", "s32"] [r "%r", r "%s", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- madcc-constants
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", neg 1, n 0xffffffffff, .const .warpSize])
    = .accepted := by decide +kernel
-- madcc-constant-c-s64
example : verdict (ins "mad" ["lo", "cc", "s64"] [r "%d", r "%d", r "%d", neg 1])
    = .accepted := by decide +kernel
-- madcc-float-constant
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", dec 1])
    = .invalid := by decide +kernel
-- madcc-single-constant: `0f3F800000`, the bits of a single-precision 1.0
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", .const (.f32Bits 0x3F800000)])
    = .invalid := by decide +kernel
-- madcc-float-register
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%f", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-float-destination
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%f", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-wide-c
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%d"])
    = .invalid := by decide +kernel
-- madcc-narrow-b
example : verdict (ins "mad" ["hi", "cc", "u64"] [r "%d", r "%d", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- madcc-component
example : verdict (ins "mad" ["lo", "cc", "u32"] [sel "%v" 0, sel "%v" 1, sel "%w" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- madcc-component-64
example : verdict (ins "mad" ["hi", "cc", "u64"] [sel "%vd" 0, r "%d", sel "%vd" 1, r "%d"])
    = .accepted := by decide +kernel
-- madcc-bucket
example : verdict (ins "mad" ["lo", "cc", "u32"] [.atom .bucket, r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-special-register
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%laneid"])
    = .invalid := by decide +kernel
-- madcc-predicate
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%p"])
    = .invalid := by decide +kernel
-- madcc-not-predicate
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", .atom (.not "%p"), r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-variable
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "g"])
    = .invalid := by decide +kernel
-- madcc-vector-register
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%w", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-three-operands
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- madcc-five-operands
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- madcc-half-pair-register: STRICTER: 5.2.1 does not make `.f16x2` compatible with an integer type
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%hx", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-half-pair-destination: STRICTER
example : verdict (ins "mad" ["hi", "cc", "u32"] [r "%hx", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-variable-offset: STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- madcc-function: STRICTER: a function name is an operand of `call` and of `mov` only (6.4.4)
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "inc", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- madcc-kernel: STRICTER
example : verdict (ins "mad" ["hi", "cc", "u32"] [r "%r", r "%r", r "k", r "%r"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- madcc-guard
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- madcc-guard-negated
example : verdict (ins "mad" ["hi", "cc", "s64"] [r "%d", r "%d", r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- madcc-guard-component-source
example : verdict (ins "mad" ["hi", "cc", "u32"] [r "%r", sel "%v" 0, r "%r2", sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- madcc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "mad" ["lo", "cc", "u32"] [sel "%v" 1, r "%r", r "%r2", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- madcc-guard-not-ptx: a form that is not PTX is invalid under a guard too
example : verdict (ins "mad" ["lo", "cc", "u32"] [sel "%v" 1, r "%f", r "%r2", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- madcc-example: `mad.lo.cc.u32 r,p,q,r;`
example : verdict (ins "mad" ["lo", "cc", "u32"] [r "%r", r "%r2", r "%br", r "%r"])
    = .accepted := by decide +kernel

/-! ### Which `mad` is `mad.cc`

A `mad` with `.cc` that has a mode or an integer type, or names no floating-point type.
Integer `mad` claims none with `.cc`; floating-point `mad` the ones with `.cc`, floating-point
types and neither a mode nor an integer type (`mad.cc.f32`, which it calls invalid). -/

open PTX.Instructions in
example : ([["lo", "cc", "u32"], ["cc", "u32"], ["lo", "u32", "cc"], ["cc"], ["lo", "cc", "f32"],
      ["hi", "sat", "cc", "s32"], ["cc", "f32"], ["rn", "cc", "f32"], ["lo", "u32"], ["rn", "f32"]].map
      fun mods => (Madc.claims { opcode := "mad", mods }, MadInt.claims { opcode := "mad", mods },
        MadFloat.claims { opcode := "mad", mods }))
    = [(true, false, false), (true, false, false), (true, false, false), (true, false, false),
       (true, false, false), (true, false, false), (false, false, true), (false, false, true),
       (false, true, false), (false, false, true)] := by decide +kernel
open PTX.Instructions in
example : (Madc.claims { opcode := "madc", mods := ["lo", "cc", "u32"] },
    Madc.claims { opcode := "mad24", mods := ["lo", "cc", "u32"] }) = (false, false) := by
  decide +kernel
-- `madc` (9.7.2.6) is decided by its own decoder (`Madc.decodeMadc`).
example : verdict (ins "madc" ["lo", "cc", "u32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel

/-! ### The instruction is a feature

"32-bit `mad.cc` introduced in PTX ISA version 3.0", "64-bit `mad.cc` introduced in PTX ISA
version 4.3", and it "requires target `sm_20` or higher". -/

open PTX.Instructions in
example : (Madc.features ⟨true, u32, false, true, .bucket, .bucket, .bucket, .bucket⟩,
    Madc.features ⟨false, s64, false, true, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".u32"⟩, Madc.feature], [⟨".s64"⟩, Madc.feature, Madc.wideFeature]) := by decide +kernel

/-- Whether a kernel with `mad.lo.cc.t` checks under the version and for the target. -/
def on (version : Version) (sm : Nat) (t : DataType) (name : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg t "%x", ins "mad" ["lo", "cc", name] [r "%x", r "%x", r "%x", r "%x"], ret]]
      version sm)).toOption.isSome

example : (on ⟨3, 0⟩ 20 u32 "u32", on ⟨2, 3⟩ 20 u32 "u32", on ⟨3, 0⟩ 13 s32 "s32", on ⟨7, 0⟩ 75 s32 "s32")
    = (true, false, false, true) := by decide +kernel
example : (on ⟨4, 3⟩ 20 u64 "u64", on ⟨4, 2⟩ 20 s64 "s64", on ⟨4, 3⟩ 13 u64 "u64", on ⟨9, 2⟩ 120 s64 "s64")
    = (true, false, false, true) := by decide +kernel

/-! ### The carry is that of the addition

"`d = t<63..32> + c;` for .hi variant, `d = t<31..0> + c;` for .lo variant", and the
"carry-out from addition is written to CC.CF": the half of the product and `c` are added as
unsigned numbers of the width of the type, and the carry is 1 where the sum does not fit.
Nothing of the other half goes into the sum, and no carry is added before. -/

section Values

open PTX.Instructions

def f (hi : Bool) (t : DataType) : Madc.Form := ⟨hi, t, false, true, .bucket, .bucket, .bucket, .bucket⟩

/-- The result and the carry of `mad.{hi,lo}.cc.t` on three values. -/
def eval (hi : Bool) (t : DataType) (a b c : Nat) : Nat × Bool :=
  ((Madc.value (f hi t) (.ofNat _ a) (.ofNat _ b) (.ofNat _ c) false).toNat,
   Madc.carry (f hi t) (.ofNat _ a) (.ofNat _ b) (.ofNat _ c) false)

-- `.lo`: the low half of `0xffffffff * 0xffffffff` is 1; with `c` all ones the sum is `2^32`.
example : eval false u32 0xffffffff 0xffffffff 0xffffffff = (0, true) := by decide +kernel
-- `.lo`: the low half all ones (`0xffffffff * 1`), and `c` 0 or 1.
example : (eval false u32 0xffffffff 1 0, eval false u32 0xffffffff 1 1)
    = ((0xffffffff, false), (0, true)) := by decide +kernel
-- `.hi`: the high half of `0xffffffff * 0xffffffff` is `0xfffffffe`; with 1 it is all ones and
-- no carry, with 2 the sum is `2^32`. The low half, 1, is not added.
example : (eval true u32 0xffffffff 0xffffffff 1, eval true u32 0xffffffff 0xffffffff 2)
    = ((0xffffffff, false), (0, true)) := by decide +kernel
-- `.hi` with a signed type: `-1 * 1` is -1, whose high half is all ones; with `c` 1 a carry.
-- Unsigned, the high half of `0xffffffff * 1` is 0, and there is none.
example : (eval true s32 0xffffffff 1 1, eval true u32 0xffffffff 1 1)
    = ((0, true), (1, false)) := by decide +kernel
-- `.hi.s32` of the smallest signed number by itself: `2^62`, high half `2^30`.
example : eval true s32 0x80000000 0x80000000 0xc0000000 = (0, true) := by decide +kernel
-- 64 bits: `.lo` and `.hi` of all ones by all ones with `c` all ones.
example : (eval false u64 0xffffffffffffffff 0xffffffffffffffff 0xffffffffffffffff,
    eval true u64 0xffffffffffffffff 0xffffffffffffffff 0xffffffffffffffff,
    eval true s64 0xffffffffffffffff 0xffffffffffffffff 0xffffffffffffffff)
    = ((0, true), (0xfffffffffffffffd, true), (0xffffffffffffffff, false)) := by decide +kernel
-- With a carry in, as `madc` will have it: `0xffffffff * 1 + 0 + 1` is `2^32`.
example : ((Madc.value (f false u32) 0xffffffff 1 0 true).toNat, Madc.carry (f false u32) 0xffffffff 1 0 true)
    = (0, true) := by decide +kernel

end Values

/-! ### Kernels

One thread. The registers are `%a`, `%b`, `%c`, `%d`, `%e`, `%one`, `%zero` and `%max`
(`.u32`, in this order), `%x`, `%y` and `%z` (`.u64`) and `%p` and `%q` (`.pred`). Every
kernel begins with

```
0  mov.u32 %one, 1
1  mov.u32 %zero, 0
2  mov.u32 %max, 0xffffffff
3  setp.eq.u32 %p, %one, 1         // true
4  setp.eq.u32 %q, %one, 0         // false
5  mov.u32 %a, 0xdead              // and %b, %c, %d the same
```

`set1` is `add.cc.u32 %e, %max, %one`, which leaves the carry 1, and `set0` is
`add.cc.u32 %e, %one, %one`, which leaves it 0. `carryTo d` is `addc.u32 d, %zero, %zero`:
it puts the carry in a register. These are the kernels of `scripts/probes/mad-cc.py` in
small: there the flag is set to 0 and to 1 before each case and read by the same `addc`. -/

def regs : List Stmt :=
  ["%a", "%b", "%c", "%d", "%e", "%one", "%zero", "%max"].map (reg u32) ++
    [reg u64 "%x", reg u64 "%y", reg u64 "%z", reg pred "%p", reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%one", n 1], ins "mov" ["u32"] [r "%zero", n 0],
   ins "mov" ["u32"] [r "%max", n 0xffffffff],
   ins "setp" ["eq", "u32"] [r "%p", r "%one", n 1], ins "setp" ["eq", "u32"] [r "%q", r "%one", n 0]] ++
  ["%a", "%b", "%c", "%d"].map fun x => ins "mov" ["u32"] [r x, n 0xdead]

def set1 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%max", r "%one"]
def set0 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%one", r "%one"]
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

/-- The registers `%a` to `%d` (0 to 3) at the end. -/
def results (body : List Stmt) : Option (List (Option Nat)) :=
  (run body).bind fun r => r.toOption.map fun s =>
    (List.range 4).map fun k =>
      (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

-- `lo carry`: `0xffffffff * 0xffffffff` has the low half 1, and `+ 0xffffffff` carries.
example : results [set0, ins "mad" ["lo", "cc", "u32"] [r "%a", r "%max", r "%max", r "%max"], carryTo "%b"]
    = some [some 0, some 1, some 0xdead, some 0xdead] := by decide +kernel
-- `flag before not read`: with the flag 1 before, `0xffffffff * 1 + 0` is all ones and no carry.
example : results [set1, ins "mad" ["lo", "cc", "u32"] [r "%a", r "%max", r "%one", r "%zero"], carryTo "%b"]
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `hi carry`: the high half `0xfffffffe` plus 2.
example : results [set0, ins "mad" ["hi", "cc", "u32"] [r "%a", r "%max", r "%max", n 2], carryTo "%b",
      ins "mad" ["hi", "cc", "u32"] [r "%c", r "%max", r "%max", r "%one"], carryTo "%d"]
    = some [some 0, some 1, some 0xffffffff, some 0] := by decide +kernel
-- `hi signed`: `-1 * 1` has the high half all ones.
example : results [set0, ins "mad" ["hi", "cc", "s32"] [r "%a", r "%max", r "%one", r "%one"], carryTo "%b"]
    = some [some 0, some 1, some 0xdead, some 0xdead] := by decide +kernel
-- `guard false keeps carry`: a `mad.cc` whose guard fails neither writes nor sets the flag.
example : results [set1, ins "mad" ["lo", "cc", "u32"] [r "%a", r "%one", r "%one", r "%one"] (gd "%q"),
      carryTo "%b", set0, ins "mad" ["lo", "cc", "u32"] [r "%c", r "%max", r "%max", r "%max"] (gd "%q"),
      carryTo "%d"]
    = some [some 0xdead, some 1, some 0xdead, some 0] := by decide +kernel
-- `section example`: `mad.lo.cc.u32 r,p,q,r;` with `r` = 0xffffffff and `p * q` = `2^32 + 1`
-- (`641 * 6700417`): the low half 1, and the sum `2^32`.
example : results [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["u32"] [r "%c", n 641],
      ins "mov" ["u32"] [r "%d", n 6700417], set0,
      ins "mad" ["lo", "cc", "u32"] [r "%a", r "%c", r "%d", r "%a"], carryTo "%b"]
    = some [some 0, some 1, some 641, some 6700417] := by decide +kernel
-- `64 bits`: the carry out of 64 bits.
example : results [ins "mov" ["u64"] [r "%x", n 0xffffffffffffffff], ins "mov" ["u64"] [r "%y", n 1], set0,
      ins "mad" ["lo", "cc", "u64"] [r "%z", r "%x", r "%y", r "%y"], carryTo "%a"]
    = some [some 1, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `extended-precision product`: `[%b, %a] = 0xffffffff * 0xffffffff + 0xffffffff` with
-- `mad.lo.cc` and the carry into the high word by `addc`, as `madc` will do it:
-- `0xfffffffe_00000001 + 0xffffffff = 0xffffffff_00000000`.
example : results [ins "mad" ["lo", "cc", "u32"] [r "%a", r "%max", r "%max", r "%max"],
      ins "mul" ["hi", "u32"] [r "%b", r "%max", r "%max"],
      ins "addc" ["u32"] [r "%b", r "%b", r "%zero"]]
    = some [some 0, some 0xffffffff, some 0xdead, some 0xdead] := by decide +kernel

end PTX.Tests.Instructions.MadCc
