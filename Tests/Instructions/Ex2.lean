module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `ex2`

What the decoder of `PTXLean/Instructions/Ex2.lean` says, with one example for each probe on
`ex2` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; which results the form allows, at the edges of its range and of the format; some
checks of the enclosure of the exponential (`Instructions/Enclosure.lean`) that need no
other computation; and a kernel in which the oracle chooses the result. The enclosure is
compared with Python's `decimal` in `Tests/Instructions/Ex2Enclosure.lean`, and the model
with an RTX 5090 in `Tests/Instructions/Ex2Vectors.lean`.
-/

namespace PTX.Tests.Instructions.Ex2

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- ex2-approx
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- ex2-approx-ftz
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- ex2-ftz-first: STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.ftz`, the type
example : verdict (ins "ex2" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-type-first: STRICTER
example : verdict (ins "ex2" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- ex2-ftz-after-type: STRICTER
example : verdict (ins "ex2" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-reversed: STRICTER
example : verdict (ins "ex2" ["f32", "ftz", "approx"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-approx-twice: STRICTER: the syntax of the section has `.approx` once
example : verdict (ins "ex2" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-approx-ftz-approx: STRICTER
example : verdict (ins "ex2" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-ftz-twice
example : verdict (ins "ex2" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-no-approx
example : verdict (ins "ex2" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- ex2-ftz-no-approx
example : verdict (ins "ex2" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- ex2-rn
example : verdict (ins "ex2" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- ex2-approx-rn
example : verdict (ins "ex2" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-sat
example : verdict (ins "ex2" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-relu
example : verdict (ins "ex2" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-full
example : verdict (ins "ex2" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- ex2-cc
example : verdict (ins "ex2" ["approx", "cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-satfinite
example : verdict (ins "ex2" ["approx", "satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-f64
example : verdict (ins "ex2" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- ex2-ftz-f64
example : verdict (ins "ex2" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- ex2-f32x2
example : verdict (ins "ex2" ["approx", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- ex2-integer-type
example : verdict (ins "ex2" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- ex2-bits-type
example : verdict (ins "ex2" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- ex2-type-twice
example : verdict (ins "ex2" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-single-and-half
example : verdict (ins "ex2" ["approx", "f32", "f16"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-f16: half precision (9.7.4.10, `Instructions/Ex2Half.lean`)
example : verdict (ins "ex2" ["approx", "f16"] [r "%fh", r "%fh"]) = .accepted := by decide +kernel
-- ex2-f16x2: half precision; the section lists `.f16x2` registers for `.f16x2`
example : verdict (ins "ex2" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- ex2-bf16: half precision
example : verdict (ins "ex2" ["approx", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- ex2-bf16x2: half precision
example : verdict (ins "ex2" ["approx", "ftz", "bf16x2"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- ex2-bits-registers
example : verdict (ins "ex2" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- ex2-bits-source
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [r "%f", r "%br"])
    = .accepted := by decide +kernel
-- ex2-integer-destination
example : verdict (ins "ex2" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- ex2-integer-source
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- ex2-signed-source
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- ex2-double-source
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- ex2-double-destination
example : verdict (ins "ex2" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- ex2-wide-bits-destination
example : verdict (ins "ex2" ["approx", "f32"] [r "%bd", r "%f"]) = .invalid := by decide +kernel
-- ex2-narrow-bits-source
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%bh"]) = .invalid := by decide +kernel
-- ex2-constant
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- ex2-negative-constant
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [r "%f", .const (.un .neg (.float 2))])
    = .accepted := by decide +kernel
-- ex2-hex-constant
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- ex2-double-constant
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- ex2-integer-constant
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- ex2-hex-integer-constant
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", n 0x40000000])
    = .invalid := by decide +kernel
-- ex2-component-source
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- ex2-component-destination
example : verdict (ins "ex2" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- ex2-component-destination-v4
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- ex2-bits-component-destination
example : verdict (ins "ex2" ["approx", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- ex2-components
example : verdict (ins "ex2" ["approx", "f32"] [sel "%vf" 0, sel "%vf" 1])
    = .accepted := by decide +kernel
-- ex2-component-destination-guard: DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/ex2.py`).
example : verdict (ins "ex2" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- ex2-component-destination-guard-first: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- ex2-vector
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- ex2-bucket
example : verdict (ins "ex2" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- ex2-special-register
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- ex2-special-bits-register
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- ex2-one-operand
example : verdict (ins "ex2" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- ex2-three-operands
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-address-operand
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ex2-variable
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- ex2-variable-offset
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- ex2-not-predicate
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- ex2-function: STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- ex2-kernel: STRICTER: the name of the kernel
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [r "%f", r "k"])
    = .invalid := by decide +kernel
-- ex2-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "ex2" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-pred-after-type: STRICTER
example : verdict (ins "ex2" ["approx", "f32", "pred"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- ex2-guard
example : verdict (ins "ex2" ["approx", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- ex2-negated-guard
example : verdict (ins "ex2" ["approx", "ftz", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

/-! ### What a form needs

`ex2.approx.f32` is "supported on all target architectures", from PTX 1.4 with its
modifiers: it needs nothing but its type, on every target. (`ptxas` of CUDA 13.2 has no
target below `sm_75`, so there is no probe.) -/

def ex2On (sm : Nat) (mods : List String) : Bool :=
  (check table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "ex2" mods [r "%f", r "%f"], ret]] ⟨9, 2⟩ sm)).toOption.isSome

example : (ex2On 13 ["approx", "f32"], ex2On 13 ["approx", "ftz", "f32"],
    ex2On 120 ["approx", "ftz", "f32"]) = (true, true, true) := by decide +kernel

/-! ### Which results `ex2.approx.f32` allows

A result within two units in the last place of the correctly rounded `2^a`; the unit is the
larger of the one there and the one at the result (`withinUlpsOfRounded`). -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Ex2.allowed fmt ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `2^1 = 2`, a power of two: the unit below it is half the one above, so four numbers below
--   are allowed and two above, and no more.
example : among false 0x3f800000 [0x3ffffffb, 0x3ffffffc, 0x3fffffff, 0x40000000, 0x40000002,
    0x40000003] = [false, true, true, true, true, false] := by decide +kernel
-- `2^10 = 1024`; with `.ftz` the same.
example : among true 0x41200000 [0x447ffffb, 0x447ffffc, 0x44800002, 0x44800003]
    = [false, true, true, false] := by decide +kernel

-- `2^0.5 = √2`, correctly rounded `0x3fb504f3`: two numbers on either side, not three; not a
--   negative number, nor a NaN.
example : among false 0x3f000000 [0x3fb504f0, 0x3fb504f1, 0x3fb504f3, 0x3fb504f5, 0x3fb504f6,
    0xbfb504f3, 0x7fffffff] = [false, true, true, true, false, false, false] := by
  decide +kernel
-- `2^a` for the single nearest `1/3`: correctly rounded `0x3fa14518`.
example : among false 0x3eaaaaab [0x3fa14515, 0x3fa14516, 0x3fa1451a, 0x3fa1451b]
    = [false, true, true, false] := by decide +kernel

-- The table of the section: `-Inf` gives `+0`, a zero `+1`, `+Inf` gives `+Inf`, a NaN a
--   NaN; exactly these.
example : among false 0xff800000 [0x00000000, 0x80000000, 0x00000001] = [true, false, false] := by
  decide +kernel
example : (among false 0x00000000 [0x3f800000, 0x3f7fffff, 0x3f800001],
    among true 0x80000000 [0x3f800000, 0x3f7fffff, 0x3f800001])
  = ([true, false, false], [true, false, false]) := by decide +kernel
example : among false 0x7f800000 [0x7f800000, 0x7f7fffff, 0x7fffffff] = [true, false, false] := by
  decide +kernel
example : (among false 0x7fc00000 [0x7fffffff, 0xff800001, 0x7f800000, 0x3f800000],
    among true 0xffc12345 [0x7fc00000, 0x00000000])
  = ([true, true, false, false], [true, false]) := by decide +kernel

-- A subnormal operand: without `.ftz` `2^a` is next to 1, and the bound is that of 1 (four
--   numbers below, two above); with `.ftz` it is a zero, and the result is `+1` exactly.
example : (among false 0x00000001 [0x3f7ffffb, 0x3f7ffffc, 0x3f800000, 0x3f800002, 0x3f800003],
    among false 0x807fffff [0x3f7ffffb, 0x3f7ffffc, 0x3f800002, 0x3f800003])
  = ([false, true, true, true, false], [false, true, true, false]) := by decide +kernel
example : (among true 0x00000001 [0x3f800000, 0x3f800001, 0x3f7fffff],
    among true 0x807fffff [0x3f800000, 0x3f7fffff])
  = ([true, false, false], [true, false]) := by decide +kernel

-- The top: `128 - 2^-17` gives `2^128 · (1 - 5.3 · 10^-6)`, correctly rounded `0x7f7fffa7`,
--   88 numbers below the largest; not `+Inf`.
example : among false 0x42ffffff [0x7f7fffa4, 0x7f7fffa5, 0x7f7fffa9, 0x7f7fffaa, 0x7f800000]
    = [false, true, true, false, false] := by decide +kernel
-- From 128 on `2^a` is beyond the format, and rounds to `+Inf`, which counts as `2^128`
--   (`withinUlpsOfRounded`): `+Inf` and the four largest numbers are within two of its units.
example : (among false 0x43000000 [0x7f800000, 0x7f7fffff, 0x7f7ffffc, 0x7f7ffffb, 0xff800000],
    among true 0x7f7fffff [0x7f800000, 0x7f7ffffc, 0x7f7ffffb])
  = ([true, true, true, false, false], [true, true, false]) := by decide +kernel

-- The bottom: `2^-126` is the smallest normal number. Without `.ftz` two numbers on either
--   side; with it, `+0` in place of the subnormal ones.
example : (among false 0xc2fc0000 [0x007ffffd, 0x007ffffe, 0x00800000, 0x00800002, 0x00800003],
    among true 0xc2fc0000 [0x00000000, 0x007fffff, 0x00800000, 0x00800002, 0x00800003])
  = ([false, true, true, true, false], [true, false, true, true, false]) := by decide +kernel
-- Just above -126 `2^a` is normal (`0x0080002c`), just below subnormal (`0x007fffd4`), and
--   with `.ftz` flushed to `+0`; `2^-127` is subnormal.
example : (among false 0xc2fbffff [0x0080002a, 0x0080002e, 0x00000000],
    among true 0xc2fbffff [0x0080002a, 0x0080002e, 0x00000000],
    among false 0xc2fc0001 [0x007fffd2, 0x007fffd6, 0x00000000],
    among true 0xc2fc0001 [0x00000000, 0x80000000, 0x007fffd4, 0x00800000],
    among true 0xc2fe0000 [0x00000000, 0x00400000])
  = ([true, true, false], [true, true, false], [true, true, false],
     [true, false, false, false], [true, false]) := by decide +kernel
-- `2^-149` is the smallest subnormal number: `+0` is within two of its units, and so are
--   the next two numbers. `2^-149.5` rounds to it as well.
example : (among false 0xc3150000 [0x00000000, 0x00000001, 0x00000003, 0x00000004, 0x80000000],
    among false 0xc3157fff [0x00000000, 0x00000003, 0x00000004],
    among true 0xc3150000 [0x00000000, 0x00000001, 0x00800000])
  = ([true, true, true, false, false], [true, true, false], [true, false, false]) := by
  decide +kernel
-- At -150 and below `2^a` is at most half the smallest subnormal number and rounds to
--   `+0` (at -150 a tie, to the even `+0`): `+0` and the two smallest numbers, without
--   `.ftz`; with it only `+0`.
example : (among false 0xc3160000 [0x00000000, 0x00000001, 0x00000002, 0x00000003, 0x80000000],
    among false 0xff7fffff [0x00000000, 0x00000002, 0x00000003],
    among true 0xc3160000 [0x00000000, 0x00000001, 0x80000000])
  = ([true, true, true, false, false], [true, true, false], [true, false, false]) := by
  decide +kernel

-- A result of `ex2` is not negative: not a number of the other sign, though its magnitude is
--   within the bound (at -149 `-2^-149` is two units from `2^-149`), and not `-0`; at -149
--   and at -150, with `.ftz` and without, and next to 1.
example : (among false 0xc3150000 [0x80000001, 0x80000000],
    among true 0xc3150000 [0x80000001, 0x80000000],
    among false 0xc3160000 [0x80000001, 0x80000000],
    among true 0xc3160000 [0x80000001, 0x80000000],
    among false 0x00000001 [0xbf800000, 0xbf7fffff])
  = ([false, false], [false, false], [false, false], [false, false], [false, false]) := by
  decide +kernel

/-! ### The edges of `withinUlpsOfRounded`

The test of `Instructions/Floats.lean` from a value already rounded, at a zero, an infinity
and a NaN. -/

open PTX.Instructions in
example : ([FVal.zero false, .zero true, .finite (pow2 (-149)), .finite (2 * pow2 (-149)),
      .finite (3 * pow2 (-149)), .finite (-pow2 (-149))].map
      (withinUlpsOfRounded .binary32 2 false (.zero false)),
    [FVal.zero false, .finite (pow2 (-149))].map
      (withinUlpsOfRounded .binary32 2 true (.zero false)),
    [FVal.nan, .zero false].map (withinUlpsOfRounded .binary32 2 false .nan),
    [FVal.inf true, .inf false, .finite (-FloatFormat.binary32.maxFinite)].map
      (withinUlpsOfRounded .binary32 1 false (.inf true)))
  = ([true, false, true, true, false, false], [true, false], [true, false],
     [true, false, true]) := by decide +kernel

open PTX.Instructions in
-- The sign of the rounded value: of a number, and of an infinity.
example : ([FVal.finite (pow2 (-149)), .zero false, .finite (-pow2 (-149)), .zero true].map
      (withinUlpsOfRounded .binary32 2 false (.finite (pow2 (-149)))),
    [FVal.inf false, .finite FloatFormat.binary32.maxFinite,
      .finite (-FloatFormat.binary32.maxFinite), .inf true].map (withinUlpsOfRounded .binary32 2 false (.inf false)))
  = ([true, true, false, false], [true, true, false, false]) := by decide +kernel

/-! ### The enclosure, by itself

Checks that need no other computation of the exponential: at an integer the enclosure is
the power of two itself; `2^(1/2)` squared and `2^(1/3)` cubed enclose 2; `2^a · 2^-a`
encloses 1; `e^0` is 1; `e^1` lies between 2.71828 and 2.71829. -/

open PTX.Instructions.Enclosure in
example : (exp2 5, exp2 (-149), exp2 0, exp (0 : Rat))
    = ((32, 32), (pow2 (-149), pow2 (-149)), (1, 1), (1, 1)) := by decide +kernel

open PTX.Instructions.Enclosure in
example : let h := exp2 (1/2); let t := exp2 (1/3); let p := exp2 (37/10); let m := exp2 (-37/10)
    decide (h.1 * h.1 ≤ 2 ∧ 2 ≤ h.2 * h.2 ∧ t.1 * t.1 * t.1 ≤ 2 ∧ 2 ≤ t.2 * t.2 * t.2 ∧
      p.1 * m.1 ≤ 1 ∧ 1 ≤ p.2 * m.2) = true := by decide +kernel

open PTX.Instructions.Enclosure in
example : let e := exp 1
    decide ((271828 : Rat) / 100000 ≤ e.1 ∧ e.2 ≤ (271829 : Rat) / 100000) = true := by
  decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f32 %a, 0f3f000000     // 0.5
1  ex2.approx.f32 %d, %a      // asks the oracle
2  ex2.approx.ftz.f32 %e, %a  // asks it again
```

The step takes the answer as it comes. That an answer which is not allowed is no behaviour
is the law `Ex2.not_behaves_exec`. -/

def kernelEx2 : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3f000000)],
   ins "ex2" ["approx", "f32"] [r "%d", r "%a"],
   ins "ex2" ["approx", "ftz", "f32"] [r "%e", r "%a"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the `mov` and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelEx2])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 1 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨1, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨2, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step: the instruction always asks.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- Each of the allowed results can be the answer.
example : withOracle [0x3fb504f3] 1 = some (.inr (some 0x3fb504f3, none, [])) := by decide +kernel
example : withOracle [0x3fb504f1] 1 = some (.inr (some 0x3fb504f1, none, [])) := by decide +kernel
-- Each form asks once; the answer that is left stays.
example : withOracle [0x3fb504f4, 0x3fb504f2, 5] 2
    = some (.inr (some 0x3fb504f4, some 0x3fb504f2, [5])) := by decide +kernel

end PTX.Tests.Instructions.Ex2
