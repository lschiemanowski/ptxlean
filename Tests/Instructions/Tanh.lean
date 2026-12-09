module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `tanh`

What the decoder of `PTXLean/Instructions/Tanh.lean` says, with one example for each probe on
`tanh` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; which results the form allows, at the edges of the bound and of the format; some
checks of the enclosure of `tanh` (`Instructions/Enclosure.lean`) that need no other
computation; and a kernel in which the oracle chooses the result. The enclosure is compared
below 400 with `mpmath` and `decimal` in `Tests/Instructions/TanhEnclosure.lean`, and the model with an
RTX 5090 in `Tests/Instructions/TanhVectors.lean`.
-/

namespace PTX.Tests.Instructions.Tanh

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- tanh-approx
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- tanh-type-first: STRICTER: the syntax of the section has `.approx` before the type
example : verdict (ins "tanh" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- tanh-approx-twice: STRICTER: the syntax of the section has `.approx` once
example : verdict (ins "tanh" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-ftz
example : verdict (ins "tanh" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-ftz-first
example : verdict (ins "tanh" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-no-approx
example : verdict (ins "tanh" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- tanh-rn
example : verdict (ins "tanh" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- tanh-approx-rn
example : verdict (ins "tanh" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-sat
example : verdict (ins "tanh" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-relu
example : verdict (ins "tanh" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-full
example : verdict (ins "tanh" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- tanh-cc
example : verdict (ins "tanh" ["approx", "cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-satfinite
example : verdict (ins "tanh" ["approx", "satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-f64
example : verdict (ins "tanh" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- tanh-f32x2
example : verdict (ins "tanh" ["approx", "f32x2"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- tanh-integer-type
example : verdict (ins "tanh" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- tanh-bits-type
example : verdict (ins "tanh" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- tanh-type-twice
example : verdict (ins "tanh" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-single-and-half
example : verdict (ins "tanh" ["approx", "f32", "f16"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-f16: PART: half-precision `tanh` (9.7.4.9), an instruction of its own, not defined yet
example : verdict (ins "tanh" ["approx", "f16"] [r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- tanh-f16x2: PART
example : verdict (ins "tanh" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .undefined := by decide +kernel
-- tanh-bf16: PART
example : verdict (ins "tanh" ["approx", "bf16"] [r "%bh", r "%bh"])
    = .undefined := by decide +kernel
-- tanh-bf16x2: PART
example : verdict (ins "tanh" ["approx", "bf16x2"] [r "%br", r "%br"])
    = .undefined := by decide +kernel
-- tanh-bits-registers
example : verdict (ins "tanh" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- tanh-bits-source
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%br"]) = .accepted := by decide +kernel
-- tanh-integer-destination
example : verdict (ins "tanh" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- tanh-integer-source
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- tanh-signed-source
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- tanh-double-source
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- tanh-double-destination
example : verdict (ins "tanh" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- tanh-wide-bits-destination
example : verdict (ins "tanh" ["approx", "f32"] [r "%bd", r "%f"]) = .invalid := by decide +kernel
-- tanh-narrow-bits-source
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%bh"]) = .invalid := by decide +kernel
-- tanh-constant
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", dec 0.5]) = .accepted := by decide +kernel
-- tanh-negative-constant
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", .const (.un .neg (.float 2))])
    = .accepted := by decide +kernel
-- tanh-hex-constant
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x3f000000))])
    = .accepted := by decide +kernel
-- tanh-double-constant
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x3fe0000000000000))])
    = .accepted := by decide +kernel
-- tanh-integer-constant
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- tanh-hex-integer-constant
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", n 0x3f000000])
    = .invalid := by decide +kernel
-- tanh-component-source
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- tanh-component-destination
example : verdict (ins "tanh" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- tanh-component-destination-v4
example : verdict (ins "tanh" ["approx", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- tanh-bits-component-destination
example : verdict (ins "tanh" ["approx", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- tanh-components
example : verdict (ins "tanh" ["approx", "f32"] [sel "%vf" 0, sel "%vf" 1])
    = .accepted := by decide +kernel
-- tanh-component-destination-guard: DEVICE: D1. Every guarded write to a component of a vector register is refused (`scripts/probes/tanh.py` records what the device does).
example : verdict (ins "tanh" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- tanh-component-destination-guard-first: DEVICE: D1. The first component is refused with the others (`Sem.guardSafe`).
example : verdict (ins "tanh" ["approx", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- tanh-vector
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- tanh-bucket
example : verdict (ins "tanh" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- tanh-special-register
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- tanh-special-bits-register
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- tanh-one-operand
example : verdict (ins "tanh" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- tanh-three-operands
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-address-operand
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- tanh-variable
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- tanh-variable-offset
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- tanh-not-predicate
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- tanh-function: STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- tanh-kernel: STRICTER: the name of the kernel
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "k"]) = .invalid := by decide +kernel
-- tanh-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "tanh" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-pred-after-type: STRICTER
example : verdict (ins "tanh" ["approx", "f32", "pred"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- tanh-guard
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- tanh-negated-guard
example : verdict (ins "tanh" ["approx", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

/-! ### What a form needs

"Introduced in PTX ISA version 7.0", "requires `sm_75` or higher". (`ptxas` of CUDA 13.2 has
no target below `sm_75`, so the target is from the text only.) -/

def tanhOn (v : Nat × Nat) (sm : Nat) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "tanh" ["approx", "f32"] [r "%f", r "%f"], ret]]
      ⟨v.1, v.2⟩ sm)).toOption.isSome

example : (tanhOn (7, 0) 75, tanhOn (9, 2) 120, tanhOn (7, 0) 72, tanhOn (6, 5) 75,
    tanhOn (6, 5) 80) = (true, true, false, false, false) := by decide +kernel

/-! ### Which results `tanh.approx.f32` allows

A number of the sign of `a` within `2^-11` of `tanh a`, relative to it. -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Tanh.allowed (fmt.decodeNat a) (fmt.decodeNat r)

-- `tanh 0.5 = 0.46211715...`: the allowed results are `0x3eec7d0c` to `0x3eecb832`, and no
--   more; not one of the other sign, nor a NaN. `tanh` is odd.
example : (among 0x3f000000 [0x3eec7d0b, 0x3eec7d0c, 0x3eecb832, 0x3eecb833, 0xbeec7d0c,
      0x7fffffff],
    among 0xbf000000 [0xbeec7d0b, 0xbeec7d0c, 0xbeecb832, 0xbeecb833, 0x3eec7d0c])
  = ([false, true, true, false, false, false], [false, true, true, false, false]) := by
  decide +kernel
-- The single nearest `1/3`; 4.
example : (among 0x3eaaaaab [0x3ea488bd, 0x3ea488be, 0x3ea4b1e5, 0x3ea4b1e6],
    among 0x40800000 [0x3f7fb411, 0x3f7fb412, 0x3f7ff406, 0x3f7ff407, 0x3f800000])
  = ([false, true, true, false], [false, true, true, false, false]) := by decide +kernel
-- No zero and no infinity for a number.
example : among 0x3f000000 [0x00000000, 0x80000000, 0x7f800000] = [false, false, false] := by
  decide +kernel

-- Near 1. `1.0` is a result from `0x40851692` (4.159) on, where
--   `tanh a ≥ 1 / (1 + 2^-11)`, and not below; `1 + 2^-11 - 2^-23` (`0x3f800fff`) from
--   `0x41051692` (8.318) on.
example : (among 0x40851692 [0x3f800000], among 0x40851691 [0x3f800000],
    among 0x41051692 [0x3f800fff], among 0x41051691 [0x3f800fff])
  = ([true], [false], [true], [false]) := by decide +kernel
-- The lowest result: `0x3f7fdfff` (`1 - 2^-11 - 2^-24`) is one up to `0x410aa022` (8.664) and
--   not from `0x410aa023` on; `0x3f7fe000` (`1 - 2^-11`) is one at both.
example : (among 0x410aa022 [0x3f7fdfff, 0x3f7fe000], among 0x410aa023 [0x3f7fdfff, 0x3f7fe000])
  = ([true, true], [false, true]) := by decide +kernel
-- Far out, and at the cut-off of the enclosure (32): the results are `1 - 2^-11`
--   (`0x3f7fe000`) to `1 + 2^-11 - 2^-23` (`0x3f800fff`); `1 + 2^-11` (`0x3f801000`) is not
--   one, as `tanh a < 1`; nor `+Inf`.
example : (among 0x42c80000 [0x3f7fdfff, 0x3f7fe000, 0x3f800000, 0x3f800fff, 0x3f801000,
      0x7f800000],
    among 0x7f7fffff [0x3f7fdfff, 0x3f7fe000, 0x3f800fff, 0x3f801000],
    among 0xff7fffff [0xbf7fdfff, 0xbf7fe000, 0xbf800fff, 0xbf801000],
    among 0x42000000 [0x3f7fdfff, 0x3f7fe000, 0x3f800fff, 0x3f801000],
    among 0x41ffffff [0x3f7fdfff, 0x3f7fe000, 0x3f800fff, 0x3f801000])
  = ([false, true, true, true, false, false], [false, true, true, false],
     [false, true, true, false], [false, true, true, false], [false, true, true, false]) := by
  decide +kernel

-- Small: at the change of the branches of the enclosure (`2^-16`, `0x37800000`) and below it;
--   `2^-7`. About 4,096 units on either side of `a`.
example : (among 0x37800000 [0x377fdfff, 0x377fe000, 0x37800fff, 0x37801000],
    among 0x377fffff [0x377fdffe, 0x377fdfff, 0x37800fff, 0x37801000],
    among 0x3c000000 [0x3bffdeaa, 0x3bffdeab, 0x3c000f55, 0x3c000f56])
  = ([false, true, true, false], [false, true, true, false], [false, true, true, false]) := by
  decide +kernel

-- Subnormal: for `a = k · 2^-149` with `k < 2^11` only `a` itself; at `k = 2^11` the
--   number below too (`tanh a < a`), from `2^11 + 1` on the number above as well. The
--   smallest one, of either sign: itself, not a zero, not the other sign.
example : (among 0x000003ff [0x000003fe, 0x000003ff, 0x00000400],
    among 0x000007ff [0x000007fe, 0x000007ff, 0x00000800],
    among 0x00000800 [0x000007fe, 0x000007ff, 0x00000800, 0x00000801],
    among 0x00000801 [0x000007ff, 0x00000800, 0x00000801, 0x00000802, 0x00000803],
    among 0x00000001 [0x00000000, 0x00000001, 0x00000002, 0x80000001],
    among 0x80000001 [0x80000001, 0x80000000, 0x00000001])
  = ([false, true, false], [false, true, false], [false, true, true, false],
     [false, true, true, true, false], [false, true, false, false], [true, false, false]) := by
  decide +kernel

-- The table of the section: `-Inf` gives `-1.0`, `+Inf` gives `+1.0`, a zero itself, a NaN
--   a NaN; exactly these.
example : (among 0xff800000 [0xbf800000, 0xbf7fffff, 0x3f800000],
    among 0x7f800000 [0x3f800000, 0x3f800fff, 0x3f7fffff],
    among 0x00000000 [0x00000000, 0x80000000],
    among 0x80000000 [0x80000000, 0x00000000],
    among 0x7fc00000 [0x7fffffff, 0xffc00001, 0x3f800000, 0x7f800000])
  = ([true, false, false], [true, false, false], [true, false], [true, false],
     [true, true, false, false]) := by decide +kernel

/-! ### The enclosure, by itself

Checks that need no other computation of `tanh`: `tanh 0 = 0`; it is odd; `tanh 1` lies
between 0.76159415595 and 0.76159415596; the series and the exponential enclose `2^-16`
both (the series at `2^-16` itself is the claim of the branch up to it); from 32 on the
enclosure is the same, up to 1. -/

open PTX.Instructions.Enclosure in
example : (tanh 0, tanh (-1/2)) = ((0, 0), (-(tanh (1/2)).2, -(tanh (1/2)).1)) := by
  decide +kernel

open PTX.Instructions.Enclosure in
example : let e := tanh 1
    decide ((76159415595 : Rat) / 100000000000 ≤ e.1 ∧ e.2 ≤ (76159415596 : Rat) / 100000000000)
      = true := by
  decide +kernel

open PTX.Instructions.Enclosure in
example : let s := tanhSeries (pow2 (-16)); let e := tanh (pow2 (-16))
    decide (s.1 ≤ e.2 ∧ e.1 ≤ s.2 ∧ (tanh 32).2 = 1 ∧ tanh 1000 = tanh 32) = true := by
  decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f32 %a, 0f3f000000     // 0.5
1  tanh.approx.f32 %d, %a     // asks the oracle
2  tanh.approx.f32 %e, %a     // asks it again
```

The step takes the answer as it comes. That an answer which is not allowed is no behaviour
is the law `Tanh.not_behaves_exec`. -/

def kernelTanh : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3f000000)],
   ins "tanh" ["approx", "f32"] [r "%d", r "%a"],
   ins "tanh" ["approx", "f32"] [r "%e", r "%a"], ret]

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
  ((link PTX.Instructions.decoder (modOf [kernel kernelTanh])).toOption.bind fun m =>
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
example : withOracle [0x3eec7d0c] 1 = some (.inr (some 0x3eec7d0c, none, [])) := by decide +kernel
example : withOracle [0x3eecb832] 1 = some (.inr (some 0x3eecb832, none, [])) := by decide +kernel
-- Each instruction asks once; the answer that is left stays.
example : withOracle [0x3eec9a9b, 0x3eec7d0c, 5] 2
    = some (.inr (some 0x3eec9a9b, some 0x3eec7d0c, [5])) := by decide +kernel

end PTX.Tests.Instructions.Tanh
