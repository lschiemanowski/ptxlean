module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `rcp.approx.ftz.f64`

What the decoder of `PTXLean/Instructions/RcpApproxFtzF64.lean` says, with one example for
each probe of the section of 9.7.3.14 in `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes of this form in the section
of `rcp` have theirs in `Tests/Instructions/Rcp.lean`); when the instruction is available;
which results it allows; and a kernel in which the oracle chooses the result. The model is
compared with an RTX 5090 in `Tests/Instructions/RcpApproxFtzF64Vectors.lean`.
-/

namespace PTX.Tests.Instructions.RcpApproxFtzF64

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- The form of the syntax (`rcp-approx-ftz-f64` of the section of `rcp`), and with a guard.
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- rcpf64-ftz-approx: STRICTER
example : verdict (ins "rcp" ["ftz", "approx", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-type-first: STRICTER
example : verdict (ins "rcp" ["f64", "approx", "ftz"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-ftz-after-type: STRICTER
example : verdict (ins "rcp" ["approx", "f64", "ftz"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-approx-twice: STRICTER
example : verdict (ins "rcp" ["approx", "approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-ftz-twice
example : verdict (ins "rcp" ["approx", "ftz", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-pred-modifier: STRICTER
example : verdict (ins "rcp" ["approx", "ftz", "pred", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-sat
example : verdict (ins "rcp" ["approx", "ftz", "sat", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-rounded
example : verdict (ins "rcp" ["rn", "approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-two-types
example : verdict (ins "rcp" ["approx", "ftz", "f32", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-bits-type
example : verdict (ins "rcp" ["approx", "ftz", "b64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-guard
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%fd"] (gd "%p"))
    = .accepted := by decide +kernel
-- rcpf64-negated-guard
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%fd"] (gd "%p" true))
    = .accepted := by decide +kernel
-- rcpf64-bits-source
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%bd"])
    = .accepted := by decide +kernel
-- rcpf64-integer-destination
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%d", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-single-source
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- rcpf64-double-constant
example : verdict (ins "rcp" ["approx", "ftz", "f64"]
    [r "%fd", .atom (.imm (.f64Bits 0x4000000000000000))]) = .accepted := by decide +kernel
-- rcpf64-negative-constant
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", .const (.un .neg (.float (5 / 2)))])
    = .accepted := by decide +kernel
-- rcpf64-integer-constant
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", n 2])
    = .invalid := by decide +kernel
-- rcpf64-hex-integer-constant
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", n 0x4000000000000000])
    = .invalid := by decide +kernel
-- rcpf64-single-constant: STRICTER
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", .atom (.imm (.f32Bits 0x40000000))])
    = .invalid := by decide +kernel
-- rcpf64-component-source
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", sel "%vd" 1])
    = .accepted := by decide +kernel
-- rcpf64-components
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [sel "%vd" 1, sel "%vd" 0])
    = .accepted := by decide +kernel
-- rcpf64-single-component
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [sel "%vf" 0, r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-guard-component: DEVICE (D1)
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [sel "%vd" 1, r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- rcpf64-guard-first-component: DEVICE (D1)
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [sel "%vd" 0, r "%fd"] (gd "%p" true))
    = .undefined := by decide +kernel
-- rcpf64-guard-component-source
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", sel "%vd" 0] (gd "%p"))
    = .accepted := by decide +kernel
-- rcpf64-bucket
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [.atom (.bucket), r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-function: STRICTER
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "inc"])
    = .invalid := by decide +kernel
-- rcpf64-kernel: STRICTER
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "k"])
    = .invalid := by decide +kernel
-- rcpf64-special-register
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%clock64"])
    = .invalid := by decide +kernel
-- rcpf64-three-operands
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-one-operand
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd"])
    = .invalid := by decide +kernel
-- rcpf64-variable
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "g"])
    = .invalid := by decide +kernel
-- A whole vector register is no operand.
example : verdict (ins "rcp" ["approx", "ftz", "f64"] [r "%fd", r "%vd"])
    = .invalid := by decide +kernel
-- `rcp.approx.f64`, without `.ftz`, stays invalid (the line of `rcp`).
example : verdict (ins "rcp" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel

/-! ### What the form needs

"`rcp.approx.ftz.f64` introduced in PTX ISA version 2.1", "requires `sm_20` or higher". From
the text alone: `ptxas` of CUDA 13.2 has neither a version nor a target that low, and takes
the instruction on every pair of `scripts/probes/gating.py`. -/

/-- Whether the feature of the instruction is there for a version and a target. -/
def there (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} }
    PTX.Instructions.RcpApproxFtzF64.feature

example : ([(⟨2, 0⟩, ⟨20, .base⟩), (⟨2, 1⟩, ⟨20, .base⟩), (⟨2, 1⟩, ⟨13, .base⟩),
    (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩)].map there)
  = [false, true, false, true, true] := by decide +kernel

open PTX.Instructions in
example : RcpApproxFtzF64.features ⟨.reg ⟨0, ⟨f64, 1⟩⟩ none, .reg ⟨1, ⟨f64, 1⟩⟩ none⟩
    = [⟨".f64"⟩, RcpApproxFtzF64.feature] := by decide +kernel

/-! ### Which results it allows

Only the upper word of the operand counts, and the low word of the result is zero. -/

open PTX.Instructions in
/-- For an operand, whether each of the 64-bit results is allowed. -/
def among (a : Nat) (rs : List Nat) : List Bool :=
  rs.map fun r => RcpApproxFtzF64.allowed (BitVec.ofNat 64 a) (BitVec.ofNat 64 r)

-- A NaN: exactly `0x7fffffff00000000`, for any NaN of the upper word, quiet or signalling, of
--   either sign; not another NaN.
example : (among 0x7ff0000100000000 [0x7fffffff00000000, 0x7ff8000000000000, 0x7fffffffffffffff],
    among 0xfff8000000000000 [0x7fffffff00000000, 0xfff8000000000000],
    among 0x7fffffffffffffff [0x7fffffff00000000, 0x7fffffffffffffff])
  = ([true, false, false], [true, false], [true, false]) := by decide +kernel
-- An infinity: the zero of its sign. With the low word not zero the operand is a NaN of
--   double precision; its upper word is an infinity, and the result is that zero.
example : (among 0x7ff0000000000000 [0x0000000000000000, 0x8000000000000000, 0x7fffffff00000000],
    among 0xfff0000000000000 [0x8000000000000000, 0x0000000000000000],
    among 0x7ff00000ffffffff [0x0000000000000000, 0x7fffffff00000000])
  = ([true, false, false], [true, false], [true, false]) := by decide +kernel
-- A zero, or a subnormal upper word: the infinity of its sign. With a mantissa in the low word
--   only, the operand is a subnormal double whose upper word is a zero: the same.
example : (among 0x0000000000000000 [0x7ff0000000000000, 0xfff0000000000000],
    among 0x8000000000000000 [0xfff0000000000000, 0x7ff0000000000000],
    among 0x0000000100000000 [0x7ff0000000000000, 0x7fe0000000000000],
    among 0x800fffffffffffff [0xfff0000000000000, 0x7ff0000000000000],
    among 0x00000000ffffffff [0x7ff0000000000000, 0x7fefffff00000000])
  = ([true, false], [true, false], [true, false], [true, false], [true, false]) := by
  decide +kernel
-- A normal number, `1`, `-2`, `1.5`: the device's results (`scripts/probes/rcp-approx-ftz-f64-exhaustive.c`)
--   and any other of the right shape, also one far from `1 / a`; a zero of the sign is of the
--   right shape (a flushed result). Not the other sign, not a low word that is not zero, not
--   a subnormal result, not an infinity, not a NaN.
example : (among 0x3ff0000000000000 [0x3ff0000000000000, 0x4000000000000000, 0x0010000000000000,
      0x7fefffff00000000, 0x0000000000000000],
    among 0xc000000000000000 [0xbfe0000000000000, 0x8000000000000000],
    among 0x3ff8000012345678 [0x3fe5555500000000, 0x3fe5555555555555])
  = ([true, true, true, true, true], [true, true], [true, false]) := by decide +kernel
example : among 0x3ff0000000000000 [0xbff0000000000000, 0x8000000000000000, 0x3ff0000000000001,
    0x000fffff00000000, 0x7ff0000000000000, 0x7fffffff00000000]
  = [false, false, false, false, false, false] := by decide +kernel
-- Near the top: the exact reciprocal of a number above `2^1022` is subnormal, and the device
--   gives a zero; at `2^1022` it gives `2^-1022`.
example : (among 0x7fefffff00000000 [0x0000000000000000, 0x8000000000000000],
    among 0x7fd0000000000000 [0x0010000000000000, 0x0000000000000000],
    among 0xffd0000100000000 [0x8000000000000000, 0x0000000000000000])
  = ([true, false], [true, true], [true, false]) := by decide +kernel

open PTX.Instructions in
-- Only the upper word counts: the same results are allowed with any low word.
example : ((List.range 8).all fun k =>
    let lo := k * 0x2468ace1 % 2 ^ 32
    [0x7ff0000000000000, 0x0000000000000000, 0x3ff8000000000000, 0xfff8000000000000,
      0x800fffff00000000].all fun a =>
    [0x7fffffff00000000, 0x0000000000000000, 0x3fe5555500000000, 0x7ff0000000000000,
      0x8000000000000000, 0xfff0000000000000].all fun res =>
      RcpApproxFtzF64.allowed (BitVec.ofNat 64 a) (BitVec.ofNat 64 res) ==
        RcpApproxFtzF64.allowed (BitVec.ofNat 64 (a + lo)) (BitVec.ofNat 64 res)) = true := by
  decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f64 %a, 0d3ff8000000000000     // 1.5
1  rcp.approx.ftz.f64 %d, %a          // asks the oracle
```

The step takes the answer as it comes. That an answer which is not allowed is no behaviour
is the law `RcpApproxFtzF64.not_behaves_exec`. -/

def kernelRcp : List Stmt :=
  [reg f64 "%a", reg f64 "%d",
   ins "mov" ["f64"] [r "%a", .const (.f64Bits 0x3ff8000000000000)],
   ins "rcp" ["approx", "ftz", "f64"] [r "%d", r "%a"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the `mov` and then `k` more steps with these answers of the oracle: the register
`%d` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) : Option (Stop ⊕ (Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelRcp])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 1 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨1, ⟨f64, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, s.oracle)

-- Without an answer there is no step: the instruction always asks.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The device's result can be the answer, and the next answer stays; so can another result of
--   the right shape.
example : withOracle [0x3fe5555500000000, 5] 1 = some (.inr (some 0x3fe5555500000000, [5])) := by
  decide +kernel
example : withOracle [0x3fe0000000000000] 1 = some (.inr (some 0x3fe0000000000000, [])) := by
  decide +kernel

end PTX.Tests.Instructions.RcpApproxFtzF64
