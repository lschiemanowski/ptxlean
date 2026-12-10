module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `rsqrt`

What the decoder of `PTXLean/Instructions/Rsqrt.lean` says, with one example for each probe
on `rsqrt` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is available;
the bound; which results each form allows; and a kernel in which the oracle chooses the
result. The model is compared with an RTX 5090 in `Tests/Instructions/RsqrtVectors.lean`.
-/

namespace PTX.Tests.Instructions.Rsqrt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- rsqrt-approx
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- rsqrt-approx-ftz
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- rsqrt-f64
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- rsqrt-approx-ftz-f64: an instruction of its own (9.7.3.17, `RsqrtApproxFtzF64.lean`)
example : verdict (ins "rsqrt" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- rsqrt-approx-ftz-f64-component: 9.7.3.17
example : verdict (ins "rsqrt" ["approx", "ftz", "f64"] [sel "%vd" 0, r "%fd"])
    = .accepted := by decide +kernel
-- rsqrt-no-approx
example : verdict (ins "rsqrt" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-no-approx-f64
example : verdict (ins "rsqrt" ["f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- rsqrt-ftz-only
example : verdict (ins "rsqrt" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-modifier-order: STRICTER
example : verdict (ins "rsqrt" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-type-first: STRICTER
example : verdict (ins "rsqrt" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-ftz-after-type: STRICTER
example : verdict (ins "rsqrt" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-f64-type-first: STRICTER
example : verdict (ins "rsqrt" ["f64", "approx"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rsqrt-approx-twice: STRICTER
example : verdict (ins "rsqrt" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-approx-ftz-approx: STRICTER
example : verdict (ins "rsqrt" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-f64-approx-twice: STRICTER
example : verdict (ins "rsqrt" ["approx", "approx", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rsqrt-ftz-twice
example : verdict (ins "rsqrt" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-rn
example : verdict (ins "rsqrt" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-approx-rn
example : verdict (ins "rsqrt" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-rn-f64
example : verdict (ins "rsqrt" ["rn", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- rsqrt-sat
example : verdict (ins "rsqrt" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-full
example : verdict (ins "rsqrt" ["approx", "full", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-relu
example : verdict (ins "rsqrt" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-cc
example : verdict (ins "rsqrt" ["approx", "cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-f16
example : verdict (ins "rsqrt" ["approx", "f16"] [r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- rsqrt-bf16
example : verdict (ins "rsqrt" ["approx", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- rsqrt-f16x2
example : verdict (ins "rsqrt" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- rsqrt-f32x2
example : verdict (ins "rsqrt" ["approx", "f32x2"] [r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- rsqrt-integer-type
example : verdict (ins "rsqrt" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- rsqrt-bits-type
example : verdict (ins "rsqrt" ["approx", "b32"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- rsqrt-type-twice
example : verdict (ins "rsqrt" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-pred-modifier: STRICTER
example : verdict (ins "rsqrt" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-f64-pred-modifier: STRICTER
example : verdict (ins "rsqrt" ["approx", "pred", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- rsqrt-bits-registers
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%br", r "%br"])
    = .accepted := by decide +kernel
-- rsqrt-bits-source
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [r "%f", r "%br"])
    = .accepted := by decide +kernel
-- rsqrt-f64-bits
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- rsqrt-integer-destination
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-integer-source
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- rsqrt-signed-source
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- rsqrt-double-source
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- rsqrt-double-destination
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-f64-integer-source
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", r "%d"]) = .invalid := by decide +kernel
-- rsqrt-f64-single-source
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- rsqrt-constant
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- rsqrt-hex-constant
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- rsqrt-double-constant
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- rsqrt-integer-constant
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- rsqrt-single-constant-f64: STRICTER
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", .atom (.imm (.f32Bits 0x40000000))])
    = .invalid := by decide +kernel
-- rsqrt-constant-f64
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", dec 2.0])
    = .accepted := by decide +kernel
-- rsqrt-hex-constant-f64
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- rsqrt-component-source
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- rsqrt-component-destination
example : verdict (ins "rsqrt" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- rsqrt-component-destination-v4
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- rsqrt-bits-component-destination
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- rsqrt-f64-component-destination
example : verdict (ins "rsqrt" ["approx", "f64"] [sel "%vd" 1, r "%fd"])
    = .accepted := by decide +kernel
-- rsqrt-f64-component-source
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", sel "%vd" 0])
    = .accepted := by decide +kernel
-- rsqrt-component-destination-guard: DEVICE
example : verdict (ins "rsqrt" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- rsqrt-component-destination-guard-first: DEVICE
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- rsqrt-f64-component-destination-guard: DEVICE
example : verdict (ins "rsqrt" ["approx", "f64"] [sel "%vd" 1, r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- rsqrt-vector
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- rsqrt-bucket
example : verdict (ins "rsqrt" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-f64-bucket
example : verdict (ins "rsqrt" ["approx", "f64"] [.atom (.bucket), r "%fd"])
    = .invalid := by decide +kernel
-- rsqrt-special-register
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- rsqrt-special-bits-register
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- rsqrt-one-operand
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- rsqrt-three-operands
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- rsqrt-address-operand
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- rsqrt-variable
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- rsqrt-function: STRICTER
example : verdict (ins "rsqrt" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- rsqrt-f64-function: STRICTER
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", r "inc"])
    = .invalid := by decide +kernel
-- rsqrt-kernel: STRICTER
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", r "k"]) = .invalid := by decide +kernel
-- rsqrt-guard
example : verdict (ins "rsqrt" ["approx", "f64"] [r "%fd", r "%fd"] (gd "%p"))
    = .accepted := by decide +kernel
-- rsqrt-negated-guard
example : verdict (ins "rsqrt" ["approx", "ftz", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

/-! ### What a form needs

"rsqrt.f32 supported on all target architectures. rsqrt.f64 requires sm_13 or higher": what
the type `.f64` needs. A form names nothing but its type, and the feature table of the
instruction set (`PTX.Instructions.table`) decides by the type. (`ptxas` of CUDA 13.2 has no
target below `sm_75`, so there is no probe.) -/

def rsqrtOn (sm : Nat) (t : DataType) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg t "%x", ins "rsqrt" mods [r "%x", r "%x"], ret]] ⟨9, 2⟩ sm)).toOption.isSome

example : (rsqrtOn 10 f32 ["approx", "f32"], rsqrtOn 10 f32 ["approx", "ftz", "f32"],
    rsqrtOn 12 f64 ["approx", "f64"], rsqrtOn 13 f64 ["approx", "f64"])
  = (true, true, false, true) := by decide +kernel

/-! ### The bound

"The maximum relative error for rsqrt.f32 [...] is 2^-22.9". The model's bound
`1.071773462537 * 2^-23` is not below it: `1.071773462537^10 ≥ 2`, so
`1.071773462537 ≥ 2^0.1`; and it is the least of twelve decimals that is not:
`1.071773462536^10 < 2`. -/

example : 1071773462537 ^ 10 ≥ 2 * 1000000000000 ^ 10 := by decide +kernel
example : 1071773462536 ^ 10 < 2 * 1000000000000 ^ 10 := by decide +kernel
example : PTX.Instructions.Rsqrt.approxBound = 1071773462537 / 1000000000000 / 2 ^ 23 := by
  decide +kernel

open PTX.Instructions in
-- The cut of `1/√x`: `1/2` is `1/√4`; a rational below and one above; `1/√2` is not rational,
--   and `7/10` is below it, `71/100` above it (`0.49 < 1/2 < 0.5041`).
example : [Rsqrt.recipRootCut 4 (1/2), Rsqrt.recipRootCut 4 (49/100), Rsqrt.recipRootCut 4 (51/100),
    Rsqrt.recipRootCut 2 (7/10), Rsqrt.recipRootCut 2 (71/100), Rsqrt.recipRootCut 2 0]
  = [.eq, .lt, .gt, .lt, .gt, .lt] := by decide +kernel

/-! ### Which results `rsqrt.approx.f32` allows

A result within the relative error `1.071773462537 * 2^-23` of `1/√x`. -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Rsqrt.allowed fmt (Rsqrt.bound? f32) ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `1/√4 = 1/2` is a power of two: the bound is `1.0718 * 2^-24`, about 2.14 units below
--   `1/2` and 1.07 above. So two numbers below and one above are allowed, and no more.
example : among false 0x40800000 [0x3efffffc, 0x3efffffd, 0x3efffffe, 0x3effffff, 0x3f000000,
    0x3f000001, 0x3f000002] = [false, false, true, true, true, true, false] := by decide +kernel

-- `1/√2` lies between `0x3f3504f3` and `0x3f3504f4`; the bound is about 1.52 units: one number
--   more is allowed below, none above. Not the result with the other sign, nor a NaN, nor an
--   infinity.
example : among false 0x40000000 [0x3f3504f1, 0x3f3504f2, 0x3f3504f3, 0x3f3504f4, 0x3f3504f5,
    0xbf3504f3, 0x7fffffff, 0x7f800000] = [false, true, true, true, false, false, false, false] := by
  decide +kernel

-- The ends: the smallest subnormal number `2^-149`, whose result `2^74.5` is in the bound's
--   range without `.ftz`; the largest number, whose result is just above `2^-64`; the
--   smallest normal number `2^-126`, whose result is `2^63`.
example : among false 0x00000001 [0x64b504f1, 0x64b504f2, 0x64b504f3, 0x64b504f4, 0x64b504f5]
    = [false, true, true, true, false] := by decide +kernel
example : among false 0x7f7fffff [0x1f7ffffe, 0x1f7fffff, 0x1f800000, 0x1f800001, 0x1f800002]
    = [false, true, true, true, false] := by decide +kernel
example : among false 0x00800000 [0x5efffffd, 0x5efffffe, 0x5f000000, 0x5f000001, 0x5f000002]
    = [false, true, true, true, false] := by decide +kernel

-- The table of the section: a NaN for `-Inf`, a negative number and a NaN; `+0` for `+Inf`;
--   `-Inf` for `-0`, `+Inf` for `+0`. A negative subnormal number gives a NaN without `.ftz`.
example : among false 0xff800000 [0x7fffffff, 0xff800000, 0x00000000] = [true, false, false] := by
  decide +kernel
example : among false 0xbf800000 [0x7fffffff, 0xbf800000, 0x3f800000] = [true, false, false] := by
  decide +kernel
example : among false 0x7f800000 [0x00000000, 0x80000000, 0x00000001, 0x7fffffff]
    = [true, false, false, false] := by decide +kernel
example : (among false 0x80000000 [0xff800000, 0x7f800000, 0x7fffffff],
    among false 0x00000000 [0x7f800000, 0xff800000, 0x7f7fffff],
    among false 0x7fc00000 [0x7fffffff, 0xff800001, 0x7f800000, 0x00000000],
    among false 0x80000001 [0x7fffffff, 0xff800000, 0xffc00000])
  = ([true, false, false], [true, false, false], [true, true, false, false],
     [true, false, true]) := by decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, whose result is the infinity of that
--   sign; a normal one is not changed.
example : (among true 0x00000001 [0x7f800000, 0xff800000, 0x64b504f3],
    among true 0x80000001 [0xff800000, 0x7f800000, 0x7fffffff],
    among true 0x007fffff [0x7f800000, 0x5f000000],
    among true 0x40800000 [0x3efffffe, 0x3f000001, 0x3f000002])
  = ([true, false, false], [true, false, false], [true, false], [true, true, false]) := by
  decide +kernel

/-! ### Which results `rsqrt.approx.f64` allows

The table of the section, as for single precision, without `.ftz`. The section gives no
bound for `.f64`: for a positive finite number every positive finite result is allowed, and
nothing else. -/

open PTX.Instructions in
/-- The same for double precision. -/
def among64 (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary64
  rs.map fun r => Rsqrt.allowed fmt (Rsqrt.bound? f64) false (fmt.decodeNat a) (fmt.decodeNat r)

-- The table: `-Inf`, `-1`, a negative subnormal number and a NaN give a NaN; `+Inf` gives
--   `+0`; `-0` gives `-Inf`, `+0` gives `+Inf`. A subnormal operand is a positive number:
--   its result `2^537`, not a NaN.
example : (among64 0xfff0000000000000 [0x7ff8000000000000, 0x0000000000000000],
    among64 0xbff0000000000000 [0xfff8000000000000, 0x3ff0000000000000],
    among64 0x8000000000000001 [0x7ff8000000000000, 0xfff0000000000000],
    among64 0x7ff8000000000001 [0x7ff8000000000001, 0x7ff0000000000000])
  = ([true, false], [true, false], [true, false], [true, false]) := by decide +kernel
example : (among64 0x7ff0000000000000 [0x0000000000000000, 0x8000000000000000],
    among64 0x8000000000000000 [0xfff0000000000000, 0x7ff0000000000000],
    among64 0x0000000000000000 [0x7ff0000000000000, 0xfff0000000000000],
    among64 0x0000000000000001 [0x6180000000000000, 0x7ff8000000000000])
  = ([true, false], [true, false], [true, false], [true, false]) := by decide +kernel

-- A positive number, `4`: no bound, so any positive finite result, also one far from
--   `1/√4 = 1/2` (`2`, the smallest subnormal number, the largest number); but not `+0`, `-0`,
--   `+Inf`, `-0.5`, a NaN (the review's witness, accepted).
example : among64 0x4010000000000000 [0x3fe0000000000000, 0x3fe0000000000001, 0x4000000000000000,
    0x0000000000000001, 0x7fefffffffffffff]
  = [true, true, true, true, true] := by decide +kernel
example : among64 0x4010000000000000 [0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000,
    0xbfe0000000000000, 0x7ff8000000000000, 0xfff0000000000000]
  = [false, false, false, false, false, false] := by decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f32 %a, 0f40800000     // 4
1  rsqrt.approx.f32 %d, %a    // asks the oracle
```

The step takes the answer as it comes. That an answer which is not allowed is no behaviour
is the law `Rsqrt.not_behaves_exec`. -/

def kernelRsqrt : List Stmt :=
  [reg f32 "%a", reg f32 "%d",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x40800000)],
   ins "rsqrt" ["approx", "f32"] [r "%d", r "%a"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the `mov` and then `k` more steps with these answers of the oracle: the register
`%d` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) : Option (Stop ⊕ (Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelRsqrt])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 1 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨1, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, s.oracle)

-- Without an answer there is no step: the instruction always asks.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- Each of the allowed results can be the answer, and the next answer stays.
example : withOracle [0x3f000000, 5] 1 = some (.inr (some 0x3f000000, [5])) := by decide +kernel
example : withOracle [0x3efffffe] 1 = some (.inr (some 0x3efffffe, [])) := by decide +kernel

end PTX.Tests.Instructions.Rsqrt
