module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `add`

What the decoder of `PTXLean/Instructions/AddFloat.lean` says, with one example for each
probe on floating-point `add` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them; the probes `add-f32`,
`add-rounded`, `add-f32-modifiers`, the `add-f32x2` probes and those on modifiers that do not go
together have their examples in `Tests/Instructions/Add.lean`); what `add` computes; and a
kernel in which the oracle chooses a NaN. The results with `.ftz` and `.sat` are compared
with an RTX 5090 in `Tests/Instructions/AddGpu.lean`.
-/

namespace PTX.Tests.Instructions.AddFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- addf-modifier-order
example : verdict (ins "add" ["f32", "rn"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- addf-f64
example : verdict (ins "add" ["rm", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- addf-f64-sat
example : verdict (ins "add" ["rn", "sat", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- addf-f64-rounded-ftz
example : verdict (ins "add" ["rn", "ftz", "f64"] [r "%fd", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- addf-bits-register
example : verdict (ins "add" ["rn", "f32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- addf-bits-and-float
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- addf-integer-register
example : verdict (ins "add" ["rn", "f32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- addf-double-register
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%fd", r "%f"])
    = .invalid := by decide +kernel
-- addf-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- addf-decimal-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", dec (3/2)])
    = .accepted := by decide +kernel
-- addf-double-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", .atom (.imm (.f64Bits 0x3ff8000000000000))])
    = .accepted := by decide +kernel
-- addf-integer-constant
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", n 1])
    = .invalid := by decide +kernel
-- addf-constants
example : verdict (ins "add" ["rn", "f32"] [r "%f", dec (3/2), dec (5/2)])
    = .accepted := by decide +kernel
-- addf-single-constant-f64: STRICTER: a single-precision constant where a double is expected
example : verdict (ins "add" ["rn", "f64"] [r "%fd", r "%fd", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- addf-component-source
example : verdict (ins "add" ["rn", "f32"] [r "%f", sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- addf-component-destination: PART: not compared with the device (D1, D2)
example : verdict (ins "add" ["rn", "f32"] [sel "%vb" 0, r "%f", r "%f"])
    = .undefined := by decide +kernel
-- addf-special-register
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- addf-bucket
example : verdict (ins "add" ["rn", "f32"] [.atom .bucket, r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-rounding-twice
example : verdict (ins "add" ["rn", "rn", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-ftz-twice
example : verdict (ins "add" ["rn", "ftz", "ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-sat-twice: STRICTER: the syntax of the spec has `.sat` once
example : verdict (ins "add" ["rn", "sat", "sat", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-cc
example : verdict (ins "add" ["rn", "cc", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-unrounded-ftz: without a rounding modifier
example : verdict (ins "add" ["ftz", "f32"] [r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- addf-unrounded-f64: without a rounding modifier
example : verdict (ins "add" ["f64"] [r "%fd", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- addf-guard
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- addf-two-operands
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- addf-predicate
example : verdict (ins "add" ["rn", "f32"] [r "%f", r "%f", r "%p"])
    = .invalid := by decide +kernel

/-! ### Rounding toward an infinity is a feature for single precision

"`.rm`, `.rp`: for `add.f64`, requires `sm_13` or higher; for `add.f32`, requires `sm_20`
or higher" (9.7.3.3). `add.rm.f32` and `add.rp.f32` name a feature for it. In the table
here it needs `sm_80`, to have two targets that are in scope. -/

def tableAdd : FeatureTable := fun f =>
  if f == PTX.Instructions.AddFloat.directedFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else table f

def addOn (sm : Nat) (rnd : String) : Bool :=
  (check tableAdd PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "add" [rnd, "f32"] [r "%f", r "%f", r "%f"], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (addOn 75 "rm", addOn 75 "rp", addOn 80 "rm", addOn 80 "rp") = (false, false, true, true) := by
  decide +kernel
example : (addOn 75 "rn", addOn 75 "rz") = (true, true) := by decide +kernel

/-! ### What `add` computes

The operands and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of a single-precision `add` of two encodings; `none` for a NaN. -/
def single (rnd : RoundingMode) (ftz sat : Bool) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match AddFloat.valueOf fmt rnd ftz sat (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for double precision. -/
def double (rnd : RoundingMode) (a b : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match AddFloat.valueOf fmt rnd false false (fmt.decodeNat a) (fmt.decodeNat b) with
  | .nan => none
  | v    => fmt.encode? v

-- One rounding of the exact sum: `1 + 2^-24` is halfway between 1 and the next number.
--   To nearest it is 1, the even one; only toward plus infinity it is the next number.
--   `(1 + 2^-23) + 2^-24` is halfway again, and the even neighbour is above.
example : [single .rn false false 0x3f800000 0x3f800000,
    single .rn false false 0x3f800000 0x33800000, single .rz false false 0x3f800000 0x33800000,
    single .rm false false 0x3f800000 0x33800000, single .rp false false 0x3f800000 0x33800000,
    single .rn false false 0x3f800001 0x33800000]
  = [some 0x40000000, some 0x3f800000, some 0x3f800000, some 0x3f800000, some 0x3f800001,
     some 0x3f800002] := by decide +kernel

-- A sum that is exactly zero is `+0`, and `-0` when rounding toward minus infinity; two
--   zeros of one sign keep it.
example : [single .rn false false 0x3f800000 0xbf800000,
    single .rm false false 0x3f800000 0xbf800000, single .rn false false 0x80000000 0x80000000,
    single .rn false false 0x00000000 0x80000000, single .rm false false 0x00000000 0x80000000]
  = [some 0x00000000, some 0x80000000, some 0x80000000, some 0x00000000, some 0x80000000] := by
  decide +kernel

-- Infinities and NaNs: infinity minus infinity is a NaN, a NaN operand gives a NaN; a sum
--   beyond the largest number is infinity, or the largest number when rounding toward zero.
example : [single .rn false false 0x7f800000 0xff800000,
    single .rn false false 0x7fc00001 0x3f800000, single .rn false false 0x7f800000 0x3f800000,
    single .rn false false 0x7f7fffff 0x7f7fffff, single .rz false false 0x7f7fffff 0x7f7fffff]
  = [none, none, some 0x7f800000, some 0x7f800000, some 0x7f7fffff] := by decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, and a result below the smallest normal
--   number is zero. `0x00800001 - 0x00800000` is the smallest subnormal number;
--   `0x01000000 - 0x00800001` is just below the smallest normal number.
example : [single .rn true false 0x00000001 0x3f800000,
    single .rp false false 0x00000001 0x3f800000, single .rp true false 0x00000001 0x3f800000,
    single .rn true false 0x007fffff 0x007fffff, single .rn false false 0x007fffff 0x007fffff,
    single .rn true false 0x00800001 0x80800000, single .rn false false 0x00800001 0x80800000,
    single .rn true false 0x00800000 0x00800000, single .rn true false 0x01000000 0x80800001,
    single .rn false false 0x01000000 0x80800001]
  = [some 0x3f800000, some 0x3f800001, some 0x3f800000, some 0x00000000, some 0x00fffffe,
     some 0x00000000, some 0x00000001, some 0x01000000, some 0x00000000, some 0x007fffff] := by
  decide +kernel

-- `.sat`: the range from 0 to 1, and `+0` for a NaN, for `-0` and for everything negative.
example : [single .rn false true 0x3f400000 0x3f400000,
    single .rn false true 0xbf000000 0x3e800000, single .rn false true 0x7f800000 0xff800000,
    single .rn false true 0x3e800000 0x3e800000, single .rn false true 0x80000000 0x80000000,
    single .rn false true 0xff800000 0x3f800000, single .rn true true 0x00000001 0x00000001,
    single .rn false true 0x00000001 0x00000001]
  = [some 0x3f800000, some 0x00000000, some 0x00000000, some 0x3f000000, some 0x00000000,
     some 0x00000000, some 0x00000000, some 0x00000002] := by decide +kernel

-- Double precision.
example : [double .rn 0x3ff0000000000000 0x3ca0000000000000,
    double .rp 0x3ff0000000000000 0x3ca0000000000000,
    double .rm 0x3ff0000000000000 0xbff0000000000000,
    double .rn 0x7ff0000000000000 0xfff0000000000000,
    double .rn 0x0000000000000001 0x0000000000000001]
  = [some 0x3ff0000000000000, some 0x3ff0000000000001, some 0x8000000000000000, none,
     some 0x0000000000000002] := by decide +kernel

/-! ### A NaN result: the oracle chooses

```
0  mov.f32 %a, 0f7f800000        // infinity
1  mov.f32 %b, 0fff800000        // minus infinity
2  mov.f32 %c, 0f3f800000
3  add.rn.f32 %d, %a, %b         // a NaN
4  add.rn.f32 %e, %c, %c         // 1 + 1
5  add.rn.sat.f32 %d, %a, %b     // with `.sat` the NaN is +0, and nothing is asked
``` -/

def kernelNaN : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%c", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x7f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0xff800000)],
   ins "mov" ["f32"] [r "%c", .const (.f32Bits 0x3f800000)],
   ins "add" ["rn", "f32"] [r "%d", r "%a", r "%b"],
   ins "add" ["rn", "f32"] [r "%e", r "%c", r "%c"],
   ins "add" ["rn", "sat", "f32"] [r "%d", r "%a", r "%b"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the three `mov`s and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNaN])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 3 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨3, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨4, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The oracle's NaN is the result.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc00123] 1 = some (.inr (some 0xffc00123, none, [])) := by decide +kernel
-- The second `add` has a number as result and asks nothing: the answer stays. So does the
-- third, which clamps the NaN to `+0`.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0x40000000, [5])) := by
  decide +kernel
example : withOracle [0x7fffffff, 5] 3 = some (.inr (some 0x00000000, some 0x40000000, [5])) := by
  decide +kernel

end PTX.Tests.Instructions.AddFloat
