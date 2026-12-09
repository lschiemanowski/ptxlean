module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `sin`

What the decoder of `PTXLean/Instructions/Sin.lean` says, with one example for each probe on
`sin` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; the bounds and the ranges of the section; which results the forms allow, at the
edges of the bounds, of the ranges and of the format; some checks of the enclosures of the
sine and the cosine (`Instructions/Enclosure.lean`) that need no other computation; and a
kernel in which the oracle chooses the result. The enclosures are compared with `mpmath` in
`Tests/Instructions/SinEnclosure.lean`, and the model with an RTX 5090 in
`Tests/Instructions/SinVectors.lean`.

The encodings at the edges of the bounds below were computed by `scripts/probes/sin.py`'s
reference (`mpmath`, the bounds of the text tested exactly), not by the model: the last
allowed encoding on either side and the first that is not.
-/

namespace PTX.Tests.Instructions.Sin

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- sin-approx
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- sin-approx-ftz
example : verdict (ins "sin" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- sin-ftz-first: STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.2pi`, `.ftz`, the type
example : verdict (ins "sin" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-type-first: STRICTER
example : verdict (ins "sin" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-ftz-after-type: STRICTER
example : verdict (ins "sin" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-reversed: STRICTER
example : verdict (ins "sin" ["f32", "ftz", "approx"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-approx-twice: STRICTER: the syntax of the section has `.approx` once
example : verdict (ins "sin" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-approx-ftz-approx: STRICTER
example : verdict (ins "sin" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-ftz-twice
example : verdict (ins "sin" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-no-approx
example : verdict (ins "sin" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-ftz-no-approx
example : verdict (ins "sin" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-rn
example : verdict (ins "sin" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-approx-rn
example : verdict (ins "sin" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-sat
example : verdict (ins "sin" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-relu
example : verdict (ins "sin" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-full
example : verdict (ins "sin" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-cc
example : verdict (ins "sin" ["approx", "cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-satfinite
example : verdict (ins "sin" ["approx", "satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-f64
example : verdict (ins "sin" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- sin-ftz-f64
example : verdict (ins "sin" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- sin-f32x2
example : verdict (ins "sin" ["approx", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- sin-integer-type
example : verdict (ins "sin" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- sin-bits-type
example : verdict (ins "sin" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- sin-type-twice
example : verdict (ins "sin" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-single-and-half
example : verdict (ins "sin" ["approx", "f32", "f16"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-bits-registers
example : verdict (ins "sin" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- sin-bits-source
example : verdict (ins "sin" ["approx", "ftz", "f32"] [r "%f", r "%br"])
    = .accepted := by decide +kernel
-- sin-integer-destination
example : verdict (ins "sin" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- sin-integer-source
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- sin-signed-source
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- sin-double-source
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- sin-double-destination
example : verdict (ins "sin" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- sin-wide-bits-destination
example : verdict (ins "sin" ["approx", "f32"] [r "%bd", r "%f"]) = .invalid := by decide +kernel
-- sin-narrow-bits-source
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%bh"]) = .invalid := by decide +kernel
-- sin-constant
example : verdict (ins "sin" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- sin-negative-constant
example : verdict (ins "sin" ["approx", "ftz", "f32"] [r "%f", .const (.un .neg (.float 2))])
    = .accepted := by decide +kernel
-- sin-hex-constant
example : verdict (ins "sin" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- sin-double-constant
example : verdict (ins "sin" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- sin-integer-constant
example : verdict (ins "sin" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- sin-hex-integer-constant
example : verdict (ins "sin" ["approx", "f32"] [r "%f", n 0x40000000])
    = .invalid := by decide +kernel
-- sin-component-source
example : verdict (ins "sin" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- sin-component-destination
example : verdict (ins "sin" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- sin-component-destination-v4
example : verdict (ins "sin" ["approx", "ftz", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- sin-bits-component-destination
example : verdict (ins "sin" ["approx", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- sin-components
example : verdict (ins "sin" ["approx", "f32"] [sel "%vf" 0, sel "%vf" 1])
    = .accepted := by decide +kernel
-- sin-component-destination-guard: DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/sin.py`).
example : verdict (ins "sin" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- sin-component-destination-guard-first: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "sin" ["approx", "ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- sin-vector
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- sin-bucket
example : verdict (ins "sin" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- sin-special-register
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- sin-special-bits-register
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- sin-one-operand
example : verdict (ins "sin" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- sin-three-operands
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-address-operand
example : verdict (ins "sin" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- sin-variable
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- sin-variable-offset
example : verdict (ins "sin" ["approx", "f32"] [r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- sin-not-predicate
example : verdict (ins "sin" ["approx", "f32"] [r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- sin-function: STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- sin-kernel: STRICTER: the name of the kernel
example : verdict (ins "sin" ["approx", "ftz", "f32"] [r "%f", r "k"])
    = .invalid := by decide +kernel
-- sin-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "sin" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-pred-after-type: STRICTER
example : verdict (ins "sin" ["approx", "f32", "pred"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-guard
example : verdict (ins "sin" ["approx", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- sin-negated-guard
example : verdict (ins "sin" ["approx", "ftz", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

-- sin-2pi: NEWER: `.2pi` is from PTX 9.5; the ptxas of CUDA 13.2 does not parse it ("Parsing error near 'pi'")
example : verdict (ins "sin" ["approx", "2pi", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- sin-2pi-no-ftz: "The .ftz qualifier is required when .2pi is specified"
example : verdict (ins "sin" ["approx", "2pi", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-ftz-2pi
example : verdict (ins "sin" ["approx", "ftz", "2pi", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-2pi-first
example : verdict (ins "sin" ["2pi", "approx", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-2pi-twice
example : verdict (ins "sin" ["approx", "2pi", "2pi", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- sin-2pi-no-approx
example : verdict (ins "sin" ["2pi", "ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- sin-2pi-f64
example : verdict (ins "sin" ["approx", "2pi", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- sin-f16
example : verdict (ins "sin" ["approx", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- sin-ftz-f16
example : verdict (ins "sin" ["approx", "ftz", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- sin-bf16
example : verdict (ins "sin" ["approx", "bf16"] [r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- sin-f16x2
example : verdict (ins "sin" ["approx", "f16x2"] [r "%hx", r "%hx"]) = .invalid := by decide +kernel

/-! ### What a form needs

`sin.approx.f32` is "supported on all target architectures", from PTX 1.4 with its
modifiers: it needs nothing but its type, on every target. "Support for `.2pi` qualifier
introduced in PTX ISA version 9.5" (`Sin.cyclesFeature`), checked here with the feature table
of the instruction set. (`ptxas` of CUDA 13.2 has no target below `sm_75` and no version above
9.2, so there is no probe.) -/

def sinOn (v : Nat) (sm : Nat) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "sin" mods [r "%f", r "%f"], ret]] ⟨9, v⟩ sm)).toOption.isSome

example : (sinOn 2 13 ["approx", "f32"], sinOn 2 13 ["approx", "ftz", "f32"],
    sinOn 2 120 ["approx", "2pi", "ftz", "f32"], sinOn 4 120 ["approx", "2pi", "ftz", "f32"],
    sinOn 5 120 ["approx", "2pi", "ftz", "f32"], sinOn 5 13 ["approx", "2pi", "ftz", "f32"])
  = (true, true, false, false, true, true) := by decide +kernel

/-! ### The bounds and the ranges

The rational bounds are above the bounds of the text (`errRadiansNear_above` and the others in
`Instructions/Sin.lean`), by less than `2^-32` relative. The range of an operand in radians is
decided with the lower end of the enclosure of `2π` and of `100π`: no number of single
precision lies between the two ends of either. The numbers next to `2π` are `0x40c90fda`
(`6.2831850`, below) and `0x40c90fdb` (`6.2831855`, above), next to `100π` `0x439d1462`
(`314.15924`) and `0x439d1463` (`314.15927`). -/

open PTX.Instructions in
example : let fmt := FloatFormat.binary32
    let up : Rat := pow2 (-(Enclosure.piPrec : Int))
    decide (fmt.decodeNat 0x40c90fda = .finite (13176794 * pow2 (-21)) ∧
      13176794 * pow2 (-21) ≤ Sin.twoPiLo ∧
      ((4 * Enclosure.halfPiHi : Nat) : Rat) * up < 13176795 * pow2 (-21) ∧
      fmt.decodeNat 0x439d1462 = .finite (10294370 * pow2 (-15)) ∧
      10294370 * pow2 (-15) ≤ Sin.hundredPiLo ∧
      ((200 * Enclosure.halfPiHi : Nat) : Rat) * up < 10294371 * pow2 (-15)) = true := by
  decide +kernel

open PTX.Instructions in
example : let fmt := FloatFormat.binary32
    let b (c : Bool) (a : Nat) : Option Rat :=
      match fmt.decodeNat a with
      | .finite x => Sin.bound c x
      | _ => none
    [b false 0x40c90fda, b false 0xc0c90fda, b false 0x40c90fdb, b false 0x439d1462,
      b false 0xc39d1462, b false 0x439d1463, b true 0x3f800000, b true 0xbf800000,
      b true 0x3f800001, b true 0x42480000, b true 0x42480001]
  = [some Sin.errRadiansNear, some Sin.errRadiansNear, some Sin.errRadiansFar,
     some Sin.errRadiansFar, some Sin.errRadiansFar, none, some Sin.errCyclesNear,
     some Sin.errCyclesNear, some Sin.errCyclesFar, some Sin.errCyclesFar, none] := by
  decide +kernel

/-! ### Which results `sin.approx.f32` allows

A result within the bound of its range of the exact value, absolutely: of either sign, and
a zero of either sign, where its value is within it. -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (cycles ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Sin.allowed fmt cycles ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `sin 1 = 0.8414709848`: within `2^-20.5`, eleven numbers below and ten above `0x3f576aa4`
--   (the nearest), with and without `.ftz`; not a NaN, not an infinity.
example : (among false false 0x3f800000 [0x3f576a99, 0x3f576a9a, 0x3f576aaf, 0x3f576ab0, 0x7fffffff,
      0x7f800000],
    among false true 0x3f800000 [0x3f576a99, 0x3f576a9a, 0x3f576aaf, 0x3f576ab0])
  = ([false, true, true, false, false, false], [false, true, true, false]) := by decide +kernel
-- Just below `2π`, `sin a = -3.0 · 10^-7`, within `2^-20.5`: zeros of both signs and positive
--   numbers up to `3.7 · 10^-7` are allowed, though `sin a` is negative.
example : among false false 0x40c90fda [0xb5830ad4, 0xb5830ad3, 0x80000000, 0x00000000, 0x34000000,
      0x34c7e87d, 0x34c7e87e, 0x381e51e1]
  = [false, true, true, true, true, true, false, false] := by decide +kernel
-- Just above `2π`, `sin a = 1.7 · 10^-7`, within `2^-14.7`.
example : among false false 0x40c90fdb [0xb81cda67, 0xb81cda66, 0x381e51e1, 0x381e51e2, 0x00000000]
  = [false, true, true, false, true] := by decide +kernel
-- Just below `100π`: within `2^-14.7`; just above, any encoding: a NaN, an infinity, 2.
example : (among false false 0x439d1462 [0xb8827599, 0xb8827598, 0x3759045b, 0x3759045c, 0x7fffffff],
    among false false 0x439d1463 [0x7fffffff, 0x7f800000, 0xff800000, 0x40000000, 0x00000000],
    among false true 0xc39d1463 [0x7fffffff, 0x40000000])
  = ([false, true, true, false, false], [true, true, true, true, true], [true, true]) := by
  decide +kernel
-- `300`: `sin a = -0.99975584`, within `2^-14.7`.
example : among false false 0x43960000 [0xbf7ff277, 0xbf7ff276, 0xbf7fed8a, 0xbf7fed89]
  = [false, true, true, false] := by decide +kernel
-- Far beyond the ranges, the largest number: any encoding.
example : among false false 0x7f7fffff [0x7fffffff, 0x7f800000, 0x4f000000] = [true, true, true] := by
  decide +kernel
-- Beyond the ranges with `.ftz` (review, round 1): any encoding but a subnormal one, which
--   "flushes subnormal ... results" forbids for every operand; zeros of both signs are allowed.
--   Without `.ftz` a subnormal result is allowed there. `400` in radians, `51` in cycles.
example : (among false true 0x43c80000 [0x00000001, 0x807fffff, 0x00000000, 0x80000000, 0x00800000,
      0x7fffffff],
    among false false 0x43c80000 [0x00000001, 0x807fffff],
    among true true 0x424c0000 [0x00000001, 0x80000001, 0x00000000, 0x80000000, 0x3f800000])
  = ([false, false, true, true, true, true], [true, true], [false, false, true, true, true]) := by
  decide +kernel

-- The table of the section: an infinity gives a NaN (any NaN); a zero gives itself; a NaN a
--   NaN; exactly these.
example : [among false false 0x7f800000 [0x7fffffff, 0xffc00001, 0x7f800000, 0x00000000],
    among false true 0xff800000 [0x7fffffff, 0x00000000],
    among false false 0x00000000 [0x00000000, 0x80000000, 0x00000001],
    among false true 0x80000000 [0x80000000, 0x00000000],
    among false false 0x7fc12345 [0x7fffffff, 0x00000000],
    among true true 0xff800000 [0x7fffffff, 0x00000000],
    among true true 0x80000000 [0x80000000, 0x00000000]]
  = [[true, true, false, false], [true, false], [true, false, false], [true, false], [true, false],
     [true, false], [true, false]] := by decide +kernel

-- A subnormal operand. Without `.ftz` it is a number: `sin a` is next to 0, and anything
--   within `2^-20.5` of it is allowed, subnormal numbers and zeros of both signs among them
--   (`0x353504f3` is the largest number at most `2^-20.5`); with `.ftz` it is a zero of its
--   sign, which is the result.
example : (among false false 0x00000001 [0xb53504f4, 0xb53504f3, 0x80000001, 0x80000000, 0x00000000,
      0x00000001, 0x353504f3, 0x353504f4],
    among false true 0x00000001 [0x00000000, 0x80000000, 0x00000001],
    among false true 0x807fffff [0x80000000, 0x00000000])
  = ([false, true, true, true, true, true, true, false], [true, false, false], [true, false]) := by
  decide +kernel
-- `.ftz` on results: for `a = 2^-100` no subnormal number is a result, and zeros of both signs
--   and the smallest normal numbers are; without `.ftz` the subnormal numbers are too.
example : (among false true 0x0d800000 [0x00000001, 0x80000001, 0x007fffff, 0x00000000, 0x80000000,
      0x00800000, 0x80800000, 0x353504f3, 0x353504f4],
    among false false 0x0d800000 [0x00000001, 0x80000001, 0x007fffff])
  = ([false, false, false, true, true, true, true, true, false], [true, true, true]) := by
  decide +kernel

/-! ### Which results `sin.approx.2pi.ftz.f32` allows

In cycles: the exact value of `sin (2πa)` at a multiple of a quarter turn is `0`, `1` or `-1`,
and the bound `2^-20` is a number of the format, so the edges are exact. -/

-- One turn: `sin 2π = 0`; the bound reaches `2^-20` exactly, of either sign; zeros of both
--   signs; no subnormal number (`.ftz`).
example : among true true 0x3f800000 [0xb5800001, 0xb5800000, 0x80000000, 0x00000000, 0x00000001,
      0x35800000, 0x35800001]
  = [false, true, true, true, false, true, false] := by decide +kernel
-- A quarter turn: `sin (π/2) = 1`, and the results reach `1 - 2^-20` and `1 + 2^-20`, above 1.
example : among true true 0x3e800000 [0x3f7fffef, 0x3f7ffff0, 0x3f800000, 0x3f800008, 0x3f800009]
  = [false, true, true, true, false] := by decide +kernel
-- An eighth of a turn: `sin (π/4) = 0.70710678`.
example : among true true 0x3e000000 [0x3f3504e3, 0x3f3504e4, 0x3f350503, 0x3f350504]
  = [false, true, true, false] := by decide +kernel
-- Just above one turn: the bound `2^-14.2`.
example : among true true 0x3f800001 [0xb85bb828, 0xb85bb827, 0x386200a6, 0x386200a7]
  = [false, true, true, false] := by decide +kernel
-- `50` turns: `sin 100π = 0`, within `2^-14.2`; just above, any encoding.
example : (among true true 0x42480000 [0xb85edc67, 0xb85edc66, 0x385edc66, 0x385edc67, 0x7fffffff],
    among true true 0x42480001 [0x7fffffff, 0x7f800000, 0x3f800000])
  = ([false, true, true, false, false], [true, true, true]) := by decide +kernel

/-! ### `.ftz` and the zeros: `within` and `tinyIn`

A zero of a sign is a result with `.ftz` where a subnormal number of that sign is within the
bound, also where `0` is not. No operand of single precision gives such an interval (its
width is twice a bound, far above the subnormal numbers), so this is checked on `within`
itself. -/

open PTX.Instructions in
example : let fmt := FloatFormat.binary32
    let u : Rat := pow2 (-149)
    (Sin.within fmt true (3 * u) 1 (.zero false), Sin.within fmt true (3 * u) 1 (.zero true),
     Sin.within fmt false (3 * u) 1 (.zero false), Sin.within fmt true (-1) (-pow2 (-126) + u) (.zero true),
     Sin.within fmt true (-1) (-pow2 (-126)) (.zero true), Sin.within fmt true (pow2 (-126)) 1 (.zero false),
     Sin.within fmt true (u / 2) (u / 2 + u / 4) (.zero false))
  = (true, false, false, true, false, false, false) := by decide +kernel

/-! ### The enclosures, by themselves

Checks that need no other computation of the sine: the exact values where the reduction is
exact; `sin² + cos² = 1`; `sin (π/4)² = 1/2`; `sin (π/6) = 1/2`; `355/113` is just above `π`,
where the sine is negative and above `-3 · 10^-7`; and `π/2` itself against Archimedes'
`333/106 < π < 355/113`. -/

open PTX.Instructions.Enclosure in
example : [sin 0, cos 0, sinCycles 0, cosCycles 0, sinCycles (1/4), cosCycles (1/2),
    sinCycles (-1/4), sinCycles (1/2), cosCycles (3/4), sinCycles 7]
  = [(0, 0), (1, 1), (0, 0), (1, 1), (1, 1), (-1, -1), (-1, -1), (0, 0), (0, 0), (0, 0)] := by
  decide +kernel

open PTX.Instructions.Enclosure in
example : let s := sin 1; let c := cos 1; let h := sinCycles (1/8); let t := sinCycles (1/12)
    let p := sin (355/113)
    decide (0 < s.1 ∧ 0 < c.1 ∧ s.1 * s.1 + c.1 * c.1 ≤ 1 ∧ 1 ≤ s.2 * s.2 + c.2 * c.2 ∧
      h.1 * h.1 ≤ 1/2 ∧ 1/2 ≤ h.2 * h.2 ∧ t.1 ≤ 1/2 ∧ 1/2 ≤ t.2 ∧
      p.2 < 0 ∧ -3 * pow2 (-23) ≤ p.1) = true := by
  decide +kernel

open PTX.Instructions.Enclosure in
example : decide ((333 : Rat) / 106 < 2 * (halfPiLo : Rat) * pow2 (-128) ∧
    2 * (halfPiHi : Rat) * pow2 (-128) < 355 / 113) = true := by decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f32 %a, 0f3e000000          // 0.125
1  sin.approx.f32 %d, %a           // asks the oracle
2  sin.approx.2pi.ftz.f32 %e, %a   // asks it again: sin (π/4)
```

The step takes the answer as it comes. That an answer which is not allowed is no behaviour
is the law `Sin.not_behaves_exec`. -/

def kernelSin : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3e000000)],
   ins "sin" ["approx", "f32"] [r "%d", r "%a"],
   ins "sin" ["approx", "2pi", "ftz", "f32"] [r "%e", r "%a"], ret]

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
  ((link PTX.Instructions.decoder (modOf [kernel kernelSin])).toOption.bind fun m =>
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
-- `sin 0.125 = 0.12467473`, nearest `0x3dff5577`: it and a number some units away are answers.
example : withOracle [0x3dff5577] 1 = some (.inr (some 0x3dff5577, none, [])) := by decide +kernel
example : withOracle [0x3dff5570] 1 = some (.inr (some 0x3dff5570, none, [])) := by decide +kernel
-- Each form asks once; the answer that is left stays.
example : withOracle [0x3dff5577, 0x3f3504f3, 5] 2
    = some (.inr (some 0x3dff5577, some 0x3f3504f3, [5])) := by decide +kernel

end PTX.Tests.Instructions.Sin
