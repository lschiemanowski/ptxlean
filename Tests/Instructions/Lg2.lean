module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `lg2`

What the decoder of `PTXLean/Instructions/Lg2.lean` says, with one example for each probe on
`lg2` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; which results the form allows, at the edges of its range, of its bound and of the
format; some checks of the enclosure of `log2` (`Instructions/Enclosure.lean`) that need no
other computation; and a kernel in which the oracle chooses the result. The enclosure is
compared with `decimal` and `mpmath` in `Tests/Instructions/Lg2Enclosure.lean`, and the
model with an RTX 5090 in `Tests/Instructions/Lg2Vectors.lean`.
-/

namespace PTX.Tests.Instructions.Lg2

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- lg2-approx
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- lg2-approx-ftz
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- lg2-ftz-first: STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.ftz`, the type
example : verdict (ins "lg2" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-type-first: STRICTER
example : verdict (ins "lg2" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- lg2-ftz-after-type: STRICTER
example : verdict (ins "lg2" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-reversed: STRICTER
example : verdict (ins "lg2" ["f32", "ftz", "approx"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-approx-twice: STRICTER: the syntax of the section has `.approx` once
example : verdict (ins "lg2" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-approx-ftz-approx: STRICTER
example : verdict (ins "lg2" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-ftz-twice
example : verdict (ins "lg2" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-no-approx
example : verdict (ins "lg2" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- lg2-ftz-no-approx
example : verdict (ins "lg2" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- lg2-rn
example : verdict (ins "lg2" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- lg2-approx-rn
example : verdict (ins "lg2" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-sat
example : verdict (ins "lg2" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-relu
example : verdict (ins "lg2" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-full
example : verdict (ins "lg2" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- lg2-cc
example : verdict (ins "lg2" ["approx", "cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-satfinite
example : verdict (ins "lg2" ["approx", "satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-f64
example : verdict (ins "lg2" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- lg2-ftz-f64
example : verdict (ins "lg2" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- lg2-f32x2
example : verdict (ins "lg2" ["approx", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- lg2-integer-type
example : verdict (ins "lg2" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- lg2-bits-type
example : verdict (ins "lg2" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- lg2-type-twice
example : verdict (ins "lg2" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-single-and-half
example : verdict (ins "lg2" ["approx", "f32", "f16"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-f16: the section has `.f32` only, and `ptxas` rejects a half-precision type
example : verdict (ins "lg2" ["approx", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- lg2-f16x2
example : verdict (ins "lg2" ["approx", "f16x2"] [r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- lg2-bf16
example : verdict (ins "lg2" ["approx", "ftz", "bf16"] [r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- lg2-bf16x2
example : verdict (ins "lg2" ["approx", "ftz", "bf16x2"] [r "%br", r "%br"])
    = .invalid := by decide +kernel
-- lg2-bits-registers
example : verdict (ins "lg2" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- lg2-bits-source
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [r "%f", r "%br"])
    = .accepted := by decide +kernel
-- lg2-integer-destination
example : verdict (ins "lg2" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- lg2-integer-source
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- lg2-signed-source
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- lg2-double-source
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- lg2-double-destination
example : verdict (ins "lg2" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- lg2-wide-bits-destination
example : verdict (ins "lg2" ["approx", "f32"] [r "%bd", r "%f"]) = .invalid := by decide +kernel
-- lg2-narrow-bits-source
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%bh"]) = .invalid := by decide +kernel
-- lg2-constant
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- lg2-negative-constant
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [r "%f", .const (.un .neg (.float 2))])
    = .accepted := by decide +kernel
-- lg2-hex-constant
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- lg2-double-constant
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- lg2-integer-constant
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- lg2-hex-integer-constant
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", n 0x40000000])
    = .invalid := by decide +kernel
-- lg2-component-source
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- lg2-component-destination
example : verdict (ins "lg2" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- lg2-component-destination-v4
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- lg2-bits-component-destination
example : verdict (ins "lg2" ["approx", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- lg2-components
example : verdict (ins "lg2" ["approx", "f32"] [sel "%vf" 0, sel "%vf" 1])
    = .accepted := by decide +kernel
-- lg2-component-destination-guard: DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/lg2.py`).
example : verdict (ins "lg2" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- lg2-component-destination-guard-first: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- lg2-vector
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- lg2-bucket
example : verdict (ins "lg2" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- lg2-special-register
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- lg2-special-bits-register
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- lg2-one-operand
example : verdict (ins "lg2" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- lg2-three-operands
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-address-operand
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- lg2-variable
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- lg2-variable-offset
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- lg2-not-predicate
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- lg2-function: STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- lg2-kernel: STRICTER: the name of the kernel
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [r "%f", r "k"])
    = .invalid := by decide +kernel
-- lg2-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "lg2" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-pred-after-type: STRICTER
example : verdict (ins "lg2" ["approx", "f32", "pred"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- lg2-guard
example : verdict (ins "lg2" ["approx", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- lg2-negated-guard
example : verdict (ins "lg2" ["approx", "ftz", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

/-! ### What a form needs

`lg2.approx.f32` is "supported on all target architectures", from PTX 1.4 with its
modifiers: it needs nothing but its type, on every target. (`ptxas` of CUDA 13.2 has no
target below `sm_75`, so there is no probe.) -/

def lg2On (sm : Nat) (mods : List String) : Bool :=
  (check table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "lg2" mods [r "%f", r "%f"], ret]] ⟨9, 2⟩ sm)).toOption.isSome

example : (lg2On 13 ["approx", "f32"], lg2On 13 ["approx", "ftz", "f32"],
    lg2On 120 ["approx", "ftz", "f32"]) = (true, true, true) := by decide +kernel

/-! ### Which results `lg2.approx.f32` allows

For `0.5 < a < 2` a number within `2^-22` of a point of the enclosure of `log2 a`; outside,
within `2^-22 · |y|` of such a point `y` (`Lg2.reach`). -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Lg2.allowed fmt ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `log2 1 = 0`, the absolute bound: both zeros, `±2^-22` and the numbers between, the
--   subnormal ones among them; not the numbers next beyond `±2^-22`, nor an infinity or a NaN.
example : among false 0x3f800000 [0x00000000, 0x80000000, 0x34800000, 0xb4800000, 0x00000001,
    0x80000001, 0x34800001, 0xb4800001, 0xff800000, 0x7fffffff]
  = [true, true, true, true, true, true, false, false, false, false] := by decide +kernel
-- With `.ftz` no result is subnormal; both zeros, which a subnormal result would be flushed
--   to, and `±2^-22` are allowed.
example : among true 0x3f800000 [0x00000000, 0x80000000, 0x34800000, 0xb4800000, 0x00000001,
    0x80000001, 0x00800000, 0x34800001]
  = [true, true, true, true, false, false, true, false] := by decide +kernel

-- Inside (0.5, 2) the sign is not asked: next to 1 `log2 a` is within `2^-22` of zero, and
--   results of the other sign and zeros are allowed. `a = 1 + 2^-23`, `log2 a = 1.72 · 10^-7`:
--   from `-6.64 · 10^-8` to `4.10 · 10^-7`; `a = 1 - 2^-24`, `log2 a = -8.6 · 10^-8`: up to
--   `1.52 · 10^-7`, which `2^-23` is below and `2^-22` above.
example : (among false 0x3f800001 [0xb3800000, 0xb38f0000, 0x80000001, 0x00000000, 0x80000000,
      0x34dc551d, 0x34dc551e],
    among true 0x3f800001 [0x80000000, 0x00000000, 0x80000001],
    among false 0x3f7fffff [0x34000000, 0x34800000, 0x00000000, 0xb4a20000, 0xb4b00000])
  = ([true, false, true, true, true, true, false], [true, true, false],
     [true, false, true, true, false]) := by decide +kernel

-- `a = 0.5` and `a = 2`: the range is open, so the bound is relative; `|log2 a| = 1`, so it is
--   `2^-22` either way: `1 - 2^-22 = 0x3f7ffffc` to `1 + 2^-22 = 0x3f800002`, mirrored for
--   0.5; not the other sign.
example : (among false 0x40000000 [0x3f7ffffb, 0x3f7ffffc, 0x3f800000, 0x3f800002, 0x3f800003,
      0xbf800000],
    among false 0x3f000000 [0xbf7ffffb, 0xbf7ffffc, 0xbf800000, 0xbf800002, 0xbf800003,
      0x3f800000],
    among true 0x3f000000 [0xbf7ffffc, 0xbf800002, 0xbf800003])
  = ([false, true, true, true, false, false], [false, true, true, true, false, false],
     [true, true, false]) := by decide +kernel
-- Next to them, inside and outside: `0x3f000001` (absolute) and `0x3effffff` (relative);
--   `0x3fffffff` (absolute) and `0x40000001` (relative).
example : (among false 0x3f000001 [0xbf7ffff9, 0xbf7ffffa, 0xbf800000, 0xbf800001],
    among false 0x3effffff [0xbf7ffffd, 0xbf7ffffe, 0xbf800002, 0xbf800003],
    among false 0x3fffffff [0x3f7ffffa, 0x3f7ffffb, 0x3f800001, 0x3f800002],
    among false 0x40000001 [0x3f7ffffe, 0x3f7fffff, 0x3f800003, 0x3f800004])
  = ([false, true, true, false], [false, true, true, false], [false, true, true, false],
     [false, true, true, false]) := by decide +kernel

-- A power of two: `log2 a` is an integer, the enclosure is exact, and the bound relative:
--   `2^127`: `127 · 2^-22` is 3.97 units of `2^-17`, three numbers on either side; `2^-126`
--   and `2^-149`, the smallest subnormal number: `126 · 2^-22` is 3.94 units of `2^-17`, and
--   `149 · 2^-22` 2.33 units of `2^-16`.
example : (among false 0x7f000000 [0x42fdfffc, 0x42fdfffd, 0x42fe0000, 0x42fe0003, 0x42fe0004],
    among false 0x00800000 [0xc2fbfffc, 0xc2fbfffd, 0xc2fc0003, 0xc2fc0004],
    among false 0x00000001 [0xc314fffd, 0xc314fffe, 0xc3150000, 0xc3150002, 0xc3150003])
  = ([false, true, true, true, false], [false, true, true, false],
     [false, true, true, true, false]) := by decide +kernel

-- Outside (0.5, 2) a result has the sign of `log2 a`, which the relative bound implies: no
--   zero, no number of the other sign; at `a = 4`, at `2^-149`, at the largest number (whose
--   `log2` is `128 - 8.6 · 10^-8`: 128 is within the bound, and is a result).
example : (among false 0x40800000 [0x40000000, 0xc0000000, 0x00000000, 0x80000000],
    among false 0x00000001 [0x43150000, 0x00000000, 0x80000000],
    among true 0x7f7fffff [0x43000000, 0x42ffffff, 0xc2ffffff, 0x00000000])
  = ([true, false, false, false], [false, false, false], [true, true, false, false]) := by
  decide +kernel

-- The table of the section: `-Inf` and a negative number give a NaN; `-0` and `+0` give
--   `-Inf`; `+Inf` gives `+Inf`; a NaN a NaN; exactly these.
example : (among false 0xff800000 [0x7fffffff, 0xffc00000, 0xff800000, 0x00000000],
    among false 0xbf800000 [0x7fc00000, 0xff800000],
    among true 0xff7fffff [0x7fffffff, 0x42ffffff],
    among false 0x00000000 [0xff800000, 0x7f800000, 0xc3150000])
  = ([true, true, false, false], [true, false], [true, false], [true, false, false]) := by
  decide +kernel
example : (among true 0x80000000 [0xff800000, 0x7f800000],
    among false 0x7f800000 [0x7f800000, 0x7f7fffff, 0x7fffffff],
    among false 0x7fc12345 [0x7fffffff, 0x7f800000, 0x00000000],
    among true 0xff800001 [0xffc00001, 0xff800000])
  = ([true, false], [true, false, false], [true, false, false], [true, false]) := by
  decide +kernel

-- Subnormal operands. A negative one is a negative number without `.ftz`, which the table
--   reads "-normal": a NaN (so the device, `scripts/probes/lg2.py`); with `.ftz` it is `-0`,
--   which gives `-Inf`. A positive one without `.ftz` is a number (`log2 (3 · 2^-149)`, which
--   is `-147.415`); with `.ftz` it is `+0`, which gives `-Inf`.
example : (among false 0x80000001 [0x7fffffff, 0xff800000],
    among false 0x807fffff [0x7fffffff, 0xff800000],
    among true 0x80000001 [0xff800000, 0x7fffffff],
    among true 0x807fffff [0xff800000, 0x7fffffff])
  = ([true, false], [true, false], [true, false], [true, false]) := by decide +kernel
example : (among false 0x00000003 [0xc3136a40, 0xff800000],
    among true 0x00000003 [0xff800000, 0xc3136a40],
    among true 0x007fffff [0xff800000, 0xc2fc0000])
  = ([true, false], [true, false], [true, false]) := by decide +kernel

-- `.ftz`: the input is flushed, then the table. On either side of the smallest normal number
--   of either sign: the largest subnormal number gives `-Inf` through `+0`, and its negative
--   `-Inf` through `-0`; `2^-126` is not flushed and gives `-126` within the bound, and
--   `-2^-126` is a negative number and gives a NaN, not `-Inf`.
example : (among true 0x007fffff [0xff800000, 0xc2fc0000, 0x7fffffff],
    among true 0x00800000 [0xc2fc0000, 0xff800000],
    among true 0x807fffff [0xff800000, 0x7fffffff],
    among true 0x80800000 [0x7fffffff, 0xff800000])
  = ([true, false, false], [true, false], [true, false], [true, false]) := by decide +kernel

/-! ### The parts of `allowed` -/

open PTX.Instructions in
-- The interval within the bound of the enclosure: absolute inside the range, relative
--   outside (to the end of each side's magnitude).
example : (Lg2.reach 1 (0, 0), Lg2.reach 4 (2, 2), Lg2.reach (1 / 4) (-2, -2), Lg2.reach 2 (1, 1),
    Lg2.reach (1 / 2) (-1, -1))
  = ((-pow2 (-22), pow2 (-22)), (2 - pow2 (-21), 2 + pow2 (-21)),
     (-2 - pow2 (-21), -2 + pow2 (-21)), (1 - pow2 (-22), 1 + pow2 (-22)),
     (-1 - pow2 (-22), -1 + pow2 (-22))) := by decide +kernel

open PTX.Instructions in
-- What `.ftz` flushes to a zero of a sign: a number of the format of that sign below the
--   smallest normal number, or zero, within the interval. Not where the interval holds only
--   numbers from `2^-126` on, nor where it lies between two multiples of `2^-149`.
example : ([(pow2 (-130), 1), (pow2 (-126), 1), (pow2 (-150), 3 * pow2 (-151)), (-1, 0),
      (-1, -pow2 (-130)), (pow2 (-126) - pow2 (-149), 1)].map
      fun (lo, hi) => Lg2.flushedIn .binary32 false lo hi,
    [(-1, -pow2 (-130)), (-1, -pow2 (-126)), (0, 1), (pow2 (-149), 1)].map
      fun (lo, hi) => Lg2.flushedIn .binary32 true lo hi)
  = ([true, false, false, true, false, true], [true, false, true, false]) := by decide +kernel

/-! ### The enclosure, by itself

Checks that need no other computation of the logarithm: at a power of two the enclosure is
the integer itself; at 0 and below the function gives `(0, 0)`; the sums of the enclosures
of `log2 (3/2)` and `log2 (4/3)`, and of `log2 3` and `log2 (1/3)`, hold 1 and 0; the
enclosure of `log2 9` meets twice that of `log2 3`; and `log2 3` to fifteen digits. -/

open PTX.Instructions in
example : (Enclosure.log2 1, Enclosure.log2 2, Enclosure.log2 (1 / 2),
    Enclosure.log2 (pow2 (-149)))
  = ((0, 0), (1, 1), (-1, -1), (-149, -149)) := by decide +kernel
open PTX.Instructions in
example : (Enclosure.log2 (pow2 127), Enclosure.log2 0, Enclosure.log2 (-3))
  = ((127, 127), (0, 0), (0, 0)) := by decide +kernel

open PTX.Instructions in
example : let a := Enclosure.log2 (3 / 2); let b := Enclosure.log2 (4 / 3)
    let t := Enclosure.log2 3; let u := Enclosure.log2 (1 / 3); let n := Enclosure.log2 9
    decide (a.1 + b.1 ≤ 1 ∧ 1 ≤ a.2 + b.2 ∧ t.1 + u.1 ≤ 0 ∧ 0 ≤ t.2 + u.2 ∧
      n.1 ≤ 2 * t.2 ∧ 2 * t.1 ≤ n.2) = true := by decide +kernel

open PTX.Instructions in
-- `log2 3 = 1.584962500721156...`
example : let t := Enclosure.log2 3
    decide ((1584962500721156 : Rat) / 10 ^ 15 ≤ t.1 ∧ t.2 ≤ (1584962500721157 : Rat) / 10 ^ 15)
      = true := by decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f32 %a, 0f3fc00000     // 1.5
1  lg2.approx.f32 %d, %a      // asks the oracle
2  lg2.approx.ftz.f32 %e, %a  // asks it again
```

`log2 1.5 = 0.5849625...`; the results allowed are `0x3f15c017` to `0x3f15c01e`. The step
takes the answer as it comes. That an answer which is not allowed is no behaviour is the law
`Lg2.not_behaves_exec`. -/

def kernelLg2 : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3fc00000)],
   ins "lg2" ["approx", "f32"] [r "%d", r "%a"],
   ins "lg2" ["approx", "ftz", "f32"] [r "%e", r "%a"], ret]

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
  ((link PTX.Instructions.decoder (modOf [kernel kernelLg2])).toOption.bind fun m =>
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
-- Each of the allowed results can be the answer: the two ends of the allowed ones.
example : withOracle [0x3f15c017] 1 = some (.inr (some 0x3f15c017, none, [])) := by decide +kernel
example : withOracle [0x3f15c01e] 1 = some (.inr (some 0x3f15c01e, none, [])) := by decide +kernel
-- Each form asks once; the answer that is left stays.
example : withOracle [0x3f15c01a, 0x3f15c018, 5] 2
    = some (.inr (some 0x3f15c01a, some 0x3f15c018, [5])) := by decide +kernel

end PTX.Tests.Instructions.Lg2
