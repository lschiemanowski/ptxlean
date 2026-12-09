module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cos`

What the decoder of `PTXLean/Instructions/Cos.lean` says, with one example for each probe on
`cos` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); when the instruction is
available; the bounds and the ranges of the section; which results the forms allow, at the
edges of the bounds, of the ranges and of the format, near the zeros of the cosine and at the
table of the section; some checks of the enclosures of the cosine
(`Instructions/Enclosure.lean`) that need no other computation; and a kernel in which the
oracle chooses the result. The enclosures are compared with `mpmath` and `decimal` in
`Tests/Instructions/CosEnclosure.lean`, and the model with an RTX 5090 in
`Tests/Instructions/CosVectors.lean`.

The encodings at the edges of the bounds below were computed with `scripts/probes/cos.py`'s
reference (`mpmath`, the bounds of the text tested exactly), not by the model: the last
allowed encoding on either side and the first that is not. That reference is for radians; the
edges in cycles were computed the same way with `mpmath.cospi` of `2a` taken modulo a turn,
and the bounds `2^-19.9` and `2^-14.2` tested exactly (as tenth powers), by a script that is
not kept.
-/

namespace PTX.Tests.Instructions.Cos

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- cos-approx
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- cos-approx-ftz
example : verdict (ins "cos" ["approx", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- cos-ftz-first: STRICTER: the syntax of the section has the modifiers in the order `.approx`, `.2pi`, `.ftz`, the type
example : verdict (ins "cos" ["ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-type-first: STRICTER
example : verdict (ins "cos" ["f32", "approx"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-ftz-after-type: STRICTER
example : verdict (ins "cos" ["approx", "f32", "ftz"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-reversed: STRICTER
example : verdict (ins "cos" ["f32", "ftz", "approx"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-approx-twice: STRICTER: the syntax of the section has `.approx` once
example : verdict (ins "cos" ["approx", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-approx-ftz-approx: STRICTER
example : verdict (ins "cos" ["approx", "ftz", "approx", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-ftz-twice
example : verdict (ins "cos" ["approx", "ftz", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-no-approx
example : verdict (ins "cos" ["f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-ftz-no-approx
example : verdict (ins "cos" ["ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-rn
example : verdict (ins "cos" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-approx-rn
example : verdict (ins "cos" ["approx", "rn", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-sat
example : verdict (ins "cos" ["approx", "sat", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-relu
example : verdict (ins "cos" ["approx", "relu", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-full
example : verdict (ins "cos" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-cc
example : verdict (ins "cos" ["approx", "cc", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-satfinite
example : verdict (ins "cos" ["approx", "satfinite", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-f64
example : verdict (ins "cos" ["approx", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- cos-ftz-f64
example : verdict (ins "cos" ["approx", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- cos-f32x2
example : verdict (ins "cos" ["approx", "f32x2"] [r "%bd", r "%bd"]) = .invalid := by decide +kernel
-- cos-integer-type
example : verdict (ins "cos" ["approx", "u32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- cos-bits-type
example : verdict (ins "cos" ["approx", "b32"] [r "%br", r "%br"]) = .invalid := by decide +kernel
-- cos-type-twice
example : verdict (ins "cos" ["approx", "f32", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-single-and-half
example : verdict (ins "cos" ["approx", "f32", "f16"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-bits-registers
example : verdict (ins "cos" ["approx", "f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- cos-bits-source
example : verdict (ins "cos" ["approx", "ftz", "f32"] [r "%f", r "%br"])
    = .accepted := by decide +kernel
-- cos-integer-destination
example : verdict (ins "cos" ["approx", "f32"] [r "%r", r "%f"]) = .invalid := by decide +kernel
-- cos-integer-source
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- cos-signed-source
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%s"]) = .invalid := by decide +kernel
-- cos-double-source
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- cos-double-destination
example : verdict (ins "cos" ["approx", "f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- cos-wide-bits-destination
example : verdict (ins "cos" ["approx", "f32"] [r "%bd", r "%f"]) = .invalid := by decide +kernel
-- cos-narrow-bits-source
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%bh"]) = .invalid := by decide +kernel
-- cos-constant
example : verdict (ins "cos" ["approx", "f32"] [r "%f", dec 2.0]) = .accepted := by decide +kernel
-- cos-negative-constant
example : verdict (ins "cos" ["approx", "ftz", "f32"] [r "%f", .const (.un .neg (.float 2))])
    = .accepted := by decide +kernel
-- cos-hex-constant
example : verdict (ins "cos" ["approx", "f32"] [r "%f", .atom (.imm (.f32Bits 0x40000000))])
    = .accepted := by decide +kernel
-- cos-double-constant
example : verdict (ins "cos" ["approx", "f32"] [r "%f", .atom (.imm (.f64Bits 0x4000000000000000))])
    = .accepted := by decide +kernel
-- cos-integer-constant
example : verdict (ins "cos" ["approx", "f32"] [r "%f", n 2]) = .invalid := by decide +kernel
-- cos-hex-integer-constant
example : verdict (ins "cos" ["approx", "f32"] [r "%f", n 0x40000000])
    = .invalid := by decide +kernel
-- cos-component-source
example : verdict (ins "cos" ["approx", "f32"] [r "%f", sel "%vf" 0])
    = .accepted := by decide +kernel
-- cos-component-destination
example : verdict (ins "cos" ["approx", "f32"] [sel "%vf" 1, r "%f"])
    = .accepted := by decide +kernel
-- cos-component-destination-v4
example : verdict (ins "cos" ["approx", "ftz", "f32"] [sel "%vf" 3, r "%f"])
    = .accepted := by decide +kernel
-- cos-bits-component-destination
example : verdict (ins "cos" ["approx", "f32"] [sel "%vb" 1, r "%br"])
    = .accepted := by decide +kernel
-- cos-components
example : verdict (ins "cos" ["approx", "f32"] [sel "%vf" 0, sel "%vf" 1])
    = .accepted := by decide +kernel
-- cos-component-destination-guard: DEVICE: D1. Under a guard that does not hold the device writes the first component into the second (`scripts/probes/cos.py`).
example : verdict (ins "cos" ["approx", "f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- cos-component-destination-guard-first: DEVICE: D1. The first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "cos" ["approx", "ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- cos-vector
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- cos-bucket
example : verdict (ins "cos" ["approx", "f32"] [.atom (.bucket), r "%f"])
    = .invalid := by decide +kernel
-- cos-special-register
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%laneid"])
    = .invalid := by decide +kernel
-- cos-special-bits-register
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%envreg0"])
    = .invalid := by decide +kernel
-- cos-one-operand
example : verdict (ins "cos" ["approx", "f32"] [r "%f"]) = .invalid := by decide +kernel
-- cos-three-operands
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-address-operand
example : verdict (ins "cos" ["approx", "f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- cos-variable
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- cos-variable-offset
example : verdict (ins "cos" ["approx", "f32"] [r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- cos-not-predicate
example : verdict (ins "cos" ["approx", "f32"] [r "%f", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- cos-function: STRICTER: the name of a device function as a source; the spec has it in `call` and `mov` (6.4.4)
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- cos-kernel: STRICTER: the name of the kernel
example : verdict (ins "cos" ["approx", "ftz", "f32"] [r "%f", r "k"])
    = .invalid := by decide +kernel
-- cos-pred-modifier: STRICTER: `.pred` as a modifier, which the syntax does not have
example : verdict (ins "cos" ["approx", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-pred-after-type: STRICTER
example : verdict (ins "cos" ["approx", "f32", "pred"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-guard
example : verdict (ins "cos" ["approx", "f32"] [r "%f", r "%f"] (gd "%p"))
    = .accepted := by decide +kernel
-- cos-negated-guard
example : verdict (ins "cos" ["approx", "ftz", "f32"] [r "%f", r "%f"] (gd "%p" true))
    = .accepted := by decide +kernel

-- cos-2pi: NEWER: `.2pi` is from PTX 9.5; the ptxas of CUDA 13.2 does not parse it ("Parsing error near 'pi'")
example : verdict (ins "cos" ["approx", "2pi", "ftz", "f32"] [r "%f", r "%f"])
    = .accepted := by decide +kernel
-- cos-2pi-no-ftz: "The .ftz qualifier is required when .2pi is specified"
example : verdict (ins "cos" ["approx", "2pi", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-ftz-2pi
example : verdict (ins "cos" ["approx", "ftz", "2pi", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-2pi-first
example : verdict (ins "cos" ["2pi", "approx", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-2pi-twice
example : verdict (ins "cos" ["approx", "2pi", "2pi", "ftz", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- cos-2pi-no-approx
example : verdict (ins "cos" ["2pi", "ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- cos-2pi-f64
example : verdict (ins "cos" ["approx", "2pi", "ftz", "f64"] [r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- cos-f16
example : verdict (ins "cos" ["approx", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- cos-ftz-f16
example : verdict (ins "cos" ["approx", "ftz", "f16"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- cos-bf16
example : verdict (ins "cos" ["approx", "bf16"] [r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- cos-f16x2
example : verdict (ins "cos" ["approx", "f16x2"] [r "%hx", r "%hx"]) = .invalid := by decide +kernel

/-! ### What a form needs

`cos.approx.f32` is "supported on all target architectures", from PTX 1.4 with its
modifiers: it needs nothing but its type, on every target. "Support for `.2pi` qualifier
introduced in PTX ISA version 9.5" (`Cos.cyclesFeature`), checked here with the feature table
of the instruction set. (`ptxas` of CUDA 13.2 has no target below `sm_75` and no version above
9.2, so there is no probe.) -/

def cosOn (v : Nat) (sm : Nat) (mods : List String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg f32 "%f", ins "cos" mods [r "%f", r "%f"], ret]] ⟨9, v⟩ sm)).toOption.isSome

example : (cosOn 2 13 ["approx", "f32"], cosOn 2 13 ["approx", "ftz", "f32"],
    cosOn 2 120 ["approx", "2pi", "ftz", "f32"], cosOn 4 120 ["approx", "2pi", "ftz", "f32"],
    cosOn 5 120 ["approx", "2pi", "ftz", "f32"], cosOn 5 13 ["approx", "2pi", "ftz", "f32"])
  = (true, true, false, false, true, true) := by decide +kernel

/-! ### The bounds and the ranges

The rational bounds are above the bounds of the text (`errRadiansNear_above` and the others in
`Instructions/Cos.lean` and `Instructions/Sin.lean`), by less than `2^-32` relative. The ranges
are those of `sin`, decided with the lower ends of the enclosures of `2π` and `100π`, between
which and `2π`, `100π` no number of single precision lies (`Tests/Instructions/Sin.lean` checks
it at the neighbours). Here: the bound `Cos.bound` gives on either side of each end. -/

open PTX.Instructions in
example : let fmt := FloatFormat.binary32
    let b (c : Bool) (a : Nat) : Option Rat :=
      match fmt.decodeNat a with
      | .finite x => Cos.bound c x
      | _ => none
    [b false 0x40c90fda, b false 0xc0c90fda, b false 0x40c90fdb, b false 0xc0c90fdb,
      b false 0x439d1462, b false 0xc39d1462, b false 0x439d1463, b false 0xc39d1463,
      b true 0x3f800000, b true 0xbf800000, b true 0x3f800001, b true 0xbf800001,
      b true 0x42480000, b true 0xc2480000, b true 0x42480001, b true 0xc2480001]
  = [some Cos.errRadiansNear, some Cos.errRadiansNear, some Cos.errRadiansFar,
     some Cos.errRadiansFar, some Cos.errRadiansFar, some Cos.errRadiansFar, none, none,
     some Cos.errCyclesNear, some Cos.errCyclesNear, some Cos.errCyclesFar, some Cos.errCyclesFar,
     some Cos.errCyclesFar, some Cos.errCyclesFar, none, none] := by
  decide +kernel

-- The near bounds lie between those of `sin` and its far bounds, and the far ones are `sin`'s.
open PTX.Instructions in
example : decide (Sin.errRadiansNear < Cos.errRadiansNear ∧ Cos.errRadiansNear < Cos.errRadiansFar ∧
    Sin.errCyclesNear < Cos.errCyclesNear ∧ Cos.errCyclesNear < Cos.errCyclesFar ∧
    Cos.errRadiansFar = Sin.errRadiansFar ∧ Cos.errCyclesFar = Sin.errCyclesFar) = true := by
  decide +kernel

/-! ### Which results `cos.approx.f32` allows

A result within the bound of its range of the exact value, absolutely: of either sign, and
a zero of either sign, where its value is within it. -/

open PTX.Instructions in
/-- For an operand, whether each of the encodings is an allowed result. -/
def among (cycles ftz : Bool) (a : Nat) (rs : List Nat) : List Bool :=
  let fmt := FloatFormat.binary32
  rs.map fun r => Cos.allowed fmt cycles ftz (fmt.decodeNat a) (fmt.decodeNat r)

-- `cos 1 = 0.5403023059`: within `2^-20.4`, from `0x3f0a5135` to `0x3f0a514c`, with and without
--   `.ftz`; not a NaN, not an infinity.
example : (among false false 0x3f800000 [0x3f0a5134, 0x3f0a5135, 0x3f0a514c, 0x3f0a514d, 0x7fffffff,
      0x7f800000],
    among false true 0x3f800000 [0x3f0a5134, 0x3f0a5135, 0x3f0a514c, 0x3f0a514d])
  = ([false, true, true, false, false, false], [false, true, true, false]) := by decide +kernel
-- Just below `2π`, `cos a = 1 - 4.6 · 10^-14`, within `2^-20.4`: from `1 - 12 · 2^-24` to
--   `1 + 6 · 2^-23`, above `1`.
example : among false false 0x40c90fda [0x3f7ffff3, 0x3f7ffff4, 0x3f800000, 0x3f800006, 0x3f800007]
  = [false, true, true, true, false] := by decide +kernel
-- Just above `2π`, within `2^-14.7`; and just below `100π` the same.
example : (among false false 0x40c90fdb [0x3f7ffd89, 0x3f7ffd8a, 0x3f80013b, 0x3f80013c],
    among false true 0x439d1462 [0x3f7ffd89, 0x3f7ffd8a, 0x3f80013b, 0x3f80013c, 0x7fffffff])
  = ([false, true, true, false], [false, true, true, false, false]) := by decide +kernel
-- Just above `100π`: any encoding, a NaN, an infinity, 2.
example : (among false false 0x439d1463 [0x7fffffff, 0x7f800000, 0xff800000, 0x40000000, 0x00000000],
    among false true 0xc39d1463 [0x7fffffff, 0x40000000])
  = ([true, true, true, true, true], [true, true]) := by decide +kernel
-- `300`: `cos a = -0.0220966`, within `2^-14.7`.
example : among false false 0x43960000 [0xbcb552c4, 0xbcb552c3, 0xbcb4b52e, 0xbcb4b52d]
  = [false, true, true, false] := by decide +kernel
-- Far beyond the ranges, the largest number: any encoding.
example : among false false 0x7f7fffff [0x7fffffff, 0x7f800000, 0x4f000000] = [true, true, true] := by
  decide +kernel
-- Beyond the ranges with `.ftz`: any encoding but a subnormal one, which "flushes subnormal ...
--   results" forbids for every operand; zeros of both signs are allowed. Without `.ftz` a
--   subnormal result is allowed there. `400` in radians, `51` in cycles.
example : (among false true 0x43c80000 [0x00000001, 0x807fffff, 0x00000000, 0x80000000, 0x00800000,
      0x7fffffff],
    among false false 0x43c80000 [0x00000001, 0x807fffff],
    among true true 0x424c0000 [0x00000001, 0x80000001, 0x00000000, 0x80000000, 0x3f800000])
  = ([false, false, true, true, true, true], [true, true], [false, false, true, true, true]) := by
  decide +kernel

-- Near a zero of the cosine: `a = 0x3fc90fdb`, the number nearest to `π/2`, where
--   `cos a = -4.37 · 10^-8`. Within `2^-20.4`: from `0xb54dbed3` up to `0x3536472d`; zeros of both
--   signs; numbers of the other sign than `cos a`; without `.ftz` subnormal numbers of both
--   signs. With `.ftz` no subnormal number, and zeros of both signs (a subnormal number of
--   either sign is within the bound, and "flushes subnormal ... results to sign-preserving
--   zero" gives the zero of its sign; `0` itself is within it too); the smallest normal
--   numbers are allowed.
example : (among false false 0x3fc90fdb [0xb54dbed4, 0xb54dbed3, 0x80800000, 0x807fffff, 0x80000001,
      0x80000000, 0x00000000, 0x00000001, 0x007fffff, 0x3536472d, 0x3536472e],
    among false true 0x3fc90fdb [0xb54dbed4, 0xb54dbed3, 0x80800000, 0x807fffff, 0x80000001,
      0x80000000, 0x00000000, 0x00000001, 0x007fffff, 0x00800000, 0x3536472d, 0x3536472e])
  = ([false, true, true, true, true, true, true, true, true, true, false],
     [false, true, true, false, false, true, true, false, false, true, true, false]) := by
  decide +kernel

-- The table of the section: an infinity gives a NaN (any NaN); a zero of either sign gives
--   `+1.0`, exactly, and nothing else: not `-1.0`, not a zero, not the numbers next to `1`; a
--   NaN a NaN. In both forms, and in cycles.
example : [among false false 0x7f800000 [0x7fffffff, 0xffc00001, 0x7f800000, 0x3f800000],
    among false true 0xff800000 [0x7fffffff, 0x3f800000],
    among false false 0x00000000 [0x3f800000, 0xbf800000, 0x00000000, 0x3f7fffff, 0x3f800001],
    among false false 0x80000000 [0x3f800000, 0x80000000, 0x3f7fffff],
    among false true 0x80000000 [0x3f800000, 0x00000000],
    among false false 0x7fc12345 [0x7fffffff, 0x3f800000],
    among true true 0xff800000 [0x7fffffff, 0x3f800000],
    among true true 0x80000000 [0x3f800000, 0x3f7fffff],
    among true true 0x00000000 [0x3f800000, 0x3f800001]]
  = [[true, true, false, false], [true, false], [true, false, false, false, false], [true, false, false],
     [true, false], [true, false], [true, false], [true, false], [true, false]] := by decide +kernel

-- A subnormal operand. Without `.ftz` it is a number: `cos a` is next to `1`, and anything
--   within `2^-20.4` of it is allowed, from `1 - 12 · 2^-24` to `1 + 6 · 2^-23`; with `.ftz` it
--   is a zero of its sign, and the table gives `+1.0` exactly: `0x3f7fffff` is allowed without
--   `.ftz` and not with it.
example : (among false false 0x00000001 [0x3f7ffff3, 0x3f7ffff4, 0x3f7fffff, 0x3f800000, 0x3f800006,
      0x3f800007],
    among false false 0x807fffff [0x3f7ffff4, 0x3f800006],
    among false true 0x00000001 [0x3f800000, 0x3f7fffff, 0x3f800001],
    among false true 0x807fffff [0x3f800000, 0x3f7fffff])
  = ([false, true, true, true, true, false], [true, true], [true, false, false], [true, false]) := by
  decide +kernel

/-! ### Which results `cos.approx.2pi.ftz.f32` allows

In cycles: the exact value of `cos (2πa)` at a multiple of a quarter turn is `1`, `0` or `-1`,
and the enclosure is that point. -/

-- One turn: `cos 2π = 1`; the bound `2^-19.9`: from `1 - 17 · 2^-24` to `1 + 8 · 2^-23`.
example : among true true 0x3f800000 [0x3f7fffee, 0x3f7fffef, 0x3f800000, 0x3f800008, 0x3f800009]
  = [false, true, true, true, false] := by decide +kernel
-- A quarter turn: `cos (π/2) = 0`; within `2^-19.9` of either sign, zeros of both signs; no
--   subnormal number (`.ftz`).
example : among true true 0x3e800000 [0xb5892fe0, 0xb5892fdf, 0x80000001, 0x80000000, 0x00000000,
      0x00000001, 0x35892fdf, 0x35892fe0]
  = [false, true, false, true, true, false, true, false] := by decide +kernel
-- An eighth of a turn: `cos (π/4) = 0.70710678`.
example : among true true 0x3e000000 [0x3f3504e2, 0x3f3504e3, 0x3f350504, 0x3f350505]
  = [false, true, true, false] := by decide +kernel
-- Just above one turn: the bound `2^-14.2`; `50` turns: `cos 100π = 1`, within `2^-14.2`; just
--   above, any encoding.
example : (among true true 0x3f800001 [0x3f7ffc84, 0x3f7ffc85, 0x3f8001bd, 0x3f8001be],
    among true true 0x42480000 [0x3f7ffc84, 0x3f7ffc85, 0x3f8001bd, 0x3f8001be, 0x7fffffff],
    among true true 0x42480001 [0x7fffffff, 0x7f800000, 0x3f800000])
  = ([false, true, true, false], [false, true, true, false, false], [true, true, true]) := by
  decide +kernel

/-! ### The price of the rational bound: a witness

`errCyclesNear` is above `2^-19.9` by less than `2^-51.9`. For `a = 0x3e7ffff5`
(`0.25 - 11 · 2^-26`), `cos (2πa) = 1.0298943 · 10^-6`, and the result `0x3205836f`
(`7.7714 · 10^-9`) is at a distance from it between `2^-19.9` and `errCyclesNear`: the text does
not allow it (`0x32058370` is the last encoding below that it allows, computed as said at the
top of the file), the model does. `0x3205836e` is beyond `errCyclesNear` and refused by both. In
radians the margin, `2^-53.3`, is far below the spacing of the numbers of single precision near
`2^-20.4`, and no such result was found near the zeros of the cosine in `[-2π, 2π]`. -/

example : among true true 0x3e7ffff5 [0x3205836e, 0x3205836f, 0x32058370, 0x3609b562, 0x3609b563]
  = [false, true, true, true, false] := by decide +kernel

/-! ### The enclosures, by themselves

Checks that need no other computation of the cosine: the exact values where the reduction is
exact; `sin² + cos² = 1`; `cos (π/3) = 1/2` (`1/6` of a turn); `cos (π/4)² = 1/2`; `355/113`
is just above `π`, where the cosine is just above `-1`; `355/226` just above `π/2`, where it is
negative and above `-2 · 10^-7`; and the cosine is even. -/

open PTX.Instructions.Enclosure in
example : [cos 0, cosCycles 0, cosCycles (1/4), cosCycles (1/2), cosCycles (3/4), cosCycles 1,
    cosCycles (-1/4), cosCycles (-1/2), cosCycles 7, cosCycles (-50), cosCycles (201/4)]
  = [(1, 1), (1, 1), (0, 0), (-1, -1), (0, 0), (1, 1), (0, 0), (-1, -1), (1, 1), (1, 1), (0, 0)] := by
  decide +kernel

open PTX.Instructions.Enclosure in
example : let s := sin 2; let c := cos 2; let t := cosCycles (1/6); let h := cosCycles (1/8)
    let p := cos (355/113); let q := cos (355/226)
    decide (s.1 * s.1 + c.2 * c.2 ≤ 1 ∧ 1 ≤ s.2 * s.2 + c.1 * c.1 ∧ c.2 < 0 ∧
      t.1 ≤ 1/2 ∧ 1/2 ≤ t.2 ∧ h.1 * h.1 ≤ 1/2 ∧ 1/2 ≤ h.2 * h.2 ∧
      p.1 < -1 + pow2 (-40) ∧ -1 ≤ p.2 ∧ q.2 < 0 ∧ -2 * pow2 (-23) ≤ q.1 ∧
      cos (-2) = c ∧ cosCycles (-1/6) = t) = true := by
  decide +kernel

/-! ### The oracle chooses the result

```
0  mov.f32 %a, 0f3e000000          // 0.125
1  cos.approx.f32 %d, %a           // asks the oracle
2  cos.approx.2pi.ftz.f32 %e, %a   // asks it again: cos (π/4)
```

The step takes the answer as it comes. That an answer which is not allowed is no behaviour
is the law `Cos.not_behaves_exec`. -/

def kernelCos : List Stmt :=
  [reg f32 "%a", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3e000000)],
   ins "cos" ["approx", "f32"] [r "%d", r "%a"],
   ins "cos" ["approx", "2pi", "ftz", "f32"] [r "%e", r "%a"], ret]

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
  ((link PTX.Instructions.decoder (modOf [kernel kernelCos])).toOption.bind fun m =>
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
-- `cos 0.125 = 0.99219767`, nearest `0x3f7e00ab`: it and a number some units away are answers.
example : withOracle [0x3f7e00ab] 1 = some (.inr (some 0x3f7e00ab, none, [])) := by decide +kernel
example : withOracle [0x3f7e00a3] 1 = some (.inr (some 0x3f7e00a3, none, [])) := by decide +kernel
-- Each form asks once; the answer that is left stays.
example : withOracle [0x3f7e00ab, 0x3f3504f3, 5] 2
    = some (.inr (some 0x3f7e00ab, some 0x3f3504f3, [5])) := by decide +kernel

end PTX.Tests.Instructions.Cos
