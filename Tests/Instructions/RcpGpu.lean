module

meta import PTXLean.Core
meta import PTXLean.Instructions
meta import Tests.Core.FloatVectors
meta import Tests.Instructions.RcpVectors

/-!
# `rcp` against the GPU

Every result in `Tests/Instructions/RcpVectors.lean` was computed by an RTX 5090, with the
operand loaded from memory.

* For the rounded forms `Rcp.valueOf` is run on the same operand and must give the same
  bits; a result that is a NaN only has to be some NaN.
* For `rcp.approx.f32`, with and without `.ftz`, the model has a set of results and not
  one: the result of the device must be in it (`Rcp.allowed`). That the set is not
  everything is checked too: the neighbours two places from the correctly rounded
  reciprocal are not in it.

`scripts/probes/rcp-exhaustive.c` tests the approximate form on every one of the 2^32
operands, with the test written a second time in C. Here the test of the model itself is
run, on the operands of the table.

The checks are run by the evaluator (`#guard`), not proved in the kernel, as in
`Tests/Core/FloatGpu.lean`.
-/

namespace PTX.Tests.RcpGpu

open PTX PTX.Instructions PTX.Tests.FloatVectors PTX.Tests.RcpVectors

meta section

/-- Word `j` of record `i` of a chunk. -/
def word (t : Table) (chunk i j : Nat) : Nat :=
  chunk / 2 ^ ((i * t.words + j) * t.wordBits) % 2 ^ t.wordBits

/-- `p` holds for every record of the table. -/
def holds (t : Table) (p : (Nat → Nat) → Bool) : Bool :=
  t.chunks.zipIdx.all fun (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).all fun i => p (word t chunk i)

/-- For how many records of the table `p` holds. -/
def count (t : Table) (p : (Nat → Nat) → Bool) : Nat :=
  (t.chunks.zipIdx.map fun (chunk, ci) =>
    ((List.range (min chunkRecords (t.count - ci * chunkRecords))).filter fun i =>
      p (word t chunk i)).length).sum

/-- The value `v` of the model is what the encoding `got` from the GPU stands for. -/
def agrees (f : FloatFormat) (v : FVal) (got : Nat) : Bool :=
  match f.encode? v with
  | some c => c == got
  | none   => v.isNaN && f.isNaNCode got

/-- The rounded forms: `rcp.rnd` under the four rounding modes from word `first` on. -/
def rounded (f : FloatFormat) (first : Nat) (w : Nat → Nat) : Bool :=
  [RoundingMode.rn, .rz, .rm, .rp].zipIdx.all fun (m, k) =>
    agrees f (Rcp.valueOf f m false (f.decodeNat (w 0))) (w (first + k))

/-- The record of single precision: the two approximate results are allowed, and the
rounded ones are the values of the model. -/
def single (w : Nat → Nat) : Bool :=
  let f := FloatFormat.binary32
  let a := f.decodeNat (w 0)
  Rcp.allowed f false a (f.decodeNat (w 1)) && Rcp.allowed f true a (f.decodeNat (w 2)) &&
  rounded f 3 w &&
  agrees f (Rcp.valueOf f .rn true a) (w 7) && agrees f (Rcp.valueOf f .rz true a) (w 8)

#guard holds rcp_f32 single
#guard holds rcp_f64 (rounded FloatFormat.binary64 1)

-- The device does not always give the correctly rounded reciprocal: the approximate
-- result differs from `rcp.rn` in some records, by one place.
#guard count rcp_f32 (fun w => w 1 != w 3) > 300
#guard holds rcp_f32 fun w => w 1 == w 3 || w 1 + 1 == w 3 || w 1 == w 3 + 1 ||
  FloatFormat.binary32.isNaNCode (w 1)

/-- A number two places from the correctly rounded reciprocal, where that is an ordinary
number well inside the format and not next to a power of two (there the places below are
half as large, and two of them are one unit). -/
def twoOff (w : Nat → Nat) (up : Bool) : Option Nat :=
  let r := w 3
  let e := r / 2 ^ 23 % 256
  let m := r % 2 ^ 23
  if 2 ≤ e && e ≤ 253 && 4 ≤ m && m + 4 < 2 ^ 23 then some (if up then r + 2 else r - 2)
  else none

-- The set is not everything: two places from the correctly rounded reciprocal is too far,
-- above and below.
#guard holds rcp_f32 fun w =>
  let f := FloatFormat.binary32
  [true, false].all fun up =>
    match twoOff w up with
    | some r => !Rcp.allowed f false (f.decodeNat (w 0)) (f.decodeNat r)
    | none   => true
#guard count rcp_f32 (fun w => (twoOff w true).isSome) > 2000

-- Neither is the test trivially true of the rounded forms: the wrong mode fails.
#guard !holds rcp_f32 fun w =>
  agrees FloatFormat.binary32 (Rcp.valueOf FloatFormat.binary32 .rz false
    (FloatFormat.binary32.decodeNat (w 0))) (w 3)

end

end PTX.Tests.RcpGpu
