module

meta import PTXLean.Core
meta import PTXLean.Instructions
meta import Tests.Core.FloatVectors
meta import Tests.Instructions.AddVectors

/-!
# `add` with `.ftz` and `.sat` against the GPU

Every result in `Tests/Instructions/AddVectors.lean` was computed by an RTX 5090, with the
operands loaded from memory. Here `AddFloat.valueOf` is run on the same operands and must
give the same bits; a result that is a NaN only has to be some NaN.

Most of the records have their sum near the smallest normal number, with subnormal
operands among them, or near 0 and 1. That is where `.ftz` and `.sat` show: inputs
flushed, the exact sum, the result flushed or rounded, then clamped
(`PTXLean/Instructions/Floats.lean`).

The check is run by the evaluator (`#guard`), not proved in the kernel, as in
`Tests/Core/FloatGpu.lean`.
-/

namespace PTX.Tests.AddGpu

open PTX PTX.Instructions PTX.Tests.FloatVectors PTX.Tests.AddVectors

meta section

/-- Word `j` of record `i` of a chunk. -/
def word (t : Table) (chunk i j : Nat) : Nat :=
  chunk / 2 ^ ((i * t.words + j) * t.wordBits) % 2 ^ t.wordBits

/-- `p` holds for every record of the table. -/
def holds (t : Table) (p : (Nat → Nat) → Bool) : Bool :=
  t.chunks.zipIdx.all fun (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).all fun i => p (word t chunk i)

/-- The value `v` of the model is what the encoding `got` from the GPU stands for. -/
def agrees (f : FloatFormat) (v : FVal) (got : Nat) : Bool :=
  match f.encode? v with
  | some c => c == got
  | none   => v.isNaN && f.isNaNCode got

/-- `add.rnd.ftz.f32` under the four rounding modes, `add.rn.sat.f32`,
`add.rn.ftz.sat.f32` and `add.rz.sat.f32`. -/
def record (w : Nat → Nat) : Bool :=
  let f := FloatFormat.binary32
  let a := f.decodeNat (w 0)
  let b := f.decodeNat (w 1)
  ([RoundingMode.rn, .rz, .rm, .rp].zipIdx.all fun (m, k) =>
    agrees f (AddFloat.valueOf f m true false a b) (w (2 + k))) &&
  agrees f (AddFloat.valueOf f .rn false true a b) (w 6) &&
  agrees f (AddFloat.valueOf f .rn true true a b) (w 7) &&
  agrees f (AddFloat.valueOf f .rz false true a b) (w 8)

#guard holds add_f32 record

end

end PTX.Tests.AddGpu
