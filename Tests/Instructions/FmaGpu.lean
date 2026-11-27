module

meta import PTXLean.Core
meta import PTXLean.Instructions
meta import Tests.Core.FloatVectors
meta import Tests.Instructions.FmaVectors

/-!
# `fma` with `.ftz` and `.sat` against the GPU

Every result in `Tests/Instructions/FmaVectors.lean` was computed by an RTX 5090, with the
operands loaded from memory. Here `Fma.valueOf` is run on the same operands and must give
the same bits; a result that is a NaN only has to be some NaN.

Most of the records have their exact result near the smallest normal number. That is
where the rule for `.ftz` shows: a result is flushed if it is below the smallest normal
number after rounding without a lower bound on the exponent
(`PTXLean/Instructions/Floats.lean`). A rule that flushes by the exact value fails on
some of these records.

The check is run by the evaluator (`#guard`), not proved in the kernel, as in
`Tests/Core/FloatGpu.lean`.
-/

namespace PTX.Tests.FmaGpu

open PTX PTX.Instructions PTX.Tests.FloatVectors PTX.Tests.FmaVectors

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

/-- `fma.rnd.ftz.f32` under the four rounding modes, `fma.rn.sat.f32` and
`fma.rn.ftz.sat.f32`. -/
def record (w : Nat → Nat) : Bool :=
  let f := FloatFormat.binary32
  let a := f.decodeNat (w 0)
  let b := f.decodeNat (w 1)
  let c := f.decodeNat (w 2)
  ([RoundingMode.rn, .rz, .rm, .rp].zipIdx.all fun (m, k) =>
    agrees f (Fma.valueOf f m true false a b c) (w (3 + k))) &&
  agrees f (Fma.valueOf f .rn false true a b c) (w 7) &&
  agrees f (Fma.valueOf f .rn true true a b c) (w 8)

#guard holds fma_f32 record

end

end PTX.Tests.FmaGpu
