module

meta import PTXLean.Core
meta import PTXLean.Instructions
meta import Tests.Core.FloatVectors
meta import Tests.Instructions.AddMixedVectors

/-!
# Mixed-precision `add` against the GPU

Every result in `Tests/Instructions/AddMixedVectors.lean` was computed by an RTX 5090,
with the operands loaded from memory. Here `AddMixed.valueOf` is run on the same operands
and must give the same bits; a result that is a NaN only has to be some NaN.

The 16 bits of the first operand are read as `.f16` and as `.bf16`. Among the records are
those with the 16-bit operand far below the other, where some or all of its bits are
rounded away, those where the two nearly cancel, and those around 0 and 1, where `.sat`
clamps.

The check is run by the evaluator (`#guard`), not proved in the kernel, as in
`Tests/Core/FloatGpu.lean`.
-/

namespace PTX.Tests.AddMixedGpu

open PTX PTX.Instructions PTX.Tests.FloatVectors PTX.Tests.AddMixedVectors

meta section

/-- Word `j` of record `i` of a chunk. -/
def word (t : Table) (chunk i j : Nat) : Nat :=
  chunk / 2 ^ ((i * t.words + j) * t.wordBits) % 2 ^ t.wordBits

/-- `p` holds for every record of the table. -/
def holds (t : Table) (p : (Nat → Nat) → Bool) : Bool :=
  t.chunks.zipIdx.all fun (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).all fun i => p (word t chunk i)

/-- The value `v` of the model is what the single-precision encoding `got` from the GPU
stands for. -/
def agrees (v : FVal) (got : Nat) : Bool :=
  match FloatFormat.binary32.encode? v with
  | some c => c == got
  | none   => v.isNaN && FloatFormat.binary32.isNaNCode got

/-- The format of `.bf16`: 8 bits of exponent and 7 of fraction. -/
def brain : FloatFormat := { expBits := 8, manBits := 7 }

/-- `add.rnd.f32.f16` under the four rounding modes, `add.rn.sat.f32.f16`,
`add.rz.sat.f32.f16`, `add.rnd.f32.bf16` under the four rounding modes, and
`add.rn.sat.f32.bf16`. -/
def record (w : Nat → Nat) : Bool :=
  let h := FloatFormat.binary16.decodeNat (w 0 % 2 ^ 16)
  let b := brain.decodeNat (w 0 % 2 ^ 16)
  let c := FloatFormat.binary32.decodeNat (w 1)
  let modes := [RoundingMode.rn, .rz, .rm, .rp]
  (modes.zipIdx.all fun (m, k) => agrees (AddMixed.valueOf m false h c) (w (2 + k))) &&
  agrees (AddMixed.valueOf .rn true h c) (w 6) &&
  agrees (AddMixed.valueOf .rz true h c) (w 7) &&
  (modes.zipIdx.all fun (m, k) => agrees (AddMixed.valueOf m false b c) (w (8 + k))) &&
  agrees (AddMixed.valueOf .rn true b c) (w 12)

#guard formatOf .bf16 == some brain
#guard holds add_mixed record

end

end PTX.Tests.AddMixedGpu
