module

meta import PTXLean.Core
meta import PTXLean.Instructions
meta import Tests.Core.FloatVectors
meta import Tests.Instructions.AddHalfVectors

/-!
# Half-precision `add` against the GPU

Every result in `Tests/Instructions/AddHalfVectors.lean` was computed by an RTX 5090, with
the module assembled by `ptxas -O0` and the operands loaded from memory. Here
`AddHalf.values` is run on the same operands and must give the same bits in every
element; an element that is a NaN only has to be some NaN.

A record has the two packed types with two elements each, chosen independently, and the
two scalar types on the low halves: `.f16x2` plain, with `.ftz`, with `.sat` and with
both, `.bf16x2`, and the same five for `.f16` and `.bf16`. Half of the instructions are
written with `.rn` and half without; without the optimizer the two are the same
(`AddHalf.fused_zero`).

A second check records an observation about the device that the model does not use: an
element that is a NaN is always `0x7fff` there, in both formats.

The check is run by the evaluator (`#guard`), not proved in the kernel, as in
`Tests/Core/FloatGpu.lean`.
-/

namespace PTX.Tests.AddHalfGpu

open PTX PTX.Instructions PTX.Tests.FloatVectors PTX.Tests.AddHalfVectors

meta section

/-- Word `j` of record `i` of a chunk. -/
def word (t : Table) (chunk i j : Nat) : Nat :=
  chunk / 2 ^ ((i * t.words + j) * t.wordBits) % 2 ^ t.wordBits

/-- `p` holds for every record of the table. -/
def holds (t : Table) (p : (Nat → Nat) → Bool) : Bool :=
  t.chunks.zipIdx.all fun (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).all fun i => p (word t chunk i)

/-- The form `add.rn.t` with these flags; its operands do not matter here. -/
def form (t : DataType) (ftz sat : Bool) : AddHalf.Form :=
  ⟨true, ftz, sat, t, .bucket, .bucket, .bucket⟩

/-- The values of the model for the operands `a` and `b`, beside the elements of the
value `got` from the GPU, element 0 first. -/
def beside (t : DataType) (ftz sat : Bool) (a b got : Nat) : List (FVal × Nat) :=
  let f := form t ftz sat
  (AddHalf.values f (BitVec.ofNat _ a) (BitVec.ofNat _ b)).zipIdx.map fun (v, i) =>
    (v, got / 2 ^ (16 * i) % 2 ^ 16)

/-- Every element from the GPU is what the value of the model stands for. `strict` asks
in addition that a NaN is `0x7fff`. -/
def agrees (strict : Bool) (t : DataType) (ftz sat : Bool) (a b got : Nat) : Bool :=
  match formatOf t with
  | none     => false
  | some fmt =>
    let vs := beside t ftz sat a b got
    vs.length == t.count && got < 2 ^ (16 * t.count) && vs.all fun (v, c) =>
      match fmt.encode? v with
      | some e => e == c
      | none   => v.isNaN && fmt.isNaNCode c && (!strict || c == 0x7fff)

/-- The ten results of a record. -/
def record (strict : Bool) (w : Nat → Nat) : Bool :=
  let a := w 0
  let b := w 1
  let lo (x : Nat) : Nat := x % 2 ^ 16
  agrees strict .f16x2 false false a b (w 2) && agrees strict .f16x2 true false a b (w 3) &&
  agrees strict .f16x2 false true a b (w 4) && agrees strict .f16x2 true true a b (w 5) &&
  agrees strict .bf16x2 false false a b (w 6) &&
  agrees strict .f16 false false (lo a) (lo b) (w 7) &&
  agrees strict .f16 true false (lo a) (lo b) (w 8) &&
  agrees strict .f16 false true (lo a) (lo b) (w 9) &&
  agrees strict .f16 true true (lo a) (lo b) (w 10) &&
  agrees strict .bf16 false false (lo a) (lo b) (w 11)

-- The model has the bits of the device in every element that is not a NaN, and a NaN
-- where the device has one.
#guard holds add_half (record false)

-- Observed, and not part of the model: a NaN of the device is `0x7fff`.
#guard holds add_half (record true)

/-- The records in which an element of a packed result is a NaN and the other is not: the
case one answer of the oracle is for. -/
def mixed : Nat :=
  add_half.chunks.zipIdx.foldl (init := 0) fun acc (chunk, ci) =>
    (List.range (min chunkRecords (add_half.count - ci * chunkRecords))).foldl (init := acc)
      fun acc i =>
        let got := word add_half chunk i 2
        let nan (c : Nat) : Bool := FloatFormat.binary16.isNaNCode c
        if nan (got % 2 ^ 16) != nan (got / 2 ^ 16) then acc + 1 else acc

#guard mixed > 100

end

end PTX.Tests.AddHalfGpu
