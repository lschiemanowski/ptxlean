module

meta import PTXLean.Core
meta import PTXLean.Instructions
meta import Tests.Core.FloatVectors
meta import Tests.Instructions.NegHalfTable

/-!
# Half-precision `neg` against the GPU, on every operand

Every result in `Tests/Instructions/NegHalfTable.lean` was computed by an RTX 5090, with the
module assembled by `ptxas -O0`. Here `NegHalf.values` is run on the same operands and must
give the same bits in every element; an element that is a NaN only has to be some NaN.

`neg_half` has every operand of 16 bits for `neg.f16`, `neg.ftz.f16` and `neg.bf16`;
`neg_half_x2` has, for `neg.f16x2`, `neg.ftz.f16x2` and `neg.bf16x2`, every value of 16 bits
in each element with the other element fixed, and a grid of 24 values in each element
against the same 24 in the other.

A second check records an observation about the device that the model does not use: an
element that is a NaN is always `0x7fff` there, in both formats.

The check is run by the evaluator (`#guard`), not proved in the kernel, as in
`Tests/Core/FloatGpu.lean`: the kernel takes milliseconds for one element, and the tables
have 788,736. The kernel checks the rows of `Tests/Instructions/NegHalfVectors.lean`.
-/

namespace PTX.Tests.NegHalfGpu

open PTX PTX.Instructions PTX.Tests.FloatVectors PTX.Tests.NegHalfTable

meta section

/-- Word `j` of record `i` of a chunk. -/
def word (t : Table) (chunk i j : Nat) : Nat :=
  chunk / 2 ^ ((i * t.words + j) * t.wordBits) % 2 ^ t.wordBits

/-- `p` holds for every record of the table. -/
def holds (t : Table) (p : (Nat → Nat) → Bool) : Bool :=
  t.chunks.zipIdx.all fun (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).all fun i => p (word t chunk i)

/-- The number of records `p` holds for. -/
def count (t : Table) (p : (Nat → Nat) → Bool) : Nat :=
  t.chunks.zipIdx.foldl (init := 0) fun acc (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).foldl (init := acc)
      fun acc i => if p (word t chunk i) then acc + 1 else acc

/-- Every element from the GPU is what the value of the model stands for. `strict` asks in
addition that a NaN is `0x7fff`. -/
def agrees (strict : Bool) (t : DataType) (ftz : Bool) (a got : Nat) : Bool :=
  match formatOf t with
  | none     => false
  | some fmt =>
    let vs := NegHalf.values ⟨ftz, t, .bucket, .bucket⟩ (BitVec.ofNat _ a)
    vs.length == t.count && got < 2 ^ (16 * t.count) &&
      vs.zipIdx.all fun (v, i) =>
        let c := got / 2 ^ (16 * i) % 2 ^ 16
        match fmt.encode? v with
        | some e => e == c
        | none   => v.isNaN && fmt.isNaNCode c && (!strict || c == 0x7fff)

def scalar (strict : Bool) (w : Nat → Nat) : Bool :=
  agrees strict .f16 false (w 0) (w 1) && agrees strict .f16 true (w 0) (w 2) &&
    agrees strict .bf16 false (w 0) (w 3)

def pair (strict : Bool) (w : Nat → Nat) : Bool :=
  agrees strict .f16x2 false (w 0) (w 1) && agrees strict .f16x2 true (w 0) (w 2) &&
    agrees strict .bf16x2 false (w 0) (w 3)

-- The tables have what they say: every operand of 16 bits once, in order; the packed
-- operands as `scripts/probes/neg-half.py` (`table_operands`) makes them.
#guard neg_half.count == 65536 && neg_half_x2.count == 131648
#guard (List.range 1024).all fun c =>
  (List.range 64).all fun i => word neg_half (neg_half.chunks.getD c 0) i 0 == 64 * c + i
#guard (List.range 2048).all fun c =>
  (List.range 64).all fun i =>
    let n := 64 * c + i
    word neg_half_x2 (neg_half_x2.chunks.getD c 0) i 0 ==
      if n < 65536 then n + 0x7fc1 * 65536 else (n - 65536) * 65536 + 1

-- The model has the bits of the device in every element that is not a NaN, and a NaN
-- where the device has one.
#guard holds neg_half (scalar false)
#guard holds neg_half_x2 (pair false)

-- Observed, and not part of the model: a NaN of the device is `0x7fff`.
#guard holds neg_half (scalar true)
#guard holds neg_half_x2 (pair true)

-- Records in which one element of a packed result is a NaN and the other is not, for
-- `neg.f16x2`: the case one answer of the oracle is for.
#guard count neg_half_x2 (fun w =>
  let nan (c : Nat) : Bool := FloatFormat.binary16.isNaNCode c
  nan (w 1 % 2 ^ 16) != nan (w 1 / 2 ^ 16)) > 60000

end

end PTX.Tests.NegHalfGpu
