module

meta import PTXLean.Core
meta import Tests.Core.FloatVectors

/-!
# `PTXLean.Core.Float` against the GPU

Every result in `Tests/Core/FloatVectors.lean` was computed by an RTX 5090. Here the Lean
definitions are run on the same inputs and must give the same bits. A result that is a NaN
only has to be some NaN, since which one is unspecified.

These checks are run by the evaluator (`#guard`), not proved in the kernel: there are about
130,000 results and kernel evaluation takes milliseconds for each.

Each check says, in a line or two, what the PTX instruction is taken to mean in terms of
`Float`. Three conventions belong to the instructions and are stated here, not in the core:

* `satfinite`: a result beyond the largest finite number becomes that number, with its sign;
* a conversion to `.ue8m0` of a value below the smallest number gives the smallest number;
* a packed result is checked in its low element.
-/

namespace PTX.Tests.FloatGpu

open PTX PTX.Tests.FloatVectors

meta section

def fmt (k : FloatKind) : FloatFormat := (k.format?).getD FloatFormat.binary32
def b32 : FloatFormat := .binary32
def b64 : FloatFormat := .binary64
def modes : List RoundingMode := [.rn, .rz, .rm, .rp]

/-- Word `j` of record `i` of a chunk. -/
def word (t : Table) (chunk i j : Nat) : Nat :=
  chunk / 2 ^ ((i * t.words + j) * t.wordBits) % 2 ^ t.wordBits

/-- `p` holds for every record of the table; `p` is given the record as a function from
word index to word. -/
def holds (t : Table) (p : (Nat → Nat) → Bool) : Bool :=
  t.chunks.zipIdx.all fun (chunk, ci) =>
    (List.range (min chunkRecords (t.count - ci * chunkRecords))).all fun i => p (word t chunk i)

/-- The value `v` computed by the model is what the encoding `got` from the GPU stands for. -/
def agrees (f : FloatFormat) (v : FVal) (got : Nat) : Bool :=
  match f.encode? v with
  | some c => c == got
  | none   => v.isNaN && f.isNaNCode got

/-- `add`, `sub`, `mul`, `div`, `fma` and `sqrt` under the four rounding modes. -/
def arith (f : FloatFormat) (w : Nat → Nat) : Bool :=
  let a := f.decodeNat (w 0)
  let b := f.decodeNat (w 1)
  let c := f.decodeNat (w 2)
  modes.zipIdx.all fun (m, k) =>
    agrees f (f.add m a b) (w (3 + k)) && agrees f (f.sub m a b) (w (7 + k)) &&
    agrees f (f.mul m a b) (w (11 + k)) && agrees f (f.div m a b) (w (15 + k)) &&
    agrees f (f.fma m a b c) (w (19 + k)) && agrees f (f.sqrt m a) (w (23 + k))

/-- `add`, `sub`, `mul` and `fma` under round-to-nearest (the 16-bit formats have no other). -/
def arithHalf (f : FloatFormat) (w : Nat → Nat) : Bool :=
  let a := f.decodeNat (w 0)
  let b := f.decodeNat (w 1)
  let c := f.decodeNat (w 2)
  agrees f (f.add .rn a b) (w 3) && agrees f (f.sub .rn a b) (w 4) &&
  agrees f (f.mul .rn a b) (w 5) && agrees f (f.fma .rn a b c) (w 6)

/-- `cvt` from one floating-point format to another. -/
def cvt (dst src : FloatFormat) (ms : List RoundingMode) (w : Nat → Nat) : Bool :=
  ms.zipIdx.all fun (m, k) => agrees dst (dst.convert m (src.decodeNat (w 0))) (w (1 + k))

/-- The low `bits` bits of `n` as a signed integer. -/
def signedOf (bits n : Nat) : Int :=
  let u := n % 2 ^ bits
  if u < 2 ^ (bits - 1) then (u : Int) else (u : Int) - (2 ^ bits : Nat)

/-- `cvt` from `s32`, `u32`, `s64`, `u64` to `f32` and `f64`. -/
def fromInt (w : Nat → Nat) : Bool :=
  let a := w 0
  let sources : List Int := [signedOf 32 a, (a % 2 ^ 32 : Nat), signedOf 64 a, (a : Nat)]
  [b32, b64].zipIdx.all fun (f, d) => sources.zipIdx.all fun (n, s) => modes.zipIdx.all fun (m, k) =>
    agrees f (f.convert m (FVal.ofRat (n : Rat))) (w (1 + 16 * d + 4 * s + k) % 2 ^ f.width)

/-- `cvt` from `f32` to `s32` for values in range: round, then take two's complement. -/
def toInt (w : Nat → Nat) : Bool :=
  match (b32.decodeNat (w 0)).toRat? with
  | none   => false
  | some q =>
    [IntRounding.rni, .rzi, .rmi, .rpi].zipIdx.all fun (m, k) =>
      m.round q % ((2 ^ 32 : Nat) : Int) == (w (1 + k) : Int)

/-- `cvt` from a small format to `bf16`, which holds all its values exactly. -/
def decodeTo (f : FloatFormat) (w : Nat → Nat) : Bool :=
  agrees (fmt .bf16) (f.decodeNat (w 0)) (w 1)

/-- The `.satfinite` modifier. -/
def satfinite (f : FloatFormat) (v : FVal) : FVal :=
  match v with
  | .inf n    => .finite (if n then -f.maxFinite else f.maxFinite)
  | .finite q =>
    if f.maxFinite < q.abs then .finite (if q < 0 then -f.maxFinite else f.maxFinite) else v
  | v         => v

/-- `cvt.satfinite` from `f32` to a small format; the result is the low element. -/
def encodeFrom (f : FloatFormat) (ms : List RoundingMode) (w : Nat → Nat) : Bool :=
  ms.zipIdx.all fun (m, k) =>
    f.encode? (satfinite f (f.convert m (b32.decodeNat (w 0))))
      == some (w (1 + k) % 2 ^ (if f.width ≤ 4 then 4 else 8))

/-- As `encodeFrom`, for `.ue8m0`: there is no zero, and anything below the smallest number
becomes the smallest number. -/
def encodeUe8m0 (ms : List RoundingMode) (w : Nat → Nat) : Bool :=
  let f := fmt .ue8m0
  ms.zipIdx.all fun (m, k) =>
    let r := satfinite f (f.convert m (b32.decodeNat (w 0)))
    let r := match r with
      | .zero _   => FVal.finite f.minPositive
      | .finite q => if q < f.minPositive then .finite f.minPositive else r
      | r         => r
    f.encode? r == some (w (1 + k) % 256)

end

/-! ## Arithmetic -/

#guard holds arith_f32 (arith b32)
#guard holds arith_f64 (arith b64)
#guard holds arith_f16 (arithHalf (fmt .f16))
#guard holds arith_bf16 (arithHalf (fmt .bf16))

/-! ## Conversions -/

#guard holds cvt_f32_f64 (cvt b32 b64 modes)
#guard holds cvt_f16_f32 (cvt (fmt .f16) b32 modes)
#guard holds cvt_bf16_f32 (cvt (fmt .bf16) b32 [.rn, .rz])
#guard holds cvt_float_int fromInt
#guard holds cvt_s32_f32 toInt

/-! ## The small formats: every encoding decoded, and a sweep of values encoded -/

#guard holds decode_e4m3 (decodeTo (fmt .e4m3))
#guard holds decode_e5m2 (decodeTo (fmt .e5m2))
#guard holds decode_e2m3 (decodeTo (fmt .e2m3))
#guard holds decode_e3m2 (decodeTo (fmt .e3m2))
#guard holds decode_e2m1 (decodeTo (fmt .e2m1))
#guard holds decode_ue8m0 (decodeTo (fmt .ue8m0))
#guard holds decode_s2f6 fun w => agrees (fmt .bf16) (FVal.ofRat (s2f6Value (BitVec.ofNat 8 (w 0)))) (w 1)

#guard holds encode_e4m3 (encodeFrom (fmt .e4m3) [.rn])
#guard holds encode_e5m2 (encodeFrom (fmt .e5m2) [.rn])
#guard holds encode_e2m3 (encodeFrom (fmt .e2m3) [.rn])
#guard holds encode_e3m2 (encodeFrom (fmt .e3m2) [.rn])
#guard holds encode_e2m1 (encodeFrom (fmt .e2m1) [.rn])
#guard holds encode_ue8m0 (encodeUe8m0 [.rz, .rp])

/-! ## The checks can fail

A model with the wrong rounding mode, or without the single rounding of `fma`, is rejected. -/

#guard !holds arith_f32 fun w =>
  agrees b32 (b32.add .rz (b32.decodeNat (w 0)) (b32.decodeNat (w 1))) (w 3)
#guard !holds arith_f32 fun w =>
  let a := b32.decodeNat (w 0)
  let b := b32.decodeNat (w 1)
  let c := b32.decodeNat (w 2)
  agrees b32 (b32.add .rn (b32.mul .rn a b) c) (w 19)
#guard !holds cvt_f16_f32 (cvt (fmt .f16) b32 [.rn, .rz, .rp, .rm])
#guard !holds encode_e4m3 (encodeFrom (fmt .e4m3) [.rz])

end PTX.Tests.FloatGpu
