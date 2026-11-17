module

public import PTXLean.Core.Float.Value

/-!
# Rounding: definitions

`FloatFormat.round` is the one place where precision is lost: it takes an exact value and
returns the neighbouring number of the format chosen by the rounding mode. The rounded
operations (`FloatFormat.add`, `mul`, `div`, `fma`, `sub`, `sqrt`, `convert`) are the exact
operation followed by `round`.

The result of `round` is again an `FVal`. It is a number of the format, a zero, or an
infinity when the exact value is too large. Whether a format without infinity saturates or
produces NaN in that case is the instruction's business, as is the treatment of negative
values in unsigned formats and of zero in formats without zero.

`IntRounding.round` rounds a rational to an integer, for conversions to integer types.
-/

@[expose] public section

namespace PTX

/-- Rounding modes for floating-point results (spec Table 17, without `.rs`). -/
inductive RoundingMode where
  /-- to nearest, ties to even -/
  | rn
  /-- to nearest, ties away from zero -/
  | rna
  /-- toward zero -/
  | rz
  /-- toward negative infinity -/
  | rm
  /-- toward positive infinity -/
  | rp
deriving DecidableEq, Repr

namespace RoundingMode

/-- Whether a magnitude strictly between two neighbouring numbers goes to the larger one.
`neg` is the sign of the value, `odd` says whether the smaller neighbour has an odd
significand, and `half` compares the value with the midpoint of the two. -/
def up (m : RoundingMode) (neg odd : Bool) (half : Ordering) : Bool :=
  match m with
  | rn  => half == .gt || (half == .eq && odd)
  | rna => half != .lt
  | rz  => false
  | rm  => neg
  | rp  => !neg

/-- Whether a value beyond the largest finite number becomes infinity (otherwise it becomes
the largest finite number). -/
def overflowsToInf (m : RoundingMode) (neg : Bool) : Bool :=
  match m with
  | rn  => true
  | rna => true
  | rz  => false
  | rm  => neg
  | rp  => !neg

/-- The sign of an exact zero sum: negative only when rounding toward negative infinity. -/
def negZero (m : RoundingMode) : Bool := m == rm

end RoundingMode

/-- `⌊√n⌋`, computed bit by bit from the top. -/
def isqrt (n : Nat) : Nat :=
  go (Nat.log2 n / 2 + 1) 0
where
  go : Nat → Nat → Nat
    | 0,     r => r
    | b + 1, r =>
      let c := r + 2 ^ b
      go b (if c * c ≤ n then c else r)

namespace FloatFormat

/-- Round a rational number to the format. A result of zero gets the sign of `q`, or
`negZero` if `q` is itself zero.

The grid of candidates around `q` is that of the binade `q` lies in (or of the lowest
binade for tiny `q`), continued upwards without bound; a result beyond the largest finite
number is an overflow. -/
def roundRat (f : FloatFormat) (m : RoundingMode) (q : Rat) (negZero : Bool := false) : FVal :=
  if q = 0 then .zero negZero else
  let neg := decide (q < 0)
  let a := q.abs
  let e := max (ilog2 a) f.emin
  let ulp := pow2 (e - (f.manBits : Int))
  let t := a / ulp
  let k := t.floor.toNat
  let frac := t - (k : Rat)
  let half : Ordering := if frac < 1 / 2 then .lt else if frac = 1 / 2 then .eq else .gt
  let k' := if frac = 0 then k else if m.up neg (k % 2 == 1) half then k + 1 else k
  let r := (k' : Rat) * ulp
  if f.maxFinite < r then
    if m.overflowsToInf neg then .inf neg else .finite (if neg then -f.maxFinite else f.maxFinite)
  else if r = 0 then .zero neg
  else .finite (if neg then -r else r)

/-- Round an exact value to the format. Zeros, infinities and NaN are unchanged. -/
def round (f : FloatFormat) (m : RoundingMode) : FVal → FVal
  | .finite q => f.roundRat m q
  | v         => v

/-! ## Rounded operations -/

def add (f : FloatFormat) (m : RoundingMode) (x y : FVal) : FVal :=
  f.round m (x.add y m.negZero)

def sub (f : FloatFormat) (m : RoundingMode) (x y : FVal) : FVal :=
  f.round m (x.sub y m.negZero)

def mul (f : FloatFormat) (m : RoundingMode) (x y : FVal) : FVal :=
  f.round m (x.mul y)

def div (f : FloatFormat) (m : RoundingMode) (x y : FVal) : FVal :=
  f.round m (x.div y)

/-- Fused multiply-add: `x * y + z` with a single rounding. -/
def fma (f : FloatFormat) (m : RoundingMode) (x y z : FVal) : FVal :=
  f.round m (x.fma y z m.negZero)

/-- Conversion from another format, or from an integer given as an exact value. -/
def convert (f : FloatFormat) (m : RoundingMode) (x : FVal) : FVal := f.round m x

/-- A rational that rounds, in every mode, to the same number of the format as `√q` does,
for `q > 0`. It is `√q` itself when that is rational with few enough digits; otherwise it
is the midpoint of an interval around `√q` narrow enough to contain no number of the
format and no midpoint between two of them. -/
def sqrtStandIn (f : FloatFormat) (q : Rat) : Rat :=
  let er : Int := ilog2 q / 2
  let k : Int := (f.manBits : Int) + 3 - er
  let scaled := q * pow2 (2 * k)
  let s := isqrt scaled.floor.toNat
  if ((s * s : Nat) : Rat) = scaled then (s : Rat) * pow2 (-k)
  else ((2 * s + 1 : Nat) : Rat) * pow2 (-k - 1)

/-- Correctly rounded square root. -/
def sqrt (f : FloatFormat) (m : RoundingMode) : FVal → FVal
  | .nan       => .nan
  | .inf false => .inf false
  | .inf true  => .nan
  | .zero n    => .zero n
  | .finite q  => if q < 0 then .nan else f.roundRat m (f.sqrtStandIn q)

end FloatFormat

/-- Rounding modes for conversion to an integer (spec Table 18). -/
inductive IntRounding where
  /-- to the nearest integer, ties to even -/
  | rni
  /-- toward zero -/
  | rzi
  /-- toward negative infinity -/
  | rmi
  /-- toward positive infinity -/
  | rpi
deriving DecidableEq, Repr

/-- Round a rational to an integer. -/
def IntRounding.round (m : IntRounding) (q : Rat) : Int :=
  match m with
  | rzi => if q < 0 then q.ceil else q.floor
  | rmi => q.floor
  | rpi => q.ceil
  | rni =>
    let fl := q.floor
    let frac := q - (fl : Rat)
    if frac < 1 / 2 then fl
    else if 1 / 2 < frac then fl + 1
    else if fl % 2 = 0 then fl else fl + 1

end PTX
