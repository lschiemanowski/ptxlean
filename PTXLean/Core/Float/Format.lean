module

/-!
# Floating-point formats: definitions

A `FloatFormat` describes a binary floating-point encoding: a sign bit (optional), a biased
exponent field and a mantissa field, in that order from the most significant bit. The
description is generic; it covers the IEEE 754 formats and the small formats used for
quantized inference, which differ in what the largest exponent means and in whether
subnormal numbers exist.

Nothing here mentions PTX. `PTXLean.Core.Types` says which format each PTX type uses.
-/

@[expose] public section

namespace PTX

/-- `2 ^ e` as a rational number, for any integer `e`. Written with powers of natural
numbers so that it evaluates quickly for large exponents. -/
def pow2 (e : Int) : Rat :=
  if 0 ≤ e then ((2 ^ e.toNat : Nat) : Rat) else mkRat 1 (2 ^ (-e).toNat)

/-- `⌊log₂ q⌋` for a positive rational `q`. -/
def ilog2 (q : Rat) : Int :=
  let e : Int := (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int)
  if pow2 e ≤ q then e else e - 1

/-- What the largest exponent of a format encodes. -/
inductive FloatSpecials where
  /-- As in IEEE 754: infinity when the mantissa is zero, NaN otherwise. -/
  | ieee
  /-- Only the encoding with all exponent and mantissa bits set is a NaN; there is no
  infinity, and the other encodings with the largest exponent are ordinary numbers. -/
  | nanOnly
  /-- Every encoding is a number. -/
  | none
deriving DecidableEq, Repr

/-- A binary floating-point format. -/
structure FloatFormat where
  /-- Width of the exponent field. -/
  expBits    : Nat
  /-- Width of the mantissa field. -/
  manBits    : Nat
  /-- Whether there is a sign bit. -/
  signed     : Bool := true
  specials   : FloatSpecials := .ieee
  /-- Whether exponent field 0 holds zero and the subnormal numbers. If not, it is an
  ordinary exponent and the format has no zero. -/
  subnormals : Bool := true
deriving DecidableEq, Repr

namespace FloatFormat

/-- Number of bits of an encoding. -/
def width (f : FloatFormat) : Nat := (if f.signed then 1 else 0) + f.expBits + f.manBits

def bias (f : FloatFormat) : Nat := 2 ^ (f.expBits - 1) - 1

/-- The exponent of the lowest binade: of the subnormal numbers if there are any, of the
smallest normal numbers otherwise. -/
def emin (f : FloatFormat) : Int := (if f.subnormals then 1 else 0) - (f.bias : Int)

/-- The significand, as an integer, of the number with exponent field `E` and mantissa
field `M`. -/
def fieldSig (f : FloatFormat) (E M : Nat) : Nat :=
  if E = 0 ∧ f.subnormals then M else 2 ^ f.manBits + M

/-- The exponent of the number with exponent field `E`. -/
def fieldExp (f : FloatFormat) (E : Nat) : Int :=
  (if E = 0 ∧ f.subnormals then (1 : Int) else (E : Int)) - (f.bias : Int)

/-- The magnitude of the number with exponent field `E` and mantissa field `M`:
`significand * 2 ^ (exponent - manBits)`. -/
def fieldValue (f : FloatFormat) (E M : Nat) : Rat :=
  (f.fieldSig E M : Rat) * pow2 (f.fieldExp E - (f.manBits : Int))

/-- Exponent and mantissa fields of the largest finite number. -/
def topFinite (f : FloatFormat) : Nat × Nat :=
  match f.specials with
  | .ieee    => (2 ^ f.expBits - 2, 2 ^ f.manBits - 1)
  | .none    => (2 ^ f.expBits - 1, 2 ^ f.manBits - 1)
  | .nanOnly =>
    if f.manBits = 0 then (2 ^ f.expBits - 2, 0) else (2 ^ f.expBits - 1, 2 ^ f.manBits - 2)

/-- The largest finite number of the format. -/
def maxFinite (f : FloatFormat) : Rat := f.fieldValue f.topFinite.1 f.topFinite.2

/-- The smallest positive number of the format. -/
def minPositive (f : FloatFormat) : Rat :=
  if f.subnormals ∧ 0 < f.manBits then f.fieldValue 0 1
  else if f.subnormals then f.fieldValue 1 0
  else f.fieldValue 0 0

/-- The encoding with the given sign, exponent field and mantissa field, as a number. -/
def assemble (f : FloatFormat) (neg : Bool) (E M : Nat) : Nat :=
  (if neg then 2 ^ (f.expBits + f.manBits) else 0) + E * 2 ^ f.manBits + M

/-! ## The IEEE 754 interchange formats -/

def binary16 : FloatFormat := { expBits := 5, manBits := 10 }
def binary32 : FloatFormat := { expBits := 8, manBits := 23 }
def binary64 : FloatFormat := { expBits := 11, manBits := 52 }

end FloatFormat

end PTX
