module

public import PTXLean.Core.Float.Value

/-!
# Encoding and decoding: definitions

`FloatFormat.decode` gives the value an encoding stands for. `FloatFormat.encode?` goes
back, and fails for a value the format cannot hold: NaN (the format may have many NaN
encodings, or none; the caller chooses), an infinity or zero the format lacks, a negative
number in an unsigned format, or a rational that is not one of the format's numbers.

Encodings are handled as natural numbers below `2 ^ f.width`, with `BitVec` wrappers of any
width: bits above the format's width are ignored when decoding.
-/

@[expose] public section

namespace PTX

namespace FloatFormat

/-- The value with the given sign, exponent field and mantissa field. -/
def decodeFields (f : FloatFormat) (neg : Bool) (E M : Nat) : FVal :=
  let number : FVal :=
    if f.fieldSig E M = 0 then .zero neg
    else .finite (if neg then -f.fieldValue E M else f.fieldValue E M)
  let top : Bool := E == 2 ^ f.expBits - 1
  match f.specials with
  | .ieee    => if top then (if M = 0 then .inf neg else .nan) else number
  | .nanOnly => if top && M == 2 ^ f.manBits - 1 then .nan else number
  | .none    => number

/-- The mantissa field of an encoding. -/
def manField (f : FloatFormat) (c : Nat) : Nat := c % 2 ^ f.manBits

/-- The exponent field of an encoding. -/
def expField (f : FloatFormat) (c : Nat) : Nat := c / 2 ^ f.manBits % 2 ^ f.expBits

/-- The sign bit of an encoding; false for an unsigned format. -/
def signField (f : FloatFormat) (c : Nat) : Bool :=
  f.signed && c.testBit (f.expBits + f.manBits)

/-- The value of the encoding `c`. Bits of `c` above the format's width are ignored. -/
def decodeNat (f : FloatFormat) (c : Nat) : FVal :=
  f.decodeFields (f.signField c) (f.expField c) (f.manField c)

/-- The value of an encoding held in a bit vector. -/
def decode (f : FloatFormat) {n : Nat} (x : BitVec n) : FVal := f.decodeNat x.toNat

/-- The encoding of a value, if the format has one and it is unique; none for a NaN in
any format, also in one that has a single NaN (`.ue8m0`: `0xff`). The caller supplies the
bits of a NaN. -/
def encode? (f : FloatFormat) : FVal → Option Nat
  | .nan => none
  | .inf neg =>
    if f.specials = .ieee ∧ (neg = true → f.signed = true) then
      some (f.assemble neg (2 ^ f.expBits - 1) 0)
    else none
  | .zero neg =>
    if f.subnormals = true ∧ (neg = true → f.signed = true) then some (f.assemble neg 0 0)
    else none
  | .finite q =>
    let neg := decide (q < 0)
    let a := q.abs
    if q = 0 ∨ (neg = true ∧ f.signed = false) ∨ f.maxFinite < a then none else
    let e := max (ilog2 a) f.emin
    let t := a / pow2 (e - (f.manBits : Int))
    if t.den ≠ 1 then none else
    let s := t.num.toNat
    if s < 2 ^ f.manBits then
      if f.subnormals then some (f.assemble neg 0 s) else none
    else some (f.assemble neg (e + (f.bias : Int)).toNat (s - 2 ^ f.manBits))

/-- The encoding of a value as a bit vector, or `fallback` if the format has none. -/
def encode (f : FloatFormat) {n : Nat} (v : FVal) (fallback : BitVec n) : BitVec n :=
  match f.encode? v with
  | some c => BitVec.ofNat n c
  | none   => fallback

/-- The encoding `c` is a NaN. -/
def isNaNCode (f : FloatFormat) (c : Nat) : Bool := (f.decodeNat c).isNaN

/-- The value is one the format can hold exactly, NaN excluded. -/
def Representable (f : FloatFormat) (v : FVal) : Prop := (f.encode? v).isSome = true

instance (f : FloatFormat) (v : FVal) : Decidable (f.Representable v) :=
  inferInstanceAs (Decidable (_ = _))

end FloatFormat

end PTX
