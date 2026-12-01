module

public import PTXLean.Core.Float.Format

/-!
# Floating-point values and exact operations: definitions

An `FVal` is what a floating-point encoding stands for: a rational number, a signed zero, a
signed infinity or "not a number". It does not belong to any format.

The operations here are exact. They return the mathematical result of an operation as an
`FVal`, following IEEE 754 for zeros, infinities and invalid operations, and they never
round. Rounding to a format is a separate step (`PTXLean.Core.Float.Round`), so every
floating-point operation is "compute exactly, then round once".

A NaN carries no payload here. Instructions that preserve or choose payloads work on the
encodings.
-/

@[expose] public section

namespace PTX

/-- The meaning of a floating-point encoding. -/
inductive FVal where
  | nan
  | inf (neg : Bool)
  | zero (neg : Bool)
  /-- A rational number other than zero. `finite 0` is not used; see `FVal.ofRat`. -/
  | finite (q : Rat)
deriving DecidableEq, Repr

namespace FVal

/-- The value `q`; a zero gets the sign `negZero`. -/
def ofRat (q : Rat) (negZero : Bool := false) : FVal :=
  if q = 0 then zero negZero else finite q

/-- The number a value stands for, if it is one. Both zeros are 0. -/
def toRat? : FVal → Option Rat
  | zero _   => some 0
  | finite q => some q
  | _        => none

def isNaN : FVal → Bool
  | nan => true
  | _   => false

/-- The sign: true for negative numbers, negative zero and negative infinity. -/
def isNeg : FVal → Bool
  | nan      => false
  | inf n    => n
  | zero n   => n
  | finite q => decide (q < 0)

def neg : FVal → FVal
  | nan      => nan
  | inf n    => inf (!n)
  | zero n   => zero (!n)
  | finite q => finite (-q)

def abs : FVal → FVal
  | nan      => nan
  | inf _    => inf false
  | zero _   => zero false
  | finite q => finite q.abs

/-- Exact sum. A sum that is exactly zero, of two numbers that are not both zeros of the
same sign, is `+0`, except under rounding toward negative infinity, where it is `-0`; the
caller says which with `negZero`. -/
def add (x y : FVal) (negZero : Bool := false) : FVal :=
  match x, y with
  | nan, _ => nan
  | _, nan => nan
  | inf a, inf b => if a = b then inf a else nan
  | inf a, _ => inf a
  | _, inf b => inf b
  | zero a, zero b => zero (if a = b then a else negZero)
  | zero _, finite q => finite q
  | finite p, zero _ => finite p
  | finite p, finite q => ofRat (p + q) negZero

/-- Exact difference. -/
def sub (x y : FVal) (negZero : Bool := false) : FVal := add x y.neg negZero

/-- Exact product. Infinity times zero is invalid. -/
def mul (x y : FVal) : FVal :=
  match x, y with
  | nan, _ => nan
  | _, nan => nan
  | inf _, zero _ => nan
  | zero _, inf _ => nan
  | inf a, y => inf (a != y.isNeg)
  | x, inf b => inf (x.isNeg != b)
  | zero a, y => zero (a != y.isNeg)
  | x, zero b => zero (x.isNeg != b)
  | finite p, finite q => finite (p * q)

/-- Exact quotient. Zero by zero and infinity by infinity are invalid; a nonzero number by
zero is an infinity. -/
def div (x y : FVal) : FVal :=
  match x, y with
  | nan, _ => nan
  | _, nan => nan
  | inf _, inf _ => nan
  | zero _, zero _ => nan
  | inf a, y => inf (a != y.isNeg)
  | x, inf b => zero (x.isNeg != b)
  | x, zero b => inf (x.isNeg != b)
  | zero a, y => zero (a != y.isNeg)
  | finite p, finite q => finite (p / q)

/-- Exact `x * y + z`, the operation behind a fused multiply-add. -/
def fma (x y z : FVal) (negZero : Bool := false) : FVal := add (mul x y) z negZero

/-- Position on the extended number line, for comparisons. NaN has none; the two zeros
have the same. -/
def key : FVal → Option (Int × Rat)
  | nan       => none
  | inf true  => some (-1, 0)
  | inf false => some (1, 0)
  | zero _    => some (0, 0)
  | finite q  => some (0, q)

/-- `x < y`. False if either is NaN. -/
def lt (x y : FVal) : Bool :=
  match x.key, y.key with
  | some (a, p), some (b, q) => decide (a < b) || (a == b && decide (p < q))
  | _, _ => false

/-- `x = y` as numbers: `+0` equals `-0`, and NaN equals nothing. -/
def eq (x y : FVal) : Bool :=
  match x.key, y.key with
  | some k, some l => k == l
  | _, _ => false

/-- `x ≤ y`. False if either is NaN. -/
def le (x y : FVal) : Bool := lt x y || eq x y

end FVal

/-- Exact values a register component can hold besides its bits: what an instruction left
there for a later one that may use them in place of the rounded bits. A multiplication
without a rounding modifier leaves its exact product, which an addition without one may
use (multiply-add fusion; `docs/design.md`, 8.6).

There is one value for each element of the component, as the instruction that left them
took it apart, element 0 first: one for a scalar type, two for a packed type of two
elements, whose multiplication leaves a product in each. `tag` says which instructions may
use the values; it is for the instruction set to give it a meaning, and that meaning has
to tell apart the types whose elements the values are. -/
structure Exact where
  values : List FVal
  tag    : Nat
deriving DecidableEq, Repr

/-- The exact value for element `i`, if there is one. -/
def Exact.lane? (e : Exact) (i : Nat) : Option FVal := e.values[i]?

@[simp] theorem Exact.lane?_mk (vs : List FVal) (tag i : Nat) :
    (Exact.mk vs tag).lane? i = vs[i]? := rfl

end PTX
