module

public import PTXLean.Core.Types.Basic

/-!
# Operands and variables: definitions

How the type of an instruction relates to the declared type of the register it is applied to.

* `VarType`: what a variable can be declared with, a fundamental type or a short vector of
  one (spec 5.4.2).
* `DataType.accepts`: the ordinary rule. Operand and instruction type must be compatible
  (5.2.1); a type that is not fundamental needs a bit-typed register of exactly its width
  (5.2.3, 5.2.5).
* `DataType.acceptsWide`: the relaxed rule of `ld`, `st` and `cvt`, which allow a register
  wider than the instruction type (9.4.1, Tables 27 and 28).
* `DataType.narrow`, `DataType.widen`: what happens to the value in that case. A source is
  chopped; a destination is sign-extended for a signed integer type and zero-extended otherwise.

These are the rules as the spec states them. Where `ptxas` was observed to differ it is
noted at the definition, and the spec is followed.
-/

@[expose] public section

namespace PTX

namespace DataType

/-- Two fundamental types are compatible (5.2.1): equal; or of the same size and both
integers; or of the same size and one of them a bit type. Predicates are compatible only
with predicates.

Read literally, the spec would also make `.f16x2` and `.f32` compatible (both floating
point, both 32 bits). They are not treated as compatible here, and `ptxas` rejects the
combination. In the other direction `ptxas` accepts an `.f16x2` register where a 32-bit
integer type is expected; the spec does not, and neither does this definition. -/
def compatible (a b : DataType) : Bool :=
  a == b ||
    (a.width == b.width && a.elem != .pred && b.elem != .pred &&
      ((a.isScalar && a.elem.isBits) || (b.isScalar && b.elem.isBits) ||
        (a.isScalar && a.elem.isInt && b.isScalar && b.elem.isInt)))

/-- An operand declared with type `o` may be used with instruction type `t`. -/
def accepts (t o : DataType) : Bool :=
  if t.isFundamental then compatible t o else o == scalar (.bits t.width)

/-- The relaxed rule for the data operands of `ld`, `st` and `cvt` (9.4.1): the operand may
be wider than the instruction type.

* A bit type accepts any operand that is at least as wide.
* An integer type accepts a bit-typed or integer operand that is at least as wide.
* A floating-point type accepts a bit-typed operand that is at least as wide, or an
  operand of exactly its own type.

Tables 27 and 28 do not list `.f16x2` as an operand type; it is treated as the 32-bit
floating-point type it is in Table 8. Instruction types outside the tables (packed and
alternate formats) keep the ordinary rule; `ptxas` agrees. -/
def acceptsWide (t o : DataType) : Bool :=
  if !(t.isScalar && t.isFundamental && o.isFundamental) || t == pred || o == pred then
    t.accepts o
  else if t.elem.isBits then
    decide (t.width ≤ o.width)
  else if t.elem.isInt then
    (o.elem.isBits || o.elem.isInt) && decide (t.width ≤ o.width)
  else
    (o.elem.isBits && decide (t.width ≤ o.width)) || o == t

/-- Results of this type are sign-extended when written to a wider register. -/
def signExtends (t : DataType) : Bool := t.isScalar && t.elem.isSignedInt

/-- The part of a source operand that an instruction of type `t` reads: the low bits. -/
def narrow (t : DataType) {m : Nat} (v : BitVec m) : BitVec t.width := v.setWidth t.width

/-- A result of type `t` as written to a destination register of `m` bits. -/
def widen (t : DataType) (m : Nat) (v : BitVec t.width) : BitVec m :=
  Bits.resize t.signExtends m v

end DataType

/-- The type of a variable: a fundamental type, or a vector of two or four of them
(5.4.2). `len` is 1 for a scalar. Arrays are a matter of declarations, not of types. -/
structure VarType where
  base : DataType
  len  : Nat := 1
deriving DecidableEq, Repr

namespace VarType

/-- The width of the variable. -/
def width (t : VarType) : Nat := t.len * t.base.width

/-- A legal variable type: the base is fundamental; a vector has two or four elements, is
not made of predicates, and is at most 128 bits wide. -/
def valid (t : VarType) : Bool :=
  t.base.isFundamental &&
    (t.len == 1 ||
      ((t.len == 2 || t.len == 4) && t.base != .pred && decide (t.width ≤ 128)))

/-- A selector for component `i` (`.x`, `.y`, `.z`, `.w` are components 0 to 3) may be
applied to an operand of this type: it is a vector, and has that component. A scalar has
no components to select, although it is stored like a vector of one. -/
def selects (t : VarType) (i : Nat) : Bool := decide (1 < t.len) && decide (i < t.len)

/-- Component `i` of a vector (`.x`, `.y`, `.z`, `.w` are components 0 to 3). -/
def component (t : VarType) (v : BitVec t.width) (i : Nat) : BitVec t.base.width :=
  Bits.lane t.base.width t.base.width v i

/-- The vector whose components are `f 0`, ..., `f (t.len - 1)`. -/
def ofComponents (t : VarType) (f : Nat → BitVec t.base.width) : BitVec t.width :=
  Bits.pack t.width t.base.width f

end VarType

end PTX
