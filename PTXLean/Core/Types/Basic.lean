module

public import PTXLean.Core.Bits

/-!
# Data types: definitions

The type vocabulary of PTX (spec 5.2). A data type says how an instruction reads the bits of
an operand; the bits themselves are untyped.

A `DataType` is a description by structure: an element type, the number of elements, and
the number of bits each element occupies. One description covers

* the fundamental types of Table 8 (`.s32`, `.f64`, `.b128`, `.pred`, ...),
* the alternate floating-point formats of 5.2.3 (`.bf16`, `.e4m3`, ...), the fixed-point
  format `.s2f6` and the sub-byte integers (`.u4`, `.b1`, ...),
* the packed types of 5.2.5 (`.f16x2`, `.u8x4`, `.e2m1p4x4`, ...).

The names the spec gives to data types are listed in `DataType.named`. Semantics is written
against the structure, so one definition of, say, lane-wise addition serves every integer
width and every packing.

Which types an instruction accepts, and from which PTX version, is not decided here: that is
the instruction's decoder and the feature table (`PTXLean.Core.Config`).
-/

@[expose] public section

namespace PTX

/-- The floating-point formats: the three fundamental ones and the alternate formats of
spec 5.2.3. The encoding of each is given in `PTXLean.Core.Float`. -/
inductive FloatKind where
  | f16 | f32 | f64
  | bf16
  /-- 32 bits with an implementation-defined layout. -/
  | tf32
  | e4m3 | e5m2
  | e2m1 | e2m3 | e3m2
  | ue8m0 | ue4m3 | ue5m3
deriving DecidableEq, Repr

/-- The number of bits of a value in this format, without padding. -/
def FloatKind.width : FloatKind → Nat
  | .f16 => 16 | .f32 => 32 | .f64 => 64
  | .bf16 => 16 | .tf32 => 32
  | .e4m3 => 8 | .e5m2 => 8
  | .e2m1 => 4 | .e2m3 => 6 | .e3m2 => 6
  | .ue8m0 => 8 | .ue4m3 => 7 | .ue5m3 => 8

/-- How one element is read. -/
inductive ElemType where
  /-- A predicate: one bit. -/
  | pred
  /-- Untyped bits. -/
  | bits (w : Nat)
  /-- Unsigned integer. -/
  | uint (w : Nat)
  /-- Signed integer in two's complement. -/
  | sint (w : Nat)
  | float (k : FloatKind)
  /-- Fixed point: an 8-bit signed integer scaled by `2^-6` (spec 5.2.4). -/
  | s2f6
deriving DecidableEq, Repr

namespace ElemType

/-- The number of bits of one element, without padding. -/
def width : ElemType → Nat
  | pred    => 1
  | bits w  => w
  | uint w  => w
  | sint w  => w
  | float k => k.width
  | s2f6    => 8

def isBits : ElemType → Bool
  | bits _ => true
  | _      => false

def isInt : ElemType → Bool
  | uint _ => true
  | sint _ => true
  | _      => false

def isSignedInt : ElemType → Bool
  | sint _ => true
  | _      => false

def isFloat : ElemType → Bool
  | float _ => true
  | _       => false

end ElemType

/-- A data type: `count` elements of type `elem`, each occupying `stride` bits of the
container. Element 0 is in the least significant bits. When `stride` exceeds the element
width, the upper bits of each slot are padding and are zero. -/
structure DataType where
  elem   : ElemType
  count  : Nat
  stride : Nat
deriving DecidableEq, Repr

namespace DataType

/-- The width of a container holding a value of this type. -/
def width (t : DataType) : Nat := t.count * t.stride

/-- The description makes sense: at least one element, and each fits in its slot. -/
def WellFormed (t : DataType) : Prop := 0 < t.count ∧ t.elem.width ≤ t.stride

instance (t : DataType) : Decidable t.WellFormed := inferInstanceAs (Decidable (_ ∧ _))

def isScalar (t : DataType) : Bool := t.count == 1

/-- A single element without padding. -/
def scalar (e : ElemType) : DataType := ⟨e, 1, e.width⟩

/-- `n` elements without padding. -/
def packed (e : ElemType) (n : Nat) : DataType := ⟨e, n, e.width⟩

/-! ## Reading and building values -/

/-- Element `i` of a value of type `t`. -/
def lane (t : DataType) (v : BitVec t.width) (i : Nat) : BitVec t.elem.width :=
  Bits.lane t.stride t.elem.width v i

/-- The value of type `t` whose elements are `f 0`, ..., `f (t.count - 1)`. -/
def pack (t : DataType) (f : Nat → BitVec t.elem.width) : BitVec t.width :=
  Bits.pack t.width t.stride f

/-- The padding bits of `v` are zero. -/
def Padded (t : DataType) (v : BitVec t.width) : Prop := Bits.Padded t.stride t.elem.width v

instance (t : DataType) (v : BitVec t.width) : Decidable (t.Padded v) :=
  inferInstanceAs (Decidable (Bits.Padded _ _ _))

/-! ## The types named by the spec -/

/-! Fundamental types (Table 8). -/

def pred : DataType := scalar .pred
def b8   : DataType := scalar (.bits 8)
def b16  : DataType := scalar (.bits 16)
def b32  : DataType := scalar (.bits 32)
def b64  : DataType := scalar (.bits 64)
def b128 : DataType := scalar (.bits 128)
def u8   : DataType := scalar (.uint 8)
def u16  : DataType := scalar (.uint 16)
def u32  : DataType := scalar (.uint 32)
def u64  : DataType := scalar (.uint 64)
def s8   : DataType := scalar (.sint 8)
def s16  : DataType := scalar (.sint 16)
def s32  : DataType := scalar (.sint 32)
def s64  : DataType := scalar (.sint 64)
def f16  : DataType := scalar (.float .f16)
def f32  : DataType := scalar (.float .f32)
def f64  : DataType := scalar (.float .f64)
def f16x2 : DataType := packed (.float .f16) 2

/-! Sub-byte integers: element types of `mma` and `cvt.pack`. They never type a register;
the instruction says how they are packed. -/

def b1 : DataType := scalar (.bits 1)
def u2 : DataType := scalar (.uint 2)
def s2 : DataType := scalar (.sint 2)
def u4 : DataType := scalar (.uint 4)
def s4 : DataType := scalar (.sint 4)

/-! Alternate floating-point formats (5.2.3) and fixed point (5.2.4). The formats of fewer
than 8 bits that the spec places in a `.b8` container get that container as their stride. -/

def bf16  : DataType := scalar (.float .bf16)
def tf32  : DataType := scalar (.float .tf32)
def e4m3  : DataType := scalar (.float .e4m3)
def e5m2  : DataType := scalar (.float .e5m2)
def e2m1  : DataType := scalar (.float .e2m1)
def e2m3  : DataType := ⟨.float .e2m3, 1, 8⟩
def e3m2  : DataType := ⟨.float .e3m2, 1, 8⟩
def ue8m0 : DataType := scalar (.float .ue8m0)
def ue4m3 : DataType := ⟨.float .ue4m3, 1, 8⟩
def ue5m3 : DataType := scalar (.float .ue5m3)
def s2f6  : DataType := scalar .s2f6

/-! Packed types (5.2.5, Table 9). -/

def f32x2    : DataType := packed (.float .f32) 2
def bf16x2   : DataType := packed (.float .bf16) 2
def e4m3x2   : DataType := packed (.float .e4m3) 2
def e5m2x2   : DataType := packed (.float .e5m2) 2
def e2m3x2   : DataType := ⟨.float .e2m3, 2, 8⟩
def e3m2x2   : DataType := ⟨.float .e3m2, 2, 8⟩
def ue8m0x2  : DataType := packed (.float .ue8m0) 2
def ue5m3x2  : DataType := packed (.float .ue5m3) 2
def s2f6x2   : DataType := packed .s2f6 2
def e2m1x2   : DataType := packed (.float .e2m1) 2
def e4m3x4   : DataType := packed (.float .e4m3) 4
def e5m2x4   : DataType := packed (.float .e5m2) 4
def e2m3x4   : DataType := ⟨.float .e2m3, 4, 8⟩
def e3m2x4   : DataType := ⟨.float .e3m2, 4, 8⟩
def e2m1p4x4 : DataType := ⟨.float .e2m1, 4, 8⟩
def ue8m0x4  : DataType := packed (.float .ue8m0) 4
def e2m1x4   : DataType := packed (.float .e2m1) 4
def u16x2    : DataType := packed (.uint 16) 2
def s16x2    : DataType := packed (.sint 16) 2
def u8x4     : DataType := packed (.uint 8) 4
def s8x4     : DataType := packed (.sint 8) 4

/-- The fundamental types (Table 8): the only types a variable can be declared with. -/
def fundamental : List DataType :=
  [pred, b8, b16, b32, b64, b128, u8, u16, u32, u64, s8, s16, s32, s64, f16, f32, f64, f16x2]

def isFundamental (t : DataType) : Bool := fundamental.contains t

/-- The data types of registers and variables the spec names, with their names (without
the leading dot). Not the names that are element types of an instruction only, such as
`.b4x16` of the tensor instructions (5.5.1): a modifier is text, and a decoder reads it. -/
def named : List (String × DataType) :=
  [("pred", pred),
   ("b8", b8), ("b16", b16), ("b32", b32), ("b64", b64), ("b128", b128),
   ("u8", u8), ("u16", u16), ("u32", u32), ("u64", u64),
   ("s8", s8), ("s16", s16), ("s32", s32), ("s64", s64),
   ("f16", f16), ("f32", f32), ("f64", f64), ("f16x2", f16x2),
   ("b1", b1), ("u2", u2), ("s2", s2), ("u4", u4), ("s4", s4),
   ("bf16", bf16), ("tf32", tf32), ("e4m3", e4m3), ("e5m2", e5m2), ("e2m1", e2m1),
   ("e2m3", e2m3), ("e3m2", e3m2), ("ue8m0", ue8m0), ("ue4m3", ue4m3), ("ue5m3", ue5m3),
   ("s2f6", s2f6),
   ("f32x2", f32x2), ("bf16x2", bf16x2), ("e4m3x2", e4m3x2), ("e5m2x2", e5m2x2),
   ("e2m3x2", e2m3x2), ("e3m2x2", e3m2x2), ("ue8m0x2", ue8m0x2), ("ue5m3x2", ue5m3x2),
   ("s2f6x2", s2f6x2), ("e2m1x2", e2m1x2),
   ("e4m3x4", e4m3x4), ("e5m2x4", e5m2x4), ("e2m3x4", e2m3x4), ("e3m2x4", e3m2x4),
   ("e2m1p4x4", e2m1p4x4), ("ue8m0x4", ue8m0x4), ("e2m1x4", e2m1x4),
   ("u16x2", u16x2), ("s16x2", s16x2), ("u8x4", u8x4), ("s8x4", s8x4)]

/-- The data type with the given name, if the spec names one. -/
def ofName? (name : String) : Option DataType := named.lookup name

/-- The spec's name for a data type, if it has one. -/
def name? (t : DataType) : Option String := (named.find? (·.2 == t)).map (·.1)

end DataType

/-- **Which kind of instruction wrote the carry flag** (`Thread.carry`). The spec has "a
single carry flag bit (CC.CF) holding carry-in/carry-out or borrow-in/borrow-out" (9.7.2)
for additions and subtractions alike. A device keeps the flag of a subtraction the other
way round, so an addition that reads the flag of a subtraction, or a subtraction that
reads the flag of an addition, does not get what the formulas of the spec give
(`docs/deviations.md`, D15). The flag therefore remembers its kind, and a read of the
other kind has no meaning in the model. -/
inductive FlagKind where
  /-- Written by an addition (`add.cc`, `addc.cc`): the carry out of the sum. -/
  | carry
  /-- Written by a subtraction (`sub.cc`, `subc.cc`): the borrow out of the difference. -/
  | borrow
deriving DecidableEq, Repr

end PTX
