module

public import PTXLean.Instructions.LogicShift

/-!
# What the integer arithmetic instructions share (9.7.1)

The group "Integer Arithmetic Instructions" of the spec: `add`, `sub`, `mul`, `mad`,
`clmad`, `mul24`, `mad24`, `sad`, `div`, `rem`, `abs`, `neg`, `min`, `max`, `popc`, `clz`,
`bfind`, `fns`, `brev`, `bfe`, `bfi`, `szext`, `bmsk`, `dp4a`, `dp2a`. Each has a file of
its own; here is what several of them have in common, so that it is written once. It was
written with integer `mul` (9.7.1.3, `Instructions/MulInt.lean`), the first unit of the
group after `sub`, and only `mul` uses it so far.

* `types`: `.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64`, the `.type` of `mul`, `mad`,
  `sad`, `div` and `rem`, and the scalar types of `sub` (whose file was written before this
  one and keeps its own list). `wideTypes`: the four of them `.wide` goes with, "supported
  only for 16- and 32-bit integer types" (`mul`; `mad` says the same of its `.wide`).
* `Mode`: `.hi`, `.lo` and `.wide`, the `.mode` of `mul` and `mad`. `Mode.dstType`: the
  type of the destination, which for `.wide` is `wideType`, the type twice as wide with
  the same signedness ("d is twice as wide as a and b"), and for `.hi` and `.lo` the type
  of the instruction.
* `product` and `Mode.value`: the product of two values of the type, exact, signed for a
  signed type and unsigned for an unsigned one, and the part of it a mode keeps: all of
  it (`.wide`), its bits `2n-1..n` (`.hi`) or its bits `n-1..0` (`.lo`), with `n` the
  width of the type. This is the semantics block of `mul`; that of `mad` adds `c` to the
  same three.
* `operands`: the rule for a destination and for the sources that are read with an
  integer type of the instruction, with a type of its own for the destination
  (`Mode.dstType` for `mul`). Which registers go with an integer type is the ordinary rule
  of 5.2.1 (`Sem.canRead`, `Sem.canWrite`): a register of an integer type or of the
  bit-size type of the same size, and no other. That is the rule of
  `LogicShift.operands`; where the destination has the type of the sources, `operands` is
  `LogicShift.operands` (`operands_same`). It is written again only because the
  destination of `.wide` has another type than the sources.
* `floatName`: a modifier that names a floating-point type, so that the decoder of an
  instruction of the group can leave a form with that opcode to the floating-point
  instruction of the same name.

**What `LogicShift.lean` has that the group can use as it is** (not copied here): `Unary`
(`op.type d, a`, a destination and a source of the type) is the shape of `abs`
(9.7.1.11; `.s16`, `.s32`, `.s64`) and of `neg` (9.7.1.12), whose `.s8x4` is a packed
type and so is read from a `.b32` register only (`Sem.canRead`); whether `ptxas` takes
only that is for the unit of `neg` to see. `Binary` (`op.type d, a, b`) is the shape of
`min` and `max` (9.7.1.13, 9.7.1.14) for their `.type1` and for `.type2` without `.relu`;
with `.relu` the instruction has a second modifier, which `Binary` does not take. `div` and
`rem` (9.7.1.9, 9.7.1.10) have the shape of `Binary`, but by zero their result is not a
function of the operands (the work list gives it to the oracle), which a `Binary.exec` of
a pure `value` does not have. `typeOf` is the type of an instruction whose one modifier is
its type.

**What was observed** of `ptxas` and of the device was observed for `mul` only, and the
header of `MulInt.lean` says it. A file that uses a part of this for another instruction
checks it for its own.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace IntArith

/-- The integer types of the group: `.type = { .u16, .u32, .u64, .s16, .s32, .s64 }`. -/
def types : List DataType := [.u16, .u32, .u64, .s16, .s32, .s64]

/-- The types `.wide` goes with: "the .wide suffix is supported only for 16- and 32-bit
integer types". -/
def wideTypes : List DataType := [.u16, .u32, .s16, .s32]

/-- A modifier that names a floating-point type, such as `.f32` or `.bf16x2`. -/
def floatName (m : String) : Bool :=
  match DataType.ofName? m with
  | some t => t.elem.isFloat
  | none   => false

/-- The type twice as wide as `t`, with its signedness: `.u32` for `.u16`, `.s64` for
`.s32`. A type that is not an integer type is left as it is; `.wide` does not go with
one. -/
def wideType (t : DataType) : DataType :=
  match t.elem with
  | .uint w => .scalar (.uint (2 * w))
  | .sint w => .scalar (.sint (2 * w))
  | _       => t

/-- The `.mode` of `mul` and `mad`: which part of the product is the result. -/
inductive Mode where
  /-- the upper half -/
  | hi
  /-- the lower half -/
  | lo
  /-- the whole of it, twice as wide as the sources -/
  | wide
deriving DecidableEq, Repr

namespace Mode

/-- The mode a modifier names. -/
def ofName? : String → Option Mode
  | "hi"   => some .hi
  | "lo"   => some .lo
  | "wide" => some .wide
  | _      => none

/-- The type of the destination, for sources of type `t`: "If .hi or .lo is specified,
then d is the same size as a and b [...]. If .wide is specified, then d is twice as wide as
a and b". -/
def dstType : Mode → DataType → DataType
  | .wide, t => wideType t
  | _,     t => t

end Mode

/-- The product of two values of type `t`, exact: of the two read as signed numbers for a
signed type, and as unsigned ones otherwise. -/
def product (t : DataType) (x y : BitVec t.width) : Int :=
  if t.elem.isSignedInt then x.toInt * y.toInt else ((x.toNat * y.toNat : Nat) : Int)

/-- The product as `2n` bits, with `n` the width of `t`: the `t` of the semantics of `mul`,
`t = a * b`. A product of two numbers of `n` bits fits there, signed or unsigned. -/
def full (t : DataType) (x y : BitVec t.width) : BitVec (2 * t.width) :=
  BitVec.ofInt _ (product t x y)

/-- The part of the product the mode keeps: "d = t; // for .wide", "d = t<2n-1..n>; // for
.hi variant", "d = t<n-1..0>; // for .lo variant". -/
def Mode.value (m : Mode) (t : DataType) (x y : BitVec t.width) : BitVec (m.dstType t).width :=
  match m with
  | .hi   => (full t x y).extractLsb' t.width t.width
  | .lo   => (full t x y).extractLsb' 0 t.width
  | .wide => (full t x y).setWidth _

/-- The destination and the sources of an instruction `opcode` whose sources are read with
type `t` and whose destination is written with type `dt`, checked: the destination is a
register or a component of one, of a type compatible with `dt`; a source is that for `t`,
or a constant that has a value of `t`. Under a guard (`guarded`) a component of a vector
register is not a destination that is defined (`docs/deviations.md`, D1). The operands are
checked before the guard, so that a form that is not PTX is invalid under a guard too. -/
def operands (opcode : String) (dt t : DataType) (guarded : Bool) (dst : LAtom)
    (srcs : List LAtom) : Except DecodeError Unit :=
  if !(isRegister dst && Sem.canWrite dt dst) then
    invalid (opcode ++ ": the destination is a register of the size of the type")
  else if !(srcs.all fun a => isValue a && Sem.canRead t a) then
    invalid (opcode ++ ": a source is a register of the size of the type, or a constant")
  else LogicShift.guardedDst opcode guarded dst

/-- Where the destination has the type of the sources, the rule is that of the logic and
shift instructions. -/
theorem operands_same (opcode : String) (t : DataType) (guarded : Bool) (dst : LAtom)
    (srcs : List LAtom) :
    operands opcode t t guarded dst srcs = LogicShift.operands opcode t guarded dst srcs :=
  rfl

/-- The rule of `operands` with one more source, `c`, read with the type of the destination:
the addend of `mad` (9.7.1.4), "the same size as a and b" for `.hi` and `.lo` and "twice as
wide as a and b" for `.wide`. It is checked with the other operands, before the guard. -/
def operandsAdding (opcode : String) (dt t : DataType) (guarded : Bool) (dst : LAtom)
    (srcs : List LAtom) (c : LAtom) : Except DecodeError Unit :=
  if !(isValue c && Sem.canRead dt c) then
    invalid (opcode ++ ": the addend is a register of the size of the destination, or a constant")
  else operands opcode dt t guarded dst srcs

end IntArith

end Instructions

end PTX
