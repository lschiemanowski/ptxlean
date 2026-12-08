module

public import PTXLean.Instructions.IntArith

/-!
# What integer `min` and `max` share (9.7.1.13, 9.7.1.14)

```
min.type1         d, a, b;          max.type1         d, a, b;
min{.relu}.type2  d, a, b;          max{.relu}.type2  d, a, b;

.type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 };
.type2 = { .s16x2, .s32, .s8x4 };
```

The two sections have the same syntax, the same types, the same `.relu` ("clamps the result
to 0 if negative"), the same notes of versions and targets, and semantics blocks that
differ in one comparison: `d = (a < b) ? a : b` for `min` and `d = (a > b) ? a : b` for
`max`, of the elements in parallel for a packed type. So everything of the two
instructions is here once, with the direction as a parameter (`Dir`); the file of each
names its direction and says what was checked of it. Written with `min`
(`Instructions/MinInt.lean`), which uses all of it; `max` (`Instructions/MaxInt.lean`)
added `Dir.reluAfter`.

* `Dir`: `min` or `max`, with its opcode and its comparison (`Dir.first`: the first source
  is the result).
* `types1`, `types2`, `types`, `packed`: the types of the syntax, and the four packed ones,
  whose operands "have type .b32".
* `Form`: whether `.relu` is there, and `LogicShift.Binary`, the form of an instruction
  `op.type d, a, b` whose two sources and destination have the type of the instruction,
  which is the shape of both. Its operand rule (`LogicShift.operands`: a register of a
  compatible type or a constant that has a value of the type as a source, a register as the
  destination, under a guard not a component of a vector register) is the rule of 5.2.1
  for the scalar types, and for a packed type, which is no fundamental type, a `.b32`
  register and no constant (`DataType.accepts`, `Const.toBits?`).
* `parse` and `decode`: `.relu` before the type, as the syntax has it, and for `min` also
  after it, as the example of `min` has it (`min.s16x2.relu u,v,w;`); `.relu` with
  `.type2` only; then the type and the operands as `LogicShift.Binary.parse` checks them.
  `.relu` after the type rests on the example of 9.7.1.13 alone: the syntax of both
  sections has `.relu` before the type, and so has the example of 9.7.1.14
  (`max.relu.s16x2 t,t,u;`), which has `.relu` after the type nowhere. Each section is
  followed for itself (`Dir.reluAfter`): `max.s16x2.relu`, `max.s32.relu` and
  `max.s8x4.relu` are not PTX for the decoder, though `ptxas` takes them (`STRICTER`,
  `Instructions/MaxInt.lean`).
* `value`: the result for two operands: for each element the one the comparison picks,
  signed for a signed type, and with `.relu` zero where that is negative.
* `features`: the type, for a packed type the feature `min.u16x2` (and so on), and for
  `.relu` the feature `min.relu`; the rows are in `Instructions/Features.lean`, one for
  each of these five features of each instruction.
* `claims`: a `min` or `max` that names an integer or packed integer type, or no
  floating-point type. One that names a floating-point type and no integer type is left to
  the floating-point and half-precision instructions of the same opcode (9.7.3.11 and
  9.7.4.7 for `min`, 9.7.3.12 and 9.7.4.8 for `max`).

What `ptxas` and the device were seen to do is in the header of the file of each
instruction: a file that uses this for `max` checks it for `max`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MinMax

/-- Which of the two instructions. -/
inductive Dir where
  | min
  | max
deriving DecidableEq, Repr

namespace Dir

/-- The opcode of the instruction. -/
def opcode : Dir → String
  | .min => "min"
  | .max => "max"

/-- The comparison of the semantics: the first source is the result if it is less than the
second, for `min` (`(iA[i] < iB[i]) ? iA[i] : iB[i]`), or greater, for `max`
(`(iA[i] > iB[i]) ? iA[i] : iB[i]`); as signed numbers if `signed`, unsigned otherwise. -/
def first (dir : Dir) (signed : Bool) {w : Nat} (x y : BitVec w) : Bool :=
  let lt : BitVec w → BitVec w → Bool := fun p q => if signed then p.slt q else p.ult q
  match dir with
  | .min => lt x y
  | .max => lt y x

/-- Whether `.relu` may stand after the type as well as before it. For `min` it may: the
example of 9.7.1.13 writes `min.s16x2.relu u,v,w;`. For `max` it may not: the syntax of
9.7.1.14 has `max{.relu}.type2` and its example `max.relu.s16x2 t,t,u;`, `.relu` before the
type and nowhere after it. -/
def reluAfter : Dir → Bool
  | .min => true
  | .max => false

end Dir

/-- `.type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }`. -/
def types1 : List DataType := [.u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64]

/-- `.type2 = { .s16x2, .s32, .s8x4 }`, the types `.relu` goes with. -/
def types2 : List DataType := [.s16x2, .s32, .s8x4]

/-- The types of the instruction. -/
def types : List DataType := types1 ++ types2

/-- The packed types: "For instruction types .u16x2, .s16x2, .u8x4, .s8x4, operands d, a
and b have type .b32." -/
def packed : List DataType := [.u16x2, .s16x2, .u8x4, .s8x4]

/-- `op{.relu}.t dst, a, b` -/
structure Form where
  relu : Bool
  op   : LogicShift.Binary
deriving DecidableEq, Repr

/-- A modifier that names an integer type, scalar or packed. -/
def intName (m : String) : Bool :=
  match DataType.ofName? m with
  | some t => t.elem.isInt
  | none   => false

/-- The instruction is integer `min` or `max` of direction `dir`: it has its opcode, and
names an integer type or no floating-point type. -/
def claims (dir : Dir) (i : LInstr) : Bool :=
  i.opcode == dir.opcode && (i.mods.any intName || !i.mods.any IntArith.floatName)

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := f.op.typed

/-- Whether `.relu` is there, and the other modifier: `.relu` before the type, as in the
syntax, and for `min` also after it, as in the example `min.s16x2.relu u,v,w;`; once.

`.relu` after the type rests on that example of 9.7.1.13 alone. Section 9.7.1.14 (`max`)
has `.relu` before the type in its syntax and in its example (`max.relu.s16x2 t,t,u;`), and
nowhere after it: so for `max` it is not PTX (`Dir.reluAfter`). -/
def reluAndType (dir : Dir) : List String → Except DecodeError (Bool × String)
  | [name]         => .ok (false, name)
  | ["relu", name] => .ok (true, name)
  | [name, "relu"] =>
    if dir.reluAfter then .ok (true, name)
    else invalid (dir.opcode ++ ": .relu goes before the type")
  | _              =>
    invalid (dir.opcode ++ ": a type, with .relu " ++
      (if dir.reluAfter then "before or after it" else "before it") ++ ", is expected")

/-- Which form an instruction is: a type of the instruction, `.relu` with a type of
`.type2` only, and three operands as `LogicShift.Binary.parse` checks them. `.relu` is
checked before the operands, so that `.relu` with another type is invalid under a guard
too. -/
def parse (dir : Dir) (i : LInstr) : Except DecodeError Form :=
  (reluAndType dir i.mods).bind fun (relu, name) =>
    if relu && !(DataType.ofName? name).any types2.contains then
      invalid (dir.opcode ++ ": .relu goes with .s16x2, .s32 and .s8x4 only")
    else
      (LogicShift.Binary.parse dir.opcode types { i with mods := [name] }).bind fun op =>
        .ok ⟨relu, op⟩

def decode (dir : Dir) (i : LInstr) : Except DecodeError Form :=
  (parse dir i).bind (checked Form.typed)

/-- The feature of a packed type of the instruction: `min.u16x2`, `max.s8x4`. -/
def packedFeature (dir : Dir) (t : DataType) : Feature :=
  ⟨dir.opcode ++ "." ++ (t.name?.getD "")⟩

/-- The feature of `.relu`: `min.relu`, `max.relu`. -/
def reluFeature (dir : Dir) : Feature := ⟨dir.opcode ++ ".relu"⟩

/-- What the form needs to be available: its type; for a packed type that type with the
opcode; with `.relu`, `.relu` with the opcode. -/
def features (dir : Dir) (f : Form) : List Feature :=
  f.op.features ++ (if packed.contains f.op.t then [packedFeature dir f.op.t] else []) ++
    (if f.relu then [reluFeature dir] else [])

/-- The result for two elements of `w` bits: the one the comparison picks, and with `.relu`
zero where it is negative ("clamps the result to 0 if negative"). -/
def pick (dir : Dir) (signed relu : Bool) {w : Nat} (x y : BitVec w) : BitVec w :=
  let d := if dir.first signed x y then x else y
  if relu && signed && d.msb then 0 else d

/-- The result for two operands of type `t`: for a packed type element by element, "in
parallel". -/
def value (dir : Dir) (relu : Bool) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  if t.isScalar then pick dir t.elem.isSignedInt relu x y
  else t.pack fun k => pick dir t.elem.isSignedInt relu (t.lane x k) (t.lane y k)

def exec (dir : Dir) (f : Form) : Prog Eff Control :=
  LogicShift.Binary.exec (value dir f.relu) f.op

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {dir : Dir} {i : LInstr} {f : Form} (h : decode dir i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-- **What the program does.** If the sources read as `x` and `y` and the destination can
be written, the program has one behaviour: the destination is set to `value dir f.relu
f.op.t x y`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (dir : Dir) (f : Form)
    {x y : BitVec f.op.t.width}
    (ha : Interp.Reads d id f.op.t f.op.a s x) (hb : Interp.Reads d id f.op.t f.op.b s y)
    (hw : Interp.Writes d id f.op.t f.op.dst s) :
    Interp.Behaves d id (exec dir f) s
      (.ok (.next, Interp.setDest id f.op.t f.op.dst (value dir f.relu f.op.t x y) s)) :=
  LogicShift.Binary.behaves_exec (value dir f.relu) f.op ha hb hw

end MinMax

end Instructions

end PTX
