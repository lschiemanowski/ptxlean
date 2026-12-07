module

public import PTXLean.Instructions.Common

/-!
# What the logic and shift instructions share (9.7.9)

The group "Logic and Shift Instructions" of the spec: `and`, `or`, `xor`, `not`, `cnot`,
`lop3`, `shf`, `shl`, `shr`. Each has a file of its own; here is what they have in common,
so that the rules for a type and for an operand are written once. It was written with the
first of them, `and` (9.7.9.1, `Instructions/And.lean`). Eight instructions use it: `and`,
`or` (9.7.9.2) and `xor` (9.7.9.3) with `Binary`; `not` (9.7.9.4), which added `Unary`,
and `cnot` (9.7.9.5) with `Unary`; `lop3` (9.7.9.6) with `typeOf` and `operands`; `shf`
(9.7.9.7) with `operands`; and `shl` (9.7.9.8), which added `Shift`. What is said
below of `ptxas` and of the device was observed for each of the four of `Binary` and
`not`, and for `shl` where its name is given, with probes of its own; a file that uses a
part of this for another instruction checks it for its own.

* `bitTypes` and `logicTypes`: the types the group is written with. `.b16`, `.b32` and
  `.b64` are the types of `cnot` and `shl` and, with the integer types, of `shr`; `and`,
  `or`, `xor` and `not` have `.pred` as well ("allowed types include predicate
  registers").
* `typeOf`: the one type modifier of an instruction that has no other modifier.
* `operands`: the rule for a destination and for the sources that are read with the type
  of the instruction. "The size of the operands must match, but not necessarily the type":
  that is the ordinary rule of 5.2.1 for a bit-size type, which is compatible with every
  fundamental type of its size (`Sem.canRead`, `Sem.canWrite`), and a predicate goes with
  predicates only.
* `Binary`: an instruction `op.type d, a, b` whose two sources and whose destination have
  the type of the instruction, which is the shape of `and`, `or` and `xor`: its form, its
  decoder for an opcode and a list of types, and its program for a function of two values.
* `Unary`: an instruction `op.type d, a` whose source and destination have the type of
  the instruction, which is the shape of `not` and `cnot`: the same parts, for a function
  of one value.
* `Shift`: an instruction `op.type d, a, b` whose destination and first source have the
  type of the instruction and whose shift amount `b` is "unsigned 32-bit value" whatever
  the type, which is the shape of `shl` (9.7.9.8, which added it) and `shr` (9.7.9.9):
  the same parts, for a function of a value and an amount, and `Shift.clamp`, the amount
  "clamped to N" where it is greater than the width N. The amount is a register of a
  type compatible with `.u32` or an integer constant, its low 32 bits (`amount`); for
  `shl` `ptxas` takes these and no other register or constant (seen for `.u32`, `.s32`,
  `.b32` taken, `.f32`, `.f16x2`, 16- and 64-bit and predicate registers and floating-point
  constants refused). The guard of a component of a vector register is checked after the
  operands (`guardedDst`).

**Where `operands` follows `ptxas`, which is narrower than the text** (seen for `and`,
`or`, `xor`, `not` and `shl`): the bit bucket is not a destination ("Result discard mode is not
allowed for instruction 'and'", and the same for each of the others). A special register is not a source, which the
spec says itself: special registers are "accessed through mov or cvt instructions"
(chapter 10).

**Where it follows the spec, and `ptxas` takes more** (seen for `and`, `or`, `xor` and
`not`): the complement of a predicate register (`!p`) as a source, because the syntax of
none of the four has `{!}` before a source, which the spec writes where a complement is an operand
(`{!}c` of `setp`, 9.7.7.2; `{!}a` of `vote`, 9.7.15.9); and the address of a variable
with an offset (`g+4`) or the name of a function, a device function or the kernel, as a
source, which the spec gives to `mov` ("the mov instruction can be used to move the
address of a variable into a pointer", 6.4.1; 9.7.10.3). An instruction of the group whose
syntax has `{!}` takes the complement itself: `operands` does not. Seen for `shl`, which
reads a predicate nowhere: a variable with an offset as the value or as the amount, and a
device function or the kernel as the value; as the amount `ptxas` refuses `!p`, a function
and the kernel.

**What is refused**: under a guard, a component of a vector register as destination
(`Sem.guardSafe`; `docs/deviations.md`, D1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace LogicShift

/-- The bit-size types of the group: `.b16`, `.b32`, `.b64`. -/
def bitTypes : List DataType := [.b16, .b32, .b64]

/-- The types of `and`, `or`, `xor` and `not`: `.type = { .pred, .b16, .b32, .b64 }`. -/
def logicTypes : List DataType := .pred :: bitTypes

/-- The type of an instruction `opcode` that has one modifier, its type, which is one of
`types`. -/
def typeOf (opcode : String) (types : List DataType) (mods : List String) :
    Except DecodeError DataType :=
  match mods with
  | [name] =>
    match DataType.ofName? name with
    | none   => invalid (opcode ++ ": not a type")
    | some t =>
      if types.contains t then .ok t
      else invalid (opcode ++ ": a type the instruction does not have")
  | _ => invalid (opcode ++ ": one modifier, the type, is expected")

/-- The destination and the sources that an instruction `opcode` of type `t` reads with
its type, checked: the destination is a register or a component of one, of a type that is
compatible with `t`; a source is that or a constant that has a value of the type. Under a
guard (`guarded`) a component of a vector register is not a destination that is defined. -/
def operands (opcode : String) (t : DataType) (guarded : Bool) (dst : LAtom)
    (srcs : List LAtom) : Except DecodeError Unit :=
  if !(isRegister dst && Sem.canWrite t dst) then
    invalid (opcode ++ ": the destination is a register of the size of the type")
  else if !(srcs.all fun a => isValue a && Sem.canRead t a) then
    invalid (opcode ++ ": a source is a register of the size of the type, or a constant")
  else if guarded && !Sem.guardSafe dst then
    unsupported (opcode ++ ": a guarded write to a component of a vector register")
  else .ok ()

/-- `op.t dst, a, b`: two sources and a destination of the type of the instruction. -/
structure Binary where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

namespace Binary

/-- The operands of the form can be read and written with its type. -/
def typed (f : Binary) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is: its type is one of `types`, and it has three operands. -/
def parse (opcode : String) (types : List DataType) (i : LInstr) : Except DecodeError Binary :=
  match i.operands.mapM atom? with
  | some [dst, a, b] =>
    (typeOf opcode types i.mods).bind fun t =>
      (operands opcode t i.guarded dst [a, b]).bind fun _ => .ok ⟨t, dst, a, b⟩
  | _ => invalid (opcode ++ ": three operands, a register and two values, are expected")

def decode (opcode : String) (types : List DataType) (i : LInstr) : Except DecodeError Binary :=
  (parse opcode types i).bind (checked typed)

/-- What the form needs to be available: its type. -/
def features (f : Binary) : List Feature := f.t.feature?.toList

/-- The program of a form whose result for two operands is `value`: both sources are read,
and the result is written to the destination. -/
def exec (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Binary) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  Sem.write f.t f.dst (value f.t x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {opcode : String} {types : List DataType} {i : LInstr} {f : Binary}
    (h : decode opcode types i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What the program does.** If the sources read as `x` and `y` and the destination can
be written, the program has one behaviour: the destination is set to `value f.t x y`,
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec}
    (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width) (f : Binary)
    {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec value f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.write f.t f.dst (value f.t x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Binary

/-- `op.t dst, a`: one source and a destination of the type of the instruction. -/
structure Unary where
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

namespace Unary

/-- The operands of the form can be read and written with its type. -/
def typed (f : Unary) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- Which form an instruction is: its type is one of `types`, and it has two operands. -/
def parse (opcode : String) (types : List DataType) (i : LInstr) : Except DecodeError Unary :=
  match i.operands.mapM atom? with
  | some [dst, a] =>
    (typeOf opcode types i.mods).bind fun t =>
      (operands opcode t i.guarded dst [a]).bind fun _ => .ok ⟨t, dst, a⟩
  | _ => invalid (opcode ++ ": two operands, a register and a value, are expected")

def decode (opcode : String) (types : List DataType) (i : LInstr) : Except DecodeError Unary :=
  (parse opcode types i).bind (checked typed)

/-- What the form needs to be available: its type. -/
def features (f : Unary) : List Feature := f.t.feature?.toList

/-- The program of a form whose result for an operand is `value`: the source is read, and
the result is written to the destination. -/
def exec (value : (t : DataType) → BitVec t.width → BitVec t.width) (f : Unary) :
    Prog Eff Control := do
  let x ← Sem.read f.t f.a
  Sem.write f.t f.dst (value f.t x)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {opcode : String} {types : List DataType} {i : LInstr} {f : Unary}
    (h : decode opcode types i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What the program does.** If the source reads as `x` and the destination can be
written, the program has one behaviour: the destination is set to `value f.t x`, nothing
else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec}
    (value : (t : DataType) → BitVec t.width → BitVec t.width) (f : Unary)
    {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec value f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x =>
    (Sem.write f.t f.dst (value f.t x)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Unary

/-- The type the shift amount of `shl` and `shr` is read with, whatever the type of the
instruction: "the amount specified by unsigned 32-bit value in b" (9.7.9.8, 9.7.9.9). -/
def amountType : DataType := .u32

/-- The shift amount of an instruction `opcode`, checked: a register or a component of one,
of a type compatible with `.u32`, or a constant that has a value of that type. "The b
operand must be a 32-bit value, regardless of the instruction type." -/
def amount (opcode : String) (b : LAtom) : Except DecodeError Unit :=
  if isValue b && Sem.canRead amountType b then .ok ()
  else invalid (opcode ++ ": the shift amount is a 32-bit integer register, or an integer constant")

/-- Under a guard (`guarded`) a component of a vector register is not a destination that
is defined (`Sem.guardSafe`; `docs/deviations.md`, D1). The check that `operands` makes,
for a form that checks its other operands first. -/
def guardedDst (opcode : String) (guarded : Bool) (dst : LAtom) : Except DecodeError Unit :=
  if guarded && !Sem.guardSafe dst then
    unsupported (opcode ++ ": a guarded write to a component of a vector register")
  else .ok ()

/-- `op.t dst, a, b`: a destination and a first source of the type of the instruction, and
a shift amount `b`, an unsigned 32-bit value whatever the type. -/
structure Shift where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

namespace Shift

/-- The operands of the form can be read and written: the destination and the first source
with its type, the shift amount as `.u32`. -/
def typed (f : Shift) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead amountType f.b

/-- Which form an instruction is: its type is one of `types`, and it has three operands.
The operands are checked before the guard, so that a form that is not PTX is invalid under
a guard too. -/
def parse (opcode : String) (types : List DataType) (i : LInstr) : Except DecodeError Shift :=
  match i.operands.mapM atom? with
  | some [dst, a, b] =>
    (typeOf opcode types i.mods).bind fun t =>
      (operands opcode t false dst [a]).bind fun _ =>
        (amount opcode b).bind fun _ =>
          (guardedDst opcode i.guarded dst).bind fun _ => .ok ⟨t, dst, a, b⟩
  | _ => invalid (opcode ++ ": three operands, a register, a value and a shift amount, are expected")

def decode (opcode : String) (types : List DataType) (i : LInstr) : Except DecodeError Shift :=
  (parse opcode types i).bind (checked typed)

/-- What the form needs to be available: its type. -/
def features (f : Shift) : List Feature := f.t.feature?.toList

/-- The amount a value of type `t` is shifted by, for the amount `n`: "shift amounts greater
than the register width N are clamped to N". -/
def clamp (t : DataType) (n : BitVec 32) : Nat := min n.toNat t.width

/-- The program of a form whose result for a value and a shift amount is `value`: both
sources are read, the first with the type of the instruction and the amount as `.u32`, and
the result is written to the destination. -/
def exec (value : (t : DataType) → BitVec t.width → BitVec 32 → BitVec t.width)
    (f : Shift) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let n ← Sem.read amountType f.b
  Sem.write f.t f.dst (value f.t x n)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {opcode : String} {types : List DataType} {i : LInstr} {f : Shift}
    (h : decode opcode types i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What the program does.** If the first source reads as `x`, the shift amount as `n`
and the destination can be written, the program has one behaviour: the destination is set
to `value f.t x n`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec}
    (value : (t : DataType) → BitVec t.width → BitVec 32 → BitVec t.width) (f : Shift)
    {x : BitVec f.t.width} {n : BitVec 32}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id amountType f.b s n)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec value f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x n) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read amountType f.b).bind
    fun n => (Sem.write f.t f.dst (value f.t x n)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Shift

end LogicShift

end Instructions

end PTX
