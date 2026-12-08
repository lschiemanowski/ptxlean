module

public import PTXLean.Instructions.IntArith

/-!
# What integer `div` and `rem` share (9.7.1.9, 9.7.1.10)

```
div.type  d, a, b;     .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
rem.type  d, a, b;
```

The two instructions have one form, `op.type d, a, b`, with the six integer types of the
group (`IntArith.types`), and the same two cases whose result the text does not determine.
What they share is written here once, so that the file of each names only its operation:
`Instructions/DivInt.lean` gives `div` the quotient. It was written with integer `div`
(9.7.1.9), and only `div` uses it so far.

* `Form`: the type and the three operands.
* `parse` and `decode`: the form of an instruction with the opcode `opcode`: one modifier,
  a type of `IntArith.types`, and three operands checked by `IntArith.operands` (a
  destination and two sources of the type; under a guard a component of a vector register
  is not a destination that is defined, `docs/deviations.md`, D1). And one rule that
  follows `ptxas`, which is narrower than the text: with a 64-bit type no operand is a
  component of a vector register (`wideComponent`). `ptxas` gives `div` and `rem` of a
  64-bit type to a subroutine of its own, into which it copies the operands as they are
  written, and fails on the component there ("Parsing error near '.y': syntax error", in a
  file it calls `<builtin>`), for the destination and for either source, with `.u64`,
  `.s64`, `.b64` registers, with a guard or without; with the 16- and 32-bit types it
  takes a component. Seen for `div` and for `rem` (CUDA 13.2, `sm_120`,
  `scripts/probes/instructions.sh`).
* `overflows` and `determined`: the split. The text determines the result where the
  divisor is not zero and the pair is not the smallest number of a signed type and -1.
  "Division by zero yields an unspecified, machine-specific value" (the Notes of both
  sections), and of the smallest signed number divided by -1, whose quotient `2^(n-1)` is
  no value of the type, `div` says nothing. That the second case is the oracle's too is a
  decision taken with the unit of `div`, and not a sentence of the spec.
* `exec`: the program for an operation `value`: the two sources are read with the type;
  where the result is determined the destination is written with `value`, and otherwise
  with a value of the type the oracle is asked for (`Sem.choose`), of which nothing more is
  said. So the model leaves open what the text leaves open, and a program in which a
  division by zero happens has one behaviour for each answer of the oracle.
* `behaves_determined` and `behaves_open`: what the program does in the two cases.

**What was observed** of `ptxas` and of the device was observed for `div`, and the header
of `DivInt.lean` says it. The file of `rem` checks for its own instruction what it uses:
that `ptxas` takes the forms this decoder takes, and what the device gives in the two
cases (for the smallest signed number and -1 the remainder is 0, a value of the type, so
whether that pair is open for `rem` is for its unit to say: `determined` names it for
both).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace DivRem

open IntArith

/-- `op.t dst, a, b` -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- A component of a vector register. -/
def isComponent : LAtom → Bool
  | .reg _ (some _) => true
  | _               => false

/-- With a 64-bit type an operand is a component of a vector register, which `ptxas` does
not take as an operand of `div` and `rem`. -/
def wideComponent (t : DataType) (ops : List LAtom) : Bool :=
  t.width == 64 && ops.any isComponent

/-- Which form an instruction `opcode` is: one modifier, a type of the group, and three
operands. -/
def parse (opcode : String) (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b] =>
    match i.mods with
    | [name] =>
      match DataType.ofName? name with
      | some t =>
        if !types.contains t then invalid (opcode ++ ": a type the instruction does not have")
        else if wideComponent t [dst, a, b] then
          invalid (opcode ++ ": with a 64-bit type ptxas takes no component of a vector register")
        else
          (operands opcode t t i.guarded dst [a, b]).bind fun _ => .ok ⟨t, dst, a, b⟩
      | none => invalid (opcode ++ ": a type is expected")
    | _ => invalid (opcode ++ ": one modifier, the type, is expected")
  | _ => invalid (opcode ++ ": three operands, a register and two values, are expected")

def decode (opcode : String) (i : LInstr) : Except DecodeError Form :=
  (parse opcode i).bind (checked Form.typed)

/-- What the form needs to be available: its type. Both instructions are "introduced in PTX
ISA version 1.0" and "supported on all target architectures". -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The smallest number of a signed type, and -1: the quotient `2^(n-1)` is no value of
the type. -/
def overflows (t : DataType) (x y : BitVec t.width) : Bool :=
  t.elem.isSignedInt && x.toInt == -2 ^ (t.width - 1) && y.toInt == -1

/-- The text determines the result: the divisor is not zero, and the two are not the
smallest signed number and -1. -/
def determined (t : DataType) (x y : BitVec t.width) : Bool :=
  y != 0 && !overflows t x y

/-- What is written for the sources `x` and `y`: `value` where the result is determined,
else a value of the type that the oracle chooses. -/
def result (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (t : DataType) (dst : LAtom) (x y : BitVec t.width) : Prog Eff Unit :=
  if determined t x y then Sem.write t dst (value t x y)
  else (Sem.choose (.bits t.width)).bind fun v => Sem.write t dst v

/-- The program of `op.t d, a, b` whose operation is `value`. -/
def exec (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (result value f.t f.dst x y).bind fun _ => Prog.pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {opcode : String} {i : LInstr} {f : Form}
    (h : decode opcode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

variable {d : Decls} {id : ThreadId} {s : Exec}

/-- **Where the text determines the result**: if the sources read as `x` and `y`, the
divisor is not zero and the pair is not the smallest signed number and -1, and the
destination can be written, the program has one behaviour: the destination is set to
`value` of the two, nothing else changes, and control goes on to the next instruction.
The oracle is not asked. -/
theorem behaves_determined (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : determined f.t x y = true) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec value f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x y) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hdet, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where it does not**: if the sources read as `x` and `y` and the divisor is zero or
the pair is the smallest signed number and -1, the oracle is asked for `t.width` bits, and
with its answer `v` the program has one behaviour: the destination is set to `v`, with
that answer used up, nothing else changes, and control goes on to the next instruction.
Any answer is one the question permits. -/
theorem behaves_open (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) {x y v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : determined f.t x y = false)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec value f) s
      (.ok (.next, Interp.setDest id f.t f.dst v s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hdet, Bool.false_eq_true, ↓reduceIte]
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask trivial,
    (hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

end DivRem

end Instructions

end PTX
