module

public import PTXLean.Instructions.IntArith

/-!
# What integer `div` and `rem` share (9.7.1.9, 9.7.1.10)

```
div.type  d, a, b;     .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
rem.type  d, a, b;
```

The two instructions have one form, `op.type d, a, b`, with the six integer types of the
group (`IntArith.types`), and the same cases whose result the text does not give. What they
share is written here once, so that the file of each names only its operation:
`Instructions/DivInt.lean` gives `div` the quotient, and `Instructions/RemInt.lean` gives
`rem` the remainder. It was written with integer `div` (9.7.1.9); integer `rem` (9.7.1.10)
added the case of an operation with two candidate results (`execEither`), and changed
nothing that `div` uses.

* `Form`: the type and the three operands.
* `parse` and `decode`: the form of an instruction with the opcode `opcode`: one modifier,
  a type of `IntArith.types`, and three operands checked by `IntArith.operands` (a
  destination and two sources of the type; under a guard a component of a vector register
  is not a destination that is defined, `docs/deviations.md`, D1). And one rule that
  follows `ptxas`, which is narrower than the text: with a 64-bit type no operand is a
  component of a vector register (`wideComponent`). `ptxas` gives `div` and `rem` of a
  64-bit type to a subroutine of its own, into which it copies the operands as they are
  written, and fails on the component there ("Parsing error near '.y': syntax error", in a
  file it calls `<builtin>`), for the destination and for either source, with a guard or
  without, with `.v2 .b64`, `.v2 .u64` and `.v2 .s64` registers; with the 16- and 32-bit
  types it takes a component. Seen for `div` (CUDA 13.2, `sm_120`,
  `scripts/probes/instructions.sh`), and for `rem.u64` and `rem.s64` with a `.v2 .u64`
  register by hand.
* `overflows` and `determined`: the split into three cases.
  - The divisor is not zero, and the pair is not the smallest number of a signed type and
    -1: the text determines the result (`determined`), and the destination is written with
    the operation `value`.
  - A divisor of zero: "Division by zero yields an unspecified, machine-specific value"
    (the Notes of both sections). The oracle is asked for a value of the type
    (`Sem.choose`), of which nothing more is said; a program in which it happens has one
    behaviour for each answer of the oracle.
  - The smallest signed number divided by -1 (`overflows`): the quotient `2^(n-1)` is no
    value of the type. "The semantics are described using C" (9.6), the section gives
    `d = a / b`, and in C a quotient that cannot be represented has no defined behaviour;
    the section makes an exception, an unspecified value, for a divisor of zero only. So
    the program has no defined behaviour (`Sem.undefined`, with a reason that names the
    instruction and the case, `overflowReason`). With `.s16` the semantics of 16-bit code
    is machine-specific (9.6.1): promoted to 32 bits, -32768 / -1 is 32768, which fits, and
    its low half-word is `0x8000`, which the device gives for `div`. The pair is undefined
    for `.s16` too: the reading of a 16-bit data path, which claims nothing about the
    device (`DivInt.lean` says more).
* `exec`: the program of the instruction `opcode` for an operation `value`: the two
  sources are read with the type, and `result` does what the case asks.
* `behaves_determined`, `behaves_byZero` and `behaves_overflow`: what the program does in
  the three cases.
* `resultEither` and `execEither`: the same for an operation the section leaves between two
  candidate results, `value` and `other`. Where the text determines the result, the two
  are compared (`differ`): where they agree that value is written and the oracle is not
  asked; where they differ the oracle is asked for a value of the type that is one of the
  two (`Sem.choose` with that test). A divisor of zero and the smallest signed number and
  -1 are as in `result`. The section of `rem` asks for this: "The behavior for negative
  numbers is machine-dependent and depends on whether divide rounds toward zero or
  negative infinity", and `RemInt.lean` gives the two remainders. `div` passes one
  operation to `exec` for now; a follow-up unit for `div`, decided by the user, makes it
  use `execEither` with the flooring quotient as the second candidate.
* `behaves_agree`, `behaves_either`, `not_behaves_either`, `behaves_either_byZero` and
  `behaves_either_overflow`: what that program does in each case.

**What was observed** of `ptxas` and of the device was observed for each instruction by
its own unit, and the header of `DivInt.lean` and of `RemInt.lean` says it: for both,
`ptxas` takes the forms this decoder takes and refuses the component of a vector register
with a 64-bit type, and the device gives all ones by zero. The pair of the smallest signed
number and -1 is undefined for both instructions: its remainder, 0, is a value of the type,
but in C the remainder of that pair is undefined as well, since the quotient cannot be
represented (`RemInt.lean` says more). The section of `rem` leaves one more thing to the
machine, the sign of a remainder of a negative number, which `execEither` takes as two
candidate results.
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

/-- Why the smallest signed number divided by -1 has no defined behaviour, for the
instruction `opcode`. -/
def overflowReason (opcode : String) : UBReason :=
  .violated (opcode ++ ": the smallest signed number divided by -1, whose quotient is no value of the type")

/-- What is done for the sources `x` and `y`: `value` is written where the result is
determined; by zero a value of the type that the oracle chooses is written; the smallest
signed number and -1 have no defined behaviour. -/
def result (opcode : String)
    (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (t : DataType) (dst : LAtom) (x y : BitVec t.width) : Prog Eff Unit :=
  if determined t x y then Sem.write t dst (value t x y)
  else if y == 0 then (Sem.choose (.bits t.width)).bind fun v => Sem.write t dst v
  else Sem.undefined (overflowReason opcode)

/-- The program of `opcode.t d, a, b` whose operation is `value`. -/
def exec (opcode : String)
    (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (result opcode value f.t f.dst x y).bind fun _ => Prog.pure .next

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
theorem behaves_determined (opcode : String)
    (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : determined f.t x y = true) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec opcode value f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x y) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hdet, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **By zero**: if the sources read as `x` and `0`, the oracle is asked for `t.width`
bits, and with its answer `v` the program has one behaviour: the destination is set to
`v`, with that answer used up, nothing else changes, and control goes on to the next
instruction. Any answer is one the question permits. -/
theorem behaves_byZero (opcode : String)
    (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) {x v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s 0)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec opcode value f) s
      (.ok (.next, Interp.setDest id f.t f.dst v s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [determined, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true]
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask trivial,
    (hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **The smallest signed number divided by -1**: if the sources read as these, the program
has no defined behaviour, for the reason `overflowReason`. -/
theorem behaves_overflow (opcode : String)
    (value : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hov : overflows f.t x y = true) :
    Interp.Behaves d id (exec opcode value f) s (.error (.undefined (overflowReason opcode))) := by
  have hy : (y == 0) = false := by
    simp only [overflows, Bool.and_eq_true, beq_iff_eq] at hov
    simp only [beq_eq_false_iff_ne]
    rintro rfl
    simp at hov
  have hdet : determined f.t x y = false := by simp [determined, hov]
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hdet, hy, Bool.false_eq_true, ↓reduceIte]
  rw [Interp.behaves_bind]
  exact .inr ⟨_, ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩, rfl⟩

/-! ### An operation with two candidate results

Where the section leaves the result between two values, the operation is given as the two
candidates, `value` and `other`. Where they agree there is one result. -/

/-- The two candidate results of the sources `x` and `y` differ. -/
def differ (value other : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (t : DataType) (x y : BitVec t.width) : Bool :=
  value t x y != other t x y

/-- What is done for the sources `x` and `y` where the operation has the two candidate
results `value` and `other`: where the text determines the result and the two agree, it is
written; where they differ, a value the oracle chooses among the two is written; by zero a
value of the type that the oracle chooses is written; the smallest signed number and -1
have no defined behaviour. The oracle is asked anew at each execution, so one program can
get the one candidate once and the other the next time, which a machine with one way of
rounding does not do: the model admits more executions than such a machine has, never
fewer, and a statement that needs two such results to agree is not provable
(`RemInt.lean` says more). -/
def resultEither (opcode : String)
    (value other : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (t : DataType) (dst : LAtom) (x y : BitVec t.width) : Prog Eff Unit :=
  if determined t x y then
    if differ value other t x y then
      (Sem.choose (.bits t.width) fun v => v = value t x y ∨ v = other t x y).bind fun v =>
        Sem.write t dst v
    else Sem.write t dst (value t x y)
  else if y == 0 then (Sem.choose (.bits t.width)).bind fun v => Sem.write t dst v
  else Sem.undefined (overflowReason opcode)

/-- The program of `opcode.t d, a, b` whose operation has the two candidate results `value`
and `other`. -/
def execEither (opcode : String)
    (value other : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)
    (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (resultEither opcode value other f.t f.dst x y).bind fun _ => Prog.pure .next

section Either

variable (opcode : String)
  (value other : (t : DataType) → BitVec t.width → BitVec t.width → BitVec t.width)

/-- **Where the two candidates agree**: if the sources read as `x` and `y`, the text
determines the result, the two candidates are one value, and the destination can be
written, the program has one behaviour: the destination is set to that value, nothing else
changes, and control goes on to the next instruction. The oracle is not asked. -/
theorem behaves_agree (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : determined f.t x y = true) (hagree : differ value other f.t x y = false)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (execEither opcode value other f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x y) s)) := by
  unfold execEither
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold resultEither
  simp only [hdet, hagree, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the two candidates differ**: the oracle is asked for `t.width` bits, and with an
answer `v` that is one of the two the program has one behaviour: the destination is set to
`v`, with that answer used up, nothing else changes, and control goes on to the next
instruction. -/
theorem behaves_either (f : Form) {x y v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : determined f.t x y = true) (hdiff : differ value other f.t x y = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hv : v = value f.t x y ∨ v = other f.t x y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (execEither opcode value other f) s
      (.ok (.next, Interp.setDest id f.t f.dst v s')) := by
  unfold execEither
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold resultEither
  simp only [hdet, hdiff, ↓reduceIte]
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask hv, (hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **Where the two candidates differ, nothing else is a result**: an answer of the oracle
that is neither is no behaviour, whatever follows. -/
theorem not_behaves_either (f : Form) {x y v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : determined f.t x y = true) (hdiff : differ value other f.t x y = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hv : ¬ (v = value f.t x y ∨ v = other f.t x y))
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (execEither opcode value other f) s out := by
  unfold execEither
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold resultEither
  simp only [hdet, hdiff, ↓reduceIte]
  rw [Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask hv _ _

/-- **By zero**, as `behaves_byZero`: the oracle is asked for `t.width` bits, of which
nothing more is said, and with its answer `v` the destination is set to `v`. -/
theorem behaves_either_byZero (f : Form) {x v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s 0)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (execEither opcode value other f) s
      (.ok (.next, Interp.setDest id f.t f.dst v s')) := by
  unfold execEither
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold resultEither
  simp only [determined, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true]
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask trivial,
    (hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **The smallest signed number and -1**, as `behaves_overflow`: no defined behaviour, for
the reason `overflowReason`. -/
theorem behaves_either_overflow (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hov : overflows f.t x y = true) :
    Interp.Behaves d id (execEither opcode value other f) s
      (.error (.undefined (overflowReason opcode))) := by
  have hy : (y == 0) = false := by
    simp only [overflows, Bool.and_eq_true, beq_iff_eq] at hov
    simp only [beq_eq_false_iff_ne]
    rintro rfl
    simp at hov
  have hdet : determined f.t x y = false := by simp [determined, hov]
  unfold execEither
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold resultEither
  simp only [hdet, hy, Bool.false_eq_true, ↓reduceIte]
  rw [Interp.behaves_bind]
  exact .inr ⟨_, ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩, rfl⟩

end Either

end DivRem

end Instructions

end PTX
