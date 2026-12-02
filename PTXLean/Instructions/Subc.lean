module

public import PTXLean.Instructions.Common

/-!
# `sub.cc` and `subc`: subtraction with a borrow (PTX ISA 9.7.2.3, 9.7.2.4)

```
sub.cc.type        d, a, b;     d = a - b;             borrow-out written to CC.CF
subc{.cc}.type     d, a, b;     d = a - (b + CC.CF);   if .cc specified, borrow-out written to CC.CF
  .type = { .u32, .s32, .u64, .s64 }
```

"Behavior is the same for unsigned and signed integers." The borrow out is 1 where what is
taken away, `b + CC.CF`, is more than `a`, as unsigned numbers.

## The flag is one of a subtraction

The carry flag is the thread's (`Thread.carry`), with no value until an instruction
writes it and none again after a call, as for `add.cc` and `addc`
(`Instructions/Addc.lean`). The spec has one flag for additions and subtractions. On an
RTX 5090 the two do not agree about it: the flag of a subtraction is kept the other way
round, set when there is no borrow, so `addc` after `sub.cc`, and `subc` after `add.cc`,
do not give what the formulas of the spec give (`docs/deviations.md`, D15;
`scripts/probes/carry.py`). Among themselves `sub.cc` and `subc` give what the formulas
give.

So the flag remembers which kind of instruction wrote it (`FlagKind`). `sub.cc` and
`subc.cc` write it as the borrow of a subtraction, `subc` reads it as one, and a `subc`
that finds the carry of an addition has no meaning in the model (`unsupported`), as an
`addc` that finds the borrow of a subtraction has none. Which bit the device keeps is not
modelled: it cannot be seen without mixing the two.

Plain `sub` is not defined yet.

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`),
and what a thread computes with an RTX 5090 (`scripts/probes/carry.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Subc

/-- `sub.cc.t dst, a, b` or `subc{.cc}.t dst, a, b`. -/
structure Form where
  t        : DataType
  /-- The instruction is `subc`: it subtracts the carry flag too. -/
  borrowIn  : Bool
  /-- `.cc`: it writes the carry flag. -/
  borrowOut : Bool
  dst      : LAtom
  a        : LAtom
  b        : LAtom
deriving DecidableEq, Repr

def types : List DataType := [.u32, .s32, .u64, .s64]

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- The instruction is one of these: `subc`, or a `sub` with `.cc`. -/
def claims (i : LInstr) : Bool := i.opcode == "subc" || (i.opcode == "sub" && i.mods.contains "cc")

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let cc := (i.mods.filter (· == "cc")).length
  if cc > 1 then invalid "sub.cc, subc: a modifier twice"
  else
    match i.mods.filter (· != "cc"), i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "sub.cc, subc: not a type"
      | some t =>
        if !types.contains t then invalid "sub.cc, subc: a type the instruction does not have"
        else if !(isRegister dst && isValue a && isValue b &&
            Sem.canWrite t dst && Sem.canRead t a && Sem.canRead t b) then
          invalid "sub.cc, subc: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "sub.cc, subc: a guarded write to a component of a vector register"
        else .ok ⟨t, i.opcode == "subc", cc == 1, dst, a, b⟩
    | _, _ =>
      invalid "sub.cc, subc: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "64-bit `sub.cc` [and `subc`] introduced in PTX ISA version 4.3", and they require
`sm_20` or higher. -/
def wideFeature : Feature := ⟨"64-bit sub.cc and subc"⟩

def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.t.width == 64 then [wideFeature] else [])

/-- The difference, in the bits of the type: `a - (b + CC.CF)`. -/
def value (f : Form) (x y : BitVec f.t.width) (bin : Bool) : BitVec f.t.width :=
  x - (y + BitVec.ofNat _ bin.toNat)

/-- The borrow out of the difference: what is taken away is more than what it is taken
from. -/
def borrow (f : Form) (x y : BitVec f.t.width) (bin : Bool) : Bool :=
  decide (x.toNat < y.toNat + bin.toNat)

/-- What the instruction does: the first source less the second, and less the carry flag
for `subc`, is written to the destination, and with `.cc` the borrow out of it to the
carry flag. The flag is read and written as one of a subtraction (`FlagKind.borrow`). -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (if f.borrowIn then Sem.carry .borrow else Prog.pure false).bind fun bin =>
      (Sem.write f.t f.dst (value f x y bin)).bind fun _ =>
        if f.borrowOut then
          (Sem.setCarry .borrow (borrow f x y bin)).bind fun _ => Prog.pure Control.next
        else Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What the program does -/

section Laws

variable {d : Decls} {id : ThreadId} {s : Exec} {fr : Frame} {rest : List Frame}

/-- The borrow the instruction takes away is `bin`: for `subc` the thread has that flag,
written by a subtraction, and for `sub.cc` there is none. -/
def BorrowIn (f : Form) (s : Exec) (id : ThreadId) (bin : Bool) : Prop :=
  if f.borrowIn then Step.Carry s id .borrow bin else bin = false

/-- It is so where a step begins. -/
theorem BorrowIn.enter {f : Form} {bin : Bool} {id' : ThreadId} (h : BorrowIn f s id bin) :
    BorrowIn f (Step.enter id' s) id bin := by
  unfold BorrowIn at h ⊢
  split
  · next hc => rw [if_pos hc] at h; exact h.enter
  · next hc => rw [if_neg hc] at h; exact h

/-- The first part of the program: the sources and the flag are read. -/
theorem behaves_exec_iff (f : Form) {x y : BitVec f.t.width} {bin : Bool}
    (h : Step.InCall s id fr rest) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : BorrowIn f s id bin)
    (out : Except Failure (Control × Exec)) :
    Interp.Behaves d id (exec f) s out ↔
      Interp.Behaves d id ((Sem.write f.t f.dst (value f x y bin)).bind fun _ =>
        if f.borrowOut then
          (Sem.setCarry .borrow (borrow f x y bin)).bind fun _ => Prog.pure Control.next
        else Prog.pure Control.next) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold BorrowIn at hc
  cases hbi : f.borrowIn with
  | true =>
    rw [hbi] at hc
    simp only [↓reduceIte] at hc ⊢
    exact h.behaves_carry_bind hc _ out
  | false =>
    rw [hbi] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hc]
    rfl

/-- **What `subc` without `.cc` does.** The destination register is set to the difference,
and nothing else changes: the flag is read and left. -/
theorem behaves_exec (f : Form) {x y : BitVec f.t.width} {bin : Bool} {r : RegRef}
    (hco : f.borrowOut = false) (hdst : f.dst = .reg r none)
    (h : Step.InCall s id fr rest) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : BorrowIn f s id bin)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t (.reg r none) (value f x y bin) s)) := by
  rw [behaves_exec_iff f h ha hb hc, hw.behaves_bind, hco, hdst]
  exact Interp.behaves_pure _ _

/-- **What `sub.cc` and `subc.cc` do.** The destination register is set to the difference
and the carry flag to the borrow out of it. -/
theorem behaves_exec_cc (f : Form) {x y : BitVec f.t.width} {bin : Bool} {r : RegRef}
    (hco : f.borrowOut = true) (hdst : f.dst = .reg r none)
    (h : Step.InCall s id fr rest) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : BorrowIn f s id bin)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Step.carried id .borrow (borrow f x y bin)
        (Interp.setDest id f.t (.reg r none) (value f x y bin) s))) := by
  rw [behaves_exec_iff f h ha hb hc, hw.behaves_bind, hco, hdst]
  simp only [↓reduceIte]
  exact ((h.setDest_reg f.t r (value f x y bin)).behaves_setCarry_bind _ _ _ _).mpr
    (Interp.behaves_pure _ _)

end Laws

end Subc

end Instructions

end PTX
