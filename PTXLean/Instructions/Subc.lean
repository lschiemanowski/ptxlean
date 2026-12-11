module

public import PTXLean.Instructions.Common

/-!
# `sub.cc` and `subc`: subtraction with a borrow (PTX ISA 9.7.2.3, 9.7.2.4)

```
sub.cc.type        d, a, b;     d = a - b;             borrow-out written to CC.CF
subc{.cc}.type     d, a, b;     d = a - (b + CC.CF);   if .cc specified, borrow-out written to CC.CF
  .type = { .u32, .s32, .u64, .s64 }
```

"Instructions `add.cc`, `addc`, `sub.cc`, `subc`, `mad.cc` and `madc` reference an
implicitly specified condition code register (CC) having a single carry flag bit (CC.CF)
holding carry-in/carry-out or borrow-in/borrow-out." "Behavior is the same for unsigned and
signed integers." The borrow out is 1 where what is taken away, `b + CC.CF`, is more than
`a`, as unsigned numbers.

## The flag is one of a subtraction

The carry flag is the thread's (`Thread.carry`), with no value until an instruction
writes it and none again after a call, as for `add.cc` and `addc`
(`Instructions/Addc.lean`, which says why reading a flag with no value is a restriction of
the model). The spec has one flag for additions and subtractions. On an RTX 5090 the two do
not agree about it: the flag of a subtraction is kept the other way round, set when there
is no borrow, so `addc` after `sub.cc`, and `subc` after `add.cc`, do not give what the
formulas of the spec give (`docs/deviations.md`, D15; `scripts/probes/carry.py`, and
`scripts/probes/sub-cc.py` for every case of its grid). Among themselves `sub.cc` and
`subc` give what the formulas give.

So the flag remembers which kind of instruction wrote it (`FlagKind`). `sub.cc` and
`subc.cc` write it as the borrow of a subtraction, `subc` reads it as one, and a `subc`
that finds the carry of an addition has no meaning in the model (`unsupported`), as an
`addc` that finds the borrow of a subtraction has none. Which bit the device keeps is not
modelled: it cannot be seen without mixing the two. So what `sub.cc` writes is what the
section says, "borrow-out written to CC.CF", as `subc` reads it; that the device keeps it
the other way round is seen only by `addc`, which the model refuses there.

## `sub.cc` (9.7.2.3): what is defined, and how it was checked

| Form | | Checked |
|---|---|---|
| `sub.cc.u32`, `sub.cc.s32`, `sub.cc.u64`, `sub.cc.s64` | defined: `d` is `a` less `b` in the bits of the type (`value` with no borrow in), and the flag the borrow out of it, 1 where `b` is more than `a` as unsigned numbers (`borrow`), written as the flag of a subtraction; the flag before is not read ("`d = a - b;`") | the device: random programs for the four types, each `sub.cc` followed by a `subc.u32 r, 0, 0` that copies the borrow into a register (compared at the end of the program, so a copy that a later instruction overwrites is not), one time in three with an integer `add`, `sub`, `mul` or `mad` between; `scripts/probes/sub-cc.py`, 996 cases, each run with a borrow and with none before (set by `sub.cc.u32`), so 1,992 runs at `-O0` and again at `-O3`: every pair of thirteen values for each type, constants (negative, wider than the type, `WARP_SZ`), registers of every integer type of the width in each place, guards, each source in each component of two vector registers of the width, written by `mov` and by a vector load, the destination in each component without a guard and under a true and a false one, the destination as each source; the borrow is read by `subc.u32 r, 0, 0` after each case. The `-O0` cases in which the instruction is executed and the form is defined are recorded in `Tests/Instructions/SubCcVectors.lean` (812 rows); the cases under a false guard and at `-O3` are compared with the section by the probe only |
| the flag of a subtraction across other instructions, a guard that fails, a branch, and the example of the section | other instructions, and an instruction of 9.7.2 whose guard fails, leave the flag. `scripts/probes/borrow.py` sets the flag (a borrow, and in a second part none), runs a group of instructions that do not belong to 9.7.2, and reads the flag after the group: a 64-bit `sub` alone; `sub.u64`, `mul.wide.u32`, `mad.lo.u32`, `mul.hi.u32` and `sub.u32` together; `setp`, `selp` and `setp` together; `shl.b64`, `shr.u64` and two `cvt` together. It does not read the flag after each of a group alone. Also a branch not taken, a `subc.cc` whose guard fails, and the example of the section under a guard that holds and one that does not; and in `scripts/probes/carry.py`, a `mov` and an `add` between, a `sub.cc` whose guard fails, a branch taken, `.u64` and `.s32` | the device: `scripts/probes/borrow.py` and `scripts/probes/carry.py`, and the same kernels, with the same initial values, in the model (`Tests/Instructions/Subc.lean`) |
| what `addc` reads after `sub.cc` | not defined (`unsupported`, D15): on the device `addc` adds 1 where `sub.cc` left no borrow and 0 where it left one | the device: `scripts/probes/sub-cc.py` checks D15 in each of its cases, at `-O0` and `-O3`, by an `addc.u32 r, 0, 0` after the `subc` that reads the borrow; `scripts/probes/carry.py` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for every instruction: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). For `sub.cc` the device does what the spec says there, with each type, a guard that holds and one that does not, every component of two vector registers of the width, and a borrow and none before | the probe |
| the bit bucket `_` as destination (`sub.cc.u32 _, a, b`) | invalid: 9.2 of the spec allows `_` as a destination, but `ptxas` refuses it for `sub.cc`, and where `ptxas` is narrower than the spec the decoder follows `ptxas` | `ptxas` (probe `sub-cc-bucket`) |
| `.cc` after the type, `.cc` twice, `.sat`, a rounding modifier, a type other than the four (`.u16`, `.b32`, `.f32`), no type, two types, two or four operands, a special register, a predicate or a register of another width as an operand | invalid: not in the syntax of the section; `ptxas` takes `.cc` after the type and twice (and `.pred` as a modifier, a function name and a variable with an offset as a source), and the decoder refuses them (`STRICTER`, `units/9.7.2.3.marks`). `.cc` after the type is refused for `subc` too (`subc.u32.cc`), whose syntax is `subc{.cc}.type` | `ptxas` (`scripts/probes/instructions.sh`, `scripts/sweep.py`) |

Feature rows: "64-bit `sub.cc` introduced in PTX ISA version 4.3", and it "requires `sm_20`
or higher" (`wideFeature`); 32-bit `sub.cc` is from PTX 1.2 on every target, before the
versions of the project, and has none.

**For `subc` (9.7.2.4).** What the two sections share is in this file and is used by both:
the form, the decoder, the difference and the borrow with a borrow in (`value`, `borrow`)
and what the program does (`exec`). The forms of `subc` are defined here too, and their unit
is the next one.

Plain `sub` is integer `sub` (`Instructions/Sub.lean`, 9.7.1.2).

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`,
`scripts/sweep.py`), and what a thread computes with an RTX 5090
(`scripts/probes/carry.py`, `scripts/probes/borrow.py`, `scripts/probes/sub-cc.py` and
`lake exe instrfuzz`).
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
  -- `sub.cc.type` and `subc{.cc}.type`: `.cc` comes first. `ptxas` takes it after the type
  -- too; the decoder follows the syntax of the sections (`STRICTER`).
  else if cc == 1 && i.mods.head? != some "cc" then invalid "sub.cc, subc: .cc comes before the type"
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
