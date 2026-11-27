module

public import PTXLean.Core
public import PTXLean.Instructions
public import Tests.Instructions.Common

/-!
# The laws of `mov`, `add` and `fma`, applied

The laws about instructions (`Mov.behaves_exec`, `Add.behaves_exec`, `Fma.behaves_exec`,
`Fma.behaves_exec_nan`) and the lift to a
step (`Step.behaves_next`, `PTXLean/Core/Logic`) are stated for any state. Here they are
applied to a linked kernel on a machine, to see that they can be: that their hypotheses
are facts one can establish about a concrete state, and that the state they give is the
one the step function computes.

Each step is a theorem of the form "the step behaves with `out` exactly if `out` is this
state". Nothing in the two proofs evaluates the step; what is evaluated are the
hypotheses (the thread is at this statement, the register is declared, the register
holds 5). They are stated for the state before the step and carried to where the program
runs (`Interp.Reads.enter`, `Interp.Writes.enter`).
-/

@[expose] public section

namespace PTX.Tests.Instructions.Laws

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

/-- The kernel:

```
.reg .u32 %a;  .reg .u32 %b;
0  mov.u32 %a, 5
1  add.u32 %b, %a, %a
2  ret
``` -/
def body : List Stmt :=
  [reg u32 "%a", reg u32 "%b",
   ins "mov" ["u32"] [r "%a", n 5],
   ins "add" ["u32"] [r "%b", r "%a", r "%a"], ret]

/-- The kernel, linked and decoded. -/
def linked : Option (LModule IForm) :=
  (link PTX.Instructions.decoder (modOf [kernel body])).toOption

def m : LModule IForm := linked.get (by decide +kernel)

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

/-- One thread, at the first instruction, with no register written. -/
def M0 : Machine :=
  (Machine.init m launch { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

def s0 : Exec := ⟨M0, []⟩
def id0 : ThreadId := ⟨0, 0⟩
def rA : RegRef := ⟨0, ⟨u32, 1⟩⟩
def rB : RegRef := ⟨1, ⟨u32, 1⟩⟩

def st0 : LStmt IForm := (Step.stmt? m s0.machine id0).get (by decide +kernel)
def d0 : Decls := (Interp.decls? m s0.machine id0).get (by decide +kernel)
def th0 : Thread := (s0.machine.thread? id0).get (by decide +kernel)
def f0 : PTX.Instructions.Mov.Form := ⟨u32, .reg rA none, .imm (.s64 5)⟩

/-- The state after the `mov`, as the law gives it. -/
def s1 : Exec :=
  Interp.setThread id0 ((th0.writeReg rA (u32.widen _ (5 : BitVec u32.width))).modifyTop (·.advance))
    (Interp.setDest id0 u32 (.reg rA none) (5 : BitVec u32.width) (Step.enter id0 s0))

/-- **The step at `mov.u32 %a, 5`**, from the law of `mov`: it has one outcome, `s1`. Every
hypothesis of the law is a fact about this state that is decided by evaluation. -/
theorem step0 (out : Except Failure Exec) :
    Step.Behaves semantics m id0 s0 out ↔ out = .ok s1 := by
  have hat : Step.At m id0 s0 st0 d0 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  -- What is known of the operands, in the state before the step.
  have hth : Interp.thread id0 s0 = .ok th0 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have hr : Interp.Reads d0 id0 f0.t f0.src s0 (5 : BitVec u32.width) .legacy :=
    Interp.reads_imm (by decide +kernel)
  have hw : Interp.Writes d0 id0 f0.t f0.dst s0 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : st0.form = .mov f0 := by decide +kernel
  have hp : Interp.Behaves d0 id0 (Step.program semantics st0) (Step.enter id0 s0)
      (.ok (.next, Interp.setDest id0 u32 (.reg rA none) (5 : BitVec u32.width)
        (Step.enter id0 s0))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Mov.behaves_exec f0 hr.enter hw.enter
  exact Step.behaves_next hat hp
    (Interp.thread_setDest_reg _ (by rw [Step.thread_enter]; exact hth)) out

-- In that state `%a` holds 5 and the thread is at the `add`.
example : (s1.machine.thread? id0).bind (·.readReg rA) = some 5 := by decide +kernel
example : ((s1.machine.thread? id0).bind (·.top?)).map (·.pc) = some 1 := by decide +kernel
-- The law and the evaluator agree: the step function gives the same state.
example : (Step.thread semantics m id0 s0).toOption = some s1 := by decide +kernel

/-! The `add` from there. -/

def st1 : LStmt IForm := (Step.stmt? m s1.machine id0).get (by decide +kernel)
def d1 : Decls := (Interp.decls? m s1.machine id0).get (by decide +kernel)
def th1 : Thread := (s1.machine.thread? id0).get (by decide +kernel)
def f1 : PTX.Instructions.Add.Form := ⟨u32, false, .reg rB none, .reg rA none, .reg rA none⟩

/-- The state after the `add`, as the law gives it. -/
def s2 : Exec :=
  Interp.setThread id0
    ((th1.writeReg rB (u32.widen _ (10 : BitVec u32.width))).modifyTop (·.advance))
    (Interp.setDest id0 u32 (.reg rB none) (10 : BitVec u32.width) (Step.enter id0 s1))

/-- **The step at `add.u32 %b, %a, %a`**, from the law of `add`: both sources read as 5,
and the one outcome is `s2`. -/
theorem step1 (out : Except Failure Exec) :
    Step.Behaves semantics m id0 s1 out ↔ out = .ok s2 := by
  have hat : Step.At m id0 s1 st1 d1 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 s1 = .ok th1 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads d1 id0 f1.t f1.a s1 (5 : BitVec u32.width) :=
    Interp.reads_reg (r := rA) (t := u32) (v := (5 : BitVec rA.type.width)) (by decide)
      (by decide) (by decide +kernel) hth (by decide +kernel)
  have hw : Interp.Writes d1 id0 f1.t f1.dst s1 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : st1.form = .add f1 := by decide +kernel
  have hsum : PTX.Instructions.Add.value f1 (5 : BitVec u32.width) (5 : BitVec u32.width) =
      (10 : BitVec u32.width) := rfl
  have hp : Interp.Behaves d1 id0 (Step.program semantics st1) (Step.enter id0 s1)
      (.ok (.next, Interp.setDest id0 f1.t f1.dst
        (PTX.Instructions.Add.value f1 (5 : BitVec u32.width) (5 : BitVec u32.width))
        (Step.enter id0 s1))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Add.behaves_exec f1 ha.enter ha.enter hw.enter
  rw [hsum] at hp
  exact Step.behaves_next hat hp
    (Interp.thread_setDest_reg _ (by rw [Step.thread_enter]; exact hth)) out

example : (s2.machine.thread? id0).bind (·.readReg rB) = some 10 := by decide +kernel
example : (s2.machine.thread? id0).bind (·.readReg rA) = some 5 := by decide +kernel

/-! A component of a special register, as `mov.u32 %a, %tid.x` reads it: this thread is
the first of its CTA, so `%tid.x` reads as 0. -/

example : Interp.Reads d0 id0 u32 (.sreg .tid (some 0)) s0
    (u32.narrow (SpecialReg.tid.type.component (0 : BitVec SpecialReg.tid.type.width) 0))
    .legacy :=
  Interp.reads_sreg_comp (th := th0) (by decide) (by decide)
    (Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)) (by decide +kernel)

/-! ## `fma`: a number, and a NaN the oracle chooses -/

/-- The kernel:

```
.reg .f32 %a, %b, %z, %d, %e;
0  mov.f32 %a, 1.0
1  mov.f32 %b, +inf
2  mov.f32 %z, 0.0
3  fma.rn.f32 %d, %a, %a, %a   // 1 * 1 + 1
4  fma.rn.f32 %e, %b, %z, %a   // infinity times zero: a NaN
5  ret
``` -/
def fbody : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%z", reg f32 "%d", reg f32 "%e",
   ins "mov" ["f32"] [r "%a", .const (.f32Bits 0x3f800000)],
   ins "mov" ["f32"] [r "%b", .const (.f32Bits 0x7f800000)],
   ins "mov" ["f32"] [r "%z", .const (.f32Bits 0)],
   ins "fma" ["rn", "f32"] [r "%d", r "%a", r "%a", r "%a"],
   ins "fma" ["rn", "f32"] [r "%e", r "%b", r "%z", r "%a"], ret]

def fm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel fbody])).toOption).get (by decide +kernel)

def fM0 : Machine :=
  (Machine.init fm launch { shared := [[]], frames := [[[]]] }).get (by decide +kernel)

/-- `k` steps of the thread, by the step function. -/
def fsteps : Nat → Exec → Option Exec
  | 0, s     => some s
  | k + 1, s => (Step.thread semantics fm id0 s).toOption.bind (fsteps k)

/-- The state after the three `mov`s, with two answers of the oracle left. -/
def t3 : Exec := (fsteps 3 ⟨fM0, [0x7fffffff, 7]⟩).get (by decide +kernel)

def rFa : RegRef := ⟨0, ⟨f32, 1⟩⟩
def rFb : RegRef := ⟨1, ⟨f32, 1⟩⟩
def rFz : RegRef := ⟨2, ⟨f32, 1⟩⟩
def rFd : RegRef := ⟨3, ⟨f32, 1⟩⟩
def rFe : RegRef := ⟨4, ⟨f32, 1⟩⟩

def fst3 : LStmt IForm := (Step.stmt? fm t3.machine id0).get (by decide +kernel)
def fd3 : Decls := (Interp.decls? fm t3.machine id0).get (by decide +kernel)
def fth3 : Thread := (t3.machine.thread? id0).get (by decide +kernel)
def ff3 : PTX.Instructions.Fma.Form :=
  { rnd := .rn, ftz := false, sat := false, t := f32, dst := .reg rFd none,
    a := .reg rFa none, b := .reg rFa none, c := .reg rFa none }

/-- The bits of 1.0 and 2.0 in single precision. -/
def one : BitVec f32.width := 0x3f800000
def two : BitVec f32.width := BitVec.ofNat _ 0x40000000

/-- The state after the first `fma`, as the law gives it: `%d` holds 2.0. -/
def t4 : Exec :=
  Interp.setThread id0 ((fth3.writeReg rFd (f32.widen _ two)).modifyTop (·.advance))
    (Interp.setDest id0 f32 (.reg rFd none) two (Step.enter id0 t3))

/-- **The step at `fma.rn.f32 %d, %a, %a, %a`**, from the law of `fma` for a result that
is not a NaN: one outcome, with the encoding of the value in `%d`. The oracle is not
asked. -/
theorem fstep3 (out : Except Failure Exec) :
    Step.Behaves semantics fm id0 t3 out ↔ out = .ok t4 := by
  have hat : Step.At fm id0 t3 fst3 fd3 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 t3 = .ok fth3 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads fd3 id0 ff3.t ff3.a t3 one :=
    Interp.reads_reg (r := rFa) (t := f32) (v := (0x3f800000 : BitVec rFa.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hw : Interp.Writes fd3 id0 ff3.t ff3.dst t3 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : fst3.form = .fma ff3 := by decide +kernel
  have hv : PTX.Instructions.Fma.value ff3 one one one ≠ .nan := by decide +kernel
  have hn : FloatFormat.binary32.encode? (PTX.Instructions.Fma.value ff3 one one one) =
      some 0x40000000 := by decide +kernel
  have hp : Interp.Behaves fd3 id0 (Step.program semantics fst3) (Step.enter id0 t3)
      (.ok (.next, Interp.setDest id0 ff3.t ff3.dst two (Step.enter id0 t3))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Fma.behaves_exec ff3 (fmt := .binary32) rfl ha.enter ha.enter
      ha.enter hw.enter hv hn
  exact Step.behaves_next hat hp
    (Interp.thread_setDest_reg _ (by rw [Step.thread_enter]; exact hth)) out

example : (t4.machine.thread? id0).bind (·.readReg rFd) = some 0x40000000 := by decide +kernel
example : t4.oracle = [0x7fffffff, 7] := by decide +kernel
example : (Step.thread semantics fm id0 t3).toOption = some t4 := by decide +kernel

/-! The second `fma` has a NaN as value, and the oracle is asked. -/

def fst4 : LStmt IForm := (Step.stmt? fm t4.machine id0).get (by decide +kernel)
def fd4 : Decls := (Interp.decls? fm t4.machine id0).get (by decide +kernel)
def fth4 : Thread := (t4.machine.thread? id0).get (by decide +kernel)
def ff4 : PTX.Instructions.Fma.Form :=
  { rnd := .rn, ftz := false, sat := false, t := f32, dst := .reg rFe none,
    a := .reg rFb none, b := .reg rFz none, c := .reg rFa none }

/-- The answer of the oracle: the NaN an RTX 5090 gives. -/
def nan : BitVec f32.width := 0x7fffffff

/-- The state before the second `fma`, with the first answer used up. -/
def t4' : Exec := { t4 with oracle := [7] }

/-- The state after the second `fma`, as the law gives it: `%e` holds the answer. -/
def t5 : Exec :=
  Interp.setThread id0 ((fth4.writeReg rFe (f32.widen _ nan)).modifyTop (·.advance))
    (Interp.setDest id0 f32 (.reg rFe none) nan (Step.enter id0 t4'))

/-- **The step at `fma.rn.f32 %e, %b, %z, %a`**, from the law of `fma` for a NaN: the
oracle's next answer is a NaN of the type, so the step has one outcome, with that answer
in `%e` and used up. -/
theorem fstep4 (out : Except Failure Exec) :
    Step.Behaves semantics fm id0 t4 out ↔ out = .ok t5 := by
  have hat : Step.At fm id0 t4 fst4 fd4 :=
    ⟨(Option.some_get _).symm, by decide +kernel, (Option.some_get _).symm⟩
  have hth : Interp.thread id0 t4 = .ok fth4 :=
    Interp.thread_of_thread? (Option.some_get _).symm (by decide +kernel)
  have ha : Interp.Reads fd4 id0 ff4.t ff4.a t4 (0x7f800000 : BitVec f32.width) :=
    Interp.reads_reg (r := rFb) (t := f32) (v := (0x7f800000 : BitVec rFb.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hb : Interp.Reads fd4 id0 ff4.t ff4.b t4 (0 : BitVec f32.width) :=
    Interp.reads_reg (r := rFz) (t := f32) (v := (0 : BitVec rFz.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hc : Interp.Reads fd4 id0 ff4.t ff4.c t4 one :=
    Interp.reads_reg (r := rFa) (t := f32) (v := (0x3f800000 : BitVec rFa.type.width))
      (by decide) (by decide) (by decide +kernel) hth (by decide +kernel)
  have hw : Interp.Writes fd4 id0 ff4.t ff4.dst t4 :=
    Interp.writes_reg (by decide) (by decide) (by decide +kernel) hth
  have hform : fst4.form = .fma ff4 := by decide +kernel
  have hv : PTX.Instructions.Fma.value ff4 (0x7f800000 : BitVec f32.width)
      (0 : BitVec f32.width) one = .nan := by decide +kernel
  have hask : Interp.ask (.bits f32.width) t4 = .ok (nan, t4') :=
    Interp.ask_cons (n := 0x7fffffff) (rest := [7]) (by decide +kernel) rfl
  have hnan : PTX.Instructions.isNaNBits ff4.t nan = true := by decide +kernel
  have hp : Interp.Behaves fd4 id0 (Step.program semantics fst4) (Step.enter id0 t4)
      (.ok (.next, Interp.setDest id0 ff4.t ff4.dst nan (Step.enter id0 t4'))) := by
    rw [Step.program_of_guard_none (by decide +kernel), hform]
    exact PTX.Instructions.Fma.behaves_exec_nan ff4 (fmt := .binary32) rfl ha.enter hb.enter
      hc.enter hw.enter hv (Step.ask_enter hask) hnan
  have hth' : Interp.thread id0 (Step.enter id0 t4') = .ok fth4 := by
    rw [Step.thread_enter]; exact hth
  exact Step.behaves_next hat hp (Interp.thread_setDest_reg _ hth') out

example : (t5.machine.thread? id0).bind (·.readReg rFe) = some 0x7fffffff := by decide +kernel
example : t5.oracle = [7] := by decide +kernel
example : (Step.thread semantics fm id0 t4).toOption = some t5 := by decide +kernel

end PTX.Tests.Instructions.Laws
