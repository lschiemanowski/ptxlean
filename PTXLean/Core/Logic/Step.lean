module

public import PTXLean.Core.Logic.Operand

/-!
# Logic: from a program to a step

A law about an instruction is about its program (`Logic/Operand.lean`). A thread executes
more than that in a step: the kernel fetches the statement, handles its guard, runs the
program, and applies the control result to the thread (`Step.thread`). This file says
once, for every instruction, how a law about the program gives a law about the step.

* `Step.At m id s st d`: thread `id` is about to execute the statement `st`, under the
  declarations `d`.
* `Step.behaves_iff`: if the program of the statement behaves with a control result and a
  state, and the control result applies to the thread, the step has exactly that outcome.
* `Step.behaves_next`: for an instruction that goes on to the next one, the outcome is the
  state the program left, with the thread at the next instruction; `Step.behaves_goNext`
  is the same with that state as a function, `Step.goNext`, of the state the program
  left, and `Step.behaves_goNext_setDest` is the case of an instruction that sets a
  destination, where nothing more is asked than that the thread is at the instruction
  (`At.thread`: such a thread is running).
* The guard: without one the program is that of the form (`program_of_guard_none`); under
  a guard that holds the instruction behaves as without it (`behaves_guarded_of_true`),
  and under one that does not hold it does nothing (`behaves_guarded_of_false`).
* A step begins by marking the CTA as started (`Step.enter`), which changes no thread, no
  declaration and no answer of the oracle (`thread_enter`, `decls?_enter`,
  `oracle_enter`). The program runs from that state, and a caller knows its operands in
  the state before the step. So what is known there is carried over:
  `Interp.Reads.enter` and `Interp.Writes.enter`, `setDest_enter` for the state
  afterwards, and `ask_enter` for an answer of the oracle. They follow from `Step.Enters`: reading an operand and writing a
  destination give the same result from the state with the CTA marked, and the state
  they would have given, with the CTA marked (`enters_read`, `enters_write`). That is
  so for registers and special registers; it is not claimed for memory, where what a
  thread sees of another CTA's shared memory depends on whether that CTA has started.

The outcome is exact: a step has at most one (`Step.behaves_unique`), so these say that
the step does not fail, what state it ends in, and with it everything that did not change.

Not here: steps that stop, steps of several threads, and what holds after several steps
(`Run`).
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id id' : ThreadId}
  {α : Type} {d : Decls}

/-! ## The state a step begins from -/

@[simp] theorem oracle_enter (s : Exec) : (enter id s).oracle = s.oracle := rfl

@[simp] theorem thread?_enter (s : Exec) (id' : ThreadId) :
    (enter id s).machine.thread? id' = s.machine.thread? id' :=
  Machine.thread?_markStarted _ _ _

@[simp] theorem launch_enter (s : Exec) : (enter id s).machine.launch = s.machine.launch := rfl

@[simp] theorem thread_enter (s : Exec) (id' : ThreadId) :
    Interp.thread id' (enter id s) = Interp.thread id' s := by
  simp [Interp.thread]

@[simp] theorem decls?_enter (s : Exec) (id' : ThreadId) :
    Interp.decls? m (enter id s).machine id' = Interp.decls? m s.machine id' := by
  simp [Interp.decls?]

/-! ## Operands where a step begins -/

theorem enter_setThread (t : Thread) (s : Exec) :
    enter id' (Interp.setThread id t s) = Interp.setThread id t (enter id' s) := by
  simp only [enter, Interp.setThread, Machine.markStarted_setThread]

/-- A run commutes with the entry of a step: from the state with the CTA marked it gives
the same result, and the state it would have given, with the CTA marked. -/
def Enters (d : Decls) (id id' : ThreadId) (p : Prog Eff α) (s : Exec) : Prop :=
  Interp.run d id p (enter id' s) = (Interp.run d id p s).map fun r => (r.1, enter id' r.2)

theorem enters_bind_pure {ι : Type} {e : Prog Eff ι} (f : ι → α) {s : Exec}
    (h : Enters d id id' e s) : Enters d id id' (e.bind fun v => .pure (f v)) s := by
  unfold Enters at h ⊢
  rw [Interp.run_bind, Interp.run_bind, h]
  cases Interp.run d id e s <;> rfl

theorem enters_unsupported (what : String) (s : Exec) :
    Enters d id id' (Sem.unsupported what : Prog Eff α) s := by
  unfold Enters Sem.unsupported
  rw [Interp.run_fail, Interp.run_fail]; rfl

theorem enters_readReg (r : RegRef) (s : Exec) : Enters d id id' (Sem.readReg r) s := by
  unfold Enters
  rw [Sem.readReg, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t => simp only [Except.bind]; split <;> rfl
  · rfl

theorem enters_readComp (r : RegRef) (i : Fin r.type.len) (s : Exec) :
    Enters d id id' (Sem.readComp r i) s := by
  unfold Enters
  rw [Sem.readComp, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t => simp only [Except.bind]; split <;> rfl
  · rfl

theorem enters_writeReg (r : RegRef) (v : BitVec r.type.width) (s : Exec) :
    Enters d id id' (Sem.writeReg r v) s := by
  unfold Enters
  rw [Sem.writeReg, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t => simp [Except.bind, Except.map, enter_setThread]
  · rfl

theorem enters_writeComp (r : RegRef) (i : Fin r.type.len) (v : BitVec r.type.base.width)
    (s : Exec) : Enters d id id' (Sem.writeComp r i v) s := by
  unfold Enters
  rw [Sem.writeComp, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t => simp [Except.bind, Except.map, enter_setThread]
  · rfl

theorem enters_sreg (r : SpecialReg) (s : Exec) : Enters d id id' (Sem.sreg r) s := by
  unfold Enters
  rw [Sem.sreg, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter, launch_enter]
  cases Interp.thread id s with
  | error e => rfl
  | ok t =>
    simp only [Except.bind]
    split
    · rfl
    · split
      · simp only [Interp.askBits, Interp.ask, oracle_enter]
        split
        · rfl
        · split <;> rfl
      · rfl

/-- Reading an operand commutes with the entry of a step. -/
theorem enters_read (t : DataType) (a : LAtom) (fit : Fit) (s : Exec) :
    Enters d id id' (Sem.read t a fit) s := by
  unfold Sem.read
  split
  · split
    · exact enters_bind_pure _ (enters_readReg _ _)
    · exact enters_unsupported _ _
  · split
    · exact enters_bind_pure _ (enters_readComp _ _ _)
    · exact enters_unsupported _ _
  · split
    · exact enters_bind_pure _ (enters_sreg _ _)
    · exact enters_unsupported _ _
  · split
    · exact enters_bind_pure _ (enters_sreg _ _)
    · exact enters_unsupported _ _
  · split
    · unfold Enters; rfl
    · exact enters_unsupported _ _
  · split
    · exact enters_bind_pure _ (enters_readReg _ _)
    · exact enters_unsupported _ _
  · exact enters_unsupported _ _

/-- Writing a destination commutes with the entry of a step. -/
theorem enters_write (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit) (s : Exec) :
    Enters d id id' (Sem.write t a v fit) s := by
  unfold Sem.write
  split
  · split
    · exact enters_writeReg _ _ _
    · exact enters_unsupported _ _
  · split
    · exact enters_writeComp _ _ _ _
    · exact enters_unsupported _ _
  · unfold Enters; rfl
  · exact enters_unsupported _ _

theorem setDest_enter (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    Interp.setDest id t a v (enter id' s) = enter id' (Interp.setDest id t a v s) := by
  unfold Interp.setDest
  simp only [thread?_enter]
  split <;> simp [enter_setThread]

/-- The oracle answers the same where a step begins. -/
theorem ask_enter {c : Code} {s s' : Exec} {x : c.type} (h : Interp.ask c s = .ok (x, s')) :
    Interp.ask c (enter id s) = .ok (x, enter id s') := by
  unfold Interp.ask at h ⊢
  simp only [oracle_enter]
  split at h
  · cases h
  · split at h
    · cases h; simp_all [enter]
    · cases h

/-! ## A thread at an instruction -/

/-- Thread `id` is about to execute the statement `st`, which stands under the
declarations `d`. -/
structure At (m : LModule Form) (id : ThreadId) (s : Exec) (st : LStmt Form) (d : Decls) :
    Prop where
  stmt  : stmt? m s.machine id = some st
  phase : phase s.machine id = 0
  decls : Interp.decls? m s.machine id = some d

/-- **A step, from what its instruction does.** If the program of the instruction behaves
with the control result `c` and the state `s1`, and `c` applies to the thread, the step has
exactly that outcome. -/
theorem behaves_iff {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {c : Control} {s1 : Exec} {t t' : Thread} {o : List Nat}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (c, s1)))
    (ht : Interp.thread id s1 = .ok t)
    (hc : control m s1.machine.launch.layout.windows t c s1.oracle = .ok (t', o))
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok { Interp.setThread id t' s1 with oracle := o } := by
  have hb : Behaves sem m id s (.ok { Interp.setThread id t' s1 with oracle := o }) :=
    behaves_ok_iff.mpr ⟨st, d, c, s1, t, t', o, hat.stmt, hat.phase,
      by rw [decls?_enter]; exact hat.decls, hp, ht, hc, rfl⟩
  exact ⟨fun h => behaves_unique h hb, fun e => e ▸ hb⟩

/-- **A step of an instruction that goes on to the next one.** -/
theorem behaves_next {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {s1 : Exec} {t : Thread}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.next, s1)))
    (ht : Interp.thread id s1 = .ok t) (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (Interp.setThread id (t.modifyTop (·.advance)) s1) :=
  behaves_iff hat hp ht rfl out

/-- The state with thread `id` at the next instruction. -/
def goNext (id : ThreadId) (s : Exec) : Exec :=
  match s.machine.thread? id with
  | some t => Interp.setThread id (t.modifyTop (·.advance)) s
  | none   => s

/-- **A step of an instruction that goes on to the next one**, with the outcome as a
function of the state the program left. -/
theorem behaves_goNext {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {s1 : Exec} {t : Thread}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.next, s1)))
    (ht : Interp.thread id s1 = .ok t) (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (goNext id s1) := by
  rw [behaves_next hat hp ht]
  simp [goNext, (Interp.thread?_of_thread ht).1]

/-- A thread at an instruction is running. -/
theorem At.thread {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d) :
    ∃ th, Interp.thread id s = .ok th := by
  have h := hat.decls
  unfold Interp.decls? at h
  cases hth : s.machine.thread? id with
  | none => simp [hth] at h
  | some th =>
    refine ⟨th, Interp.thread_of_thread? hth ?_⟩
    cases hf : th.frames with
    | nil => simp [hth, Thread.top?, hf] at h
    | cons f rest => simp [Thread.done, hf]

/-- **A step of an instruction that sets a destination and goes on.** -/
theorem behaves_goNext_setDest {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {t : DataType} {a : LAtom} {v : BitVec t.width}
    (hp : Interp.Behaves d id (program sem st) (enter id s)
      (.ok (.next, Interp.setDest id t a v (enter id s))))
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (goNext id (Interp.setDest id t a v (enter id s))) := by
  obtain ⟨th, hth⟩ := hat.thread
  obtain ⟨th', hth'⟩ := Interp.thread_setDest (t := t) (a := a) v
    (show Interp.thread id (enter id s) = .ok th by rw [thread_enter]; exact hth)
  exact behaves_goNext hat hp hth' out

/-! ## Guards -/

/-- Without a guard, the program of a statement is that of its form. -/
theorem program_of_guard_none {st : LStmt Form} (h : st.guard = none) :
    program sem st = sem.exec st.form := by
  simp [program, h]

/-- Under a guard that holds, the instruction behaves as without the guard. -/
theorem behaves_guarded_of_true {d : Decls} {ref : PredRef} {negated : Bool}
    {p : Prog Eff Control} {s : Exec} {v : BitVec DataType.pred.width}
    (hr : Interp.Reads d id .pred ref.atom s v) (hc : ((v != 0) != negated) = true)
    (out : Except Failure (Control × Exec)) :
    Interp.Behaves d id (guarded (some (ref, negated)) p) s out ↔ Interp.Behaves d id p s out := by
  show Interp.Behaves d id
    ((Sem.read .pred ref.atom).bind fun v => if (v != 0) != negated then p else .pure .next) s out ↔ _
  rw [hr.behaves_bind]
  simp only [hc, ↓reduceIte]

/-- Under a guard that does not hold, the instruction does nothing and the thread goes
on. -/
theorem behaves_guarded_of_false {d : Decls} {ref : PredRef} {negated : Bool}
    {p : Prog Eff Control} {s : Exec} {v : BitVec DataType.pred.width}
    (hr : Interp.Reads d id .pred ref.atom s v) (hc : ((v != 0) != negated) = false) :
    Interp.Behaves d id (guarded (some (ref, negated)) p) s (.ok (.next, s)) := by
  show Interp.Behaves d id
    ((Sem.read .pred ref.atom).bind fun v => if (v != 0) != negated then p else .pure .next) s _
  rw [hr.behaves_bind]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact Interp.behaves_pure _ _

end Step

namespace Interp

variable {d : Decls} {id id' : ThreadId}

/-- **An operand reads the same where the step begins.** -/
theorem Reads.enter {t : DataType} {a : LAtom} {s : Exec} {x : BitVec t.width} {fit : Fit}
    (h : Reads d id t a s x fit) : Reads d id t a (Step.enter id' s) x fit := by
  unfold Reads at h ⊢
  rw [Step.enters_read t a fit s, h]; rfl

/-- **A destination that can be written can be written where the step begins.** -/
theorem Writes.enter {t : DataType} {a : LAtom} {s : Exec} {fit : Fit}
    (h : Writes d id t a s fit) : Writes d id t a (Step.enter id' s) fit := by
  intro v
  rw [Step.enters_write t a v fit s, h v, Step.setDest_enter]; rfl

end Interp

end PTX
