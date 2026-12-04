module

public import PTXLean.Core.Logic.Operand
public import PTXLean.Core.Logic.Memory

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
  left, and `Step.behaves_goNext_setDest` and `Step.behaves_goNext_storeAt` are the cases
  of an instruction that sets a destination or stores, where nothing more is asked than that the thread is at the instruction
  (`At.thread`: such a thread is running).
* The guard: without one the program is that of the form (`program_of_guard_none`); under
  a guard that holds the instruction behaves as without it (`behaves_guarded_of_true`),
  and under one that does not hold it does nothing (`behaves_guarded_of_false`). For the
  laws of steps these are put as two conditions on the state before the step:
  `GuardHolds` (no guard, or one that holds), under which a statement behaves as the
  program of its form (`behaves_program_iff`), and `GuardFails`, under which the step
  does nothing and the thread goes on (`behaves_skipped`).
* `Step.behaves_goTo`: for an instruction that jumps to a position the function has, the
  outcome is the state the program left with the thread there (`Step.goTo`).
  `Step.behaves_halted`: a `ret` in a kernel ends the thread (`Step.halted`).
* A step begins by marking the CTA as started (`Step.enter`), which changes no thread, no
  declaration and no answer of the oracle (`thread_enter`, `decls?_enter`,
  `oracle_enter`). The program runs from that state, and a caller knows its operands in
  the state before the step. So what is known there is carried over:
  `Interp.Reads.enter` and `Interp.Writes.enter`, `setDest_enter` for the state
  afterwards, and `ask_enter` for an answer of the oracle. They follow from
  `Step.Enters`: reading an operand and writing a destination give the same result from
  the state with the CTA marked, and the state they would have given, with the CTA
  marked (`enters_read`, `enters_write`). For registers this holds whichever thread
  enters. For memory it is stated for the thread that makes the access (`enters_load`,
  `enters_store`, `Interp.Loads.enter`, `Interp.Stores.enter`, `storeAt_enter`): a
  thread sees its own CTA's shared memory whether or not the CTA is marked. The mark
  matters to the threads of the other CTAs of the cluster once accesses to their shared
  memory are defined (`Machine.sharedOwner?`), and then the entry of a thread of another
  CTA can change what an access does. The lift of a law to a step needs only the entry
  of the thread that steps.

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
  {α β : Type} {d : Decls}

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

/-- An answer of the oracle that is refused if it fails a test: asked after the entry of
a step, it is as asked before it. -/
theorem ask_refused_enter (c : Code) (p : c.type → Bool) (s : Exec) :
    ((Interp.ask c (enter id' s)).bind fun (v, s') =>
        if p v then (.error .noAnswer : Except Stop (c.type × Exec)) else .ok (v, s')) =
      Except.map (fun r => (r.1, enter id' r.2))
        ((Interp.ask c s).bind fun (v, s') =>
          if p v then (.error .noAnswer : Except Stop (c.type × Exec)) else .ok (v, s')) := by
  unfold Interp.ask
  simp only [oracle_enter]
  cases s.oracle with
  | nil => rfl
  | cons n rest =>
    simp only
    cases c.ofNat? n with
    | none => rfl
    | some x =>
      simp only [Except.bind]
      cases p x <;> rfl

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
      · exact ask_refused_enter (.bits r.type.width)
          (fun v => Interp.smidOut r ((s.machine.launch.sreg? id .nsmid).map (·.toNat)) v.toNat) s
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

theorem setDests_enter (t : DataType) : ∀ (as : List LAtom) (vs : List (BitVec t.width))
    (s : Exec), Interp.setDests id t as vs (enter id' s) = enter id' (Interp.setDests id t as vs s)
  | [], _, s => rfl
  | _ :: _, [], s => rfl
  | a :: as, v :: vs, s => by
    show Interp.setDests id t as vs (Interp.setDest id t a v (enter id' s)) = _
    rw [setDest_enter, setDests_enter t as vs]
    rfl

/-! ## Memory where a step begins -/

/-- A program that commutes with the entry of a step, followed by programs that do. -/
theorem enters_bind {p : Prog Eff α} {f : α → Prog Eff β} {s : Exec}
    (hp : Enters d id id' p s)
    (hf : ∀ a s', Interp.run d id p s = .ok (a, s') → Enters d id id' (f a) s') :
    Enters d id id' (p.bind f) s := by
  unfold Enters at hp ⊢
  rw [Interp.run_bind, Interp.run_bind, hp]
  cases hr : Interp.run d id p s with
  | error e => rfl
  | ok r =>
    obtain ⟨a, s'⟩ := r
    exact hf a s' hr

theorem enters_pure (a : α) (s : Exec) : Enters d id id' (Prog.pure a : Prog Eff α) s := rfl

theorem enters_fail (f : Failure) (s : Exec) : Enters d id id' (Sem.fail f : Prog Eff α) s := by
  unfold Enters
  rw [Interp.run_fail, Interp.run_fail]; rfl

theorem enters_ctx (s : Exec) : Enters d id id' Sem.ctx s := by
  unfold Enters
  rw [Interp.run_ctx, Interp.run_ctx]; rfl

@[simp] theorem locate_enter (acc : Access) (addr : Nat) (s : Exec) :
    Interp.locate acc addr (enter id' s) = Interp.locate acc addr s := rfl

/-- Whose memory an access is to is the same where the step of the thread begins: which
other CTAs of the cluster are there does not depend on its own having started. -/
@[simp] theorem home_enter (acc : Access) (addr : Nat) (s : Exec) :
    Interp.home acc addr id (enter id s) = Interp.home acc addr id s := by
  have hl : (enter id s).machine.launch = s.machine.launch := rfl
  have ho : ∀ off, (enter id s).machine.sharedOwner? id.cta off =
      s.machine.sharedOwner? id.cta off := fun off =>
    Machine.sharedOwner?_markStarted_self _ _ _
  have hn : (enter id s).machine.ctas.length = s.machine.ctas.length := by
    simp [enter, Machine.markStarted]
  unfold Interp.home
  rw [locate_enter, hl, ho, hn]

@[simp] theorem mem?_enter (s : Exec) (sp : StateSpace) :
    (enter id' s).machine.mem? id sp = s.machine.mem? id sp :=
  Machine.mem?_markStarted _ _ _ _

@[simp] theorem addr?_enter (s : Exec) (v : VarRef) :
    (enter id' s).machine.addr? id v = s.machine.addr? id v :=
  Machine.addr?_markStarted _ _ _ _

@[simp] theorem within_enter (acc : Access) (s : Exec) (sp : StateSpace) (mem : Mem)
    (off n : Nat) (owner : ThreadId) :
    Interp.within acc id (enter id' s) sp mem off n owner =
      Interp.within acc id s sp mem off n owner := by
  simp [Interp.within, enter]

theorem enters_addrOf (v : VarRef) (s : Exec) : Enters d id id' (Sem.addrOf v) s := by
  unfold Enters
  rw [Sem.addrOf, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t =>
      simp only [Except.bind, enter, Machine.addr?_markStarted]
      split <;> rfl
  · rfl

/-- A load gives the same from the state in which the thread that loads has entered its
step. Stated for the thread itself: what a thread sees of the shared memory of another
CTA of its cluster depends on whether that CTA has started (`Interp.home`), so the entry
of a thread of another CTA can change the outcome. -/
theorem enters_load (acc : Access) (t : DataType) (addr : Nat) (s : Exec) :
    Enters d id id (Sem.load acc t addr) s := by
  unfold Sem.load
  refine enters_bind_pure _ ?_
  unfold Enters
  rw [Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter, locate_enter, home_enter, within_enter]
  cases Interp.thread id s with
  | error e => rfl
  | ok th =>
    simp only [Except.bind, enter, Machine.mem?_markStarted]
    split
    · exact (Interp.noMemory_map _ _ _ _).symm
    · split
      · split
        · rfl
        · -- bytes without a value: the oracle is asked, and it is the same oracle
          simp only [Interp.askBits, Interp.ask]
          cases s.oracle with
          | nil => rfl
          | cons x rest =>
            simp only
            cases (Code.bits _).ofNat? x with
            | none => rfl
            | some v => simp only; split <;> rfl
        · rfl
      · rfl

/-- A load of a vector gives the same from the state in which the thread that loads has
entered its step. -/
theorem enters_loadVec (acc : Access) (t : DataType) (n addr : Nat) (s : Exec) :
    Enters d id id (Sem.loadVec acc t n addr) s := by
  unfold Sem.loadVec
  refine enters_bind_pure _ ?_
  unfold Enters
  rw [Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter, locate_enter, home_enter, within_enter]
  cases Interp.thread id s with
  | error e => rfl
  | ok th =>
    simp only [Except.bind, enter, Machine.mem?_markStarted]
    split
    · exact (Interp.noMemory_map _ _ _ _).symm
    · split
      · split
        · rfl
        · -- bytes without a value: the oracle is asked, and it is the same oracle
          simp only [Interp.askBits, Interp.ask]
          cases s.oracle with
          | nil => rfl
          | cons x rest =>
            simp only
            cases (Code.bits _).ofNat? x with
            | none => rfl
            | some v => simp only; split <;> rfl
        · rfl
      · rfl

/-- A store does the same from the state in which the thread that stores has entered its
step. Stated for the thread itself, as `enters_load`. -/
theorem enters_storeBytes (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) (s : Exec) :
    Enters d id id (Prog.perform (.store acc addr n v)) s := by
  unfold Enters
  rw [Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter, locate_enter, home_enter, within_enter]
  cases Interp.thread id s with
  | error e => rfl
  | ok th =>
    simp only [Except.bind, enter, Machine.mem?_markStarted]
    split
    · exact (Interp.noMemory_map _ _ _ _).symm
    · split
      · split
        · simp [Except.map, Machine.markStarted_setMem]
        · rfl
      · rfl

theorem enters_store (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width) (s : Exec) :
    Enters d id id (Sem.store acc t addr v) s :=
  enters_storeBytes _ _ _ _ _

theorem enters_storeVec (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) (s : Exec) : Enters d id id (Sem.storeVec acc t n addr vs) s :=
  enters_storeBytes _ _ _ _ _

theorem storeBytesAt_enter (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) (s : Exec) :
    Interp.storeBytesAt id acc addr n v (enter id s) =
      enter id (Interp.storeBytesAt id acc addr n v s) := by
  unfold Interp.storeBytesAt
  simp only [thread_enter, locate_enter, home_enter, mem?_enter, within_enter]
  cases Interp.thread id s with
  | error e => rfl
  | ok th =>
    cases s.machine.mem? (Interp.home acc addr id s) (Interp.locate acc addr s).1 with
    | none => rfl
    | some mem =>
      simp only
      by_cases hw : Interp.within acc id s (Interp.locate acc addr s).1 mem
          (Interp.locate acc addr s).2 n (Interp.home acc addr id s) = true
      · simp only [hw, ↓reduceIte]
        cases mem.store (Interp.locate acc addr s).2 n v with
        | error e => rfl
        | ok mem' => simp [enter, Machine.markStarted_setMem]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]

theorem storeAt_enter (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width) (s : Exec) :
    Interp.storeAt id acc t addr v (enter id s) = enter id (Interp.storeAt id acc t addr v s) :=
  storeBytesAt_enter _ _ _ _ _

theorem storeVecAt_enter (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) (s : Exec) :
    Interp.storeVecAt id acc t n addr vs (enter id s) =
      enter id (Interp.storeVecAt id acc t n addr vs s) :=
  storeBytesAt_enter _ _ _ _ _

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

/-- A load gives the same where the step of the thread that loads begins. -/
theorem Loads.enter {acc : Access} {t : DataType} {addr : Nat} {s : Exec} {v : BitVec t.width}
    (h : Loads d id acc t addr s v) : Loads d id acc t addr (Step.enter id s) v := by
  unfold Loads at h ⊢
  rw [Step.enters_load acc t addr s, h]; rfl

/-- A load of a vector gives the same where the step of the thread that loads begins. -/
theorem LoadsVec.enter {acc : Access} {t : DataType} {n addr : Nat} {s : Exec}
    {vs : List (BitVec t.width)} (h : LoadsVec d id acc t n addr s vs) :
    LoadsVec d id acc t n addr (Step.enter id s) vs := by
  unfold LoadsVec at h ⊢
  rw [Step.enters_loadVec acc t n addr s, h]; rfl

/-- A store that is possible is possible where the step of the thread that stores begins. -/
theorem Stores.enter {acc : Access} {t : DataType} {addr : Nat} {s : Exec}
    (h : Stores d id acc t addr s) : Stores d id acc t addr (Step.enter id s) := by
  intro v
  rw [Step.enters_store acc t addr v s, h v, Step.storeAt_enter]; rfl

/-- The store of a vector that is possible is possible where the step of the thread that
stores begins. -/
theorem StoresVec.enter {acc : Access} {t : DataType} {n addr : Nat} {s : Exec}
    (h : StoresVec d id acc t n addr s) : StoresVec d id acc t n addr (Step.enter id s) := by
  intro vs
  rw [Step.enters_storeVec acc t n addr vs s, h vs, Step.storeVecAt_enter]; rfl

/-- Operands read the same, one for one, where the step begins. -/
theorem ReadsAll.enter {t : DataType} {fit : Fit} {s : Exec} {as : List LAtom}
    {xs : List (BitVec t.width)} (h : ReadsAll d id t s fit as xs) :
    ReadsAll d id t (Step.enter id' s) fit as xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.enter ih

end Interp

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id id' : ThreadId}
  {α β : Type} {d : Decls}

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

/-- **A step of an instruction that sets several destinations and goes on.** -/
theorem behaves_goNext_setDests {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {t : DataType} {as : List LAtom} {vs : List (BitVec t.width)}
    (hp : Interp.Behaves d id (program sem st) (enter id s)
      (.ok (.next, Interp.setDests id t as vs (enter id s))))
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (goNext id (Interp.setDests id t as vs (enter id s))) := by
  obtain ⟨th, hth⟩ := hat.thread
  obtain ⟨th', hth'⟩ := Interp.thread_setDests (t := t) as vs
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

/-! ## Jumps and the end of a kernel -/

/-- **A step of an instruction that stores and goes on.** -/
theorem behaves_goNext_storeAt {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {acc : Access} {t : DataType} {addr : Nat} {v : BitVec t.width}
    (hp : Interp.Behaves d id (program sem st) (enter id s)
      (.ok (.next, Interp.storeAt id acc t addr v (enter id s))))
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔
      out = .ok (goNext id (Interp.storeAt id acc t addr v (enter id s))) := by
  obtain ⟨th, hth⟩ := hat.thread
  obtain ⟨th', hth'⟩ := Interp.thread_storeAt (id := id) acc t addr v
    (show Interp.thread id (enter id s) = .ok th by rw [thread_enter]; exact hth)
  exact behaves_goNext hat hp hth' out

/-- **A step of an instruction that stores a vector and goes on.** -/
theorem behaves_goNext_storeVecAt {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {acc : Access} {t : DataType} {n addr : Nat} {vs : List (BitVec t.width)}
    (hp : Interp.Behaves d id (program sem st) (enter id s)
      (.ok (.next, Interp.storeVecAt id acc t n addr vs (enter id s))))
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔
      out = .ok (goNext id (Interp.storeVecAt id acc t n addr vs (enter id s))) := by
  obtain ⟨th, hth⟩ := hat.thread
  obtain ⟨th', hth'⟩ := Interp.thread_storeVecAt (id := id) acc t n addr vs
    (show Interp.thread id (enter id s) = .ok th by rw [thread_enter]; exact hth)
  exact behaves_goNext hat hp hth' out

/-- The state with thread `id` at position `pc` of its function. -/
def goTo (id : ThreadId) (pc : Nat) (s : Exec) : Exec :=
  match s.machine.thread? id with
  | some t => Interp.setThread id (t.modifyTop (·.jump pc)) s
  | none   => s

/-- The state with thread `id` ended. -/
def halted (id : ThreadId) (s : Exec) : Exec :=
  match s.machine.thread? id with
  | some t => Interp.setThread id t.halt s
  | none   => s

/-- **A step of an instruction that jumps**, to a position the function has. -/
theorem behaves_goTo {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {s1 : Exec} {t : Thread} {pc : Nat}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.jump pc, s1)))
    (ht : Interp.thread id s1 = .ok t) (hpc : pc < bodyLength m t)
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (goTo id pc s1) := by
  have e : goTo id pc s1 =
      { Interp.setThread id (t.modifyTop (·.jump pc)) s1 with oracle := s1.oracle } := by
    simp [goTo, (Interp.thread?_of_thread ht).1, Interp.setThread]
  rw [e]
  exact behaves_iff hat hp ht (by simp [control, hpc]) out

/-- **A step of a `ret` in a kernel**: the thread has one call in progress, and it ends. -/
theorem behaves_halted {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {s1 : Exec} {t : Thread} {fr : Frame}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.ret, s1)))
    (ht : Interp.thread id s1 = .ok t) (hfr : t.frames = [fr])
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (halted id s1) := by
  have e : halted id s1 = { Interp.setThread id t.halt s1 with oracle := s1.oracle } := by
    simp [halted, (Interp.thread?_of_thread ht).1, Interp.setThread]
  rw [e]
  exact behaves_iff hat hp ht (by simp [control, ret_kernel hfr, Except.map]) out

/-! ## The guard of a statement -/

/-- The guard of a statement lets it run: there is none, or the predicate it names reads
as a value for which it holds. -/
inductive GuardHolds (d : Decls) (id : ThreadId) : Option (PredRef × Bool) → Exec → Prop where
  | none (s : Exec) : GuardHolds d id none s
  | holds {ref : PredRef} {negated : Bool} {s : Exec} {v : BitVec DataType.pred.width}
      (hr : Interp.Reads d id .pred ref.atom s v) (hc : ((v != 0) != negated) = true) :
      GuardHolds d id (some (ref, negated)) s

/-- The guard of a statement skips it: the predicate it names reads as a value for which
it does not hold. -/
inductive GuardFails (d : Decls) (id : ThreadId) : Option (PredRef × Bool) → Exec → Prop where
  | fails {ref : PredRef} {negated : Bool} {s : Exec} {v : BitVec DataType.pred.width}
      (hr : Interp.Reads d id .pred ref.atom s v) (hc : ((v != 0) != negated) = false) :
      GuardFails d id (some (ref, negated)) s

theorem GuardHolds.enter {d : Decls} {id' : ThreadId} {g : Option (PredRef × Bool)} {s : Exec}
    (h : GuardHolds d id g s) : GuardHolds d id g (enter id' s) := by
  cases h with
  | none => exact .none _
  | holds hr hc => exact .holds hr.enter hc

theorem GuardFails.enter {d : Decls} {id' : ThreadId} {g : Option (PredRef × Bool)} {s : Exec}
    (h : GuardFails d id g s) : GuardFails d id g (enter id' s) := by
  cases h with
  | fails hr hc => exact .fails hr.enter hc

/-- A statement whose guard lets it run behaves as the program of its form. -/
theorem behaves_program_iff {d : Decls} {st : LStmt Form} {s : Exec}
    (hg : GuardHolds d id st.guard s) (out : Except Failure (Control × Exec)) :
    Interp.Behaves d id (program sem st) s out ↔ Interp.Behaves d id (sem.exec st.form) s out := by
  unfold program
  generalize st.guard = g at hg
  cases hg with
  | none => rfl
  | holds hr hc => exact behaves_guarded_of_true hr hc out

/-- **A step of a statement its guard skips**: nothing happens, and the thread goes on. -/
theorem behaves_skipped {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    (hg : GuardFails d id st.guard s) (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (goNext id (enter id s)) := by
  obtain ⟨th, hth⟩ := hat.thread
  have hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.next, enter id s)) := by
    have hg' := hg.enter (id' := id)
    unfold program
    generalize st.guard = g at hg'
    cases hg' with
    | fails hr hc => exact behaves_guarded_of_false hr hc
  exact behaves_goNext hat hp (by rw [thread_enter]; exact hth) out

end Step

end PTX
