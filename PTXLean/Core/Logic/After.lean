module

public import PTXLean.Core.Logic.Step
public import PTXLean.Core.Logic.Exact
public import PTXLean.Core.Run

/-!
# Logic: what is still known after a step

The laws of `Logic/Step.lean` give the state a step ends in: `goNext id (setDest id t a v
(enter id s))` and the like. A proof about a program goes through many steps, and after
each it needs to know again where the thread is, what its registers hold, and that memory
is as it was. This file says that once, for every instruction.

**What is known about a thread** is its frame: `Step.InCall s id fr rest` says that thread
`id` is executing a call whose frame is `fr`, with `rest` the frames of its callers (none,
in a kernel). The position and the registers are read off the frame (`fr.func`, `fr.pc`,
`fr.readReg r`), with the laws of `Thread/Lemmas.lean`.

* From it come the hypotheses of the laws: the thread is at an instruction
  (`InCall.at`), a register reads as what the frame has (`InCall.reads_reg`) and holds no
  exact value besides (`InCall.holds_reg_none`), it can be written (`InCall.writes_reg`),
  and the thread is running (`InCall.thread`, `InCall.running`). A guard that names a
  predicate register holds or fails as the frame has it (`InCall.guardHolds_reg`,
  `InCall.guardFails_reg`).
* After a step it holds again, of a frame that is given: with a register written and the
  position one further (`InCall.step_setDest`), with only the position changed
  (`InCall.step_next` for an instruction that changes nothing, `InCall.step_skip` for one
  its guard skips, `InCall.step_jump` for a jump). A `ret` in a kernel ends the thread
  (`InCall.step_ret`).

**What a step leaves as it was** is `Step.Kept id s s'`: global, constant and parameter
memory, the shared memory of every CTA, the launch record, the answers of the oracle, and
every other thread. It holds from a state to itself and along steps one after the other
(`Kept.refl`, `Kept.trans`), and each of the steps above gives it. A thread that was the
only one that could run still is (`Kept.sole`).

The steps are stated for a program that behaves in a given way (`Interp.Behaves`), as the
laws of the instructions give it; the laws of the instructions as steps of this form are
in `Instructions/Steps.lean`.

Under these are the facts on the states themselves, for a proof that needs more: what
`Step.enter`, `Interp.setDest`, `Step.goNext`, `Step.goTo` and `Step.halted` do to the
thread and that they leave the memories alone (`thread?_goNext`, `global_setDest`, ...).

Not here: a step that loads or stores, which is in `Logic/Launch.lean`; a write to a
component of a vector register or by an instruction with two results; the local memory and the carry flag of the thread, which `InCall` does not
mention; calls.
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id id' : ThreadId}
  {d : Decls}

/-! ## The states a step ends in -/

@[simp] theorem global_enter (s : Exec) : (enter id s).machine.global = s.machine.global := rfl
@[simp] theorem const_enter (s : Exec) : (enter id s).machine.const = s.machine.const := rfl
@[simp] theorem param_enter (s : Exec) : (enter id s).machine.param = s.machine.param := rfl

@[simp] theorem shared?_enter (s : Exec) (c : Nat) :
    (enter id s).machine.shared? c = s.machine.shared? c :=
  Machine.shared?_markStarted _ _ _

@[simp] theorem global_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    (Interp.setDest id t a v s).machine.global = s.machine.global := by
  unfold Interp.setDest; split <;> simp [Interp.setThread]

@[simp] theorem const_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    (Interp.setDest id t a v s).machine.const = s.machine.const := by
  unfold Interp.setDest; split <;> simp [Interp.setThread]

@[simp] theorem param_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    (Interp.setDest id t a v s).machine.param = s.machine.param := by
  unfold Interp.setDest; split <;> simp [Interp.setThread]

@[simp] theorem shared?_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec)
    (c : Nat) : (Interp.setDest id t a v s).machine.shared? c = s.machine.shared? c := by
  unfold Interp.setDest; split <;> simp [Interp.setThread]

/-- After a register was set, the thread is the old one with the register written. -/
theorem thread?_setDest_reg (t : DataType) (r : RegRef) (v : BitVec t.width) (s : Exec) :
    (Interp.setDest id t (.reg r none) v s).machine.thread? id =
      (s.machine.thread? id).map (·.writeReg r (t.widen _ v)) := by
  cases h : s.machine.thread? id with
  | none => simp [Interp.setDest, h]
  | some th =>
    simp only [Interp.setDest, h, Interp.setThread, Option.map_some]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h]; rfl)

/-- The state with the state of thread `id` changed by `g`, if there is such a thread.
`goNext`, `goTo` and `halted` are cases of it. -/
def onThread (id : ThreadId) (g : Thread → Thread) (s : Exec) : Exec :=
  match s.machine.thread? id with
  | some t => Interp.setThread id (g t) s
  | none   => s

theorem goNext_eq (s : Exec) : goNext id s = onThread id (·.modifyTop (·.advance)) s := rfl
theorem goTo_eq (pc : Nat) (s : Exec) : goTo id pc s = onThread id (·.modifyTop (·.jump pc)) s :=
  rfl
theorem halted_eq (s : Exec) : halted id s = onThread id (·.halt) s := rfl

theorem thread?_onThread (g : Thread → Thread) (s : Exec) :
    (onThread id g s).machine.thread? id = (s.machine.thread? id).map g := by
  unfold onThread
  cases h : s.machine.thread? id with
  | none => simp [h]
  | some th =>
    simp only [Interp.setThread, Option.map_some]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h]; rfl)

theorem thread?_onThread_of_ne (g : Thread → Thread) (s : Exec) (h : id ≠ id') :
    (onThread id g s).machine.thread? id' = s.machine.thread? id' := by
  unfold onThread; split <;> simp [Interp.setThread, Machine.thread?_setThread_of_ne _ _ h]

@[simp] theorem global_onThread (g : Thread → Thread) (s : Exec) :
    (onThread id g s).machine.global = s.machine.global := by
  unfold onThread; split <;> simp [Interp.setThread]

@[simp] theorem const_onThread (g : Thread → Thread) (s : Exec) :
    (onThread id g s).machine.const = s.machine.const := by
  unfold onThread; split <;> simp [Interp.setThread]

@[simp] theorem param_onThread (g : Thread → Thread) (s : Exec) :
    (onThread id g s).machine.param = s.machine.param := by
  unfold onThread; split <;> simp [Interp.setThread]

@[simp] theorem shared?_onThread (g : Thread → Thread) (s : Exec) (c : Nat) :
    (onThread id g s).machine.shared? c = s.machine.shared? c := by
  unfold onThread; split <;> simp [Interp.setThread]

@[simp] theorem launch_onThread (g : Thread → Thread) (s : Exec) :
    (onThread id g s).machine.launch = s.machine.launch := by
  unfold onThread; split <;> simp [Interp.setThread]

@[simp] theorem oracle_onThread (g : Thread → Thread) (s : Exec) :
    (onThread id g s).oracle = s.oracle := by
  unfold onThread; split <;> rfl

/-- At the next instruction the thread is the old one with its frame advanced. -/
theorem thread?_goNext (s : Exec) :
    (goNext id s).machine.thread? id = (s.machine.thread? id).map (·.modifyTop (·.advance)) :=
  thread?_onThread _ s

theorem thread?_goTo (pc : Nat) (s : Exec) :
    (goTo id pc s).machine.thread? id = (s.machine.thread? id).map (·.modifyTop (·.jump pc)) :=
  thread?_onThread _ s

theorem thread?_halted (s : Exec) :
    (halted id s).machine.thread? id = (s.machine.thread? id).map (·.halt) :=
  thread?_onThread _ s

/-! ## What a step leaves as it was -/

/-- **What a step of thread `id` from `s` to `s'` left as it was**: global, constant and
parameter memory, the shared memory of every CTA, the launch record, the answers of the
oracle, and every other thread. These and no more: whether a CTA has started is not among
them, and a step sets that for the CTA of its thread (`Step.thread_started`). -/
structure Kept (id : ThreadId) (s s' : Exec) : Prop where
  global : s'.machine.global = s.machine.global
  const  : s'.machine.const = s.machine.const
  param  : s'.machine.param = s.machine.param
  shared : ∀ c, s'.machine.shared? c = s.machine.shared? c
  launch : s'.machine.launch = s.machine.launch
  oracle : s'.oracle = s.oracle
  others : ∀ id', id ≠ id' → s'.machine.thread? id' = s.machine.thread? id'

theorem Kept.refl (id : ThreadId) (s : Exec) : Kept id s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Kept.trans {s s1 s2 : Exec} (h1 : Kept id s s1) (h2 : Kept id s1 s2) : Kept id s s2 :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), h2.launch.trans h1.launch,
   h2.oracle.trans h1.oracle, fun id' hne => (h2.others id' hne).trans (h1.others id' hne)⟩

/-- If no other thread could run before, none can afterwards. -/
theorem Kept.sole {s s' : Exec} (h : Kept id s s') (hs : Run.Sole s.machine id) :
    Run.Sole s'.machine id := fun id' hne => by
  rw [Machine.running_congr (h.others id' (Ne.symm hne))]
  exact hs id' hne

/-- The entry of a step, of any thread, keeps everything. -/
theorem kept_enter (s : Exec) : Kept id s (enter id' s) :=
  ⟨rfl, rfl, rfl, fun _ => shared?_enter _ _, rfl, rfl, fun _ _ => thread?_enter _ _⟩

theorem kept_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    Kept id s (Interp.setDest id t a v s) :=
  ⟨global_setDest _ _ _ _, const_setDest _ _ _ _, param_setDest _ _ _ _,
   fun _ => shared?_setDest _ _ _ _ _, Interp.launch_setDest _ _ _ _, Interp.oracle_setDest _ _ _ _,
   fun _ hne => Interp.thread?_setDest_of_ne _ _ _ _ hne⟩

theorem kept_onThread (g : Thread → Thread) (s : Exec) : Kept id s (onThread id g s) :=
  ⟨global_onThread _ _, const_onThread _ _, param_onThread _ _, fun _ => shared?_onThread _ _ _,
   launch_onThread _ _, oracle_onThread _ _, fun _ hne => thread?_onThread_of_ne _ _ hne⟩

theorem kept_goNext (s : Exec) : Kept id s (goNext id s) := kept_onThread _ s
theorem kept_goTo (pc : Nat) (s : Exec) : Kept id s (goTo id pc s) := kept_onThread _ s
theorem kept_halted (s : Exec) : Kept id s (halted id s) := kept_onThread _ s

/-- A statement without a guard runs. -/
theorem guardHolds_of_none {st : LStmt Form} (h : st.guard = none) (s : Exec) :
    GuardHolds d id st.guard s := by
  rw [h]; exact .none s

/-! ## A thread in a call -/

/-- **Thread `id` is executing a call whose frame is `fr`**, with `rest` the frames of its
callers, innermost first. In a kernel there are none. -/
def InCall (s : Exec) (id : ThreadId) (fr : Frame) (rest : List Frame) : Prop :=
  ∃ th, s.machine.thread? id = some th ∧ th.frames = fr :: rest

namespace InCall

variable {s : Exec} {fr : Frame} {rest : List Frame}

/-- A thread is in one call with one frame. -/
theorem unique {fr' : Frame} {rest' : List Frame} (h : InCall s id fr rest)
    (h' : InCall s id fr' rest') : fr = fr' ∧ rest = rest' := by
  obtain ⟨th, h1, h2⟩ := h
  obtain ⟨th', h1', h2'⟩ := h'
  rw [h1] at h1'
  cases h1'
  rw [h2] at h2'
  cases h2'
  exact ⟨rfl, rfl⟩

/-- A thread in a call is running, and its frames are these. -/
theorem thread (h : InCall s id fr rest) :
    ∃ th, Interp.thread id s = .ok th ∧ th.frames = fr :: rest := by
  obtain ⟨th, h1, h2⟩ := h
  exact ⟨th, Interp.thread_of_thread? h1 (by simp [Thread.done, h2]), h2⟩

theorem running (h : InCall s id fr rest) : s.machine.running id = true := by
  obtain ⟨th, h1, h2⟩ := h
  simp [Machine.running, h1, Thread.done, h2]

/-- It is still in the call when a step begins. -/
theorem enter (h : InCall s id fr rest) : InCall (Step.enter id' s) id fr rest := by
  obtain ⟨th, h1, h2⟩ := h
  exact ⟨th, by rw [thread?_enter]; exact h1, h2⟩

/-- After a register was set, the frame is the old one with the register written. -/
theorem setDest_reg (h : InCall s id fr rest) (t : DataType) (r : RegRef) (v : BitVec t.width) :
    InCall (Interp.setDest id t (.reg r none) v s) id (fr.writeReg r (t.widen _ v)) rest := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨th.writeReg r (t.widen _ v), by rw [thread?_setDest_reg, h1]; rfl, ?_⟩
  simp [Thread.writeReg, Thread.modifyTop, h2]

theorem onThread_modifyTop (h : InCall s id fr rest) (g : Frame → Frame) :
    InCall (onThread id (·.modifyTop g) s) id (g fr) rest := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨th.modifyTop g, by rw [thread?_onThread, h1]; rfl, ?_⟩
  simp [Thread.modifyTop, h2]

/-- At the next instruction the frame is the old one, advanced. -/
theorem goNext (h : InCall s id fr rest) : InCall (Step.goNext id s) id fr.advance rest :=
  h.onThread_modifyTop _

theorem goTo (h : InCall s id fr rest) (pc : Nat) :
    InCall (Step.goTo id pc s) id (fr.jump pc) rest :=
  h.onThread_modifyTop _

/-- After a kernel returned, its thread is not running. -/
theorem halted (h : InCall s id fr rest) : (Step.halted id s).machine.running id = false := by
  obtain ⟨th, h1, h2⟩ := h
  simp [Machine.running, thread?_halted, h1]

/-- **A thread in a call is at the instruction at the position of its frame**, under the
declarations of the function, if the frame is in its first phase. -/
theorem «at» (h : InCall s id fr rest) {fn : LFunction Form} {st : LStmt Form}
    (hph : fr.phase = 0) (hfn : m.funcs[fr.func]? = some fn)
    (hst : fn.body.bind (·[fr.pc]?) = some st) :
    At m id s st (Decls.of m fn st.config) := by
  obtain ⟨th, h1, h2⟩ := h
  have htop : th.top? = some fr := by simp [Thread.top?, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [stmt?, h1, Option.bind_some, Thread.stmt?, htop, hfn]
    exact hst
  · simp [phase, h1, htop, hph]
  · cases hb : fn.body with
    | none => simp [hb] at hst
    | some body =>
      simp only [hb, Option.bind_some] at hst
      simp [Interp.decls?, h1, htop, hfn, hb, hst]

/-- **A register reads as what the frame has for it.** -/
theorem reads_reg (h : InCall s id fr rest) {t : DataType} {r : RegRef} {fit : Fit}
    {v : BitVec r.type.width} (h1 : r.type.len = 1) (h2 : fit.accepts t r.type.base = true)
    (hr : d.hasReg r = true) (hv : fr.readReg r = some v) :
    Interp.Reads d id t (.reg r none) s (t.narrow v) fit := by
  obtain ⟨th, hth, hfr⟩ := h.thread
  exact Interp.reads_reg h1 h2 hr hth (by simp [Thread.readReg, Thread.top?, hfr, hv])

/-- **A component of a vector register that the frame has reads as its low bits.** -/
theorem reads_comp (h : InCall s id fr rest) {t : DataType} {r : RegRef} {i : Fin 4} {fit : Fit}
    {v : BitVec r.type.base.width} (h1 : r.type.selects i.val = true)
    (h2 : fit.accepts t r.type.base = true) (hr : d.hasReg r = true)
    (hv : fr.readComp r i.val = some v) :
    Interp.Reads d id t (.reg r (some i)) s (t.narrow v) fit := by
  obtain ⟨th, hth, hfr⟩ := h.thread
  exact Interp.reads_comp h1 h2 hr hth (by simp [Thread.readComp, Thread.top?, hfr, hv])

/-- A register that holds no exact value in the frame holds none. -/
theorem holds_reg_none (h : InCall s id fr rest) {r : RegRef} (h1 : r.type.len = 1)
    (hr : d.hasReg r = true) (hv : fr.exactAt r 0 = none) :
    Interp.Holds d id (.reg r none) s none := by
  obtain ⟨th, hth, hfr⟩ := h.thread
  exact Interp.holds_reg_none h1 hr hth (by simp [Thread.exactAt, Thread.top?, hfr, hv])

/-- **A declared register of the call can be written.** -/
theorem writes_reg (h : InCall s id fr rest) {t : DataType} {r : RegRef} {fit : Fit}
    (h1 : r.type.len = 1) (h2 : fit.accepts t r.type.base = true) (hr : d.hasReg r = true) :
    Interp.Writes d id t (.reg r none) s fit := by
  obtain ⟨th, hth, _⟩ := h.thread
  exact Interp.writes_reg h1 h2 hr hth

/-! ### Guards -/

/-- A guard that names a predicate register which is set in the frame, or is negated and
names one that is clear, lets the statement run. -/
theorem guardHolds_reg (h : InCall s id fr rest) {r : RegRef} {negated : Bool}
    {v : BitVec r.type.width} (h1 : r.type.len = 1)
    (h2 : Fit.exact.accepts .pred r.type.base = true) (hr : d.hasReg r = true)
    (hv : fr.readReg r = some v) (hc : ((DataType.pred.narrow v != 0) != negated) = true) :
    GuardHolds d id (some (.reg r, negated)) s :=
  .holds (ref := .reg r) (h.reads_reg h1 h2 hr hv) hc

/-- A guard that names a predicate register which is clear in the frame, or is negated and
names one that is set, skips the statement. -/
theorem guardFails_reg (h : InCall s id fr rest) {r : RegRef} {negated : Bool}
    {v : BitVec r.type.width} (h1 : r.type.len = 1)
    (h2 : Fit.exact.accepts .pred r.type.base = true) (hr : d.hasReg r = true)
    (hv : fr.readReg r = some v) (hc : ((DataType.pred.narrow v != 0) != negated) = false) :
    GuardFails d id (some (.reg r, negated)) s :=
  .fails (ref := .reg r) (h.reads_reg h1 h2 hr hv) hc

/-! ### Steps -/

variable {st : LStmt Form}

/-- **A step that sets a register and goes on.** The thread is in the same call, with the
register written and the position one further, and what `Kept` lists is as it was. -/
theorem step_setDest (h : InCall s id fr rest) (hat : At m id s st d) {t : DataType} {r : RegRef}
    {v : BitVec t.width}
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.setDest id t (.reg r none) v (Step.enter id s)))) :
    ∃ s', Behaves sem m id s (.ok s') ∧
      InCall s' id ((fr.writeReg r (t.widen _ v)).advance) rest ∧ Kept id s s' :=
  ⟨_, (behaves_goNext_setDest hat hp _).mpr rfl, ((h.enter).setDest_reg t r v).goNext,
    ((kept_enter s).trans (kept_setDest _ _ _ _)).trans (kept_goNext _)⟩

/-- **A step of an instruction that changes nothing and goes on.** -/
theorem step_next (h : InCall s id fr rest) (hat : At m id s st d)
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s) (.ok (.next, Step.enter id s))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id fr.advance rest ∧ Kept id s s' := by
  obtain ⟨th, hth, _⟩ := h.thread
  exact ⟨_, (behaves_goNext hat hp (by rw [thread_enter]; exact hth) _).mpr rfl,
    h.enter.goNext, (kept_enter s).trans (kept_goNext _)⟩

/-- **A step of a statement its guard skips.** -/
theorem step_skip (h : InCall s id fr rest) (hat : At m id s st d)
    (hg : GuardFails d id st.guard s) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id fr.advance rest ∧ Kept id s s' :=
  ⟨_, (behaves_skipped hat hg _).mpr rfl, h.enter.goNext, (kept_enter s).trans (kept_goNext _)⟩

/-- **A step that jumps**, to a position the function has. -/
theorem step_jump (h : InCall s id fr rest) (hat : At m id s st d) {pc : Nat}
    {fn : LFunction Form} {body : List (LStmt Form)}
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.jump pc, Step.enter id s)))
    (hfn : m.funcs[fr.func]? = some fn) (hbody : fn.body = some body) (hpc : pc < body.length) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id (fr.jump pc) rest ∧ Kept id s s' := by
  obtain ⟨th, hth, hfr⟩ := h.thread
  refine ⟨_, (behaves_goTo hat hp (by rw [thread_enter]; exact hth) ?_ _).mpr rfl,
    h.enter.goTo pc, (kept_enter s).trans (kept_goTo _ _)⟩
  simp [bodyLength, Thread.top?, hfr, hfn, hbody, hpc]

/-- **A step of a `ret` in a kernel**: the thread has one call, and it ends. -/
theorem step_ret (h : InCall s id fr []) (hat : At m id s st d)
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s) (.ok (.ret, Step.enter id s))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ s'.machine.running id = false ∧ Kept id s s' := by
  obtain ⟨th, hth, hfr⟩ := h.thread
  exact ⟨_, (behaves_halted hat hp (by rw [thread_enter]; exact hth) hfr _).mpr rfl,
    h.enter.halted, (kept_enter s).trans (kept_halted _)⟩

end InCall

end Step

end PTX
