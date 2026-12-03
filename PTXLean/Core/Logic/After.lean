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
component of a vector register; calls.

**The carry flag.** `Carry s id c` says that thread `id` has the carry `c`. A step that
does not write it keeps it (`Carry.of_kept`, from `Own`). A step that writes it and a
register is `InCall.step_setDest_carry`: the thread has the new carry, and what `Kept`
lists is as it was in the state with that carry (`carried`).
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

@[simp] theorem mbars?_enter (s : Exec) (c : Nat) :
    (enter id s).machine.mbars? c = s.machine.mbars? c :=
  Machine.mbars?_markStarted _ _ _

@[simp] theorem mbars?_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec)
    (c : Nat) : (Interp.setDest id t a v s).machine.mbars? c = s.machine.mbars? c := by
  unfold Interp.setDest; split <;> simp [Interp.setThread]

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

@[simp] theorem mbars?_onThread (g : Thread → Thread) (s : Exec) (c : Nat) :
    (onThread id g s).machine.mbars? c = s.machine.mbars? c := by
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

/-- **What a thread keeps of its own**: if thread `id` runs in `s'`, it ran in `s`, with
the same local memory, the same carry flag, the same aligned instructions passed, and the
same arrivals at barriers. Its
frames are what a law says more about (`InCall`); a thread that has exited has given its
local memory up. -/
def Own (id : ThreadId) (s s' : Exec) : Prop :=
  ∀ th', s'.machine.thread? id = some th' → th'.done = false →
    ∃ th, s.machine.thread? id = some th ∧ th.done = false ∧ th'.«local» = th.«local» ∧
      th'.carry = th.carry ∧ th'.passed = th.passed ∧ th'.arrivals = th.arrivals

theorem Own.refl (id : ThreadId) (s : Exec) : Own id s s :=
  fun th' h hd => ⟨th', h, hd, rfl, rfl, rfl, rfl⟩

theorem Own.trans {s s1 s2 : Exec} (h1 : Own id s s1) (h2 : Own id s1 s2) : Own id s s2 :=
  fun th2 h hd => by
    obtain ⟨th1, e1, d1, l1, c1, p1, a1⟩ := h2 th2 h hd
    obtain ⟨th, e, d0, l, c, p, a⟩ := h1 th1 e1 d1
    exact ⟨th, e, d0, l1.trans l, c1.trans c, p1.trans p, a1.trans a⟩

/-- A thread that is as it was has kept its own. -/
theorem Own.of_thread? {s s' : Exec} {id' : ThreadId}
    (e : s'.machine.thread? id' = s.machine.thread? id') : Own id' s s' :=
  fun th' h hd => ⟨th', e ▸ h, hd, rfl, rfl, rfl, rfl⟩

/-- A change of the frame of the current call keeps the thread's own. -/
theorem modifyTop_own (th : Thread) (g : Frame → Frame) :
    (th.modifyTop g).done = th.done ∧ (th.modifyTop g).«local» = th.«local» ∧
      (th.modifyTop g).carry = th.carry ∧ (th.modifyTop g).passed = th.passed ∧
      (th.modifyTop g).arrivals = th.arrivals := by
  unfold Thread.modifyTop
  cases h : th.frames with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons f rest => simp [Thread.done, h]

/-- A change of the thread that keeps its own, where it still runs afterwards. -/
theorem own_onThread (g : Thread → Thread) (s : Exec)
    (hg : ∀ th, (g th).done = false →
      th.done = false ∧ (g th).«local» = th.«local» ∧ (g th).carry = th.carry ∧
        (g th).passed = th.passed ∧ (g th).arrivals = th.arrivals) :
    Own id s (onThread id g s) := fun th' h hd => by
  rw [thread?_onThread] at h
  cases hth : s.machine.thread? id with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    cases h
    obtain ⟨d0, l, c, p, a⟩ := hg th hd
    exact ⟨th, rfl, d0, l, c, p, a⟩

/-- Setting a destination keeps the thread's own. -/
theorem own_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    Own id s (Interp.setDest id t a v s) := by
  cases hth : s.machine.thread? id with
  | none =>
    have e : Interp.setDest id t a v s = s := by
      unfold Interp.setDest
      split <;> simp_all
    rw [e]
    exact Own.refl _ _
  | some th =>
    have key : ∀ g : Frame → Frame,
        Own id s (Interp.setThread id (th.modifyTop g) s) := fun g th' h hd => by
      have e : (Interp.setThread id (th.modifyTop g) s).machine.thread? id =
          some (th.modifyTop g) := Machine.thread?_setThread_same _ _ _ (by rw [hth]; rfl)
      rw [e] at h
      cases h
      obtain ⟨d0, l, c, p, a⟩ := modifyTop_own th g
      exact ⟨th, hth, d0 ▸ hd, l, c, p, a⟩
    unfold Interp.setDest
    split
    · next r th1 h1 => rw [hth] at h1; cases h1; exact key _
    · next r i th1 h1 => rw [hth] at h1; cases h1; exact key _
    · exact Own.refl _ _

/-- **What a step of thread `id` from `s` to `s'` left as it was**: global, constant and
parameter memory, the shared memory and the `mbarrier` objects of every CTA, the launch
record, the answers of the
oracle, and every other thread; and of the thread itself, if it still runs, its local
memory and its carry flag (`Own`). These and no more: whether a CTA has started is not
among them, and a step sets that for the CTA of its thread (`Step.thread_started`). -/
structure Kept (id : ThreadId) (s s' : Exec) : Prop where
  global : s'.machine.global = s.machine.global
  const  : s'.machine.const = s.machine.const
  param  : s'.machine.param = s.machine.param
  shared : ∀ c, s'.machine.shared? c = s.machine.shared? c
  mbars  : ∀ c, s'.machine.mbars? c = s.machine.mbars? c
  launch : s'.machine.launch = s.machine.launch
  oracle : s'.oracle = s.oracle
  others : ∀ id', id ≠ id' → s'.machine.thread? id' = s.machine.thread? id'
  own    : Own id s s'

theorem Kept.refl (id : ThreadId) (s : Exec) : Kept id s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, Own.refl _ _⟩

theorem Kept.trans {s s1 s2 : Exec} (h1 : Kept id s s1) (h2 : Kept id s1 s2) : Kept id s s2 :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), fun c => (h2.mbars c).trans (h1.mbars c),
   h2.launch.trans h1.launch,
   h2.oracle.trans h1.oracle, fun id' hne => (h2.others id' hne).trans (h1.others id' hne),
   h1.own.trans h2.own⟩

/-- If no other thread could run before, none can afterwards. -/
theorem Kept.sole {s s' : Exec} (h : Kept id s s') (hs : Run.Sole s.machine id) :
    Run.Sole s'.machine id := fun id' hne => by
  rw [Machine.running_congr (h.others id' (Ne.symm hne))]
  exact hs id' hne

/-- The entry of a step, of any thread, keeps everything. -/
theorem kept_enter (s : Exec) : Kept id s (enter id' s) :=
  ⟨rfl, rfl, rfl, fun _ => shared?_enter _ _, fun _ => mbars?_enter _ _, rfl, rfl,
   fun _ _ => thread?_enter _ _,
   Own.of_thread? (thread?_enter _ _)⟩

theorem kept_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    Kept id s (Interp.setDest id t a v s) :=
  ⟨global_setDest _ _ _ _, const_setDest _ _ _ _, param_setDest _ _ _ _,
   fun _ => shared?_setDest _ _ _ _ _, fun _ => mbars?_setDest _ _ _ _ _,
   Interp.launch_setDest _ _ _ _, Interp.oracle_setDest _ _ _ _,
   fun _ hne => Interp.thread?_setDest_of_ne _ _ _ _ hne, own_setDest _ _ _ _⟩

theorem kept_setDests (t : DataType) :
    ∀ (as : List LAtom) (vs : List (BitVec t.width)) (s : Exec),
      Kept id s (Interp.setDests id t as vs s)
  | [], _, s => Kept.refl _ _
  | _ :: _, [], s => Kept.refl _ _
  | a :: as, v :: vs, s => (kept_setDest t a v s).trans (kept_setDests t as vs _)

theorem kept_onThread (g : Thread → Thread) (s : Exec)
    (hg : ∀ th, (g th).done = false →
      th.done = false ∧ (g th).«local» = th.«local» ∧ (g th).carry = th.carry ∧
        (g th).passed = th.passed ∧ (g th).arrivals = th.arrivals) :
    Kept id s (onThread id g s) :=
  ⟨global_onThread _ _, const_onThread _ _, param_onThread _ _, fun _ => shared?_onThread _ _ _,
   fun _ => mbars?_onThread _ _ _, launch_onThread _ _, oracle_onThread _ _, fun _ hne => thread?_onThread_of_ne _ _ hne,
   own_onThread g s hg⟩

theorem kept_modifyTop (g : Frame → Frame) (s : Exec) :
    Kept id s (onThread id (·.modifyTop g) s) :=
  kept_onThread _ s fun th hd => by
    obtain ⟨d0, l, c, p, a⟩ := modifyTop_own th g
    exact ⟨d0 ▸ hd, l, c, p, a⟩

theorem kept_goNext (s : Exec) : Kept id s (goNext id s) := kept_modifyTop _ s
theorem kept_goTo (pc : Nat) (s : Exec) : Kept id s (goTo id pc s) := kept_modifyTop _ s
/-- A thread that has exited runs no more, so nothing is said of its own. -/
theorem kept_halted (s : Exec) : Kept id s (halted id s) :=
  kept_onThread _ s fun th hd => by simp [Thread.halt, Thread.done] at hd

/-- A statement without a guard runs. -/
theorem guardHolds_of_none {st : LStmt Form} (h : st.guard = none) (s : Exec) :
    GuardHolds d id st.guard s := by
  rw [h]; exact .none s

/-! ## A thread in a call -/

/-- The frame after registers were written, one value for each, in order. -/
def writeRegs (fr : Frame) (t : DataType) : List RegRef → List (BitVec t.width) → Frame
  | r :: rs, v :: vs => writeRegs (fr.writeReg r (t.widen _ v)) t rs vs
  | _, _             => fr

/-- Writing registers does not move the thread. -/
@[simp] theorem pc_writeRegs (t : DataType) :
    ∀ (rs : List RegRef) (vs : List (BitVec t.width)) (fr : Frame),
      (writeRegs fr t rs vs).pc = fr.pc
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | r :: rs, v :: vs, fr => (pc_writeRegs t rs vs _).trans (by simp)

/-- Writing registers does not change one that is not among them. -/
theorem readReg_writeRegs_of_not_mem (t : DataType) (s : RegRef) :
    ∀ (rs : List RegRef) (vs : List (BitVec t.width)) (fr : Frame), s.id ∉ rs.map (·.id) →
      (writeRegs fr t rs vs).readReg s = fr.readReg s
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | r :: rs, v :: vs, fr, h => by
    have h1 : r.id ≠ s.id := fun e => h (by simp [e])
    have h2 : s.id ∉ rs.map (·.id) := fun hm => h (by simp at hm ⊢; exact .inr hm)
    exact (readReg_writeRegs_of_not_mem t s rs vs _ h2).trans
      (Frame.readReg_writeReg_of_ne _ _ _ _ h1)

/-- **A register that was written holds its value**: after different registers were
written, one value for each, the `k`-th holds the `k`-th value. -/
theorem readReg_writeRegs (t : DataType) :
    ∀ (rs : List RegRef) (vs : List (BitVec t.width)) (fr : Frame) (k : Nat) (r : RegRef)
      (v : BitVec t.width), (rs.map (·.id)).Nodup → rs[k]? = some r → vs[k]? = some v →
      0 < r.type.base.width → (writeRegs fr t rs vs).readReg r = some (t.widen _ v)
  | [], _, _, _, _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, h, _ => by cases h
  | r0 :: rs, v0 :: vs, fr, 0, r, v, hnd, hr, hv, hw => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases hr
    cases hv
    exact (readReg_writeRegs_of_not_mem t r0 rs vs _ hnd.1).trans
      (Frame.readReg_writeReg_same _ _ _ hw)
  | r0 :: rs, v0 :: vs, fr, k + 1, r, v, hnd, hr, hv, hw => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact readReg_writeRegs t rs vs _ k r v hnd.2 hr hv hw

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

/-- After registers were set, one after the other, the frame is the old one with them
written. -/
theorem setDests_regs (t : DataType) :
    ∀ (rs : List RegRef) (vs : List (BitVec t.width)) {s : Exec} {fr : Frame},
      InCall s id fr rest →
      InCall (Interp.setDests id t (rs.map (.reg · none)) vs s) id (writeRegs fr t rs vs) rest
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | r :: rs, v :: vs, _, _, h => setDests_regs t rs vs (h.setDest_reg t r v)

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

/-- **A step that sets several registers and goes on.** The thread is in the same call,
with the registers written in order and the position one further, and what `Kept` lists is
as it was. -/
theorem step_setDests (h : InCall s id fr rest) (hat : At m id s st d) {t : DataType}
    {rs : List RegRef} {vs : List (BitVec t.width)}
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.setDests id t (rs.map (.reg · none)) vs (Step.enter id s)))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id (writeRegs fr t rs vs).advance rest ∧
      Kept id s s' :=
  ⟨_, (behaves_goNext_setDests hat hp _).mpr rfl, (h.enter.setDests_regs t rs vs).goNext,
    ((kept_enter s).trans (kept_setDests _ _ _ _)).trans (kept_goNext _)⟩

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

/-! ## The carry flag

The carry flag is the thread's own (`Own`): a step of an instruction that does not write
it leaves it as it was. An instruction that writes it leaves the state `carried`, and
what such a step keeps is said relative to that state. -/

/-- The state with the carry flag of thread `id` set to `c`, by an instruction of the kind
`k`. -/
def carried (id : ThreadId) (k : FlagKind) (c : Bool) (s : Exec) : Exec :=
  onThread id (fun t => { t with carry := some (k, c) }) s

/-- **Thread `id` has the carry `c`**, written by an instruction of the kind `k`. -/
def Carry (s : Exec) (id : ThreadId) (k : FlagKind) (c : Bool) : Prop :=
  ∃ th, s.machine.thread? id = some th ∧ th.carry = some (k, c)

/-- A thread whose state is the same has the same carry. -/
theorem Carry.of_thread? {s s' : Exec} {k : FlagKind} {c : Bool} (h : Carry s id k c)
    (e : s'.machine.thread? id = s.machine.thread? id) : Carry s' id k c := by
  obtain ⟨th, h1, h2⟩ := h
  exact ⟨th, e.trans h1, h2⟩

/-- It has it where a step begins. -/
theorem Carry.enter {s : Exec} {k : FlagKind} {c : Bool} (h : Carry s id k c) : Carry (enter id' s) id k c :=
  h.of_thread? (thread?_enter _ _)

/-- **The carry is kept by a step that keeps the thread's own**, if the thread still
runs. -/
theorem Carry.of_kept {s s' : Exec} {k : FlagKind} {c : Bool} (h : Carry s id k c)
    (hk : Kept id s s') (hrun : s'.machine.running id = true) : Carry s' id k c := by
  unfold Machine.running at hrun
  cases hth : s'.machine.thread? id with
  | none => rw [hth] at hrun; cases hrun
  | some th' =>
    rw [hth] at hrun
    obtain ⟨th, e, _, _, hc, _, _⟩ := hk.own th' hth (by simpa using hrun)
    obtain ⟨th0, e0, h0⟩ := h
    rw [e] at e0
    cases e0
    exact ⟨th', hth, hc.trans h0⟩

namespace InCall

variable {s : Exec} {fr : Frame} {rest : List Frame}

/-- The thread is in the same call when its carry was set. -/
theorem carried (h : InCall s id fr rest) (k : FlagKind) (c : Bool) :
    InCall (Step.carried id k c s) id fr rest := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨{ th with carry := some (k, c) }, ?_, h2⟩
  unfold Step.carried
  rw [thread?_onThread, h1]
  rfl

/-- And has that carry. -/
theorem carry_carried (h : InCall s id fr rest) (k : FlagKind) (c : Bool) :
    Carry (Step.carried id k c s) id k c := by
  obtain ⟨th, h1, _⟩ := h
  refine ⟨{ th with carry := some (k, c) }, ?_, rfl⟩
  unfold Step.carried
  rw [thread?_onThread, h1]
  rfl

/-- **A thread in a call that has the carry `c` reads it.** -/
theorem run_carry (h : InCall s id fr rest) {k : FlagKind} {c : Bool} (hc : Carry s id k c) :
    Interp.run d id (Sem.carry k) s = .ok (c, s) := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨th0, e0, h0⟩ := hc
  rw [(Interp.thread?_of_thread hth).1] at e0
  cases e0
  exact Interp.run_carry hth h0

theorem behaves_carry_bind {β : Type} (h : InCall s id fr rest) {k : FlagKind} {c : Bool} (hc : Carry s id k c)
    (f : Bool → Prog Eff β) (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((Sem.carry k).bind f) s out ↔ Interp.Behaves d id (f c) s out :=
  Interp.behaves_bind_of_ok ⟨Interp.admitted_carry k s, h.run_carry hc⟩ f out

/-- **A thread in a call can set its carry**, and the state afterwards is `carried`. -/
theorem run_setCarry (h : InCall s id fr rest) (k : FlagKind) (c : Bool) :
    Interp.run d id (Sem.setCarry k c) s = .ok ((), Step.carried id k c s) := by
  obtain ⟨th, hth, _⟩ := h.thread
  rw [Interp.run_setCarry k c hth]
  unfold Step.carried onThread
  rw [(Interp.thread?_of_thread hth).1]

/-- **A thread in a call executes a fence**: nothing changes. -/
theorem run_fence (h : InCall s id fr rest) (f : Fence) :
    Interp.run d id (Sem.fence f) s = .ok ((), s) := by
  obtain ⟨th, hth, _⟩ := h.thread
  unfold Sem.fence
  rw [Interp.run_perform]
  simp only [Interp.handle, hth]
  rfl

theorem behaves_fence_bind {β : Type} (h : InCall s id fr rest) (f : Fence)
    (g : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((Sem.fence f).bind g) s out ↔ Interp.Behaves d id (g ()) s out :=
  Interp.behaves_bind_of_ok ⟨Interp.admitted_fence f s, h.run_fence f⟩ g out

theorem behaves_setCarry_bind {β : Type} (h : InCall s id fr rest) (k : FlagKind) (c : Bool)
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((Sem.setCarry k c).bind f) s out ↔
      Interp.Behaves d id (f ()) (Step.carried id k c s) out :=
  Interp.behaves_bind_of_ok ⟨Interp.admitted_setCarry k c s, h.run_setCarry k c⟩ f out

variable {st : LStmt Form}

/-- **A step that sets a register and the carry, and goes on.** The thread is in the same
call, with the register written and the position one further, and has the carry `c`. What
`Kept` lists is as it was in the state with that carry: the memories, the launch record,
the oracle, the other threads, and the local memory of the thread. -/
theorem step_setDest_carry (h : InCall s id fr rest) (hat : At m id s st d) {t : DataType}
    {r : RegRef} {v : BitVec t.width} (k : FlagKind) (c : Bool)
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Step.carried id k c (Interp.setDest id t (.reg r none) v (Step.enter id s))))) :
    ∃ s', Behaves sem m id s (.ok s') ∧
      InCall s' id ((fr.writeReg r (t.widen _ v)).advance) rest ∧ Carry s' id k c ∧
      Kept id (Step.carried id k c s) s' := by
  have h3 : InCall (Step.carried id k c (Interp.setDest id t (.reg r none) v (Step.enter id s))) id
      (fr.writeReg r (t.widen _ v)) rest := ((h.enter).setDest_reg t r v).carried k c
  have hc3 : Carry (Step.carried id k c (Interp.setDest id t (.reg r none) v (Step.enter id s)))
      id k c := ((h.enter).setDest_reg t r v).carry_carried k c
  obtain ⟨th3, hth3, _⟩ := h3.thread
  have K12 : Kept id s (Interp.setDest id t (.reg r none) v (Step.enter id s)) :=
    (kept_enter s).trans (kept_setDest _ _ _ _)
  have K4 := kept_goNext (id := id)
    (Step.carried id k c (Interp.setDest id t (.reg r none) v (Step.enter id s)))
  refine ⟨_, (behaves_goNext hat hp hth3 _).mpr rfl, h3.goNext, ?_, ?_⟩
  · -- the carry, at the next instruction
    obtain ⟨th, e, hcar⟩ := hc3
    refine ⟨th.modifyTop (·.advance), ?_, (modifyTop_own th _).2.2.1.trans hcar⟩
    rw [thread?_goNext, e]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (K4.global.trans ((global_onThread _ _).trans K12.global)).trans
        (global_onThread _ _).symm
    · exact (K4.const.trans ((const_onThread _ _).trans K12.const)).trans
        (const_onThread _ _).symm
    · exact (K4.param.trans ((param_onThread _ _).trans K12.param)).trans
        (param_onThread _ _).symm
    · exact fun k => ((K4.shared k).trans ((shared?_onThread _ _ k).trans (K12.shared k))).trans
        (shared?_onThread _ _ k).symm
    · exact fun k => ((K4.mbars k).trans ((mbars?_onThread _ _ k).trans (K12.mbars k))).trans
        (mbars?_onThread _ _ k).symm
    · exact (K4.launch.trans ((launch_onThread _ _).trans K12.launch)).trans
        (launch_onThread _ _).symm
    · exact (K4.oracle.trans ((oracle_onThread _ _).trans K12.oracle)).trans
        (oracle_onThread _ _).symm
    · exact fun id' hne => ((K4.others id' hne).trans
        ((thread?_onThread_of_ne _ _ hne).trans (K12.others id' hne))).trans
        (thread?_onThread_of_ne _ _ hne).symm
    · -- the thread's own: its local memory, and the carry of both states is `c`
      intro th' hth' hd
      obtain ⟨th0, e0, hfr0⟩ := h
      have hbase : (Step.carried id k c s).machine.thread? id =
          some { th0 with carry := some (k, c) } := by
        unfold Step.carried
        rw [thread?_onThread, e0]
        rfl
      obtain ⟨th3', e3, hcar3⟩ := hc3
      have hown := K4.own th' hth' hd
      obtain ⟨thx, ex, _, hl, hcx, hpx, hax⟩ := hown
      rw [e3] at ex
      cases ex
      -- the local memory of the state before the carry was set is that of the start
      have hloc : th3'.«local» = th0.«local» ∧ th3'.passed = th0.passed ∧
          th3'.arrivals = th0.arrivals := by
        have e2 : (Interp.setDest id t (.reg r none) v (Step.enter id s)).machine.thread? id =
            some (th0.writeReg r (t.widen _ v)) := by
          rw [thread?_setDest_reg, thread?_enter, e0]
          rfl
        have e3' : (Step.carried id k c
            (Interp.setDest id t (.reg r none) v (Step.enter id s))).machine.thread? id =
            some { th0.writeReg r (t.widen _ v) with carry := some (k, c) } := by
          unfold Step.carried
          rw [thread?_onThread, e2]
          rfl
        rw [e3] at e3'
        cases e3'
        exact ⟨(modifyTop_own th0 _).2.1, (modifyTop_own th0 _).2.2.2.1,
          (modifyTop_own th0 _).2.2.2.2⟩
      exact ⟨_, hbase, by simp [Thread.done, hfr0], hl.trans hloc.1, hcx.trans hcar3,
        hpx.trans hloc.2.1, hax.trans hloc.2.2⟩

end InCall

end Step

end PTX
