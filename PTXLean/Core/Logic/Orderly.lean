module

public import PTXLean.Core.Logic.Complete
public import PTXLean.Core.Logic.Call

/-!
# Logic: when an instruction set is orderly

`Step.Orderly` (`Logic/Complete.lean`) is a condition on the steps of an instruction set.
This file gives a condition on its programs from which it follows, so that an instruction
set is shown to be orderly by looking at each program once, without running it.

An arrival is here one at a barrier of a CTA (`Eff.arrive`, `Eff.bring`) or at the
barrier of the cluster (`Eff.cluster`, which is the arrival of `barrier.cluster.arrive`
and the wait of `barrier.cluster.wait`): what `Eff.quiet` excludes. An arrive-on at an
`mbarrier` object is an operation on memory and not one of them.

**A program that performs no arrival** (`Interp.Calm`, `Interp/Lemmas.lean`): none of its
effects is one. A step with such a program leaves the arrivals of the thread and what it
has done at the barrier of its cluster as they were, whatever its control result
(`Step.thread_calm`): a call, a return and an exit keep both (`Step.control_kept`).

**A program of a form a thread parks at** (`Step.Parks`): effects that are no arrivals,
and then either an end as it comes, or one arrival as the last effect, after which the
program says that the thread stays at the instruction in a later phase. With `arr` the
arrival is at a barrier of the CTA, and one that does not wait names a count; without
`arr` it is at the barrier of the cluster. So a program cannot signal an arrival and go
on, or signal two. It is a bound: a program without an arrival parks too, and that a
barrier's program does arrive is not said here.

**The theorem** (`Step.orderly_of_parks`). An instruction set is orderly with the forms
`arrives` if the program of every form parks with `arrives` of the form, every form that
arrives is one a thread waits at, and the part of a thread in every group step performs
no arrival.

For the programs of an instruction set there is the tactic `calm`, which takes a program
apart along its binds and its case distinctions and closes what is left with `calm_leaf`:
an end, a failure, an effect that is no arrival, or a program that has a lemma here or in
the instruction set. `calm_leaf` is given a new lemma by a rule of its own.
-/

@[expose] public section

namespace PTX

universe u

namespace Interp

variable {d : Decls} {id : ThreadId}

/-! ## What the handler does at an arrival -/

/-- **What an arrival that has a meaning is**: the thread with one more arrival, made at
the instruction it is at, with the barrier, the count and the waiting it was signalled
with; a count is a multiple of the warp size and not 0; the thread had no arrival at the
barrier; and the arrival at it of every thread of the CTA (the first in the record of
the thread: it has one at most, `Step.Local.nodup`) names the same count and is earlier
in the order. -/
theorem arrived_elim {a : Nat} {count : Option Nat} {aligned waits : Bool}
    {t t' : Thread} {M : Machine} (h : arrived id a count aligned waits t M = .ok t') :
    ∃ x fr, t' = { t with arrivals := x :: t.arrivals } ∧ t.top? = some fr ∧
      x.barrier = a ∧ x.count = count ∧ x.waits = waits ∧ x.site = (fr.func, fr.pc) ∧
      (∀ b, count = some b → b ≠ 0 ∧ b % warpSize = 0) ∧
      (∀ y ∈ t.arrivals, y.barrier ≠ a) ∧
      ∀ k thk y, k < M.launch.block.count → M.thread? ⟨id.cta, k⟩ = some thk →
        thk.arrivals.find? (·.barrier == a) = some y → y.count = count ∧ y.stamp < x.stamp := by
  unfold arrived at h
  split at h
  · cases h
  · next fr hfr =>
    simp only [] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next h2 =>
        split at h
        · cases h
        · next h3 =>
          split at h
          · cases h
          · next h4 =>
            split at h
            · cases h
            · next h5 =>
              split at h
              · cases h
              · split at h
                · cases h
                · cases h
                  refine ⟨_, fr, rfl, hfr, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
                  · intro b hb
                    subst hb
                    simp only [beq_iff_eq, Option.some.injEq] at h2
                    simp only [Option.any_some, bne_iff_ne, ne_eq, Decidable.not_not] at h3
                    exact ⟨h2, h3⟩
                  · intro y hy
                    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h4
                    exact h4 y hy
                  · intro k thk y hk hth hy
                    have hmem : (k, y) ∈ (List.range M.launch.block.count).filterMap (fun k =>
                        (M.thread? ⟨id.cta, k⟩).bind fun th =>
                          (th.arrivals.find? (·.barrier == a)).map (k, ·)) :=
                      List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk, by simp [hth, hy]⟩
                    refine ⟨?_, (foldl_max_stamp _ 0).2 _ hmem⟩
                    simp only [List.any_eq_true, bne_iff_ne, ne_eq, not_exists, not_and,
                      Decidable.not_not] at h5
                    exact h5 _ hmem

/-- A thread that has come to a `barrier.cluster` instruction has the arrivals it had, and
its current call is as it was. -/
theorem clustered_elim {wait aligned : Bool} {t t' : Thread} {M : Machine}
    (h : clustered id wait aligned t M = .ok t') :
    t'.arrivals = t.arrivals ∧ t'.top? = t.top? := by
  unfold clustered at h
  split at h
  · cases h
  · cases wait
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, rfl⟩

theorem handle_arrive_ok {a : Nat} {count : Option Nat} {aligned waits : Bool} {s s' : Exec}
    {x : Unit} (h : handle d id (.arrive a count aligned waits) s = .ok (x, s')) :
    ∃ t t', thread id s = .ok t ∧ arrived id a count aligned waits t s.machine = .ok t' ∧
      s' = setThread id t' s := by
  simp only [handle] at h
  cases ht : thread id s with
  | error err => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Except.bind] at h
    cases ha : arrived id a count aligned waits t s.machine with
    | error err => rw [ha] at h; cases h
    | ok t' => rw [ha] at h; cases h; exact ⟨t, t', rfl, ha, rfl⟩

theorem handle_bring_ok {a : Nat} {count : Option Nat} {aligned : Bool} {b : Brought}
    {s s' : Exec} {x : Unit} (h : handle d id (.bring a count aligned b) s = .ok (x, s')) :
    ∃ t t', thread id s = .ok t ∧ arrived id a count aligned true t s.machine = .ok t' ∧
      s' = setThread id (brought b t') s := by
  simp only [handle] at h
  split at h
  · cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      cases ha : arrived id a count aligned true t s.machine with
      | error err => rw [ha] at h; cases h
      | ok t' => rw [ha] at h; cases h; exact ⟨t, t', rfl, ha, rfl⟩
  · cases h

theorem handle_cluster_ok {wait aligned sync : Bool} {s s' : Exec} {x : Unit}
    (h : handle d id (.cluster wait aligned sync) s = .ok (x, s')) :
    ∃ t t', thread id s = .ok t ∧ clustered id wait aligned t s.machine = .ok t' ∧
      s' = setThread id t' s := by
  simp only [handle] at h
  cases ht : thread id s with
  | error err => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Except.bind] at h
    cases ha : clustered id wait aligned t s.machine with
    | error err => rw [ha] at h; cases h
    | ok t' => rw [ha] at h; cases h; exact ⟨t, t', rfl, ha, rfl⟩

/-! ## The programs instructions are made from -/

/-- Close a goal `Calm p` for a program `p` that is known to perform no arrival: an end, a
failure, an effect that is no arrival, or one of the programs instructions are made from.
A lemma about such a program is made known to it by a rule of its own:
`macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_read _ _ _)`. -/
syntax "calm_leaf" : tactic

macro_rules | `(tactic| calm_leaf) => `(tactic| assumption)
macro_rules | `(tactic| calm_leaf) => `(tactic| exact Calm.pure _)
macro_rules | `(tactic| calm_leaf) => `(tactic| exact Calm.fail _)
macro_rules | `(tactic| calm_leaf) => `(tactic| (apply Calm.perform; rfl))

/-- Show that a program performs no arrival: take it apart along its binds and its case
distinctions, and close what is left with `calm_leaf`. Goals it cannot close are left: a
program that is not known yet, or an arrival. -/
macro "calm" : tactic => `(tactic| repeat' first
  | intro _
  | calm_leaf
  | apply Calm.bind
  | split)

theorem calm_read (t : DataType) (a : LAtom) (fit : Fit) : Calm (Sem.read t a fit) := by
  unfold Sem.read; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_read _ _ _)

theorem calm_write (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit) :
    Calm (Sem.write t a v fit) := by
  unfold Sem.write; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_write _ _ _ _)

theorem calm_exactAt (a : LAtom) : Calm (Sem.exactAt a) := by unfold Sem.exactAt; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_exactAt _)

theorem calm_keep (a : LAtom) (c : Option Exact) : Calm (Sem.keep a c) := by
  unfold Sem.keep; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_keep _ _)

theorem calm_readAll (t : DataType) (fit : Fit) : ∀ as : List LAtom, Calm (Sem.readAll t fit as)
  | [] => .pure _
  | a :: as => by
    unfold Sem.readAll
    exact Calm.bind (calm_read _ _ _) fun _ => Calm.bind (calm_readAll t fit as) fun _ => .pure _

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_readAll _ _ _)

theorem calm_writeAll (t : DataType) (fit : Fit) :
    ∀ (as : List LAtom) (vs : List (BitVec t.width)), Calm (Sem.writeAll t fit as vs)
  | a :: as, v :: vs => by
    unfold Sem.writeAll
    exact Calm.bind (calm_write _ _ _ _) fun _ => calm_writeAll t fit as vs
  | [], _ => by unfold Sem.writeAll; exact .pure _
  | _ :: _, [] => by unfold Sem.writeAll; exact .pure _

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_writeAll _ _ _ _)

theorem calm_choice : Calm Sem.choice := by unfold Sem.choice; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_choice)

theorem calm_load (acc : Access) (t : DataType) (addr : Nat) : Calm (Sem.load acc t addr) := by
  unfold Sem.load; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_load _ _ _)

theorem calm_store (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width) :
    Calm (Sem.store acc t addr v) := by
  unfold Sem.store; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_store _ _ _ _)

theorem calm_loadVec (acc : Access) (t : DataType) (n addr : Nat) :
    Calm (Sem.loadVec acc t n addr) := by
  unfold Sem.loadVec; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_loadVec _ _ _ _)

theorem calm_storeVec (acc : Access) (t : DataType) (n addr : Nat) (vs : List (BitVec t.width)) :
    Calm (Sem.storeVec acc t n addr vs) := by
  unfold Sem.storeVec; calm

macro_rules | `(tactic| calm_leaf) => `(tactic| exact calm_storeVec _ _ _ _ _)

end Interp

namespace Step

open Interp

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId} {d : Decls}

/-! ## The control result -/

theorem setVar_kept {t t' : Thread} {fr : Frame} {v : VarRef} {x : Nat}
    (h : setVar t fr v x = .ok t') : t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster := by
  unfold setVar at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

theorem writeReg_kept (t : Thread) (r : RegRef) (v : BitVec r.type.width) :
    (t.writeReg r v).arrivals = t.arrivals ∧ (t.writeReg r v).cluster = t.cluster :=
  ⟨(modifyTop_own _ _).2.2.2.2, cluster_modifyTop _ _⟩

theorem setParam_kept {t t' : Thread} {p : ParamRef} {x : Nat}
    (h : setParam t p x = .ok t') : t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster := by
  unfold setParam at h
  split at h
  · cases h; exact writeReg_kept _ _ _
  · exact setVar_kept h
  · cases h

theorem setDest_kept {t t' : Thread} {dst : RetDest} {x : Nat}
    (h : setDest t dst x = .ok t') : t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster := by
  unfold setDest at h
  split at h
  · cases h; exact writeReg_kept _ _ _
  · exact setVar_kept h
  · cases h

theorem setParams_kept : ∀ (ps : List ParamRef) (vals : List Nat) {t t' : Thread},
    setParams t ps vals = .ok t' → t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster
  | [], _, t, t', h => by cases h; exact ⟨rfl, rfl⟩
  | _ :: _, [], t, t', h => by cases h; exact ⟨rfl, rfl⟩
  | p :: ps, x :: vals, t, t', h => by
    simp only [setParams, List.zip_cons_cons, List.foldlM_cons] at h
    cases h1 : setParam t p x with
    | error e => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      obtain ⟨a1, c1⟩ := setParam_kept h1
      obtain ⟨a2, c2⟩ := setParams_kept ps vals h
      exact ⟨a2.trans a1, c2.trans c1⟩

theorem setDests_kept : ∀ (ds : List RetDest) (vals : List Nat) {t t' : Thread},
    setDests t ds vals = .ok t' → t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster
  | [], _, t, t', h => by cases h; exact ⟨rfl, rfl⟩
  | _ :: _, [], t, t', h => by cases h; exact ⟨rfl, rfl⟩
  | p :: ps, x :: vals, t, t', h => by
    simp only [setDests, List.zip_cons_cons, List.foldlM_cons] at h
    cases h1 : setDest t p x with
    | error e => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      obtain ⟨a1, c1⟩ := setDest_kept h1
      obtain ⟨a2, c2⟩ := setDests_kept ps vals h
      exact ⟨a2.trans a1, c2.trans c1⟩

/-- **Whatever the control result of an instruction, the thread keeps its arrivals and
what it has done at the barrier of its cluster**: also over a call, a return and an
exit. -/
theorem control_kept {w : Windows} {t t' : Thread} {c : Control} {o o' : List Nat}
    (h : control m w t c o = .ok (t', o')) :
    t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster := by
  have top : ∀ g : Frame → Frame,
      (t.modifyTop g).arrivals = t.arrivals ∧ (t.modifyTop g).cluster = t.cluster :=
    fun g => ⟨(modifyTop_own _ _).2.2.2.2, cluster_modifyTop _ _⟩
  cases c with
  | next => cases h; exact top _
  | jump pc =>
    simp only [control] at h
    split at h
    · cases h; exact top _
    · cases h
  | phase k => cases h; exact top _
  | call c =>
    obtain ⟨fr, f, vals, rs, t1, _, _, _, _, _, _, hp, hs⟩ := call_ok (m := m) h
    obtain ⟨a1, c1⟩ := setParams_kept _ _ hs
    exact ⟨a1.trans ((Thread.arrivals_push hp).trans (top _).1),
      c1.trans ((Thread.cluster_push hp).trans (top _).2)⟩
  | ret =>
    simp only [control] at h
    cases hr : ret m t with
    | error e => rw [hr] at h; cases h
    | ok t2 =>
      rw [hr] at h
      cases h
      cases hf : t.frames with
      | nil => unfold ret at hr; rw [hf] at hr; cases hr
      | cons callee rest =>
        cases rest with
        | nil => unfold ret at hr; rw [hf] at hr; cases hr; exact ⟨rfl, rfl⟩
        | cons caller rest =>
          obtain ⟨f, vals, t3, _, _, _, hs, rfl⟩ := ret_ok hf hr
          obtain ⟨a1, c1⟩ := setDests_kept _ _ hs
          exact ⟨(modifyTop_own _ _).2.2.2.2.trans a1, (cluster_modifyTop _ _).trans c1⟩
  | exit => cases h; exact ⟨rfl, rfl⟩

/-! ## A step, taken apart -/

/-- A step of a thread at its instruction: the run of the program of the instruction, and
then its control result. -/
theorem thread_run {s s' : Exec} {th : Thread} (h : thread sem m id s = .ok s')
    (hth : s.machine.thread? id = some th) :
    ∃ (st : LStmt Form) (d : Decls) (c : Control) (s1 : Exec) (t1 t' : Thread) (o : List Nat),
      th.stmt? m = some st ∧
      Interp.run d id (program sem st) (enter id s) = .ok (c, s1) ∧
      (enter id s).machine.thread? id = some th ∧ s1.machine.thread? id = some t1 ∧
      control m s1.machine.launch.layout.windows t1 c s1.oracle = .ok (t', o) ∧
      s'.machine.thread? id = some t' := by
  obtain ⟨st, d, c, s1, t, t', o, hst, _, _, hrun, ht, hctl, rfl⟩ := thread_ok_iff.mp h
  refine ⟨st, d, c, s1, t, t', o, ?_, hrun, ?_, thread?_of_ok ht, hctl, ?_⟩
  · unfold stmt? at hst
    rw [hth] at hst
    exact hst
  · simp only [enter, Machine.thread?_markStarted]
    exact hth
  · exact Machine.thread?_setThread_same _ _ _ (by rw [thread?_of_ok ht]; rfl)

/-- The program of an instruction under its guard performs no arrival if the program of
its form performs none. -/
theorem calm_guarded (g : Option (PredRef × Bool)) {p : Prog Eff Control} (hp : Calm p) :
    Calm (guarded g p) := by
  unfold guarded
  split
  · exact hp
  · refine Calm.bind ?_ fun v => ?_
    · exact calm_read _ _ _
    · split
      · exact hp
      · exact .pure _

/-- **A step whose program performs no arrival is quiet**: the program of the form the
thread is at. -/
theorem thread_calm {s s' : Exec} {th : Thread}
    (hc : ∀ st, th.stmt? m = some st → Calm (sem.exec st.form))
    (h : thread sem m id s = .ok s') (hth : s.machine.thread? id = some th) :
    ∃ th', s'.machine.thread? id = some th' ∧ Quiet th th' := by
  obtain ⟨st, d, c, s1, t1, t', o, hst, hrun, h0, h1, hctl, h'⟩ := thread_run h hth
  obtain ⟨t2, h2, e⟩ := (calm_guarded st.guard (hc st hst)).run_stands hrun h0
  rw [h1] at h2
  cases h2
  obtain ⟨a, cl⟩ := control_kept hctl
  have ea : t1.arrivals = th.arrivals := congrArg (·.1) e
  have ec : t1.cluster = th.cluster := congrArg (·.2.1) e
  exact ⟨t', h', a.trans ea, by rw [cl, ec]⟩

/-! ## Programs of the forms a thread parks at -/

/-- **A program of a form a thread parks at.** Its effects are no arrivals (a bound: there
need be none), except that it may end with one, after which it says that the thread stays at the instruction in a
later phase. With `arr` that arrival is at a barrier of the CTA, and it names a count if
it does not wait; without `arr` it is at the barrier of the cluster. -/
inductive Parks (arr : Bool) : Prog Eff Control → Prop
  | pure (c : Control) : Parks arr (.pure c)
  | step {ι : Type} (e : Eff ι) (k : ι → Prog Eff Control) :
    e.quiet = true → (∀ x, Parks arr (k x)) → Parks arr (.step e k)
  | arrive (a : Nat) (count : Option Nat) (aligned waits : Bool) (k : Unit → Prog Eff Control)
    (n : Nat) : arr = true → (waits = false → count.isSome = true) → n ≠ 0 →
    (∀ x, k x = .pure (.phase n)) → Parks arr (.step (.arrive a count aligned waits) k)
  | bring (a : Nat) (count : Option Nat) (aligned : Bool) (b : Brought)
    (k : Unit → Prog Eff Control) (n : Nat) : arr = true → n ≠ 0 →
    (∀ x, k x = .pure (.phase n)) → Parks arr (.step (.bring a count aligned b) k)
  | cluster (wait aligned sync : Bool) (k : Unit → Prog Eff Control) (n : Nat) :
    arr = false → n ≠ 0 → (∀ x, k x = .pure (.phase n)) →
    Parks arr (.step (.cluster wait aligned sync) k)

/-- A program that performs no arrival is one of them, whatever `arr`. -/
theorem Parks.of_calm {arr : Bool} {p : Prog Eff Control} (h : Calm p) : Parks arr p := by
  induction h with
  | pure c => exact .pure c
  | step e k hq _ ih => exact .step e k hq ih

/-- Effects that are no arrivals first, and then such a program. -/
theorem Parks.bind {arr : Bool} {α : Type} {p : Prog Eff α} {f : α → Prog Eff Control}
    (hp : Calm p) (hf : ∀ a, Parks arr (f a)) : Parks arr (p.bind f) := by
  induction hp with
  | pure a => exact hf a
  | step e k hq _ ih => exact .step e _ hq fun x => ih x

theorem Parks.guarded {arr : Bool} (g : Option (PredRef × Bool)) {p : Prog Eff Control}
    (hp : Parks arr p) : Parks arr (guarded g p) := by
  unfold Step.guarded
  split
  · exact hp
  · refine Parks.bind ?_ fun v => ?_
    · exact calm_read _ _ _
    · split
      · exact hp
      · exact .pure _

/-- Where a thread is in its call: the function, the position and the phase. -/
def place (t : Thread) : Option (Nat × Nat × Nat) :=
  t.top?.map fun f => (f.func, f.pc, f.phase)

/-- **What a run that ended with an arrival at a barrier of the CTA left**, of thread `id`
from `t0` to `t1`, begun in the machine `M`: one arrival more, made where the thread is;
the thread is where it was, with what it had done at the barrier of its cluster; and the
arrival is as `Step.Arrives` asks. -/
def Arrived (M : Machine) (id : ThreadId) (t0 t1 : Thread) : Prop :=
  ∃ (x : Arrival) (fr : Frame),
    t1.arrivals = x :: t0.arrivals ∧ t1.cluster = t0.cluster ∧ place t1 = place t0 ∧
    t0.top? = some fr ∧ x.site = (fr.func, fr.pc) ∧
    (x.waits = false → x.count.isSome = true) ∧
    (∀ b, x.count = some b → b ≠ 0 ∧ b % warpSize = 0) ∧
    (∀ y ∈ t0.arrivals, y.barrier ≠ x.barrier) ∧
    ∀ k thk y, k < M.launch.block.count → M.thread? ⟨id.cta, k⟩ = some thk →
      thk.arrivals.find? (·.barrier == x.barrier) = some y →
      y.count = x.count ∧ y.stamp < x.stamp

theorem standing_iff {t t' : Thread} :
    standing t' = standing t ↔
      t'.arrivals = t.arrivals ∧ t'.cluster = t.cluster ∧ place t' = place t := by
  simp only [standing, place, Prod.mk.injEq]

/-- The same, from a machine and a thread before effects that were no arrivals. -/
theorem Arrived.of_stands {M M1 : Machine} {t0 t1 t2 : Thread}
    (hl : M1.launch = M.launch) (hne : ∀ j, id ≠ j → M1.thread? j = M.thread? j)
    (h0 : M.thread? id = some t0) (h1 : M1.thread? id = some t1)
    (e : standing t1 = standing t0) (h : Arrived M1 id t1 t2) : Arrived M id t0 t2 := by
  obtain ⟨ea, ec, ep⟩ := standing_iff.mp e
  obtain ⟨x, fr, ha, hc, hp, htop, hsite, hw, hcnt, hfresh, hoth⟩ := h
  have hp0 : place t0 = some (fr.func, fr.pc, fr.phase) := by
    rw [← ep]; simp only [place, htop, Option.map_some]
  obtain ⟨fr0, htop0, hfr0⟩ : ∃ fr0, t0.top? = some fr0 ∧
      (fr0.func, fr0.pc, fr0.phase) = (fr.func, fr.pc, fr.phase) := by
    simpa only [place, Option.map_eq_some_iff] using hp0
  simp only [Prod.mk.injEq] at hfr0
  refine ⟨x, fr0, ha.trans (by rw [ea]), hc.trans ec, hp.trans ep, htop0,
    by rw [hsite, hfr0.1, hfr0.2.1], hw, hcnt, fun y hy => hfresh y (ea ▸ hy), ?_⟩
  intro k thk y hk hth hy
  by_cases hid : id = ⟨id.cta, k⟩
  · have hth' : M.thread? id = some thk := by rw [hid]; exact hth
    rw [h0] at hth'
    cases hth'
    exact hoth k t1 y (hl ▸ hk) (by rw [← hid]; exact h1) (by rw [ea]; exact hy)
  · exact hoth k thk y (hl ▸ hk) (by rw [hne _ hid]; exact hth) hy

/-- **What the run of such a program leaves**: the thread standing where it stood; or the
program says that the thread stays in a later phase, after an arrival at a barrier of the
CTA (with `arr`) or with the arrivals it had, where it was (without). -/
theorem Parks.run {arr : Bool} {p : Prog Eff Control} (hp : Parks arr p) :
    ∀ {s s' : Exec} {c : Control} {t0 : Thread}, Interp.run d id p s = .ok (c, s') →
      s.machine.thread? id = some t0 →
      ∃ t1, s'.machine.thread? id = some t1 ∧
        (standing t1 = standing t0 ∨
          ∃ n, c = .phase n ∧ n ≠ 0 ∧
            ((arr = true ∧ Arrived s.machine id t0 t1) ∨
              (arr = false ∧ t1.arrivals = t0.arrivals ∧ place t1 = place t0))) := by
  induction hp with
  | pure b =>
    intro s s' c t0 h h0
    have h2 : (Except.ok (b, s) : Except Stop (Control × Exec)) = .ok (c, s') := h
    cases h2
    exact ⟨t0, h0, .inl rfl⟩
  | step e k hq _ ih =>
    intro s s' c t0 h h0
    unfold Interp.run at h
    rw [Prog.run_step_apply] at h
    cases hx : handle d id e s with
    | error err => rw [hx] at h; cases h
    | ok r =>
      obtain ⟨x, s1⟩ := r
      rw [hx] at h
      have hT := (handle_ok e hx).1
      rw [hq] at hT
      obtain ⟨t1, h1, e1⟩ := hT.stands h0
      have hx' : Interp.run d id (Prog.perform e) s = .ok (x, s1) := by rw [run_perform]; exact hx
      obtain ⟨t2, h2, hcase⟩ := ih x h h1
      refine ⟨t2, h2, ?_⟩
      rcases hcase with e2 | ⟨n, hc, hn, ⟨ha, hA⟩ | ⟨ha, hs, hpl⟩⟩
      · exact .inl (e2.trans e1)
      · exact .inr ⟨n, hc, hn, .inl ⟨ha, hA.of_stands (run_launch _ hx')
          (fun j hj => run_thread_of_ne _ hj hx') h0 h1 e1⟩⟩
      · obtain ⟨ea, _, ep⟩ := standing_iff.mp e1
        exact .inr ⟨n, hc, hn, .inr ⟨ha, hs.trans ea, hpl.trans ep⟩⟩
  | arrive a count aligned waits k n harr hw hn hk =>
    intro s s' c t0 h h0
    unfold Interp.run at h
    rw [Prog.run_step_apply] at h
    cases hx : handle d id (.arrive a count aligned waits) s with
    | error err => rw [hx] at h; cases h
    | ok r =>
      obtain ⟨x, s1⟩ := r
      rw [hx] at h
      simp only [hk] at h
      have h2 : (Except.ok (Control.phase n, s1) : Except Stop (Control × Exec)) = .ok (c, s') := h
      cases h2
      obtain ⟨t, t', ht, ha, rfl⟩ := handle_arrive_ok hx
      have ht0 : t = t0 := Option.some.inj ((thread?_of_ok ht).symm.trans h0)
      subst ht0
      obtain ⟨y, fr, rfl, htop, hb, hcnt, hwt, hsite, hc, hfresh, hoth⟩ := arrived_elim ha
      refine ⟨_, Machine.thread?_setThread_same _ _ _ (by rw [h0]; rfl),
        .inr ⟨n, rfl, hn, .inl ⟨harr, y, fr, rfl, rfl, rfl, htop, hsite, ?_, ?_, ?_, ?_⟩⟩⟩
      · intro hf; rw [hcnt]; exact hw (hwt ▸ hf)
      · intro b hb'; exact hc b (hcnt ▸ hb')
      · intro z hz; rw [hb]; exact hfresh z hz
      · intro j thj z hj hthj hz
        rw [hb] at hz
        rw [hcnt]
        exact hoth j thj z hj hthj hz
  | bring a count aligned b k n harr hn hk =>
    intro s s' c t0 h h0
    unfold Interp.run at h
    rw [Prog.run_step_apply] at h
    cases hx : handle d id (.bring a count aligned b) s with
    | error err => rw [hx] at h; cases h
    | ok r =>
      obtain ⟨x, s1⟩ := r
      rw [hx] at h
      simp only [hk] at h
      have h2 : (Except.ok (Control.phase n, s1) : Except Stop (Control × Exec)) = .ok (c, s') := h
      cases h2
      obtain ⟨t, t', ht, ha, rfl⟩ := handle_bring_ok hx
      have ht0 : t = t0 := Option.some.inj ((thread?_of_ok ht).symm.trans h0)
      subst ht0
      obtain ⟨y, fr, rfl, htop, hb, hcnt, hwt, hsite, hc, hfresh, hoth⟩ := arrived_elim ha
      refine ⟨_, Machine.thread?_setThread_same _ _ _ (by rw [h0]; rfl),
        .inr ⟨n, rfl, hn, .inl ⟨harr, { y with brings := some b }, fr, rfl, rfl, rfl, htop,
          hsite, ?_, ?_, ?_, ?_⟩⟩⟩
      · intro hf
        have : y.waits = false := hf
        rw [hwt] at this
        cases this
      · intro b' hb'; exact hc b' (hcnt ▸ hb')
      · intro z hz
        show z.barrier ≠ y.barrier
        rw [hb]; exact hfresh z hz
      · intro j thj z hj hthj hz
        have hz' : thj.arrivals.find? (·.barrier == a) = some z := by rw [← hb]; exact hz
        show z.count = y.count ∧ z.stamp < y.stamp
        rw [hcnt]
        exact hoth j thj z hj hthj hz'
  | cluster wait aligned sync k n harr hn hk =>
    intro s s' c t0 h h0
    unfold Interp.run at h
    rw [Prog.run_step_apply] at h
    cases hx : handle d id (.cluster wait aligned sync) s with
    | error err => rw [hx] at h; cases h
    | ok r =>
      obtain ⟨x, s1⟩ := r
      rw [hx] at h
      simp only [hk] at h
      have h2 : (Except.ok (Control.phase n, s1) : Except Stop (Control × Exec)) = .ok (c, s') := h
      cases h2
      obtain ⟨t, t', ht, ha, rfl⟩ := handle_cluster_ok hx
      have ht0 : t = t0 := Option.some.inj ((thread?_of_ok ht).symm.trans h0)
      subst ht0
      obtain ⟨ea, etop⟩ := clustered_elim ha
      exact ⟨_, Machine.thread?_setThread_same _ _ _ (by rw [h0]; rfl),
        .inr ⟨n, rfl, hn, .inr ⟨harr, ea, by simp only [place, etop]⟩⟩⟩

/-! ## The theorem -/

/-- **A step of a thread, where every program parks**: quiet, or an arrival as
`Step.Arrives` asks, or the thread in a later phase of a form that records no arrivals. -/
theorem thread_parks {arrives : Form → Bool} {s s' : Exec} {th : Thread}
    (hp : ∀ f, Parks (arrives f) (sem.exec f))
    (hw : ∀ f, arrives f = true → sem.waits f = true)
    (h : thread sem m id s = .ok s') (hth : s.machine.thread? id = some th) :
    ∃ th', s'.machine.thread? id = some th' ∧
      (Quiet th th' ∨ Arrives sem arrives m s.machine id th th' ∨ Stops arrives m th th') := by
  obtain ⟨st, d, c, s1, t1, t', o, hst, hrun, h0, h1, hctl, h'⟩ := thread_run h hth
  obtain ⟨t2, h2, hcase⟩ := ((hp st.form).guarded st.guard).run hrun h0
  rw [h1] at h2
  cases h2
  refine ⟨t', h', ?_⟩
  rcases hcase with e | ⟨n, rfl, hn, ⟨harr, hA⟩ | ⟨harr, hs, hpl⟩⟩
  · obtain ⟨a, cl⟩ := control_kept hctl
    obtain ⟨ea, ec, _⟩ := standing_iff.mp e
    exact .inl ⟨a.trans ea, by rw [cl, ec]⟩
  · cases hctl
    obtain ⟨x, fr, ha, hc, hpl, htop, hsite, hwt, hcnt, hfresh, hoth⟩ := hA
    obtain ⟨f1, htop1, hf1⟩ : ∃ f1, t1.top? = some f1 ∧
        (f1.func, f1.pc, f1.phase) = (fr.func, fr.pc, fr.phase) := by
      have : place t1 = some (fr.func, fr.pc, fr.phase) := by
        rw [hpl]; simp only [place, htop, Option.map_some]
      simpa only [place, Option.map_eq_some_iff] using this
    simp only [Prod.mk.injEq] at hf1
    refine .inr (.inl ⟨x, fr, { f1 with phase := n }, st,
      (modifyTop_own _ _).2.2.2.2.trans ha, by rw [cluster_modifyTop, hc], htop,
      by rw [Thread.top?_modifyTop, htop1]; rfl, hf1.1, hf1.2.1, hn, hsite, hst,
      hw _ harr, harr, hwt, hcnt, hfresh, ?_⟩)
    simpa only [enter, Machine.launch_markStarted, Machine.thread?_markStarted] using hoth
  · cases hctl
    have hsome : ∃ fr, th.top? = some fr := by
      cases htop : th.top? with
      | none => simp [Thread.stmt?, htop] at hst
      | some fr => exact ⟨fr, rfl⟩
    obtain ⟨fr, htop⟩ := hsome
    obtain ⟨f1, htop1, hf1⟩ : ∃ f1, t1.top? = some f1 ∧
        (f1.func, f1.pc, f1.phase) = (fr.func, fr.pc, fr.phase) := by
      have : place t1 = some (fr.func, fr.pc, fr.phase) := by
        rw [hpl]; simp only [place, htop, Option.map_some]
      simpa only [place, Option.map_eq_some_iff] using this
    simp only [Prod.mk.injEq] at hf1
    have harr' : arrives st.form = false := harr
    refine .inr (.inr ⟨(modifyTop_own _ _).2.2.2.2.trans hs, { f1 with phase := n }, st,
      by rw [Thread.top?_modifyTop, htop1]; rfl, hn, ?_, harr'⟩)
    rw [stmt?_eq_siteStmt?, Thread.top?_modifyTop, htop1]
    rw [stmt?_eq_siteStmt?, htop] at hst
    simpa only [Option.map_some, Option.bind_some, hf1.1, hf1.2.1] using hst

/-- **An instruction set is orderly** with the forms `arrives` if the program of every
form parks with `arrives` of the form, every form that arrives is one a thread waits at,
and the part of a thread in every group step performs no arrival. -/
theorem orderly_of_parks {arrives : Form → Bool}
    (hp : ∀ f, Parks (arrives f) (sem.exec f))
    (hw : ∀ f, arrives f = true → sem.waits f = true)
    (hc : ∀ f c, sem.collective f = some c → ∀ lane d table, Calm (c.accept lane d table)) :
    Orderly sem m arrives where
  thread := thread_parks hp hw
  accept := by
    intro f c hcol lane d table id s s' th h hth
    exact thread_calm (fun _ _ => hc _ _ hcol lane d table) h hth

end Step

end PTX
