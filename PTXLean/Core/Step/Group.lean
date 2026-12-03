module

public import PTXLean.Core.Step.Lemmas

/-!
# Steps of a group: laws

`Step.step` is the step a schedule names: that of one thread, or that of the group the
thread meets at a collective instruction (`Step/Basic.lean`).

* `Step.step_eq`: the step by cases: no meeting, and it is the step the thread takes
  alone; a meeting in which all have arrived, and each member does its part; one in which
  a member has not arrived, and there is no step.
* `Step.alone_eq`: the step a thread takes alone is the step of the thread, with the
  record of a pass if it was at an aligned instruction (`Step.pass`); the record changes
  that thread and nothing else (`thread?_pass`, `launch_pass`, `oracle_pass`).
* At an instruction that is not collective nothing is new (`step_of_plain`,
  `ready_of_plain`, `movers_of_plain`, `takes_of_plain`). A module without a collective
  instruction is `Plain`, and every thread of it is always at such an instruction
  (`Plain.collective?`).

* `Step.alignedAt_inv`: what the meeting of an aligned instruction is, if there is one:
  its members are the lanes of the warp, in order, running, and at the place.

What a step cannot do, alone or as a group:

* `Step.step_launch`: the launch record does not change.
* `Step.step_thread_of_not_mem`: a thread that is not among the `movers` of the step is as
  it was.
* `Step.step_oracle`: the oracle is only used up, from the front.
* `Step.step_not_running`: a thread that has exited is not brought back by a step of
  another; `Step.running_resume`: the step of a parked thread leaves every thread
  running or not as it was.
* `Step.not_takes_of_not_ready`: a thread that waits takes no step, and so does not fail.
-/

@[expose] public section

namespace PTX

universe u v

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}

/-! ## The step, by cases -/

/-- A thread in the first phase of its instruction is not parked. -/
theorem parked_of_phase {M : Machine} (h : phase M id = 0) : parked sem m M id = false := by
  unfold parked
  simp [h]

/-- A thread at a collective instruction is in its first phase. -/
theorem phase_of_collective? {M : Machine} {x : LStmt Form × Collective}
    (h : collective? sem m M id = some x) : phase M id = 0 := by
  unfold collective? at h
  cases hs : stmt? m M id with
  | none => rw [hs] at h; cases h
  | some st =>
    rw [hs] at h
    simp only [Option.bind_some] at h
    split at h
    · assumption
    · cases h

theorem parked_of_collective? {M : Machine} {x : LStmt Form × Collective}
    (h : collective? sem m M id = some x) : parked sem m M id = false :=
  parked_of_phase (phase_of_collective? h)

/-- A thread that has a meeting is not parked. -/
theorem parked_of_meeting? {s : Exec}
    {r : Except Stop (Option (List (ThreadId × Collective × List Nat)))}
    (h : meeting? sem m id s = some r) : parked sem m s.machine id = false := by
  cases hc : collective? sem m s.machine id with
  | none => unfold meeting? at h; rw [hc] at h; cases h
  | some x => exact parked_of_collective? hc

/-- The step of a parked thread completes its barrier. -/
theorem step_of_parked {s : Exec} (hp : parked sem m s.machine id = true) :
    step sem m id s = resume id s := by
  unfold step
  rw [if_pos hp]

/-- The step of a thread that is not parked, by what the thread meets. -/
theorem step_eq (s : Exec) (hp : parked sem m s.machine id = false) :
    step sem m id s =
      match meeting? sem m id s with
      | none   => alone sem m id s
      | some r => r.bind fun
        | some ms => accepts m (brought ms) ms (enter id s)
        | none    =>
          Interp.unsupported "a thread that waits for the others its instruction names" := by
  unfold step
  rw [if_neg (by simp [hp])]
  rfl

theorem ready_eq (s : Exec) (hp : parked sem m s.machine id = false) :
    ready sem m id s =
      match meeting? sem m id s with
      | some (.ok none) => false
      | _               => true := by
  unfold ready
  rw [if_neg (by simp [hp])]
  rfl

theorem movers_eq (s : Exec) (hp : parked sem m s.machine id = false) :
    movers sem m id s =
      match meeting? sem m id s with
      | some (.ok (some ms)) => ms.map (·.1)
      | _                    => [id] := by
  unfold movers
  rw [if_neg (by simp [hp])]
  rfl

theorem allowed_eq (s : Exec) (hp : parked sem m s.machine id = false) :
    Allowed sem m id s =
      match meeting? sem m id s with
      | some (.ok (some ms)) => AcceptsAdmitted m (brought ms) ms (enter id s)
      | some _               => True
      | none                 => Admitted sem m id s := by
  unfold Allowed
  rw [if_neg (by simp [hp])]
  rfl

/-! ## A barrier that completes -/

theorem launch_releaseOne (c a : Nat) (M : Machine) (y : Nat × Arrival) :
    (releaseOne c a M y).launch = M.launch := by
  unfold releaseOne; split <;> rfl

theorem thread?_releaseOne_of_ne (c a : Nat) (M : Machine) (y : Nat × Arrival) {id' : ThreadId}
    (h : (⟨c, y.1⟩ : ThreadId) ≠ id') : (releaseOne c a M y).thread? id' = M.thread? id' := by
  unfold releaseOne
  split
  · exact Machine.thread?_setThread_of_ne _ _ h
  · rfl

theorem launch_foldl_releaseOne (c a : Nat) : ∀ (l : List (Nat × Arrival)) (M : Machine),
    (l.foldl (releaseOne c a) M).launch = M.launch
  | [], _ => rfl
  | y :: l, M => by
    rw [List.foldl_cons, launch_foldl_releaseOne c a l, launch_releaseOne]

theorem thread?_foldl_releaseOne (c a : Nat) {id' : ThreadId} :
    ∀ (l : List (Nat × Arrival)) (M : Machine), id' ∉ l.map (fun y => (⟨c, y.1⟩ : ThreadId)) →
      (l.foldl (releaseOne c a) M).thread? id' = M.thread? id'
  | [], _, _ => rfl
  | y :: l, M, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, thread?_foldl_releaseOne c a l _ h.2,
      thread?_releaseOne_of_ne c a M y (Ne.symm h.1)]

/-- A barrier that completes leaves the launch record as it is. -/
theorem launch_release (M : Machine) (c a : Nat) (ps : List (Nat × Arrival)) :
    (release M c a ps).launch = M.launch :=
  launch_foldl_releaseOne c a ps M

/-- And every thread it does not complete for. -/
theorem thread?_release_of_not_mem (M : Machine) (c a : Nat) (ps : List (Nat × Arrival))
    {id' : ThreadId} (h : id' ∉ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))) :
    (release M c a ps).thread? id' = M.thread? id' :=
  thread?_foldl_releaseOne c a ps M h

/-! ### The reduction of a barrier that completes -/

theorem launch_reduceOne (c : Nat) (vs : List Bool) (M : Machine) (y : Nat × Arrival) :
    (reduceOne c vs M y).launch = M.launch := by
  unfold reduceOne; split <;> rfl

theorem thread?_reduceOne_of_ne (c : Nat) (vs : List Bool) (M : Machine) (y : Nat × Arrival)
    {id' : ThreadId} (h : (⟨c, y.1⟩ : ThreadId) ≠ id') :
    (reduceOne c vs M y).thread? id' = M.thread? id' := by
  unfold reduceOne
  split
  · exact Machine.thread?_setThread_of_ne _ _ h
  · rfl

theorem launch_foldl_reduceOne (c : Nat) (vs : List Bool) :
    ∀ (l : List (Nat × Arrival)) (M : Machine), (l.foldl (reduceOne c vs) M).launch = M.launch
  | [], _ => rfl
  | y :: l, M => by
    rw [List.foldl_cons, launch_foldl_reduceOne c vs l, launch_reduceOne]

theorem thread?_foldl_reduceOne (c : Nat) (vs : List Bool) {id' : ThreadId} :
    ∀ (l : List (Nat × Arrival)) (M : Machine), id' ∉ l.map (fun y => (⟨c, y.1⟩ : ThreadId)) →
      (l.foldl (reduceOne c vs) M).thread? id' = M.thread? id'
  | [], _, _ => rfl
  | y :: l, M, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, thread?_foldl_reduceOne c vs l _ h.2,
      thread?_reduceOne_of_ne c vs M y (Ne.symm h.1)]

/-- The reduction leaves the launch record as it is. -/
theorem launch_reduce (M : Machine) (c : Nat) (ps : List (Nat × Arrival)) :
    (reduce M c ps).launch = M.launch :=
  launch_foldl_reduceOne c _ ps M

/-- And every thread the barrier does not complete for. -/
theorem thread?_reduce_of_not_mem (M : Machine) (c : Nat) (ps : List (Nat × Arrival))
    {id' : ThreadId} (h : id' ∉ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))) :
    (reduce M c ps).thread? id' = M.thread? id' :=
  thread?_foldl_reduceOne c _ ps M h

theorem foldl_reduceOne_of_none (c : Nat) (vs : List Bool) :
    ∀ (l : List (Nat × Arrival)) (M : Machine), (∀ y ∈ l, y.2.brings = none) →
      l.foldl (reduceOne c vs) M = M
  | [], _, _ => rfl
  | y :: l, M, h => by
    have hy : reduceOne c vs M y = M := by
      unfold reduceOne
      rw [h y List.mem_cons_self]
    rw [List.foldl_cons, hy]
    exact foldl_reduceOne_of_none c vs l M fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- **Where no arrival brings anything, the reduction changes nothing**: the barriers of
`bar.sync` and `bar.arrive`. -/
theorem reduce_of_none (M : Machine) (c : Nat) {ps : List (Nat × Arrival)}
    (h : ∀ y ∈ ps, y.2.brings = none) : reduce M c ps = M :=
  foldl_reduceOne_of_none c _ ps M h

/-- Such arrivals are of one kind. -/
theorem mixed_of_none {ps : List (Nat × Arrival)} (h : ∀ y ∈ ps, y.2.brings = none) :
    mixed ps = false := by
  unfold mixed
  cases ps with
  | nil => rfl
  | cons y r =>
    rw [List.any_eq_false]
    intro z hz
    rw [h y List.mem_cons_self, h z (List.mem_cons_of_mem _ hz)]
    simp

/-- The threads a barrier completes for have arrived at it. -/
theorem mem_arrivals_of_participants {M : Machine} {c a : Nat} {ps : List (Nat × Arrival)}
    (h : participants M c a = some ps) {y : Nat × Arrival} (hy : y ∈ ps) : y ∈ arrivals M c a := by
  unfold participants at h
  split at h
  · cases h
  · next z zs hz =>
    rw [hz]
    split at h
    · split at h
      · cases h; exact hy
      · cases h
    · unfold counted at h
      simp only [] at h
      split at h
      · cases h; rw [← hz]; exact (List.mem_filter.mp hy).1
      · cases h

/-- What `completes?` gives: a barrier the thread waits at, and the threads it completes
for. -/
theorem completes?_some {M : Machine} {a : Nat} {ps : List (Nat × Arrival)}
    (h : completes? M id = some (a, ps)) :
    waitsAt? M id = some a ∧ participants M id.cta a = some ps := by
  unfold completes? at h
  cases hw : waitsAt? M id with
  | none => rw [hw] at h; cases h
  | some b =>
    rw [hw] at h
    simp only [Option.bind_some] at h
    cases hp : participants M id.cta b with
    | none => rw [hp] at h; cases h
    | some qs =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      split at h
      · cases h; exact ⟨rfl, hp⟩
      · cases h

/-- A barrier that a thread which did not wait completes is complete for those threads. -/
theorem passes?_some {M : Machine} {a : Nat} {ps : List (Nat × Arrival)}
    (h : passes? M id = some (a, some ps)) : participants M id.cta a = some ps := by
  unfold passes? at h
  cases hm : meets? M id with
  | none => rw [hm] at h; cases h
  | some b =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ h.2

theorem launch_advanced (M : Machine) (id : ThreadId) : (advanced M id).launch = M.launch := by
  unfold advanced; split <;> rfl

theorem thread?_advanced_of_ne (M : Machine) {id id' : ThreadId} (h : id ≠ id') :
    (advanced M id).thread? id' = M.thread? id' := by
  unfold advanced
  split
  · exact Machine.thread?_setThread_of_ne _ _ h
  · rfl

theorem launch_clusterPassed (M : Machine) (id : ThreadId) :
    (clusterPassed M id).launch = M.launch := by
  unfold clusterPassed; split <;> rfl

theorem thread?_clusterPassed_of_ne (M : Machine) {id id' : ThreadId} (h : id ≠ id') :
    (clusterPassed M id).thread? id' = M.thread? id' := by
  unfold clusterPassed
  split
  · exact Machine.thread?_setThread_of_ne _ _ h
  · rfl

theorem launch_passed (M : Machine) (id : ThreadId) (a : Nat) (ps : List (Nat × Arrival)) :
    (passed M id a ps).launch = M.launch := by
  unfold passed
  split
  · exact (launch_release _ _ _ _).trans (launch_reduce _ _ _)
  · rw [launch_advanced]
    exact (launch_release _ _ _ _).trans (launch_reduce _ _ _)

/-- **What the step of a parked thread is, if it does not stop**: its barrier completes,
by the step of a thread that waited there for the other warps, or of one that did not
(`passed`: for whichever threads the barrier is complete, which may wait there); or a
thread that did not wait goes on from a barrier that is not complete, its warp having
arrived; or the thread goes on from the `barrier.cluster` instruction it stood at. -/
theorem resume_ok {s s' : Exec} (h : resume id s = .ok s') :
    (∃ a ps, completes? s.machine id = some (a, ps) ∧
      s' = { s with machine := release (reduce s.machine id.cta ps) id.cta a ps }) ∨
    (∃ a ps, completes? s.machine id = none ∧ passes? s.machine id = some (a, some ps) ∧
      s' = { s with machine := passed s.machine id a ps }) ∨
    (∃ a, completes? s.machine id = none ∧ passes? s.machine id = some (a, none) ∧
      s' = { s with machine := advanced s.machine id }) ∨
    (completes? s.machine id = none ∧ passes? s.machine id = none ∧
      s' = { s with machine := clusterPassed s.machine id }) := by
  unfold resume at h
  split at h
  · next a ps hc =>
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact .inl ⟨a, ps, hc, rfl⟩
  · next hc =>
    split at h
    · next a ps hp =>
      split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact .inr (.inl ⟨a, ps, hc, hp, rfl⟩)
    · next a hp => cases h; exact .inr (.inr (.inl ⟨a, hc, hp, rfl⟩))
    · next hp =>
      split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; exact .inr (.inr (.inr ⟨hc, hp, rfl⟩))
      · split at h <;> cases h

/-! ## The step a thread takes alone -/

/-- The record of a pass changes the thread and nothing else. -/
theorem launch_pass (site : Nat × Nat) (s : Exec) :
    (pass id site s).machine.launch = s.machine.launch := by
  unfold pass; split <;> rfl

theorem oracle_pass (site : Nat × Nat) (s : Exec) : (pass id site s).oracle = s.oracle := by
  unfold pass; split <;> rfl

theorem thread?_pass_of_ne (site : Nat × Nat) (s : Exec) {id' : ThreadId} (h : id ≠ id') :
    (pass id site s).machine.thread? id' = s.machine.thread? id' := by
  unfold pass; split <;> simp [Interp.setThread, Machine.thread?_setThread_of_ne _ _ h]

/-- The thread after the record of a pass: as it was, with the pass. -/
theorem thread?_pass (site : Nat × Nat) (s : Exec) :
    (pass id site s).machine.thread? id =
      (s.machine.thread? id).map fun t => { t with passed := site :: t.passed } := by
  unfold pass
  cases h : s.machine.thread? id with
  | none => simp [h]
  | some th =>
    simp only [Interp.setThread, Option.map_some]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h]; rfl)

/-- The step a thread takes alone is the step of the thread, and perhaps the record of a
pass. -/
theorem alone_eq {s s' : Exec} (h : alone sem m id s = .ok s') :
    ∃ s1, thread sem m id s = .ok s1 ∧ (s' = s1 ∨ ∃ site, s' = pass id site s1) := by
  unfold alone at h
  split at h
  · exact ⟨s', h, .inl rfl⟩
  · next site _ =>
    cases ht : thread sem m id s with
    | error e => rw [ht] at h; cases h
    | ok s1 => rw [ht] at h; cases h; exact ⟨s1, rfl, .inr ⟨site, rfl⟩⟩

theorem alone_launch {s s' : Exec} (h : alone sem m id s = .ok s') :
    s'.machine.launch = s.machine.launch := by
  obtain ⟨s1, h1, rfl | ⟨site, rfl⟩⟩ := alone_eq h
  · exact thread_launch h1
  · rw [launch_pass]; exact thread_launch h1

theorem alone_thread_of_ne {s s' : Exec} {id' : ThreadId} (hne : id ≠ id')
    (h : alone sem m id s = .ok s') : s'.machine.thread? id' = s.machine.thread? id' := by
  obtain ⟨s1, h1, rfl | ⟨site, rfl⟩⟩ := alone_eq h
  · exact thread_thread_of_ne hne h1
  · rw [thread?_pass_of_ne _ _ hne]; exact thread_thread_of_ne hne h1

theorem alone_oracle {s s' : Exec} (h : alone sem m id s = .ok s') :
    ∃ used, s.oracle = used ++ s'.oracle := by
  obtain ⟨s1, h1, rfl | ⟨site, rfl⟩⟩ := alone_eq h
  · exact thread_oracle h1
  · rw [oracle_pass]; exact thread_oracle h1

/-! ## An instruction that is not collective -/

theorem alignedSite?_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    alignedSite? sem m s.machine id = none := by
  unfold alignedSite?
  rw [h]
  rfl

theorem alone_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    alone sem m id s = thread sem m id s := by
  unfold alone
  rw [alignedSite?_of_plain h]

theorem meeting?_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    meeting? sem m id s = none := by
  unfold meeting?
  rw [h]

/-- At an instruction that is not collective, the step is the step of the thread. -/
theorem step_of_plain {s : Exec} (h : collective? sem m s.machine id = none)
    (hp : parked sem m s.machine id = false) : step sem m id s = thread sem m id s := by
  rw [step_eq s hp, meeting?_of_plain h]
  exact alone_of_plain h

/-- There the thread can always step. -/
theorem ready_of_plain {s : Exec} (h : collective? sem m s.machine id = none)
    (hp : parked sem m s.machine id = false) : ready sem m id s = true := by
  rw [ready_eq s hp, meeting?_of_plain h]

/-- And the step advances that thread alone. -/
theorem movers_of_plain {s : Exec} (h : collective? sem m s.machine id = none)
    (hp : parked sem m s.machine id = false) : movers sem m id s = [id] := by
  rw [movers_eq s hp, meeting?_of_plain h]

theorem allowed_of_plain {s : Exec} (h : collective? sem m s.machine id = none)
    (hp : parked sem m s.machine id = false) : Allowed sem m id s ↔ Admitted sem m id s := by
  rw [allowed_eq s hp, meeting?_of_plain h]

/-- There what the step can do is what the step of the thread can do. -/
theorem takes_of_plain {s : Exec} (h : collective? sem m s.machine id = none)
    (hp : parked sem m s.machine id = false)
    {out : Except Failure Exec} : Takes sem m id s out ↔ Behaves sem m id s out := by
  unfold Takes Behaves
  rw [allowed_of_plain h hp, step_of_plain h hp, ready_of_plain h hp]
  simp

/-- A thread that waits takes no step: it has no outcome, and does not fail. -/
theorem not_takes_of_not_ready {s : Exec} (h : ready sem m id s = false)
    (out : Except Failure Exec) : ¬ Takes sem m id s out := fun ht => by
  rw [ht.1] at h
  cases h

/-- A thread has at most one step from a state, alone or with its group: the oracle is
part of the state. -/
theorem takes_unique {s : Exec} {o1 o2 : Except Failure Exec}
    (h1 : Takes sem m id s o1) (h2 : Takes sem m id s o2) : o1 = o2 := by
  have h := h1.2.2.symm.trans h2.2.2
  cases o1 <;> cases o2 <;> simp [Except.mapError] at h <;> simp [h]

/-- **The module has no collective instruction, and none a thread waits at.** -/
def plain (sem : Semantics Form) (m : LModule Form) : Bool :=
  m.funcs.all fun f => (f.body.getD []).all fun st =>
    (sem.collective st.form).isNone && !sem.waits st.form

/-- The module has no collective instruction and no barrier: every step is the step of
one thread. A proof about such a module goes through it with the laws of thread steps
alone. -/
class Plain (sem : Semantics Form) (m : LModule Form) : Prop where
  plain : plain sem m = true

/-- A statement at which a thread of the module is, is one of the module. -/
theorem mem_of_stmt? {M : Machine} {id : ThreadId} {st : LStmt Form} (hs : stmt? m M id = some st) :
    ∃ f ∈ m.funcs, st ∈ f.body.getD [] := by
  unfold stmt? at hs
  obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp hs
  unfold Thread.stmt? at ht
  obtain ⟨fr, _, hfr⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨body, hb, hst⟩ := Option.bind_eq_some_iff.mp hfr
  obtain ⟨f, hf, hbody⟩ := Option.bind_eq_some_iff.mp hb
  exact ⟨f, List.mem_of_getElem? hf, by rw [hbody]; exact List.mem_of_getElem? hst⟩

/-- In a module without a collective instruction no thread is ever at one. -/
theorem Plain.collective? [h : Plain sem m] (M : Machine) (id : ThreadId) :
    Step.collective? sem m M id = none := by
  unfold Step.collective?
  cases hs : stmt? m M id with
  | none => rfl
  | some st =>
    obtain ⟨f, hf, hst⟩ := mem_of_stmt? hs
    have h1 := List.all_eq_true.mp h.plain f hf
    have h2 := List.all_eq_true.mp h1 st hst
    rw [Bool.and_eq_true] at h2
    have h3 : sem.collective st.form = none := by
      cases hc : sem.collective st.form with
      | none => rfl
      | some c => rw [hc] at h2; cases h2.1
    simp [h3]

/-- And no thread is ever parked. -/
theorem Plain.parked [h : Plain sem m] (M : Machine) (id : ThreadId) :
    Step.parked sem m M id = false := by
  unfold Step.parked
  cases hs : stmt? m M id with
  | none => simp
  | some st =>
    obtain ⟨f, hf, hst⟩ := mem_of_stmt? hs
    have h1 := List.all_eq_true.mp h.plain f hf
    have h2 := List.all_eq_true.mp h1 st hst
    rw [Bool.and_eq_true] at h2
    have h3 : sem.waits st.form = false := by simpa using h2.2
    simp [h3]

/-! ## What a group does not change -/

theorem accepts_launch {table : Nat → Option (List Nat)} :
    ∀ {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec},
      accepts m table ms s = .ok s' → s'.machine.launch = s.machine.launch
  | [], s, s', h => by cases h; rfl
  | (j, c, o) :: rest, s, s', h => by
    unfold accepts at h
    cases h1 : thread (acting (c.accept (Launch.lane j.thread) o table)) m j s with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      exact (accepts_launch (ms := rest) h).trans (thread_launch h1)

theorem accepts_thread_of_not_mem {table : Nat → Option (List Nat)} {id' : ThreadId} :
    ∀ {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec},
      id' ∉ ms.map (·.1) → accepts m table ms s = .ok s' →
      s'.machine.thread? id' = s.machine.thread? id'
  | [], s, s', _, h => by cases h; rfl
  | (j, c, o) :: rest, s, s', hn, h => by
    unfold accepts at h
    cases h1 : thread (acting (c.accept (Launch.lane j.thread) o table)) m j s with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      have hne : j ≠ id' := fun e => hn (by simp [e])
      have hrest : id' ∉ rest.map (·.1) := fun hm => hn (by simp at hm ⊢; exact .inr hm)
      exact (accepts_thread_of_not_mem hrest h).trans (thread_thread_of_ne hne h1)

theorem accepts_oracle {table : Nat → Option (List Nat)} :
    ∀ {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec},
      accepts m table ms s = .ok s' → ∃ used, s.oracle = used ++ s'.oracle
  | [], s, s', h => by cases h; exact ⟨[], rfl⟩
  | (j, c, o) :: rest, s, s', h => by
    unfold accepts at h
    cases h1 : thread (acting (c.accept (Launch.lane j.thread) o table)) m j s with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨u1, e1⟩ := thread_oracle h1
      obtain ⟨u2, e2⟩ := accepts_oracle (ms := rest) h
      exact ⟨u1 ++ u2, by rw [List.append_assoc, ← e2]; exact e1⟩

/-! ## What a step does not change -/

/-- The launch record does not change. -/
theorem step_launch_of_running {s s' : Exec} (hp : parked sem m s.machine id = false)
    (h : step sem m id s = .ok s') :
    s'.machine.launch = s.machine.launch := by
  rw [step_eq s hp] at h
  cases hm : meeting? sem m id s with
  | none => rw [hm] at h; exact alone_launch h
  | some r =>
    rw [hm] at h
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | none => cases h
      | some ms =>
        have h' : accepts m (brought ms) ms (enter id s) = .ok s' := h
        have := accepts_launch h'
        exact this

/-- A thread that is not among those the step advances is as it was. -/
theorem step_thread_of_not_mem_of_running {s s' : Exec} {id' : ThreadId}
    (hp : parked sem m s.machine id = false)
    (hn : id' ∉ movers sem m id s) (h : step sem m id s = .ok s') :
    s'.machine.thread? id' = s.machine.thread? id' := by
  rw [step_eq s hp] at h
  rw [movers_eq s hp] at hn
  cases hm : meeting? sem m id s with
  | none =>
    rw [hm] at h hn
    exact alone_thread_of_ne (fun e => hn (by simp [e])) h
  | some r =>
    rw [hm] at h hn
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | none => cases h
      | some ms =>
        have h' : accepts m (brought ms) ms (enter id s) = .ok s' := h
        exact (accepts_thread_of_not_mem hn h').trans (Machine.thread?_markStarted _ _ _)

/-- The oracle is only used up, from the front. -/
theorem step_oracle_of_running {s s' : Exec} (hp : parked sem m s.machine id = false)
    (h : step sem m id s = .ok s') :
    ∃ used, s.oracle = used ++ s'.oracle := by
  rw [step_eq s hp] at h
  cases hm : meeting? sem m id s with
  | none => rw [hm] at h; exact alone_oracle h
  | some r =>
    rw [hm] at h
    cases r with
    | error e => cases h
    | ok o =>
      cases o with
      | none => cases h
      | some ms =>
        have h' : accepts m (brought ms) ms (enter id s) = .ok s' := h
        obtain ⟨u, hu⟩ := accepts_oracle h'
        exact ⟨u, hu⟩

/-- What a parked thread's step advances: the threads that had arrived at its barrier, if
it is complete. -/
theorem movers_of_parked {s : Exec} (hp : parked sem m s.machine id = true) {a : Nat}
    {ps : List (Nat × Arrival)} (hc : completes? s.machine id = some (a, ps)) :
    movers sem m id s = ps.map fun y => ⟨id.cta, y.1⟩ := by
  unfold movers
  rw [if_pos hp, hc]

/-- The same for a barrier that a thread which did not wait completes. -/
theorem movers_of_passes {s : Exec} (hp : parked sem m s.machine id = true) {a : Nat}
    {ps : List (Nat × Arrival)} (hc : completes? s.machine id = none)
    (hq : passes? s.machine id = some (a, some ps)) :
    movers sem m id s =
      (if ps.any (·.1 == id.thread) then [] else [id]) ++ ps.map fun y => ⟨id.cta, y.1⟩ := by
  unfold movers
  rw [if_pos hp, hc, hq]

/-- A thread that goes on from a barrier it did not wait at advances itself. -/
theorem movers_of_goes {s : Exec} (hp : parked sem m s.machine id = true) {a : Nat}
    (hc : completes? s.machine id = none) (hq : passes? s.machine id = some (a, none)) :
    movers sem m id s = [id] := by
  unfold movers
  rw [if_pos hp, hc, hq]

/-- A thread that goes on from a `barrier.cluster` instruction advances itself. -/
theorem movers_of_cluster {s : Exec} (hp : parked sem m s.machine id = true)
    (hc : completes? s.machine id = none) (hq : passes? s.machine id = none) :
    movers sem m id s = [id] := by
  unfold movers
  rw [if_pos hp, hc, hq]

/-- The launch record does not change. -/
theorem step_launch {s s' : Exec} (h : step sem m id s = .ok s') :
    s'.machine.launch = s.machine.launch := by
  cases hp : parked sem m s.machine id with
  | false => exact step_launch_of_running hp h
  | true =>
    rw [step_of_parked hp] at h
    rcases resume_ok h with ⟨a, ps, _, rfl⟩ | ⟨a, ps, _, _, rfl⟩ | ⟨a, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (launch_release _ _ _ _).trans (launch_reduce _ _ _)
    · exact launch_passed _ _ _ _
    · exact launch_advanced _ _
    · exact launch_clusterPassed _ _

/-- A thread that is not among those the step advances is as it was. -/
theorem step_thread_of_not_mem {s s' : Exec} {id' : ThreadId}
    (hn : id' ∉ movers sem m id s) (h : step sem m id s = .ok s') :
    s'.machine.thread? id' = s.machine.thread? id' := by
  cases hp : parked sem m s.machine id with
  | false => exact step_thread_of_not_mem_of_running hp hn h
  | true =>
    rw [step_of_parked hp] at h
    rcases resume_ok h with ⟨a, ps, hc, rfl⟩ | ⟨a, ps, hc, hq, rfl⟩ | ⟨a, hc, hq, rfl⟩ |
      ⟨hc, hq, rfl⟩
    · rw [movers_of_parked hp hc] at hn
      exact (thread?_release_of_not_mem _ _ _ _ hn).trans (thread?_reduce_of_not_mem _ _ _ hn)
    · rw [movers_of_passes hp hc hq, List.mem_append, not_or] at hn
      have hrel := (thread?_release_of_not_mem (reduce s.machine id.cta ps) id.cta a ps hn.2).trans
        (thread?_reduce_of_not_mem _ _ _ hn.2)
      show (passed s.machine id a ps).thread? id' = _
      unfold passed
      split
      · exact hrel
      · next hor =>
        have hmem : ¬ (ps.any (·.1 == id.thread) = true) := fun h => hor (by rw [h]; rfl)
        have hne : id ≠ id' := fun e => hn.1 (by rw [if_neg hmem]; exact List.mem_singleton.mpr e.symm)
        rw [thread?_advanced_of_ne _ hne]
        exact hrel
    · rw [movers_of_goes hp hc hq] at hn
      exact thread?_advanced_of_ne _ (fun e => hn (by rw [e]; exact List.mem_singleton.mpr rfl))
    · rw [movers_of_cluster hp hc hq] at hn
      exact thread?_clusterPassed_of_ne _
        (fun e => hn (by rw [e]; exact List.mem_singleton.mpr rfl))

/-- The oracle is only used up, from the front. -/
theorem step_oracle {s s' : Exec} (h : step sem m id s = .ok s') :
    ∃ used, s.oracle = used ++ s'.oracle := by
  cases hp : parked sem m s.machine id with
  | false => exact step_oracle_of_running hp h
  | true =>
    rw [step_of_parked hp] at h
    rcases resume_ok h with ⟨a, ps, _, rfl⟩ | ⟨a, ps, _, _, rfl⟩ | ⟨a, _, _, rfl⟩ |
        ⟨_, _, rfl⟩ <;>
      exact ⟨[], rfl⟩

/-! ## Who a step advances -/

/-- The threads the mask names are running. -/
theorem running_of_mem_named {M : Machine} {mask : Nat} {j : ThreadId}
    (h : j ∈ named M id mask) : M.running j = true := by
  unfold named at h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  have hi' : (if M.running ⟨id.cta, Launch.warp id.thread * warpSize + i⟩ = true then
      some (⟨id.cta, Launch.warp id.thread * warpSize + i⟩ : ThreadId) else none) = some j := hi
  split at hi'
  · next hr => cases hi'; exact hr
  · cases hi'

/-- The threads that have all arrived are those that were asked, in that order. -/
theorem fst_of_mapM_arrived {own : Meet} {s : Exec} :
    ∀ {ids : List ThreadId} {cs : List (ThreadId × Collective)},
      (ids.mapM fun j => (arrived sem m own s j).map (j, ·)) = some cs → cs.map (·.1) = ids
  | [], cs, h => by cases h; rfl
  | j :: rest, cs, h => by
    rw [List.mapM_cons] at h
    cases ha : arrived sem m own s j with
    | none => rw [ha] at h; cases h
    | some c =>
      rw [ha] at h
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
      cases hr : (rest.mapM fun j => (arrived sem m own s j).map (j, ·)) with
      | none => rw [hr] at h; cases h
      | some cs' =>
        rw [hr] at h
        cases h
        simp [fst_of_mapM_arrived hr]

/-- Reading the offers keeps the threads and their order. -/
theorem fst_of_offers {s : Exec} :
    ∀ {cs : List (ThreadId × Collective)} {ms : List (ThreadId × Collective × List Nat)},
      offers m s cs = .ok ms → ms.map (·.1) = cs.map (·.1)
  | [], ms, h => by cases h; rfl
  | (j, c) :: rest, ms, h => by
    unfold offers at h
    cases hp : peek m j c.offer s with
    | error e => rw [hp] at h; cases h
    | ok d =>
      rw [hp] at h
      cases hr : offers m s rest with
      | error e => rw [hr] at h; cases h
      | ok ms' =>
        rw [hr] at h
        cases h
        simp [fst_of_offers hr]

/-- A meeting is that of a collective instruction whose guard holds: of the threads its
mask names, or, for an aligned one, of the warp. -/
theorem meeting_of_meeting? {s : Exec} {o : Option (List (ThreadId × Collective × List Nat))}
    (h : meeting? sem m id s = some (.ok o)) :
    ∃ st c, collective? sem m s.machine id = some (st, c) ∧
      guardHolds m id st (enter id s) = .ok true ∧
      ((c.aligned = false ∧ .ok o = meeting sem m id c (enter id s)) ∨
       (c.aligned = true ∧ .ok o = alignedMeeting sem m id st c (enter id s))) := by
  unfold meeting? at h
  split at h
  · cases h
  · next st c hc =>
    split at h
    · next hg =>
      refine ⟨st, c, hc, hg, ?_⟩
      have h' := Option.some.inj h
      by_cases ha : c.aligned = true
      · rw [if_pos ha] at h'
        exact .inr ⟨ha, h'.symm⟩
      · rw [if_neg ha] at h'
        exact .inl ⟨by simpa using ha, h'.symm⟩
    · split at h
      · cases Option.some.inj h
      · cases h
    · cases h

/-! ### The meeting of an aligned instruction -/

/-- The threads of a warp are in the CTA and the warp of the thread. -/
theorem mem_warpOf {j : ThreadId} (h : j ∈ warpOf id) :
    j.cta = id.cta ∧ Launch.warp j.thread = Launch.warp id.thread := by
  unfold warpOf at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hlt : i < 32 := by simpa [warpSize] using List.mem_range.mp hi
  refine ⟨rfl, ?_⟩
  show (Launch.warp id.thread * warpSize + i) / warpSize = Launch.warp id.thread
  simp only [warpSize]
  omega

/-- Threads of one warp have the same warp. -/
theorem warpOf_congr {j : ThreadId} (h1 : j.cta = id.cta)
    (h2 : Launch.warp j.thread = Launch.warp id.thread) : warpOf j = warpOf id := by
  unfold warpOf
  rw [h1, h2]

/-- A thread is in its warp. -/
theorem self_mem_warpOf (id : ThreadId) : id ∈ warpOf id := by
  unfold warpOf
  refine List.mem_map.mpr ⟨Launch.lane id.thread, List.mem_range.mpr ?_, ?_⟩
  · show id.thread % warpSize < warpSize
    exact Nat.mod_lt _ (by decide)
  · have : Launch.warp id.thread * warpSize + Launch.lane id.thread = id.thread := by
      show id.thread / warpSize * warpSize + id.thread % warpSize = id.thread
      simp only [warpSize]
      omega
    rw [this]

/-- Guards that were all read and all hold. -/
theorem guardHolds_of_guards {st : LStmt Form} {s : Exec} :
    ∀ {js : List ThreadId} {gs : List Bool}, guards m st s js = .ok gs → gs.all (·) = true →
      ∀ j ∈ js, guardHolds m j st s = .ok true
  | [], _, _, _, _, hj => absurd hj List.not_mem_nil
  | k :: js, gs, h, hall, j, hj => by
    unfold guards at h
    cases hk : guardHolds m k st s with
    | error e => rw [hk] at h; cases h
    | ok g =>
      rw [hk] at h
      cases hr : guards m st s js with
      | error e => rw [hr] at h; cases h
      | ok gs' =>
        rw [hr] at h
        cases h
        rw [List.all_cons, Bool.and_eq_true] at hall
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hk, hall.1]
        · exact guardHolds_of_guards hr hall.2 j hj

/-- **What a meeting of an aligned instruction is, if there is one**: its members are the
threads asked for, in that order; they are running; they are at the place; and the guard
holds for each. -/
theorem alignedAt_inv {lanes : List ThreadId} {pos : Option (Nat × Nat × Nat × Nat)}
    {st : LStmt Form} {c : Collective} {s : Exec}
    {ms : List (ThreadId × Collective × List Nat)}
    (h : alignedAt sem m lanes pos st c s = .ok (some ms)) :
    ms.map (·.1) = lanes ∧ (∀ j ∈ lanes, s.machine.running j = true) ∧
      (∀ j ∈ lanes, position? s.machine j = pos) ∧
      (∀ j ∈ lanes, guardHolds m j st s = .ok true) := by
  unfold alignedAt at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hrun =>
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next hpos =>
            cases hg : guards m st s lanes with
            | error e => rw [hg] at h; cases h
            | ok gs =>
              rw [hg] at h
              simp only [Except.bind] at h
              split at h
              · next hall =>
                refine ⟨?_, fun j hj => ?_, fun j hj => ?_, guardHolds_of_guards hg hall⟩
                · cases ht : terms m c s lanes with
                  | error e => rw [ht] at h; cases h
                  | ok ts =>
                    rw [ht] at h
                    simp only [] at h
                    split at h
                    · cases ho : offers m s (lanes.map (·, c)) with
                      | error e => rw [ho] at h; cases h
                      | ok ms' =>
                        rw [ho] at h
                        cases h
                        rw [fst_of_offers ho]
                        simp [List.map_map, Function.comp_def]
                    · cases h
                · have := hrun
                  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at this
                  have h2 := this j hj
                  simpa using h2
                · exact eq_of_beq (List.all_eq_true.mp hpos j hj)
              · cases h
          · cases h

/-- The members of a meeting are the threads its terms name, in the order of their
lanes. -/
theorem members_of_meeting {c : Collective} {s : Exec} {own : Meet}
    {ms : List (ThreadId × Collective × List Nat)} (ho : peek m id c.meets s = .ok own)
    (h : meeting sem m id c s = .ok (some ms)) : ms.map (·.1) = named s.machine id own.mask := by
  unfold meeting at h
  rw [ho] at h
  simp only [Except.bind] at h
  split at h
  · split at h
    · cases h
    · next cs hcs =>
      cases hf : offers m s cs with
      | error e => rw [hf] at h; cases h
      | ok ms' =>
        rw [hf] at h
        cases h
        rw [fst_of_offers hf, fst_of_mapM_arrived hcs]
  · cases h

/-- The members of a meeting are running threads. -/
theorem running_of_mem_meeting {c : Collective} {s : Exec}
    {ms : List (ThreadId × Collective × List Nat)} (h : meeting sem m id c s = .ok (some ms))
    {j : ThreadId} (hj : j ∈ ms.map (·.1)) : s.machine.running j = true := by
  cases ho : peek m id c.meets s with
  | error e => unfold meeting at h; rw [ho] at h; cases h
  | ok own =>
    rw [members_of_meeting ho h] at hj
    exact running_of_mem_named hj

/-- A step advances the thread it is named by, and threads that are running. -/
theorem running_of_mem_movers_of_running {s : Exec} {id' : ThreadId}
    (hp : parked sem m s.machine id = false) (h : id' ∈ movers sem m id s) :
    id' = id ∨ s.machine.running id' = true := by
  rw [movers_eq s hp] at h
  cases hm : meeting? sem m id s with
  | none => rw [hm] at h; exact .inl (by simpa using h)
  | some r =>
    rw [hm] at h
    cases r with
    | error e => exact .inl (by simpa using h)
    | ok o =>
      cases o with
      | none => exact .inl (by simpa using h)
      | some ms =>
        right
        have h' : id' ∈ ms.map (·.1) := h
        obtain ⟨st, c, _, _, hcase⟩ := meeting_of_meeting? hm
        have hrun : (enter id s).machine.running id' = true := by
          rcases hcase with ⟨_, hr⟩ | ⟨_, hr⟩
          · exact running_of_mem_meeting hr.symm h'
          · obtain ⟨hfst, hrun, _⟩ := alignedAt_inv hr.symm
            exact hrun id' (hfst ▸ h')
        unfold Machine.running at hrun ⊢
        rw [show (enter id s).machine.thread? id' = s.machine.thread? id' from
          Machine.thread?_markStarted _ _ _] at hrun
        exact hrun

/-! ## Who is running after a step of a parked thread

A barrier that completes changes the threads it completes for, and one of them may have
exited: a thread that went on from `bar.arrive` and returned still has its arrival, which
the completion takes. It does not bring such a thread back, and it ends none. -/

/-- Replacing a thread by one that has exited or not as it had leaves who is running. -/
theorem running_setThread_of_done {M : Machine} {id : ThreadId} {th t : Thread}
    (hth : M.thread? id = some th) (hd : t.done = th.done) (j : ThreadId) :
    (M.setThread id t).running j = M.running j := by
  unfold Machine.running
  by_cases hj : id = j
  · subst hj
    rw [Machine.thread?_setThread_same _ _ _ (by rw [hth]; rfl), hth]
    simp only [hd]
  · rw [Machine.thread?_setThread_of_ne _ _ hj]

theorem done_released (a : Nat) (th : Thread) : (released a th).done = th.done := by
  unfold released
  dsimp only
  split
  · rw [Thread.done_modifyTop]; rfl
  · split
    · rw [Thread.done_modifyTop]; rfl
    · rfl

theorem running_releaseOne (c a : Nat) (M : Machine) (y : Nat × Arrival) (j : ThreadId) :
    (releaseOne c a M y).running j = M.running j := by
  unfold releaseOne
  split
  · next th hth => exact running_setThread_of_done hth (done_released a th) j
  · rfl

theorem running_foldl_releaseOne (c a : Nat) (j : ThreadId) :
    ∀ (l : List (Nat × Arrival)) (M : Machine),
      (l.foldl (releaseOne c a) M).running j = M.running j
  | [], _ => rfl
  | y :: l, M => by
    rw [List.foldl_cons, running_foldl_releaseOne c a j l, running_releaseOne]

/-- A barrier that completes leaves every thread running or not as it was. -/
theorem running_release (M : Machine) (c a : Nat) (ps : List (Nat × Arrival)) (j : ThreadId) :
    (release M c a ps).running j = M.running j :=
  running_foldl_releaseOne c a j ps M

theorem running_reduceOne (c : Nat) (vs : List Bool) (M : Machine) (y : Nat × Arrival)
    (j : ThreadId) : (reduceOne c vs M y).running j = M.running j := by
  unfold reduceOne
  split
  · next b th _ hth => exact running_setThread_of_done hth (Thread.done_modifyTop _ _) j
  · rfl

theorem running_foldl_reduceOne (c : Nat) (vs : List Bool) (j : ThreadId) :
    ∀ (l : List (Nat × Arrival)) (M : Machine),
      (l.foldl (reduceOne c vs) M).running j = M.running j
  | [], _ => rfl
  | y :: l, M => by
    rw [List.foldl_cons, running_foldl_reduceOne c vs j l, running_reduceOne]

theorem running_reduce (M : Machine) (c : Nat) (ps : List (Nat × Arrival)) (j : ThreadId) :
    (reduce M c ps).running j = M.running j :=
  running_foldl_reduceOne c _ j ps M

theorem running_advanced (M : Machine) (id j : ThreadId) :
    (advanced M id).running j = M.running j := by
  unfold advanced
  split
  · next th hth => exact running_setThread_of_done hth (Thread.done_modifyTop _ _) j
  · rfl

theorem running_clusterPassed (M : Machine) (id j : ThreadId) :
    (clusterPassed M id).running j = M.running j := by
  unfold clusterPassed
  split
  · next th hth =>
    refine running_setThread_of_done hth ?_ j
    show (th.modifyTop (·.advance)).done = th.done
    exact Thread.done_modifyTop _ _
  · rfl

theorem running_passed (M : Machine) (id : ThreadId) (a : Nat) (ps : List (Nat × Arrival))
    (j : ThreadId) : (passed M id a ps).running j = M.running j := by
  unfold passed
  split
  · rw [running_release, running_reduce]
  · rw [running_advanced, running_release, running_reduce]

/-- **The step of a parked thread leaves every thread running or not as it was.** -/
theorem running_resume {s s' : Exec} (h : resume id s = .ok s') (j : ThreadId) :
    s'.machine.running j = s.machine.running j := by
  rcases resume_ok h with ⟨a, ps, _, rfl⟩ | ⟨a, ps, _, _, rfl⟩ | ⟨a, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · show (release (reduce s.machine id.cta ps) id.cta a ps).running j = _
    rw [running_release, running_reduce]
  · exact running_passed _ _ _ _ _
  · exact running_advanced _ _ _
  · exact running_clusterPassed _ _ _

/-- **A step brings no thread back that has exited**: a thread other than the one that
names the step, which is not running, is not running afterwards. (It may have changed: a
barrier that completes takes the arrival of a thread that has exited.) -/
theorem step_not_running {s s' : Exec} {id' : ThreadId} (hne : id' ≠ id)
    (hr : s.machine.running id' = false) (h : step sem m id s = .ok s') :
    s'.machine.running id' = false := by
  cases hp : parked sem m s.machine id with
  | true =>
    rw [step_of_parked hp] at h
    rw [running_resume h, hr]
  | false =>
    have hn : id' ∉ movers sem m id s := fun hm => by
      rcases running_of_mem_movers_of_running hp hm with e | hrun
      · exact hne e
      · rw [hr] at hrun; cases hrun
    unfold Machine.running
    rw [step_thread_of_not_mem hn h]
    exact hr

end Step

end PTX
