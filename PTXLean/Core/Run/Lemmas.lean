module

public import PTXLean.Core.Run.Basic

/-!
# Runs: laws

Runs taken apart and put together, so that clients do not unfold `Run.exec`:

* `Run.behaves_nil`, `Run.behaves_cons`, `Run.behaves_singleton`: a behaviour is a step
  that is a behaviour of a thread that is running and can step (`Step.Takes`), and then a
  behaviour from the state it gives; or a step that fails, as the last.
* `Run.behaves_append`, `Run.Behaves.append`, `Run.Behaves.step`: behaviours one after
  the other are a behaviour, and a behaviour splits at every point of its schedule.
* `Run.behaves_unique`: a schedule has at most one behaviour from a state.

What a run cannot do, for any instruction set:

* `Run.exec_launch`: the launch record does not change.
* `Run.exec_thread_of_unmoved`: a thread that no step of the run advances is as it was;
  in a module without a collective instruction that is every thread the schedule does
  not name (`Run.exec_thread_of_not_mem`).
* `Run.exec_oracle`: the oracle is only used up, from the front.

The end of a launch:

* `Machine.running_eq_false_of_done`, `Run.behaves_of_done`: when every thread has exited
  none is running, and the only behaviour is to stay. `Machine.done_of_not_running` is
  the converse: when no thread is running, every thread has exited.

One thread (`Run.Sole`):

* `Run.sole_of_init`: the start of a launch of one CTA of one thread.
* `Run.behaves_sole`: the schedule of a behaviour names that thread only.
* `Run.behaves_of_completes`: if the launch ends, every behaviour is a prefix of that run
  and does not fail.
* `Run.completes_unique`, `Run.ends_unique`, `Run.not_fails_of_ends`: it ends under one
  schedule, in one state, and does not fail.
* `Run.done_of_sole`: when that thread has exited, every thread has.

Steps of one thread, one after the other (`Run.Reaches`):

* `Run.Reaches.refl`, `Run.Reaches.step`, `Run.Reaches.trans`: no step, one step that is a
  behaviour of a running thread, and two stretches in a row, whose numbers of steps add up.
* `Run.Reaches.ends`: if every thread has exited at the end, the launch ends there.
-/

@[expose] public section

namespace PTX

universe u

namespace Machine

/-- A thread whose state is the same is running or not as before. -/
theorem running_congr {M M' : Machine} {id : ThreadId} (h : M'.thread? id = M.thread? id) :
    M'.running id = M.running id := by
  unfold running
  rw [h]

/-- When no thread is running, every thread has exited. -/
theorem done_of_not_running {M : Machine} (h : ∀ id, M.running id = false) : M.done = true := by
  unfold Machine.done
  rw [List.all_eq_true]
  intro c hc
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hth : M.thread? ⟨i, j⟩ = some (M.ctas[i].threads[j]) := by
    simp [Machine.thread?, hi, hj]
  simpa [Machine.running, hth] using h ⟨i, j⟩

/-- When every thread has exited, none is running. -/
theorem running_eq_false_of_done {M : Machine} (h : M.done = true) (id : ThreadId) :
    M.running id = false := by
  unfold running
  cases ht : M.thread? id with
  | none => rfl
  | some t =>
    unfold thread? at ht
    obtain ⟨c, hc, hth⟩ := Option.bind_eq_some_iff.mp ht
    have h1 := List.all_eq_true.mp h c (List.mem_of_getElem? hc)
    have h2 := List.all_eq_true.mp h1 t (List.mem_of_getElem? hth)
    simp [h2]

end Machine

namespace Run

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form}

/-! ## The run as executed -/

@[simp] theorem exec_nil (s : Exec) : exec sem m [] s = .ok s := rfl

theorem exec_cons (id : ThreadId) (ids : Schedule) (s : Exec) :
    exec sem m (id :: ids) s = (Step.step sem m id s).bind (exec sem m ids) := rfl

/-- A run that does not stop is a step that does not stop, and then a run. -/
theorem exec_cons_ok {id : ThreadId} {ids : Schedule} {s s' : Exec} :
    exec sem m (id :: ids) s = .ok s' ↔
      ∃ s1, Step.step sem m id s = .ok s1 ∧ exec sem m ids s1 = .ok s' := by
  rw [exec_cons]
  cases h : Step.step sem m id s with
  | error e =>
    constructor
    · intro h'; cases h'
    · rintro ⟨_, h1, _⟩; cases h1
  | ok s1 =>
    constructor
    · intro h'; exact ⟨s1, rfl, h'⟩
    · rintro ⟨s2, h1, h2⟩; cases h1; exact h2

/-- One schedule after another. -/
theorem exec_append (xs ys : Schedule) (s : Exec) :
    exec sem m (xs ++ ys) s = (exec sem m xs s).bind (exec sem m ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons id xs ih =>
    rw [List.cons_append, exec_cons, exec_cons]
    cases Step.step sem m id s with
    | error e => rfl
    | ok s1 => exact ih s1

/-- The launch record does not change. -/
theorem exec_launch {ids : Schedule} {s s' : Exec} (h : exec sem m ids s = .ok s') :
    s'.machine.launch = s.machine.launch := by
  induction ids generalizing s with
  | nil => cases h; rfl
  | cons id ids ih =>
    obtain ⟨s1, h1, h2⟩ := exec_cons_ok.mp h
    exact (ih h2).trans (Step.step_launch h1)

/-- A thread that no step of the run advances is as it was. -/
theorem exec_thread_of_unmoved {ids : Schedule} {s s' : Exec} {id' : ThreadId}
    (hn : Unmoved sem m id' ids s) (h : exec sem m ids s = .ok s') :
    s'.machine.thread? id' = s.machine.thread? id' := by
  induction ids generalizing s with
  | nil => cases h; rfl
  | cons id ids ih =>
    obtain ⟨s1, h1, h2⟩ := exec_cons_ok.mp h
    exact (ih (hn.2 s1 h1) h2).trans (Step.step_thread_of_not_mem hn.1 h1)

/-- In a module without a collective instruction, a thread the schedule does not name is
advanced by no step. -/
theorem unmoved_of_not_mem [Step.Plain sem m] {id' : ThreadId} :
    ∀ {ids : Schedule} {s : Exec}, id' ∉ ids → Unmoved sem m id' ids s
  | [], _, _ => trivial
  | id :: ids, s, hn => by
    refine ⟨?_, fun s1 _ => unmoved_of_not_mem fun hm => hn (List.mem_cons_of_mem _ hm)⟩
    rw [Step.movers_of_plain (Step.Plain.collective? s.machine id) (Step.Plain.parked s.machine id)]
    intro hm
    exact hn (by simp at hm; simp [hm])

/-- In a module without a collective instruction, a thread that takes no step is as it
was. With a collective instruction that is not so: a thread is also advanced by the step
of its group that another member is named for (`exec_thread_of_unmoved`). -/
theorem exec_thread_of_not_mem [Step.Plain sem m] {ids : Schedule} {s s' : Exec}
    {id' : ThreadId} (hn : id' ∉ ids) (h : exec sem m ids s = .ok s') :
    s'.machine.thread? id' = s.machine.thread? id' :=
  exec_thread_of_unmoved (unmoved_of_not_mem hn) h

/-- The oracle is only used up, from the front. -/
theorem exec_oracle {ids : Schedule} {s s' : Exec} (h : exec sem m ids s = .ok s') :
    ∃ used, s.oracle = used ++ s'.oracle := by
  induction ids generalizing s with
  | nil => cases h; exact ⟨[], rfl⟩
  | cons id ids ih =>
    obtain ⟨s1, h1, h2⟩ := exec_cons_ok.mp h
    obtain ⟨u1, e1⟩ := Step.step_oracle h1
    obtain ⟨u2, e2⟩ := ih h2
    exact ⟨u1 ++ u2, by rw [List.append_assoc, ← e2]; exact e1⟩

/-! ## Behaviours -/

/-- The only behaviour of the empty schedule is to stay. -/
theorem behaves_nil {s : Exec} {out : Except Failure Exec} :
    Behaves sem m [] s out ↔ out = .ok s := by
  constructor
  · rintro ⟨_, h⟩
    cases out with
    | error f => cases h
    | ok s' => cases h; rfl
  · rintro rfl; exact ⟨trivial, rfl⟩

/-- A behaviour, taken apart at its first step: the thread is running, and either the step
it takes is a behaviour that does not fail (`Step.Takes`, which says that it can step) and
the rest is a behaviour from the state it gives, or its step fails and is the last. -/
theorem behaves_cons {id : ThreadId} {ids : Schedule} {s : Exec} {out : Except Failure Exec} :
    Behaves sem m (id :: ids) s out ↔
      s.machine.running id = true ∧
        ((∃ s1, Step.Takes sem m id s (.ok s1) ∧ Behaves sem m ids s1 out) ∨
         (∃ f, Step.Takes sem m id s (.error f) ∧ ids = [] ∧ out = .error f)) := by
  constructor
  · rintro ⟨⟨hr, hy, ha, hrest, hlast⟩, he⟩
    refine ⟨hr, ?_⟩
    rw [exec_cons] at he
    cases ht : Step.step sem m id s with
    | error e =>
      rw [ht] at he
      cases out with
      | ok s' => cases he
      | error f =>
        cases he
        exact .inr ⟨f, ⟨hy, ha, ht⟩, hlast _ ht, rfl⟩
    | ok s1 =>
      rw [ht] at he
      exact .inl ⟨s1, ⟨hy, ha, ht⟩, hrest s1 ht, he⟩
  · rintro ⟨hr, ⟨s1, ⟨hy, ha, ht⟩, har, her⟩ | ⟨f, ⟨hy, ha, ht⟩, rfl, rfl⟩⟩
    · have ht' : Step.step sem m id s = .ok s1 := ht
      refine ⟨⟨hr, hy, ha, fun s2 h2 => ?_, fun e h2 => ?_⟩, ?_⟩
      · rw [ht'] at h2; cases h2; exact har
      · rw [ht'] at h2; cases h2
      · rw [exec_cons, ht']; exact her
    · have ht' : Step.step sem m id s = .error (.failed f) := ht
      refine ⟨⟨hr, hy, ha, fun s2 h2 => ?_, fun _ _ => rfl⟩, ?_⟩
      · rw [ht'] at h2; cases h2
      · rw [exec_cons, ht']; rfl

/-- One step as a run. -/
theorem behaves_singleton {id : ThreadId} {s : Exec} {out : Except Failure Exec} :
    Behaves sem m [id] s out ↔ s.machine.running id = true ∧ Step.Takes sem m id s out := by
  rw [behaves_cons]
  constructor
  · rintro ⟨hr, ⟨s1, hs, hb⟩ | ⟨f, hs, _, rfl⟩⟩
    · rw [behaves_nil.mp hb]; exact ⟨hr, hs⟩
    · exact ⟨hr, hs⟩
  · rintro ⟨hr, hs⟩
    cases out with
    | ok s1 => exact ⟨hr, .inl ⟨s1, hs, behaves_nil.mpr rfl⟩⟩
    | error f => exact ⟨hr, .inr ⟨f, hs, rfl, rfl⟩⟩

/-- A step that does not fail, and then a behaviour. -/
theorem Behaves.take {id : ThreadId} {ids : Schedule} {s s1 : Exec} {out : Except Failure Exec}
    (hr : s.machine.running id = true) (hs : Step.Takes sem m id s (.ok s1))
    (hb : Behaves sem m ids s1 out) : Behaves sem m (id :: ids) s out :=
  behaves_cons.mpr ⟨hr, .inl ⟨s1, hs, hb⟩⟩

/-- In a module without a collective instruction: a step of the thread that does not
fail, and then a behaviour. -/
theorem Behaves.step [Step.Plain sem m] {id : ThreadId} {ids : Schedule} {s s1 : Exec}
    {out : Except Failure Exec}
    (hr : s.machine.running id = true) (hs : Step.Behaves sem m id s (.ok s1))
    (hb : Behaves sem m ids s1 out) : Behaves sem m (id :: ids) s out :=
  Behaves.take hr ((Step.takes_of_plain (Step.Plain.collective? _ _) (Step.Plain.parked _ _)).mpr hs) hb

/-- A behaviour splits at every point of its schedule: the first part did not fail and
the second is a behaviour from the state it gives, or the first part failed and there is
no second. -/
theorem behaves_append {xs ys : Schedule} {s : Exec} {out : Except Failure Exec} :
    Behaves sem m (xs ++ ys) s out ↔
      (∃ s1, Behaves sem m xs s (.ok s1) ∧ Behaves sem m ys s1 out) ∨
      (∃ f, Behaves sem m xs s (.error f) ∧ ys = [] ∧ out = .error f) := by
  induction xs generalizing s with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h; exact .inl ⟨s, behaves_nil.mpr rfl, h⟩
    · rintro (⟨s1, h1, h2⟩ | ⟨f, h1, _⟩)
      · cases behaves_nil.mp h1; exact h2
      · cases behaves_nil.mp h1
  | cons id xs ih =>
    rw [List.cons_append, behaves_cons]
    constructor
    · rintro ⟨hr, ⟨s1, hs, hb⟩ | ⟨f, hs, hnil, rfl⟩⟩
      · rcases ih.mp hb with ⟨s2, h1, h2⟩ | ⟨f, h1, hy, rfl⟩
        · exact .inl ⟨s2, behaves_cons.mpr ⟨hr, .inl ⟨s1, hs, h1⟩⟩, h2⟩
        · exact .inr ⟨f, behaves_cons.mpr ⟨hr, .inl ⟨s1, hs, h1⟩⟩, hy, rfl⟩
      · obtain ⟨hx, hy⟩ := List.append_eq_nil_iff.mp hnil
        exact .inr ⟨f, behaves_cons.mpr ⟨hr, .inr ⟨f, hs, hx, rfl⟩⟩, hy, rfl⟩
    · rintro (⟨s2, h1, h2⟩ | ⟨f, h1, hy, rfl⟩)
      · obtain ⟨hr, ⟨s1, hs, hb⟩ | ⟨f, _, _, hf⟩⟩ := behaves_cons.mp h1
        · exact ⟨hr, .inl ⟨s1, hs, ih.mpr (.inl ⟨s2, hb, h2⟩)⟩⟩
        · cases hf
      · obtain ⟨hr, ⟨s1, hs, hb⟩ | ⟨f', hs, hx, hf⟩⟩ := behaves_cons.mp h1
        · exact ⟨hr, .inl ⟨s1, hs, ih.mpr (.inr ⟨f, hb, hy, rfl⟩)⟩⟩
        · cases hf
          exact ⟨hr, .inr ⟨f, hs, by rw [hx, hy]; rfl, rfl⟩⟩

/-- A behaviour that does not fail, and then a behaviour from the state it gives. -/
theorem Behaves.append {xs ys : Schedule} {s s1 : Exec} {out : Except Failure Exec}
    (h1 : Behaves sem m xs s (.ok s1)) (h2 : Behaves sem m ys s1 out) :
    Behaves sem m (xs ++ ys) s out :=
  behaves_append.mpr (.inl ⟨s1, h1, h2⟩)

/-- A schedule has at most one behaviour from a state: the oracle is part of the state. -/
theorem behaves_unique {ids : Schedule} {s : Exec} {o1 o2 : Except Failure Exec}
    (h1 : Behaves sem m ids s o1) (h2 : Behaves sem m ids s o2) : o1 = o2 := by
  have h := h1.2.symm.trans h2.2
  cases o1 <;> cases o2 <;> simp [Except.mapError] at h <;> simp [h]

/-- When every thread has exited, the only behaviour is to stay. -/
theorem behaves_of_done {ids : Schedule} {s : Exec} {out : Except Failure Exec}
    (hd : s.machine.done = true) (h : Behaves sem m ids s out) : ids = [] ∧ out = .ok s := by
  cases ids with
  | nil => exact ⟨rfl, behaves_nil.mp h⟩
  | cons id ids =>
    have hr := (behaves_cons.mp h).1
    rw [Machine.running_eq_false_of_done hd] at hr
    cases hr

/-! ## One thread -/

/-- At the start of a launch of one CTA of one thread, no other thread is running. -/
theorem sole_of_init {l : Launch} {st : Start} {M : Machine} (h : Machine.init m l st = some M)
    (hg : l.grid.count = 1) (hb : l.block.count = 1) : Sole M ⟨0, 0⟩ := by
  intro id' hne
  have hs := Machine.isSome_thread?_init h id'
  have hhas : l.has id' = false := by
    obtain ⟨cta, thread⟩ := id'
    unfold Launch.has
    rw [hg, hb]
    cases cta with
    | succ k => simp
    | zero =>
      cases thread with
      | zero => exact absurd rfl hne
      | succ k => simp
  rw [hhas] at hs
  unfold Machine.running
  cases ht : M.thread? id' with
  | none => rfl
  | some t => rw [ht] at hs; cases hs

/-- A step of the one thread leaves it the only one. -/
theorem Sole.step {id : ThreadId} {s s1 : Exec} (hs : Sole s.machine id)
    (h : Step.step sem m id s = .ok s1) : Sole s1.machine id := fun id' hne => by
  have hn : id' ∉ Step.movers sem m id s := fun hm => by
    rcases Step.running_of_mem_movers hm with e | hr
    · exact hne e
    · rw [hs id' hne] at hr; cases hr
  rw [Machine.running_congr (Step.step_thread_of_not_mem hn h)]
  exact hs id' hne

/-- With one thread, the schedule of a behaviour names that thread only: it is determined
by its length. -/
theorem behaves_sole {id : ThreadId} {ids : Schedule} {s : Exec} {out : Except Failure Exec}
    (hs : Sole s.machine id) (h : Behaves sem m ids s out) :
    ids = List.replicate ids.length id := by
  induction ids generalizing s with
  | nil => rfl
  | cons id' ids ih =>
    obtain ⟨hr, hrest⟩ := behaves_cons.mp h
    have hid : id' = id := by
      apply Classical.byContradiction
      intro hne
      rw [hs id' hne] at hr
      cases hr
    subst hid
    rcases hrest with ⟨s1, hstep, hb⟩ | ⟨f, _, hnil, _⟩
    · have := ih (hs.step hstep.2.2) hb
      rw [List.length_cons, List.replicate_succ, ← this]
    · subst hnil; rfl

/-- With one thread, if the launch ends, every behaviour is a prefix of that run: it does
not fail, and it does not go on after the end. -/
theorem behaves_of_completes {id : ThreadId} {ids ids' : Schedule} {s s' : Exec}
    {out : Except Failure Exec} (hs : Sole s.machine id) (hc : Completes sem m ids s s')
    (h : Behaves sem m ids' s out) : ∃ s1, out = .ok s1 ∧ ids' <+: ids := by
  have e1 := behaves_sole hs hc.1
  have e2 := behaves_sole hs h
  rcases Nat.le_total ids'.length ids.length with hle | hle
  · -- the behaviour is a part of the run that ends
    have hsplit : ids = ids' ++ List.replicate (ids.length - ids'.length) id := by
      rw [e2, List.length_replicate, List.replicate_append_replicate]
      rw [Nat.add_sub_cancel' hle]; exact e1
    have hc1 := hc.1
    rw [hsplit] at hc1
    rcases behaves_append.mp hc1 with ⟨s1, hb1, _⟩ | ⟨f, _, _, hf⟩
    · exact ⟨s1, behaves_unique h hb1, ⟨_, hsplit.symm⟩⟩
    · cases hf
  · -- the behaviour is at least as long as the run that ends: it is that run
    have hsplit : ids' = ids ++ List.replicate (ids'.length - ids.length) id := by
      rw [e1, List.length_replicate, List.replicate_append_replicate]
      rw [Nat.add_sub_cancel' hle]; exact e2
    have h' := h
    rw [hsplit] at h'
    rcases behaves_append.mp h' with ⟨s1, hb1, hb2⟩ | ⟨f, hb1, _, _⟩
    · cases behaves_unique hb1 hc.1
      obtain ⟨hnil, hout⟩ := behaves_of_done hc.2 hb2
      rw [hnil, List.append_nil] at hsplit
      exact ⟨s', hout, by rw [hsplit]; exact List.prefix_refl _⟩
    · cases behaves_unique hb1 hc.1

/-- With one thread, a launch ends under one schedule and in one state. -/
theorem completes_unique {id : ThreadId} {ids1 ids2 : Schedule} {s s1 s2 : Exec}
    (hs : Sole s.machine id) (h1 : Completes sem m ids1 s s1) (h2 : Completes sem m ids2 s s2) :
    ids1 = ids2 ∧ s1 = s2 := by
  obtain ⟨_, _, p12⟩ := behaves_of_completes hs h2 h1.1
  obtain ⟨_, _, p21⟩ := behaves_of_completes hs h1 h2.1
  have hlen : ids1.length = ids2.length := Nat.le_antisymm p12.length_le p21.length_le
  have hids : ids1 = ids2 := by
    rw [behaves_sole hs h1.1, behaves_sole hs h2.1, hlen]
  subst hids
  exact ⟨rfl, Except.ok.inj (behaves_unique h1.1 h2.1)⟩

/-- With one thread, a launch ends in one state. -/
theorem ends_unique {id : ThreadId} {s s1 s2 : Exec} (hs : Sole s.machine id)
    (h1 : Ends sem m s s1) (h2 : Ends sem m s s2) : s1 = s2 := by
  obtain ⟨_, c1⟩ := h1
  obtain ⟨_, c2⟩ := h2
  exact (completes_unique hs c1 c2).2

/-- With one thread, a launch that ends does not fail. -/
theorem not_fails_of_ends {id : ThreadId} {s s' : Exec} (hs : Sole s.machine id)
    (h : Ends sem m s s') (f : Failure) : ¬ Fails sem m s f := by
  rintro ⟨ids', hf⟩
  obtain ⟨ids, hc⟩ := h
  obtain ⟨_, hout, _⟩ := behaves_of_completes hs hc hf
  cases hout

/-- When the one thread that could run has exited, every thread has. -/
theorem done_of_sole {M : Machine} {id : ThreadId} (hs : Sole M id)
    (h : M.running id = false) : M.done = true := by
  unfold Machine.done
  rw [List.all_eq_true]
  intro c hc
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hth : M.thread? ⟨i, j⟩ = some (M.ctas[i].threads[j]) := by
    simp [Machine.thread?, hi, hj]
  have hr : M.running ⟨i, j⟩ = false := by
    by_cases e : (⟨i, j⟩ : ThreadId) = id
    · rw [e]; exact h
    · exact hs _ e
  simpa [Machine.running, hth] using hr

/-! ## Steps of one thread, one after the other -/

theorem Reaches.refl (id : ThreadId) (s : Exec) : Reaches sem m id 0 s s :=
  behaves_nil.mpr rfl

/-- One step that a running thread takes, alone or with its group. -/
theorem Reaches.take {id : ThreadId} {s s1 : Exec} (hr : s.machine.running id = true)
    (hs : Step.Takes sem m id s (.ok s1)) : Reaches sem m id 1 s s1 :=
  Behaves.take hr hs (behaves_nil.mpr rfl)

/-- In a module without a collective instruction: one step that is a behaviour of a
running thread. -/
theorem Reaches.step [Step.Plain sem m] {id : ThreadId} {s s1 : Exec}
    (hr : s.machine.running id = true)
    (hs : Step.Behaves sem m id s (.ok s1)) : Reaches sem m id 1 s s1 :=
  Behaves.step hr hs (behaves_nil.mpr rfl)

/-- Two stretches in a row: their numbers of steps add up. -/
theorem Reaches.trans {id : ThreadId} {j k : Nat} {s s1 s2 : Exec}
    (h1 : Reaches sem m id j s s1) (h2 : Reaches sem m id k s1 s2) :
    Reaches sem m id (j + k) s s2 := by
  unfold Reaches
  rw [← List.replicate_append_replicate]
  exact h1.append h2

/-- If every thread has exited where the steps end, the launch ends there. -/
theorem Reaches.ends {id : ThreadId} {k : Nat} {s s' : Exec} (h : Reaches sem m id k s s')
    (hd : s'.machine.done = true) : Ends sem m s s' :=
  ⟨_, h, hd⟩

end Run

end PTX
