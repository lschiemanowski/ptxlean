module

public import PTXLean.Core.Step.Lemmas

/-!
# Steps of a group: laws

`Step.step` is the step a schedule names: that of one thread, or that of the group the
thread meets at a collective instruction (`Step/Basic.lean`).

* `Step.step_eq`: the step by cases: no meeting, and it is the step of the thread; a
  meeting in which all have arrived, and each member does its part; one in which a member
  has not arrived, and there is no step.
* At an instruction that is not collective nothing is new (`step_of_plain`,
  `ready_of_plain`, `movers_of_plain`, `takes_of_plain`). A module without a collective
  instruction is `Plain`, and every thread of it is always at such an instruction
  (`Plain.collective?`).

What a step cannot do, alone or as a group:

* `Step.step_launch`: the launch record does not change.
* `Step.step_thread_of_not_mem`: a thread that is not among the `movers` of the step is as
  it was.
* `Step.step_oracle`: the oracle is only used up, from the front.
* `Step.running_of_mem_movers`: the step advances the thread it is named by and threads
  that are running, and no other.
* `Step.not_takes_of_not_ready`: a thread that waits takes no step, and so does not fail.
-/

@[expose] public section

namespace PTX

universe u v

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}

/-! ## The step, by cases -/

/-- The step by what the thread meets. -/
theorem step_eq (s : Exec) :
    step sem m id s =
      match meeting? sem m id s with
      | none   => thread sem m id s
      | some r => r.bind fun
        | some ms => accepts m (brought ms) ms (enter id s)
        | none    =>
          Interp.unsupported "a thread that waits for the others its instruction names" := by
  unfold step meeting?
  cases hc : collective? sem m s.machine id with
  | none => rfl
  | some p =>
    obtain ⟨st, c⟩ := p
    show (match guardHolds m id st (enter id s) with
        | .ok true => group sem m id c s
        | _        => thread sem m id s) =
      match (match guardHolds m id st (enter id s) with
          | .ok true => some (meeting sem m id c (enter id s))
          | _        => none) with
      | none   => thread sem m id s
      | some r => r.bind fun
        | some ms => accepts m (brought ms) ms (enter id s)
        | none    =>
          Interp.unsupported "a thread that waits for the others its instruction names"
    cases guardHolds m id st (enter id s) with
    | error e => rfl
    | ok g => cases g <;> rfl

/-! ## An instruction that is not collective -/

theorem meeting?_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    meeting? sem m id s = none := by
  unfold meeting?
  rw [h]

/-- At an instruction that is not collective, the step is the step of the thread. -/
theorem step_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    step sem m id s = thread sem m id s := by
  rw [step_eq, meeting?_of_plain h]

/-- There the thread can always step. -/
theorem ready_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    ready sem m id s = true := by
  unfold ready
  rw [meeting?_of_plain h]

/-- And the step advances that thread alone. -/
theorem movers_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    movers sem m id s = [id] := by
  unfold movers
  rw [meeting?_of_plain h]

theorem allowed_of_plain {s : Exec} (h : collective? sem m s.machine id = none) :
    Allowed sem m id s ↔ Admitted sem m id s := by
  unfold Allowed
  rw [meeting?_of_plain h]

/-- There what the step can do is what the step of the thread can do. -/
theorem takes_of_plain {s : Exec} (h : collective? sem m s.machine id = none)
    {out : Except Failure Exec} : Takes sem m id s out ↔ Behaves sem m id s out := by
  unfold Takes Behaves
  rw [allowed_of_plain h, step_of_plain h, ready_of_plain h]
  simp

/-- A thread that waits takes no step: it has no outcome, and does not fail. -/
theorem not_takes_of_not_ready {s : Exec} (h : ready sem m id s = false)
    (out : Except Failure Exec) : ¬ Takes sem m id s out := fun ht => by
  rw [ht.1] at h
  cases h

/-- **The module has no collective instruction.** -/
def plain (sem : Semantics Form) (m : LModule Form) : Bool :=
  m.funcs.all fun f => (f.body.getD []).all fun st => (sem.collective st.form).isNone

/-- The module has no collective instruction: every step is the step of one thread. A
proof about such a module goes through it with the laws of thread steps alone. -/
class Plain (sem : Semantics Form) (m : LModule Form) : Prop where
  plain : plain sem m = true

/-- In a module without a collective instruction no thread is ever at one. -/
theorem Plain.collective? [h : Plain sem m] (M : Machine) (id : ThreadId) :
    Step.collective? sem m M id = none := by
  unfold Step.collective?
  cases hs : stmt? m M id with
  | none => rfl
  | some st =>
    have hmem : ∃ f ∈ m.funcs, st ∈ f.body.getD [] := by
      unfold stmt? at hs
      obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp hs
      unfold Thread.stmt? at ht
      obtain ⟨fr, _, hfr⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨body, hb, hst⟩ := Option.bind_eq_some_iff.mp hfr
      obtain ⟨f, hf, hbody⟩ := Option.bind_eq_some_iff.mp hb
      exact ⟨f, List.mem_of_getElem? hf, by rw [hbody]; exact List.mem_of_getElem? hst⟩
    obtain ⟨f, hf, hst⟩ := hmem
    have h1 := List.all_eq_true.mp h.plain f hf
    have h2 := List.all_eq_true.mp h1 st hst
    have h3 : sem.collective st.form = none := by
      cases hc : sem.collective st.form with
      | none => rfl
      | some c => rw [hc] at h2; cases h2
    simp [h3]

/-! ## What a group does not change -/

theorem accepts_launch {table : Nat → Option (List Nat)} :
    ∀ {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec},
      accepts m table ms s = .ok s' → s'.machine.launch = s.machine.launch
  | [], s, s', h => by cases h; rfl
  | (j, c, o) :: rest, s, s', h => by
    unfold accepts at h
    cases h1 : thread (acting (c.accept o table)) m j s with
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
    cases h1 : thread (acting (c.accept o table)) m j s with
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
    cases h1 : thread (acting (c.accept o table)) m j s with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨u1, e1⟩ := thread_oracle h1
      obtain ⟨u2, e2⟩ := accepts_oracle (ms := rest) h
      exact ⟨u1 ++ u2, by rw [List.append_assoc, ← e2]; exact e1⟩

/-! ## What a step does not change -/

/-- The launch record does not change. -/
theorem step_launch {s s' : Exec} (h : step sem m id s = .ok s') :
    s'.machine.launch = s.machine.launch := by
  rw [step_eq] at h
  cases hm : meeting? sem m id s with
  | none => rw [hm] at h; exact thread_launch h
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
theorem step_thread_of_not_mem {s s' : Exec} {id' : ThreadId}
    (hn : id' ∉ movers sem m id s) (h : step sem m id s = .ok s') :
    s'.machine.thread? id' = s.machine.thread? id' := by
  rw [step_eq] at h
  unfold movers at hn
  cases hm : meeting? sem m id s with
  | none =>
    rw [hm] at h hn
    exact thread_thread_of_ne (fun e => hn (by simp [e])) h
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
theorem step_oracle {s s' : Exec} (h : step sem m id s = .ok s') :
    ∃ used, s.oracle = used ++ s'.oracle := by
  rw [step_eq] at h
  cases hm : meeting? sem m id s with
  | none => rw [hm] at h; exact thread_oracle h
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

/-- The members of a meeting are among the threads its mask names. -/
theorem fst_of_mapM_zip {α : Type v} :
    ∀ {l : List (ThreadId × Option α)} {ms : List (ThreadId × α)},
      (l.mapM fun (x : ThreadId × Option α) => x.2.map (x.1, ·)) = some ms →
      ms.map (·.1) = l.map (·.1)
  | [], ms, h => by cases h; rfl
  | (j, o) :: rest, ms, h => by
    rw [List.mapM_cons] at h
    cases o with
    | none => cases h
    | some a =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
      cases hr : (rest.mapM fun (x : ThreadId × Option α) => x.2.map (x.1, ·)) with
      | none => rw [hr] at h; cases h
      | some ms' =>
        rw [hr] at h
        cases h
        simp [fst_of_mapM_zip hr]

/-- A meeting is that of a collective instruction whose guard holds. -/
theorem meeting_of_meeting? {s : Exec}
    {r : Except Stop (Option (List (ThreadId × Collective × List Nat)))}
    (h : meeting? sem m id s = some r) :
    ∃ st c, collective? sem m s.machine id = some (st, c) ∧
      guardHolds m id st (enter id s) = .ok true ∧ r = meeting sem m id c (enter id s) := by
  unfold meeting? at h
  split at h
  · cases h
  · next st c hc =>
    split at h
    · next hg => exact ⟨st, c, hc, hg, (Option.some.inj h).symm⟩
    · cases h

/-- The members of a meeting are running threads. -/
theorem running_of_mem_meeting {c : Collective} {s : Exec}
    {ms : List (ThreadId × Collective × List Nat)} (h : meeting sem m id c s = .ok (some ms))
    {j : ThreadId} (hj : j ∈ ms.map (·.1)) : s.machine.running j = true := by
  unfold meeting at h
  cases ho : peek m id c.meets s with
  | error e => rw [ho] at h; cases h
  | ok own =>
    rw [ho] at h
    simp only [Except.bind] at h
    split at h
    · cases hmp : (named s.machine id own.mask).mapM (arrival sem m own s) with
      | error e => rw [hmp] at h; cases h
      | ok offers =>
        rw [hmp] at h
        simp only [Except.map, Except.ok.injEq] at h
        have hf := fst_of_mapM_zip h
        rw [hf] at hj
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        exact running_of_mem_named (List.of_mem_zip (a := x.1) (b := x.2) hx).1
    · cases h

/-- A step advances the thread it is named by, and threads that are running. -/
theorem running_of_mem_movers {s : Exec} {id' : ThreadId} (h : id' ∈ movers sem m id s) :
    id' = id ∨ s.machine.running id' = true := by
  unfold movers at h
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
        obtain ⟨st, c, _, _, hr⟩ := meeting_of_meeting? hm
        have hrun := running_of_mem_meeting hr.symm h'
        unfold Machine.running at hrun ⊢
        rw [show (enter id s).machine.thread? id' = s.machine.thread? id' from
          Machine.thread?_markStarted _ _ _] at hrun
        exact hrun

end Step

end PTX
