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

* `Step.alignedAt_inv`: what the meeting of an aligned instruction is, if there is one:
  its members are the lanes of the warp, in order, running, and at the place.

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
    show (if c.aligned = true then
          (alignedMeeting m id st c (enter id s)).bind fun
            | some ms => accepts m (brought ms) ms (enter id s)
            | none    =>
              Interp.unsupported "a thread that waits for the others its instruction names"
        else
          match guardHolds m id st (enter id s) with
          | .ok true => group sem m id c s
          | _        => thread sem m id s) =
      match (if c.aligned = true then some (alignedMeeting m id st c (enter id s))
          else
            match guardHolds m id st (enter id s) with
            | .ok true => some (meeting sem m id c (enter id s))
            | _        => none) with
      | none   => thread sem m id s
      | some r => r.bind fun
        | some ms => accepts m (brought ms) ms (enter id s)
        | none    =>
          Interp.unsupported "a thread that waits for the others its instruction names"
    by_cases ha : c.aligned = true
    · rw [if_pos ha, if_pos ha]
    · rw [if_neg ha, if_neg ha]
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

/-- A meeting is that of a collective instruction whose guard holds, or that of an aligned
one. -/
theorem meeting_of_meeting? {s : Exec}
    {r : Except Stop (Option (List (ThreadId × Collective × List Nat)))}
    (h : meeting? sem m id s = some r) :
    ∃ st c, collective? sem m s.machine id = some (st, c) ∧
      ((c.aligned = false ∧ guardHolds m id st (enter id s) = .ok true ∧
          r = meeting sem m id c (enter id s)) ∨
       (c.aligned = true ∧ r = alignedMeeting m id st c (enter id s))) := by
  unfold meeting? at h
  split at h
  · cases h
  · next st c hc =>
    split at h
    · next ha => exact ⟨st, c, hc, .inr ⟨ha, (Option.some.inj h).symm⟩⟩
    · next ha =>
      split at h
      · next hg =>
        exact ⟨st, c, hc, .inl ⟨by simpa using ha, hg, (Option.some.inj h).symm⟩⟩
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

/-- **What a meeting of an aligned instruction is, if there is one**: its members are the
threads asked for, in that order; they are running; and they are at the place. -/
theorem alignedAt_inv {lanes : List ThreadId} {pos : Option (Nat × Nat × Nat)}
    {st : LStmt Form} {c : Collective} {s : Exec}
    {ms : List (ThreadId × Collective × List Nat)}
    (h : alignedAt m lanes pos st c s = .ok (some ms)) :
    ms.map (·.1) = lanes ∧ (∀ j ∈ lanes, s.machine.running j = true) ∧
      (∀ j ∈ lanes, position? s.machine j = pos) := by
  unfold alignedAt at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hrun =>
      split at h
      · next hpos =>
        refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
        · cases hg : guards m st s lanes with
          | error e => rw [hg] at h; cases h
          | ok gs =>
            rw [hg] at h
            simp only [Except.bind] at h
            split at h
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
            · split at h
              · cases h
                simp [List.map_map, Function.comp_def]
              · cases h
        · have := hrun
          simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at this
          have h2 := this j hj
          simpa using h2
        · exact eq_of_beq (List.all_eq_true.mp hpos j hj)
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
        obtain ⟨st, c, _, hcase⟩ := meeting_of_meeting? hm
        have hrun : (enter id s).machine.running id' = true := by
          rcases hcase with ⟨_, _, hr⟩ | ⟨_, hr⟩
          · exact running_of_mem_meeting hr.symm h'
          · obtain ⟨hfst, hrun, _⟩ := alignedAt_inv hr.symm
            exact hrun id' (hfst ▸ h')
        unfold Machine.running at hrun ⊢
        rw [show (enter id s).machine.thread? id' = s.machine.thread? id' from
          Machine.thread?_markStarted _ _ _] at hrun
        exact hrun

end Step

end PTX
