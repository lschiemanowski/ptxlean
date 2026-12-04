module

public import PTXLean.Core.Trace.Basic

/-!
# The trace of a run: lemmas

* `ofRun_append`: the trace of two stretches of a schedule, one after the other, is the
  trace of the first and then that of the second from the state the first ends in; a
  stretch that stops has the trace it has alone (`ofRun_append_of_error`).
* `ofStep_parked`, `ofStep_alone`: the step that completes a barrier has one event, which
  names the threads the step moves on (`Step.movers`), and none if it fails; the events
  of a thread at an ordinary instruction are those of its own step.
* `id_of_mem_ofThread`: the events of the step of a thread are of that thread.
* `raceFree_of_synchronized`: a synchronized trace has no data race.
-/

@[expose] public section

namespace PTX

universe u

namespace Trace

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form}

@[simp] theorem ofRun_nil (s : Exec) : ofRun sem m [] s = [] := rfl

theorem ofRun_cons_ok {id : ThreadId} {ids : Run.Schedule} {s s' : Exec}
    (h : Step.step sem m id s = .ok s') :
    ofRun sem m (id :: ids) s = ofStep sem m id s ++ ofRun sem m ids s' := by
  show ofStep sem m id s ++ _ = _
  rw [h]

theorem ofRun_cons_error {id : ThreadId} {ids : Run.Schedule} {s : Exec} {e : Stop}
    (h : Step.step sem m id s = .error e) : ofRun sem m (id :: ids) s = ofStep sem m id s := by
  show ofStep sem m id s ++ _ = _
  rw [h]
  exact List.append_nil _

/-- **The trace of two stretches**: that of the first, and then that of the second from
the state the first ends in. -/
theorem ofRun_append : ∀ (xs ys : Run.Schedule) {s s1 : Exec},
    Run.exec sem m xs s = .ok s1 →
    ofRun sem m (xs ++ ys) s = ofRun sem m xs s ++ ofRun sem m ys s1
  | [], _, _, _, h => by
    cases h
    rfl
  | id :: xs, ys, s, s1, h => by
    have h' : (Step.step sem m id s).bind (Run.exec sem m xs) = .ok s1 := h
    cases hs : Step.step sem m id s with
    | error e => rw [hs] at h'; cases h'
    | ok s' =>
      rw [hs] at h'
      rw [List.cons_append, ofRun_cons_ok hs, ofRun_cons_ok hs, ofRun_append xs ys h',
        List.append_assoc]

/-- A stretch that stops has the trace it has alone, whatever follows it in the
schedule. -/
theorem ofRun_append_of_error : ∀ (xs ys : Run.Schedule) {s : Exec} {e : Stop},
    Run.exec sem m xs s = .error e → ofRun sem m (xs ++ ys) s = ofRun sem m xs s
  | [], _, _, _, h => by cases h
  | id :: xs, ys, s, e, h => by
    have h' : (Step.step sem m id s).bind (Run.exec sem m xs) = .error e := h
    cases hs : Step.step sem m id s with
    | error e' => rw [List.cons_append, ofRun_cons_error hs, ofRun_cons_error hs]
    | ok s' =>
      rw [hs] at h'
      rw [List.cons_append, ofRun_cons_ok hs, ofRun_cons_ok hs, ofRun_append_of_error xs ys h']

/-- **The step that completes a barrier has one event, the completion**, for the threads
whose arrivals it takes (`Step.movers`): those that are parked there go on, and one that
has gone on before, or has exited, only loses its arrival. -/
theorem ofStep_parked {id : ThreadId} {s : Exec} {a : Nat} {ps : List (Nat × Arrival)}
    (hp : Step.parked sem m s.machine id = true)
    (hc : Step.completes? s.machine id = some (a, ps))
    (hal : (ps.any (·.2.aligned) && Step.missing s.machine id.cta ps) = false)
    (hm : Step.mixed ps = false) :
    ofStep sem m id s = [.barrier id.cta a (Step.movers sem m id s) (ps.any (·.2.aligned))
      ((ps.filter (·.2.waits)).map fun y => ⟨id.cta, y.1⟩)] := by
  unfold ofStep Step.movers
  simp only [hp, ↓reduceIte, hc, hal, hm, Bool.false_eq_true]

/-- The step that would complete a barrier and fails, because a thread an aligned
instruction asks for has exited, has no events. -/
theorem ofStep_parked_missing {id : ThreadId} {s : Exec} {a : Nat} {ps : List (Nat × Arrival)}
    (hp : Step.parked sem m s.machine id = true)
    (hc : Step.completes? s.machine id = some (a, ps))
    (hal : (ps.any (·.2.aligned) && Step.missing s.machine id.cta ps) = true) :
    ofStep sem m id s = [] := by
  unfold ofStep
  simp only [hp, ↓reduceIte, hc, hal]

/-- A parked thread whose barrier is not complete, and which is not one that only meets
its warp there or stands at a `barrier.cluster` instruction, has no events: its step, if
a schedule names it, stops. -/
theorem ofStep_waiting {id : ThreadId} {s : Exec}
    (hp : Step.parked sem m s.machine id = true) (hc : Step.completes? s.machine id = none)
    (hq : Step.passes? s.machine id = none) (hcl : Step.clusterStop? s.machine id = none) :
    ofStep sem m id s = [] := by
  unfold ofStep
  simp only [hp, ↓reduceIte, hc, hq, hcl]

/-- **At an ordinary instruction the events of a step are those of the thread's own
step.** -/
theorem ofStep_alone {id : ThreadId} {s : Exec}
    (hp : Step.parked sem m s.machine id = false) (hm : Step.meeting? sem m id s = none) :
    ofStep sem m id s = ofThread sem m id s := by
  unfold ofStep
  simp only [hp, Bool.false_eq_true, ↓reduceIte, hm]

/-- The memory operations of an operation on an `mbarrier` object are by its thread. -/
theorem id_of_ofMbar {id : ThreadId} {s : Exec} {space : Option StateSpace} {addr : Nat}
    (op : MbarOp) (ans : Option (Mbar.Seen × op.result)) {o : Op}
    (h : Event.op o ∈ ofMbar id s space addr op ans) : o.id = id := by
  cases op with
  | arrive count drop noComplete sync =>
    cases ans with
    | none => simp [ofMbar] at h
    | some x =>
      simp only [ofMbar, Option.map_some, Option.getD_some, List.mem_cons] at h
      rcases h with h | h
      · cases h; rfl
      · split at h <;> simp at h
  | test probe sync =>
    cases ans with
    | none => simp [ofMbar] at h
    | some x =>
      simp only [ofMbar, Option.map_some, Option.getD_some, List.mem_cons] at h
      rcases h with h | h
      · cases h; rfl
      · split at h <;> simp at h
  | init count => cases List.mem_singleton.mp h; rfl
  | inval => cases List.mem_singleton.mp h; rfl
  | expect n =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    cases e; rfl
  | complete n =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    cases e; rfl

/-- A delivery is no memory operation. -/
theorem op_not_mem_deliveries {id : ThreadId} {s : Exec} (e : Prog.Performed Eff) {o : Op} :
    Event.op o ∉ deliveries id s e := by
  intro h
  have hl : ∀ (space : Option StateSpace) (addr : Nat) (seen : Mbar.Seen),
      Event.op o ∉ landed id s space addr seen := fun space addr seen hm => by
    obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hm
    obtain ⟨_, _, e⟩ := List.mem_map.mp hx
    cases e
  unfold deliveries at h
  split at h
  · next ans =>
    cases ans with
    | none => cases h
    | some x => exact hl _ _ _ h
  · next ans =>
    cases ans with
    | none => cases h
    | some x => exact hl _ _ _ h
  · next ans =>
    cases ans with
    | none => cases h
    | some x => exact hl _ _ _ h
  · cases h

/-- The memory operations of a program a thread runs are by that thread. -/
theorem id_of_mem_recorded {α : Type} {id : ThreadId} {p : Prog Eff α} {s : Exec} {o : Op}
    (h : Event.op o ∈ recorded m id p s) : o.id = id := by
  unfold recorded at h
  split at h
  · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hq with hq | hq
    · exact absurd hq (op_not_mem_deliveries q)
    · unfold ofPerformed at hq
      split at hq
      · obtain ⟨_, _, e⟩ := List.mem_map.mp hq
        cases e; rfl
      · obtain ⟨_, _, e⟩ := List.mem_map.mp hq
        cases e; rfl
      · cases List.mem_singleton.mp hq; rfl
      · split at hq
        · cases hq
        · cases List.mem_singleton.mp hq; rfl
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e
      · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp hq)
        obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
        cases e
      · exact id_of_ofMbar _ _ hq
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e; rfl
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
        cases e; rfl
      · cases hq
  · cases h

/-- **The memory operations of the step of a thread are by that thread.** -/
theorem id_of_mem_ofThread {id : ThreadId} {s : Exec} {o : Op}
    (h : Event.op o ∈ ofThread sem m id s) : o.id = id := by
  unfold ofThread at h
  split at h
  · split at h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases List.mem_append.mp h with h | h
        · exact id_of_mem_recorded h
        · split at h
          · split at h
            · cases h
            · rcases List.mem_cons.mp h with h | h
              · cases h
              · cases h
          · cases h
    · cases h
  · cases h

/-- A check that asks less passes where one that asks more does. -/
theorem scan_mono {bad bad' : Op → Op → Bool} (hb : ∀ x y, bad' x y = true → bad x y = true)
    (x : Op) : ∀ (tr : List Event) (A : After),
    scan bad x A tr = true → scan bad' x A tr = true
  | [], _, _ => rfl
  | .op y :: r, A, h => by
    have h' : ((!bad x y || A.base.contains (.agent y.agent)) &&
        scan bad x (step x A (.op y)) r) = true := h
    show ((!bad' x y || A.base.contains (.agent y.agent)) &&
        scan bad' x (step x A (.op y)) r) = true
    rw [Bool.and_eq_true] at h' ⊢
    refine ⟨?_, scan_mono hb x r _ h'.2⟩
    cases hbad : bad' x y with
    | false => rfl
    | true =>
      have := h'.1
      rw [hb x y hbad] at this
      exact this
  | .barrier _ _ _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .arrive _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .initiate _ _ :: r, A, h => scan_mono hb x r _ h
  | .observe _ _ :: r, A, h => scan_mono hb x r _ h
  | .at _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .group _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .release _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .acquire _ _ :: r, A, h => scan_mono hb x r _ h
  | .issue _ _ :: r, A, h => scan_mono hb x r _ h
  | .deliver _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .fence _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .clusterCome _ _ _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .clusterGo _ _ _ _ _ _ :: r, A, h => scan_mono hb x r _ h
  | .exit _ :: r, A, h => scan_mono hb x r _ h

theorem checkFrom_mono {bad bad' : Op → Op → Bool} (hb : ∀ x y, bad' x y = true → bad x y = true) :
    ∀ (tr : List Event), checkFrom bad tr = true → checkFrom bad' tr = true
  | [], _ => rfl
  | .op x :: r, h => by
    have h' : (scan bad x ⟨seed x, []⟩ r && checkFrom bad r) = true := h
    show (scan bad' x ⟨seed x, []⟩ r && checkFrom bad' r) = true
    rw [Bool.and_eq_true] at h' ⊢
    exact ⟨scan_mono hb x r _ h'.1, checkFrom_mono hb r h'.2⟩
  | .issue _ _ :: r, h => checkFrom_mono hb r h
  | .at _ _ _ :: r, h => checkFrom_mono hb r h
  | .barrier _ _ _ _ _ :: r, h => checkFrom_mono hb r h
  | .arrive _ _ _ :: r, h => checkFrom_mono hb r h
  | .initiate _ _ :: r, h => checkFrom_mono hb r h
  | .observe _ _ :: r, h => checkFrom_mono hb r h
  | .group _ _ _ :: r, h => checkFrom_mono hb r h
  | .release _ _ _ :: r, h => checkFrom_mono hb r h
  | .acquire _ _ :: r, h => checkFrom_mono hb r h
  | .deliver _ _ _ :: r, h => checkFrom_mono hb r h
  | .fence _ _ _ :: r, h => checkFrom_mono hb r h
  | .clusterCome _ _ _ _ _ :: r, h => checkFrom_mono hb r h
  | .clusterGo _ _ _ _ _ _ :: r, h => checkFrom_mono hb r h
  | .exit _ :: r, h => checkFrom_mono hb r h

theorem check_mono {bad bad' : Op → Op → Bool} (hb : ∀ x y, bad' x y = true → bad x y = true)
    (tr : List Event) (h : check bad tr = true) : check bad' tr = true :=
  checkFrom_mono hb tr h

/-- **A synchronized trace has no data race.** -/
theorem raceFree_of_synchronized {tr : List Event} (h : Synchronized tr) : RaceFree tr :=
  check_mono (fun x y hxy => by
    rw [Bool.and_eq_true] at hxy
    exact hxy.1) tr h

end Trace

end PTX
