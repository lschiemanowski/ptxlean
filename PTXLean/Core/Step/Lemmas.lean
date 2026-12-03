module

public import PTXLean.Core.Step.Basic

/-!
# Steps: laws

A step, taken apart, so that clients do not unfold `Step.thread`:

* `Step.thread_ok_iff`: a step that does not stop is exactly this: the thread is at an
  instruction, in its first phase; the program of the instruction runs under the
  declarations there, from the state with the CTA marked; and the control result is
  applied to the thread. Every equation is kept, so a claim about where a branch lands
  follows from the control equation.

What a step of a thread cannot do, for any instruction set:

* `Step.thread_launch`: the launch record does not change.
* `Step.thread_thread_of_ne`: the state of every other thread does not change, its local
  memory included.
* `Step.thread_oracle`: the oracle is only used up, from the front; applying a control
  result uses it only for a call (`Step.control_oracle`, `Step.control_oracle_eq`).
* `Step.thread_started`: afterwards the CTA of the thread has started, so its shared
  memory is there for its cluster until it exits (`Machine.ctaLive`).

About guards:

* `Step.guarded_none`: without a guard the program is that of the instruction.
* `Step.admitted_guarded`: under a guard, the oracle is bound by what the instruction
  asks only if the guard holds. An instruction that is skipped asks nothing.

About behaviours:

* `Step.behaves_ok_iff`: a step behaves, and does not stop, exactly if its instruction
  behaves (`Interp.Behaves`) and the control result applies. For a call that includes
  that the oracle gave a frame that fits: with another answer the step stops as
  `noAnswer`, which is no behaviour.
* `Step.behaves_unique`: a step has at most one behaviour from a state.
* `Step.not_behaves_of_noAnswer`: a step the oracle has no answer for is no behaviour.
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}

/-! ## Guards -/

@[simp] theorem guarded_none (p : Prog Eff Control) : guarded none p = p := rfl

/-- Under a guard, the oracle is bound by what the instruction asks only if the guard
holds. -/
theorem admitted_guarded {d : Decls} (ref : PredRef) (negated : Bool) (p : Prog Eff Control)
    (s : Exec) :
    Interp.Admitted d id (guarded (some (ref, negated)) p) s ↔
      ∀ v s', Interp.run d id (Sem.read .pred ref.atom) s = .ok (v, s') →
        ((v != 0) != negated) = true → Interp.Admitted d id p s' := by
  show Interp.Admitted d id
    ((Sem.read .pred ref.atom).bind fun v => if (v != 0) != negated then p else .pure .next) s ↔ _
  rw [Interp.admitted_bind]
  constructor
  · rintro ⟨_, h⟩ v s' hr hc
    have h1 := h v s' hr
    simp only [hc, ↓reduceIte] at h1
    exact h1
  · intro h
    refine ⟨Interp.admitted_read _ _ _ _, fun v s' hr => ?_⟩
    split
    · next hc => exact h v s' hr hc
    · exact Interp.admitted_pure _ _

/-! ## Control and the oracle -/

/-- Asking for a frame only uses up the oracle, from the front. -/
theorem askFrame_oracle (f : LFunction Form) (w : Windows) :
    ∀ (vs : List (LVar × Nat)) (o o' : List Nat) (rs : List (Option Region)),
      askFrame f w vs o = .ok (rs, o') → ∃ used, o = used ++ o'
  | [], o, o', rs, h => by
    simp only [askFrame, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [h.2]⟩
  | (v, i) :: rest, o, o', rs, h => by
    unfold askFrame at h
    split at h
    · split at h
      · cases h
      · split at h
        · next base x o1 =>
          split at h
          · cases hr : askFrame f w rest o1 with
            | error e => rw [hr] at h; cases h
            | ok r =>
              obtain ⟨rs1, o2⟩ := r
              rw [hr] at h
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨used, hu⟩ := askFrame_oracle f w rest o1 o2 rs1 hr
              exact ⟨base :: x :: used, by simp [hu, h.2]⟩
          · cases h
        · cases h
    · cases hr : askFrame f w rest o with
      | error e => rw [hr] at h; cases h
      | ok r =>
        obtain ⟨rs1, o2⟩ := r
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨used, hu⟩ := askFrame_oracle f w rest o o2 rs1 hr
        exact ⟨used, by simp [hu, h.2]⟩

/-- A call only uses up the oracle, from the front. -/
theorem call_oracle {w : Windows} {t t' : Thread} {c : Call} {o o' : List Nat}
    (h : call m w t c o = .ok (t', o')) : ∃ used, o = used ++ o' := by
  unfold call at h
  split at h
  · cases h
  · cases h
  · next fr f _ _ =>
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.bind] at h
        split at h
        · cases h
        · next vals _ =>
          cases ha : askFrame f w f.vars.zipIdx o with
          | error e => rw [ha] at h; cases h
          | ok r =>
            obtain ⟨rs, o1⟩ := r
            rw [ha] at h
            simp only at h
            split at h
            · cases h
            · next t1 _ =>
              cases hf : setParams t1 f.params vals with
              | error e => rw [hf] at h; cases h
              | ok t2 =>
                rw [hf] at h
                simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨used, hu⟩ := askFrame_oracle f w _ o o1 rs ha
                exact ⟨used, by rw [hu, h.2]⟩

/-- Applying a control result only uses up the oracle, from the front; only a call uses
any of it. -/
theorem control_oracle {w : Windows} {t t' : Thread} {c : Control} {o o' : List Nat}
    (h : control m w t c o = .ok (t', o')) : ∃ used, o = used ++ o' := by
  cases c with
  | call c => exact call_oracle h
  | next => cases h; exact ⟨[], rfl⟩
  | phase k => cases h; exact ⟨[], rfl⟩
  | exit => cases h; exact ⟨[], rfl⟩
  | jump pc =>
    simp only [control] at h
    split at h
    · cases h; exact ⟨[], rfl⟩
    · cases h
  | ret =>
    simp only [control] at h
    cases hr : ret m t with
    | error e => rw [hr] at h; cases h
    | ok t1 => rw [hr] at h; cases h; exact ⟨[], rfl⟩

/-- A control result other than a call leaves the oracle as it is. -/
theorem control_oracle_eq {w : Windows} {t t' : Thread} {c : Control} {o o' : List Nat}
    (hc : ∀ site, c ≠ .call site) (h : control m w t c o = .ok (t', o')) : o' = o := by
  cases c with
  | call c => exact absurd rfl (hc c)
  | next => cases h; rfl
  | phase k => cases h; rfl
  | exit => cases h; rfl
  | jump pc =>
    simp only [control] at h
    split at h
    · cases h; rfl
    · cases h
  | ret =>
    simp only [control] at h
    cases hr : ret m t with
    | error e => rw [hr] at h; cases h
    | ok t1 => rw [hr] at h; cases h; rfl

/-- In the kernel function a return ends the thread. -/
theorem ret_kernel {t : Thread} {fr : Frame} (h : t.frames = [fr]) : ret m t = .ok t.halt := by
  unfold ret
  rw [h]

/-! ## A step, taken apart -/

/-- A step that does not stop: the thread is at an instruction, in its first phase; the
program of the instruction runs under the declarations there, from the state with the CTA
marked; and the control result is applied to the thread. -/
theorem thread_ok_iff {s s' : Exec} :
    thread sem m id s = .ok s' ↔
      ∃ (st : LStmt Form) (d : Decls) (c : Control) (s1 : Exec) (t t' : Thread) (o : List Nat),
        stmt? m s.machine id = some st ∧ phase s.machine id = 0 ∧
        Interp.decls? m (enter id s).machine id = some d ∧
        Interp.run d id (program sem st) (enter id s) = .ok (c, s1) ∧
        Interp.thread id s1 = .ok t ∧
        control m s1.machine.launch.layout.windows t c s1.oracle = .ok (t', o) ∧
        s' = { Interp.setThread id t' s1 with oracle := o } := by
  constructor
  · intro h
    unfold thread at h
    split at h
    · cases h
    · next st hst =>
      by_cases hph : phase s.machine id = 0
      · simp only [hph, ↓reduceIte] at h
        cases he : Interp.exec m id (program sem st) (enter id s) with
        | error err => rw [he] at h; cases h
        | ok r =>
          obtain ⟨c, s1⟩ := r
          rw [he] at h
          simp only [Except.bind] at h
          cases ht : Interp.thread id s1 with
          | error err => rw [ht] at h; cases h
          | ok t =>
            rw [ht] at h
            simp only at h
            cases hc : control m s1.machine.launch.layout.windows t c s1.oracle with
            | error err => rw [hc] at h; cases h
            | ok r =>
              obtain ⟨t', o⟩ := r
              rw [hc] at h
              obtain ⟨d, hd, hr⟩ := Interp.exec_ok m _ he
              refine ⟨st, d, c, s1, t, t', o, hst, hph, hd, hr, ht, hc, ?_⟩
              cases h
              rfl
      · simp only [hph, ↓reduceIte] at h
        cases h
  · rintro ⟨st, d, c, s1, t, t', o, hst, hph, hd, hr, ht, hc, rfl⟩
    unfold thread
    simp only [hst, hph, ↓reduceIte]
    rw [Interp.exec_eq_run m _ hd, hr]
    simp only [Except.bind, ht, hc, Except.map]

/-- A relation between machines that marking a CTA as started, replacing the state of the
executing thread, replacing the memory it sees and replacing the shared memory of a CTA
respect holds across a step. -/
theorem thread_machine (R : Machine → Machine → Prop) (refl : ∀ M, R M M)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (set : ∀ M t, R M (M.setThread id t))
    (mem : ∀ M space m, R M (M.setMem id space m))
    (mbars : ∀ M ms, R M (M.setMbars id.cta ms))
    (shared : ∀ M c m, R M (M.setShared c m))
    (mark : ∀ M, R M (M.markStarted id.cta)) {s s' : Exec}
    (h : thread sem m id s = .ok s') : R s.machine s'.machine := by
  obtain ⟨st, d, c, s1, t, t', o, _, _, _, hr, _, _, hs⟩ := thread_ok_iff.mp h
  have h1 := Interp.run_machine R refl trans set mem mbars shared _ hr
  subst hs
  exact trans (mark _) (trans h1 (set _ _))

/-- The launch record does not change. -/
theorem thread_launch {s s' : Exec} (h : thread sem m id s = .ok s') :
    s'.machine.launch = s.machine.launch :=
  thread_machine (fun M M' => M'.launch = M.launch) (fun _ => rfl)
    (fun h1 h2 => h2.trans h1) (fun _ _ => Machine.launch_setThread _ _ _)
    (fun _ _ _ => Machine.launch_setMem _ _ _ _) (fun _ _ => rfl)
    (fun _ _ _ => Machine.launch_setShared _ _ _)
    (fun _ => Machine.launch_markStarted _ _) h

/-- The state of every other thread does not change. -/
theorem thread_thread_of_ne {s s' : Exec} {id' : ThreadId} (hne : id ≠ id')
    (h : thread sem m id s = .ok s') : s'.machine.thread? id' = s.machine.thread? id' :=
  thread_machine (fun M M' => M'.thread? id' = M.thread? id') (fun _ => rfl)
    (fun h1 h2 => h2.trans h1) (fun _ t => Machine.thread?_setThread_of_ne _ t hne)
    (fun _ space m => Machine.thread?_setMem_of_ne _ space m hne)
    (fun _ _ => Machine.thread?_setMbars _ _ _ _)
    (fun _ _ _ => Machine.thread?_setShared _ _ _ _)
    (fun _ => Machine.thread?_markStarted _ _ _) h

/-- The oracle is only used up, from the front. -/
theorem thread_oracle {s s' : Exec} (h : thread sem m id s = .ok s') :
    ∃ used, s.oracle = used ++ s'.oracle := by
  obtain ⟨st, d, c, s1, t, t', o, _, _, _, hr, _, hc, hs⟩ := thread_ok_iff.mp h
  subst hs
  obtain ⟨u1, h1⟩ := Interp.run_oracle _ hr
  obtain ⟨u2, h2⟩ := control_oracle hc
  exact ⟨u1 ++ u2, by
    show s.oracle = u1 ++ u2 ++ o
    rw [List.append_assoc, ← h2]; exact h1⟩

/-- After a step of a thread its CTA has started. -/
theorem thread_started {s s' : Exec} (h : thread sem m id s = .ok s') :
    s'.machine.ctaStarted id.cta = true := by
  obtain ⟨st, d, c, s1, t, t', o, hst, _, _, hr, ht, _, hs⟩ := thread_ok_iff.mp h
  have h1 : s1.machine.ctaStarted id.cta = true := by
    have hk := Interp.run_machine (id := id)
      (fun M M' => M.ctaStarted id.cta = true → M'.ctaStarted id.cta = true)
      (fun _ h => h) (fun h1 h2 h => h2 (h1 h))
      (fun M t h => by rw [Machine.ctaStarted_setThread]; exact h)
      (fun M space m h => by rw [Machine.ctaStarted_setMem]; exact h)
      (fun M ms h => by rw [Machine.ctaStarted_setMbars]; exact h)
      (fun M c m h => by rw [Machine.ctaStarted_setShared]; exact h) _ hr
    apply hk
    have hlt : id.cta < s.machine.ctas.length := by
      unfold stmt? Machine.thread? at hst
      cases hc : s.machine.ctas[id.cta]? with
      | none => simp [hc] at hst
      | some _ => exact (List.getElem?_eq_some_iff.mp hc).1
    exact Machine.ctaStarted_markStarted_same _ _ hlt
  subst hs
  show (s1.machine.setThread id t').ctaStarted id.cta = true
  rw [Machine.ctaStarted_setThread]
  exact h1

/-! ## Behaviours -/

/-- A step behaves, and does not stop, exactly if its instruction behaves and the control
result applies. -/
theorem behaves_ok_iff {s s' : Exec} :
    Behaves sem m id s (.ok s') ↔
      ∃ (st : LStmt Form) (d : Decls) (c : Control) (s1 : Exec) (t t' : Thread) (o : List Nat),
        stmt? m s.machine id = some st ∧ phase s.machine id = 0 ∧
        Interp.decls? m (enter id s).machine id = some d ∧
        Interp.Behaves d id (program sem st) (enter id s) (.ok (c, s1)) ∧
        Interp.thread id s1 = .ok t ∧
        control m s1.machine.launch.layout.windows t c s1.oracle = .ok (t', o) ∧
        s' = { Interp.setThread id t' s1 with oracle := o } := by
  constructor
  · rintro ⟨ha, ht⟩
    obtain ⟨st, d, c, s1, t, t', o, hst, hph, hd, hr, hth, hc, hs⟩ := thread_ok_iff.mp ht
    exact ⟨st, d, c, s1, t, t', o, hst, hph, hd, ⟨ha st d hst hph hd, hr⟩, hth, hc, hs⟩
  · rintro ⟨st, d, c, s1, t, t', o, hst, hph, hd, ⟨ha, hr⟩, hth, hc, hs⟩
    refine ⟨?_, thread_ok_iff.mpr ⟨st, d, c, s1, t, t', o, hst, hph, hd, hr, hth, hc, hs⟩⟩
    intro st' d' hst' _ hd'
    have e1 : st' = st := Option.some.inj (hst'.symm.trans hst)
    have e2 : d' = d := Option.some.inj (hd'.symm.trans hd)
    subst e1; subst e2
    exact ha

/-- A step the oracle has no answer for is no behaviour. -/
theorem not_behaves_of_noAnswer {s : Exec} (h : thread sem m id s = .error .noAnswer)
    (out : Except Failure Exec) : ¬ Behaves sem m id s out := by
  rintro ⟨_, hr⟩
  rw [h] at hr
  cases out <;> cases hr

/-- A step has at most one behaviour from a state: the oracle is part of the state. -/
theorem behaves_unique {s : Exec} {o1 o2 : Except Failure Exec}
    (h1 : Behaves sem m id s o1) (h2 : Behaves sem m id s o2) : o1 = o2 := by
  have h := h1.2.symm.trans h2.2
  cases o1 <;> cases o2 <;> simp [Except.mapError] at h <;> simp [h]

end Step

end PTX
