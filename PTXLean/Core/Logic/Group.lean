module

public import PTXLean.Core.Logic.After

/-!
# Logic: a step of a group

A collective instruction is executed by the threads its mask names, in one step
(`Step.group`). This file says what such a step does, from facts about its members, so
that a proof does not unfold `Step.meeting`.

**The threads have arrived.**

* `Step.peek_eq`: a program that runs to a value without the oracle is read as that value.
* `Step.guardHolds_of`, `Step.collective?_of_at`, `Step.arrived_of`: a thread that is at a
  collective instruction, whose guard holds and whose terms are those asked for, has
  arrived.
* `Step.meeting_eq`: if the threads the mask names have all arrived and their offers read
  as given, the meeting is those threads with those offers.

**They do their parts.**

* `Step.Accepts`: the members do their parts one after the other, each as a step of that
  thread executing its accept. Such a step is an ordinary step of a thread, of the
  instruction set `Step.acting`, so every law of `Logic/Step.lean` and `Logic/After.lean`
  applies to it.
* `Step.takes_group`: **the step of the group has exactly that outcome**: it is taken, the
  oracle is held to what the accepts asked, and it ends in the state the chain ends in.

**Whoever names it.**

* `Step.meeting?_eq_of_mem`: every member of a meeting finds the same meeting, so the
  step is the same, with the same outcome and the same answers left, whichever of them a
  schedule names (`step_eq_of_mem`, `takes_iff_of_mem`, `movers_eq_of_mem`). It holds
  for the meeting of an aligned instruction too: its members are at the same place, and
  two threads at the same place are at the same instruction (`collective?_of_position`).

**A thread in a call, for every state.** A proof about a group needs facts about a thread
that hold whatever the other threads have done in the meantime. `Step.Operand` and
`Step.Guard` say what an operand is and that a guard holds in terms of the frame alone;
with `InCall` they give `Interp.Reads` and `GuardHolds` in any state.
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}

/-! ## Operands and guards, from the frame -/

/-- **The operand is `x` for a thread whose frame is `fr`**: a scalar register or a
component of a vector register whose value the frame has, or a constant. Nothing else of
the state is in it. -/
inductive Operand (d : Decls) (fr : Frame) (t : DataType) : LAtom → BitVec t.width → Prop where
  | reg {r : RegRef} {v : BitVec r.type.width} (h1 : r.type.len = 1)
      (h2 : Fit.exact.accepts t r.type.base = true) (hr : d.hasReg r = true)
      (hv : fr.readReg r = some v) : Operand d fr t (.reg r none) (t.narrow v)
  | comp {r : RegRef} {i : Fin 4} {v : BitVec r.type.base.width}
      (h1 : r.type.selects i.val = true) (h2 : Fit.exact.accepts t r.type.base = true)
      (hr : d.hasReg r = true) (hv : fr.readComp r i.val = some v) :
      Operand d fr t (.reg r (some i)) (t.narrow v)
  | imm {c : Const} {v : BitVec t.width} (hc : c.toBits? t = some v) : Operand d fr t (.imm c) v

/-- It reads as that in every state in which the thread is in that call. -/
theorem Operand.reads {d : Decls} {fr : Frame} {rest : List Frame} {t : DataType} {a : LAtom}
    {x : BitVec t.width} {s : Exec} (ho : Operand d fr t a x) (h : InCall s id fr rest) :
    Interp.Reads d id t a s x := by
  cases ho with
  | reg h1 h2 hr hv => exact h.reads_reg h1 h2 hr hv
  | comp h1 h2 hr hv => exact h.reads_comp h1 h2 hr hv
  | imm hc => exact Interp.reads_imm hc

/-- **The guard holds for a thread whose frame is `fr`**: there is none, or it names a
predicate register that the frame has set, or is negated and names one that is clear. -/
inductive Guard (d : Decls) (fr : Frame) : Option (PredRef × Bool) → Prop where
  | none : Guard d fr none
  | reg {r : RegRef} {negated : Bool} {v : BitVec r.type.width} (h1 : r.type.len = 1)
      (h2 : Fit.exact.accepts .pred r.type.base = true) (hr : d.hasReg r = true)
      (hv : fr.readReg r = some v) (hc : ((DataType.pred.narrow v != 0) != negated) = true) :
      Guard d fr (some (.reg r, negated))

/-- It holds in every state in which the thread is in that call. -/
theorem Guard.holds {d : Decls} {fr : Frame} {rest : List Frame} {g : Option (PredRef × Bool)}
    {s : Exec} (hg : Guard d fr g) (h : InCall s id fr rest) : GuardHolds d id g s := by
  cases hg with
  | none => exact .none s
  | reg h1 h2 hr hv hc => exact h.guardHolds_reg h1 h2 hr hv hc

/-- A thread is in the same call whatever the oracle has left. -/
theorem InCall.withOracle {s : Exec} {fr : Frame} {rest : List Frame} (h : InCall s id fr rest)
    (o : List Nat) : InCall { s with oracle := o } id fr rest := h

/-- A thread whose state is the same is in the same call. -/
theorem InCall.of_thread? {s s' : Exec} {fr : Frame} {rest : List Frame}
    (h : InCall s id fr rest) (e : s'.machine.thread? id = s.machine.thread? id) :
    InCall s' id fr rest := by
  obtain ⟨th, hth, hfr⟩ := h
  exact ⟨th, e.trans hth, hfr⟩

/-- A thread whose state is the same is about to execute the same statement. -/
theorem At.of_thread? {j : ThreadId} {s s' : Exec} {st : LStmt Form} {d : Decls}
    (hat : At m j s st d) (e : s'.machine.thread? j = s.machine.thread? j) : At m j s' st d := by
  refine ⟨?_, ?_, ?_⟩
  · have := hat.stmt
    unfold stmt? at this ⊢
    rw [e]; exact this
  · have := hat.phase
    unfold Step.phase at this ⊢
    rw [e]; exact this
  · have := hat.decls
    unfold Interp.decls? at this ⊢
    rw [e]; exact this

/-- It is so where a step begins, of any thread. -/
theorem At.enter {j id' : ThreadId} {s : Exec} {st : LStmt Form} {d : Decls}
    (hat : At m j s st d) : At m j (enter id' s) st d :=
  hat.of_thread? (thread?_enter _ _)

/-! ## What a step of a group leaves as it was -/

/-- **What a step of the threads `ids` from `s` to `s'` left as it was**: global, constant
and parameter memory, the shared memory of every CTA, the launch record, the answers of
the oracle, and every other thread. These and no more: whether a CTA has started is not
among them, and a step sets that for the CTA of the thread that names it. -/
structure KeptAll (ids : List ThreadId) (s s' : Exec) : Prop where
  global : s'.machine.global = s.machine.global
  const  : s'.machine.const = s.machine.const
  param  : s'.machine.param = s.machine.param
  shared : ∀ c, s'.machine.shared? c = s.machine.shared? c
  launch : s'.machine.launch = s.machine.launch
  oracle : s'.oracle = s.oracle
  others : ∀ id', id' ∉ ids → s'.machine.thread? id' = s.machine.thread? id'

theorem KeptAll.refl (ids : List ThreadId) (s : Exec) : KeptAll ids s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A step of one thread, and then steps of others. -/
theorem KeptAll.cons {j : ThreadId} {ids : List ThreadId} {s s1 s' : Exec} (h1 : Kept j s s1)
    (h2 : KeptAll ids s1 s') : KeptAll (j :: ids) s s' :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), h2.launch.trans h1.launch,
   h2.oracle.trans h1.oracle, fun id' hn =>
     (h2.others id' fun hm => hn (List.mem_cons_of_mem _ hm)).trans
       (h1.others id' fun e => hn (by simp [e]))⟩

/-- After something that kept everything. -/
theorem KeptAll.after {id' : ThreadId} {ids : List ThreadId} {s s1 s' : Exec}
    (h1 : Kept id' s s1) (hsame : s1.machine.thread? id' = s.machine.thread? id')
    (h2 : KeptAll ids s1 s') : KeptAll ids s s' :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), h2.launch.trans h1.launch,
   h2.oracle.trans h1.oracle, fun k hn => by
     rw [h2.others k hn]
     by_cases e : id' = k
     · rw [← e]; exact hsame
     · exact h1.others k e⟩

/-- A step of one thread that left the answers `o`, and then steps of others that left
`o'`. -/
theorem KeptAll.cons_with {j : ThreadId} {ids : List ThreadId} {s s1 s' : Exec}
    {o o' : List Nat} (h1 : Kept j { s with oracle := o } s1)
    (h2 : KeptAll ids { s1 with oracle := o' } s') : KeptAll (j :: ids) { s with oracle := o' } s' :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), h2.launch.trans h1.launch, h2.oracle,
   fun id' hn =>
     (h2.others id' fun hm => hn (List.mem_cons_of_mem _ hm)).trans
       (h1.others id' fun e => hn (by simp [e]))⟩

/-- **A step that sets a register and goes on, with the answers `o` of the oracle left.**
As `InCall.step_setDest`, for an instruction that asked the oracle on the way: what `Kept`
lists is as it was, but for the oracle, which has `o` left. -/
theorem InCall.step_setDest_with {s : Exec} {fr : Frame} {rest : List Frame} {st : LStmt Form}
    {d : Decls} (h : InCall s id fr rest) (hat : At m id s st d) {t : DataType} {r : RegRef}
    {v : BitVec t.width} (o : List Nat)
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.setDest id t (.reg r none) v { Step.enter id s with oracle := o }))) :
    ∃ s', Behaves sem m id s (.ok s') ∧
      InCall s' id ((fr.writeReg r (t.widen _ v)).advance) rest ∧
      Kept id { s with oracle := o } s' := by
  have h2 : InCall ({ Step.enter id s with oracle := o } : Exec) id fr rest := h.enter
  obtain ⟨th, hth, _⟩ := (h2.setDest_reg t r v).thread
  refine ⟨_, (behaves_goNext hat hp hth _).mpr rfl, (h2.setDest_reg t r v).goNext, ?_⟩
  have k1 : Kept id ({ s with oracle := o } : Exec)
      ({ Step.enter id s with oracle := o } : Exec) :=
    kept_enter (id := id) (id' := id) ({ s with oracle := o } : Exec)
  exact (k1.trans (kept_setDest _ _ _ _)).trans (kept_goNext _)

/-- A lane no member is at brought nothing. -/
theorem brought_none {ms : List (ThreadId × Collective × List Nat)} {lane : Nat}
    (h : ∀ x ∈ ms, Launch.lane x.1.thread ≠ lane) : brought ms lane = none := by
  unfold brought
  rw [List.find?_eq_none.mpr fun x hx => by simpa using h x hx]
  rfl

/-! ## Reading without executing -/

/-- A program that runs to `a` without the oracle is read as `a`. -/
theorem peek_eq {α : Type} {p : Prog Eff α} {j : ThreadId} {s s' : Exec} {d : Decls} {a : α}
    (hd : Interp.decls? m s.machine j = some d)
    (h : Interp.run d j p { s with oracle := [] } = .ok (a, s')) : peek m j p s = .ok a := by
  unfold peek Interp.exec
  have hd' : Interp.decls? m ({ s with oracle := [] } : Exec).machine j = some d := hd
  rw [hd']
  simp only []
  rw [h]

/-- An operand that reads as `x` is read as `x`. -/
theorem peek_read {j : ThreadId} {s : Exec} {d : Decls} {t : DataType} {a : LAtom}
    {x : BitVec t.width} (hd : Interp.decls? m s.machine j = some d)
    (hr : Interp.Reads d j t a { s with oracle := [] } x) :
    peek m j (Sem.read t a) s = .ok x :=
  peek_eq hd hr

/-- A guard that holds is read as holding. -/
theorem guardHolds_of {j : ThreadId} {s : Exec} {d : Decls} {st : LStmt Form}
    (hd : Interp.decls? m s.machine j = some d)
    (hg : GuardHolds d j st.guard { s with oracle := [] }) :
    guardHolds m j st s = .ok true := by
  unfold guardHolds
  generalize st.guard = g at hg
  cases hg with
  | none => rfl
  | @holds ref negated _ v hr hc =>
    simp only []
    rw [peek_read hd hr]
    show Except.ok ((v != 0) != negated) = Except.ok true
    rw [hc]

/-- A thread at a collective instruction is at that one. -/
theorem collective?_of_at {j : ThreadId} {s : Exec} {st : LStmt Form} {d : Decls}
    {c : Collective} (hat : At m j s st d) (hc : sem.collective st.form = some c) :
    collective? sem m s.machine j = some (st, c) := by
  unfold collective?
  rw [hat.stmt]
  simp [hat.phase, hc]

/-- **A thread has arrived**: it is at a collective instruction that is not aligned, its
guard holds, and its terms are those asked for. -/
theorem arrived_of {j : ThreadId} {s s1 : Exec} {st : LStmt Form} {d : Decls} {c : Collective}
    {own : Meet} (hat : At m j s st d) (hc : sem.collective st.form = some c)
    (ha : c.aligned = false) (hg : GuardHolds d j st.guard { s with oracle := [] })
    (hm : Interp.run d j c.meets { s with oracle := [] } = .ok (own, s1)) :
    arrived sem m own s j = some c := by
  unfold arrived
  rw [collective?_of_at hat hc]
  simp only [ha, Bool.false_eq_true, ↓reduceIte]
  rw [guardHolds_of hat.decls hg, peek_eq hat.decls hm]
  simp

/-- What a thread that has arrived was found to be. -/
theorem arrived_some {j : ThreadId} {s : Exec} {own : Meet} {c : Collective}
    (h : arrived sem m own s j = some c) :
    ∃ st, collective? sem m s.machine j = some (st, c) ∧ c.aligned = false ∧
      guardHolds m j st s = .ok true ∧ peek m j c.meets s = .ok own := by
  unfold arrived at h
  split at h
  · cases h
  · next st c' hc =>
    split at h
    · cases h
    · next ha =>
      split at h
      · next hg =>
        split at h
        · next mt hp =>
          split at h
          · next he =>
            cases h
            exact ⟨st, hc, by simpa using ha, hg, by rw [hp, eq_of_beq he]⟩
          · cases h
        · cases h
      · cases h

/-! ## The meeting -/

theorem mapM_arrived {own : Meet} {s : Exec} :
    ∀ {ms : List (ThreadId × Collective × List Nat)},
      (∀ x ∈ ms, arrived sem m own s x.1 = some x.2.1) →
      ((ms.map (·.1)).mapM fun j => (arrived sem m own s j).map (j, ·)) =
        some (ms.map fun x => (x.1, x.2.1))
  | [], _ => rfl
  | x :: rest, h => by
    rw [List.map_cons, List.mapM_cons, h x List.mem_cons_self,
      mapM_arrived fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem offers_eq {s : Exec} :
    ∀ {ms : List (ThreadId × Collective × List Nat)},
      (∀ x ∈ ms, peek m x.1 x.2.1.offer s = .ok x.2.2) →
      offers m s (ms.map fun x => (x.1, x.2.1)) = .ok ms
  | [], _ => rfl
  | x :: rest, h => by
    rw [List.map_cons]
    unfold offers
    rw [h x List.mem_cons_self, offers_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- **The meeting, from its members.** If the thread names itself, the threads its mask
names are those of `ms`, each has arrived on its terms, and each offer reads as given,
the meeting is `ms`. -/
theorem meeting_eq {c : Collective} {own : Meet} {s : Exec}
    {ms : List (ThreadId × Collective × List Nat)}
    (hown : peek m id c.meets s = .ok own)
    (hself : own.mask.testBit (Launch.lane id.thread) = true)
    (hnamed : named s.machine id own.mask = ms.map (·.1))
    (harr : ∀ x ∈ ms, arrived sem m own s x.1 = some x.2.1)
    (hoff : ∀ x ∈ ms, peek m x.1 x.2.1.offer s = .ok x.2.2) :
    meeting sem m id c s = .ok (some ms) := by
  unfold meeting
  rw [hown]
  simp only [Except.bind, hself, ↓reduceIte]
  rw [hnamed, mapM_arrived harr]
  simp only []
  rw [offers_eq hoff]
  rfl

/-- What a meeting was found from. -/
theorem meeting_inv {c : Collective} {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting sem m id c s = .ok (some ms)) :
    ∃ own, peek m id c.meets s = .ok own ∧ own.mask.testBit (Launch.lane id.thread) = true ∧
      ms.map (·.1) = named s.machine id own.mask ∧
      (∀ j ∈ ms.map (·.1), ∃ cj, arrived sem m own s j = some cj) := by
  cases ho : peek m id c.meets s with
  | error e => unfold meeting at h; rw [ho] at h; cases h
  | ok own =>
    have hmem := members_of_meeting ho h
    refine ⟨own, rfl, ?_, hmem, ?_⟩
    · unfold meeting at h
      rw [ho] at h
      simp only [Except.bind] at h
      split at h
      · next hb => exact hb
      · cases h
    · unfold meeting at h
      rw [ho] at h
      simp only [Except.bind] at h
      split at h
      · split at h
        · cases h
        · next cs hcs =>
          intro j hj
          rw [hmem, ← fst_of_mapM_arrived hcs] at hj
          -- every one of them was found arrived
          have key : ∀ {ids : List ThreadId} {cs : List (ThreadId × Collective)},
              (ids.mapM fun j => (arrived sem m own s j).map (j, ·)) = some cs →
              ∀ j ∈ cs.map (·.1), ∃ cj, arrived sem m own s j = some cj := by
            intro ids
            induction ids with
            | nil => intro cs h j hj; cases h; simp at hj
            | cons i rest ih =>
              intro cs h j hj
              rw [List.mapM_cons] at h
              cases ha : arrived sem m own s i with
              | none => rw [ha] at h; cases h
              | some ci =>
                rw [ha] at h
                simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
                cases hr : (rest.mapM fun j => (arrived sem m own s j).map (j, ·)) with
                | none => rw [hr] at h; cases h
                | some cs' =>
                  rw [hr] at h
                  cases h
                  simp only [List.map_cons, List.mem_cons] at hj
                  rcases hj with rfl | hj
                  · exact ⟨ci, ha⟩
                  · exact ih hr j hj
          exact key hcs j hj
      · cases h

/-! ## The members do their parts -/

/-- **The members of a meeting do their parts one after the other**, from `s` to `s'`:
each is a step of that thread executing its accept, and a behaviour. -/
inductive Accepts (m : LModule Form) (table : Nat → Option (List Nat)) :
    List (ThreadId × Collective × List Nat) → Exec → Exec → Prop where
  | nil (s : Exec) : Accepts m table [] s s
  | cons {j : ThreadId} {c : Collective} {d : List Nat}
      {rest : List (ThreadId × Collective × List Nat)} {s s1 s' : Exec}
      (h : Behaves (acting (c.accept (Launch.lane j.thread) d table)) m j s (.ok s1))
      (hr : Accepts m table rest s1 s') : Accepts m table ((j, c, d) :: rest) s s'

theorem Accepts.accepts {table : Nat → Option (List Nat)}
    {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec}
    (h : Accepts m table ms s s') : accepts m table ms s = .ok s' := by
  induction h with
  | nil s => rfl
  | cons h _ ih =>
    unfold Step.accepts
    have ht := h.2
    simp only [Except.mapError] at ht
    rw [ht]
    exact ih

theorem Accepts.admitted {table : Nat → Option (List Nat)}
    {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec}
    (h : Accepts m table ms s s') : AcceptsAdmitted m table ms s := by
  induction h with
  | nil s => trivial
  | cons h _ ih =>
    refine ⟨h.1, fun s2 h2 => ?_⟩
    have ht := h.2
    simp only [Except.mapError] at ht
    rw [ht] at h2
    cases h2
    exact ih

/-- The meeting of a thread at a collective instruction that is not aligned and whose
guard holds. -/
theorem meeting?_eq {s : Exec} {st : LStmt Form} {c : Collective}
    (hcol : collective? sem m s.machine id = some (st, c)) (ha : c.aligned = false)
    (hg : guardHolds m id st (enter id s) = .ok true) :
    meeting? sem m id s = some (meeting sem m id c (enter id s)) := by
  unfold meeting?
  rw [hcol]
  simp only [ha, Bool.false_eq_true, ↓reduceIte]
  rw [hg]

/-- The meeting of a thread at an aligned instruction, whatever its guard. -/
theorem meeting?_aligned {s : Exec} {st : LStmt Form} {c : Collective}
    (hcol : collective? sem m s.machine id = some (st, c)) (ha : c.aligned = true) :
    meeting? sem m id s = some (alignedMeeting m id st c (enter id s)) := by
  unfold meeting?
  rw [hcol]
  simp only [ha, ↓reduceIte]

/-- **A step of a group has exactly one outcome**: if the threads meet as `ms` and do
their parts from the state the step begins in to `s'`, the step is taken, the oracle is
held to what was asked, and it ends in `s'`. -/
theorem takes_group {s s' : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (hm : meeting? sem m id s = some (.ok (some ms)))
    (hacc : Accepts m (brought ms) ms (enter id s) s') (out : Except Failure Exec) :
    Takes sem m id s out ↔ out = .ok s' := by
  have hstep : step sem m id s = .ok s' := by
    rw [step_eq, hm]
    exact hacc.accepts
  have hready : ready sem m id s = true := by unfold ready; rw [hm]
  have hallowed : Allowed sem m id s := by unfold Allowed; rw [hm]; exact hacc.admitted
  constructor
  · rintro ⟨_, _, ht⟩
    rw [hstep] at ht
    cases out with
    | error f => cases ht
    | ok x => cases ht; rfl
  · rintro rfl
    exact ⟨hready, hallowed, hstep⟩

/-! ## Whoever names it -/

/-- The threads a mask names are in the warp of the thread, at lanes the mask has. -/
theorem mem_named {M : Machine} {mask : Nat} {j : ThreadId} (h : j ∈ named M id mask) :
    j.cta = id.cta ∧ Launch.warp j.thread = Launch.warp id.thread ∧
      mask.testBit (Launch.lane j.thread) = true := by
  unfold named at h
  obtain ⟨i, hi, hj⟩ := List.mem_filterMap.mp h
  have hi' := List.mem_filter.mp hi
  have hlt : i < 32 := by simpa [warpSize] using List.mem_range.mp hi'.1
  have hj' : (if M.running ⟨id.cta, Launch.warp id.thread * warpSize + i⟩ = true then
      some (⟨id.cta, Launch.warp id.thread * warpSize + i⟩ : ThreadId) else none) = some j := hj
  split at hj'
  · cases hj'
    refine ⟨rfl, ?_, ?_⟩
    · show (Launch.warp id.thread * warpSize + i) / warpSize = Launch.warp id.thread
      simp only [warpSize]
      omega
    · have : Launch.lane (Launch.warp id.thread * warpSize + i) = i := by
        show (Launch.warp id.thread * warpSize + i) % warpSize = i
        simp only [warpSize]
        omega
      rw [this]
      exact hi'.2
  · cases hj'

/-- Threads of one warp name the same threads with the same mask. -/
theorem named_congr {M : Machine} {mask : Nat} {j : ThreadId} (h1 : j.cta = id.cta)
    (h2 : Launch.warp j.thread = Launch.warp id.thread) : named M j mask = named M id mask := by
  unfold named
  rw [h1, h2]

/-- Threads of one CTA begin a step from the same state. -/
theorem enter_congr {j : ThreadId} (h : j.cta = id.cta) (s : Exec) : enter j s = enter id s := by
  unfold enter
  rw [h]

/-- Where a step begins the mask names the same threads. -/
theorem named_enter (s : Exec) (id' : ThreadId) (mask : Nat) :
    named (enter id' s).machine id mask = named s.machine id mask := by
  unfold named Machine.running
  simp only [enter, Machine.thread?_markStarted]

/-- A mask names each thread once. -/
theorem nodup_named (M : Machine) (mask : Nat) : (named M id mask).Nodup := by
  unfold named
  refine List.Pairwise.filterMap (R := fun x1 x2 => x1 < x2) _ ?_
    (List.pairwise_lt_range.filter _)
  intro i i' hlt j hj j' hj'
  have e : (if M.running ⟨id.cta, Launch.warp id.thread * warpSize + i⟩ = true then
      some (⟨id.cta, Launch.warp id.thread * warpSize + i⟩ : ThreadId) else none) = some j := hj
  have e' : (if M.running ⟨id.cta, Launch.warp id.thread * warpSize + i'⟩ = true then
      some (⟨id.cta, Launch.warp id.thread * warpSize + i'⟩ : ThreadId) else none) = some j' := hj'
  split at e
  · split at e'
    · cases e; cases e'
      intro h
      have := congrArg ThreadId.thread h
      simp only at this
      omega
    · cases e'
  · cases e

/-- Two threads a mask names that are at the same lane are the same thread. -/
theorem eq_of_lane_eq {M : Machine} {mask : Nat} {x y : ThreadId} (hx : x ∈ named M id mask)
    (hy : y ∈ named M id mask) (h : Launch.lane x.thread = Launch.lane y.thread) : x = y := by
  obtain ⟨cx, wx, _⟩ := mem_named hx
  obtain ⟨cy, wy, _⟩ := mem_named hy
  have tx := Launch.warp_lane x.thread
  have ty := Launch.warp_lane y.thread
  have ht : x.thread = y.thread := by rw [← tx, ← ty, wx, wy, h]
  cases x; cases y
  simp only at cx cy ht
  rw [cx, cy, ht]

/-- The lanes of the threads a mask names are different. -/
theorem nodup_lanes_named (M : Machine) (mask : Nat) :
    ((named M id mask).map fun j => Launch.lane j.thread).Nodup := by
  have key : ∀ l : List ThreadId, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, Launch.lane x.thread = Launch.lane y.thread → x = y) →
      (l.map fun j => Launch.lane j.thread).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a l ih =>
      intro hn hinj
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hn.2 fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨y, hy, hl⟩ := List.mem_map.mp hm
      have := hinj a List.mem_cons_self y (List.mem_cons_of_mem _ hy) hl.symm
      exact hn.1 (this ▸ hy)
  exact key _ (nodup_named M mask) fun x hx y hy h => eq_of_lane_eq hx hy h

/-- What a member of a meeting brought is what its lane has in the table, when the lanes
of the members are different. -/
theorem brought_of_mem :
    ∀ {ms : List (ThreadId × Collective × List Nat)} {x : ThreadId × Collective × List Nat},
      (ms.map fun y => Launch.lane y.1.thread).Nodup → x ∈ ms →
      brought ms (Launch.lane x.1.thread) = some x.2.2
  | [], _, _, h => by cases h
  | y :: rest, x, hn, hx => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold brought
    rw [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : (Launch.lane y.1.thread == Launch.lane x.1.thread) = false := by
        apply beq_false_of_ne
        intro e
        exact hn.1 (e ▸ List.mem_map_of_mem hx)
      rw [hne]
      exact brought_of_mem hn.2 hx

theorem collective?_enter (s : Exec) (id' j : ThreadId) :
    collective? sem m (enter id' s).machine j = collective? sem m s.machine j := by
  unfold collective? stmt? phase
  simp only [enter, Machine.thread?_markStarted]

/-- Where a thread is does not change where a step begins. -/
theorem position?_enter (s : Exec) (id' j : ThreadId) :
    position? (enter id' s).machine j = position? s.machine j := by
  unfold position?
  simp only [enter, Machine.thread?_markStarted]

/-- Two threads at the same place are at the same instruction. -/
theorem collective?_of_position {M : Machine} {j : ThreadId}
    (h : position? M j = position? M id) :
    collective? sem m M j = collective? sem m M id := by
  have hs : ∀ k : ThreadId, stmt? m M k =
      ((M.thread? k).bind (·.top?)).bind fun f =>
        (m.funcs[f.func]?.bind (·.body)).bind (·[f.pc]?) := by
    intro k
    unfold stmt? Thread.stmt?
    cases M.thread? k <;> rfl
  unfold collective? phase
  rw [hs j, hs id]
  unfold position? at h
  cases hj : (M.thread? j).bind (·.top?) with
  | none =>
    cases hi : (M.thread? id).bind (·.top?) with
    | none => rfl
    | some b => rw [hj, hi] at h; cases h
  | some a =>
    cases hi : (M.thread? id).bind (·.top?) with
    | none => rw [hj, hi] at h; cases h
    | some b =>
      rw [hj, hi] at h
      have h' : (a.func, a.pc, a.phase) = (b.func, b.pc, b.phase) := Option.some.inj h
      have h1 : a.func = b.func := congrArg (·.1) h'
      have h2 : a.pc = b.pc := congrArg (·.2.1) h'
      have h3 : a.phase = b.phase := congrArg (·.2.2) h'
      simp only [Option.bind_some, Option.map_some, Option.getD_some, h1, h2, h3]

/-- The members of a meeting are in the CTA of the thread that names it. -/
theorem cta_of_mem_meeting? {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    j.cta = id.cta := by
  obtain ⟨st, c, _, hcase⟩ := meeting_of_meeting? h
  rcases hcase with ⟨_, _, hmeet⟩ | ⟨_, hmeet⟩
  · obtain ⟨own, _, _, hmem, _⟩ := meeting_inv hmeet.symm
    exact (mem_named (hmem ▸ hj : j ∈ named (enter id s).machine id own.mask)).1
  · obtain ⟨hfst, _, _⟩ := alignedAt_inv hmeet.symm
    exact (mem_warpOf (hfst ▸ hj)).1

/-- **Every member of a meeting finds the same meeting.** -/
theorem meeting?_eq_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    meeting? sem m j s = some (.ok (some ms)) := by
  obtain ⟨st, c, hcol, hcase⟩ := meeting_of_meeting? h
  rcases hcase with ⟨_, _, hmeet⟩ | ⟨hal, hmeet⟩
  · obtain ⟨own, hown, _, hmem, harr⟩ := meeting_inv hmeet.symm
    have hjn : j ∈ named (enter id s).machine id own.mask := hmem ▸ hj
    obtain ⟨hcta, hwarp, hbit⟩ := mem_named hjn
    obtain ⟨cj, hcj⟩ := harr j hj
    obtain ⟨stj, hcolj, haj, hgj, hpj⟩ := arrived_some hcj
    have he : enter j s = enter id s := enter_congr hcta s
    rw [collective?_enter] at hcolj
    rw [meeting?_eq hcolj haj (by rw [he]; exact hgj), he]
    congr 1
    -- the meeting of `j` is that of `id`: the same terms, the same threads, the same offers
    rw [hmeet]
    unfold meeting
    rw [hpj, hown]
    simp only [Except.bind]
    rw [named_congr hcta hwarp, hbit]
    have hself : own.mask.testBit (Launch.lane id.thread) = true := by
      obtain ⟨own', ho', hb', _, _⟩ := meeting_inv hmeet.symm
      rw [hown] at ho'
      cases ho'
      exact hb'
    rw [hself]
  · -- an aligned instruction: the same warp, the same place, and so the same instruction
    obtain ⟨hfst, _, hpos⟩ := alignedAt_inv hmeet.symm
    have hjw : j ∈ warpOf id := hfst ▸ hj
    obtain ⟨hcta, hwarp⟩ := mem_warpOf hjw
    have he : enter j s = enter id s := enter_congr hcta s
    have hp : position? (enter id s).machine j = position? (enter id s).machine id := hpos j hjw
    have hp' : position? s.machine j = position? s.machine id := by
      rw [position?_enter, position?_enter] at hp
      exact hp
    have hcolj : collective? sem m s.machine j = some (st, c) :=
      (collective?_of_position hp').trans hcol
    rw [meeting?_aligned hcolj hal, he, hmeet]
    unfold alignedMeeting
    rw [warpOf_congr hcta hwarp, hp]

/-- **A step of a group is the same step whichever member names it.** -/
theorem step_eq_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    step sem m j s = step sem m id s := by
  rw [step_eq, step_eq, meeting?_eq_of_mem h hj, h, enter_congr (cta_of_mem_meeting? h hj)]

/-- It advances the same threads. -/
theorem movers_eq_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    movers sem m j s = movers sem m id s := by
  unfold movers
  rw [meeting?_eq_of_mem h hj, h]

/-- **And it has the same outcomes**, the answers of the oracle that are left included. -/
theorem takes_iff_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1))
    (out : Except Failure Exec) : Takes sem m j s out ↔ Takes sem m id s out := by
  unfold Takes ready Allowed
  rw [step_eq_of_mem h hj, meeting?_eq_of_mem h hj, h, enter_congr (cta_of_mem_meeting? h hj)]

end Step

end PTX
