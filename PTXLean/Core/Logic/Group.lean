module

public import PTXLean.Core.Logic.After

/-!
# Logic: a step of a group

A collective instruction is executed by the threads its mask names, in one step
(`Step.step`). This file says what such a step does, from facts about its members, so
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

**An aligned warp.**

* `Step.meeting?_aligned_eq`: the meeting of an aligned instruction from facts about the
  threads of the warp (`alignedAt_eq`), and `Step.brought_warpOf`: what they brought, as a
  table by lanes. The threads are at the same place, which includes how often each has
  passed the instruction without executing it (`position?_of_inCall`, `Step.passes`).
* `Step.InCall.takes_pass`: **a step of a thread that passes an aligned instruction**,
  its guard failing (`Step.Skips`, from the frame) and no thread of its warp at the place
  on the same visit with a guard that holds: exactly one outcome, the thread one
  statement further, and what `Kept` lists as it was in the state with the pass recorded
  (`Step.pass`, `Kept.pass`, `passes_pass`).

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

/-- **The operands are `xs` for a thread whose frame is `fr`**, one for one. -/
inductive Operands (d : Decls) (fr : Frame) (t : DataType) :
    List LAtom → List (BitVec t.width) → Prop where
  | nil : Operands d fr t [] []
  | cons {a : LAtom} {as : List LAtom} {x : BitVec t.width} {xs : List (BitVec t.width)}
      (h : Operand d fr t a x) (hs : Operands d fr t as xs) : Operands d fr t (a :: as) (x :: xs)

/-- They read as those in every state in which the thread is in that call. -/
theorem Operands.reads {d : Decls} {fr : Frame} {rest : List Frame} {t : DataType}
    {as : List LAtom} {xs : List (BitVec t.width)} {s : Exec} (ho : Operands d fr t as xs)
    (h : InCall s id fr rest) : Interp.ReadsAll d id t s .exact as xs := by
  induction ho with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.reads h) ih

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

/-- **The guard fails for a thread whose frame is `fr`**: it names a predicate register
that is clear in the frame, or is negated and names one that is set. -/
inductive Skips (d : Decls) (fr : Frame) : Option (PredRef × Bool) → Prop where
  | reg {r : RegRef} {negated : Bool} {v : BitVec r.type.width} (h1 : r.type.len = 1)
      (h2 : Fit.exact.accepts .pred r.type.base = true) (hr : d.hasReg r = true)
      (hv : fr.readReg r = some v) (hc : ((DataType.pred.narrow v != 0) != negated) = false) :
      Skips d fr (some (.reg r, negated))

/-- It fails in every state in which the thread is in that call. -/
theorem Skips.fails {d : Decls} {fr : Frame} {rest : List Frame} {g : Option (PredRef × Bool)}
    {s : Exec} (hg : Skips d fr g) (h : InCall s id fr rest) : GuardFails d id g s := by
  cases hg with
  | reg h1 h2 hr hv hc => exact h.guardFails_reg h1 h2 hr hv hc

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
the oracle, and every other thread; and of every thread, also of those that took the
step, if it still runs, its local memory and its carry flag (`Own`). These and no more:
whether a CTA has started is not among them, and a step sets that for the CTA of the
thread that names it. -/
structure KeptAll (ids : List ThreadId) (s s' : Exec) : Prop where
  global : s'.machine.global = s.machine.global
  const  : s'.machine.const = s.machine.const
  param  : s'.machine.param = s.machine.param
  shared : ∀ c, s'.machine.shared? c = s.machine.shared? c
  mbars  : ∀ c, s'.machine.mbars? c = s.machine.mbars? c
  launch : s'.machine.launch = s.machine.launch
  oracle : s'.oracle = s.oracle
  others : ∀ id', id' ∉ ids → s'.machine.thread? id' = s.machine.thread? id'
  own    : ∀ j, Own j s s'

theorem KeptAll.refl (ids : List ThreadId) (s : Exec) : KeptAll ids s s :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ => Own.refl _ _⟩

/-- What a step of thread `j` left of thread `k`'s own. -/
theorem Kept.own_of {j k : ThreadId} {s s' : Exec} (h : Kept j s s') : Own k s s' := by
  by_cases e : j = k
  · exact e ▸ h.own
  · exact Own.of_thread? (h.others k e)

/-- A step of one thread, and then steps of others. -/
theorem KeptAll.cons {j : ThreadId} {ids : List ThreadId} {s s1 s' : Exec} (h1 : Kept j s s1)
    (h2 : KeptAll ids s1 s') : KeptAll (j :: ids) s s' :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), fun c => (h2.mbars c).trans (h1.mbars c),
   h2.launch.trans h1.launch, h2.oracle.trans h1.oracle, fun id' hn =>
     (h2.others id' fun hm => hn (List.mem_cons_of_mem _ hm)).trans
       (h1.others id' fun e => hn (by simp [e])),
   fun k => h1.own_of.trans (h2.own k)⟩

/-- After something that kept everything. -/
theorem KeptAll.after {id' : ThreadId} {ids : List ThreadId} {s s1 s' : Exec}
    (h1 : Kept id' s s1) (hsame : s1.machine.thread? id' = s.machine.thread? id')
    (h2 : KeptAll ids s1 s') : KeptAll ids s s' :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), fun c => (h2.mbars c).trans (h1.mbars c),
   h2.launch.trans h1.launch, h2.oracle.trans h1.oracle, fun k hn => by
     rw [h2.others k hn]
     by_cases e : id' = k
     · rw [← e]; exact hsame
     · exact h1.others k e,
   fun k => h1.own_of.trans (h2.own k)⟩

/-- A step of one thread that left the answers `o`, and then steps of others that left
`o'`. -/
theorem KeptAll.cons_with {j : ThreadId} {ids : List ThreadId} {s s1 s' : Exec}
    {o o' : List Nat} (h1 : Kept j { s with oracle := o } s1)
    (h2 : KeptAll ids { s1 with oracle := o' } s') : KeptAll (j :: ids) { s with oracle := o' } s' :=
  ⟨h2.global.trans h1.global, h2.const.trans h1.const, h2.param.trans h1.param,
   fun c => (h2.shared c).trans (h1.shared c), fun c => (h2.mbars c).trans (h1.mbars c),
   h2.launch.trans h1.launch, h2.oracle,
   fun id' hn =>
     (h2.others id' fun hm => hn (List.mem_cons_of_mem _ hm)).trans
       (h1.others id' fun e => hn (by simp [e])),
   fun k => (h1.own_of (k := k)).trans (h2.own k)⟩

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

/-- **A step that sets several registers and goes on, with the answers `o` of the oracle
left.** As `InCall.step_setDests`, for an instruction that asked the oracle on the way. -/
theorem InCall.step_setDests_with {s : Exec} {fr : Frame} {rest : List Frame}
    {st : LStmt Form} {d : Decls} (h : InCall s id fr rest) (hat : At m id s st d)
    {t : DataType} {rs : List RegRef} {vs : List (BitVec t.width)} (o : List Nat)
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.setDests id t (rs.map (.reg · none)) vs
        { Step.enter id s with oracle := o }))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id (writeRegs fr t rs vs).advance rest ∧
      Kept id { s with oracle := o } s' := by
  have h2 : InCall ({ Step.enter id s with oracle := o } : Exec) id fr rest := h.enter
  obtain ⟨th, hth, _⟩ := (h2.setDests_regs t rs vs).thread
  refine ⟨_, (behaves_goNext hat hp hth _).mpr rfl, (h2.setDests_regs t rs vs).goNext, ?_⟩
  have k1 : Kept id ({ s with oracle := o } : Exec)
      ({ Step.enter id s with oracle := o } : Exec) :=
    kept_enter (id := id) (id' := id) ({ s with oracle := o } : Exec)
  exact (k1.trans (kept_setDests _ _ _ _)).trans (kept_goNext _)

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

/-- A guard that fails is read as failing. -/
theorem guardHolds_of_fails {j : ThreadId} {s : Exec} {d : Decls} {st : LStmt Form}
    (hd : Interp.decls? m s.machine j = some d)
    (hg : GuardFails d j st.guard { s with oracle := [] }) :
    guardHolds m j st s = .ok false := by
  unfold guardHolds
  generalize st.guard = g at hg
  cases hg with
  | @fails ref negated _ v hr hc =>
    simp only []
    rw [peek_read hd hr]
    show Except.ok ((v != 0) != negated) = Except.ok false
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
  simp only []
  rw [hg]
  simp only [ha, Bool.false_eq_true, ↓reduceIte]

/-- The meeting of a thread at an aligned instruction whose guard holds. -/
theorem meeting?_aligned {s : Exec} {st : LStmt Form} {c : Collective}
    (hcol : collective? sem m s.machine id = some (st, c)) (ha : c.aligned = true)
    (hg : guardHolds m id st (enter id s) = .ok true) :
    meeting? sem m id s = some (alignedMeeting sem m id st c (enter id s)) := by
  unfold meeting?
  rw [hcol]
  simp only []
  rw [hg]
  simp only [ha, ↓reduceIte]

/-- **A step of a group has exactly one outcome**: if the threads meet as `ms` and do
their parts from the state the step begins in to `s'`, the step is taken, the oracle is
held to what was asked, and it ends in `s'`. -/
theorem takes_group {s s' : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (hm : meeting? sem m id s = some (.ok (some ms)))
    (hacc : Accepts m (brought ms) ms (enter id s) s') (out : Except Failure Exec) :
    Takes sem m id s out ↔ out = .ok s' := by
  have hstep : step sem m id s = .ok s' := by
    rw [step_eq s (parked_of_meeting? hm), hm]
    exact hacc.accepts
  have hready : ready sem m id s = true := by rw [ready_eq s (parked_of_meeting? hm), hm]
  have hallowed : Allowed sem m id s := by
    rw [allowed_eq s (parked_of_meeting? hm), hm]; exact hacc.admitted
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

/-! ## The meeting of an aligned warp -/

/-- Where a thread in a call is. -/
theorem position?_of_inCall {j : ThreadId} {s : Exec} {fr : Frame} {rest : List Frame}
    (h : InCall s j fr rest) :
    position? s.machine j =
      some (fr.func, fr.pc, fr.phase, passes s.machine j (fr.func, fr.pc)) := by
  obtain ⟨th, h1, h2⟩ := h
  unfold position? passes
  simp [h1, Thread.top?, h2]

/-- A thread at a place has passed the instruction there as often as the place says. -/
theorem passes_of_position {M : Machine} {j : ThreadId} {f pc ph n : Nat}
    (h : position? M j = some (f, pc, ph, n)) : passes M j (f, pc) = n := by
  unfold position? at h
  unfold passes
  cases hth : M.thread? j with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    cases htop : th.top? with
    | none => simp [htop] at h
    | some fr =>
      simp only [Option.bind_some, htop, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -, rfl⟩ := h
      rfl

/-- A thread at a place is not ahead of it. -/
theorem ahead_of_position {M : Machine} {j : ThreadId} {pos : Option (Nat × Nat × Nat × Nat)}
    (h : position? M j = pos) : ahead M j pos = false := by
  cases pos with
  | none => rfl
  | some p =>
    obtain ⟨f, pc, ph, n⟩ := p
    show decide (n < passes M j (f, pc)) = false
    rw [passes_of_position h]
    simp

theorem guards_eq {st : LStmt Form} {s : Exec} :
    ∀ {js : List ThreadId}, (∀ j ∈ js, guardHolds m j st s = .ok true) →
      guards m st s js = .ok (js.map fun _ => true)
  | [], _ => rfl
  | j :: js, h => by
    unfold guards
    rw [h j List.mem_cons_self, guards_eq fun k hk => h k (List.mem_cons_of_mem _ hk)]
    rfl

theorem terms_eq {c : Collective} {s : Exec} {own : Meet} :
    ∀ {js : List ThreadId}, (∀ j ∈ js, peek m j c.meets s = .ok own) →
      terms m c s js = .ok (js.map fun _ => own)
  | [], _ => rfl
  | j :: js, h => by
    unfold terms
    rw [h j List.mem_cons_self, terms_eq fun k hk => h k (List.mem_cons_of_mem _ hk)]
    rfl

/-- **The meeting of an aligned instruction, from its members.** If the threads are
running and at the place, the guard holds for each, each has the same terms, and each
offer reads as given, they meet, each with its offer. -/
theorem alignedAt_eq {lanes : List ThreadId} {pos : Option (Nat × Nat × Nat × Nat)}
    {st : LStmt Form} {c : Collective} {s : Exec} {own : Meet} {off : ThreadId → List Nat}
    (hrun : ∀ j ∈ lanes, s.machine.running j = true)
    (hpos : ∀ j ∈ lanes, position? s.machine j = pos)
    (hg : ∀ j ∈ lanes, guardHolds m j st s = .ok true)
    (ht : ∀ j ∈ lanes, peek m j c.meets s = .ok own)
    (ho : ∀ j ∈ lanes, peek m j c.offer s = .ok (off j)) :
    alignedAt sem m lanes pos st c s = .ok (some (lanes.map fun j => (j, c, off j))) := by
  have h1 : (lanes.any fun j => (s.machine.thread? j).isNone) = false := by
    rw [List.any_eq_false]
    intro j hj
    have := hrun j hj
    unfold Machine.running at this
    cases hth : s.machine.thread? j with
    | none => rw [hth] at this; cases this
    | some th => simp
  have h2 : (lanes.any fun j => !s.machine.running j) = false := by
    rw [List.any_eq_false]
    intro j hj
    simp [hrun j hj]
  have h2' : (lanes.any fun j => position? s.machine j != pos && executesAligned sem m s j)
      = false := by
    rw [List.any_eq_false]
    intro j hj
    simp [hpos j hj]
  have h2'' : (lanes.any fun j => ahead s.machine j pos) = false := by
    rw [List.any_eq_false]
    intro j hj
    simp [ahead_of_position (hpos j hj)]
  have h3 : (lanes.all fun j => position? s.machine j == pos) = true := by
    rw [List.all_eq_true]
    intro j hj
    simp [hpos j hj]
  have h4 : ((lanes.map fun _ => true).all (·)) = true := by simp
  have h5 : ((lanes.map fun _ => own).all (· == (lanes.map fun _ => own).headD ⟨[], 0⟩)) = true := by
    cases lanes <;> simp
  have h6 : offers m s (lanes.map (·, c)) = .ok (lanes.map fun j => (j, c, off j)) := by
    have := offers_eq (m := m) (s := s) (ms := lanes.map fun j => (j, c, off j)) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact ho j hj)
    simpa [List.map_map, Function.comp_def] using this
  unfold alignedAt
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h2'']),
    if_neg (by simp [h2']), if_pos h3, guards_eq hg]
  simp only [Except.bind]
  rw [if_pos h4, terms_eq ht]
  simp only []
  rw [if_pos h5, h6]
  rfl

/-- **The meeting of a thread at an aligned instruction**, from facts about the threads of
its warp where the step begins. -/
theorem meeting?_aligned_eq {s : Exec} {st : LStmt Form} {c : Collective} {own : Meet}
    {off : ThreadId → List Nat}
    (hcol : collective? sem m s.machine id = some (st, c)) (ha : c.aligned = true)
    (hrun : ∀ j ∈ warpOf id, (enter id s).machine.running j = true)
    (hpos : ∀ j ∈ warpOf id,
      position? (enter id s).machine j = position? (enter id s).machine id)
    (hg : ∀ j ∈ warpOf id, guardHolds m j st (enter id s) = .ok true)
    (ht : ∀ j ∈ warpOf id, peek m j c.meets (enter id s) = .ok own)
    (ho : ∀ j ∈ warpOf id, peek m j c.offer (enter id s) = .ok (off j)) :
    meeting? sem m id s = some (.ok (some ((warpOf id).map fun j => (j, c, off j)))) := by
  rw [meeting?_aligned hcol ha (hg id (self_mem_warpOf id))]
  unfold alignedMeeting
  rw [alignedAt_eq hrun hpos hg ht ho]

/-- The lanes of the threads of a warp are the 32 lanes, in order. -/
theorem lanes_warpOf (id : ThreadId) :
    ((warpOf id).map fun j => Launch.lane j.thread) = List.range warpSize := by
  unfold warpOf
  rw [List.map_map]
  have : ∀ i ∈ List.range warpSize,
      ((fun j : ThreadId => Launch.lane j.thread) ∘
        fun i => (⟨id.cta, Launch.warp id.thread * warpSize + i⟩ : ThreadId)) i = i := by
    intro i hi
    have hlt : i < 32 := by simpa [warpSize] using List.mem_range.mp hi
    show (Launch.warp id.thread * warpSize + i) % warpSize = i
    simp only [warpSize]
    omega
  rw [List.map_congr_left this, List.map_id']

/-- The thread of a warp at a lane. -/
theorem mem_warpOf_lane {l : Nat} (h : l < warpSize) :
    ∃ j ∈ warpOf id, Launch.lane j.thread = l := by
  refine ⟨⟨id.cta, Launch.warp id.thread * warpSize + l⟩,
    List.mem_map.mpr ⟨l, List.mem_range.mpr h, rfl⟩, ?_⟩
  show (Launch.warp id.thread * warpSize + l) % warpSize = l
  simp only [warpSize] at h ⊢
  omega

/-- **What the lanes of a warp brought**, as a table: for a lane of the warp, what its
thread brought; nothing beyond. -/
theorem brought_warpOf {c : Collective} {off : ThreadId → List Nat} {x : Nat → List Nat}
    (hx : ∀ j ∈ warpOf id, x (Launch.lane j.thread) = off j) :
    brought ((warpOf id).map fun j => (j, c, off j)) =
      fun l => if l < warpSize then some (x l) else none := by
  have hl : (((warpOf id).map fun j => (j, c, off j)).map fun y => Launch.lane y.1.thread) =
      List.range warpSize := by
    rw [List.map_map]
    exact lanes_warpOf id
  funext l
  by_cases h : l < warpSize
  · rw [if_pos h]
    obtain ⟨j, hj, rfl⟩ := mem_warpOf_lane (id := id) h
    have := brought_of_mem (ms := (warpOf id).map fun j => (j, c, off j))
      (x := (j, c, off j)) (by rw [hl]; exact List.nodup_range) (List.mem_map.mpr ⟨j, hj, rfl⟩)
    rw [this, hx j hj]
  · rw [if_neg h]
    refine brought_none fun y hy e => h ?_
    have : Launch.lane y.1.thread ∈ List.range warpSize := by
      rw [← hl]
      exact List.mem_map.mpr ⟨y, hy, rfl⟩
    rw [← e]
    exact List.mem_range.mp this

theorem collective?_enter (s : Exec) (id' j : ThreadId) :
    collective? sem m (enter id' s).machine j = collective? sem m s.machine j := by
  unfold collective? stmt? phase
  simp only [enter, Machine.thread?_markStarted]

/-- Where a thread is does not change where a step begins. -/
theorem position?_enter (s : Exec) (id' j : ThreadId) :
    position? (enter id' s).machine j = position? s.machine j := by
  unfold position?
  simp only [enter, Machine.thread?_markStarted]

theorem passes_enter (s : Exec) (id' j : ThreadId) (site : Nat × Nat) :
    passes (enter id' s).machine j site = passes s.machine j site := by
  unfold passes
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
  have hp : ∀ k : ThreadId, (position? M k).map (fun p => (p.1, p.2.1, p.2.2.1)) =
      ((M.thread? k).bind (·.top?)).map fun fr => (fr.func, fr.pc, fr.phase) := by
    intro k
    unfold position?
    cases M.thread? k with
    | none => rfl
    | some th =>
      show (th.top?.map _).map _ = th.top?.map _
      cases th.top? <;> rfl
  have h0 := (hp j).symm.trans ((congrArg _ h).trans (hp id))
  unfold collective? phase
  rw [hs j, hs id]
  cases hj : (M.thread? j).bind (·.top?) with
  | none =>
    cases hi : (M.thread? id).bind (·.top?) with
    | none => rfl
    | some b => rw [hj, hi] at h0; cases h0
  | some a =>
    cases hi : (M.thread? id).bind (·.top?) with
    | none => rw [hj, hi] at h0; cases h0
    | some b =>
      rw [hj, hi] at h0
      have h' : (a.func, a.pc, a.phase) = (b.func, b.pc, b.phase) := Option.some.inj h0
      have h1 : a.func = b.func := congrArg (·.1) h'
      have h2 : a.pc = b.pc := congrArg (·.2.1) h'
      have h3 : a.phase = b.phase := congrArg (·.2.2) h'
      simp only [Option.bind_some, Option.map_some, Option.getD_some, h1, h2, h3]

/-- The members of a meeting are in the CTA of the thread that names it. -/
theorem cta_of_mem_meeting? {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    j.cta = id.cta := by
  obtain ⟨st, c, _, _, hcase⟩ := meeting_of_meeting? h
  rcases hcase with ⟨_, hmeet⟩ | ⟨_, hmeet⟩
  · obtain ⟨own, _, _, hmem, _⟩ := meeting_inv hmeet.symm
    exact (mem_named (hmem ▸ hj : j ∈ named (enter id s).machine id own.mask)).1
  · obtain ⟨hfst, _, _⟩ := alignedAt_inv hmeet.symm
    exact (mem_warpOf (hfst ▸ hj)).1

/-- **Every member of a meeting finds the same meeting.** -/
theorem meeting?_eq_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    meeting? sem m j s = some (.ok (some ms)) := by
  obtain ⟨st, c, hcol, _, hcase⟩ := meeting_of_meeting? h
  rcases hcase with ⟨_, hmeet⟩ | ⟨hal, hmeet⟩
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
    obtain ⟨hfst, _, hpos, hgs⟩ := alignedAt_inv hmeet.symm
    have hjw : j ∈ warpOf id := hfst ▸ hj
    obtain ⟨hcta, hwarp⟩ := mem_warpOf hjw
    have he : enter j s = enter id s := enter_congr hcta s
    have hp : position? (enter id s).machine j = position? (enter id s).machine id := hpos j hjw
    have hp' : position? s.machine j = position? s.machine id := by
      rw [position?_enter, position?_enter] at hp
      exact hp
    have hcolj : collective? sem m s.machine j = some (st, c) :=
      (collective?_of_position hp').trans hcol
    rw [meeting?_aligned hcolj hal (by rw [he]; exact hgs j hjw), he, hmeet]
    unfold alignedMeeting
    rw [warpOf_congr hcta hwarp, hp]

/-- **A step of a group is the same step whichever member names it.** -/
theorem step_eq_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    step sem m j s = step sem m id s := by
  rw [step_eq s (parked_of_meeting? (meeting?_eq_of_mem h hj)), step_eq s (parked_of_meeting? h),
    meeting?_eq_of_mem h hj, h, enter_congr (cta_of_mem_meeting? h hj)]

/-- It advances the same threads. -/
theorem movers_eq_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1)) :
    movers sem m j s = movers sem m id s := by
  rw [movers_eq s (parked_of_meeting? (meeting?_eq_of_mem h hj)), movers_eq s (parked_of_meeting? h),
    meeting?_eq_of_mem h hj, h]

/-- **And it has the same outcomes**, the answers of the oracle that are left included. -/
theorem takes_iff_of_mem {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) {j : ThreadId} (hj : j ∈ ms.map (·.1))
    (out : Except Failure Exec) : Takes sem m j s out ↔ Takes sem m id s out := by
  unfold Takes
  rw [ready_eq s (parked_of_meeting? (meeting?_eq_of_mem h hj)), ready_eq s (parked_of_meeting? h),
    allowed_eq s (parked_of_meeting? (meeting?_eq_of_mem h hj)), allowed_eq s (parked_of_meeting? h),
    step_eq_of_mem h hj, meeting?_eq_of_mem h hj, h, enter_congr (cta_of_mem_meeting? h hj)]

/-! ## A thread that passes an aligned instruction -/

/-- The record of a pass, as a change of the thread. -/
theorem pass_eq (site : Nat × Nat) (s : Exec) :
    pass id site s = onThread id (fun t => { t with passed := site :: t.passed }) s := rfl

/-- A thread is in the same call when a pass was recorded. -/
theorem InCall.pass {s : Exec} {fr : Frame} {rest : List Frame} (h : InCall s id fr rest)
    (site : Nat × Nat) : InCall (Step.pass id site s) id fr rest := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨{ th with passed := site :: th.passed }, ?_, h2⟩
  rw [thread?_pass, h1]
  rfl

/-- It has passed that instruction once more, and the others as often as before. -/
theorem passes_pass {s : Exec} {fr : Frame} {rest : List Frame} (h : InCall s id fr rest)
    (site site' : Nat × Nat) :
    passes (pass id site s).machine id site' =
      passes s.machine id site' + if site = site' then 1 else 0 := by
  obtain ⟨th, h1, _⟩ := h
  unfold passes
  rw [thread?_pass, h1]
  show (site :: th.passed).count site' = th.passed.count site' + _
  rw [List.count_cons]
  simp only [beq_iff_eq]

/-- What a step keeps, it keeps of the states with a pass recorded. -/
theorem Kept.pass {s s' : Exec} (h : Kept id s s') (site : Nat × Nat) :
    Kept id (pass id site s) (pass id site s') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pass_eq, pass_eq, global_onThread, global_onThread]; exact h.global
  · rw [pass_eq, pass_eq, const_onThread, const_onThread]; exact h.const
  · rw [pass_eq, pass_eq, param_onThread, param_onThread]; exact h.param
  · intro c; rw [pass_eq, pass_eq, shared?_onThread, shared?_onThread]; exact h.shared c
  · intro c; rw [pass_eq, pass_eq, mbars?_onThread, mbars?_onThread]; exact h.mbars c
  · rw [launch_pass, launch_pass]; exact h.launch
  · rw [oracle_pass, oracle_pass]; exact h.oracle
  · intro id' hne
    rw [thread?_pass_of_ne _ _ hne, thread?_pass_of_ne _ _ hne]
    exact h.others id' hne
  · intro th' hth' hd
    rw [thread?_pass] at hth'
    cases e : s'.machine.thread? id with
    | none => rw [e] at hth'; cases hth'
    | some t1 =>
      rw [e] at hth'
      cases hth'
      obtain ⟨th, e0, d0, l, c, p, a⟩ := h.own t1 e hd
      refine ⟨{ th with passed := site :: th.passed }, ?_, d0, l, c, congrArg (site :: ·) p, a⟩
      rw [thread?_pass, e0]
      rfl

/-- **A step of a thread that passes an aligned instruction.** The thread is in a call
at an aligned collective instruction; its guard fails; and no thread of its warp is at
the same place, on the same visit, with a guard that holds. Then the step has exactly one
outcome: the thread is one statement further, and what `Kept` lists is as it was in the
state with the pass recorded (`pass`): the thread has passed this instruction once more
(`passes_pass`). -/
theorem InCall.takes_pass {s : Exec} {fr : Frame} {rest : List Frame} {st : LStmt Form}
    {d : Decls} {c : Collective} (h : InCall s id fr rest) (hat : At m id s st d)
    (hc : sem.collective st.form = some c) (ha : c.aligned = true) (hg : Skips d fr st.guard)
    (hnone : ∀ j ∈ warpOf id, position? s.machine j = position? s.machine id →
      guardHolds m j st (Step.enter id s) ≠ .ok true) :
    ∃ s', (∀ out, Takes sem m id s out ↔ out = .ok s') ∧ InCall s' id fr.advance rest ∧
      Kept id (Step.pass id (fr.func, fr.pc) s) s' := by
  have hcol : collective? sem m s.machine id = some (st, c) := collective?_of_at hat hc
  have hgf : guardHolds m id st (Step.enter id s) = .ok false :=
    guardHolds_of_fails (by rw [decls?_enter]; exact hat.decls)
      (hg.fails (h.enter.withOracle []))
  have hmix : alignedMixed m id st (Step.enter id s) = false := by
    unfold alignedMixed
    rw [List.any_eq_false]
    intro j hj
    rw [position?_enter, position?_enter]
    by_cases hp : position? s.machine j = position? s.machine id
    · have := hnone j hj hp
      cases hgj : guardHolds m j st (Step.enter id s) with
      | error e => simp
      | ok b => cases b <;> simp_all
    · simp [hp]
  have hm : meeting? sem m id s = none := by
    unfold meeting?
    rw [hcol]
    simp only []
    rw [hgf]
    simp [hmix]
  have hsite : alignedSite? sem m s.machine id = some (fr.func, fr.pc) := by
    unfold alignedSite?
    rw [hcol, position?_of_inCall h]
    simp [ha]
  obtain ⟨s1, hb, hin, hk⟩ := h.step_skip (sem := sem) hat (hg.fails h)
  have hstep : step sem m id s = .ok (Step.pass id (fr.func, fr.pc) s1) := by
    rw [step_eq s (parked_of_collective? hcol), hm]
    show alone sem m id s = _
    unfold alone
    rw [hsite]
    have : Step.thread sem m id s = .ok s1 := hb.2
    rw [this]
    rfl
  have hready : ready sem m id s = true := by rw [ready_eq s (parked_of_collective? hcol), hm]
  have hallowed : Allowed sem m id s := by
    rw [allowed_eq s (parked_of_collective? hcol), hm]; exact hb.1
  refine ⟨_, fun out => ⟨?_, ?_⟩, hin.pass _, hk.pass _⟩
  · rintro ⟨_, _, ht⟩
    rw [hstep] at ht
    cases out with
    | error f => cases ht
    | ok x => cases ht; rfl
  · rintro rfl
    exact ⟨hready, hallowed, hstep⟩

end Step

end PTX
