module

public import PTXLean.Core.Logic.Shared

/-!
# Logic: barriers

The two steps of a thread at a barrier (`Step/Basic.lean`), from facts about the threads,
so that a proof does not unfold `Step.resume` or the handler of `arrive`.

**Any module.**

* `Step.takes_of_at`: at an instruction that is not collective, what the step can do is
  what the step of the thread can do, also in a module that has collective instructions
  or barriers elsewhere.

**The arrival.**

* `Step.Arrivals`: the arrivals a thread has; kept by every step that keeps the thread's
  own (`Arrivals.of_kept`).
* `Interp.arrived_ok`: when an arrival has a meaning, from what is known of the thread and
  of the other threads of the CTA: the barrier is one of sixteen, the count is one the
  spec allows, the thread has not arrived there, and every other arrival at the barrier
  names the same count and is at the same instruction.
* `Step.InCall.step_park`: the step of a thread that signals its arrival and waits. The
  thread is in the same call, at the same instruction, in the later phase, with the
  arrival; what `Kept` lists is as it was in the state with the arrival recorded
  (`Step.arrivedAt`).

**The step that completes a barrier.**

* `Step.completes?_of_all`: a barrier without a count is complete for all the threads
  that have arrived, when every thread of the CTA that has not exited has.
* `Step.not_ready_of_fresh`: while a thread of the CTA that has not exited has not
  arrived, a thread that waits at a barrier without a count cannot step.
* `Step.takes_release`: the step of a parked thread whose barrier is complete for it has
  exactly one outcome, the state with the barrier completed (`Step.release`).
* `Step.release_spec`: that state: memories and launch as they were, every thread the
  barrier did not complete for as it was, and each one it completed for released
  (`Step.released`); `Step.released_of`: such a thread is at the next instruction, in its
  first phase, without the arrival.

**A barrier with a thread count.**

* `Step.counted_stable`: a barrier with a count that is complete stays complete for the
  same threads, in every state of the launch in which the threads of the warps that had
  arrived are as they were and a warp that has arrived since is later in the order of
  arrivals. What the other threads did in between (arrive, exit, go on) does not matter.
* `Interp.arrived_stamp`: an arrival takes its place after all that are there, which is
  what puts a warp that arrives later behind those that had.
* `Step.arrivals_init`: at the start of a launch no thread has arrived anywhere.
-/

@[expose] public section

namespace PTX

universe u

namespace Interp

/-- **When an arrival has a meaning.** The thread is at an instruction; the barrier is one
of the sixteen; a count is not 0 and is a multiple of the warp size; the thread has no
arrival at the barrier; and every other thread of the CTA that has an arrival at it
named the same count, at the same instruction (a thread that has exited keeps an arrival
it made without waiting). Then the arrival is recorded, with its place in the order. -/
theorem arrived_ok {id : ThreadId} {a : Nat} {count : Option Nat} {aligned waits : Bool}
    {t : Thread} {M : Machine} {fr : Frame} (htop : t.top? = some fr) (ha : a < 16)
    (hc0 : count ≠ some 0) (hcm : ∀ b, count = some b → b % warpSize = 0)
    (hnone : ∀ y ∈ t.arrivals, y.barrier ≠ a)
    (hothers : ∀ k th y, k < M.launch.block.count → M.thread? ⟨id.cta, k⟩ = some th →
      th.arrivals.find? (·.barrier == a) = some y → y.count = count ∧ y.site = (fr.func, fr.pc)) :
    ∃ stamp, arrived id a count aligned waits t M =
      .ok { t with arrivals :=
        { barrier := a, count, waits, aligned, site := (fr.func, fr.pc), stamp } :: t.arrivals } := by
  have hmem : ∀ z ∈ (List.range M.launch.block.count).filterMap (fun k =>
      (M.thread? ⟨id.cta, k⟩).bind fun th => (th.arrivals.find? (·.barrier == a)).map (k, ·)),
      z.2.count = count ∧ z.2.site = (fr.func, fr.pc) := by
    intro z hz
    obtain ⟨k, hlt, hk⟩ := List.mem_filterMap.mp hz
    cases hth : M.thread? ⟨id.cta, k⟩ with
    | none => rw [hth] at hk; cases hk
    | some th =>
      rw [hth] at hk
      simp only [Option.bind_some] at hk
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact hothers k th y (List.mem_range.mp hlt) hth hy
  refine ⟨((List.range M.launch.block.count).filterMap (fun k =>
      (M.thread? ⟨id.cta, k⟩).bind fun th => (th.arrivals.find? (·.barrier == a)).map (k, ·))).foldl
      (fun n y => max n (y.2.stamp + 1)) 0, ?_⟩
  unfold arrived
  rw [htop]
  simp only []
  have h1 : ¬ (16 ≤ a) := by omega
  have h2 : (count == some 0) = false := by
    cases count with
    | none => rfl
    | some b => simp only [beq_eq_false_iff_ne, ne_eq]; exact hc0
  have h3 : count.any (· % warpSize != 0) = false := by
    cases count with
    | none => rfl
    | some b => simp [hcm b rfl]
  have h4 : t.arrivals.any (·.barrier == a) = false := by
    rw [List.any_eq_false]
    intro y hy
    simpa using hnone y hy
  rw [if_neg h1, h2, h3, h4]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by
    rw [Bool.not_eq_true, List.any_eq_false]
    intro z hz
    simp [(hmem z hz).1])]
  have hnil : ((List.range M.launch.block.count).filterMap (fun k =>
      (M.thread? ⟨id.cta, k⟩).bind fun th => (th.arrivals.find? (·.barrier == a)).map (k, ·))).filter
      (fun y => y.2.site != (fr.func, fr.pc) && (aligned || y.2.aligned)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz
    simp [(hmem z hz).2]
  rw [hnil]
  rfl

theorem foldl_max_stamp : ∀ (l : List (Nat × Arrival)) (n : Nat),
    n ≤ l.foldl (fun n y => max n (y.2.stamp + 1)) n ∧
      ∀ y ∈ l, y.2.stamp < l.foldl (fun n y => max n (y.2.stamp + 1)) n
  | [], n => ⟨Nat.le_refl n, fun _ h => nomatch h⟩
  | z :: l, n => by
    obtain ⟨h1, h2⟩ := foldl_max_stamp l (max n (z.2.stamp + 1))
    rw [List.foldl_cons]
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact h2 y hy

/-- **An arrival takes its place after all that are there**: its stamp is above that of
every arrival at the barrier of a thread of the CTA, also of one that has exited since. -/
theorem arrived_stamp {id : ThreadId} {a : Nat} {count : Option Nat} {aligned waits : Bool}
    {t t' : Thread} {M : Machine} (h : arrived id a count aligned waits t M = .ok t') :
    ∃ x, t'.arrivals = x :: t.arrivals ∧ x.barrier = a ∧
      ∀ y ∈ Step.arrivals M id.cta a, y.2.stamp < x.stamp := by
  unfold arrived at h
  split at h
  · cases h
  · simp only [] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · cases h
                  exact ⟨_, rfl, rfl, (foldl_max_stamp _ 0).2⟩

end Interp

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}
  {d : Decls}

/-! ## Any module -/

/-- **At an instruction that is not collective, what the step can do is what the step of
the thread can do**, whatever else the module has. -/
theorem takes_of_at {s : Exec} {st : LStmt Form} (hat : At m id s st d)
    (hc : sem.collective st.form = none) {out : Except Failure Exec} :
    Takes sem m id s out ↔ Behaves sem m id s out := by
  have hcol : collective? sem m s.machine id = none := by
    unfold collective?
    rw [hat.stmt]
    simp [hc]
  exact takes_of_plain hcol (parked_of_phase hat.phase)

/-! ## The arrivals of a thread -/

/-- The state with the arrival `x` recorded for thread `id`. -/
def arrivedAt (id : ThreadId) (x : Arrival) (s : Exec) : Exec :=
  onThread id (fun t => { t with arrivals := x :: t.arrivals }) s

/-- **Thread `id` has the arrivals `l`.** -/
def Arrivals (s : Exec) (id : ThreadId) (l : List Arrival) : Prop :=
  ∃ th, s.machine.thread? id = some th ∧ th.arrivals = l

theorem Arrivals.of_thread? {s s' : Exec} {l : List Arrival} (h : Arrivals s id l)
    (e : s'.machine.thread? id = s.machine.thread? id) : Arrivals s' id l := by
  obtain ⟨th, h1, h2⟩ := h
  exact ⟨th, e.trans h1, h2⟩

/-- **At the start of a launch no thread has arrived at a barrier.** -/
theorem arrivals_init {l : Launch} {st : Start} {M : Machine} (h : Machine.init m l st = some M)
    (hid : l.has id = true) (o : List Nat) : Arrivals ⟨M, o⟩ id [] := by
  have hs := Machine.isSome_thread?_init h id
  rw [hid] at hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨rs, hp⟩ := Machine.thread_init h ht
  exact ⟨t, ht, Thread.arrivals_push hp⟩

/-- **The arrivals are kept by a step that keeps the thread's own**, if the thread still
runs. -/
theorem Arrivals.of_kept {s s' : Exec} {l : List Arrival} (h : Arrivals s id l)
    (hk : Kept id s s') (hrun : s'.machine.running id = true) : Arrivals s' id l := by
  unfold Machine.running at hrun
  cases hth : s'.machine.thread? id with
  | none => rw [hth] at hrun; cases hrun
  | some th' =>
    rw [hth] at hrun
    obtain ⟨th, e, _, _, _, _, ha⟩ := hk.own th' hth (by simpa using hrun)
    obtain ⟨th0, e0, h0⟩ := h
    rw [e] at e0
    cases e0
    exact ⟨th', hth, ha.trans h0⟩

/-- After an arrival was recorded the thread has it, before the others. -/
theorem Arrivals.arrivedAt {s : Exec} {l : List Arrival} (h : Arrivals s id l) (x : Arrival) :
    Arrivals (Step.arrivedAt id x s) id (x :: l) := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨{ th with arrivals := x :: th.arrivals }, ?_, by rw [← h2]⟩
  unfold Step.arrivedAt
  rw [thread?_onThread, h1]
  rfl

/-- A change of the frame of the current call leaves the arrivals. -/
theorem Arrivals.onThread_modifyTop {s : Exec} {l : List Arrival} (h : Arrivals s id l)
    (g : Frame → Frame) : Arrivals (onThread id (·.modifyTop g) s) id l := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨th.modifyTop g, by rw [thread?_onThread, h1]; rfl, ?_⟩
  exact (modifyTop_own th g).2.2.2.2.trans h2

/-- The thread is in the same call when an arrival was recorded. -/
theorem InCall.arrivedAt {s : Exec} {fr : Frame} {rest : List Frame} (h : InCall s id fr rest)
    (x : Arrival) : InCall (Step.arrivedAt id x s) id fr rest := by
  obtain ⟨th, h1, h2⟩ := h
  refine ⟨{ th with arrivals := x :: th.arrivals }, ?_, h2⟩
  unfold Step.arrivedAt
  rw [thread?_onThread, h1]
  rfl

/-- A change of a thread and the beginning of a step commute. -/
theorem enter_onThread (g : Thread → Thread) (s : Exec) (id' : ThreadId) :
    enter id' (onThread id g s) = onThread id g (enter id' s) := by
  unfold onThread
  rw [thread?_enter]
  cases s.machine.thread? id with
  | none => rfl
  | some t => exact enter_setThread _ _

/-! ## The arrival -/

namespace InCall

variable {s : Exec} {fr : Frame} {rest : List Frame}

/-- **A thread in a call signals its arrival**, where the arrival has a meaning: the
state afterwards is the one with the arrival recorded. -/
theorem run_arrive (h : InCall s id fr rest) {a : Nat} {count : Option Nat}
    {aligned waits : Bool} {x : Arrival}
    (hok : ∀ th, s.machine.thread? id = some th →
      Interp.arrived id a count aligned waits th s.machine =
        .ok { th with arrivals := x :: th.arrivals }) :
    Interp.run d id (Sem.arrive a count aligned waits) s = .ok ((), Step.arrivedAt id x s) := by
  obtain ⟨th, hth, _⟩ := h.thread
  have h1 := (Interp.thread?_of_thread hth).1
  rw [Sem.arrive, Interp.run_perform]
  simp only [Interp.handle, hth, Except.bind, hok th h1, Except.map]
  unfold Step.arrivedAt onThread
  rw [h1]

theorem behaves_arrive_bind {β : Type} (h : InCall s id fr rest) {a : Nat}
    {count : Option Nat} {aligned waits : Bool} {x : Arrival}
    (hok : ∀ th, s.machine.thread? id = some th →
      Interp.arrived id a count aligned waits th s.machine =
        .ok { th with arrivals := x :: th.arrivals })
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    Interp.Behaves d id ((Sem.arrive a count aligned waits).bind f) s out ↔
      Interp.Behaves d id (f ()) (Step.arrivedAt id x s) out :=
  Interp.behaves_bind_of_ok ⟨Interp.admitted_arrive a count aligned waits s, h.run_arrive hok⟩ f out

variable {st : LStmt Form}

/-- **A step of a thread that signals its arrival at a barrier and waits.** The thread is
in the same call, at the same instruction, in phase `k`; it has the arrival; and what
`Kept` lists is as it was in the state with the arrival recorded. -/
theorem step_park (h : InCall s id fr rest) (hat : At m id s st d) {x : Arrival} {k : Nat}
    {l : List Arrival} (harr : Arrivals s id l)
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.phase k, Step.arrivedAt id x (Step.enter id s)))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id { fr with phase := k } rest ∧
      Arrivals s' id (x :: l) ∧ Kept id (Step.arrivedAt id x s) s' := by
  have h1 : InCall (Step.arrivedAt id x (Step.enter id s)) id fr rest := (h.enter).arrivedAt x
  obtain ⟨th, hth, _⟩ := h1.thread
  have hb := (behaves_iff hat hp hth (t' := th.modifyTop fun f => { f with phase := k })
    (o := (Step.arrivedAt id x (Step.enter id s)).oracle) rfl _).mpr rfl
  have he : ({ Interp.setThread id (th.modifyTop fun f => { f with phase := k })
        (Step.arrivedAt id x (Step.enter id s)) with
        oracle := (Step.arrivedAt id x (Step.enter id s)).oracle } : Exec) =
      onThread id (·.modifyTop fun f => { f with phase := k })
        (Step.arrivedAt id x (Step.enter id s)) := by
    unfold onThread
    rw [(Interp.thread?_of_thread hth).1]
    rfl
  rw [he] at hb
  refine ⟨_, hb, h1.onThread_modifyTop _, ?_, ?_⟩
  · exact ((harr.of_thread? (thread?_enter _ _)).arrivedAt x).onThread_modifyTop _
  · have e : Step.arrivedAt id x (Step.enter id s) = Step.enter id (Step.arrivedAt id x s) :=
      (enter_onThread _ s id).symm
    rw [e]
    exact (kept_enter _).trans (kept_modifyTop _ _)

/-- A thread in a call, at a statement of a form that waits, in a later phase, is
parked. -/
theorem parked (h : InCall s id fr rest) {fn : LFunction Form} {st : LStmt Form}
    (hfn : m.funcs[fr.func]? = some fn) (hst : fn.body.bind (·[fr.pc]?) = some st)
    (hw : sem.waits st.form = true) (hph : fr.phase ≠ 0) :
    Step.parked sem m s.machine id = true := by
  obtain ⟨th, h1, h2⟩ := h
  have htop : th.top? = some fr := by simp [Thread.top?, h2]
  have hs : stmt? m s.machine id = some st := by
    simp only [stmt?, h1, Option.bind_some, Thread.stmt?, htop, hfn]
    exact hst
  unfold Step.parked
  simp [phase, h1, htop, hph, hs, hw]

end InCall

/-! ## The step that completes a barrier -/

/-- Marking a CTA as started does not change what an arrival means. -/
theorem arrived_markStarted (id' : ThreadId) (a : Nat) (count : Option Nat) (aligned waits : Bool)
    (t : Thread) (M : Machine) (c : Nat) :
    Interp.arrived id' a count aligned waits t (M.markStarted c) =
      Interp.arrived id' a count aligned waits t M := by
  unfold Interp.arrived
  simp only [Machine.thread?_markStarted]
  rfl

/-- What the arrivals at a barrier are: for each thread of the CTA that has an arrival
there, that arrival. -/
theorem mem_arrivals {M : Machine} {c a : Nat} {y : Nat × Arrival} :
    y ∈ arrivals M c a ↔ y.1 < M.launch.block.count ∧ ∃ th, M.thread? ⟨c, y.1⟩ = some th ∧
      th.arrivals.find? (·.barrier == a) = some y.2 := by
  unfold arrivals
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases hth : M.thread? ⟨c, t⟩ with
    | none => rw [hth] at h; cases h
    | some th =>
      rw [hth] at h
      simp only [Option.bind_some] at h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨List.mem_range.mp ht, th, hth, hx⟩
  · rintro ⟨hlt, th, hth, hx⟩
    refine ⟨y.1, List.mem_range.mpr hlt, ?_⟩
    rw [hth]
    simp [hx]

/-- Pairs made of the elements of a list without repetition, each with something, have
different first parts. -/
theorem nodup_fst_filterMap {α : Type} (g : Nat → Option (Nat × α))
    (hg : ∀ t y, g t = some y → y.1 = t) : ∀ l : List Nat, l.Nodup →
      ((l.filterMap g).map (·.1)).Nodup ∧ ∀ y ∈ l.filterMap g, y.1 ∈ l
  | [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | t :: l, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ih1, ih2⟩ := nodup_fst_filterMap g hg l hnd.2
    cases hgt : g t with
    | none =>
      rw [List.filterMap_cons_none hgt]
      exact ⟨ih1, fun y hy => List.mem_cons_of_mem _ (ih2 y hy)⟩
    | some z =>
      rw [List.filterMap_cons_some hgt]
      have hz := hg t z hgt
      refine ⟨?_, fun y hy => ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih1⟩
        obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
        exact hnd.1 (hz ▸ e ▸ ih2 w hw)
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [hz]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih2 y hy)

/-- The arrivals at a barrier are of different threads. -/
theorem nodup_arrivals (M : Machine) (c a : Nat) : ((arrivals M c a).map (·.1)).Nodup := by
  unfold arrivals
  refine (nodup_fst_filterMap _ (fun t y h => ?_) _ List.nodup_range).1
  cases hth : M.thread? ⟨c, t⟩ with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [Option.bind_some] at h
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-- **A barrier without a count is complete for all the threads that have arrived, when
every thread of the CTA that has not exited has**, and the step that completes it can be
named by any of them that waits there. The arrivals there are all without a count, also
those of threads that have exited since. This says for whom the barrier is complete
(`completes?`); that the step then succeeds needs what `takes_release` asks besides. -/
theorem completes?_of_all {M : Machine} {a : Nat} {x : Arrival} {th : Thread}
    (hth : M.thread? id = some th) (hd : th.done = false)
    (hlt : id.thread < M.launch.block.count)
    (hx : th.arrivals.find? (·.barrier == a) = some x)
    (hwait : th.arrivals.find? (·.waits) = some x)
    (hall : ∀ k, k < M.launch.block.count → M.running ⟨id.cta, k⟩ = true →
      ∃ th' y, M.thread? ⟨id.cta, k⟩ = some th' ∧
        th'.arrivals.find? (·.barrier == a) = some y ∧ y.count = none)
    (hcount : ∀ y ∈ arrivals M id.cta a, y.2.count = none) :
    completes? M id = some (a, arrivals M id.cta a) := by
  have hxa : x.barrier = a := by
    have := List.find?_some hx
    simpa using this
  have hw : waitsAt? M id = some a := by
    unfold waitsAt?
    rw [hth]
    simp [hwait, hxa]
  have hself : (id.thread, x) ∈ arrivals M id.cta a :=
    mem_arrivals.mpr ⟨hlt, th, hth, hx⟩
  have hpart : participants M id.cta a = some (arrivals M id.cta a) := by
    unfold participants
    cases harr : arrivals M id.cta a with
    | nil => rw [harr] at hself; cases hself
    | cons y ys =>
      have hy : y ∈ arrivals M id.cta a := by rw [harr]; exact List.mem_cons_self
      simp only [hcount y hy]
      rw [if_pos]
      rw [List.all_eq_true]
      intro k hk
      cases hr : M.running ⟨id.cta, k⟩ with
      | false => rfl
      | true =>
        obtain ⟨thk, yk, hthk, hfk, _⟩ := hall k (List.mem_range.mp hk) hr
        have hmem : (k, yk) ∈ arrivals M id.cta a :=
          mem_arrivals.mpr ⟨List.mem_range.mp hk, thk, hthk, hfk⟩
        rw [harr] at hmem
        simp only [Bool.not_true, Bool.false_or]
        exact List.any_eq_true.mpr ⟨(k, yk), hmem, by simp⟩
  unfold completes?
  rw [hw]
  simp only [Option.bind_some]
  rw [hpart]
  simp only [Option.bind_some]
  rw [if_pos (List.any_eq_true.mpr ⟨(id.thread, x), hself, by simp⟩)]

/-- **While a thread of the CTA that has not exited has not arrived, a barrier without a
count is not complete.** -/
theorem participants_none_of_fresh {M : Machine} {c a k : Nat}
    (hk : k < M.launch.block.count) (hrun : M.running ⟨c, k⟩ = true)
    (hno : ∀ th, M.thread? ⟨c, k⟩ = some th → th.arrivals.find? (·.barrier == a) = none)
    (hcount : ∀ y ∈ arrivals M c a, y.2.count = none) : participants M c a = none := by
  unfold participants
  cases harr : arrivals M c a with
  | nil => rfl
  | cons y ys =>
    have hy : y.2.count = none := hcount y (by rw [harr]; exact List.mem_cons_self)
    simp only [hy]
    rw [if_neg]
    intro hall
    have h1 := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    rw [hrun] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    obtain ⟨z, hz, hzk⟩ := List.any_eq_true.mp h1
    have hzk' : z.1 = k := by simpa using hzk
    rw [← harr] at hz
    obtain ⟨_, th, hth, hf⟩ := mem_arrivals.mp hz
    rw [hzk'] at hth
    rw [hno th hth] at hf
    cases hf

/-- A thread that waits at a barrier without a count is not at one whose count is
broken. -/
theorem broken_of_uncounted {M : Machine} {th : Thread} {x : Arrival}
    (hth : M.thread? id = some th) (hwait : th.arrivals.find? (·.waits) = some x)
    (hc : x.count = none) : broken M id = false := by
  unfold broken
  simp [hth, hwait, hc]

/-- A thread that waits at a barrier for the other warps is not one that only meets its
own warp there. -/
theorem passes?_of_waits {M : Machine} {th : Thread} {x : Arrival}
    (hth : M.thread? id = some th) (hwait : th.arrivals.find? (·.waits) = some x) :
    passes? M id = none := by
  have hany : th.arrivals.any (·.waits) = true := by
    rw [List.any_eq_true]
    exact ⟨x, List.mem_of_find?_eq_some hwait, List.find?_some hwait⟩
  unfold passes? meets?
  rw [hth]
  simp only [Option.bind_some, hany, ↓reduceIte, Option.map_none]

/-- **While a thread of the CTA that has not exited has not arrived, a thread that waits
at a barrier without a count cannot step.** With the laws of an arrival and of the step
that completes, this is what an induction over the schedules of a kernel needs: a thread
that waits takes no step until all are there. -/
theorem not_ready_of_fresh {s : Exec} (hp : parked sem m s.machine id = true) {a k : Nat}
    {th : Thread} {x : Arrival} (hth : s.machine.thread? id = some th)
    (hwait : th.arrivals.find? (·.waits) = some x) (hc : x.count = none)
    (hxa : x.barrier = a) (hk : k < s.machine.launch.block.count)
    (hrun : s.machine.running ⟨id.cta, k⟩ = true)
    (hno : ∀ th', s.machine.thread? ⟨id.cta, k⟩ = some th' →
      th'.arrivals.find? (·.barrier == a) = none)
    (hcount : ∀ y ∈ arrivals s.machine id.cta a, y.2.count = none) :
    ready sem m id s = false := by
  have hw : waitsAt? s.machine id = some a := by
    unfold waitsAt?
    rw [hth]
    simp [hwait, hxa]
  have hcomp : completes? s.machine id = none := by
    unfold completes?
    rw [hw]
    simp only [Option.bind_some]
    rw [participants_none_of_fresh hk hrun hno hcount]
    rfl
  have hcl : clusterStop? s.machine id = none := by
    unfold clusterStop?
    rw [hth]
    have hany : th.arrivals.any (·.waits) = true := by
      rw [List.any_eq_true]
      exact ⟨x, List.mem_of_find?_eq_some hwait, List.find?_some hwait⟩
    simp only [Option.bind_some, hany, ↓reduceIte]
  unfold ready
  rw [if_pos hp, hcomp, passes?_of_waits hth hwait, hcl, broken_of_uncounted hth hwait hc]
  rfl

/-- **The step of a parked thread whose barrier is complete for it has exactly one
outcome**: the state with the barrier completed. With an aligned arrival among them, no
thread that was asked for may have exited. The arrivals are of `bar.sync` and
`bar.arrive`: none brings a predicate to be reduced. -/
theorem takes_release {s : Exec} (hp : parked sem m s.machine id = true) {a : Nat}
    {ps : List (Nat × Arrival)} (hc : completes? s.machine id = some (a, ps))
    (hal : (ps.any (·.2.aligned) && missing s.machine id.cta ps) = false)
    (hb : ∀ y ∈ ps, y.2.brings = none)
    (out : Except Failure Exec) :
    Takes sem m id s out ↔ out = .ok { s with machine := release s.machine id.cta a ps } := by
  have hstep : step sem m id s = .ok { s with machine := release s.machine id.cta a ps } := by
    rw [step_of_parked hp]
    unfold resume
    rw [hc]
    simp only [hal, mixed_of_none hb, reduce_of_none _ _ hb, Bool.false_eq_true, ↓reduceIte]
  have hready : ready sem m id s = true := by
    unfold ready
    rw [if_pos hp, hc]
    rfl
  have hallowed : Allowed sem m id s := by
    unfold Allowed
    rw [if_pos hp]
    trivial
  constructor
  · rintro ⟨_, _, ht⟩
    rw [hstep] at ht
    cases out with
    | error f => cases ht
    | ok x => cases ht; rfl
  · rintro rfl
    exact ⟨hready, hallowed, hstep⟩

/-- A thread that is released keeps its calls but for the position, and its own. -/
theorem released_of {a : Nat} {th : Thread} {fr : Frame} {rest : List Frame} {x : Arrival}
    (hfr : th.frames = fr :: rest) (hx : th.arrivals.find? (·.barrier == a) = some x)
    (hw : x.waits = true) :
    (released a th).frames = fr.advance :: rest ∧
      (released a th).arrivals = th.arrivals.filter (·.barrier != a) ∧
      (released a th).local = th.local ∧ (released a th).carry = th.carry ∧
      (released a th).passed = th.passed := by
  unfold released
  rw [hx]
  simp only [Option.any_some, hw, ↓reduceIte]
  refine ⟨by simp [Thread.modifyTop, hfr], ?_, ?_, ?_, ?_⟩
  · exact (modifyTop_own _ _).2.2.2.2
  · exact (modifyTop_own _ _).2.1
  · exact (modifyTop_own _ _).2.2.1
  · exact (modifyTop_own _ _).2.2.2.1

theorem global_releaseOne (c a : Nat) (M : Machine) (y : Nat × Arrival) :
    (releaseOne c a M y).global = M.global ∧ (releaseOne c a M y).const = M.const ∧
      (releaseOne c a M y).param = M.param ∧
      ∀ c', (releaseOne c a M y).shared? c' = M.shared? c' := by
  unfold releaseOne
  split
  · exact ⟨rfl, rfl, rfl, fun _ => Machine.shared?_setThread _ _ _ _⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem memories_foldl_releaseOne (c a : Nat) : ∀ (l : List (Nat × Arrival)) (M : Machine),
    (l.foldl (releaseOne c a) M).global = M.global ∧ (l.foldl (releaseOne c a) M).const = M.const ∧
      (l.foldl (releaseOne c a) M).param = M.param ∧
      ∀ c', (l.foldl (releaseOne c a) M).shared? c' = M.shared? c'
  | [], _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | y :: l, M => by
    obtain ⟨g1, k1, p1, s1⟩ := global_releaseOne c a M y
    obtain ⟨g2, k2, p2, s2⟩ := memories_foldl_releaseOne c a l (releaseOne c a M y)
    rw [List.foldl_cons]
    exact ⟨g2.trans g1, k2.trans k1, p2.trans p1, fun c' => (s2 c').trans (s1 c')⟩

theorem thread?_foldl_releaseOne_mem (c a : Nat) :
    ∀ (l : List (Nat × Arrival)) (M : Machine), (l.map (·.1)).Nodup → ∀ y ∈ l,
      (l.foldl (releaseOne c a) M).thread? ⟨c, y.1⟩ = (M.thread? ⟨c, y.1⟩).map (released a)
  | [], _, _, _, hy => nomatch hy
  | z :: l, M, hnd, y, hy => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · have hn : (⟨c, y.1⟩ : ThreadId) ∉ l.map (fun w => (⟨c, w.1⟩ : ThreadId)) := by
        intro hm
        obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
        exact hnd.1 (List.mem_map.mpr ⟨w, hw, congrArg ThreadId.thread e⟩)
      rw [thread?_foldl_releaseOne c a l _ hn]
      unfold releaseOne
      cases hth : M.thread? ⟨c, y.1⟩ with
      | none => simp [hth]
      | some th =>
        simp only [Option.map_some]
        exact Machine.thread?_setThread_same _ _ _ (by rw [hth]; rfl)
    · have hne : (⟨c, z.1⟩ : ThreadId) ≠ ⟨c, y.1⟩ := fun e =>
        hnd.1 (List.mem_map.mpr ⟨y, hy, (congrArg ThreadId.thread e).symm⟩)
      rw [thread?_foldl_releaseOne_mem c a l _ hnd.2 y hy,
        thread?_releaseOne_of_ne c a M z hne]

/-- **The state with a barrier completed**: the memories and the launch record are as
they were; every thread it did not complete for is as it was; and each thread it
completed for is released (`released_of`). -/
theorem release_spec (M : Machine) (c a : Nat) {ps : List (Nat × Arrival)}
    (hnd : (ps.map (·.1)).Nodup) :
    (release M c a ps).launch = M.launch ∧ (release M c a ps).global = M.global ∧
      (release M c a ps).const = M.const ∧ (release M c a ps).param = M.param ∧
      (∀ c', (release M c a ps).shared? c' = M.shared? c') ∧
      (∀ id', id' ∉ ps.map (fun y => (⟨c, y.1⟩ : ThreadId)) →
        (release M c a ps).thread? id' = M.thread? id') ∧
      ∀ y ∈ ps, (release M c a ps).thread? ⟨c, y.1⟩ = (M.thread? ⟨c, y.1⟩).map (released a) := by
  obtain ⟨g, k, p, sh⟩ := memories_foldl_releaseOne c a ps M
  exact ⟨launch_release M c a ps, g, k, p, sh,
    fun id' h => thread?_release_of_not_mem M c a ps h,
    fun y hy => thread?_foldl_releaseOne_mem c a ps M hnd y hy⟩

/-! ### A barrier with a count stays complete for the same threads -/

theorem mem_insertWarp {x z : Nat × Nat} : ∀ {l : List (Nat × Nat)},
    z ∈ insertWarp x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertWarp]
  | y :: ys => by
    unfold insertWarp
    split
    · simp
    · simp only [List.mem_cons, mem_insertWarp (l := ys)]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)

theorem mem_foldr_insertWarp {z : Nat × Nat} : ∀ {l : List (Nat × Nat)},
    z ∈ l.foldr insertWarp [] ↔ z ∈ l
  | [] => by simp
  | x :: l => by
    rw [List.foldr_cons, mem_insertWarp, mem_foldr_insertWarp (l := l), List.mem_cons]

theorem insertWarp_cons (x y : Nat × Nat) (ys : List (Nat × Nat)) :
    insertWarp x (y :: ys) = if x.1 ≤ y.1 then x :: y :: ys else y :: insertWarp x ys := rfl

/-- An entry that is not later than the first of `B` goes before `B`. -/
theorem insertWarp_append_of_le (x : Nat × Nat) (B : List (Nat × Nat))
    (h : ∀ z ∈ B, x.1 ≤ z.1) : ∀ A : List (Nat × Nat),
    insertWarp x (A ++ B) = insertWarp x A ++ B
  | [] => by
    cases B with
    | nil => rfl
    | cons z B' =>
      show insertWarp x (z :: B') = [x] ++ z :: B'
      rw [insertWarp_cons]
      simp only [h z List.mem_cons_self, ↓reduceIte]
      rfl
  | y :: A => by
    show insertWarp x (y :: (A ++ B)) = insertWarp x (y :: A) ++ B
    rw [insertWarp_cons, insertWarp_cons]
    by_cases hxy : x.1 ≤ y.1
    · simp only [hxy, ↓reduceIte]; rfl
    · simp only [hxy, ↓reduceIte]
      rw [insertWarp_append_of_le x B h A]; rfl

/-- An entry that is later than all of `A` goes behind `A`. -/
theorem insertWarp_append_of_gt (x : Nat × Nat) (B : List (Nat × Nat)) :
    ∀ A : List (Nat × Nat), (∀ y ∈ A, y.1 < x.1) → insertWarp x (A ++ B) = A ++ insertWarp x B
  | [], _ => rfl
  | y :: A, h => by
    show insertWarp x (y :: (A ++ B)) = y :: (A ++ insertWarp x B)
    have hy := h y List.mem_cons_self
    have hn : ¬ x.1 ≤ y.1 := by omega
    rw [insertWarp_cons]
    simp only [hn, ↓reduceIte]
    rw [insertWarp_append_of_gt x B A fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-- **Entries that are all later than the others come out behind them**, whatever the
order they are put in. -/
theorem foldr_insertWarp_split (p : Nat × Nat → Bool) : ∀ l : List (Nat × Nat),
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = false → x.1 < y.1) →
    l.foldr insertWarp [] =
      (l.filter p).foldr insertWarp [] ++ (l.filter fun z => !p z).foldr insertWarp []
  | [], _ => rfl
  | x :: l, h => by
    have ih := foldr_insertWarp_split p l fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.foldr_cons, ih]
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.filter_cons_of_neg (by simp [hx]), List.foldr_cons]
      refine insertWarp_append_of_le x _ (fun z hz => ?_) _
      have hz' := List.mem_filter.mp (mem_foldr_insertWarp.mp hz)
      exact Nat.le_of_lt (h x List.mem_cons_self z (List.mem_cons_of_mem _ hz'.1) hx
        (by simpa using hz'.2))
    · rw [List.filter_cons_of_neg hx, List.filter_cons_of_pos (by simp [hx]), List.foldr_cons]
      refine insertWarp_append_of_gt x _ _ fun y hy => ?_
      have hy' := List.mem_filter.mp (mem_foldr_insertWarp.mp hy)
      exact h y (List.mem_cons_of_mem _ hy'.1) x List.mem_cons_self hy'.2 (by simpa using hx)


variable {M M' : Machine} {c a : Nat}

theorem warp_of_mem_warpThreads {l : Launch} {w t : Nat} (h : t ∈ l.warpThreads w) :
    Launch.warp t = w := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-- The arrival of thread `t` of CTA `c` at barrier `a`, if it has one. What a barrier
with a thread count is waiting for depends on the threads through this alone. -/
def arrivalAt? (M : Machine) (c a t : Nat) : Option Arrival :=
  (M.thread? ⟨c, t⟩).bind fun th => th.arrivals.find? (·.barrier == a)

theorem isSome_arrivalAt? (M : Machine) (c a t : Nat) :
    ((M.thread? ⟨c, t⟩).any fun th => th.arrivals.any (·.barrier == a)) =
      (arrivalAt? M c a t).isSome := by
  unfold arrivalAt?
  cases M.thread? ⟨c, t⟩ with
  | none => rfl
  | some th =>
    simp only [Option.any_some, Option.bind_some]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.find?_isSome]

theorem map_arrivalAt? (M : Machine) (c a t : Nat) :
    ((M.thread? ⟨c, t⟩).bind fun th => (th.arrivals.find? (·.barrier == a)).map (t, ·)) =
      (arrivalAt? M c a t).map (t, ·) := by
  unfold arrivalAt?
  cases M.thread? ⟨c, t⟩ <;> rfl

/-- A warp whose threads have the same arrivals at the barrier has arrived in both states
or in neither. -/
theorem warpArrived_congr (hl : M'.launch = M.launch) {w : Nat}
    (h : ∀ t, Launch.warp t = w → arrivalAt? M' c a t = arrivalAt? M c a t) :
    warpArrived M' c a w = warpArrived M c a w := by
  unfold warpArrived
  rw [hl, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hh t ht
    have := hh t ht
    rw [isSome_arrivalAt?] at this ⊢
    rwa [h t (warp_of_mem_warpThreads ht)] at this
  · intro hh t ht
    have := hh t ht
    rw [isSome_arrivalAt?] at this ⊢
    rwa [h t (warp_of_mem_warpThreads ht)]

theorem foldl_max_congr {g g' : Nat → Nat} : ∀ (l : List Nat) (n : Nat),
    (∀ t ∈ l, g' t = g t) →
    l.foldl (fun n t => max n (g' t)) n = l.foldl (fun n t => max n (g t)) n
  | [], _, _ => rfl
  | t :: l, n, h => by
    rw [List.foldl_cons, List.foldl_cons, h t List.mem_cons_self]
    exact foldl_max_congr l _ fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- And it has the same place in the order of arrivals. -/
theorem warpStamp_congr (hl : M'.launch = M.launch) {w : Nat}
    (h : ∀ t, Launch.warp t = w → arrivalAt? M' c a t = arrivalAt? M c a t) :
    warpStamp M' c a w = warpStamp M c a w := by
  unfold warpStamp
  rw [hl]
  refine foldl_max_congr _ _ fun t ht => ?_
  show ((arrivalAt? M' c a t).map (·.stamp)).getD 0 = ((arrivalAt? M c a t).map (·.stamp)).getD 0
  rw [h t (warp_of_mem_warpThreads ht)]

theorem filter_filterMap_cons_drop {α : Type} (f : Nat → Option (Nat × α)) (q : Nat → Bool)
    (t : Nat) (ts : List Nat) (hf : ∀ y, f t = some y → y.1 = t) (hq : q t = false) :
    ((t :: ts).filterMap f).filter (fun z => q z.1) =
      (ts.filterMap f).filter (fun z => q z.1) := by
  cases h : f t with
  | none => rw [List.filterMap_cons_none h]
  | some y =>
    rw [List.filterMap_cons_some h, List.filter_cons_of_neg (by rw [hf y h, hq]; simp)]

/-- The arrivals of the threads whose arrivals at the barrier are the same are the same. -/
theorem filter_arrivals_congr (hl : M'.launch = M.launch) (q : Nat → Bool)
    (h : ∀ t, q t = true → arrivalAt? M' c a t = arrivalAt? M c a t) :
    (arrivals M' c a).filter (fun z => q z.1) = (arrivals M c a).filter (fun z => q z.1) := by
  have hfst : ∀ (N : Machine) (t : Nat) (y : Nat × Arrival),
      ((N.thread? ⟨c, t⟩).bind fun (th : Thread) =>
        (th.arrivals.find? fun x : Arrival => x.barrier == a).map (t, ·)) = some y →
      y.1 = t := by
    intro N t y hf
    obtain ⟨th, _, hth⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hth
    rfl
  unfold arrivals
  rw [hl]
  generalize List.range M.launch.block.count = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases hq : q t = true
    · have e : ((M'.thread? ⟨c, t⟩).bind fun (th : Thread) =>
            (th.arrivals.find? fun x : Arrival => x.barrier == a).map (t, ·)) =
          ((M.thread? ⟨c, t⟩).bind fun (th : Thread) =>
            (th.arrivals.find? fun x : Arrival => x.barrier == a).map (t, ·)) := by
        rw [map_arrivalAt? M', map_arrivalAt? M, h t hq]
      rw [List.filterMap_cons, List.filterMap_cons, e]
      split
      · exact ih
      · rw [List.filter_cons, List.filter_cons, ih]
    · have hq' : q t = false := by simpa using hq
      rw [filter_filterMap_cons_drop _ q t ts (hfst M' t) hq',
        filter_filterMap_cons_drop _ q t ts (hfst M t) hq', ih]

/-- A warp of the list of those that have arrived has arrived. -/
theorem warpArrived_of_mem_arrivedWarps {w : Nat} (h : w ∈ arrivedWarps M c a) :
    warpArrived M c a w = true := by
  unfold arrivedWarps at h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp (mem_foldr_insertWarp.mp hz)
  exact (List.mem_filter.mp hw0).2

/-- **A barrier with a thread count that is complete stays complete for the same threads.**
Let the barrier be complete in `M` (`counted M c a b = some ps`), and let `M'` be a state
of the same launch in which

* the threads of the warps that had arrived have the arrivals at the barrier they had
  (whatever else they did: gone on from `bar.arrive`, waited at another barrier, exited),
  and
* a warp that has arrived now and had not is later in the order of arrivals than every
  warp that had.

Then the barrier is complete in `M'`, for the same threads. What the threads of the other
warps did between the two states does not matter: they may have arrived, exited, or gone
on. The first condition holds across every step but the one that completes the barrier:
nothing else takes an arrival, and a thread does not arrive at a barrier it has an
arrival at. The second holds because an arrival takes its place after all that are there
(`Interp.arrived`). -/
theorem counted_stable {b : Nat} {ps : List (Nat × Arrival)} (hl : M'.launch = M.launch)
    (hsame : ∀ t, warpArrived M c a (Launch.warp t) = true →
      arrivalAt? M' c a t = arrivalAt? M c a t)
    (hlater : ∀ w w', warpArrived M c a w = true → warpArrived M c a w' = false →
      warpArrived M' c a w' = true → warpStamp M c a w < warpStamp M' c a w')
    (h : counted M c a b = some ps) : counted M' c a b = some ps := by
  have hold : ∀ w, warpArrived M c a w = true →
      warpArrived M' c a w = true ∧ warpStamp M' c a w = warpStamp M c a w := fun w hw =>
    ⟨(warpArrived_congr hl fun t ht => hsame t (ht ▸ hw)).trans hw,
     warpStamp_congr hl fun t ht => hsame t (ht ▸ hw)⟩
  -- the warps that have arrived now, split into those that had and the others
  have hfp : ((((warps M'.launch).filter (warpArrived M' c a)).map fun w =>
        (warpStamp M' c a w, w)).filter fun z => warpArrived M c a z.2) =
      ((warps M.launch).filter (warpArrived M c a)).map fun w => (warpStamp M c a w, w) := by
    rw [hl, List.filter_map, List.filter_filter]
    have e1 : (warps M.launch).filter (fun w =>
          ((fun z : Nat × Nat => warpArrived M c a z.2) ∘ fun w => (warpStamp M' c a w, w)) w &&
            warpArrived M' c a w) = (warps M.launch).filter (warpArrived M c a) := by
      refine List.filter_congr fun w _ => ?_
      show (warpArrived M c a w && warpArrived M' c a w) = warpArrived M c a w
      cases hw : warpArrived M c a w with
      | false => rfl
      | true => rw [(hold w hw).1]; rfl
    rw [e1]
    refine List.map_congr_left fun w hw => ?_
    rw [(hold w (List.mem_filter.mp hw).2).2]
  have hsplit := foldr_insertWarp_split (fun z => warpArrived M c a z.2)
    (((warps M'.launch).filter (warpArrived M' c a)).map fun w => (warpStamp M' c a w, w))
    (fun x hx y hy hpx hpy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy
      show warpStamp M' c a w < warpStamp M' c a w'
      rw [(hold w hpx).2]
      exact hlater w w' hpx hpy (List.mem_filter.mp hw').2)
  have hws : ∃ extra, arrivedWarps M' c a = arrivedWarps M c a ++ extra := by
    refine ⟨(List.foldr insertWarp [] (List.filter (fun z : Nat × Nat => !warpArrived M c a z.2)
      (((warps M'.launch).filter (warpArrived M' c a)).map fun w =>
        (warpStamp M' c a w, w)))).map (·.2), ?_⟩
    show (List.foldr insertWarp [] _).map (·.2) = _
    rw [hsplit, List.map_append, hfp]
    rfl
  obtain ⟨extra, hws⟩ := hws
  unfold counted at h ⊢
  simp only [] at h ⊢
  rw [hws]
  split at h
  · rename_i hb
    cases h
    have hk : b / warpSize ≤ (arrivedWarps M c a).length := Nat.div_le_of_le_mul hb
    have hb' : b ≤ warpSize * (arrivedWarps M c a ++ extra).length := by
      rw [List.length_append]
      exact Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    simp only [hb', ↓reduceIte]
    rw [List.take_append_of_le_length hk]
    refine congrArg some ?_
    refine filter_arrivals_congr hl
      (fun t => ((arrivedWarps M c a).take (b / warpSize)).contains (Launch.warp t))
      fun t ht => ?_
    exact hsame t (warpArrived_of_mem_arrivedWarps
      (List.mem_of_mem_take (i := b / warpSize) (List.contains_iff_mem.mp ht)))
  · cases h

end Step

end PTX
