module

public import PTXLean.Core.Logic.Barrier

/-!
# Logic: a complete barrier has a thread whose step completes it

A barrier of a CTA has no record of its own (`Step/Basic.lean`): it is the arrivals its
threads keep, and it completes with the step of a thread that is parked at it
(`Step.resume`). So a barrier that is complete while no thread is parked at it would stay
complete for ever, and a thread that came to it again would be refused. This file proves
that this does not happen: a complete barrier has a thread that is parked and can step,
and the step of that thread completes the barrier, or reports the undefined behaviour of
the barrier (an aligned barrier that a thread exited without coming to, or a reduction
among arrivals of other kinds).

**The condition on the instruction set** (`Step.Orderly`). The kernel lets a program
signal an arrival and go on to the next instruction, which would leave an arrival with
nobody at it. An instruction set is orderly if

* a step that records an arrival records one, and leaves the thread at its instruction in
  a later phase, at a form that waits (`Step.Arrives`);
* an arrival that does not wait for the other warps names a thread count;
* the forms that record arrivals (`arrives`) are not those that bring a thread to a
  `barrier.cluster` instruction (`Step.Stops`);
* the part of a thread in a group step records nothing.

**The invariant** (`Step.Sound`), of the machine. For every thread (`Step.Local`): it has
one arrival at a barrier at most; an arrival that waits is its latest, and the thread
is still at the instruction that made it (`Step.There`); an arrival that does not wait
names a count; a count is a multiple of the warp size and not 0; an arrival was made at a
form that waits and records arrivals; and a thread that stands at a `barrier.cluster`
instruction is in a later phase of a form that records none. Between the threads of a
CTA: the arrivals at one barrier name the same count; a thread that has gone on from an
arrival that does not wait, with the arrival kept, is of one of the warps the barrier
completes for next (`Sound.gone`); and every complete barrier has a thread whose step
completes it (`Sound.completer`).

Why the third holds: a thread goes on with its arrival kept only from a barrier that is
not complete (`Step.passes?`, `Step.passed`), and then fewer warps than the count asks
for have arrived, its own among them. A warp that arrives later is behind it in the
order, so when the barrier completes, it completes for that warp. So when a barrier is
complete again after a completion, no thread of the warps it is now complete for has
gone on.

**The theorems.**

* `Step.Sound.init`: the machine at the start of a launch is sound.
* `Step.Sound.step`: a step of an orderly instruction set keeps it.
* `Step.Sound.ready`: in a sound machine, a barrier that is complete has a thread that
  is parked and ready, with `completes?` or `passes?` naming the barrier and the threads
  it is complete for.
* `Step.step_of_completer`: the step of such a thread: one of the two failures of the
  barrier, or the state with the barrier completed.

No exit of a thread is excluded: an exit does not make a barrier with a count complete,
and at a barrier without a count every arrival waits, so a waiter is there.
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form}

/-! ## The order of the warps -/

section Order

variable {M M' : Machine} {c a : Nat}

/-- The warps that have arrived are the warps of the launch that have. -/
theorem mem_arrivedWarps {w : Nat} :
    w ∈ arrivedWarps M c a ↔ w ∈ warps M.launch ∧ warpArrived M c a w = true := by
  unfold arrivedWarps
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp (mem_foldr_insertWarp.mp hz)
    exact List.mem_filter.mp hw0
  · intro h
    exact List.mem_map.mpr ⟨(warpStamp M c a w, w),
      mem_foldr_insertWarp.mpr (List.mem_map.mpr ⟨w, List.mem_filter.mpr h, rfl⟩), rfl⟩

theorem perm_insertWarp (x : Nat × Nat) : ∀ l : List (Nat × Nat), (insertWarp x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    rw [insertWarp_cons]
    split
    · exact List.Perm.refl _
    · exact ((perm_insertWarp x ys).cons y).trans (List.Perm.swap x y ys)

theorem perm_foldr_insertWarp : ∀ l : List (Nat × Nat), (l.foldr insertWarp []).Perm l
  | [] => List.Perm.refl _
  | x :: l => (perm_insertWarp x _).trans ((perm_foldr_insertWarp l).cons x)

/-- A warp is in the order once. -/
theorem nodup_arrivedWarps (M : Machine) (c a : Nat) : (arrivedWarps M c a).Nodup := by
  unfold arrivedWarps
  have h1 : (((warps M.launch).filter (warpArrived M c a)).map fun w =>
      (warpStamp M c a w, w)).map (·.2) = (warps M.launch).filter (warpArrived M c a) := by
    rw [List.map_map]
    exact List.map_id _
  have hp := (perm_foldr_insertWarp (((warps M.launch).filter (warpArrived M c a)).map fun w =>
      (warpStamp M c a w, w))).map (·.2)
  rw [hp.nodup_iff, h1]
  unfold warps
  exact List.nodup_range.filter _

/-- The order depends on the threads through their arrivals at the barrier alone. -/
theorem arrivedWarps_congr (hl : M'.launch = M.launch)
    (h : ∀ t, arrivalAt? M' c a t = arrivalAt? M c a t) :
    arrivedWarps M' c a = arrivedWarps M c a := by
  have e1 : warpArrived M' c a = warpArrived M c a :=
    funext fun w => warpArrived_congr hl fun t _ => h t
  have e2 : (fun w => (warpStamp M' c a w, w)) = fun w => (warpStamp M c a w, w) :=
    funext fun w => by rw [warpStamp_congr hl fun t _ => h t]
  unfold arrivedWarps
  rw [hl, e1, e2]

theorem arrivals_congr (hl : M'.launch = M.launch)
    (h : ∀ t, arrivalAt? M' c a t = arrivalAt? M c a t) : arrivals M' c a = arrivals M c a := by
  have := filter_arrivals_congr (c := c) (a := a) hl (fun _ => true) (fun t _ => h t)
  have e : ∀ l : List (Nat × Arrival), l.filter (fun _ => true) = l := fun l =>
    List.filter_eq_self.mpr fun _ _ => rfl
  rwa [e, e] at this

theorem counted_congr (hl : M'.launch = M.launch)
    (h : ∀ t, arrivalAt? M' c a t = arrivalAt? M c a t) (b : Nat) :
    counted M' c a b = counted M c a b := by
  unfold counted
  rw [arrivedWarps_congr hl h, arrivals_congr hl h]

/-- **The warps that have arrived stay where they are in the order, and those that arrive
come behind them.** The conditions are those of `counted_stable`, the second for the
warps of the launch. -/
theorem arrivedWarps_grow (hl : M'.launch = M.launch)
    (hsame : ∀ t, warpArrived M c a (Launch.warp t) = true →
      arrivalAt? M' c a t = arrivalAt? M c a t)
    (hlater : ∀ w w', w ∈ warps M.launch → warpArrived M c a w = true →
      warpArrived M c a w' = false → warpArrived M' c a w' = true →
      warpStamp M c a w < warpStamp M' c a w') :
    ∃ extra, arrivedWarps M' c a = arrivedWarps M c a ++ extra ∧
      ∀ w ∈ extra, warpArrived M' c a w = true ∧ warpArrived M c a w = false := by
  have hold : ∀ w, warpArrived M c a w = true →
      warpArrived M' c a w = true ∧ warpStamp M' c a w = warpStamp M c a w := fun w hw =>
    ⟨(warpArrived_congr hl fun t ht => hsame t (ht ▸ hw)).trans hw,
     warpStamp_congr hl fun t ht => hsame t (ht ▸ hw)⟩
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
      exact hlater w w' (hl ▸ (List.mem_filter.mp hw).1) hpx hpy (List.mem_filter.mp hw').2)
  refine ⟨(List.foldr insertWarp [] (List.filter (fun z : Nat × Nat => !warpArrived M c a z.2)
      (((warps M'.launch).filter (warpArrived M' c a)).map fun w =>
        (warpStamp M' c a w, w)))).map (·.2), ?_, ?_⟩
  · show (List.foldr insertWarp [] _).map (·.2) = _
    rw [hsplit, List.map_append, hfp]
    rfl
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    have hz' := List.mem_filter.mp (mem_foldr_insertWarp.mp hz)
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hz'.1
    exact ⟨(List.mem_filter.mp hw0).2, by simpa using hz'.2⟩

/-- A barrier whose arrivals name the count `b` is complete as `counted` says. -/
theorem participants_counted {b : Nat} {y : Nat × Arrival} {ys : List (Nat × Arrival)}
    (harr : arrivals M c a = y :: ys) (hy : y.2.count = some b) :
    participants M c a = counted M c a b := by
  unfold participants
  rw [harr]
  simp only [hy]

/-- A barrier whose arrivals name no count is complete for all that have arrived. -/
theorem participants_uncounted {y : Nat × Arrival} {ys ps : List (Nat × Arrival)}
    (harr : arrivals M c a = y :: ys) (hy : y.2.count = none)
    (h : participants M c a = some ps) : ps = arrivals M c a := by
  unfold participants at h
  rw [harr] at h
  simp only [hy] at h
  split at h
  · cases h; exact harr.symm
  · cases h

theorem counted_some {b : Nat} {ps : List (Nat × Arrival)} (h : counted M c a b = some ps) :
    b ≤ warpSize * (arrivedWarps M c a).length ∧
      ∀ z, z ∈ ps ↔ z ∈ arrivals M c a ∧
        Launch.warp z.1 ∈ (arrivedWarps M c a).take (b / warpSize) := by
  unfold counted at h
  simp only [] at h
  split at h
  · next hb =>
    cases h
    refine ⟨hb, fun z => ?_⟩
    rw [List.mem_filter, List.contains_iff_mem]
  · cases h

theorem counted_none {b : Nat} (h : counted M c a b = none) :
    ¬ b ≤ warpSize * (arrivedWarps M c a).length := by
  unfold counted at h
  simp only [] at h
  split at h
  · cases h
  · assumption

end Order

/-! ## A thread at a barrier -/

/-- The instruction at a site: a function and a position. -/
def siteStmt? (m : LModule Form) (site : Nat × Nat) : Option (LStmt Form) :=
  (m.funcs[site.1]?.bind (·.body)).bind (·[site.2]?)

theorem stmt?_eq_siteStmt? (th : Thread) :
    th.stmt? m = th.top?.bind fun fr => siteStmt? m (fr.func, fr.pc) := rfl

/-- **The thread is still at the instruction that made its latest arrival, `x`**: in a
later phase of it. -/
def There (th : Thread) (x : Arrival) : Prop :=
  th.arrivals.head? = some x ∧
    ∃ fr, th.top? = some fr ∧ fr.phase ≠ 0 ∧ (fr.func, fr.pc) = x.site

theorem parkedAt_iff {a : Nat} {th : Thread} :
    parkedAt a th = true ↔ ∃ x, There th x ∧ x.barrier = a := by
  unfold parkedAt There
  cases hh : th.arrivals.head? with
  | none => simp
  | some x =>
    cases ht : th.top? with
    | none => simp
    | some fr =>
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        Option.some.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨x, ⟨rfl, fr, rfl, h2, h3⟩, h1⟩
      · rintro ⟨y, ⟨rfl, fr', e, h2, h3⟩, h1⟩
        cases e
        exact ⟨h1, h2, h3⟩

theorem There.mem {th : Thread} {x : Arrival} (h : There th x) : x ∈ th.arrivals :=
  List.mem_of_mem_head? (by rw [h.1]; rfl)

theorem There.unique {th : Thread} {x y : Arrival} (hx : There th x) (hy : There th y) :
    x = y := Option.some.inj (hx.1.symm.trans hy.1)

/-- Among arrivals at different barriers, the one at a barrier is found by it. -/
theorem find?_barrier_of_mem : ∀ {l : List Arrival} {x : Arrival},
    (l.map (·.barrier)).Nodup → x ∈ l → l.find? (·.barrier == x.barrier) = some x
  | [], _, _, h => nomatch h
  | y :: l, x, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : y.barrier ≠ x.barrier := fun e =>
        hnd.1 (e ▸ List.mem_map.mpr ⟨x, h, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find?_barrier_of_mem hnd.2 h

theorem mem_of_find?_barrier {l : List Arrival} {x : Arrival} {a : Nat}
    (h : l.find? (·.barrier == a) = some x) : x ∈ l ∧ x.barrier = a :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An arrival at another barrier is found in what is left when those at `a` are taken
away. -/
theorem find?_filter_barrier {a a' : Nat} (hne : a' ≠ a) : ∀ l : List Arrival,
    (l.filter (·.barrier != a)).find? (·.barrier == a') = l.find? (·.barrier == a')
  | [] => rfl
  | y :: l => by
    by_cases hy : y.barrier = a
    · rw [List.filter_cons_of_neg (by simp [hy]),
        List.find?_cons_of_neg (by simpa [hy] using Ne.symm hne)]
      exact find?_filter_barrier hne l
    · rw [List.filter_cons_of_pos (by simpa using hy)]
      by_cases hy' : y.barrier = a'
      · rw [List.find?_cons_of_pos (by simpa using hy'), List.find?_cons_of_pos (by simpa using hy')]
      · rw [List.find?_cons_of_neg (by simpa using hy'), List.find?_cons_of_neg (by simpa using hy')]
        exact find?_filter_barrier hne l

theorem find?_filter_barrier_self (a : Nat) (l : List Arrival) :
    (l.filter (·.barrier != a)).find? (·.barrier == a) = none := by
  rw [List.find?_eq_none]
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

/-! ### What a thread has to be for its step to complete a barrier -/

section Completer

variable {M : Machine} {id : ThreadId}

theorem completes?_intro {th : Thread} {a : Nat} {ps : List (Nat × Arrival)}
    (hth : M.thread? id = some th)
    (hw : (th.arrivals.find? (·.waits)).map (·.barrier) = some a)
    (hp : participants M id.cta a = some ps) (hin : ps.any (·.1 == id.thread) = true) :
    completes? M id = some (a, ps) := by
  unfold completes? waitsAt?
  rw [hth]
  simp only [Option.bind_some, hw, hp, hin, ↓reduceIte]

theorem completes?_elim {a : Nat} {ps : List (Nat × Arrival)}
    (h : completes? M id = some (a, ps)) :
    ∃ th, M.thread? id = some th ∧ (th.arrivals.find? (·.waits)).map (·.barrier) = some a ∧
      participants M id.cta a = some ps ∧ ps.any (·.1 == id.thread) = true := by
  obtain ⟨hw, hp⟩ := completes?_some h
  unfold waitsAt? at hw
  cases hth : M.thread? id with
  | none => rw [hth] at hw; cases hw
  | some th =>
    rw [hth] at hw
    simp only [Option.bind_some] at hw
    refine ⟨th, rfl, hw, hp, ?_⟩
    unfold completes? waitsAt? at h
    rw [hth] at h
    simp only [Option.bind_some] at h
    rw [hw] at h
    simp only [Option.bind_some, hp] at h
    split at h
    · assumption
    · cases h

theorem passes?_intro {th : Thread} {x : Arrival} {r : Option (List (Nat × Arrival))}
    (hth : M.thread? id = some th) (hnw : th.arrivals.any (·.waits) = false)
    (hx : There th x)
    (hw : warpArrived M id.cta x.barrier (Launch.warp id.thread) = true)
    (hp : participants M id.cta x.barrier = r) :
    passes? M id = some (x.barrier, r) := by
  have hpk : parkedAt x.barrier th = true := parkedAt_iff.mpr ⟨x, hx, rfl⟩
  unfold warpArrived at hw
  unfold passes? meets?
  rw [hth]
  simp only [Option.bind_some, hnw, Bool.false_eq_true, ↓reduceIte, hx.1, hpk, hw, Bool.and_self,
    Option.map_some, hp]

theorem passes?_elim {a : Nat} {r : Option (List (Nat × Arrival))}
    (h : passes? M id = some (a, r)) :
    ∃ th x, M.thread? id = some th ∧ th.arrivals.any (·.waits) = false ∧ There th x ∧
      x.barrier = a ∧ warpArrived M id.cta a (Launch.warp id.thread) = true ∧
      participants M id.cta a = r := by
  unfold passes? at h
  cases hm : meets? M id with
  | none => rw [hm] at h; cases h
  | some b =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold meets? at hm
    cases hth : M.thread? id with
    | none => rw [hth] at hm; cases hm
    | some th =>
      rw [hth] at hm
      simp only [Option.bind_some] at hm
      split at hm
      · cases hm
      · next hnw =>
        cases hh : th.arrivals.head? with
        | none => rw [hh] at hm; cases hm
        | some x =>
          rw [hh] at hm
          simp only [Option.bind_some] at hm
          split at hm
          · next hc =>
            cases hm
            rw [Bool.and_eq_true] at hc
            obtain ⟨y, hy, hyb⟩ := parkedAt_iff.mp hc.1
            have e : y = x := Option.some.inj (hy.1.symm.trans hh)
            subst e
            exact ⟨th, y, rfl, by simpa using hnw, hy, rfl, hc.2, rfl⟩
          · cases hm

end Completer

/-! ## The condition on the instruction set -/

/-- **A step that records an arrival**, of thread `id` from `th` to `th'` in the machine
`M`: one arrival, the latest; the thread is at the same instruction in a later phase, and
the form there waits and is one that records arrivals; an arrival that does not wait
names a count; a count is a multiple of the warp size and not 0; the thread had no
arrival at the barrier; and the arrivals of the threads of the CTA at the barrier name
the same count and are earlier in the order (`Interp.arrived`, which looks at the threads
of the launch). -/
def Arrives (sem : Semantics Form) (arrives : Form → Bool) (m : LModule Form) (M : Machine)
    (id : ThreadId) (th th' : Thread) : Prop :=
  ∃ (x : Arrival) (fr fr' : Frame) (st : LStmt Form),
    th'.arrivals = x :: th.arrivals ∧ th'.cluster.stop = th.cluster.stop ∧
    th.top? = some fr ∧ th'.top? = some fr' ∧ fr'.func = fr.func ∧ fr'.pc = fr.pc ∧
    fr'.phase ≠ 0 ∧ x.site = (fr.func, fr.pc) ∧
    th.stmt? m = some st ∧ sem.waits st.form = true ∧ arrives st.form = true ∧
    (x.waits = false → x.count.isSome = true) ∧
    (∀ b, x.count = some b → b ≠ 0 ∧ b % warpSize = 0) ∧
    (∀ y ∈ th.arrivals, y.barrier ≠ x.barrier) ∧
    (∀ k thk y, k < M.launch.block.count → M.thread? ⟨id.cta, k⟩ = some thk →
      thk.arrivals.find? (·.barrier == x.barrier) = some y →
      y.count = x.count ∧ y.stamp < x.stamp)

/-- **A step that brings the thread to a `barrier.cluster` instruction**, or any step
after which it is in a later phase of a form that records no arrivals: the arrivals are
as they were. -/
def Stops (arrives : Form → Bool) (m : LModule Form) (th th' : Thread) : Prop :=
  th'.arrivals = th.arrivals ∧
    ∃ fr st, th'.top? = some fr ∧ fr.phase ≠ 0 ∧ th'.stmt? m = some st ∧ arrives st.form = false

/-- A step that leaves the arrivals of the thread and the `barrier.cluster` instruction it
stands at as they were. -/
def Quiet (th th' : Thread) : Prop :=
  th'.arrivals = th.arrivals ∧ th'.cluster.stop = th.cluster.stop

/-- **An orderly instruction set**, with the forms that record arrivals at the barriers
of a CTA (`arrives`): a step of a thread is quiet, or records one arrival and parks the
thread at a form that waits and records arrivals, or leaves the thread in a later phase
of a form that records none; and the part of a thread in a group step is quiet. -/
structure Orderly (sem : Semantics Form) (m : LModule Form) (arrives : Form → Bool) : Prop where
  thread : ∀ {id : ThreadId} {s s' : Exec} {th : Thread}, thread sem m id s = .ok s' →
    s.machine.thread? id = some th →
    ∃ th', s'.machine.thread? id = some th' ∧
      (Quiet th th' ∨ Arrives sem arrives m s.machine id th th' ∨ Stops arrives m th th')
  accept : ∀ {f : Form} {c : Collective}, sem.collective f = some c →
    ∀ {lane : Nat} {d : List Nat} {table : Nat → Option (List Nat)} {id : ThreadId}
      {s s' : Exec} {th : Thread},
      Step.thread (acting (c.accept lane d table)) m id s = .ok s' →
      s.machine.thread? id = some th →
      ∃ th', s'.machine.thread? id = some th' ∧ Quiet th th'

/-! ## The invariant -/

/-- **What is true of each thread.** -/
structure Local (sem : Semantics Form) (arrives : Form → Bool) (m : LModule Form)
    (th : Thread) : Prop where
  /-- One arrival at a barrier at most. -/
  nodup : (th.arrivals.map (·.barrier)).Nodup
  /-- A thread that waits is still at its instruction, and that arrival is its latest. -/
  waits : ∀ x ∈ th.arrivals, x.waits = true → There th x
  /-- An arrival that does not wait names a count. -/
  count : ∀ x ∈ th.arrivals, x.waits = false → x.count.isSome = true
  /-- A count is a multiple of the warp size, and not 0. -/
  valid : ∀ x ∈ th.arrivals, ∀ b, x.count = some b → b ≠ 0 ∧ b % warpSize = 0
  /-- An arrival was made at a form that waits and records arrivals. -/
  site  : ∀ x ∈ th.arrivals, ∃ st, siteStmt? m x.site = some st ∧
    sem.waits st.form = true ∧ arrives st.form = true
  /-- A thread that stands at a `barrier.cluster` instruction is in a later phase of a
  form that records no arrivals. -/
  stop  : th.cluster.stop.isSome = true →
    ∃ fr st, th.top? = some fr ∧ fr.phase ≠ 0 ∧ th.stmt? m = some st ∧ arrives st.form = false

namespace Local

variable {arrives : Form → Bool} {th : Thread}

theorem find? (L : Local sem arrives m th) {x : Arrival} (hx : x ∈ th.arrivals) :
    th.arrivals.find? (·.barrier == x.barrier) = some x :=
  find?_barrier_of_mem L.nodup hx

/-- Two arrivals of a thread at one barrier are one. -/
theorem eq_of_barrier (L : Local sem arrives m th) {x y : Arrival} (hx : x ∈ th.arrivals)
    (hy : y ∈ th.arrivals) (e : x.barrier = y.barrier) : x = y :=
  Option.some.inj ((L.find? hx).symm.trans (e ▸ L.find? hy))

/-- A thread that is still at the instruction of its latest arrival does not stand at a
`barrier.cluster` instruction. -/
theorem stop_of_there (L : Local sem arrives m th) {x : Arrival} (hx : There th x) :
    th.cluster.stop.isSome = false := by
  cases hs : th.cluster.stop.isSome with
  | false => rfl
  | true =>
    obtain ⟨fr, st, htop, _, hst, hno⟩ := L.stop hs
    obtain ⟨st', hst', _, hyes⟩ := L.site x hx.mem
    obtain ⟨_, fr', htop', _, hsite⟩ := hx
    rw [stmt?_eq_siteStmt?, htop'] at hst
    simp only [Option.bind_some] at hst
    rw [hsite, hst'] at hst
    cases hst
    rw [hyes] at hno
    cases hno

/-- A thread in the first phase of its instruction, or at none, is at no arrival, waits
nowhere, and stands at no `barrier.cluster` instruction. -/
theorem of_phase (L : Local sem arrives m th) (hph : ∀ fr, th.top? = some fr → fr.phase = 0) :
    (∀ x, ¬ There th x) ∧ (∀ x ∈ th.arrivals, x.waits = false) ∧
      th.cluster.stop.isSome = false := by
  have h1 : ∀ x, ¬ There th x := fun x ⟨_, fr, htop, hne, _⟩ => hne (hph fr htop)
  refine ⟨h1, fun x hx => ?_, ?_⟩
  · cases hw : x.waits with
    | false => rfl
    | true => exact absurd (L.waits x hx hw) (h1 x)
  · cases hs : th.cluster.stop.isSome with
    | false => rfl
    | true =>
      obtain ⟨fr, _, htop, hne, _⟩ := L.stop hs
      exact absurd (hph fr htop) hne

/-- The arrival a thread waits by is the one that is found first. -/
theorem find?_waits (L : Local sem arrives m th) {x : Arrival} (hx : x ∈ th.arrivals)
    (hw : x.waits = true) : th.arrivals.find? (·.waits) = some x := by
  have hh := (L.waits x hx hw).1
  cases hl : th.arrivals with
  | nil => rw [hl] at hx; cases hx
  | cons y l =>
    rw [hl] at hh
    cases hh
    simp [hw]

/-- A thread that does not wait by its latest arrival waits nowhere. -/
theorem any_waits (L : Local sem arrives m th) {x : Arrival} (hx : There th x)
    (hw : x.waits = false) : th.arrivals.any (·.waits) = false := by
  rw [List.any_eq_false]
  intro y hy hyw
  have := (L.waits y hy hyw).unique hx
  rw [this, hw] at hyw
  cases hyw

end Local

/-- A thread that is still at the instruction of an arrival is parked. -/
theorem parked_of_there {arrives : Form → Bool} {M : Machine} {id : ThreadId} {th : Thread}
    {x : Arrival} (L : Local sem arrives m th) (hth : M.thread? id = some th)
    (hx : There th x) : parked sem m M id = true := by
  obtain ⟨st, hst, hw, _⟩ := L.site x hx.mem
  obtain ⟨_, fr, htop, hne, hsite⟩ := hx
  unfold parked phase stmt?
  rw [hth]
  simp only [Option.bind_some, htop, Option.map_some, Option.getD_some, stmt?_eq_siteStmt?,
    hsite, hst, Option.any_some, hw, Bool.and_true, bne_iff_ne, ne_eq]
  exact hne

/-! ### Warps and their threads -/

theorem warp_mem_warps {l : Launch} {t : Nat} (h : t < l.block.count) : Launch.warp t ∈ warps l := by
  unfold warps Launch.warp warpSize
  rw [List.mem_range]
  omega

theorem mem_warpThreads_self {l : Launch} {t : Nat} (h : t < l.block.count) :
    t ∈ l.warpThreads (Launch.warp t) := by
  unfold Launch.warpThreads
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h, by simp⟩

/-- A warp of the launch has a thread. -/
theorem first_mem_warpThreads {l : Launch} {w : Nat} (h : w ∈ warps l) :
    w * warpSize ∈ l.warpThreads w := by
  unfold warps warpSize at h
  rw [List.mem_range] at h
  unfold Launch.warpThreads
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by unfold warpSize; omega), ?_⟩
  unfold Launch.warp warpSize
  simp

theorem lt_of_mem_warpThreads {l : Launch} {w t : Nat} (h : t ∈ l.warpThreads w) :
    t < l.block.count := List.mem_range.mp (List.mem_filter.mp h).1

section Arrived

variable {M : Machine} {c a : Nat}

theorem arrivalAt?_of_warpArrived {w t : Nat} (h : warpArrived M c a w = true)
    (ht : t ∈ M.launch.warpThreads w) : (arrivalAt? M c a t).isSome = true := by
  unfold warpArrived at h
  rw [List.all_eq_true] at h
  have := h t ht
  rwa [isSome_arrivalAt?] at this

theorem warpArrived_of {w : Nat}
    (h : ∀ t ∈ M.launch.warpThreads w, (arrivalAt? M c a t).isSome = true) :
    warpArrived M c a w = true := by
  unfold warpArrived
  rw [List.all_eq_true]
  intro t ht
  rw [isSome_arrivalAt?]
  exact h t ht

theorem arrivalAt?_eq {t : Nat} {th : Thread} (hth : M.thread? ⟨c, t⟩ = some th) :
    arrivalAt? M c a t = th.arrivals.find? (·.barrier == a) := by
  unfold arrivalAt?
  rw [hth]
  rfl

theorem of_mem_arrivals {y : Nat × Arrival} (h : y ∈ arrivals M c a) :
    ∃ th, M.thread? ⟨c, y.1⟩ = some th ∧ y.2 ∈ th.arrivals ∧ y.2.barrier = a := by
  obtain ⟨_, th, hth, hf⟩ := mem_arrivals.mp h
  exact ⟨th, hth, (mem_of_find?_barrier hf).1, (mem_of_find?_barrier hf).2⟩

/-- A barrier that is complete has an arrival, and is complete as its arrivals say: for
all of them, or as `counted` says. -/
theorem participants_cases {ps : List (Nat × Arrival)} (h : participants M c a = some ps) :
    ∃ y ys, arrivals M c a = y :: ys ∧
      ((y.2.count = none ∧ ps = y :: ys) ∨
        ∃ b, y.2.count = some b ∧ counted M c a b = some ps) := by
  cases harr : arrivals M c a with
  | nil => unfold participants at h; rw [harr] at h; cases h
  | cons y ys =>
    refine ⟨y, ys, rfl, ?_⟩
    cases hc : y.2.count with
    | none => exact .inl ⟨rfl, (participants_uncounted harr hc h).trans harr⟩
    | some b => exact .inr ⟨b, rfl, (participants_counted harr hc).symm.trans h⟩

theorem mem_take_append {l e : List Nat} {n w : Nat} (h : w ∈ l.take n) : w ∈ (l ++ e).take n := by
  rw [List.take_append]
  exact List.mem_append_left _ h

end Arrived

/-! ## The invariant of the machine -/

/-- **What is true of the threads of a machine**, apart from the completion of its
barriers. -/
structure Tidy (sem : Semantics Form) (arrives : Form → Bool) (m : LModule Form)
    (M : Machine) : Prop where
  /-- A thread of the machine is a thread of the launch. -/
  bound : ∀ c t th, M.thread? ⟨c, t⟩ = some th → t < M.launch.block.count
  loc   : ∀ id th, M.thread? id = some th → Local sem arrives m th
  /-- The arrivals at one barrier of a CTA name the same count. -/
  agree : ∀ c t t' th th' x x', M.thread? ⟨c, t⟩ = some th → M.thread? ⟨c, t'⟩ = some th' →
    x ∈ th.arrivals → x' ∈ th'.arrivals → x.barrier = x'.barrier → x.count = x'.count
  /-- A thread that has gone on from an arrival that does not wait, with the arrival
  kept, is of one of the warps the barrier completes for next. -/
  gone  : ∀ c t th x b, M.thread? ⟨c, t⟩ = some th → x ∈ th.arrivals → x.waits = false →
    x.count = some b →
    There th x ∨ Launch.warp t ∈ (arrivedWarps M c x.barrier).take (b / warpSize)

/-- **The invariant**: the machine is tidy, and every barrier that is complete has a
thread whose step completes it, for the threads it is complete for. -/
structure Sound (sem : Semantics Form) (arrives : Form → Bool) (m : LModule Form)
    (M : Machine) : Prop extends Tidy sem arrives m M where
  completer : ∀ c a ps, participants M c a = some ps →
    ∃ t, completes? M ⟨c, t⟩ = some (a, ps) ∨ passes? M ⟨c, t⟩ = some (a, some ps)

namespace Tidy

variable {arrives : Form → Bool} {M : Machine}

theorem holder (T : Tidy sem arrives m M) {c t : Nat} {th : Thread} {x : Arrival}
    (hth : M.thread? ⟨c, t⟩ = some th) (hx : x ∈ th.arrivals) :
    (t, x) ∈ arrivals M c x.barrier :=
  mem_arrivals.mpr ⟨T.bound c t th hth, th, hth, (T.loc _ th hth).find? hx⟩

/-- **A barrier without a count that is complete**: the thread of its first arrival
waits there, and its step completes the barrier. -/
theorem completer_uncounted (T : Tidy sem arrives m M) {c a : Nat}
    {ps ys : List (Nat × Arrival)} {y : Nat × Arrival} (h : participants M c a = some ps)
    (harr : arrivals M c a = y :: ys) (hy : y.2.count = none) :
    completes? M ⟨c, y.1⟩ = some (a, ps) := by
  have hmem : y ∈ arrivals M c a := by rw [harr]; exact List.mem_cons_self
  obtain ⟨th, hth, hx, hb⟩ := of_mem_arrivals hmem
  have L := T.loc _ th hth
  have hw : y.2.waits = true := by
    cases hw : y.2.waits with
    | true => rfl
    | false =>
      have := L.count _ hx hw
      rw [hy] at this
      cases this
  refine completes?_intro hth ?_ h ?_
  · rw [L.find?_waits hx hw]
    simp [hb]
  · rw [participants_uncounted harr hy h]
    exact List.any_eq_true.mpr ⟨y, hmem, by simp⟩

/-- The count the arrivals at a barrier name, from one of them: the barrier is complete
as `counted` says. -/
theorem participants_eq_counted (T : Tidy sem arrives m M) {c t b : Nat} {th : Thread}
    {x : Arrival} (hth : M.thread? ⟨c, t⟩ = some th) (hx : x ∈ th.arrivals)
    (hb : x.count = some b) : participants M c x.barrier = counted M c x.barrier b := by
  have hmem := T.holder hth hx
  cases harr : arrivals M c x.barrier with
  | nil => rw [harr] at hmem; cases hmem
  | cons y ys =>
    have hy : y ∈ arrivals M c x.barrier := by rw [harr]; exact List.mem_cons_self
    obtain ⟨thy, hthy, hyx, hyb⟩ := of_mem_arrivals hy
    exact participants_counted harr ((T.agree c y.1 t thy th y.2 x hthy hth hyx hx hyb).trans hb)

/-- A thread whose warp has arrived at a barrier that is not complete is of the warps the
barrier completes for next: fewer have arrived than the count asks for. -/
theorem mem_take_of_incomplete (T : Tidy sem arrives m M) {c t b : Nat} {th : Thread}
    {x : Arrival} (hth : M.thread? ⟨c, t⟩ = some th) (hx : x ∈ th.arrivals)
    (hb : x.count = some b) (hp : participants M c x.barrier = none)
    (hw : warpArrived M c x.barrier (Launch.warp t) = true) :
    Launch.warp t ∈ (arrivedWarps M c x.barrier).take (b / warpSize) := by
  rw [T.participants_eq_counted hth hx hb] at hp
  have hlen := counted_none hp
  have hv := ((T.loc _ th hth).valid x hx b hb).2
  have hmem : Launch.warp t ∈ arrivedWarps M c x.barrier :=
    mem_arrivedWarps.mpr ⟨warp_mem_warps (T.bound c t th hth), hw⟩
  rw [List.take_of_length_le]
  · exact hmem
  · unfold warpSize at hlen hv ⊢
    omega

end Tidy

/-! ## Steps that keep the arrivals -/

/-- **A change of one thread that keeps its arrivals keeps the invariant**, if the thread
is still at the instruction of its latest arrival where it was, or has gone on from an
arrival that does not wait at a barrier that is not complete, its warp having arrived
(`Step.advanced`); and if it stands at a `barrier.cluster` instruction afterwards, then
in a later phase of a form that records no arrivals. A thread that exits is such a
change. -/
theorem Sound.same {arrives : Form → Bool} {M M' : Machine} (S : Sound sem arrives m M)
    (hl : M'.launch = M.launch) {id : ThreadId} {th th' : Thread}
    (hth : M.thread? id = some th) (hth' : M'.thread? id = some th')
    (hne : ∀ id', id' ≠ id → M'.thread? id' = M.thread? id')
    (harr : th'.arrivals = th.arrivals)
    (hthere : ∀ z, There th z → There th' z ∨
      (z.waits = false ∧ participants M id.cta z.barrier = none ∧
        warpArrived M id.cta z.barrier (Launch.warp id.thread) = true))
    (hstop : th'.cluster.stop.isSome = true →
      ∃ fr st, th'.top? = some fr ∧ fr.phase ≠ 0 ∧ th'.stmt? m = some st ∧
        arrives st.form = false) :
    Sound sem arrives m M' := by
  have hback : ∀ id0 th0', M'.thread? id0 = some th0' →
      ∃ th0, M.thread? id0 = some th0 ∧ th0'.arrivals = th0.arrivals ∧
        (id0 ≠ id → th0' = th0) ∧ (id0 = id → th0 = th ∧ th0' = th') := by
    intro id0 th0' h0
    by_cases e : id0 = id
    · subst e
      rw [hth'] at h0
      cases h0
      exact ⟨th, hth, harr, fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩⟩
    · rw [hne id0 e] at h0
      exact ⟨th0', h0, rfl, fun _ => rfl, fun h => absurd h e⟩
  have hAt : ∀ c a t, arrivalAt? M' c a t = arrivalAt? M c a t := by
    intro c a t
    unfold arrivalAt?
    by_cases e : (⟨c, t⟩ : ThreadId) = id
    · rw [e, hth, hth']
      simp only [Option.bind_some, harr]
    · rw [hne _ e]
  have hW : ∀ c a, arrivedWarps M' c a = arrivedWarps M c a := fun c a =>
    arrivedWarps_congr hl (hAt c a)
  have T' : Tidy sem arrives m M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c t th0' h0
      obtain ⟨th0, h0M, _⟩ := hback _ _ h0
      rw [hl]
      exact S.bound c t th0 h0M
    · intro id0 th0' h0
      obtain ⟨th0, h0M, ha, hn, he⟩ := hback _ _ h0
      by_cases e : id0 = id
      · obtain ⟨rfl, rfl⟩ := he e
        have L := S.loc _ _ h0M
        refine ⟨harr ▸ L.nodup, fun x hx hw => ?_, fun x hx => L.count x (harr ▸ hx),
          fun x hx => L.valid x (harr ▸ hx), fun x hx => L.site x (harr ▸ hx), hstop⟩
        rcases hthere x (L.waits x (harr ▸ hx) hw) with h | ⟨h, _⟩
        · exact h
        · rw [hw] at h; cases h
      · rw [hn e]
        exact S.loc _ _ h0M
    · intro c t t' th0' th1' x x' h0 h1 hx hx' e
      obtain ⟨th0, h0M, ha0, _⟩ := hback _ _ h0
      obtain ⟨th1, h1M, ha1, _⟩ := hback _ _ h1
      exact S.agree c t t' th0 th1 x x' h0M h1M (ha0 ▸ hx) (ha1 ▸ hx') e
    · intro c t th0' x b h0 hx hw hb
      obtain ⟨th0, h0M, ha0, hn, he⟩ := hback _ _ h0
      rw [hW]
      rcases S.gone c t th0 x b h0M (ha0 ▸ hx) hw hb with hT | hT
      · by_cases e : (⟨c, t⟩ : ThreadId) = id
        · subst e
          obtain ⟨rfl, rfl⟩ := he rfl
          rcases hthere x hT with h | ⟨_, hpn, hwa⟩
          · exact .inl h
          · exact .inr (S.toTidy.mem_take_of_incomplete h0M (ha0 ▸ hx) hb hpn hwa)
        · rw [hn e]
          exact .inl hT
      · exact .inr hT
  refine ⟨T', ?_⟩
  intro c a ps hp
  obtain ⟨y, ys, harr', hcase⟩ := participants_cases hp
  rcases hcase with ⟨hnone, _⟩ | ⟨b, hb, hcnt⟩
  · exact ⟨y.1, .inl (T'.completer_uncounted hp harr' hnone)⟩
  · have harrM : arrivals M c a = y :: ys := (arrivals_congr hl (hAt c a)).symm.trans harr'
    have hpM : participants M c a = some ps := by
      rw [participants_counted harrM hb, ← counted_congr hl (hAt c a)]
      exact hcnt
    obtain ⟨t, ht⟩ := S.completer c a ps hpM
    refine ⟨t, ?_⟩
    rcases ht with ht | ht
    · obtain ⟨th0, h0M, hw0, _, hin⟩ := completes?_elim ht
      left
      by_cases e : (⟨c, t⟩ : ThreadId) = id
      · subst e
        rw [hth] at h0M
        cases h0M
        exact completes?_intro hth' (by rw [harr]; exact hw0) hp hin
      · exact completes?_intro (by rw [hne _ e]; exact h0M) hw0 hp hin
    · obtain ⟨th0, x, h0M, hnw, hx, hxa, hwa, _⟩ := passes?_elim ht
      right
      subst hxa
      have hwa' : warpArrived M' c x.barrier (Launch.warp t) = true := by
        rw [warpArrived_congr hl fun t _ => hAt c x.barrier t]
        exact hwa
      by_cases e : (⟨c, t⟩ : ThreadId) = id
      · subst e
        rw [hth] at h0M
        cases h0M
        rcases hthere x hx with h | ⟨_, hpn, _⟩
        · exact passes?_intro hth' (by rw [harr]; exact hnw) h hwa' hp
        · rw [hpM] at hpn
          cases hpn
      · exact passes?_intro (by rw [hne _ e]; exact h0M) hnw hx hwa' hp

/-! ## A step that records an arrival -/

theorem foldl_max_lt {g : Nat → Nat} {S : Nat} : ∀ (l : List Nat) (n : Nat), n < S →
    (∀ t ∈ l, g t < S) → l.foldl (fun n t => max n (g t)) n < S
  | [], _, hn, _ => hn
  | t :: l, n, hn, h => by
    rw [List.foldl_cons]
    refine foldl_max_lt l _ ?_ fun u hu => h u (List.mem_cons_of_mem _ hu)
    have := h t List.mem_cons_self
    omega

theorem le_foldl_max {g : Nat → Nat} : ∀ (l : List Nat) (n : Nat),
    n ≤ l.foldl (fun n t => max n (g t)) n ∧ ∀ t ∈ l, g t ≤ l.foldl (fun n t => max n (g t)) n
  | [], n => ⟨Nat.le_refl n, fun _ h => nomatch h⟩
  | u :: l, n => by
    obtain ⟨h1, h2⟩ := le_foldl_max (g := g) l (max n (g u))
    rw [List.foldl_cons]
    refine ⟨by omega, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · exact h2 t ht

section Stamps

variable {M : Machine} {c a : Nat}

theorem warpStamp_lt {w S : Nat} (hS : 0 < S)
    (h : ∀ t ∈ M.launch.warpThreads w, ∀ y, arrivalAt? M c a t = some y → y.stamp < S) :
    warpStamp M c a w < S := by
  unfold warpStamp
  refine foldl_max_lt _ _ hS fun t ht => ?_
  show ((arrivalAt? M c a t).map (·.stamp)).getD 0 < S
  cases hy : arrivalAt? M c a t with
  | none => exact hS
  | some y => exact h t ht y hy

theorem le_warpStamp {w t : Nat} {y : Arrival} (ht : t ∈ M.launch.warpThreads w)
    (hy : arrivalAt? M c a t = some y) : y.stamp ≤ warpStamp M c a w := by
  have := (le_foldl_max (g := fun t => ((arrivalAt? M c a t).map (·.stamp)).getD 0)
    (M.launch.warpThreads w) 0).2 t ht
  rw [hy] at this
  exact this

theorem arrivalAt?_some {t : Nat} {y : Arrival} (h : arrivalAt? M c a t = some y) :
    ∃ th, M.thread? ⟨c, t⟩ = some th ∧ th.arrivals.find? (·.barrier == a) = some y := by
  unfold arrivalAt? at h
  cases hth : M.thread? ⟨c, t⟩ with
  | none => rw [hth] at h; cases h
  | some th => rw [hth] at h; exact ⟨th, rfl, h⟩

end Stamps

theorem length_le_one_of_all_eq {w : Nat} : ∀ {l : List Nat}, l.Nodup → (∀ z ∈ l, z = w) →
    l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | u :: v :: l, hnd, h => by
    have hu := h u List.mem_cons_self
    have hv := h v (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.nodup_cons] at hnd
    exact absurd (hu.trans hv.symm ▸ List.mem_cons_self) hnd.1

/-- The step of a thread whose own state another thread's step left alone still completes
its barrier, where the barrier is complete for the same threads. -/
theorem completer_persist {M M' : Machine} {c t a : Nat} {ps : List (Nat × Arrival)}
    (hth : M'.thread? ⟨c, t⟩ = M.thread? ⟨c, t⟩)
    (hw : warpArrived M c a (Launch.warp t) = true → warpArrived M' c a (Launch.warp t) = true)
    (hp : participants M' c a = some ps)
    (h : completes? M ⟨c, t⟩ = some (a, ps) ∨ passes? M ⟨c, t⟩ = some (a, some ps)) :
    completes? M' ⟨c, t⟩ = some (a, ps) ∨ passes? M' ⟨c, t⟩ = some (a, some ps) := by
  rcases h with h | h
  · obtain ⟨th0, h0M, hw0, _, hin⟩ := completes?_elim h
    exact .inl (completes?_intro (by rw [hth]; exact h0M) hw0 hp hin)
  · obtain ⟨th0, x, h0M, hnw, hx, hxa, hwa, _⟩ := passes?_elim h
    subst hxa
    exact .inr (passes?_intro (by rw [hth]; exact h0M) hnw hx (hw hwa) hp)

/-- **A step that records an arrival keeps the invariant.** The thread was in the first
phase of its instruction. If the arrival makes the barrier complete, the thread that
arrived is parked there and its step completes the barrier: its warp is the one that
made up the count. If the barrier was complete, it is complete for the same threads, and
the thread whose step completes it is where it was. -/
theorem Sound.arrive {arrives : Form → Bool} {M M' : Machine} (S : Sound sem arrives m M)
    (hl : M'.launch = M.launch) {id : ThreadId} {th th' : Thread}
    (hth : M.thread? id = some th) (hth' : M'.thread? id = some th')
    (hne : ∀ id', id' ≠ id → M'.thread? id' = M.thread? id')
    (hph : ∀ fr, th.top? = some fr → fr.phase = 0)
    (hA : Arrives sem arrives m M id th th') : Sound sem arrives m M' := by
  obtain ⟨c, t0⟩ := id
  obtain ⟨x, fr, fr', st, harr, hstop, htop, htop', hfunc, hpc, hphase, hsite, hst, hwaits,
    harrives, hcnt, hvalid, hfresh, hothers⟩ := hA
  have L := S.loc _ _ hth
  obtain ⟨hnoThere, hnoWait, hnoStop⟩ := L.of_phase hph
  have hxT : There th' x := ⟨by rw [harr]; rfl, fr', htop', hphase, by rw [hfunc, hpc, hsite]⟩
  have hlt : t0 < M.launch.block.count := S.bound c t0 th hth
  have hlt' : t0 < M'.launch.block.count := hl ▸ hlt
  -- the arrivals of the threads, after and before
  have hAt : ∀ c0 a0 t, (c0 ≠ c ∨ a0 ≠ x.barrier ∨ t ≠ t0) →
      arrivalAt? M' c0 a0 t = arrivalAt? M c0 a0 t := by
    intro c0 a0 t h
    by_cases e : (⟨c0, t⟩ : ThreadId) = ⟨c, t0⟩
    · obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
      have hb : x.barrier ≠ a0 := by
        rcases h with h | h | h
        · exact absurd rfl h
        · exact fun e => h e.symm
        · exact absurd rfl h
      rw [arrivalAt?_eq hth', arrivalAt?_eq hth, harr, List.find?_cons_of_neg (by simpa using hb)]
    · unfold arrivalAt?
      rw [hne _ e]
  have hAtx : arrivalAt? M' c x.barrier t0 = some x := by
    rw [arrivalAt?_eq hth', harr]
    simp
  have hAt0 : arrivalAt? M c x.barrier t0 = none := by
    rw [arrivalAt?_eq hth, List.find?_eq_none]
    intro y hy
    simpa using hfresh y hy
  have hmono : ∀ t, (arrivalAt? M c x.barrier t).isSome = true →
      (arrivalAt? M' c x.barrier t).isSome = true := by
    intro t h
    by_cases e : t = t0
    · rw [e, hAtx]; rfl
    · rw [hAt c x.barrier t (.inr (.inr e))]; exact h
  have hold : ∀ c0 t th0' z, M'.thread? ⟨c0, t⟩ = some th0' → z ∈ th0'.arrivals →
      (z = x ∧ c0 = c ∧ t = t0) ∨ ∃ th0, M.thread? ⟨c0, t⟩ = some th0 ∧ z ∈ th0.arrivals := by
    intro c0 t th0' z h0 hz
    by_cases e : (⟨c0, t⟩ : ThreadId) = ⟨c, t0⟩
    · obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
      rw [hth'] at h0
      cases h0
      rw [harr] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr ⟨th, hth, hz⟩
    · exact .inr ⟨th0', by rw [← hne _ e]; exact h0, hz⟩
  have hoth : ∀ t th0 z, M.thread? ⟨c, t⟩ = some th0 → z ∈ th0.arrivals →
      z.barrier = x.barrier → z.count = x.count ∧ z.stamp < x.stamp := by
    intro t th0 z h0 hz e
    exact hothers t th0 z (S.bound c t th0 h0) h0 (e ▸ (S.loc _ _ h0).find? hz)
  -- the warps that have arrived at the barrier: those that had, and perhaps that of the thread
  have hnew : ∀ w, warpArrived M c x.barrier w = false → warpArrived M' c x.barrier w = true →
      w = Launch.warp t0 := by
    intro w h0 h1
    apply Classical.byContradiction
    intro hw
    have := warpArrived_congr (c := c) (a := x.barrier) hl (w := w) fun t ht =>
      hAt c x.barrier t (.inr (.inr fun e => hw (e ▸ ht.symm)))
    rw [h0, h1] at this
    cases this
  have hstampM : ∀ w, 0 < x.stamp → warpStamp M c x.barrier w < x.stamp := by
    intro w hpos
    refine warpStamp_lt hpos fun t _ y hy => ?_
    obtain ⟨thk, hk, hf⟩ := arrivalAt?_some hy
    exact (hothers t thk y (S.bound c t thk hk) hk hf).2
  have hpos : ∀ w, w ∈ warps M.launch → warpArrived M c x.barrier w = true → 0 < x.stamp := by
    intro w hw ha
    have h1 := arrivalAt?_of_warpArrived ha (first_mem_warpThreads hw)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨thk, hk, hf⟩ := arrivalAt?_some hy
    have := (hothers _ thk y (S.bound c _ thk hk) hk hf).2
    omega
  have hstampM' : x.stamp ≤ warpStamp M' c x.barrier (Launch.warp t0) :=
    le_warpStamp (mem_warpThreads_self hlt') hAtx
  have hsame : ∀ t, warpArrived M c x.barrier (Launch.warp t) = true →
      arrivalAt? M' c x.barrier t = arrivalAt? M c x.barrier t := by
    intro t h
    by_cases e : t = t0
    · subst e
      have := arrivalAt?_of_warpArrived h (mem_warpThreads_self hlt)
      rw [hAt0] at this
      cases this
    · exact hAt c x.barrier t (.inr (.inr e))
  obtain ⟨extra, hgrow, hextra⟩ := arrivedWarps_grow (c := c) (a := x.barrier) hl hsame
    (fun w w' hw ha hn' ha' => by
      rw [hnew w' hn' ha']
      exact Nat.lt_of_lt_of_le (hstampM w (hpos w hw ha)) hstampM')
  have hW : ∀ c0 a0, (c0 ≠ c ∨ a0 ≠ x.barrier) →
      ∀ t, arrivalAt? M' c0 a0 t = arrivalAt? M c0 a0 t := by
    intro c0 a0 h t
    rcases h with h | h
    · exact hAt c0 a0 t (.inl h)
    · exact hAt c0 a0 t (.inr (.inl h))
  -- the thread with its arrival
  have L' : Local sem arrives m th' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [harr, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, L.nodup⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
      exact hfresh y hy e
    · intro z hz hw
      rw [harr] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxT
      · rw [hnoWait z hz] at hw; cases hw
    · intro z hz hw
      rw [harr] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hcnt hw
      · exact L.count z hz hw
    · intro z hz
      rw [harr] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hvalid
      · exact L.valid z hz
    · intro z hz
      rw [harr] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨st, ?_, hwaits, harrives⟩
        rw [stmt?_eq_siteStmt?, htop] at hst
        rw [hsite]
        exact hst
      · exact L.site z hz
    · intro h
      rw [hstop, hnoStop] at h
      cases h
  have T' : Tidy sem arrives m M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c0 t th0' h0
      by_cases e : (⟨c0, t⟩ : ThreadId) = ⟨c, t0⟩
      · obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
        exact hlt'
      · rw [hne _ e] at h0
        rw [hl]
        exact S.bound c0 t th0' h0
    · intro id0 th0' h0
      by_cases e : id0 = ⟨c, t0⟩
      · subst e
        rw [hth'] at h0
        cases h0
        exact L'
      · rw [hne _ e] at h0
        exact S.loc _ _ h0
    · intro c0 t t' th0' th1' z z' h0 h1 hz hz' e
      rcases hold c0 t th0' z h0 hz with ⟨rfl, rfl, rfl⟩ | ⟨th0, h0M, hzM⟩
      · rcases hold _ t' th1' z' h1 hz' with ⟨rfl, _, _⟩ | ⟨th1, h1M, hzM'⟩
        · rfl
        · exact (hoth t' th1 z' h1M hzM' e.symm).1.symm
      · rcases hold c0 t' th1' z' h1 hz' with ⟨rfl, rfl, rfl⟩ | ⟨th1, h1M, hzM'⟩
        · exact (hoth t th0 z h0M hzM e).1
        · exact S.agree c0 t t' th0 th1 z z' h0M h1M hzM hzM' e
    · intro c0 t th0' z b h0 hz hw hb
      rcases hold c0 t th0' z h0 hz with ⟨rfl, rfl, rfl⟩ | ⟨th0, h0M, hzM⟩
      · rw [hth'] at h0
        cases h0
        exact .inl hxT
      · rcases S.gone c0 t th0 z b h0M hzM hw hb with hT | hT
        · by_cases e : (⟨c0, t⟩ : ThreadId) = ⟨c, t0⟩
          · obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
            rw [hth] at h0M
            cases h0M
            exact absurd hT (hnoThere z)
          · rw [hne _ e] at h0
            rw [h0M] at h0
            cases h0
            exact .inl hT
        · right
          by_cases e : c0 = c ∧ z.barrier = x.barrier
          · obtain ⟨rfl, e⟩ := e
            rw [e, hgrow]
            exact mem_take_append (e ▸ hT)
          · rw [arrivedWarps_congr hl (hW c0 z.barrier (by
              rcases Classical.not_and_iff_not_or_not.mp e with h | h
              · exact .inl h
              · exact .inr h))]
            exact hT
  -- no step of the thread completed a barrier before
  have hnc : ∀ a1 ps1, ¬ (completes? M ⟨c, t0⟩ = some (a1, ps1) ∨
      passes? M ⟨c, t0⟩ = some (a1, some ps1)) := by
    rintro a1 ps1 (h | h)
    · obtain ⟨th0, h0M, hw0, _⟩ := completes?_elim h
      rw [hth] at h0M
      cases h0M
      cases hf : th.arrivals.find? (·.waits) with
      | none => rw [hf] at hw0; cases hw0
      | some z =>
        have := List.find?_some hf
        rw [hnoWait z (List.mem_of_find?_eq_some hf)] at this
        cases this
    · obtain ⟨th0, z, h0M, _, hz, _⟩ := passes?_elim h
      rw [hth] at h0M
      cases h0M
      exact hnoThere z hz
  refine ⟨T', ?_⟩
  intro c0 a0 ps hp
  obtain ⟨y, ys, harr', hcase⟩ := participants_cases hp
  rcases hcase with ⟨hnone, _⟩ | ⟨b, hb, hcount⟩
  · exact ⟨y.1, .inl (T'.completer_uncounted hp harr' hnone)⟩
  · by_cases e : c0 = c ∧ a0 = x.barrier
    · obtain ⟨rfl, rfl⟩ := e
      -- the barrier of the arrival
      have hy : y ∈ arrivals M' c0 x.barrier := by rw [harr']; exact List.mem_cons_self
      obtain ⟨thy, hthy, hyx, hyb⟩ := of_mem_arrivals hy
      have hxb : x.count = some b :=
        (T'.agree c0 t0 y.1 th' thy x y.2 hth' hthy hxT.mem hyx hyb.symm).trans hb
      obtain ⟨hb0, hb32⟩ := hvalid b hxb
      cases hM : counted M c0 x.barrier b with
      | some ps0 =>
        -- it was complete: for the same threads, by the step of the same thread
        obtain ⟨hlen, _⟩ := counted_some hM
        have hne0 : arrivedWarps M c0 x.barrier ≠ [] := by
          intro h0
          rw [h0] at hlen
          simp at hlen
          exact hb0 hlen
        obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ hne0
        obtain ⟨hw0l, hw0a⟩ := mem_arrivedWarps.mp hw0
        have hx0 : 0 < x.stamp := hpos w0 hw0l hw0a
        have hst := counted_stable (c := c0) (a := x.barrier) hl hsame
          (fun w w' _ hn' ha' => by
            rw [hnew w' hn' ha']
            exact Nat.lt_of_lt_of_le (hstampM w hx0) hstampM') hM
        rw [hcount] at hst
        cases hst
        -- a thread that had arrived, for the count
        have h1 := arrivalAt?_of_warpArrived hw0a (first_mem_warpThreads hw0l)
        obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨th1, hth1, hf1⟩ := arrivalAt?_some hy1
        obtain ⟨hm1, hb1⟩ := mem_of_find?_barrier hf1
        have hc1 : y1.count = some b := (hoth _ th1 y1 hth1 hm1 hb1).1.trans hxb
        have hpM : participants M c0 x.barrier = some ps := by
          have := S.toTidy.participants_eq_counted hth1 hm1 hc1
          rw [hb1] at this
          rw [this, hM]
        obtain ⟨t, ht⟩ := S.completer c0 x.barrier ps hpM
        have htne : (⟨c0, t⟩ : ThreadId) ≠ ⟨c0, t0⟩ := by
          intro e
          obtain ⟨_, rfl⟩ := ThreadId.mk.inj e
          exact hnc _ _ ht
        refine ⟨t, completer_persist (hne _ htne) (fun hwa => ?_) hp ht⟩
        refine warpArrived_of fun k hk => hmono k ?_
        exact arrivalAt?_of_warpArrived hwa (hl ▸ hk)
      | none =>
        -- the arrival completed it: the thread is the one whose step completes it
        have hlenM := counted_none hM
        obtain ⟨hlen', hmem'⟩ := counted_some hcount
        have hall : ∀ z ∈ extra, z = Launch.warp t0 := fun z hz =>
          hnew z (hextra z hz).2 (hextra z hz).1
        have hnd : extra.Nodup := by
          have := nodup_arrivedWarps M' c0 x.barrier
          rw [hgrow] at this
          exact (List.nodup_append.mp this).2.1
        have hle := length_le_one_of_all_eq hnd hall
        rw [hgrow, List.length_append] at hlen'
        have hex : extra ≠ [] := by
          intro h0
          rw [h0] at hlen'
          simp at hlen'
          exact hlenM hlen'
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hex
        have hWa : warpArrived M' c0 x.barrier (Launch.warp t0) = true := by
          rw [← hall z hz]
          exact (hextra z hz).1
        have hWm : Launch.warp t0 ∈ (arrivedWarps M' c0 x.barrier).take (b / warpSize) := by
          rw [List.take_of_length_le]
          · rw [hgrow]
            exact List.mem_append_right _ (hall z hz ▸ hz)
          · rw [hgrow, List.length_append]
            unfold warpSize at hlenM hb32 ⊢
            omega
        refine ⟨t0, ?_⟩
        cases hxw : x.waits with
        | true =>
          left
          refine completes?_intro hth' (by rw [harr]; simp [hxw]) hp ?_
          refine List.any_eq_true.mpr ⟨(t0, x), (hmem' _).mpr ⟨?_, hWm⟩, by simp⟩
          exact mem_arrivals.mpr ⟨hlt', th', hth', by rw [harr]; simp⟩
        | false =>
          right
          refine passes?_intro hth' ?_ hxT hWa hp
          rw [harr, List.any_cons, hxw, Bool.false_or, List.any_eq_false]
          intro z hz
          rw [hnoWait z hz]
          simp
    · -- another barrier: nothing of it has changed
      have hAt' := hW c0 a0 (by
        rcases Classical.not_and_iff_not_or_not.mp e with h | h
        · exact .inl h
        · exact .inr h)
      have harrM : arrivals M c0 a0 = y :: ys := (arrivals_congr hl hAt').symm.trans harr'
      have hpM : participants M c0 a0 = some ps := by
        rw [participants_counted harrM hb, ← counted_congr hl hAt']
        exact hcount
      obtain ⟨t, ht⟩ := S.completer c0 a0 ps hpM
      have htne : (⟨c0, t⟩ : ThreadId) ≠ ⟨c, t0⟩ := by
        intro e
        obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
        exact hnc _ _ ht
      refine ⟨t, completer_persist (hne _ htne) (fun hwa => ?_) hp ht⟩
      rw [warpArrived_congr hl fun t _ => hAt' t]
      exact hwa

/-! ## The step that completes a barrier -/

theorem nodup_participants {M : Machine} {c a : Nat} {ps : List (Nat × Arrival)}
    (h : participants M c a = some ps) : (ps.map (·.1)).Nodup := by
  obtain ⟨y, ys, harr, hcase⟩ := participants_cases h
  rcases hcase with ⟨_, rfl⟩ | ⟨b, _, hc⟩
  · rw [← harr]
    exact nodup_arrivals M c a
  · unfold counted at hc
    simp only [] at hc
    split at hc
    · cases hc
      exact (nodup_arrivals M c a).sublist ((List.filter_sublist).map _)
    · cases hc

theorem arrivals_released (a : Nat) (th : Thread) :
    (released a th).arrivals = th.arrivals.filter (·.barrier != a) := by
  unfold released
  simp only []
  split
  · exact (modifyTop_own _ _).2.2.2.2
  · split
    · exact (modifyTop_own _ _).2.2.2.2
    · rfl

theorem cluster_modifyTop (th : Thread) (g : Frame → Frame) :
    (th.modifyTop g).cluster = th.cluster := by
  unfold Thread.modifyTop
  split <;> rfl

theorem head?_filter_of_head {α : Type} {p : α → Bool} {z : α} : ∀ {l : List α},
    l.head? = some z → p z = true → (l.filter p).head? = some z
  | [], h, _ => nomatch h
  | y :: l, h, hp => by
    cases h
    rw [List.filter_cons_of_pos hp]
    rfl

/-- **A thread a barrier has completed for** is as the invariant asks: it has lost the
arrival; if it was still at the instruction of that arrival it is at the next one, in its
first phase; and otherwise it is where it was, still at the instruction of its latest
arrival if it was. -/
theorem Local.of_released {arrives : Form → Bool} {th : Thread} {a : Nat} {x : Arrival}
    (L : Local sem arrives m th) (hx : x ∈ th.arrivals) (hb : x.barrier = a) :
    Local sem arrives m (released a th) ∧
      ∀ z, z.barrier ≠ a → There th z → There (released a th) z := by
  have hf : th.arrivals.find? (·.barrier == a) = some x := hb ▸ L.find? hx
  have hsub : ∀ z ∈ (released a th).arrivals, z ∈ th.arrivals ∧ z.barrier ≠ a := by
    intro z hz
    rw [arrivals_released] at hz
    have := List.mem_filter.mp hz
    exact ⟨this.1, by simpa using this.2⟩
  have hnd : ((released a th).arrivals.map (·.barrier)).Nodup := by
    rw [arrivals_released]
    exact L.nodup.sublist ((List.filter_sublist).map _)
  by_cases hT : There th x
  · -- the thread was at the barrier: it goes on
    have e : released a th =
        ({ th with arrivals := th.arrivals.filter (·.barrier != a) } : Thread).modifyTop
          (·.advance) := by
      have hp : parkedAt a th = true := parkedAt_iff.mpr ⟨x, hT, hb⟩
      unfold released
      simp only [hf, Option.any_some, hp, ↓reduceIte, ite_self]
    have hph : ∀ fr, (released a th).top? = some fr → fr.phase = 0 := by
      intro fr hfr
      rw [e, Thread.top?_modifyTop] at hfr
      obtain ⟨fr0, _, rfl⟩ := Option.map_eq_some_iff.mp hfr
      rfl
    have hno : ∀ z, ¬ There (released a th) z := fun z ⟨_, fr, htop, hne, _⟩ =>
      hne (hph fr htop)
    refine ⟨⟨hnd, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro z hz hw
      obtain ⟨hz, hza⟩ := hsub z hz
      have := (L.waits z hz hw).unique hT
      exact absurd (this ▸ hb) hza
    · exact fun z hz => L.count z (hsub z hz).1
    · exact fun z hz => L.valid z (hsub z hz).1
    · exact fun z hz => L.site z (hsub z hz).1
    · intro h
      rw [e, cluster_modifyTop] at h
      rw [show ({ th with arrivals := th.arrivals.filter (·.barrier != a) } : Thread).cluster =
        th.cluster from rfl, L.stop_of_there hT] at h
      cases h
    · intro z hza hz
      exact absurd ((hz.unique hT) ▸ hb) hza
  · -- the thread had gone on: it only loses the arrival
    have hxw : x.waits = false := by
      cases hw : x.waits with
      | false => rfl
      | true => exact absurd (L.waits x hx hw) hT
    have hp : parkedAt a th = false := by
      cases hp : parkedAt a th with
      | false => rfl
      | true =>
        obtain ⟨z, hz, hza⟩ := parkedAt_iff.mp hp
        exact absurd (L.eq_of_barrier hz.mem hx (hza.trans hb.symm) ▸ hz) hT
    have e : released a th = { th with arrivals := th.arrivals.filter (·.barrier != a) } := by
      unfold released
      simp only [hf, Option.any_some, hxw, hp, Bool.false_eq_true, ↓reduceIte]
    have hkeep : ∀ z, z.barrier ≠ a → There th z → There (released a th) z := by
      intro z hza ⟨hh, hfr⟩
      rw [e]
      exact ⟨head?_filter_of_head hh (by simpa using hza), hfr⟩
    refine ⟨⟨hnd, ?_, ?_, ?_, ?_, ?_⟩, hkeep⟩
    · intro z hz hw
      obtain ⟨hz, hza⟩ := hsub z hz
      exact hkeep z hza (L.waits z hz hw)
    · exact fun z hz => L.count z (hsub z hz).1
    · exact fun z hz => L.valid z (hsub z hz).1
    · exact fun z hz => L.site z (hsub z hz).1
    · intro h
      rw [e] at h ⊢
      exact L.stop h

/-- **The step that completes a barrier keeps the invariant.** Every thread that had gone
on from the barrier with its arrival kept is one the barrier completes for. So if the
barrier is complete again afterwards, every thread that has an arrival there is still at
it, and one of the warps it is complete for has a thread whose step completes it. -/
theorem Sound.of_release {arrives : Form → Bool} {M : Machine} (S : Sound sem arrives m M)
    {c a : Nat} {ps : List (Nat × Arrival)} (hp : participants M c a = some ps) :
    Sound sem arrives m (release M c a ps) := by
  obtain ⟨hl, _, _, _, _, hout, hin⟩ := release_spec M c a (nodup_participants hp)
  generalize release M c a ps = M' at hl hout hin ⊢
  -- the threads the barrier completes for, and the others
  have hrel : ∀ t x, (t, x) ∈ ps → ∃ th0, M.thread? ⟨c, t⟩ = some th0 ∧ x ∈ th0.arrivals ∧
      x.barrier = a ∧ M'.thread? ⟨c, t⟩ = some (released a th0) := by
    intro t x hy
    obtain ⟨th0, h0, hx, hb⟩ := of_mem_arrivals (mem_arrivals_of_participants hp hy)
    refine ⟨th0, h0, hx, hb, ?_⟩
    rw [hin _ hy, h0]
    rfl
  have hmap : ∀ id0, id0 ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId)) →
      ∃ t x, id0 = ⟨c, t⟩ ∧ (t, x) ∈ ps := by
    intro id0 h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨y.1, y.2, rfl, hy⟩
  have hnot : ∀ t x, (t, x) ∈ ps → (⟨c, t⟩ : ThreadId) ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId)) :=
    fun t x h => List.mem_map.mpr ⟨(t, x), h, rfl⟩
  -- every thread afterwards is a thread before, with its arrivals or fewer
  have hsub : ∀ id0 th0', M'.thread? id0 = some th0' →
      ∃ th0, M.thread? id0 = some th0 ∧ ∀ z ∈ th0'.arrivals, z ∈ th0.arrivals := by
    intro id0 th0' h0
    by_cases hm : id0 ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))
    · obtain ⟨t, x, rfl, hy⟩ := hmap id0 hm
      obtain ⟨th0, h0M, _, _, h0'⟩ := hrel t x hy
      rw [h0'] at h0
      cases h0
      refine ⟨th0, h0M, fun z hz => ?_⟩
      rw [arrivals_released] at hz
      exact (List.mem_filter.mp hz).1
    · rw [hout id0 hm] at h0
      exact ⟨th0', h0, fun z hz => hz⟩
  -- the arrivals at the other barriers are as they were
  have hAt : ∀ c0 a0, (c0 ≠ c ∨ a0 ≠ a) → ∀ t, arrivalAt? M' c0 a0 t = arrivalAt? M c0 a0 t := by
    intro c0 a0 h t
    by_cases hm : (⟨c0, t⟩ : ThreadId) ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))
    · obtain ⟨t', x, e, hy⟩ := hmap _ hm
      obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
      obtain ⟨th0, h0M, _, _, h0'⟩ := hrel t x hy
      have ha : a0 ≠ a := by
        rcases h with h | h
        · exact absurd rfl h
        · exact h
      rw [arrivalAt?_eq h0', arrivalAt?_eq h0M, arrivals_released, find?_filter_barrier ha]
    · unfold arrivalAt?
      rw [hout _ hm]
  -- a thread the barrier is complete for, from its arrival and its warp
  have hmemps : ∀ t th0 z b, M.thread? ⟨c, t⟩ = some th0 → z ∈ th0.arrivals → z.barrier = a →
      z.count = some b → Launch.warp t ∈ (arrivedWarps M c a).take (b / warpSize) →
      (t, z) ∈ ps := by
    intro t th0 z b h0 hz hza hb hw
    have h1 := S.toTidy.participants_eq_counted h0 hz hb
    rw [hza, hp] at h1
    refine ((counted_some h1.symm).2 (t, z)).mpr ⟨?_, hw⟩
    have := S.toTidy.holder h0 hz
    rwa [hza] at this
  have T' : Tidy sem arrives m M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c0 t th0' h0
      obtain ⟨th0, h0M, _⟩ := hsub _ _ h0
      rw [hl]
      exact S.bound c0 t th0 h0M
    · intro id0 th0' h0
      by_cases hm : id0 ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))
      · obtain ⟨t, x, rfl, hy⟩ := hmap id0 hm
        obtain ⟨th0, h0M, hx, hb, h0'⟩ := hrel t x hy
        rw [h0'] at h0
        cases h0
        exact ((S.loc _ _ h0M).of_released hx hb).1
      · rw [hout id0 hm] at h0
        exact S.loc _ _ h0
    · intro c0 t t' th0' th1' z z' h0 h1 hz hz' e
      obtain ⟨th0, h0M, hs0⟩ := hsub _ _ h0
      obtain ⟨th1, h1M, hs1⟩ := hsub _ _ h1
      exact S.agree c0 t t' th0 th1 z z' h0M h1M (hs0 z hz) (hs1 z' hz') e
    · intro c0 t th0' z b h0 hz hw hb
      by_cases hm : (⟨c0, t⟩ : ThreadId) ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))
      · obtain ⟨t', x, e, hy⟩ := hmap _ hm
        obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e
        obtain ⟨th0, h0M, hx, hxb, h0'⟩ := hrel t x hy
        rw [h0'] at h0
        cases h0
        have hzM : z ∈ th0.arrivals ∧ z.barrier ≠ a := by
          rw [arrivals_released] at hz
          have := List.mem_filter.mp hz
          exact ⟨this.1, by simpa using this.2⟩
        rcases S.gone c0 t th0 z b h0M hzM.1 hw hb with hT | hT
        · exact .inl (((S.loc _ _ h0M).of_released hx hxb).2 z hzM.2 hT)
        · right
          rw [arrivedWarps_congr hl (hAt c0 z.barrier (.inr hzM.2))]
          exact hT
      · rw [hout _ hm] at h0
        rcases S.gone c0 t th0' z b h0 hz hw hb with hT | hT
        · exact .inl hT
        · right
          by_cases e : c0 = c ∧ z.barrier = a
          · obtain ⟨rfl, e⟩ := e
            exact absurd (hnot t z (hmemps t th0' z b h0 hz e hb (e ▸ hT))) hm
          · rw [arrivedWarps_congr hl (hAt c0 z.barrier (by
              rcases Classical.not_and_iff_not_or_not.mp e with h | h
              · exact .inl h
              · exact .inr h))]
            exact hT
  -- at the barrier that completed, every arrival that is left is of a thread still at it
  have hstill : ∀ t th1 z, M'.thread? ⟨c, t⟩ = some th1 → z ∈ th1.arrivals → z.barrier = a →
      z.waits = false → There th1 z := by
    intro t th1 z h1 hz hza hw
    by_cases hm : (⟨c, t⟩ : ThreadId) ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))
    · obtain ⟨t', x, e, hy⟩ := hmap _ hm
      obtain ⟨_, rfl⟩ := ThreadId.mk.inj e
      obtain ⟨th0, _, _, _, h0'⟩ := hrel t x hy
      rw [h0'] at h1
      cases h1
      rw [arrivals_released] at hz
      have := (List.mem_filter.mp hz).2
      simp [hza] at this
    · rw [hout _ hm] at h1
      have hc := (S.loc _ _ h1).count z hz hw
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hc
      rcases S.gone c t th1 z b h1 hz hw hb with hT | hT
      · exact hT
      · exact absurd (hnot t z (hmemps t th1 z b h1 hz hza hb (hza ▸ hT))) hm
  refine ⟨T', ?_⟩
  intro c0 a0 ps' hp'
  obtain ⟨y, ys, harr', hcase⟩ := participants_cases hp'
  rcases hcase with ⟨hnone, _⟩ | ⟨b, hb, hcount⟩
  · exact ⟨y.1, .inl (T'.completer_uncounted hp' harr' hnone)⟩
  · by_cases e : c0 = c ∧ a0 = a
    · obtain ⟨rfl, rfl⟩ := e
      -- the barrier is complete again: a thread of the first warp in the order
      have hy : y ∈ arrivals M' c0 a0 := by rw [harr']; exact List.mem_cons_self
      obtain ⟨thy, hthy, hyx, _⟩ := of_mem_arrivals hy
      obtain ⟨hb0, hb32⟩ := (T'.loc _ _ hthy).valid _ hyx b hb
      obtain ⟨hlen', hmem'⟩ := counted_some hcount
      cases hA : arrivedWarps M' c0 a0 with
      | nil =>
        rw [hA] at hlen'
        simp at hlen'
        exact absurd hlen' hb0
      | cons w rest =>
        have hwA : w ∈ arrivedWarps M' c0 a0 := by rw [hA]; exact List.mem_cons_self
        obtain ⟨hwl, hwa⟩ := mem_arrivedWarps.mp hwA
        have hwt : w ∈ (arrivedWarps M' c0 a0).take (b / warpSize) := by
          obtain ⟨n, hn⟩ : ∃ n, b / warpSize = n + 1 :=
            ⟨b / warpSize - 1, by unfold warpSize at hb32 ⊢; omega⟩
          rw [hA, hn]
          exact List.mem_cons_self
        have h1 := arrivalAt?_of_warpArrived hwa (first_mem_warpThreads hwl)
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨th1, hth1, hf1⟩ := arrivalAt?_some hz
        obtain ⟨hzm, hzb⟩ := mem_of_find?_barrier hf1
        have hwarp : Launch.warp (w * warpSize) = w :=
          warp_of_mem_warpThreads (first_mem_warpThreads hwl)
        have hinps : (w * warpSize, z) ∈ ps' := by
          refine (hmem' _).mpr ⟨mem_arrivals.mpr
            ⟨lt_of_mem_warpThreads (first_mem_warpThreads hwl), th1, hth1, hf1⟩, ?_⟩
          show Launch.warp (w * warpSize) ∈ _
          rw [hwarp]
          exact hwt
        refine ⟨w * warpSize, ?_⟩
        cases hzw : z.waits with
        | true =>
          left
          refine completes?_intro hth1 ?_ hp' (List.any_eq_true.mpr ⟨_, hinps, by simp⟩)
          rw [(T'.loc _ _ hth1).find?_waits hzm hzw]
          simp [hzb]
        | false =>
          right
          have hT := hstill _ th1 z hth1 hzm hzb hzw
          have := passes?_intro (M := M') (id := ⟨c0, w * warpSize⟩) hth1
            ((T'.loc _ _ hth1).any_waits hT hzw) hT (by rw [hzb, hwarp]; exact hwa) rfl
          rw [hzb] at this
          rw [this, hp']
    · -- another barrier: complete as before, by the step of the same thread
      have hAt' := hAt c0 a0 (by
        rcases Classical.not_and_iff_not_or_not.mp e with h | h
        · exact .inl h
        · exact .inr h)
      have harrM : arrivals M c0 a0 = y :: ys := (arrivals_congr hl hAt').symm.trans harr'
      have hpM : participants M c0 a0 = some ps' := by
        rw [participants_counted harrM hb, ← counted_congr hl hAt']
        exact hcount
      have hwcongr : ∀ w, warpArrived M' c0 a0 w = warpArrived M c0 a0 w := fun w =>
        warpArrived_congr hl fun t _ => hAt' t
      obtain ⟨t, ht⟩ := S.completer c0 a0 ps' hpM
      refine ⟨t, ?_⟩
      by_cases hm : (⟨c0, t⟩ : ThreadId) ∈ ps.map (fun y => (⟨c, y.1⟩ : ThreadId))
      · obtain ⟨t', x, e', hy⟩ := hmap _ hm
        obtain ⟨rfl, rfl⟩ := ThreadId.mk.inj e'
        obtain ⟨th0, h0M, hx, hxb, h0'⟩ := hrel t x hy
        have ha : a0 ≠ a := by
          rcases Classical.not_and_iff_not_or_not.mp e with h | h
          · exact absurd rfl h
          · exact h
        have L0 := S.loc _ _ h0M
        obtain ⟨L1, hkeep⟩ := L0.of_released hx hxb
        rcases ht with ht | ht
        · obtain ⟨th0', h0M', hw0, _, hin'⟩ := completes?_elim ht
          rw [h0M] at h0M'
          cases h0M'
          left
          cases hfz : th0.arrivals.find? (·.waits) with
          | none => rw [hfz] at hw0; cases hw0
          | some z =>
            rw [hfz] at hw0
            have hza : z.barrier = a0 := by simpa using hw0
            have hzm := List.mem_of_find?_eq_some hfz
            have hzw : z.waits = true := by simpa using List.find?_some hfz
            have hzT := hkeep z (hza ▸ ha) (L0.waits z hzm hzw)
            refine completes?_intro h0' ?_ hp' hin'
            rw [L1.find?_waits hzT.mem hzw]
            simp [hza]
        · obtain ⟨th0', z, h0M', hnw, hz, hza, hwa, _⟩ := passes?_elim ht
          rw [h0M] at h0M'
          cases h0M'
          right
          have hzw : z.waits = false := by
            have := List.any_eq_false.mp hnw z hz.mem
            simpa using this
          have hzT := hkeep z (hza ▸ ha) hz
          have := passes?_intro (M := M') (id := ⟨c0, t⟩) h0' (L1.any_waits hzT hzw) hzT
            (by rw [hza, hwcongr]; exact hwa) rfl
          rw [hza] at this
          rw [this, hp']
      · exact completer_persist (hout _ hm) (fun h => by rw [hwcongr]; exact h) hp' ht

/-! ## The steps -/

section Steps

variable {arrives : Form → Bool} {id : ThreadId}

theorem participants_congr {M M' : Machine} {c a : Nat} (hl : M'.launch = M.launch)
    (h : ∀ t, arrivalAt? M' c a t = arrivalAt? M c a t)
    (hr : ∀ k, M'.running ⟨c, k⟩ = M.running ⟨c, k⟩) :
    participants M' c a = participants M c a := by
  unfold participants
  rw [arrivals_congr hl h]
  cases arrivals M c a with
  | nil => rfl
  | cons y ys => simp only [hl, hr, counted_congr hl h]

/-- The invariant is of the threads and the launch record alone. -/
theorem Sound.congr {M M' : Machine} (S : Sound sem arrives m M) (hl : M'.launch = M.launch)
    (hth : ∀ id, M'.thread? id = M.thread? id) : Sound sem arrives m M' := by
  have hAt : ∀ c a t, arrivalAt? M' c a t = arrivalAt? M c a t := fun c a t => by
    unfold arrivalAt?; rw [hth]
  have hrun : ∀ c k, M'.running ⟨c, k⟩ = M.running ⟨c, k⟩ := fun c k => by
    unfold Machine.running; rw [hth]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c t th h
    rw [hl]
    exact S.bound c t th ((hth _).symm.trans h)
  · intro id th h
    exact S.loc id th ((hth _).symm.trans h)
  · intro c t t' th th' x x' h h'
    exact S.agree c t t' th th' x x' ((hth _).symm.trans h) ((hth _).symm.trans h')
  · intro c t th x b h hx hw hb
    rw [arrivedWarps_congr hl (hAt c x.barrier)]
    exact S.gone c t th x b ((hth _).symm.trans h) hx hw hb
  · intro c a ps hp
    have hpM : participants M c a = some ps := by
      rw [← participants_congr hl (hAt c a) (hrun c)]
      exact hp
    obtain ⟨t, ht⟩ := S.completer c a ps hpM
    exact ⟨t, completer_persist (hth _)
      (fun h => by rw [warpArrived_congr hl fun t _ => hAt c a t]; exact h) hp ht⟩

/-- A change of the frame of the current call that keeps the function, the position and
the phase keeps the invariant, and the arrivals. -/
theorem Sound.setTop {M : Machine} (S : Sound sem arrives m M) {th : Thread}
    (hth : M.thread? id = some th) (g : Frame → Frame)
    (hg : ∀ fr, (g fr).func = fr.func ∧ (g fr).pc = fr.pc ∧ (g fr).phase = fr.phase) :
    Sound sem arrives m (M.setThread id (th.modifyTop g)) ∧
      ∀ c a t, arrivalAt? (M.setThread id (th.modifyTop g)) c a t = arrivalAt? M c a t := by
  have hth' : (M.setThread id (th.modifyTop g)).thread? id = some (th.modifyTop g) :=
    Machine.thread?_setThread_same _ _ _ (by rw [hth]; rfl)
  have hne : ∀ id', id' ≠ id → (M.setThread id (th.modifyTop g)).thread? id' = M.thread? id' :=
    fun id' h => Machine.thread?_setThread_of_ne _ _ (Ne.symm h)
  have harr : (th.modifyTop g).arrivals = th.arrivals := (modifyTop_own th g).2.2.2.2
  refine ⟨S.same rfl hth hth' hne harr (fun z hz => .inl ?_) (fun h => ?_), fun c a t => ?_⟩
  · obtain ⟨hh, fr, htop, hne', hsite⟩ := hz
    refine ⟨by rw [harr]; exact hh, g fr, by rw [Thread.top?_modifyTop, htop]; rfl, ?_, ?_⟩
    · rw [(hg fr).2.2]; exact hne'
    · rw [(hg fr).1, (hg fr).2.1]; exact hsite
  · rw [cluster_modifyTop] at h
    obtain ⟨fr, st, htop, hne', hst, hno⟩ := (S.loc _ _ hth).stop h
    refine ⟨g fr, st, by rw [Thread.top?_modifyTop, htop]; rfl,
      by rw [(hg fr).2.2]; exact hne', ?_, hno⟩
    rw [stmt?_eq_siteStmt?, htop] at hst
    rw [stmt?_eq_siteStmt?, Thread.top?_modifyTop, htop]
    simp only [Option.map_some, Option.bind_some] at hst ⊢
    rw [(hg fr).1, (hg fr).2.1]
    exact hst
  · by_cases e : (⟨c, t⟩ : ThreadId) = id
    · subst e
      rw [arrivalAt?_eq hth', arrivalAt?_eq hth, harr]
    · unfold arrivalAt?
      rw [hne _ e]

theorem Sound.of_reduceOne {M : Machine} (S : Sound sem arrives m M) (c : Nat)
    (vs : List Bool) (y : Nat × Arrival) :
    Sound sem arrives m (Step.reduceOne c vs M y) ∧
      ∀ c0 a0 t, arrivalAt? (Step.reduceOne c vs M y) c0 a0 t = arrivalAt? M c0 a0 t := by
  unfold Step.reduceOne
  split
  · next b th _ hth =>
    exact S.setTop hth _ fun fr => by
      cases b.comp with
      | none => exact ⟨Frame.func_writeReg _ _ _, Frame.pc_writeReg _ _ _, Frame.phase_writeReg _ _ _⟩
      | some i =>
        exact ⟨Frame.func_writeComp _ _ _ _, Frame.pc_writeComp _ _ _ _, Frame.phase_writeComp _ _ _ _⟩
  · exact ⟨S, fun _ _ _ => rfl⟩

theorem Sound.of_foldl_reduceOne (c : Nat) (vs : List Bool) :
    ∀ (l : List (Nat × Arrival)) (M : Machine), Sound sem arrives m M →
      Sound sem arrives m (l.foldl (Step.reduceOne c vs) M) ∧
        ∀ c0 a0 t, arrivalAt? (l.foldl (Step.reduceOne c vs) M) c0 a0 t = arrivalAt? M c0 a0 t
  | [], _, S => ⟨S, fun _ _ _ => rfl⟩
  | y :: l, M, S => by
    obtain ⟨S1, h1⟩ := S.of_reduceOne c vs y
    obtain ⟨S2, h2⟩ := Sound.of_foldl_reduceOne c vs l _ S1
    exact ⟨S2, fun c0 a0 t => (h2 c0 a0 t).trans (h1 c0 a0 t)⟩

/-- **A barrier that completes, with its reduction, keeps the invariant.** -/
theorem Sound.of_complete {M : Machine} (S : Sound sem arrives m M) {c a : Nat}
    {ps : List (Nat × Arrival)} (hp : participants M c a = some ps) :
    Sound sem arrives m (Step.release (reduce M c ps) c a ps) := by
  obtain ⟨S1, h1⟩ := Sound.of_foldl_reduceOne c (broughtValues ps) ps M S
  refine Sound.of_release (M := reduce M c ps) S1 ?_
  rw [participants_congr (launch_reduce M c ps) (h1 c a) (fun k => running_reduce M c ps _)]
  exact hp

/-- **A thread that goes on from a barrier that is not complete, with its arrival kept,
keeps the invariant**: its warp is one of those the barrier completes for next. -/
theorem Sound.of_advanced {M : Machine} (S : Sound sem arrives m M) {a : Nat}
    (h : passes? M id = some (a, none)) : Sound sem arrives m (advanced M id) := by
  obtain ⟨th, x, hth, hnw, hx, hxa, hwa, hp⟩ := passes?_elim h
  subst hxa
  have L := S.loc _ _ hth
  have e : advanced M id = M.setThread id (th.modifyTop (·.advance)) := by
    unfold advanced
    rw [hth]
  rw [e]
  have hxw : x.waits = false := by
    have := List.any_eq_false.mp hnw x hx.mem
    simpa using this
  refine S.same rfl hth (Machine.thread?_setThread_same _ _ _ (by rw [hth]; rfl))
    (fun id' h => Machine.thread?_setThread_of_ne _ _ (Ne.symm h)) (modifyTop_own th _).2.2.2.2
    (fun z hz => .inr ?_) (fun h => ?_)
  · rw [hz.unique hx]
    exact ⟨hxw, hp, hwa⟩
  · rw [cluster_modifyTop, L.stop_of_there hx] at h
    cases h

/-- **The step of a thread that did not wait, at a barrier that is complete, keeps the
invariant**: the barrier completes; and where the thread is not one of those it completed
for and the barrier is not complete again, the thread goes on as from a barrier that is
not complete. -/
theorem Sound.of_passed {M : Machine} (S : Sound sem arrives m M) {a : Nat}
    {ps : List (Nat × Arrival)} (h : passes? M id = some (a, some ps)) :
    Sound sem arrives m (passed M id a ps) := by
  obtain ⟨th, x, hth, hnw, hx, hxa, hwa, hp⟩ := passes?_elim h
  subst hxa
  have S1 := S.of_complete hp
  unfold passed
  split
  · exact S1
  · next hcond =>
    rw [Bool.or_eq_true, not_or] at hcond
    obtain ⟨hnin, hnone⟩ := hcond
    have hnin' : ∀ y ∈ ps, y.1 ≠ id.thread := by
      intro y hy e
      exact hnin (List.any_eq_true.mpr ⟨y, hy, by simp [e]⟩)
    have hnone' : participants (Step.release (reduce M id.cta ps) id.cta x.barrier ps) id.cta
        x.barrier = none := by
      cases hq : participants (Step.release (reduce M id.cta ps) id.cta x.barrier ps) id.cta
        x.barrier with
      | none => rfl
      | some q => rw [hq] at hnone; simp at hnone
    -- a thread of the CTA the barrier did not complete for is as it was
    have hsame : ∀ k, (∀ y ∈ ps, y.1 ≠ k) →
        (Step.release (reduce M id.cta ps) id.cta x.barrier ps).thread? ⟨id.cta, k⟩ =
          M.thread? ⟨id.cta, k⟩ := by
      intro k hk
      have hm : (⟨id.cta, k⟩ : ThreadId) ∉ ps.map (fun y => (⟨id.cta, y.1⟩ : ThreadId)) := by
        intro hm
        obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
        exact hk y hy (congrArg ThreadId.thread e)
      rw [thread?_release_of_not_mem _ _ _ _ hm, thread?_reduce_of_not_mem _ _ _ hm]
    have hth1 := (hsame id.thread hnin').trans hth
    -- no thread of its warp is one the barrier completed for
    have hmates : ∀ k, Launch.warp k = Launch.warp id.thread → ∀ y ∈ ps, y.1 ≠ k := by
      intro k hk y hy e
      have hself : (id.thread, x) ∈ ps := by
        obtain ⟨y0, ys, harr, hcase⟩ := participants_cases hp
        have hin : (id.thread, x) ∈ arrivals M id.cta x.barrier := S.toTidy.holder hth hx.mem
        rcases hcase with ⟨_, rfl⟩ | ⟨b, _, hc⟩
        · rw [← harr]; exact hin
        · have hy' := ((counted_some hc).2 y).mp hy
          refine ((counted_some hc).2 _).mpr ⟨hin, ?_⟩
          show Launch.warp id.thread ∈ _
          rw [← hk, ← e]
          exact hy'.2
      exact hnin' _ hself rfl
    have hl1 : (Step.release (reduce M id.cta ps) id.cta x.barrier ps).launch = M.launch :=
      (launch_release _ _ _ _).trans (launch_reduce _ _ _)
    refine S1.of_advanced (a := x.barrier) (passes?_intro hth1 hnw hx ?_ hnone')
    refine warpArrived_of fun k hk => ?_
    rw [hl1] at hk
    have h1 := arrivalAt?_of_warpArrived hwa hk
    unfold arrivalAt? at h1 ⊢
    rw [hsame k (hmates k (warp_of_mem_warpThreads hk))]
    exact h1

/-- A thread that goes on from a parked state without completing a barrier or passing one
stands at a `barrier.cluster` instruction. -/
theorem clusterStop?_of_resume {s s' : Exec} (h : resume id s = .ok s')
    (hc : completes? s.machine id = none) (hp : passes? s.machine id = none) :
    ∃ p, clusterStop? s.machine id = some p ∧
      s' = { s with machine := clusterPassed s.machine id } := by
  unfold resume at h
  rw [hc, hp] at h
  simp only [] at h
  split at h
  · next p hp' =>
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨p, hp', rfl⟩
  · split at h <;> cases h

theorem Sound.of_clusterPassed {M : Machine} (S : Sound sem arrives m M) {p : ClusterStop}
    (h : clusterStop? M id = some p) : Sound sem arrives m (clusterPassed M id) := by
  unfold clusterStop? at h
  cases hth : M.thread? id with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h
    · have L := S.loc _ _ hth
      have hstop : th.cluster.stop.isSome = true := by rw [h]; rfl
      have hno : ∀ z, ¬ There th z := fun z hz => by
        have := L.stop_of_there hz
        rw [hstop] at this
        cases this
      have e : clusterPassed M id = M.setThread id
          { th.modifyTop (·.advance) with cluster := { th.cluster with stop := none } } := by
        unfold clusterPassed
        rw [hth]
      rw [e]
      exact S.same rfl hth (Machine.thread?_setThread_same _ _ _ (by rw [hth]; rfl))
        (fun id' h => Machine.thread?_setThread_of_ne _ _ (Ne.symm h))
        (modifyTop_own th _).2.2.2.2 (fun z hz => absurd hz (hno z)) (fun h => by simp at h)

/-- **The step of a parked thread keeps the invariant.** -/
theorem Sound.of_resume {s s' : Exec} (S : Sound sem arrives m s.machine)
    (h : resume id s = .ok s') : Sound sem arrives m s'.machine := by
  rcases resume_ok h with ⟨a, ps, hc, rfl⟩ | ⟨a, ps, _, hp, rfl⟩ | ⟨a, _, hp, rfl⟩ | ⟨hc, hp, _⟩
  · exact S.of_complete (completes?_some hc).2
  · exact S.of_passed hp
  · exact S.of_advanced hp
  · obtain ⟨p, hp', rfl⟩ := clusterStop?_of_resume h hc hp
    exact S.of_clusterPassed hp'

/-- **The step of a thread at its instruction keeps the invariant**, if it is one of the
three an orderly instruction set has. The thread is in the first phase of its
instruction, so it is at no arrival. -/
theorem Sound.of_thread {sem' : Semantics Form} {s s' : Exec}
    (S : Sound sem arrives m s.machine) (h : thread sem' m id s = .ok s')
    (hout : ∀ th, s.machine.thread? id = some th →
      ∃ th', s'.machine.thread? id = some th' ∧
        (Quiet th th' ∨ Arrives sem arrives m s.machine id th th' ∨ Stops arrives m th th')) :
    Sound sem arrives m s'.machine := by
  obtain ⟨st, _, _, _, _, _, _, hst, hph, _⟩ := thread_ok_iff.mp h
  cases hth : s.machine.thread? id with
  | none => unfold stmt? at hst; rw [hth] at hst; cases hst
  | some th =>
    have hphase : ∀ fr, th.top? = some fr → fr.phase = 0 := by
      intro fr hfr
      unfold phase at hph
      rw [hth] at hph
      simpa [hfr] using hph
    obtain ⟨hnoThere, _, hnoStop⟩ := (S.loc _ _ hth).of_phase hphase
    have hl := thread_launch h
    have hne : ∀ id', id' ≠ id → s'.machine.thread? id' = s.machine.thread? id' :=
      fun id' hn => thread_thread_of_ne (Ne.symm hn) h
    obtain ⟨th', hth', hcase⟩ := hout th hth
    rcases hcase with ⟨ha, hs⟩ | hA | ⟨ha, hs⟩
    · exact S.same hl hth hth' hne ha (fun z hz => absurd hz (hnoThere z))
        (fun h => by rw [hs, hnoStop] at h; cases h)
    · exact S.arrive hl hth hth' hne hphase hA
    · exact S.same hl hth hth' hne ha (fun z hz => absurd hz (hnoThere z)) (fun _ => hs)

/-- The record of a pass keeps the invariant. -/
theorem Sound.of_pass {s : Exec} (S : Sound sem arrives m s.machine) (site : Nat × Nat) :
    Sound sem arrives m (pass id site s).machine := by
  cases hth : s.machine.thread? id with
  | none =>
    have e : pass id site s = s := by unfold pass; rw [hth]
    rw [e]
    exact S
  | some th =>
    have h' := thread?_pass (id := id) site s
    rw [hth] at h'
    exact S.same (launch_pass site s) hth h'
      (fun id' hne => thread?_pass_of_ne site s (Ne.symm hne)) rfl (fun z hz => .inl hz)
      (S.loc _ _ hth).stop

/-! ### The members of a meeting are at collective forms of the instruction set -/

theorem collective_of_collective? {M : Machine} {st : LStmt Form} {c : Collective}
    (h : collective? sem m M id = some (st, c)) : sem.collective st.form = some c := by
  unfold collective? at h
  cases hs : stmt? m M id with
  | none => rw [hs] at h; cases h
  | some st' =>
    rw [hs] at h
    simp only [Option.bind_some] at h
    split at h
    · obtain ⟨c', hc', e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact hc'
    · cases h

theorem collective_of_arrived {own : Meet} {s : Exec} {j : ThreadId} {c : Collective}
    (h : arrived sem m own s j = some c) : ∃ f, sem.collective f = some c := by
  unfold arrived at h
  split at h
  · cases h
  · next st c' hc =>
    split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h
            exact ⟨st.form, collective_of_collective? hc⟩
          · cases h
        · cases h
      · cases h

theorem collective_of_mapM_arrived {own : Meet} {s : Exec} :
    ∀ {ids : List ThreadId} {cs : List (ThreadId × Collective)},
      (ids.mapM fun j => (arrived sem m own s j).map (j, ·)) = some cs →
      ∀ y ∈ cs, ∃ f, sem.collective f = some y.2
  | [], cs, h, y, hy => by cases h; cases hy
  | j :: rest, cs, h, y, hy => by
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
        rcases List.mem_cons.mp hy with rfl | hy
        · exact collective_of_arrived ha
        · exact collective_of_mapM_arrived hr y hy

theorem pairs_of_offers {s : Exec} :
    ∀ {cs : List (ThreadId × Collective)} {ms : List (ThreadId × Collective × List Nat)},
      offers m s cs = .ok ms → ∀ x ∈ ms, (x.1, x.2.1) ∈ cs
  | [], ms, h, x, hx => by cases h; cases hx
  | (j, c) :: rest, ms, h, x, hx => by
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
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (pairs_of_offers hr x hx)

theorem collective_of_alignedAt {lanes : List ThreadId} {pos : Option (Nat × Nat × Nat × Nat)}
    {st : LStmt Form} {c : Collective} {s : Exec}
    {ms : List (ThreadId × Collective × List Nat)}
    (h : alignedAt sem m lanes pos st c s = .ok (some ms)) : ∀ x ∈ ms, x.2.1 = c := by
  unfold alignedAt at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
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
                      intro x hx
                      obtain ⟨j, _, e⟩ := List.mem_map.mp (pairs_of_offers ho x hx)
                      exact (congrArg Prod.snd e).symm
                  · cases h
              · cases h
          · cases h

theorem collective_of_meeting? {s : Exec} {ms : List (ThreadId × Collective × List Nat)}
    (h : meeting? sem m id s = some (.ok (some ms))) :
    ∀ x ∈ ms, ∃ f, sem.collective f = some x.2.1 := by
  obtain ⟨st, c, hc, _, hcase⟩ := meeting_of_meeting? h
  rcases hcase with ⟨_, hm⟩ | ⟨_, hm⟩
  · intro x hx
    have hm' := hm.symm
    unfold meeting at hm'
    cases ho : peek m id c.meets (enter id s) with
    | error e => rw [ho] at hm'; cases hm'
    | ok own =>
      rw [ho] at hm'
      simp only [Except.bind] at hm'
      split at hm'
      · split at hm'
        · cases hm'
        · next cs hcs =>
          cases hf : offers m (enter id s) cs with
          | error e => rw [hf] at hm'; cases hm'
          | ok ms' =>
            rw [hf] at hm'
            cases hm'
            exact collective_of_mapM_arrived hcs _ (pairs_of_offers hf x hx)
      · cases hm'
  · intro x hx
    have := collective_of_alignedAt (sem := sem) hm.symm x hx
    rw [this]
    exact ⟨st.form, collective_of_collective? hc⟩

theorem Sound.of_accepts (O : Orderly sem m arrives) {table : Nat → Option (List Nat)} :
    ∀ {ms : List (ThreadId × Collective × List Nat)} {s s' : Exec},
      (∀ x ∈ ms, ∃ f, sem.collective f = some x.2.1) → Sound sem arrives m s.machine →
      accepts m table ms s = .ok s' → Sound sem arrives m s'.machine
  | [], s, s', _, S, h => by cases h; exact S
  | (j, c, d) :: rest, s, s', hall, S, h => by
    unfold accepts at h
    cases h1 : thread (acting (c.accept (Launch.lane j.thread) d table)) m j s with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨f, hf⟩ := hall (j, c, d) List.mem_cons_self
      have S1 : Sound sem arrives m s1.machine := S.of_thread h1 fun th hth => by
        obtain ⟨th', hth', hq⟩ := O.accept hf h1 hth
        exact ⟨th', hth', .inl hq⟩
      exact Sound.of_accepts O (fun x hx => hall x (List.mem_cons_of_mem _ hx)) S1 h

/-! ## The theorems -/

/-- **A step of an orderly instruction set keeps the invariant.** -/
theorem Sound.step (O : Orderly sem m arrives) {s s' : Exec}
    (S : Sound sem arrives m s.machine) (h : step sem m id s = .ok s') :
    Sound sem arrives m s'.machine := by
  by_cases hp : parked sem m s.machine id = true
  · rw [step_of_parked hp] at h
    exact S.of_resume h
  · have hp' : parked sem m s.machine id = false := by simpa using hp
    rw [step_eq s hp'] at h
    cases hm : meeting? sem m id s with
    | none =>
      rw [hm] at h
      obtain ⟨s1, h1, rfl | ⟨site, rfl⟩⟩ := alone_eq h
      · exact S.of_thread h1 fun th hth => O.thread h1 hth
      · exact (S.of_thread h1 fun th hth => O.thread h1 hth).of_pass site
    | some r =>
      rw [hm] at h
      cases r with
      | error e => cases h
      | ok o =>
        cases o with
        | none => cases h
        | some ms =>
          have Se : Sound sem arrives m (enter id s).machine :=
            S.congr (Machine.launch_markStarted _ _) fun _ => Machine.thread?_markStarted _ _ _
          exact Se.of_accepts O (collective_of_meeting? hm) h

/-- **A run keeps the invariant.** -/
theorem Sound.exec (O : Orderly sem m arrives) : ∀ {ids : Run.Schedule} {s s' : Exec},
    Sound sem arrives m s.machine → Run.exec sem m ids s = .ok s' →
    Sound sem arrives m s'.machine
  | [], s, s', S, h => by cases h; exact S
  | id :: ids, s, s', S, h => by
    unfold Run.exec at h
    cases h1 : Step.step sem m id s with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      exact Sound.exec O (S.step O h1) h

/-- **The machine at the start of a launch is sound**: no thread has arrived anywhere. -/
theorem Sound.init {l : Launch} {st : Start} {M : Machine}
    (h : Machine.init m l st = some M) : Sound sem arrives m M := by
  have hnone : ∀ id th, M.thread? id = some th → th.arrivals = [] ∧ th.cluster.stop = none := by
    intro id th hth
    obtain ⟨rs, hp⟩ := Machine.thread_init h hth
    exact ⟨Thread.arrivals_push hp, by rw [Thread.cluster_push hp]⟩
  have hno : ∀ id th x, M.thread? id = some th → x ∉ th.arrivals := by
    intro id th x hth hx
    rw [(hnone id th hth).1] at hx
    cases hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c t th hth
    have hs := Machine.isSome_thread?_init h ⟨c, t⟩
    rw [hth] at hs
    rw [Machine.launch_init h]
    unfold Launch.has at hs
    simp at hs
    exact hs.2
  · intro id th hth
    obtain ⟨ha, hs⟩ := hnone id th hth
    refine ⟨by rw [ha]; exact List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x hx => absurd hx (hno id th x hth)
    · exact fun x hx => absurd hx (hno id th x hth)
    · exact fun x hx => absurd hx (hno id th x hth)
    · exact fun x hx => absurd hx (hno id th x hth)
    · intro h'
      rw [hs] at h'
      cases h'
  · exact fun c t t' th th' x x' hth _ hx => absurd hx (hno _ th x hth)
  · exact fun c t th x b hth hx => absurd hx (hno _ th x hth)
  · intro c a ps hp
    obtain ⟨y, ys, harr, _⟩ := participants_cases hp
    have hy : y ∈ arrivals M c a := by rw [harr]; exact List.mem_cons_self
    obtain ⟨th, hth, hx, _⟩ := of_mem_arrivals hy
    exact absurd hx (hno _ th _ hth)

/-- A thread that did not wait for the other warps waits nowhere, so its step is not that
of a thread that waits. -/
theorem completes?_none_of_passes? {M : Machine} {a : Nat}
    {r : Option (List (Nat × Arrival))} (h : passes? M id = some (a, r)) :
    completes? M id = none := by
  obtain ⟨th, x, hth, hnw, _⟩ := passes?_elim h
  have hf : th.arrivals.find? (·.waits) = none := by
    rw [List.find?_eq_none]
    intro y hy
    have := List.any_eq_false.mp hnw y hy
    simpa using this
  unfold completes? waitsAt?
  rw [hth]
  simp [hf]

/-- **The step of a parked thread whose step completes a barrier**: undefined behaviour
if one of the arrivals is by an aligned instruction and a thread that was asked for has
exited without arriving; undefined behaviour if a reduction is among arrivals of other
kinds; and otherwise the state with the barrier completed for the threads it was complete
for, by a thread that waited there (`release`, after the reduction) or by one that did
not (`passed`). -/
theorem step_of_completer {s : Exec} {a : Nat} {ps : List (Nat × Arrival)}
    (hpk : parked sem m s.machine id = true)
    (h : completes? s.machine id = some (a, ps) ∨ passes? s.machine id = some (a, some ps)) :
    step sem m id s =
      if ps.any (·.2.aligned) && missing s.machine id.cta ps then
        .error (.failed (.undefined (.violated
          "an aligned barrier that a thread exited without coming to")))
      else if mixed ps then
        .error (.failed (.undefined (.violated
          "barrier instructions of different kinds at one barrier, one of them a reduction")))
      else if (completes? s.machine id).isSome then
        .ok { s with machine := Step.release (reduce s.machine id.cta ps) id.cta a ps }
      else .ok { s with machine := passed s.machine id a ps } := by
  rw [step_of_parked hpk]
  unfold resume
  rcases h with h | h
  · rw [h]
    simp only [Option.isSome_some, ↓reduceIte]
  · rw [completes?_none_of_passes? h, h]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- **A barrier that is complete has a thread that is parked and can step, and whose step
is the one that completes the barrier**, for the threads the barrier is complete for: it
waits there, or it has arrived without waiting, its warp with it, and is still at the
instruction. What its step is, `step_of_completer` says: the barrier completes, or the
step stops with the undefined behaviour of the barrier (an aligned barrier that a thread
exited without coming to, or a reduction among arrivals of other kinds). -/
theorem Sound.ready {s : Exec} (S : Sound sem arrives m s.machine) {c a : Nat}
    {ps : List (Nat × Arrival)} (hp : participants s.machine c a = some ps) :
    ∃ t, parked sem m s.machine ⟨c, t⟩ = true ∧ Step.ready sem m ⟨c, t⟩ s = true ∧
      (completes? s.machine ⟨c, t⟩ = some (a, ps) ∨
        passes? s.machine ⟨c, t⟩ = some (a, some ps)) := by
  obtain ⟨t, ht⟩ := S.completer c a ps hp
  have hpk : parked sem m s.machine ⟨c, t⟩ = true := by
    rcases ht with ht | ht
    · obtain ⟨th, hth, hw, _⟩ := completes?_elim ht
      cases hf : th.arrivals.find? (·.waits) with
      | none => rw [hf] at hw; cases hw
      | some z =>
        have L := S.loc _ _ hth
        exact parked_of_there L hth
          (L.waits z (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf))
    · obtain ⟨th, x, hth, _, hx, _⟩ := passes?_elim ht
      exact parked_of_there (S.loc _ _ hth) hth hx
  refine ⟨t, hpk, ?_, ht⟩
  unfold Step.ready
  simp only [hpk, ↓reduceIte]
  rcases ht with ht | ht <;> simp [ht]

end Steps

end Step

end PTX
