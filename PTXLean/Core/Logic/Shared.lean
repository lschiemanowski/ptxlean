module

public import PTXLean.Core.Logic.Launch

/-!
# Logic: the shared memory of a CTA

Loads from and stores to shared memory, as the laws of `Logic/Launch.lean` have them for
global memory. An access that names `.shared` is to the shared memory of the CTA of the
thread (`Machine.shared?`), at the address cut to the width of a state space; so here
the address is an offset below that width, and nothing has to be known of where the
windows are.

* `Step.locate_shared`: where such an access is.
* `Step.InCall.loads_shared`, `stores_shared`, `storeAt_shared`: a load gives what the
  memory holds; a store that the memory allows ends, in the state with the shared memory
  of the CTA replaced (`Step.withShared`).
* `Step.InCall.step_store_shared`: a step that stores to shared memory and goes on. What
  `Kept` lists is as it was in the state with the new shared memory, as for a store to
  global memory.
* `Step.shared?_withShared`, `Step.Kept.shared_of`: what the shared memory of a CTA is
  after such a step, and that a step that keeps what `Kept` lists keeps it.
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}
  {d : Decls}

/-- The state with the shared memory of the CTA of thread `id` replaced. -/
def withShared (id : ThreadId) (mem : Mem) (s : Exec) : Exec :=
  { s with machine := s.machine.setMem id .shared mem }

/-- **An access that names shared memory, at an offset below the width of a state space,
is to the shared memory of the CTA at that offset.** -/
theorem locate_shared {s : Exec} {acc : Access} (hs : acc.space = some .shared) {a : Nat}
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits) :
    Interp.locate acc a s = (.shared, a) := by
  simp [Interp.locate, hs, Windows.route, Nat.mod_eq_of_lt hlt]

/-- The shared memory of the CTA of the thread after it was replaced, if it had one. -/
theorem shared?_withShared {s : Exec} {mem mem' : Mem}
    (hm : s.machine.shared? id.cta = some mem) :
    (withShared id mem' s).machine.shared? id.cta = some mem' :=
  Machine.shared?_setShared_same _ _ _ (by rw [hm]; rfl)

/-- And that of every other CTA. -/
theorem shared?_withShared_of_ne {s : Exec} {mem' : Mem} {c : Nat} (h : id.cta ≠ c) :
    (withShared id mem' s).machine.shared? c = s.machine.shared? c :=
  Machine.shared?_setShared_of_ne _ _ h

/-- The threads are as they were. -/
theorem thread?_withShared (s : Exec) (mem' : Mem) (id' : ThreadId) :
    (withShared id mem' s).machine.thread? id' = s.machine.thread? id' :=
  Machine.thread?_setShared _ _ _ _

/-- A thread is in the same call when the shared memory of a CTA was replaced. -/
theorem InCall.withShared {s : Exec} {fr : Frame} {rest : List Frame} {id' : ThreadId}
    (h : InCall s id' fr rest) (mem' : Mem) : InCall (withShared id mem' s) id' fr rest := by
  obtain ⟨th, h1, h2⟩ := h
  exact ⟨th, (thread?_withShared s mem' id').trans h1, h2⟩

/-- Replacing shared memory and beginning a step commute. -/
theorem enter_withShared (s : Exec) (mem' : Mem) (id' : ThreadId) :
    enter id' (withShared id mem' s) = withShared id mem' (enter id' s) := by
  unfold enter withShared
  simp only [Machine.markStarted_setMem]

namespace InCall

variable {s : Exec} {fr : Frame} {rest : List Frame}

/-- **A load from shared memory**, by an access that names shared memory and no variable:
it gives what the shared memory of the CTA holds there. -/
theorem loads_shared (h : InCall s id fr rest) {acc : Access} (hs : acc.space = some .shared)
    (hc : acc.cluster = false) (hv : acc.var = none) {t : DataType} {a : Nat} {mem : Mem}
    {v : BitVec (8 * (t.width / 8))} (hm : s.machine.shared? id.cta = some mem)
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hf : s.machine.mbarFree id .shared a (t.width / 8) = true)
    (hl : mem.load a (t.width / 8) = .ok v) :
    Interp.Loads d id acc t a s (v.setWidth t.width) := by
  obtain ⟨th, hth, _⟩ := h.thread
  have hloc := locate_shared hs hlt
  exact Interp.loads_of_mem (Interp.home_of_space hs hc _ _) hth (mem := mem)
    (by rw [hloc]; exact hm)
    (by rw [hloc]; simp [Interp.within, hv, hf]) (by rw [hloc]; exact hl)

/-- **A store to shared memory**, by such an access, ends if the memory allows it. -/
theorem stores_shared (h : InCall s id fr rest) {acc : Access} (hs : acc.space = some .shared)
    (hc : acc.cluster = false) (hv : acc.var = none) {t : DataType} {a : Nat} {mem mem' : Mem}
    {w : BitVec (8 * (t.width / 8))} (hm : s.machine.shared? id.cta = some mem)
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hf : s.machine.mbarFree id .shared a (t.width / 8) = true)
    (hst : mem.store a (t.width / 8) w = .ok mem') : Interp.Stores d id acc t a s := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨hal, r, hreg, _, _, hw⟩ := Mem.store_inv hst
  have hloc := locate_shared hs hlt
  exact Interp.stores_of_mem (Interp.home_of_space hs hc _ _) hth (mem := mem)
    (by rw [hloc]; exact hm)
    (by rw [hloc]; simp [Interp.within, hv, hf]) (by rw [hloc]; exact hal)
    (by rw [hloc]; exact hreg) hw

/-- The state after such a store: the shared memory of the CTA is the memory with the
value stored. -/
theorem storeAt_shared (h : InCall s id fr rest) {acc : Access} (hs : acc.space = some .shared)
    (hc : acc.cluster = false) (hv : acc.var = none) {t : DataType} {a : Nat}
    {v : BitVec t.width} {mem mem' : Mem}
    (hm : s.machine.shared? id.cta = some mem)
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hf : s.machine.mbarFree id .shared a (t.width / 8) = true)
    (hst : mem.store a (t.width / 8) (v.setWidth _) = .ok mem') :
    Interp.storeAt id acc t a v s = Step.withShared id mem' s := by
  obtain ⟨th, hth, _⟩ := h.thread
  have hloc := locate_shared hs hlt
  unfold Interp.storeAt Interp.storeBytesAt
  rw [Interp.home_of_space hs hc, hloc]
  have hm' : s.machine.mem? id .shared = some mem := hm
  simp only [hth, hm', Interp.within, hf, Bool.true_and, hv, hst, ↓reduceIte]
  rfl

variable {st : LStmt Form}

/-- **A step that stores to shared memory and goes on.** The thread is in the same call,
one position further; the shared memory of its CTA is the memory with the value stored;
and what `Kept` lists is as it was in the state with that memory. -/
theorem step_store_shared (h : InCall s id fr rest) (hat : At m id s st d) {acc : Access}
    (hs : acc.space = some .shared) (hc : acc.cluster = false) (hv : acc.var = none)
    {t : DataType} {a : Nat}
    {v : BitVec t.width} {mem mem' : Mem} (hm : s.machine.shared? id.cta = some mem)
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hf : s.machine.mbarFree id .shared a (t.width / 8) = true)
    (hst : mem.store a (t.width / 8) (v.setWidth _) = .ok mem')
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.storeAt id acc t a v (Step.enter id s)))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id fr.advance rest ∧
      s'.machine.shared? id.cta = some mem' ∧ Kept id (Step.withShared id mem' s) s' := by
  have hm0 : (Step.enter id s).machine.shared? id.cta = some mem := by
    rw [shared?_enter]; exact hm
  have he : Interp.storeAt id acc t a v (Step.enter id s) =
      Step.enter id (Step.withShared id mem' s) := by
    rw [enter_withShared]
    exact (h.enter (id' := id)).storeAt_shared hs hc hv hm0 hlt
      (by simp only [Step.enter, Machine.mbarFree_markStarted]; exact hf) hst
  refine ⟨_, (behaves_goNext_storeAt hat hp _).mpr rfl, ?_, ?_, ?_⟩
  · rw [he]; exact ((h.withShared mem').enter).goNext
  · rw [he, goNext_eq, shared?_onThread, shared?_enter]
    exact shared?_withShared hm
  · rw [he]; exact (kept_enter _).trans (kept_goNext _)

end InCall

/-- A step that keeps what `Kept` lists keeps the shared memory of every CTA. -/
theorem Kept.shared_of {s s' : Exec} {id' : ThreadId} (k : Kept id' s s') {c : Nat} {mem : Mem}
    (h : s.machine.shared? c = some mem) : s'.machine.shared? c = some mem :=
  (k.shared c).trans h

end Step

end PTX
