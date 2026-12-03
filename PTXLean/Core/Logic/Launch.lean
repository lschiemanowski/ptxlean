module

public import PTXLean.Core.Logic.After

/-!
# Logic: memory in a launch

The laws of `Logic/Memory.lean` say what a load or a store does once the access is located:
which memory, which offset, inside which variable. A statement about a kernel says
something simpler: the launch was given these arguments, and global memory holds these
values. This file goes from the one to the other, for a thread in a call
(`Step.InCall`).

**The start.** `inCall_init`: at the start of a launch every thread is in one call of the
kernel, with a frame that has just begun, and the regions it was given fit the kernel.
`globalApart_init`, `global_below_init`: global memory lies outside the windows and below
`2^bits`.

**Global memory** (`Step.GlobalApart`: no region of global memory meets a window of the
launch; it holds at the start and is kept by steps that leave global memory and the launch
alone). An address inside a region of global memory, accessed as `.global`, is in global
memory at that address (`GlobalApart.locate`), so:

* `InCall.loads_global`: a load from global memory that the memory allows loads that value;
* `InCall.stores_global`, `storeAt_global`: a store that the memory allows ends, and the
  state afterwards is the state with global memory replaced by the memory with the value
  stored;
* `InCall.step_store_global`: a step that stores to global memory and goes on. The thread
  is in the same call one position further; global memory is the memory with the value
  stored; and the rest of what `Kept` lists is as it was.
* `InCall.step_store_global_setDest`: the same for a step that stores and then writes a
  register, as an atomic operation does.
* `InCall.loads_global_of`, `stores_global_of`, `storeAt_global_of`: the three laws above
  for any access that names global memory and no variable, whatever else it says.
* `GlobalApart.store`: after a store, global memory is still apart from the windows, so
  these laws hold for the next step too.

**The parameters of a kernel.** `InCall.addr?_param`: a parameter of the kernel that has
a place is in parameter memory at that place. `InCall.loads_param`: loading it gives the
bytes of its argument.

Not here: accesses to the other state spaces and through generic addresses; what a load
gives after a store (`Mem.load_store_same` and `Mem.load_store_disjoint` say it of the
memory).
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId}
  {d : Decls}

/-! ## The start of a launch -/

/-- **At the start every thread of the launch is in one call of the kernel**, with a frame
that has just begun; the regions of its frame variables fit the kernel. -/
theorem inCall_init {l : Launch} {st : Start} {M : Machine} (h : Machine.init m l st = some M)
    (hid : l.has id = true) (o : List Nat) :
    ∃ f rs, m.funcs[l.entry]? = some f ∧ Frame.fits f l.layout.windows rs = true ∧
      InCall ⟨M, o⟩ id (Frame.new l.entry rs) [] := by
  have hs := Machine.isSome_thread?_init h id
  rw [hid] at hs
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨f, rs, hf, hfit, hfr⟩ := Machine.fits_init h ht
  exact ⟨f, rs, hf, hfit, t, ht, hfr⟩

/-! ## Global memory -/

/-- **Global memory lies outside the windows of the launch**: no region of it meets one. -/
def GlobalApart (s : Exec) : Prop :=
  ∀ r ∈ s.machine.global.regions, ∀ v ∈ s.machine.launch.layout.windows.all,
    (⟨v.base, v.size⟩ : Placement).disjoint ⟨r.base, r.size⟩ = true

theorem globalApart_init {l : Launch} {st : Start} {M : Machine}
    (h : Machine.init m l st = some M) (o : List Nat) : GlobalApart ⟨M, o⟩ := by
  intro r hr v hv
  have hm := Machine.memOk_init h
  simp only [Start.memOk, Bool.and_eq_true, List.all_eq_true] at hm
  have hr' : r ∈ st.global.regions := by
    rw [← (Machine.global_init h).1]; exact hr
  have hv' : v ∈ l.layout.windows.all := by
    rw [← Machine.launch_init h]; exact hv
  exact (hm.1.2 r hr').2 v hv'

/-- At the start global memory lies below `2^bits`, where `bits` is the address size. -/
theorem global_below_init {l : Launch} {st : Start} {M : Machine}
    (h : Machine.init m l st = some M) :
    ∀ r ∈ M.global.regions, r.base + r.size ≤ 2 ^ m.config.addressSize.bits := by
  intro r hr
  have hm := Machine.memOk_init h
  simp only [Start.memOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  have hr' : r ∈ st.global.regions := by
    rw [← (Machine.global_init h).1]; exact hr
  exact (hm.1.2 r hr').1

theorem GlobalApart.kept {s s' : Exec} (h : GlobalApart s) (k : Kept id s s') :
    GlobalApart s' := by
  unfold GlobalApart
  rw [k.global, k.launch]
  exact h

/-- **Global memory is still apart from the windows after a store to it**: a store moves
no region. -/
theorem GlobalApart.store {s : Exec} (h : GlobalApart s) {a n : Nat} {v : BitVec (8 * n)}
    {g' : Mem} (hst : s.machine.global.store a n v = .ok g') :
    GlobalApart { s with machine := { s.machine with global := g' } } := by
  intro r hr w hw
  obtain ⟨r0, hr0, hb, hsz⟩ := Mem.store_regions hst r hr
  rw [hb, hsz]
  exact h r0 hr0 w hw

/-- **An address inside a region of global memory, accessed as `.global`, is in global
memory at that address.** -/
theorem GlobalApart.locate {s : Exec} (h : GlobalApart s) {r : Region}
    (hr : r ∈ s.machine.global.regions) {a n : Nat} (hc : r.covers a n = true) (hn : 0 < n) :
    Interp.locate { space := some .global } a s = (.global, a) := by
  have hd := h r hr s.machine.launch.layout.windows.param (by simp [Windows.all])
  simp only [Placement.disjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
  simp only [Region.covers, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hnot : s.machine.launch.layout.windows.param.contains a = false := by
    simp only [Window.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [Interp.locate, Windows.route, hnot]

/-- The same for every access that names global memory, whatever else it says. -/
theorem GlobalApart.locate_of {s : Exec} (h : GlobalApart s) {acc : Access}
    (hs : acc.space = some .global) {r : Region} (hr : r ∈ s.machine.global.regions)
    {a n : Nat} (hc : r.covers a n = true) (hn : 0 < n) :
    Interp.locate acc a s = (.global, a) := by
  have := h.locate hr hc hn
  unfold Interp.locate at this ⊢
  rw [hs]
  exact this

namespace InCall

variable {s : Exec} {fr : Frame} {rest : List Frame}

/-- **A load from global memory**, by an access that names global memory and no variable. -/
theorem loads_global_of (h : InCall s id fr rest) (ha : GlobalApart s) {acc : Access}
    (hs : acc.space = some .global) (hv : acc.var = none) {t : DataType} {a : Nat}
    {v : BitVec (8 * (t.width / 8))} (hn : 0 < t.width / 8)
    (hl : s.machine.global.load a (t.width / 8) = .ok v) :
    Interp.Loads d id acc t a s (v.setWidth t.width) := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨_, r, hr, hc, _⟩ := Mem.load_inv hl
  have hloc := ha.locate_of hs hr hc hn
  exact Interp.loads_of_mem (Interp.home_of_not_shared (by rw [hloc]; exact fun e => nomatch e)) hth
    (mem := s.machine.global) (by rw [hloc]; rfl)
    (by rw [hloc]; simp [Interp.within, hv]) (by rw [hloc]; exact hl)

/-- **A store to global memory**, by such an access. -/
theorem stores_global_of (h : InCall s id fr rest) (ha : GlobalApart s) {acc : Access}
    (hs : acc.space = some .global) (hv : acc.var = none) {t : DataType} {a : Nat}
    {w : BitVec (8 * (t.width / 8))} {g' : Mem} (hn : 0 < t.width / 8)
    (hst : s.machine.global.store a (t.width / 8) w = .ok g') :
    Interp.Stores d id acc t a s := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨hal, r, hreg, hr, hc, hw⟩ := Mem.store_inv hst
  have hloc := ha.locate_of hs hr hc hn
  exact Interp.stores_of_mem (Interp.home_of_not_shared (by rw [hloc]; exact fun e => nomatch e)) hth
    (mem := s.machine.global) (by rw [hloc]; rfl)
    (by rw [hloc]; simp [Interp.within, hv]) (by rw [hloc]; exact hal)
    (by rw [hloc]; exact hreg) hw

/-- The state after such a store. -/
theorem storeAt_global_of (h : InCall s id fr rest) (ha : GlobalApart s) {acc : Access}
    (hs : acc.space = some .global) (hv : acc.var = none) {t : DataType} {a : Nat}
    {v : BitVec t.width} {g' : Mem} (hn : 0 < t.width / 8)
    (hst : s.machine.global.store a (t.width / 8) (v.setWidth _) = .ok g') :
    Interp.storeAt id acc t a v s = { s with machine := { s.machine with global := g' } } := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨_, r, _, hr, hc, _⟩ := Mem.store_inv hst
  have hloc := ha.locate_of hs hr hc hn
  have hh : Interp.home acc a id s = id :=
    Interp.home_of_not_shared (by rw [hloc]; exact fun e => nomatch e)
  unfold Interp.storeAt Interp.storeBytesAt
  rw [hh, hloc]
  have hm : s.machine.mem? id .global = some s.machine.global := rfl
  simp only [hth, hm, Interp.within, Machine.mbarFree_global, Bool.true_and, hv, hst,
    ↓reduceIte]
  rfl

/-- **A load from global memory that the memory allows loads that value.** -/
theorem loads_global (h : InCall s id fr rest) (ha : GlobalApart s) {t : DataType} {a : Nat}
    {v : BitVec (8 * (t.width / 8))} (hn : 0 < t.width / 8)
    (hl : s.machine.global.load a (t.width / 8) = .ok v) :
    Interp.Loads d id { space := some .global } t a s (v.setWidth t.width) := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨_, r, hr, hc, _⟩ := Mem.load_inv hl
  have hloc := ha.locate hr hc hn
  exact Interp.loads_of_mem (Interp.home_of_not_shared (by rw [hloc]; exact fun e => nomatch e)) hth
    (mem := s.machine.global) (by rw [hloc]; rfl)
    (by rw [hloc]; simp [Interp.within]) (by rw [hloc]; exact hl)

/-- **A store to global memory that the memory allows ends.** -/
theorem stores_global (h : InCall s id fr rest) (ha : GlobalApart s) {t : DataType} {a : Nat}
    {w : BitVec (8 * (t.width / 8))} {g' : Mem} (hn : 0 < t.width / 8)
    (hst : s.machine.global.store a (t.width / 8) w = .ok g') :
    Interp.Stores d id { space := some .global } t a s := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨hal, r, hreg, hr, hc, hw⟩ := Mem.store_inv hst
  have hloc := ha.locate hr hc hn
  exact Interp.stores_of_mem (Interp.home_of_not_shared (by rw [hloc]; exact fun e => nomatch e)) hth
    (mem := s.machine.global) (by rw [hloc]; rfl)
    (by rw [hloc]; simp [Interp.within]) (by rw [hloc]; exact hal)
    (by rw [hloc]; exact hreg) hw

/-- The state after such a store: global memory is the memory with the value stored. -/
theorem storeAt_global (h : InCall s id fr rest) (ha : GlobalApart s) {t : DataType} {a : Nat}
    {v : BitVec t.width} {g' : Mem} (hn : 0 < t.width / 8)
    (hst : s.machine.global.store a (t.width / 8) (v.setWidth _) = .ok g') :
    Interp.storeAt id { space := some .global } t a v s =
      { s with machine := { s.machine with global := g' } } := by
  obtain ⟨th, hth, _⟩ := h.thread
  obtain ⟨_, r, _, hr, hc, _⟩ := Mem.store_inv hst
  have hloc := ha.locate hr hc hn
  have hh : Interp.home { space := some .global } a id s = id :=
    Interp.home_of_not_shared (by rw [hloc]; exact fun e => nomatch e)
  unfold Interp.storeAt Interp.storeBytesAt
  rw [hh, hloc]
  have hm : s.machine.mem? id .global = some s.machine.global := rfl
  simp only [hth, hm, Interp.within, Machine.mbarFree_global, Bool.true_and, hst, ↓reduceIte]
  rfl

end InCall

/-- A state with global memory replaced has the threads it had. -/
theorem InCall.withGlobal {s : Exec} {fr : Frame} {rest : List Frame}
    (h : InCall s id fr rest) (g : Mem) :
    InCall { s with machine := { s.machine with global := g } } id fr rest := h

/-- **A step that stores to global memory and goes on.** The thread is in the same call,
one position further; global memory is the memory with the value stored; and everything
else is as it was. -/
theorem InCall.step_store_global {s : Exec} {fr : Frame} {rest : List Frame}
    {st : LStmt Form} (h : InCall s id fr rest) (ha : GlobalApart s) (hat : At m id s st d)
    {t : DataType} {a : Nat} {v : BitVec t.width} {g' : Mem} (hn : 0 < t.width / 8)
    (hst : s.machine.global.store a (t.width / 8) (v.setWidth _) = .ok g')
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.storeAt id { space := some .global } t a v (Step.enter id s)))) :
    ∃ s', Behaves sem m id s (.ok s') ∧ InCall s' id fr.advance rest ∧
      s'.machine.global = g' ∧
      Kept id { s with machine := { s.machine with global := g' } } s' := by
  have he : Interp.storeAt id { space := some .global } t a v (Step.enter id s) =
      Step.enter id { s with machine := { s.machine with global := g' } } :=
    (h.enter (id' := id)).storeAt_global (ha.kept (kept_enter (id := id) (id' := id) s)) hn hst
  refine ⟨_, (behaves_goNext_storeAt hat hp _).mpr rfl, ?_, ?_, ?_⟩
  · rw [he]; exact ((h.withGlobal g').enter).goNext
  · rw [he]; simp [goNext_eq]
  · rw [he]; exact (kept_enter _).trans (kept_goNext _)

/-- **A step that stores to global memory, sets a register and goes on**, as an atomic
operation does with the new value and the old one. The thread is in the same call, with
the register written, one position further; global memory is the memory with the value
stored; and the rest of what `Kept` lists is as it was. -/
theorem InCall.step_store_global_setDest {s : Exec} {fr : Frame} {rest : List Frame}
    {st : LStmt Form} (h : InCall s id fr rest) (ha : GlobalApart s) (hat : At m id s st d)
    {acc : Access} (hs : acc.space = some .global) (hv : acc.var = none)
    {t : DataType} {a : Nat} {v : BitVec t.width} {g' : Mem} (hn : 0 < t.width / 8)
    (hst : s.machine.global.store a (t.width / 8) (v.setWidth _) = .ok g')
    {t' : DataType} {r : RegRef} {w : BitVec t'.width}
    (hp : Interp.Behaves d id (program sem st) (Step.enter id s)
      (.ok (.next, Interp.setDest id t' (.reg r none) w
        (Interp.storeAt id acc t a v (Step.enter id s))))) :
    ∃ s', Behaves sem m id s (.ok s') ∧
      InCall s' id ((fr.writeReg r (t'.widen _ w)).advance) rest ∧
      s'.machine.global = g' ∧
      Kept id { s with machine := { s.machine with global := g' } } s' := by
  have he : Interp.storeAt id acc t a v (Step.enter id s) =
      Step.enter id { s with machine := { s.machine with global := g' } } :=
    (h.enter (id' := id)).storeAt_global_of
      (ha.kept (kept_enter (id := id) (id' := id) s)) hs hv hn hst
  rw [he] at hp
  have h2 := ((h.withGlobal g').enter (id' := id)).setDest_reg t' r w
  obtain ⟨th, hth, _⟩ := h2.thread
  refine ⟨_, (behaves_goNext hat hp hth _).mpr rfl, h2.goNext, ?_, ?_⟩
  · simp [goNext_eq, global_setDest]
  · exact ((kept_enter _).trans (kept_setDest _ _ _ _)).trans (kept_goNext _)

/-! ## The parameters of a kernel -/

namespace InCall

variable {s : Exec} {fr : Frame} {rest : List Frame}

/-- **A parameter of the kernel that has a place is in parameter memory at that place**:
a `.param` variable of the function the launch entered, without a region in the frame. -/
theorem addr?_param (h : InCall s id fr rest) {v : VarRef} {place : Placement}
    (hsp : v.space = .param) (hsc : v.scope = .function)
    (hentry : fr.func = s.machine.launch.entry) (hfr : fr.addr? v.idx = none)
    (hpl : s.machine.launch.params[v.idx]? = some (some place)) :
    s.machine.addr? id v = some (.param, place.offset) := by
  obtain ⟨th, h1, h2⟩ := h
  obtain ⟨scope, idx, space⟩ := v
  simp only at hsp hsc hfr hpl
  subst hsp hsc
  simp [Machine.addr?, h1, Thread.top?, h2, hfr, hentry, hpl]

/-- **Loading a kernel parameter gives the bytes of its argument.** The variable is in
parameter memory at `place`, parameter memory has a region there with the bytes, and the
type has their size. -/
theorem loads_param (h : InCall s id fr rest) {v : VarRef} {place : Placement}
    {bytes : Array (BitVec 8)} {t : DataType}
    (haddr : s.machine.addr? id v = some (.param, place.offset))
    (hreg : ({ base := place.offset, bytes, writable := false } : Region) ∈
      s.machine.param.regions)
    (hwf : s.machine.param.WellFormed) (hpos : ∀ y ∈ s.machine.param.regions, 0 < y.size)
    (hsize : bytes.size = t.width / 8) (hal : place.offset % (t.width / 8) = 0)
    (hlt : place.offset < 2 ^ s.machine.launch.layout.windows.spaceBits) :
    Interp.Loads d id { space := some .param, var := some v } t place.offset s
      ((Mem.ofBytes (t.width / 8) bytes.toList).setWidth t.width) := by
  obtain ⟨th, hth, _⟩ := h.thread
  have hn : 0 < t.width / 8 := by
    have := hpos _ hreg
    simpa [Region.size, hsize] using this
  have hloc : Interp.locate { space := some .param, var := some v } place.offset s =
      (.param, place.offset) := by
    simp [Interp.locate, Windows.route, Nat.mod_eq_of_lt hlt]
  have hcov : ({ base := place.offset, bytes, writable := false } : Region).covers
      place.offset (t.width / 8) = true := by
    simp [Region.covers, Region.size, hsize]
  have hfind := Mem.find?_base_of_mem hwf hpos hreg
  refine Interp.loads_of_mem (Interp.home_of_space rfl rfl _ _) hth (mem := s.machine.param)
    (by rw [hloc]; rfl) ?_ ?_
  · rw [hloc]
    simp only [Interp.within, Machine.mbarFree_param, Bool.true_and, haddr]
    simp only at hfind
    simp [hfind, hcov]
  · rw [hloc]
    simp only [Mem.load, Mem.aligned, hal, beq_self_eq_true, ↓reduceIte]
    rw [Mem.readBytes_of_mem hwf hreg hcov hn, Mem.known_of_mem hwf hreg hcov hn rfl]
    have := Region.read_all { base := place.offset, bytes, writable := false }
    simp only [Region.size, hsize] at this
    simp [Except.map, this]

end InCall

end Step

end PTX
