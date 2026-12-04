module

public import PTXLean.Core.Machine.Basic
public import PTXLean.Core.Machine.Special
public import PTXLean.Core.Memory
public import PTXLean.Core.Thread

/-!
# The machine: laws

What clients may assume about positions:

* `Dim3.coord_index`, `Dim3.index_coord`: linear index and coordinates determine each
  other, so every thread of a CTA has its own `%tid` and every CTA its own `%ctaid`
  (`Launch.tid_inj`, `Launch.ctaid_inj`).
* `Launch.tid_lt`, `Launch.ctaid_lt`, `Launch.clusterCtaid_lt`, `Launch.ctarank_lt`: the
  ranges the spec guarantees (10.1, 10.6, 10.14, 10.16).
* `Launch.ctaid_eq`: `%ctaid` is `%clusterid` times the cluster dimensions plus
  `%cluster_ctaid`.
* `Launch.ctaOfRank_ctarank`, `Launch.ctarank_ctaOfRank`, `Launch.clusterid_ctaOfRank`:
  the CTAs of a cluster are found by rank.
* `Launch.warp_lane`, `Launch.lane_lt`: a thread is its warp and its lane.

About special registers:

* `Launch.isSome_sreg?`: a register computed from the position always has a value.
* `Launch.positionValue_lt`: and the register holds that value in full.
* `Launch.sreg?_varying`: one that changes over time has none here.
* `Launch.envValue_sameCluster`, `Launch.envValue_launch`: a register set per cluster has
  one value in a cluster, and one set for the launch one value.
* `Launch.valueOk_of_envValue`: a register the environment sets has a value of the form
  the spec promises.
* `Launch.inCluster_of_inSpace`: the `.shared` space of a CTA is inside the shared memory
  of its cluster.

About the state:

* `Machine.thread?_setThread_same`, `Machine.thread?_setThread_of_ne`: replacing a thread
  changes that thread and no other; the memories of the machine and of the CTAs stay.
* `Machine.shared?_setShared_same`, `Machine.shared?_setShared_of_ne`,
  `Machine.thread?_setShared`: the same for shared memory.
* `Machine.mem?_setMem_same`, `Machine.mem?_setMem_of_ne`: and for memory by state space.

About the life of a CTA:

* `Machine.ctaStarted_init`, `Machine.sharedOwner?_init`: at the start no CTA has started,
  and a CTA reaches no shared memory but its own.
* `Machine.ctaLive_of_sharedOwner?`: another CTA is reached only between its first step
  and its exit.
* `Machine.ctaStarted_markStarted_same` and the laws next to it: marking a CTA as started
  changes nothing else, and replacing a thread or a memory does not change the mark.

And about the start:

* `Machine.launch_init`, `Machine.admissible_of_init`: a machine starts only from an
  admissible launch, and keeps it.
* `Machine.global_init`, `Machine.holds_init`: global and constant memory are those the
  launch begins with, and hold the variables of the module.
* `Layout.holds_image`, `Layout.holds_allocAll`: the memory right after loading is one a
  launch can begin with, also with the host's buffers added.
* `Machine.length_ctas_init`, `Machine.isSome_thread?_init`: it has exactly the threads of
  the launch.
* `Machine.thread_init`: every thread is in one call of the kernel, at its first
  instruction, with no register written.
* `Machine.wellFormed_init`: every memory is well formed.
* `Machine.memOk_init`, `Machine.fits_init`: the memory supplied is what the module and
  the launch call for, and the regions of the frame variables fit the kernel.
* `Machine.param_init`, `Start.paramRegions_get`, `Start.paramRegions_length`: parameter
  memory is one region for each kernel parameter, at its place, holding its argument.
* `Launch.inScope_of_admissible`, `Launch.hasSemantics_of_admissible`: the floor of the
  model holds of all the code of a launched module;
* `Launch.paramsOk_of_admissible`, `Launch.paramsOk_get`, `Launch.wellFormed_of_admissible`:
  the place of a kernel parameter has the size and the alignment of its declaration and
  lies in the parameter window, and the windows are well formed.
-/

@[expose] public section

namespace PTX

universe u

/-! ## Positions -/

namespace Dim3

theorem contains_iff {d p : Dim3} :
    d.contains p = true ↔ p.x < d.x ∧ p.y < d.y ∧ p.z < d.z := by
  simp [contains, and_assoc]

theorem positive_iff {d : Dim3} : d.positive = true ↔ 0 < d.x ∧ 0 < d.y ∧ 0 < d.z := by
  simp [positive, and_assoc]

theorem divisibleBy_iff {d c : Dim3} :
    d.divisibleBy c = true ↔ d.x % c.x = 0 ∧ d.y % c.y = 0 ∧ d.z % c.z = 0 := by
  simp [divisibleBy, and_assoc]

@[simp] theorem coord_x (d : Dim3) (i : Nat) : (d.coord i).x = i % d.x := rfl
@[simp] theorem coord_y (d : Dim3) (i : Nat) : (d.coord i).y = i / d.x % d.y := rfl
@[simp] theorem coord_z (d : Dim3) (i : Nat) : (d.coord i).z = i / d.x / d.y := rfl

theorem pos_of_lt_count {d : Dim3} {i : Nat} (h : i < d.count) :
    0 < d.x ∧ 0 < d.y ∧ 0 < d.z := by
  unfold count at h
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;>
    (intro h0; simp [h0] at h)

/-- The linear index of a position inside a shape is below the number of positions. -/
theorem index_lt_count {d p : Dim3} (h : d.contains p = true) : d.index p < d.count := by
  obtain ⟨hx, hy, hz⟩ := contains_iff.mp h
  unfold index count
  have h1 : p.y + d.y * p.z < d.y * d.z := by
    have : d.y * (p.z + 1) ≤ d.y * d.z := Nat.mul_le_mul_left _ hz
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have h2 : d.x * (p.y + d.y * p.z + 1) ≤ d.x * (d.y * d.z) := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_add, Nat.mul_one] at h2
  rw [Nat.mul_assoc]
  omega

/-- The position of the linear index of a position is that position. -/
theorem coord_index {d p : Dim3} (h : d.contains p = true) : d.coord (d.index p) = p := by
  obtain ⟨hx, hy, hz⟩ := contains_iff.mp h
  have hdx : 0 < d.x := by omega
  have hdy : 0 < d.y := by omega
  unfold coord index
  have h1 : (p.x + d.x * (p.y + d.y * p.z)) % d.x = p.x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h2 : (p.x + d.x * (p.y + d.y * p.z)) / d.x = p.y + d.y * p.z := by
    rw [Nat.add_mul_div_left _ _ hdx, Nat.div_eq_of_lt hx, Nat.zero_add]
  have h3 : (p.y + d.y * p.z) % d.y = p.y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  have h4 : (p.y + d.y * p.z) / d.y = p.z := by
    rw [Nat.add_mul_div_left _ _ hdy, Nat.div_eq_of_lt hy, Nat.zero_add]
  rw [h1, h2, h3, h4]

/-- The linear index of the position of a linear index is that index. -/
theorem index_coord (d : Dim3) (i : Nat) : d.index (d.coord i) = i := by
  unfold index
  simp only [coord_x, coord_y, coord_z]
  have h1 := Nat.mod_add_div (i / d.x) d.y
  have h2 := Nat.mod_add_div i d.x
  rw [h1, h2]

/-- The position of a linear index below the number of positions is inside the shape. -/
theorem contains_coord {d : Dim3} {i : Nat} (h : i < d.count) : d.contains (d.coord i) = true := by
  obtain ⟨hx, hy, hz⟩ := pos_of_lt_count h
  refine contains_iff.mpr ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, ?_⟩
  unfold count at h
  simp only [coord_z]
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hx hy)]
  rw [Nat.mul_comm]
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

end Dim3

namespace Launch

/-- `%tid` of a thread of the launch is inside the block (10.1). -/
theorem tid_lt (l : Launch) {t : Nat} (h : t < l.block.count) :
    l.block.contains (l.tid t) = true := Dim3.contains_coord h

/-- `%ctaid` of a CTA of the launch is inside the grid (10.6). -/
theorem ctaid_lt (l : Launch) {c : Nat} (h : c < l.grid.count) :
    l.grid.contains (l.ctaid c) = true := Dim3.contains_coord h

/-- Two threads with the same `%tid` are the same thread, and so for CTAs and `%ctaid`. -/
theorem tid_inj (l : Launch) {s t : Nat} (h : l.tid s = l.tid t) : s = t := by
  have h1 := Dim3.index_coord l.block s
  have h2 := Dim3.index_coord l.block t
  unfold tid at h
  rw [← h1, ← h2, h]

theorem ctaid_inj (l : Launch) {a b : Nat} (h : l.ctaid a = l.ctaid b) : a = b := by
  have h1 := Dim3.index_coord l.grid a
  have h2 := Dim3.index_coord l.grid b
  unfold ctaid at h
  rw [← h1, ← h2, h]

/-- `%cluster_ctaid` is inside the cluster (10.14). -/
theorem clusterCtaid_lt (l : Launch) (c : Nat) (h : l.clusterDim.positive = true) :
    l.clusterDim.contains (l.clusterCtaid c) = true := by
  obtain ⟨hx, hy, hz⟩ := Dim3.positive_iff.mp h
  exact Dim3.contains_iff.mpr ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, Nat.mod_lt _ hz⟩

/-- `%cluster_ctarank` is below `%cluster_nctarank` (10.16). -/
theorem ctarank_lt (l : Launch) (c : Nat) (h : l.clusterDim.positive = true) :
    l.ctarank c < l.nctarank := Dim3.index_lt_count (l.clusterCtaid_lt c h)

/-- `%ctaid` is `%clusterid` times the cluster dimensions plus `%cluster_ctaid`. -/
theorem ctaid_eq (l : Launch) (c : Nat) :
    ((l.clusterid c).mul l.clusterDim).add (l.clusterCtaid c) = l.ctaid c := by
  simp only [clusterid, clusterCtaid, Dim3.mul, Dim3.add, Dim3.div, Dim3.mod]
  have hx := Nat.div_add_mod (l.ctaid c).x l.clusterDim.x
  have hy := Nat.div_add_mod (l.ctaid c).y l.clusterDim.y
  have hz := Nat.div_add_mod (l.ctaid c).z l.clusterDim.z
  rw [Nat.mul_comm] at hx hy hz
  rw [hx, hy, hz]

/-- The CTA with the rank of a CTA in its cluster is that CTA. -/
theorem ctaOfRank_ctarank (l : Launch) (c : Nat) (h : l.clusterDim.positive = true) :
    l.ctaOfRank c (l.ctarank c) = c := by
  unfold ctaOfRank ctarank
  rw [Dim3.coord_index (l.clusterCtaid_lt c h), ctaid_eq]
  exact Dim3.index_coord l.grid c

/-- A whole number of clusters: a place in a cluster, in a cluster of the grid, is a CTA
of the grid. -/
private theorem lt_of_div {g c q s : Nat} (hd : g % c = 0) (hq : q < g / c)
    (hs : s < c) : q * c + s < g := by
  have h1 : (q + 1) * c ≤ g / c * c := Nat.mul_le_mul_right _ hq
  have h2 : g / c * c = g := by
    have := Nat.div_add_mod g c
    rw [hd, Nat.add_zero, Nat.mul_comm] at this
    exact this
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem div_of_lt {c q s : Nat} (hs : s < c) : (q * c + s) / c = q := by
  have hc : 0 < c := by omega
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hs, Nat.zero_add]

private theorem mod_of_lt {c q s : Nat} (hs : s < c) : (q * c + s) % c = s := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- `%ctaid` of the CTA with a rank in the cluster of `c`. -/
theorem ctaid_ctaOfRank (l : Launch) {c r : Nat}
    (hd : l.grid.divisibleBy l.clusterDim = true) (hc : c < l.grid.count)
    (hr : r < l.nctarank) :
    l.ctaid (l.ctaOfRank c r) =
      ((l.clusterid c).mul l.clusterDim).add (l.clusterDim.coord r) := by
  obtain ⟨dx, dy, dz⟩ := Dim3.divisibleBy_iff.mp hd
  obtain ⟨cx, cy, cz⟩ := Dim3.contains_iff.mp (Dim3.contains_coord hc)
  obtain ⟨rx, ry, rz⟩ := Dim3.contains_iff.mp (Dim3.contains_coord hr)
  unfold ctaid ctaOfRank
  apply Dim3.coord_index
  refine Dim3.contains_iff.mpr ⟨lt_of_div dx ?_ rx, lt_of_div dy ?_ ry, lt_of_div dz ?_ rz⟩
  · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dx) cx
  · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dy) cy
  · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dz) cz

/-- The CTA with a rank in the cluster of `c` is a CTA of the grid. -/
theorem ctaOfRank_lt (l : Launch) {c r : Nat}
    (hd : l.grid.divisibleBy l.clusterDim = true) (hc : c < l.grid.count)
    (hr : r < l.nctarank) : l.ctaOfRank c r < l.grid.count := by
  obtain ⟨dx, dy, dz⟩ := Dim3.divisibleBy_iff.mp hd
  obtain ⟨cx, cy, cz⟩ := Dim3.contains_iff.mp (Dim3.contains_coord hc)
  obtain ⟨rx, ry, rz⟩ := Dim3.contains_iff.mp (Dim3.contains_coord hr)
  unfold ctaOfRank
  apply Dim3.index_lt_count
  refine Dim3.contains_iff.mpr ⟨lt_of_div dx ?_ rx, lt_of_div dy ?_ ry, lt_of_div dz ?_ rz⟩
  · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dx) cx
  · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dy) cy
  · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dz) cz

/-- The CTA with a rank in the cluster of `c` is in the same cluster. -/
theorem clusterid_ctaOfRank (l : Launch) {c r : Nat}
    (hd : l.grid.divisibleBy l.clusterDim = true) (hc : c < l.grid.count)
    (hr : r < l.nctarank) : l.clusterid (l.ctaOfRank c r) = l.clusterid c := by
  obtain ⟨rx, ry, rz⟩ := Dim3.contains_iff.mp (Dim3.contains_coord hr)
  rw [clusterid, ctaid_ctaOfRank l hd hc hr]
  simp only [Dim3.div, Dim3.add, Dim3.mul, div_of_lt rx, div_of_lt ry, div_of_lt rz]

/-- The CTA with a rank in the cluster of `c` has that rank. -/
theorem ctarank_ctaOfRank (l : Launch) {c r : Nat}
    (hd : l.grid.divisibleBy l.clusterDim = true) (hc : c < l.grid.count)
    (hr : r < l.nctarank) : l.ctarank (l.ctaOfRank c r) = r := by
  obtain ⟨rx, ry, rz⟩ := Dim3.contains_iff.mp (Dim3.contains_coord hr)
  rw [ctarank, clusterCtaid, ctaid_ctaOfRank l hd hc hr]
  simp only [Dim3.mod, Dim3.add, Dim3.mul, mod_of_lt rx, mod_of_lt ry, mod_of_lt rz]
  exact Dim3.index_coord l.clusterDim r

/-- The lane of a thread is below the warp size (10.3). -/
theorem lane_lt (t : Nat) : lane t < warpSize := Nat.mod_lt _ (by decide)

/-- A thread is its warp and its lane. -/
theorem warp_lane (t : Nat) : warp t * warpSize + lane t = t := by
  unfold warp lane
  rw [Nat.mul_comm]
  exact Nat.div_add_mod t warpSize

/-! ## Special registers -/

/-- A register computed from the launch and the position always has a value. -/
theorem isSome_sreg? (l : Launch) (id : ThreadId) (r : SpecialReg) (h : r.source = .position) :
    (l.sreg? id r).isSome = true := by
  cases r <;> simp_all [sreg?, sregComps, positionValue, SpecialReg.source]

/-- A register whose value changes over time has no value in the launch. -/
theorem sreg?_varying (l : Launch) (id : ThreadId) (r : SpecialReg) (h : r.source = .varying) :
    l.sreg? id r = none := by
  simp [sreg?, sregComps, h]

end Launch

/-! ## The state -/

theorem getElem?_modifyAt_same {α : Type u} (l : List α) (i : Nat) (f : α → α) :
    (modifyAt l i f)[i]? = l[i]?.map f := by
  unfold modifyAt
  cases h : l[i]? with
  | none => simp [h]
  | some a =>
    have hi := (List.getElem?_eq_some_iff.mp h).1
    simp [hi]

theorem getElem?_modifyAt_of_ne {α : Type u} (l : List α) {i j : Nat} (f : α → α) (h : i ≠ j) :
    (modifyAt l i f)[j]? = l[j]? := by
  unfold modifyAt
  cases l[i]? with
  | none => rfl
  | some a => simp [h]

/-- Two modifications of a list commute if the two functions do. -/
theorem modifyAt_comm {α : Type u} (l : List α) (i j : Nat) (f g : α → α)
    (h : ∀ a, f (g a) = g (f a)) :
    modifyAt (modifyAt l i f) j g = modifyAt (modifyAt l j g) i f := by
  apply List.ext_getElem?
  intro k
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi; subst hj
    have hfg : g ∘ f = f ∘ g := funext fun a => (h a).symm
    rw [getElem?_modifyAt_same, getElem?_modifyAt_same, getElem?_modifyAt_same,
      getElem?_modifyAt_same, Option.map_map, Option.map_map, hfg]
  · subst hi
    rw [getElem?_modifyAt_of_ne _ _ hj, getElem?_modifyAt_same, getElem?_modifyAt_same,
      getElem?_modifyAt_of_ne _ _ hj]
  · subst hj
    rw [getElem?_modifyAt_same, getElem?_modifyAt_of_ne _ _ hi, getElem?_modifyAt_of_ne _ _ hi,
      getElem?_modifyAt_same]
  · rw [getElem?_modifyAt_of_ne _ _ hj, getElem?_modifyAt_of_ne _ _ hi,
      getElem?_modifyAt_of_ne _ _ hi, getElem?_modifyAt_of_ne _ _ hj]

@[simp] theorem length_modifyAt {α : Type u} (l : List α) (i : Nat) (f : α → α) :
    (modifyAt l i f).length = l.length := by
  unfold modifyAt
  cases l[i]? <;> simp

namespace Machine

variable {Form : Type u}

@[simp] theorem launch_setThread (M : Machine) (id : ThreadId) (t : Thread) :
    (M.setThread id t).launch = M.launch := rfl
@[simp] theorem global_setThread (M : Machine) (id : ThreadId) (t : Thread) :
    (M.setThread id t).global = M.global := rfl
@[simp] theorem const_setThread (M : Machine) (id : ThreadId) (t : Thread) :
    (M.setThread id t).const = M.const := rfl
@[simp] theorem param_setThread (M : Machine) (id : ThreadId) (t : Thread) :
    (M.setThread id t).param = M.param := rfl
@[simp] theorem launch_setShared (M : Machine) (c : Nat) (mem : Mem) :
    (M.setShared c mem).launch = M.launch := rfl
@[simp] theorem global_setShared (M : Machine) (c : Nat) (mem : Mem) :
    (M.setShared c mem).global = M.global := rfl
@[simp] theorem const_setShared (M : Machine) (c : Nat) (mem : Mem) :
    (M.setShared c mem).const = M.const := rfl
@[simp] theorem param_setShared (M : Machine) (c : Nat) (mem : Mem) :
    (M.setShared c mem).param = M.param := rfl

/-- A thread that was replaced is the new one. -/
theorem thread?_setThread_same (M : Machine) (id : ThreadId) (t : Thread)
    (h : (M.thread? id).isSome = true) : (M.setThread id t).thread? id = some t := by
  unfold thread? at h ⊢
  simp only [setThread, getElem?_modifyAt_same]
  cases hc : M.ctas[id.cta]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_some, Option.isSome_iff_exists] at h
    obtain ⟨t0, ht0⟩ := h
    have hi := (List.getElem?_eq_some_iff.mp ht0).1
    simp [hi]

/-- Replacing a thread leaves every other thread as it is. -/
theorem thread?_setThread_of_ne (M : Machine) {id id' : ThreadId} (t : Thread) (h : id ≠ id') :
    (M.setThread id t).thread? id' = M.thread? id' := by
  unfold thread?
  simp only [setThread]
  by_cases hc : id.cta = id'.cta
  · have ht : id.thread ≠ id'.thread := by
      intro e; apply h; cases id; cases id'; simp_all
    rw [← hc, getElem?_modifyAt_same]
    cases M.ctas[id.cta]? with
    | none => rfl
    | some c => simp [ht]
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- Replacing a thread leaves the shared memory of every CTA as it is. -/
@[simp] theorem shared?_setThread (M : Machine) (id : ThreadId) (t : Thread) (c : Nat) :
    (M.setThread id t).shared? c = M.shared? c := by
  unfold shared?
  simp only [setThread]
  by_cases hc : id.cta = c
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[id.cta]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- The shared memory of a CTA that was replaced is the new one. -/
theorem shared?_setShared_same (M : Machine) (c : Nat) (mem : Mem)
    (h : (M.shared? c).isSome = true) : (M.setShared c mem).shared? c = some mem := by
  unfold shared? at h ⊢
  simp only [setShared, getElem?_modifyAt_same]
  cases hc : M.ctas[c]? with
  | none => simp [hc] at h
  | some x => rfl

/-- Replacing the shared memory of a CTA leaves that of every other as it is. -/
theorem shared?_setShared_of_ne (M : Machine) {c c' : Nat} (mem : Mem) (h : c ≠ c') :
    (M.setShared c mem).shared? c' = M.shared? c' := by
  unfold shared?
  simp only [setShared]
  rw [getElem?_modifyAt_of_ne _ _ h]

/-- Replacing the shared memory of a CTA leaves every thread as it is. -/
@[simp] theorem thread?_setShared (M : Machine) (c : Nat) (mem : Mem) (id : ThreadId) :
    (M.setShared c mem).thread? id = M.thread? id := by
  unfold thread?
  simp only [setShared]
  by_cases hc : c = id.cta
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[id.cta]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- Replacing memory leaves the launch record as it is. -/
@[simp] theorem launch_setMem (M : Machine) (id : ThreadId) (s : StateSpace) (mem : Mem) :
    (M.setMem id s mem).launch = M.launch := by
  cases s <;> simp only [setMem] <;> first | rfl | (cases M.thread? id <;> rfl)

/-- Replacing memory for one thread leaves the state of every other thread as it is. -/
theorem thread?_setMem_of_ne (M : Machine) {id id' : ThreadId} (s : StateSpace) (mem : Mem)
    (h : id ≠ id') : (M.setMem id s mem).thread? id' = M.thread? id' := by
  cases s <;> simp only [setMem] <;> first
    | rfl
    | exact thread?_setShared M id.cta mem id'
    | (cases M.thread? id with
       | none => rfl
       | some t => exact thread?_setThread_of_ne M _ h)

/-- The memory of a state space that was replaced is the new one. -/
theorem mem?_setMem_same (M : Machine) (id : ThreadId) (s : StateSpace) (mem : Mem)
    (h : (M.mem? id s).isSome = true) : (M.setMem id s mem).mem? id s = some mem := by
  cases s <;> simp only [mem?, setMem] at h ⊢
  all_goals first
    | rfl
    | exact shared?_setShared_same M id.cta mem h
    | simp at h
    | skip
  cases ht : M.thread? id with
  | none => simp [ht] at h
  | some t =>
    simp only
    rw [thread?_setThread_same M id _ (by simp [ht])]
    rfl

/-- Replacing the memory of one state space leaves that of every other as it is, for
every thread. -/
theorem mem?_setMem_of_ne (M : Machine) (id id' : ThreadId) {s s' : StateSpace} (mem : Mem)
    (h : s ≠ s') : (M.setMem id s mem).mem? id' s' = M.mem? id' s' := by
  cases s <;> cases s' <;> simp only [mem?, setMem, ne_eq, not_true_eq_false] at h ⊢ <;>
    first
      | rfl
      | exact thread?_setShared M id.cta mem id' ▸ rfl
      | (cases M.thread? id <;> simp)
      | skip

/-- Replacing the shared memory of a CTA leaves that of every other CTA as it is. -/
theorem mem?_setMem_shared_of_ne (M : Machine) {id id' : ThreadId} (mem : Mem)
    (h : id.cta ≠ id'.cta) : (M.setMem id .shared mem).mem? id' .shared = M.mem? id' .shared :=
  shared?_setShared_of_ne M mem h

/-- Replacing the local memory of a thread leaves that of every other thread as it is. -/
theorem mem?_setMem_local_of_ne (M : Machine) {id id' : ThreadId} (mem : Mem) (h : id ≠ id') :
    (M.setMem id .local mem).mem? id' .local = M.mem? id' .local := by
  simp only [mem?, setMem]
  cases M.thread? id with
  | none => rfl
  | some t => simp only; rw [thread?_setThread_of_ne M _ h]

/-! ## The start -/

/-- Where a list is mapped with a function that may have no value, and all of it has one:
the result has the same length, and each element is the value for its place. -/
theorem getElem?_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys →
      ys.length = l.length ∧ ∀ i : Nat, ys[i]? = l[i]?.bind f := by
  intro l
  induction l with
  | nil => intro ys h; simp at h; subst h; simp
  | cons a l ih =>
    intro ys h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := ih bs hbs
    refine ⟨by simp [ih1], ?_⟩
    intro i
    cases i with
    | zero => simp [hb]
    | succ i => simpa using ih2 i

private theorem init_eq {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) :
    M.launch = l ∧ l.admissible m = true ∧ s.memOk l.layout m = true ∧
    M.global = s.global ∧ M.const = s.const ∧
    ∃ f, m.funcs[l.entry]? = some f ∧
      (∃ rs, s.paramRegions l f = some rs ∧ Mem.allocAll {} rs = some M.param) ∧
      (List.range l.grid.count).mapM (fun i =>
        initCta m l i (s.shared.getD i []) (s.frames.getD i [])) = some M.ctas := by
  unfold init at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, ctas, hctas, rfl⟩ := h
      exact ⟨rfl, hc.1.1.1, hc.1.1.2, rfl, rfl, f, hf, hp, hctas⟩
    · cases h

private theorem initCta_eq {m : LModule Form} {l : Launch} {i : Nat} {sh : List Region}
    {fr : List (List (Option Region))} {c : Cta} (h : initCta m l i sh fr = some c) :
    fr.length = l.block.count ∧ Mem.allocAll {} sh = some c.shared ∧
      fr.mapM (fun rs => ({} : Thread).push m l.entry l.layout.windows rs) = some c.threads ∧
      c.started = false := by
  unfold initCta at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨shm, hsh, ts, hts, rfl⟩ := h
    exact ⟨hc.2, hsh, hts, rfl⟩
  · cases h

/-- The machine keeps the launch it started from. -/
theorem launch_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) : M.launch = l := (init_eq h).1

/-- A machine starts only from an admissible launch. -/
theorem admissible_of_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) : l.admissible m = true := (init_eq h).2.1

/-- Global and constant memory are those the launch begins with: a launch sees what was
there before it. -/
theorem global_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) : M.global = s.global ∧ M.const = s.const :=
  ⟨(init_eq h).2.2.2.1, (init_eq h).2.2.2.2.1⟩

/-- The memory a launch begins with is what the module and the launch call for. -/
theorem memOk_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) : s.memOk l.layout m = true := (init_eq h).2.2.1

/-- Parameter memory at the start is the regions of the kernel parameters, each holding
its argument (`Start.paramRegions`). -/
theorem param_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) :
    ∃ f rs, m.funcs[l.entry]? = some f ∧ s.paramRegions l f = some rs ∧ M.param.regions = rs := by
  obtain ⟨_, _, _, _, _, f, hf, ⟨rs, hrs, ha⟩, _⟩ := init_eq h
  exact ⟨f, rs, hf, hrs, by simpa using Mem.regions_allocAll ha⟩

/-- Global and constant memory hold the variables the module defines. -/
theorem holds_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) :
    l.layout.holds m .global true M.global = true ∧
      l.layout.holds m .const false M.const = true := by
  obtain ⟨_, _, hm, hg, hc, _⟩ := init_eq h
  simp only [Start.memOk, Bool.and_eq_true] at hm
  rw [hg, hc]
  exact ⟨hm.1.1.1.2, hm.1.1.2⟩

/-- The machine has the CTAs of the grid. -/
theorem length_ctas_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) : M.ctas.length = l.grid.count := by
  obtain ⟨_, _, _, _, _, f, _, _, hctas⟩ := init_eq h
  simpa using (getElem?_of_mapM _ _ _ hctas).1

private theorem cta_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) {i : Nat} {c : Cta} (hc : M.ctas[i]? = some c) :
    initCta m l i (s.shared.getD i []) (s.frames.getD i []) = some c := by
  obtain ⟨_, _, _, _, _, f, _, _, hctas⟩ := init_eq h
  have := (getElem?_of_mapM _ _ _ hctas).2 i
  rw [hc] at this
  cases hr : (List.range l.grid.count)[i]? with
  | none => simp [hr] at this
  | some j =>
    obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp hr
    simp only [List.getElem_range] at hj
    subst hj
    simpa [hr] using this.symm

/-- Every CTA has the threads of the block. -/
theorem length_threads_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) {i : Nat} {c : Cta} (hc : M.ctas[i]? = some c) :
    c.threads.length = l.block.count := by
  obtain ⟨hlen, _, hts, _⟩ := initCta_eq (cta_init h hc)
  rw [(getElem?_of_mapM _ _ _ hts).1, hlen]

/-- The machine has exactly the threads of the launch. -/
theorem isSome_thread?_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) (id : ThreadId) : (M.thread? id).isSome = l.has id := by
  have hn := length_ctas_init h
  unfold thread? Launch.has
  cases hc : M.ctas[id.cta]? with
  | none =>
    have : ¬ id.cta < l.grid.count := by
      rw [← hn]; intro hlt
      simp at hc
      omega
    simp [this]
  | some c =>
    have hlt : id.cta < l.grid.count := by
      rw [← hn]; exact (List.getElem?_eq_some_iff.mp hc).1
    have ht := length_threads_init h hc
    simp only [Option.bind_some, hlt, decide_true, Bool.true_and]
    rw [← ht]
    cases hx : c.threads[id.thread]? with
    | none =>
      have : ¬ id.thread < c.threads.length := by
        intro hlt'
        simp at hx
        omega
      simp [this]
    | some t => simp [(List.getElem?_eq_some_iff.mp hx).1]

/-- At the start every thread has just begun a call of the kernel, from nothing. -/
theorem thread_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) {id : ThreadId} {t : Thread} (ht : M.thread? id = some t) :
    ∃ rs, ({} : Thread).push m l.entry l.layout.windows rs = some t := by
  unfold thread? at ht
  cases hc : M.ctas[id.cta]? with
  | none => simp [hc] at ht
  | some c =>
    simp only [hc, Option.bind_some] at ht
    obtain ⟨_, _, hts, _⟩ := initCta_eq (cta_init h hc)
    generalize s.frames.getD id.cta [] = fr at hts
    have := (getElem?_of_mapM _ _ _ hts).2 id.thread
    rw [ht] at this
    cases hr : fr[id.thread]? with
    | none => simp [hr] at this
    | some rs => exact ⟨rs, by simpa [hr] using this.symm⟩

/-- At the start every thread is in one call of the kernel, at its first instruction,
with no register written and no carry. -/
theorem frames_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) {id : ThreadId} {t : Thread} (ht : M.thread? id = some t) :
    ∃ rs, t.frames = [Frame.new l.entry rs] ∧ t.carry = none := by
  obtain ⟨rs, hp⟩ := thread_init h ht
  obtain ⟨hf, hc, _, _⟩ := Thread.push_eq hp
  exact ⟨rs, hf, hc⟩

/-- At the start the regions of the frame variables of a thread fit the kernel. -/
theorem fits_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) {id : ThreadId} {t : Thread} (ht : M.thread? id = some t) :
    ∃ f rs, m.funcs[l.entry]? = some f ∧ Frame.fits f l.layout.windows rs = true ∧
      t.frames = [Frame.new l.entry rs] := by
  obtain ⟨rs, hp⟩ := thread_init h ht
  obtain ⟨f, hf, hfit⟩ := Thread.fits_of_push hp
  exact ⟨f, rs, hf, hfit, (Thread.push_eq hp).1⟩

/-- At the start every memory is well formed. -/
theorem wellFormed_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) :
    M.global.WellFormed ∧ M.const.WellFormed ∧ M.param.WellFormed ∧
      (∀ c mem, M.shared? c = some mem → mem.WellFormed) ∧
      ∀ id t, M.thread? id = some t → t.local.WellFormed := by
  have h0 : (({} : Mem)).WellFormed := List.Pairwise.nil
  obtain ⟨_, _, hm, hg, hc, f, _, hp, _⟩ := init_eq h
  simp only [Start.memOk, Bool.and_eq_true, decide_eq_true_eq] at hm
  refine ⟨hg ▸ hm.1.1.1.1.1, hc ▸ hm.1.1.1.1.2, ?_, ?_, ?_⟩
  · obtain ⟨rs, _, hrs⟩ := hp
    exact Mem.wellFormed_allocAll h0 hrs
  · intro c mem hm
    unfold shared? at hm
    simp only [Option.map_eq_some_iff] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    exact Mem.wellFormed_allocAll h0 (initCta_eq (cta_init h hx)).2.1
  · intro id t ht
    obtain ⟨rs, hpush⟩ := thread_init h ht
    exact Thread.wellFormed_push hpush h0

/-! ## The kernel parameters -/

/-- **The region of a kernel parameter.** Where the regions of the kernel parameters are
defined, parameter `j` has a place, an argument of the size of the place, and region `j`
holds that argument at that place. -/
theorem _root_.PTX.Start.paramRegions_get {s : Start} {l : Launch} {f : LFunction Form}
    {rs : List Region} (h : s.paramRegions l f = some rs) {j : Nat} {v : VarRef}
    (hv : f.params[j]? = some (.var v)) :
    ∃ place bytes, l.params[v.idx]? = some (some place) ∧ s.args[j]? = some bytes ∧
      bytes.size = place.size ∧
      rs[j]? = some { base := place.offset, bytes, writable := false } := by
  unfold Start.paramRegions at h
  split at h
  · rename_i hlen
    have hlen' : s.args.length = f.params.length := by simpa using hlen
    obtain ⟨hl, hget⟩ := getElem?_of_mapM _ _ _ h
    have hj : j < f.params.length := (List.getElem?_eq_some_iff.mp hv).1
    have hja : j < s.args.length := by omega
    have hz : (f.params.zip s.args)[j]? = some (ParamRef.var v, s.args[j]) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨hv, List.getElem?_eq_getElem hja⟩
    have hr := hget j
    rw [hz] at hr
    simp only [Option.bind_some] at hr
    have hjr : j < rs.length := by
      rw [hl, List.length_zip]; omega
    rw [List.getElem?_eq_getElem hjr] at hr
    cases hp : l.params[v.idx]?.bind id with
    | none => simp [hp] at hr
    | some place =>
      simp only [hp, Option.bind_some] at hr
      split at hr
      · rename_i hsz
        refine ⟨place, s.args[j], ?_, List.getElem?_eq_getElem hja, by simpa using hsz, ?_⟩
        · cases hq : l.params[v.idx]? with
          | none => simp [hq] at hp
          | some o => simp [hq] at hp; rw [hp]
        · rw [List.getElem?_eq_getElem hjr]
          exact hr
      · cases hr
  · cases h

/-- There is one region for each parameter. -/
theorem _root_.PTX.Start.paramRegions_length {s : Start} {l : Launch} {f : LFunction Form}
    {rs : List Region} (h : s.paramRegions l f = some rs) : rs.length = f.params.length := by
  unfold Start.paramRegions at h
  split at h
  · rename_i hlen
    have hlen' : s.args.length = f.params.length := by simpa using hlen
    rw [(getElem?_of_mapM _ _ _ h).1, List.length_zip]
    omega
  · cases h

/-- In an admissible launch the places of the kernel parameters fit the kernel. -/
theorem _root_.PTX.Launch.paramsOk_of_admissible {l : Launch} {m : LModule Form}
    {f : LFunction Form} (h : l.admissible m = true) (hf : m.funcs[l.entry]? = some f) :
    l.paramsOk f = true := by
  simp only [Launch.admissible, hf, Bool.and_eq_true] at h
  exact h.2.1.2

/-- In an admissible launch the module is in what the model is for: PTX 7.0 or later, and
all of its code for targets that have semantics. -/
theorem _root_.PTX.Launch.inScope_of_admissible {l : Launch} {m : LModule Form}
    (h : l.admissible m = true) : m.inScope = true := by
  unfold Launch.admissible at h
  split at h
  · simp at h
  · simp only [Bool.and_eq_true] at h
    exact h.2.1.1.1.1.2

/-- In an admissible launch every instruction stands under a target that has semantics. -/
theorem _root_.PTX.Launch.hasSemantics_of_admissible {l : Launch} {m : LModule Form}
    {f : LFunction Form} {body : List (LStmt Form)} {st : LStmt Form}
    (h : l.admissible m = true) (hf : f ∈ m.funcs) (hb : f.body = some body) (hst : st ∈ body) :
    st.config.hasSemantics = true := by
  have hs := Launch.inScope_of_admissible h
  simp only [LModule.inScope, Bool.and_eq_true, List.all_eq_true] at hs
  have := (hs.2 f hf).2 st (by simpa [hb] using hst)
  exact this

/-- In an admissible launch the windows are well formed. -/
theorem _root_.PTX.Launch.wellFormed_of_admissible {l : Launch} {m : LModule Form}
    (h : l.admissible m = true) :
    l.layout.windows.wellFormed m.config.addressSize.bits = true := by
  simp only [Launch.admissible, Bool.and_eq_true] at h
  have h1 := h.1.1.1
  simp only [Layout.admissible, Bool.and_eq_true] at h1
  exact h1.1.1.1.1.1.1.1.1

/-- **The place of a kernel parameter** is what the declaration asks for: the variable
is a parameter of the kernel, the place has its size, is at a multiple of its alignment,
and lies in the parameter window. -/
theorem _root_.PTX.Launch.paramsOk_get {l : Launch} {f : LFunction Form}
    (h : l.paramsOk f = true) {i : Nat} {v : LVar} {p : Placement}
    (hv : f.vars[i]? = some v) (hp : l.params[i]? = some (some p)) :
    f.isKernelParam i = true ∧ v.size? = some p.size ∧
      p.offset % (v.decl.alignment.getD 1) = 0 ∧
      p.offset + p.size ≤ l.layout.windows.param.size := by
  simp only [Launch.paramsOk, Bool.and_eq_true, List.all_eq_true] at h
  have hmem : ((v, i), some p) ∈ f.vars.zipIdx.zip l.params := by
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simp [List.getElem?_zipIdx, hv], hp⟩
  have := h.1.2 _ hmem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2.1.1⟩

/-! ## The life of a CTA -/

@[simp] theorem ctaStarted_setThread (M : Machine) (id : ThreadId) (t : Thread) (c : Nat) :
    (M.setThread id t).ctaStarted c = M.ctaStarted c := by
  unfold ctaStarted
  simp only [setThread]
  by_cases hc : id.cta = c
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[id.cta]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

@[simp] theorem ctaStarted_setShared (M : Machine) (c' : Nat) (mem : Mem) (c : Nat) :
    (M.setShared c' mem).ctaStarted c = M.ctaStarted c := by
  unfold ctaStarted
  simp only [setShared]
  by_cases hc : c' = c
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c']? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-! ### The `mbarrier` objects of a CTA

Replacing them leaves everything else of the machine as it is. -/

@[simp] theorem launch_setMbars (M : Machine) (c : Nat) (ms : Mbars) :
    (M.setMbars c ms).launch = M.launch := rfl
@[simp] theorem global_setMbars (M : Machine) (c : Nat) (ms : Mbars) :
    (M.setMbars c ms).global = M.global := rfl
@[simp] theorem const_setMbars (M : Machine) (c : Nat) (ms : Mbars) :
    (M.setMbars c ms).const = M.const := rfl
@[simp] theorem param_setMbars (M : Machine) (c : Nat) (ms : Mbars) :
    (M.setMbars c ms).param = M.param := rfl

@[simp] theorem thread?_setMbars (M : Machine) (c : Nat) (ms : Mbars) (id : ThreadId) :
    (M.setMbars c ms).thread? id = M.thread? id := by
  unfold thread?
  simp only [setMbars]
  by_cases hc : c = id.cta
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[id.cta]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

@[simp] theorem shared?_setMbars (M : Machine) (c : Nat) (ms : Mbars) (c' : Nat) :
    (M.setMbars c ms).shared? c' = M.shared? c' := by
  unfold shared?
  simp only [setMbars]
  by_cases hc : c = c'
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

@[simp] theorem mem?_setMbars (M : Machine) (c : Nat) (ms : Mbars) (id : ThreadId)
    (space : StateSpace) : (M.setMbars c ms).mem? id space = M.mem? id space := by
  cases space <;> simp only [mem?, shared?_setMbars, thread?_setMbars] <;> rfl

@[simp] theorem ctaStarted_setMbars (M : Machine) (c' : Nat) (ms : Mbars) (c : Nat) :
    (M.setMbars c' ms).ctaStarted c = M.ctaStarted c := by
  unfold ctaStarted
  simp only [setMbars]
  by_cases hc : c' = c
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c']? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- Replacing the state of a thread leaves the objects of every CTA as they are. -/
@[simp] theorem mbars?_setThread (M : Machine) (id : ThreadId) (t : Thread) (c : Nat) :
    (M.setThread id t).mbars? c = M.mbars? c := by
  unfold mbars?
  simp only [setThread]
  by_cases hc : id.cta = c
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[id.cta]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- Replacing the shared memory of a CTA leaves the objects of every CTA as they are. -/
@[simp] theorem mbars?_setShared (M : Machine) (c' : Nat) (mem : Mem) (c : Nat) :
    (M.setShared c' mem).mbars? c = M.mbars? c := by
  unfold mbars?
  simp only [setShared]
  by_cases hc : c' = c
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c']? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- An access to a memory other than shared memory touches no `mbarrier` object. -/
theorem mbarFree_of_ne_shared (M : Machine) (id : ThreadId) {space : StateSpace} (off n : Nat)
    (h : space ≠ .shared) : M.mbarFree id space off n = true := by
  cases space <;> first | rfl | exact absurd rfl h

@[simp] theorem mbarFree_global (M : Machine) (id : ThreadId) (off n : Nat) :
    M.mbarFree id .global off n = true := rfl
@[simp] theorem mbarFree_const (M : Machine) (id : ThreadId) (off n : Nat) :
    M.mbarFree id .const off n = true := rfl
@[simp] theorem mbarFree_param (M : Machine) (id : ThreadId) (off n : Nat) :
    M.mbarFree id .param off n = true := rfl
@[simp] theorem mbarFree_local (M : Machine) (id : ThreadId) (off n : Nat) :
    M.mbarFree id .local off n = true := rfl

/-- In a CTA without `mbarrier` objects every byte of shared memory is memory. -/
theorem mbarFree_of_empty (M : Machine) (id : ThreadId) (space : StateSpace) (off n : Nat)
    (h : M.mbars? id.cta = some {}) : M.mbarFree id space off n = true := by
  unfold mbarFree; rw [h]; cases space <;> rfl

/-- Replacing the state of a thread does not change which bytes are memory. -/
@[simp] theorem mbarFree_setThread (M : Machine) (id' : ThreadId) (t : Thread) (id : ThreadId)
    (space : StateSpace) (off n : Nat) :
    (M.setThread id' t).mbarFree id space off n = M.mbarFree id space off n := by
  unfold mbarFree; rw [mbars?_setThread]

/-- A CTA of the machine that was marked has started. -/
theorem ctaStarted_markStarted_same (M : Machine) (c : Nat) (h : c < M.ctas.length) :
    (M.markStarted c).ctaStarted c = true := by
  unfold ctaStarted markStarted
  simp only [getElem?_modifyAt_same]
  cases hc : M.ctas[c]? with
  | none => simp at hc; omega
  | some x => rfl

/-- Marking a CTA leaves the others as they are. -/
theorem ctaStarted_markStarted_of_ne (M : Machine) {c c' : Nat} (h : c ≠ c') :
    (M.markStarted c).ctaStarted c' = M.ctaStarted c' := by
  unfold ctaStarted markStarted
  simp only
  rw [getElem?_modifyAt_of_ne _ _ h]

/-- Marking a CTA does not make one exit. -/
@[simp] theorem ctaDone_markStarted (M : Machine) (c c' : Nat) :
    (M.markStarted c).ctaDone c' = M.ctaDone c' := by
  unfold ctaDone markStarted
  simp only
  by_cases hc : c = c'
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

/-- Marking a CTA leaves what its own threads see of the shared memory of the cluster:
which of the others are there does not depend on it. -/
@[simp] theorem sharedOwner?_markStarted_self (M : Machine) (c off : Nat) :
    (M.markStarted c).sharedOwner? c off = M.sharedOwner? c off := by
  have hl : (M.markStarted c).launch = M.launch := rfl
  unfold sharedOwner?
  simp only [hl]
  by_cases hc : M.launch.ctaOfRank c (M.launch.layout.windows.owner off) = c
  · simp [hc]
  · have h : (M.markStarted c).ctaLive
          (M.launch.ctaOfRank c (M.launch.layout.windows.owner off)) =
        M.ctaLive (M.launch.ctaOfRank c (M.launch.layout.windows.owner off)) := by
      unfold ctaLive
      rw [ctaStarted_markStarted_of_ne M (fun e => hc e.symm), ctaDone_markStarted]
    rw [h]

/-- Marking a CTA changes no thread and no memory. -/
@[simp] theorem thread?_markStarted (M : Machine) (c : Nat) (id : ThreadId) :
    (M.markStarted c).thread? id = M.thread? id := by
  unfold thread?
  simp only [markStarted]
  by_cases hc : c = id.cta
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[id.cta]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

@[simp] theorem shared?_markStarted (M : Machine) (c c' : Nat) :
    (M.markStarted c).shared? c' = M.shared? c' := by
  unfold shared?
  simp only [markStarted]
  by_cases hc : c = c'
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

@[simp] theorem mbars?_markStarted (M : Machine) (c c' : Nat) :
    (M.markStarted c).mbars? c' = M.mbars? c' := by
  unfold mbars?
  simp only [markStarted]
  by_cases hc : c = c'
  · subst hc
    rw [getElem?_modifyAt_same]
    cases M.ctas[c]? <;> rfl
  · rw [getElem?_modifyAt_of_ne _ _ hc]

@[simp] theorem mbarFree_markStarted (M : Machine) (c : Nat) (id : ThreadId)
    (space : StateSpace) (off n : Nat) :
    (M.markStarted c).mbarFree id space off n = M.mbarFree id space off n := by
  unfold mbarFree; rw [mbars?_markStarted]

@[simp] theorem global_markStarted (M : Machine) (c : Nat) :
    (M.markStarted c).global = M.global := rfl
@[simp] theorem const_markStarted (M : Machine) (c : Nat) :
    (M.markStarted c).const = M.const := rfl
@[simp] theorem param_markStarted (M : Machine) (c : Nat) :
    (M.markStarted c).param = M.param := rfl
@[simp] theorem launch_markStarted (M : Machine) (c : Nat) :
    (M.markStarted c).launch = M.launch := rfl

/-- Marking a CTA as started and replacing a thread commute. -/
theorem markStarted_setThread (M : Machine) (c : Nat) (id : ThreadId) (t : Thread) :
    (M.setThread id t).markStarted c = (M.markStarted c).setThread id t := by
  simp only [markStarted, setThread]
  congr 1
  exact modifyAt_comm _ _ _ _ _ (fun _ => rfl)

/-- Marking a CTA as started changes no memory a thread sees, and no place of a variable. -/
@[simp] theorem mem?_markStarted (M : Machine) (c : Nat) (id : ThreadId) (sp : StateSpace) :
    (M.markStarted c).mem? id sp = M.mem? id sp := by
  cases sp <;> simp only [mem?] <;>
    first | rfl | exact shared?_markStarted _ _ _ | rw [thread?_markStarted]

@[simp] theorem addr?_markStarted (M : Machine) (c : Nat) (id : ThreadId) (v : VarRef) :
    (M.markStarted c).addr? id v = M.addr? id v := by
  simp [addr?]

/-- Marking a CTA as started and replacing memory commute. -/
theorem markStarted_setMem (M : Machine) (c : Nat) (id : ThreadId) (sp : StateSpace) (mem : Mem) :
    (M.setMem id sp mem).markStarted c = (M.markStarted c).setMem id sp mem := by
  cases sp <;> simp only [setMem, thread?_markStarted]
  case shared =>
    simp only [markStarted, setShared]
    congr 1
    exact modifyAt_comm _ _ _ _ _ (fun _ => rfl)
  case «local» =>
    cases M.thread? id with
    | none => rfl
    | some t => exact markStarted_setThread _ _ _ _
  all_goals rfl

/-- Replacing memory does not start a CTA. -/
@[simp] theorem ctaStarted_setMem (M : Machine) (id : ThreadId) (s : StateSpace) (mem : Mem)
    (c : Nat) : (M.setMem id s mem).ctaStarted c = M.ctaStarted c := by
  cases s <;> simp only [setMem] <;> first
    | rfl
    | exact ctaStarted_setShared M id.cta mem c
    | (cases M.thread? id with
       | none => rfl
       | some t => exact ctaStarted_setThread M id _ c)

/-- At the start no CTA has started. -/
theorem ctaStarted_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) (c : Nat) : M.ctaStarted c = false := by
  unfold ctaStarted
  cases hc : M.ctas[c]? with
  | none => rfl
  | some x => exact (initCta_eq (cta_init h hc)).2.2.2

/-- At the start a CTA reaches no shared memory but its own: a program has to make sure
of its peers first (2.2.2). -/
theorem sharedOwner?_init {m : LModule Form} {l : Launch} {s : Start} {M : Machine}
    (h : init m l s = some M) {c off c' : Nat} (ho : M.sharedOwner? c off = some c') :
    c' = c := by
  unfold sharedOwner? at ho
  simp only [ctaLive, ctaStarted_init h, Bool.false_and, Bool.or_false] at ho
  split at ho
  · split at ho
    · rename_i he
      cases ho
      simpa using he
    · cases ho
  · cases ho

/-- A CTA that has not started or has exited is not reached by another. -/
theorem ctaLive_of_sharedOwner? {M : Machine} {c off c' : Nat}
    (ho : M.sharedOwner? c off = some c') (hne : c' ≠ c) : M.ctaLive c' = true := by
  unfold sharedOwner? at ho
  dsimp only at ho
  split at ho
  · split at ho
    · rename_i he
      cases ho
      simp only [Bool.or_eq_true, beq_iff_eq] at he
      rcases he with he | he
      · exact absurd he hne
      · exact he
    · cases ho
  · cases ho

end Machine

/-! ## Memory when a module is loaded -/

namespace Layout

variable {Form : Type u}

/-- A memory that holds the variables of the module still does when regions are added. -/
theorem holds_of_subset (l : Layout) (m : LModule Form) (space : StateSpace) (w : Bool)
    {mem mem' : Mem} (hsub : ∀ r ∈ mem.regions, r ∈ mem'.regions)
    (h : l.holds m space w mem = true) : l.holds m space w mem' = true := by
  simp only [holds, List.all_eq_true, List.any_eq_true] at h ⊢
  intro s hs
  obtain ⟨r, hr, hp⟩ := h s hs
  exact ⟨r, hsub r hr, hp⟩

/-- The memory right after loading holds the variables the layout places, if the module
defines them all, so it is one a first launch can begin with; and so is that memory with
the host's buffers added. A placed variable the module only declares has to be added
too. -/
theorem holds_image (l : Layout) (m : LModule Form) (img : Image) (h : l.image m = some img)
    (ho : l.ownsPlaced m = true) :
    l.holds m .global true img.global = true ∧ l.holds m .const false img.const = true := by
  simp only [ownsPlaced, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ho
  constructor
  · simp only [holds, List.all_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
      beq_iff_eq]
    intro s hs
    have hd : s.var.decl.linkage ≠ .extern := by
      rcases ho s hs.1 with h1 | h1
      · rw [hs.2] at h1; cases h1
      · exact h1
    obtain ⟨bytes, _, hsize, hr⟩ := image_global l m img h s hs.1 hs.2 hd
    exact ⟨_, hr, by simp [Region.size, hsize]⟩
  · simp only [holds, List.all_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
      beq_iff_eq]
    intro s hs
    have hd : s.var.decl.linkage ≠ .extern := by
      rcases ho s hs.1 with h1 | h1
      · rw [hs.2] at h1; cases h1
      · exact h1
    obtain ⟨bytes, _, hsize, hr⟩ := image_const l m img h s hs.1 hs.2 hd
    exact ⟨_, hr, by simp [Region.size, hsize]⟩

theorem holds_allocAll (l : Layout) (m : LModule Form) (space : StateSpace) (w : Bool)
    {mem mem' : Mem} {rs : List Region} (ha : mem.allocAll rs = some mem')
    (h : l.holds m space w mem = true) : l.holds m space w mem' = true :=
  holds_of_subset l m space w (fun r hr => by rw [Mem.regions_allocAll ha]; simp [hr]) h

end Layout

namespace Launch

variable {Form : Type u}

private theorem Dim3.lt_of_mem_toList {d : Dim3} {B : Nat} (hB : 0 < B) (hx : d.x < B)
    (hy : d.y < B) (hz : d.z < B) : ∀ c ∈ d.toList, c < B := by
  intro c hc
  simp only [Dim3.toList, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> omega

/-- A register computed from the position holds its value in full: every component is
below `2^w` for components of `w` bits. So what a thread reads is the value itself, not
the value modulo `2^w`; in particular `%cluster_ctarank` is below `%cluster_nctarank` as
the registers show them (10.16). -/
theorem positionValue_lt (l : Launch) (m : LModule Form) (h : l.admissible m = true)
    {id : ThreadId} (hid : l.has id = true) {r : SpecialReg} {cs : List Nat}
    (hv : l.positionValue id r = some cs) : ∀ c ∈ cs, c < 2 ^ r.type.base.width := by
  obtain ⟨hdyn, hd⟩ : l.dynamicShared < 2 ^ 32 ∧ l.dimsOk = true := by
    unfold admissible at h
    cases hf : m.funcs[l.entry]? with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.2, h.2.1.1.1.2⟩
  simp only [has, Bool.and_eq_true, decide_eq_true_eq] at hid
  obtain ⟨hcta, hthr⟩ := hid
  obtain ⟨htx, hty, htz⟩ := Dim3.contains_iff.mp (l.tid_lt hthr)
  obtain ⟨hcx, hcy, hcz⟩ := Dim3.contains_iff.mp (l.ctaid_lt hcta)
  have hc : l.clusterDim.positive = true ∧ l.clusterDim.count < 2 ^ 32 := by
    unfold clusterDim
    cases hcl : l.cluster with
    | none => exact ⟨rfl, by decide⟩
    | some c =>
      simp only [dimsOk, hcl, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact ⟨by simpa using hd.2.1.1, by simpa using hd.2.2⟩
  obtain ⟨hkp, hkc⟩ := hc
  have hrank := l.ctarank_lt id.cta hkp
  obtain ⟨hkx, hky, hkz⟩ := Dim3.positive_iff.mp hkp
  have hkx' : l.clusterDim.x < 2 ^ 32 := by
    have : l.clusterDim.x ≤ l.clusterDim.count := by
      unfold Dim3.count
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hky hkz)
    omega
  have hky' : l.clusterDim.y < 2 ^ 32 := by
    have : l.clusterDim.y ≤ l.clusterDim.count := by
      unfold Dim3.count
      rw [Nat.mul_comm l.clusterDim.x, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hkx hkz)
    omega
  have hkz' : l.clusterDim.z < 2 ^ 32 := by
    have : l.clusterDim.z ≤ l.clusterDim.count := by
      unfold Dim3.count
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hkx hky)
    omega
  simp only [dimsOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgp, hbp⟩, hbx⟩, hby⟩, hbz⟩, hbc⟩, hgx⟩, hgy⟩, hgz⟩, _⟩ := hd
  have hlane : lane id.thread < 32 := lane_lt _
  have hp1 : 2 ^ lane id.thread < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlane
  have hp2 : 2 ^ (lane id.thread + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hlane
  have hp0 : 0 < 2 ^ lane id.thread := Nat.pow_pos (by decide)
  have hp3 : 0 < 2 ^ (lane id.thread + 1) := Nat.pow_pos (by decide)
  have one : ∀ {v : Nat}, v < 2 ^ 32 → ∀ c ∈ [v], c < 2 ^ 32 := by
    intro v hv c hc
    simp only [List.mem_singleton] at hc
    omega
  cases r <;> simp only [positionValue, Option.some.injEq, reduceCtorEq] at hv <;> subst hv
  case tid =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact Dim3.lt_of_mem_toList (by decide) (by omega) (by omega) (by omega)
  case ntid =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact Dim3.lt_of_mem_toList (by decide) (by omega) (by omega) (by omega)
  case laneid =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one (by omega)
  case ctaid =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact Dim3.lt_of_mem_toList (by decide) (by omega) (by omega) (by omega)
  case nctaid =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact Dim3.lt_of_mem_toList (by decide) (by omega) (by omega) (by omega)
  case isExplicitCluster =>
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    show _ < 2 ^ 1
    split <;> decide
  case clusterid =>
    show ∀ c ∈ _, c < 2 ^ 32
    refine Dim3.lt_of_mem_toList (by decide) ?_ ?_ ?_ <;>
      simp only [clusterid, Dim3.div] <;>
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  case nclusterid =>
    show ∀ c ∈ _, c < 2 ^ 32
    refine Dim3.lt_of_mem_toList (by decide) ?_ ?_ ?_ <;>
      simp only [clusters, Dim3.div] <;>
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  case clusterCtaid =>
    show ∀ c ∈ _, c < 2 ^ 32
    refine Dim3.lt_of_mem_toList (by decide) ?_ ?_ ?_ <;>
      simp only [clusterCtaid, Dim3.mod] <;>
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  case clusterNctaid =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact Dim3.lt_of_mem_toList (by decide) hkx' hky' hkz'
  case clusterCtarank =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one (by unfold nctarank at hrank; omega)
  case clusterNctarank =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one hkc
  case lanemaskEq =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one hp1
  case lanemaskLt =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one (by omega)
  case lanemaskLe =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one (by omega)
  case lanemaskGe =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one (by omega)
  case lanemaskGt =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one (by omega)
  case dynamicSmemSize =>
    show ∀ c ∈ _, c < 2 ^ 32
    exact one hdyn

private theorem mem_of_lookup {r : SpecialReg} {v : Nat} :
    ∀ {t : List (SpecialReg × Nat)}, t.lookup r = some v → (r, v) ∈ t
  | [], h => by simp at h
  | (r', v') :: t, h => by
    rw [List.lookup_cons] at h
    split at h
    · next heq =>
      have hr : r = r' := by simpa using heq
      have hv : v' = v := by simpa using h
      simp [hr, hv]
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A register that is set per cluster has the same value in all CTAs of a cluster
(10.36), and so has one that is set once for the launch. -/
theorem envValue_sameCluster (l : Launch) {a b : Nat} (hc : l.sameCluster a b = true)
    {r : SpecialReg} (hr : r.scope ≠ .cta) : l.envValue a r = l.envValue b r := by
  have hi : l.clusterIndex a = l.clusterIndex b := by
    simp only [sameCluster, beq_iff_eq] at hc
    unfold clusterIndex
    rw [hc]
  unfold envValue
  cases hs : r.scope
  · rfl
  · simp only [hi]
  · exact absurd hs hr

/-- A register that is set once for the launch has the same value in every CTA. -/
theorem envValue_launch (l : Launch) (a b : Nat) {r : SpecialReg} (hr : r.scope = .launch) :
    l.envValue a r = l.envValue b r := by
  unfold envValue
  simp only [hr]

/-- The value the environment set for a register is of the form the spec promises
(`Launch.valueOk`): a machine does not show a value the register cannot have. -/
theorem valueOk_of_envValue (l : Launch) (m : LModule Form) (h : l.admissible m = true)
    {f : LFunction Form} (hf : m.funcs[l.entry]? = some f) {cta : Nat} {r : SpecialReg}
    {v : Nat} (hv : l.envValue cta r = some v) : l.valueOk f.tuning r v = true := by
  have he : l.envOk f.tuning = true := by
    unfold admissible at h
    rw [hf] at h
    simp only [Bool.and_eq_true] at h
    exact h.2.2
  simp only [envOk, Bool.and_eq_true, List.all_eq_true] at he
  obtain ⟨⟨h0, h1⟩, h2⟩ := he
  have hlist : ∀ {ts : List (List (SpecialReg × Nat))} {i : Nat}
      {P : SpecialReg × Nat → Prop},
      (∀ t ∈ ts, ∀ x ∈ t, P x ∧ l.valueOk f.tuning x.1 x.2 = true) →
      (ts[i]?).bind (·.lookup r) = some v → l.valueOk f.tuning r v = true := by
    intro ts i P hall hl
    cases ht : ts[i]? with
    | none => simp [ht] at hl
    | some t =>
      rw [ht] at hl
      exact (hall t (List.mem_of_getElem? ht) (r, v) (mem_of_lookup hl)).2
  have henv : l.env.lookup r = some v → l.valueOk f.tuning r v = true :=
    fun hl => (h0 (r, v) (mem_of_lookup hl)).2
  unfold envValue at hv
  cases hs : r.scope <;> simp only [hs] at hv
  · exact henv (by simpa using hv)
  · cases ho : (l.envCluster[l.clusterIndex cta]?).bind (·.lookup r) with
    | none => rw [ho] at hv; exact henv (by simpa using hv)
    | some x =>
      rw [ho] at hv
      have : x = v := by simpa using hv
      exact hlist h1 (this ▸ ho)
  · cases ho : (l.envCta[cta]?).bind (·.lookup r) with
    | none => rw [ho] at hv; exact henv (by simpa using hv)
    | some x =>
      rw [ho] at hv
      have : x = v := by simpa using hv
      exact hlist h2 (this ▸ ho)

/-- Every address in the `.shared` space of a CTA is in the shared memory of its cluster
(5.1.7). -/
theorem inCluster_of_inSpace (l : Launch) (m : LModule Form) (h : l.admissible m = true)
    (cta : Nat) {addr : Nat}
    (hs : l.layout.windows.inSpace .shared addr (l.ctarank cta) = true) :
    l.layout.windows.inCluster l.nctarank addr = true := by
  have hw : l.layout.windows.wellFormed m.config.addressSize.bits = true := by
    unfold admissible Layout.admissible at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1
  have hpos : l.clusterDim.positive = true := by
    unfold admissible at h
    cases hf : m.funcs[l.entry]? with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Bool.and_eq_true] at h
      have hd : l.dimsOk = true := h.2.1.1.1.2
      unfold clusterDim
      cases hc : l.cluster with
      | none => rfl
      | some c =>
        simp only [dimsOk, hc, Bool.and_eq_true] at hd
        simpa using hd.2.1.1
  exact l.layout.windows.inCluster_of_inSpace _ hw (l.ctarank_lt cta hpos) hs

end Launch

end PTX
