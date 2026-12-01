module

public import PTXLean.Core.Memory.Lemmas

/-!
# Memory: an access and its region

An access is defined if its bytes lie inside one region (`Memory/Basic.lean`). These laws
go between the two ways of saying it: that a load or a store ends, and that there is a
region of the memory with these bytes.

* `Mem.region?_of_mem`, `Mem.readBytes_of_mem`: in well-formed memory, an access that lies
  inside a region of the memory falls in that region, and reads its bytes.
* `Mem.find?_base_of_mem`: the region that starts at an address is the one that is there,
  if no region is empty.
* `Mem.load_inv`, `Mem.store_inv`: a load that ends is aligned and reads the bytes of a
  region that covers it; a store that ends is aligned and falls in a writable region.
* `Region.read_all`: the bytes of a whole region are its contents.

They are what a statement about a launch is turned into what the laws of `ld` and `st`
ask for (`Logic/Launch.lean`).
-/

@[expose] public section

namespace PTX

/-- Two elements of a list whose elements are related in pairs are the same element or
related, one way or the other. -/
theorem pairwise_cases {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => by cases ha
  | x :: l, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (.inl (h.1 _ hb'))
    · exact .inr (.inr (h.1 _ ha'))
    · exact pairwise_cases h.2 ha' hb'

/-- The first element with a property is the only element with it. -/
theorem find?_eq_some_of_unique {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l → p x = true → (∀ y ∈ l, p y = true → y = x) →
      l.find? p = some x
  | [], _, hx, _, _ => by cases hx
  | y :: l, x, hx, hp, hu => by
    by_cases hy : p y = true
    · have := hu y List.mem_cons_self hy
      subst this
      exact List.find?_cons_of_pos (l := l) hy
    · rw [List.find?_cons_of_neg (l := l) hy]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hp hy
      · exact find?_eq_some_of_unique hx' hp fun z hz => hu z (List.mem_cons_of_mem _ hz)

namespace Region

/-- The bytes of a whole region are its contents. -/
theorem read_all (r : Region) : r.read r.base r.size = r.bytes.toList := by
  apply List.ext_getElem
  · simp [read, size]
  · intro i h1 h2
    simp only [read, List.length_map, List.length_range] at h1
    simp [read, get, size] at h1 ⊢
    simp [h1]

end Region

namespace Mem

/-- **In well-formed memory an access that lies inside a region of the memory falls in
that region.** -/
theorem region?_of_mem {m : Mem} (hwf : m.WellFormed) {r : Region} (hr : r ∈ m.regions)
    {a n : Nat} (hc : r.covers a n = true) (hn : 0 < n) : m.region? a n = some r := by
  refine find?_eq_some_of_unique hr hc fun y hy hcy => ?_
  simp only [Region.covers, Bool.and_eq_true, decide_eq_true_eq] at hc hcy
  rcases pairwise_cases hwf hy hr with e | h | h
  · exact e
  · simp only [Region.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    omega
  · simp only [Region.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    omega

/-- Such an access reads the bytes of the region. -/
theorem readBytes_of_mem {m : Mem} (hwf : m.WellFormed) {r : Region} (hr : r ∈ m.regions)
    {a n : Nat} (hc : r.covers a n = true) (hn : 0 < n) :
    m.readBytes a n = .ok (r.read a n) := by
  simp [readBytes, region?_of_mem hwf hr hc hn]

/-- In well-formed memory without empty regions, the region that starts at an address is
the one that is there. -/
theorem find?_base_of_mem {m : Mem} (hwf : m.WellFormed) (hpos : ∀ y ∈ m.regions, 0 < y.size)
    {r : Region} (hr : r ∈ m.regions) : m.regions.find? (·.base == r.base) = some r := by
  refine find?_eq_some_of_unique hr (by simp) fun y hy hb => ?_
  have hb' : y.base = r.base := by simpa using hb
  have h1 := hpos y hy
  have h2 := hpos r hr
  rcases pairwise_cases hwf hy hr with e | h | h
  · exact e
  · simp only [Region.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    omega
  · simp only [Region.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    omega

/-- **A load that ends** is aligned and reads the bytes of a region that covers it. -/
theorem load_inv {m : Mem} {a n : Nat} {v : BitVec (8 * n)} (h : m.load a n = .ok v) :
    aligned a n = true ∧
      ∃ r, r ∈ m.regions ∧ r.covers a n = true ∧ v = ofBytes n (r.read a n) := by
  unfold load at h
  split at h
  · rename_i hal
    refine ⟨hal, ?_⟩
    unfold readBytes region? at h
    cases hf : m.regions.find? (·.covers a n) with
    | none => simp [hf, Except.map] at h
    | some r =>
      simp only [hf, Except.map, Except.ok.injEq] at h
      have hc := List.find?_some (p := fun x : Region => x.covers a n) hf
      exact ⟨r, List.mem_of_find?_eq_some hf, hc, h.symm⟩
  · cases h

/-- **A store that ends** is aligned and falls in a writable region. -/
theorem store_inv {m m' : Mem} {a n : Nat} {v : BitVec (8 * n)} (h : m.store a n v = .ok m') :
    aligned a n = true ∧
      ∃ r, m.region? a n = some r ∧ r ∈ m.regions ∧ r.covers a n = true ∧ r.writable = true := by
  unfold store at h
  split at h
  · rename_i hal
    refine ⟨hal, ?_⟩
    unfold writeBytes at h
    rw [length_toBytes] at h
    cases hf : m.region? a n with
    | none => simp [hf] at h
    | some r =>
      simp only [hf] at h
      split at h
      · rename_i hw
        have hf' : m.regions.find? (fun x : Region => x.covers a n) = some r := hf
        have hc := List.find?_some (p := fun x : Region => x.covers a n) hf'
        exact ⟨r, rfl, List.mem_of_find?_eq_some hf', hc, hw⟩
      · cases h
  · cases h

end Mem

end PTX
