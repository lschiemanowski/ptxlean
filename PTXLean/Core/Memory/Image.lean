module

public import PTXLean.Core.Memory.Lemmas
public import PTXLean.Core.Memory.Layout

/-!
# The initial memory of a module: laws

What a successful `Layout.image` guarantees:

* `Layout.admissible_of_image`: the layout is admissible.
* `Layout.image_global`, `Layout.image_const`: every `.global` and `.const` variable the
  module defines that has storage (`Layout.statics`) has a region at its address, of the
  size of its placement, holding its initial bytes; writable for `.global`, read-only for
  `.const`.
* `Layout.image_global_only`, `Layout.image_const_only`: and there is no other region.
* `Layout.image_wellFormed`: no two regions overlap.
* `Layout.size_of_admissible`: the size of a placement is the size the declaration gives.

And about storage:

* `Layout.isSome_addr?_of_placesNamed`: a static variable an instruction names has an
  address, in a layout that gives storage to the variables its function names.
* `LModule.mem_reach_self`: the functions a kernel can reach include the kernel.
* `Layout.addr?_module_none`: a variable without a place has no address.
-/

@[expose] public section

namespace PTX

universe u

namespace Mem

theorem regions_alloc {m m' : Mem} {r : Region} (h : m.alloc r = some m') :
    m'.regions = m.regions ++ [r] := by
  unfold alloc at h
  split at h
  · cases h
  · cases h; rfl

theorem wellFormed_alloc {m m' : Mem} {r : Region} (hm : m.WellFormed)
    (h : m.alloc r = some m') : m'.WellFormed := by
  have hr := regions_alloc h
  unfold alloc at h
  split at h
  · cases h
  · rename_i hno
    unfold WellFormed at *
    rw [hr, List.pairwise_append]
    refine ⟨hm, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hno
    exact hno a ha

theorem regions_allocAll {rs : List Region} : ∀ {m m' : Mem}, m.allocAll rs = some m' →
    m'.regions = m.regions ++ rs := by
  induction rs with
  | nil => intro m m' h; simp [allocAll] at h; simp [h]
  | cons r rs ih =>
    intro m m' h
    simp only [allocAll, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    rw [ih h2, regions_alloc h1, List.append_assoc]; rfl

/-- Allocating gives no byte a value and takes none away. -/
theorem vague_alloc {m m' : Mem} {r : Region} (h : m.alloc r = some m') : m'.vague = m.vague := by
  unfold alloc at h
  split at h
  · cases h
  · cases h; rfl

theorem vague_allocAll {rs : List Region} : ∀ {m m' : Mem}, m.allocAll rs = some m' →
    m'.vague = m.vague := by
  induction rs with
  | nil => intro m m' h; simp [allocAll] at h; simp [h]
  | cons r rs ih =>
    intro m m' h
    simp only [allocAll, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    rw [ih h2, vague_alloc h1]

theorem wellFormed_allocAll {rs : List Region} : ∀ {m m' : Mem}, m.WellFormed →
    m.allocAll rs = some m' → m'.WellFormed := by
  induction rs with
  | nil => intro m m' hm h; simp [allocAll] at h; exact h ▸ hm
  | cons r rs ih =>
    intro m m' hm h
    simp only [allocAll, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    exact ih (wellFormed_alloc hm h1) h2

end Mem

namespace Layout

variable {Form : Type u}

private theorem mem_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys →
      (∀ x ∈ l, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ l, f x = some y) := by
  intro l
  induction l with
  | nil => intro ys h; simp at h; subst h; simp
  | cons a l ih =>
    intro ys h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := ih bs hbs
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp, hb⟩
      · obtain ⟨y, hy, hf⟩ := ih1 x hx
        exact ⟨y, by simp [hy], hf⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, by simp, hb⟩
      · obtain ⟨x, hx, hf⟩ := ih2 y hy
        exact ⟨x, by simp [hx], hf⟩

/-- The initial bytes of a variable fill its placement. -/
theorem size_initBytes (l : Layout) (s : Static) (bytes : Array (BitVec 8))
    (h : l.initBytes s = some bytes) : bytes.size = s.place.size := by
  simp only [initBytes, Option.bind_eq_some_iff] at h
  obtain ⟨values, _, h⟩ := h
  split at h
  · rename_i hle
    cases h
    simp only [List.size_toArray, List.length_append, List.length_replicate]
    omega
  · cases h

/-- The regions of a state space are those of the variables the module defines there. -/
theorem mem_regions (l : Layout) (m : LModule Form) (space : StateSpace) (w : Bool)
    (rs : List Region) (h : l.regions m space w = some rs) :
    (∀ s ∈ l.statics m, s.var.space = space → s.var.decl.linkage ≠ .extern →
      ∃ bytes, l.initBytes s = some bytes ∧
        ({ base := s.place.offset, bytes, writable := w } : Region) ∈ rs) ∧
    (∀ r ∈ rs, ∃ s ∈ l.statics m, ∃ bytes, s.var.space = space ∧
      s.var.decl.linkage ≠ .extern ∧ l.initBytes s = some bytes ∧
        r = { base := s.place.offset, bytes, writable := w }) := by
  obtain ⟨h1, h2⟩ := mem_of_mapM _ _ _ h
  constructor
  · intro s hs hsp hd
    obtain ⟨r, hr, hf⟩ := h1 s (by simp [List.mem_filter, hs, hsp, hd])
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨bytes, hb, rfl⟩ := hf
    exact ⟨bytes, hb, hr⟩
  · intro r hr
    obtain ⟨s, hs, hf⟩ := h2 r hr
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hs
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨bytes, hb, rfl⟩ := hf
    exact ⟨s, hs.1, bytes, hs.2.1, hs.2.2, hb, rfl⟩

private theorem image_eq (l : Layout) (m : LModule Form) (img : Image)
    (h : l.image m = some img) :
    l.admissible m = true ∧
    ∃ g c, l.regions m .global true = some g ∧ l.regions m .const false = some c ∧
      Mem.allocAll {} g = some img.global ∧ Mem.allocAll {} c = some img.const := by
  unfold image at h
  split at h
  · rename_i ha
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, c, hc, gm, hgm, cm, hcm, rfl⟩ := h
    exact ⟨ha, g, c, hg, hc, hgm, hcm⟩
  · cases h

/-- Only an admissible layout gives an image. -/
theorem admissible_of_image (l : Layout) (m : LModule Form) (img : Image)
    (h : l.image m = some img) : l.admissible m = true :=
  (image_eq l m img h).1

/-- Every `.global` variable the module defines has a writable region at its address, of
the size of its placement, holding its initial bytes. -/
theorem image_global (l : Layout) (m : LModule Form) (img : Image) (h : l.image m = some img)
    (s : Static) (hs : s ∈ l.statics m) (hsp : s.var.space = .global)
    (hd : s.var.decl.linkage ≠ .extern) :
    ∃ bytes, l.initBytes s = some bytes ∧ bytes.size = s.place.size ∧
      ({ base := s.place.offset, bytes, writable := true } : Region) ∈ img.global.regions := by
  obtain ⟨_, g, c, hg, _, hgm, _⟩ := image_eq l m img h
  obtain ⟨bytes, hb, hr⟩ := (mem_regions l m _ _ g hg).1 s hs hsp hd
  refine ⟨bytes, hb, size_initBytes l s bytes hb, ?_⟩
  rw [Mem.regions_allocAll hgm]; simpa using hr

/-- Every `.const` variable the module defines has a read-only region at its address, of
the size of its placement, holding its initial bytes. -/
theorem image_const (l : Layout) (m : LModule Form) (img : Image) (h : l.image m = some img)
    (s : Static) (hs : s ∈ l.statics m) (hsp : s.var.space = .const)
    (hd : s.var.decl.linkage ≠ .extern) :
    ∃ bytes, l.initBytes s = some bytes ∧ bytes.size = s.place.size ∧
      ({ base := s.place.offset, bytes, writable := false } : Region) ∈ img.const.regions := by
  obtain ⟨_, g, c, _, hc, _, hcm⟩ := image_eq l m img h
  obtain ⟨bytes, hb, hr⟩ := (mem_regions l m _ _ c hc).1 s hs hsp hd
  refine ⟨bytes, hb, size_initBytes l s bytes hb, ?_⟩
  rw [Mem.regions_allocAll hcm]; simpa using hr

/-- Global memory holds nothing but the `.global` variables the module defines. -/
theorem image_global_only (l : Layout) (m : LModule Form) (img : Image)
    (h : l.image m = some img) (r : Region) (hr : r ∈ img.global.regions) :
    ∃ s ∈ l.statics m, ∃ bytes, s.var.space = .global ∧ s.var.decl.linkage ≠ .extern ∧
      l.initBytes s = some bytes ∧ r = { base := s.place.offset, bytes, writable := true } := by
  obtain ⟨_, g, c, hg, _, hgm, _⟩ := image_eq l m img h
  rw [Mem.regions_allocAll hgm] at hr
  exact (mem_regions l m _ _ g hg).2 r (by simpa using hr)

/-- Constant memory holds nothing but the `.const` variables the module defines. -/
theorem image_const_only (l : Layout) (m : LModule Form) (img : Image)
    (h : l.image m = some img) (r : Region) (hr : r ∈ img.const.regions) :
    ∃ s ∈ l.statics m, ∃ bytes, s.var.space = .const ∧ s.var.decl.linkage ≠ .extern ∧
      l.initBytes s = some bytes ∧ r = { base := s.place.offset, bytes, writable := false } := by
  obtain ⟨_, g, c, _, hc, _, hcm⟩ := image_eq l m img h
  rw [Mem.regions_allocAll hcm] at hr
  exact (mem_regions l m _ _ c hc).2 r (by simpa using hr)

/-- No two regions of the image overlap. -/
theorem image_wellFormed (l : Layout) (m : LModule Form) (img : Image)
    (h : l.image m = some img) : img.global.WellFormed ∧ img.const.WellFormed := by
  obtain ⟨_, g, c, _, _, hgm, hcm⟩ := image_eq l m img h
  have h0 : (({} : Mem)).WellFormed := List.Pairwise.nil
  exact ⟨Mem.wellFormed_allocAll h0 hgm, Mem.wellFormed_allocAll h0 hcm⟩

/-- In an admissible layout a placement has the size the declaration gives. -/
theorem size_of_admissible (l : Layout) (m : LModule Form) (h : l.admissible m = true)
    (s : Static) (hs : s ∈ l.statics m) (n : Nat) (hn : s.var.size? = some n) :
    s.place.size = n := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true] at h
  have hp := h.1.2 s hs
  simp only [placedOk, hn, Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1.1

/-- A static variable an instruction names has an address, in a layout that gives storage
to the named variables. -/
theorem isSome_addr?_of_placesNamed (l : Layout) (m : LModule Form) {fns : List Nat}
    (h : l.placesNamed m fns = true) {i : Nat} (hi : i ∈ fns) {f : LFunction Form}
    (hf : m.funcs[i]? = some f) {s : LStmt Form} (hs : s ∈ f.body.getD [])
    {v : VarRef} (hv : v ∈ namedStatics s) : (l.addr? (some i) v).isSome = true := by
  simp only [placesNamed, List.all_eq_true] at h
  exact h i hi s (by simpa [hf] using hs) v hv

/-- A module-scope variable the layout leaves without a place has no address. -/
theorem addr?_module_none (l : Layout) (fn : Option Nat) (ref : VarRef)
    (hs : ref.scope = .module) (h : l.vars[ref.idx]?.bind id = none) :
    l.addr? fn ref = none := by
  simp [addr?, hs, h]

end Layout

namespace LModule

variable {Form : Type u}

private theorem mem_go (m : LModule Form) (fn : Nat) :
    ∀ (fuel : Nat) (acc : List Nat), fn ∈ acc → fn ∈ reach.go m fuel acc
  | 0, _, h => h
  | fuel + 1, acc, h => by
    unfold reach.go
    simp only
    split
    · exact h
    · exact mem_go m fn fuel _ (List.mem_eraseDups.mpr (List.mem_append_left _ h))

/-- A function reaches itself. -/
theorem mem_reach_self (m : LModule Form) (fn : Nat) : fn ∈ m.reach fn :=
  mem_go m fn _ _ (List.mem_singleton.mpr rfl)

end LModule

end PTX
