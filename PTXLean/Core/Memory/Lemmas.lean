module

public import PTXLean.Core.Memory.Basic
public import PTXLean.Core.Memory.Address

/-!
# Memory: laws

What clients may assume about `Mem`:

* `Mem.load_store_same`: a value that was stored is the value loaded from the same place.
* `Mem.load_store_disjoint`: a store does not change what is loaded from bytes it does not
  touch.
* `Mem.region?_isSome_writeBytes`: a store allocates and frees nothing, so the accesses
  that are defined stay the same.

The same three hold for the byte-level `readBytes` and `writeBytes`.

And about generic addresses, for well-formed windows:

* `Windows.resolve_generic`: the generic address of an offset in a window resolves to that
  space and offset.
* `Windows.aligned_generic`: an offset and its generic address are aligned alike.
* `Windows.size_le_of_wellFormed`, `Windows.param_end_le_of_wellFormed`: a window is no
  larger than a state space has addresses, and the parameter window ends below `2^bits`.
* `Windows.owner_sliceBase`, `Windows.inSpace_shared`, `Windows.inCluster_shared`: the
  shared window of a cluster is cut into slices, one per CTA.
* `Windows.inCluster_iff`, `Windows.inCluster_of_inSpace`: the shared memory of a cluster
  is the `.shared` spaces of its CTAs taken together.
* `Windows.isSome_toSpace?`: converting a generic address to a state space is defined
  exactly where the test for that space succeeds.
* `Windows.generic?_toSpace?`, `Windows.route_toSpace?`: converting back gives the generic
  address again, and an access through the converted address reads the same memory.
-/

@[expose] public section

namespace PTX

namespace Region

@[simp] theorem base_set (r : Region) (a : Nat) (b : BitVec 8) : (r.set a b).base = r.base := by
  unfold set; split <;> rfl

@[simp] theorem size_set (r : Region) (a : Nat) (b : BitVec 8) : (r.set a b).size = r.size := by
  unfold set; split <;> simp [size]

@[simp] theorem writable_set (r : Region) (a : Nat) (b : BitVec 8) :
    (r.set a b).writable = r.writable := by
  unfold set; split <;> rfl

@[simp] theorem covers_set (r : Region) (a : Nat) (b : BitVec 8) (x n : Nat) :
    (r.set a b).covers x n = r.covers x n := by
  simp [covers]

/-- Setting a byte changes that byte, if it is in the region, and no other. -/
theorem get_set (r : Region) (a x : Nat) (b : BitVec 8) :
    (r.set a b).get x = if x = a ∧ r.covers a 1 = true then b else r.get x := by
  unfold set get covers size
  by_cases ha : r.base ≤ a <;> by_cases hx : r.base ≤ x <;>
    simp only [ha, hx, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  · by_cases hxa : x = a
    · subst hxa
      by_cases hin : x - r.base < r.bytes.size
      · have : x + 1 ≤ r.base + r.bytes.size := by omega
        simp [hin, this]
      · have : ¬ x + 1 ≤ r.base + r.bytes.size := by omega
        simp [hin, this]
    · have : a - r.base ≠ x - r.base := by omega
      simp [this, hxa]
  · have : x ≠ a := by omega
    simp [this]
  · simp
  · simp

@[simp] theorem base_write (r : Region) (a : Nat) (bs : List (BitVec 8)) :
    (r.write a bs).base = r.base := by
  induction bs generalizing r a with
  | nil => rfl
  | cons b bs ih => simp [write, ih]

@[simp] theorem size_write (r : Region) (a : Nat) (bs : List (BitVec 8)) :
    (r.write a bs).size = r.size := by
  induction bs generalizing r a with
  | nil => rfl
  | cons b bs ih => simp [write, ih]

@[simp] theorem writable_write (r : Region) (a : Nat) (bs : List (BitVec 8)) :
    (r.write a bs).writable = r.writable := by
  induction bs generalizing r a with
  | nil => rfl
  | cons b bs ih => simp [write, ih]

@[simp] theorem covers_write (r : Region) (a : Nat) (bs : List (BitVec 8)) (x n : Nat) :
    (r.write a bs).covers x n = r.covers x n := by
  simp [covers]

@[simp] theorem overlaps_write_left (r s : Region) (a : Nat) (bs : List (BitVec 8)) :
    (r.write a bs).overlaps s = r.overlaps s := by
  simp [overlaps]

@[simp] theorem overlaps_write_right (r s : Region) (a : Nat) (bs : List (BitVec 8)) :
    s.overlaps (r.write a bs) = s.overlaps r := by
  simp [overlaps]

/-- After a write inside the region, the bytes written are there and the others are as
before. -/
theorem get_write (r : Region) (a x : Nat) (bs : List (BitVec 8))
    (h : r.covers a bs.length = true) :
    (r.write a bs).get x = if a ≤ x ∧ x < a + bs.length then bs.getD (x - a) 0 else r.get x := by
  induction bs generalizing r a with
  | nil =>
    have : ¬ (a ≤ x ∧ x < a + ([] : List (BitVec 8)).length) := by
      simp only [List.length_nil]; omega
    simp only [write, this, ↓reduceIte]
  | cons b bs ih =>
    have hc : r.covers a 1 = true := by
      simp only [covers, List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega
    have hc' : (r.set a b).covers (a + 1) bs.length = true := by
      simp only [covers_set]
      simp only [covers, List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega
    rw [write, ih _ _ hc', get_set]
    by_cases hxa : x = a
    · subst hxa
      have hin : ¬ (x + 1 ≤ x ∧ x < x + 1 + bs.length) := by omega
      have h1 : x ≤ x ∧ x < x + (b :: bs).length := by simp
      simp only [hin, h1, hc, ↓reduceIte, and_self, Nat.sub_self]
      simp
    · by_cases hin : a + 1 ≤ x ∧ x < a + 1 + bs.length
      · have h1 : a ≤ x ∧ x < a + (b :: bs).length := by
          simp only [List.length_cons]; omega
        have h2 : x - a = (x - (a + 1)) + 1 := by omega
        simp only [hin, h1, and_self, ↓reduceIte, h2]
        simp
      · have h1 : ¬ (a ≤ x ∧ x < a + (b :: bs).length) := by
          simp only [List.length_cons]; omega
        simp only [hin, h1, hxa, false_and, ↓reduceIte]

theorem read_write_same (r : Region) (a : Nat) (bs : List (BitVec 8))
    (h : r.covers a bs.length = true) : (r.write a bs).read a bs.length = bs := by
  apply List.ext_getElem
  · simp [read]
  · intro i h1 h2
    simp only [read, List.length_map, List.length_range] at h1
    simp [read, get_write r a (a + i) bs h, h1]

theorem read_write_disjoint (r : Region) (a b k : Nat) (bs : List (BitVec 8))
    (h : r.covers a bs.length = true) (hd : b + k ≤ a ∨ a + bs.length ≤ b) :
    (r.write a bs).read b k = r.read b k := by
  apply List.map_congr_left
  intro i hi
  have hi : i < k := by simpa using hi
  have : ¬ (a ≤ b + i ∧ b + i < a + bs.length) := by omega
  simp [get_write r a (b + i) bs h, this]

end Region

namespace Mem

/-- Changing the contents of a region does not change which accesses it covers. -/
theorem find?_update_same (a n : Nat) (f : Region → Region)
    (hf : ∀ r x k, (f r).covers x k = r.covers x k) (l : List Region) (r : Region)
    (h : l.find? (·.covers a n) = some r) :
    (update a n f l).find? (·.covers a n) = some (f r) := by
  induction l with
  | nil => simp at h
  | cons s rest ih =>
    by_cases hs : s.covers a n = true
    · simp only [List.find?_cons, hs] at h
      cases h
      simp [update, hs, hf]
    · simp only [List.find?_cons, hs] at h
      simp [update, hs, ih h]

theorem find?_update_map {α : Type} (a n b k : Nat) (f : Region → Region) (g : Region → α)
    (hf : ∀ r x j, (f r).covers x j = r.covers x j)
    (hg : ∀ r, r.covers a n = true → g (f r) = g r) (l : List Region) :
    ((update a n f l).find? (·.covers b k)).map g = (l.find? (·.covers b k)).map g := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    by_cases hs : s.covers a n = true
    · by_cases hb : s.covers b k = true
      · simp [update, hs, hb, hf, hg s hs]
      · simp [update, hs, hb, hf]
    · by_cases hb : s.covers b k = true
      · simp [update, hs, hb]
      · simp [update, hs, hb, ih]

theorem readBytes_eq (m : Mem) (b k : Nat) :
    m.readBytes b k =
      match (m.regions.find? (·.covers b k)).map (·.read b k) with
      | some bs => .ok bs
      | none    => .error (.unmapped b k) := by
  unfold readBytes region?
  cases m.regions.find? (·.covers b k) <;> rfl

/-- What `writeBytes` does when it succeeds. -/
theorem writeBytes_ok {m m' : Mem} {a : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') :
    ∃ r, m.regions.find? (·.covers a bs.length) = some r ∧
      m'.regions = update a bs.length (·.write a bs) m.regions := by
  unfold writeBytes region? at h
  cases hr : m.regions.find? (·.covers a bs.length) with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    by_cases hw : r.writable = true
    · simp only [hw, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨r, rfl, by rw [← h]⟩
    · simp [hw] at h

/-- The bytes written are the bytes read back. -/
theorem readBytes_writeBytes_same {m m' : Mem} {a : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') : m'.readBytes a bs.length = .ok bs := by
  obtain ⟨r, hr, hm⟩ := writeBytes_ok h
  have hc : r.covers a bs.length = true := by
    have := List.find?_some hr; simpa using this
  unfold readBytes region?
  rw [hm, find?_update_same a bs.length _ (fun r x k => Region.covers_write r a bs x k) _ r hr]
  simp [Region.read_write_same r a bs hc]

/-- A write does not change the bytes it does not touch. -/
theorem readBytes_writeBytes_disjoint {m m' : Mem} {a b k : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') (hd : b + k ≤ a ∨ a + bs.length ≤ b) :
    m'.readBytes b k = m.readBytes b k := by
  obtain ⟨r, _, hm⟩ := writeBytes_ok h
  rw [readBytes_eq, readBytes_eq, hm,
    find?_update_map a bs.length b k _ (·.read b k)
      (fun r x j => Region.covers_write r a bs x j)
      (fun r hc => Region.read_write_disjoint r a b k bs hc hd)]

/-- A write allocates and frees nothing: the same accesses are inside a region afterwards. -/
theorem region?_isSome_writeBytes {m m' : Mem} {a : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') (b k : Nat) :
    (m'.region? b k).isSome = (m.region? b k).isSome := by
  obtain ⟨r, _, hm⟩ := writeBytes_ok h
  have := find?_update_map a bs.length b k (·.write a bs) (fun _ => ())
    (fun r x j => Region.covers_write r a bs x j) (fun _ _ => rfl) m.regions
  unfold region?
  rw [hm]
  cases h1 : (update a bs.length (·.write a bs) m.regions).find? (·.covers b k) <;>
    cases h2 : m.regions.find? (·.covers b k) <;> simp [h1, h2] at this ⊢

@[simp] theorem length_toBytes (n : Nat) (v : BitVec (8 * n)) : (toBytes n v).length = n := by
  simp [toBytes]

/-- A value is the one its bytes give. -/
theorem ofBytes_toBytes (n : Nat) (v : BitVec (8 * n)) : ofBytes n (toBytes n v) = v := by
  unfold ofBytes
  rw [Bits.pack_congr (g := Bits.lane 8 8 v)]
  · exact Bits.pack_lane v (by omega)
  · intro i hi
    have : i < n := by omega
    simp [toBytes, this]

/-- The bytes without a value after a write: those of before that were not written. -/
theorem vague_writeBytes {m m' : Mem} {a : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') :
    m'.vague = m.vague.filter fun x => !within a bs.length x := by
  unfold writeBytes at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

/-- The bytes that were written have a value. -/
theorem determinate_writeBytes_same {m m' : Mem} {a : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') : m'.determinate a bs.length = true := by
  unfold determinate
  rw [vague_writeBytes h, List.all_eq_true]
  intro x hx
  exact (List.mem_filter.mp hx).2

/-- Whether bytes have a value does not change by a write elsewhere. -/
theorem determinate_writeBytes_disjoint {m m' : Mem} {a b k : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') (hd : b + k ≤ a ∨ a + bs.length ≤ b) :
    m'.determinate b k = m.determinate b k := by
  unfold determinate
  rw [vague_writeBytes h, List.all_filter]
  congr 1
  funext x
  by_cases hx : within a bs.length x = true
  · have : within b k x = false := by
      simp only [within, Bool.and_eq_true, decide_eq_true_eq] at hx
      simp only [within, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [hx, this]
  · simp [hx]

/-- Whether bytes have a value does not change by a write elsewhere. -/
theorem known_writeBytes_disjoint {m m' : Mem} {a b k : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') (hd : b + k ≤ a ∨ a + bs.length ≤ b) :
    m'.known b k = m.known b k := by
  unfold known
  rw [determinate_writeBytes_disjoint h hd]
  congr 1
  obtain ⟨r, _, hm⟩ := writeBytes_ok h
  have hmap := find?_update_map a bs.length b k (·.write a bs) (fun r => !r.writable)
    (fun r x j => Region.covers_write r a bs x j) (fun r _ => by simp) m.regions
  unfold region?
  rw [hm]
  cases h1 : (update a bs.length (·.write a bs) m.regions).find? (·.covers b k) <;>
    cases h2 : m.regions.find? (·.covers b k) <;> simp [h1, h2] at hmap ⊢
  exact hmap

/-- A value that was stored is the value loaded from the same place. -/
theorem load_store_same {m m' : Mem} {a n : Nat} {v : BitVec (8 * n)}
    (h : m.store a n v = .ok m') : m'.load a n = .ok v := by
  unfold store at h
  unfold load
  by_cases hal : aligned a n = true
  · simp only [hal, ↓reduceIte] at h ⊢
    have := readBytes_writeBytes_same h
    have hdet := determinate_writeBytes_same h
    rw [length_toBytes] at this hdet
    rw [this]
    simp only [known, hdet, Bool.true_or, Except.map, ↓reduceIte]
    rw [ofBytes_toBytes]
  · simp [hal] at h

/-- A store does not change what is loaded from bytes it does not touch. -/
theorem load_store_disjoint {m m' : Mem} {a n b k : Nat} {v : BitVec (8 * n)}
    (h : m.store a n v = .ok m') (hd : b + k ≤ a ∨ a + n ≤ b) : m'.load b k = m.load b k := by
  unfold store at h
  by_cases hal : aligned a n = true
  · simp only [hal, ↓reduceIte] at h
    unfold load
    rw [readBytes_writeBytes_disjoint h (by simpa using hd),
      known_writeBytes_disjoint h (by simpa using hd)]
  · simp [hal] at h

/-- A store keeps the regions apart. -/
theorem wellFormed_update (a n : Nat) (f : Region → Region)
    (hf : ∀ r s, (f r).overlaps s = r.overlaps s ∧ s.overlaps (f r) = s.overlaps r)
    (l : List Region) (h : l.Pairwise fun r s => r.overlaps s = false) :
    (update a n f l).Pairwise fun r s => r.overlaps s = false := by
  induction l with
  | nil => simp [update]
  | cons r rest ih =>
    rw [List.pairwise_cons] at h
    unfold update
    split
    · rw [List.pairwise_cons]
      exact ⟨fun s hs => by rw [(hf r s).1]; exact h.1 s hs, h.2⟩
    · rw [List.pairwise_cons]
      refine ⟨fun s hs => ?_, ih h.2⟩
      -- `s` is a region of `rest`, possibly rewritten.
      have : ∃ t ∈ rest, s.overlaps r = t.overlaps r ∧ r.overlaps s = r.overlaps t := by
        clear ih h
        induction rest with
        | nil => simp [update] at hs
        | cons t more ih2 =>
          unfold update at hs
          split at hs
          · rcases List.mem_cons.mp hs with rfl | hs
            · exact ⟨t, by simp, (hf t r).1, (hf t r).2⟩
            · exact ⟨s, by simp [hs], rfl, rfl⟩
          · rcases List.mem_cons.mp hs with rfl | hs
            · exact ⟨s, by simp, rfl, rfl⟩
            · obtain ⟨u, hu, h1, h2⟩ := ih2 hs
              exact ⟨u, by simp [hu], h1, h2⟩
      obtain ⟨t, ht, _, h2⟩ := this
      rw [h2]; exact h.1 t ht

theorem wellFormed_writeBytes {m m' : Mem} {a : Nat} {bs : List (BitVec 8)}
    (h : m.writeBytes a bs = .ok m') (hw : m.WellFormed) : m'.WellFormed := by
  obtain ⟨_, _, hm⟩ := writeBytes_ok h
  unfold WellFormed
  rw [hm]
  exact wellFormed_update a bs.length _ (fun r s => by simp) _ hw

end Mem

namespace Windows

/-- The generic address of an offset in a window resolves to that space and offset. -/
theorem resolve_generic (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    (s : StateSpace) (v : Window) (hs : w.window? s = some v) (off : Nat) (h : off < v.size) :
    w.resolve (v.base + off) = (s, off) := by
  simp only [wellFormed, Bool.and_eq_true, Window.disjoint, Bool.or_eq_true,
    decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hw
  cases s <;> simp only [window?, Option.some.injEq, reduceCtorEq] at hs
  all_goals
    subst hs
    simp only [resolve, Window.contains, Bool.and_eq_true, decide_eq_true_eq]
    repeat' split
    all_goals first
      | (exfalso; omega)
      | (congr 1; omega)

/-- An offset in a window and its generic address are aligned alike, for an access size
that divides `grain`. -/
theorem aligned_generic (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    (s : StateSpace) (v : Window) (hs : w.window? s = some v) (off n : Nat) (hn : n ∣ grain) :
    Mem.aligned (v.base + off) n = Mem.aligned off n := by
  have hv : v ∈ w.all := by
    cases s <;> simp only [window?, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
      simp [all]
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true] at hw
  have hb := (hw.1.1.1.2 v hv).1
  have hbase : v.base % n = 0 := by
    have h16 : v.base % grain = 0 := by simpa using hb
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hn (Nat.dvd_of_mod_eq_zero h16))
  unfold Mem.aligned
  rw [Nat.add_mod, hbase, Nat.zero_add, Nat.mod_mod]

/-- `isspacep` guards `cvta.to`: the conversion to a state space is defined exactly for the
generic addresses that are in its window. -/
theorem isSome_toSpace? (w : Windows) (s : StateSpace) (a : Nat) (rank : Nat := 0) :
    (w.toSpace? s a rank).isSome = w.inSpace s a rank := by
  unfold toSpace?; split <;> simp_all

/-- Converting to a state space and back gives the generic address again. -/
theorem generic?_toSpace? (w : Windows) (s : StateSpace) (a off : Nat) (rank : Nat := 0)
    (h : w.toSpace? s a rank = some off) : w.generic? s off = some a := by
  simp only [toSpace?, inSpace, resolve, Window.contains, Bool.and_eq_true,
    decide_eq_true_eq] at h
  cases s <;> repeat' split at h
  all_goals simp_all [generic?, window?]
  all_goals omega

/-- In well-formed windows no window is larger than a state space has addresses. -/
theorem size_le_of_wellFormed (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true) :
    w.const.size ≤ 2 ^ w.spaceBits ∧ w.local.size ≤ 2 ^ w.spaceBits ∧
      w.shared.size ≤ 2 ^ w.spaceBits ∧ w.param.size ≤ 2 ^ w.spaceBits := by
  have h : (w.all.all fun v => decide (v.size ≤ 2 ^ w.spaceBits)) = true := by
    simp only [wellFormed, Bool.and_eq_true] at hw
    exact hw.1.1.1.1.1.1.1.1.1.1
  simpa [all] using h

/-- The window of the kernel parameters ends below `2^bits`. -/
theorem param_end_le_of_wellFormed (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true) :
    w.param.base + w.param.size ≤ 2 ^ bits := by
  have h : (w.all.all fun v => v.base % grain == 0 && decide (v.base + v.size ≤ 2 ^ bits))
      = true := by
    simp only [wellFormed, Bool.and_eq_true] at hw
    exact hw.1.1.1.2
  simp only [all, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.2.2.2.2

/-- An access that names a state space, at an address converted from a generic one, reads
the same memory at the same offset as an access at the generic address. -/
theorem route_toSpace? (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    (s : StateSpace) (a off : Nat) (rank : Nat := 0)
    (h : w.toSpace? s a rank = some off) : w.route s off = w.resolve a := by
  obtain ⟨hc, hl, hs, hp⟩ := size_le_of_wellFormed w bits hw
  simp only [toSpace?, inSpace, resolve, Window.contains, Bool.and_eq_true,
    decide_eq_true_eq] at h
  cases s <;> repeat' split at h
  all_goals simp_all [route, resolve, Window.contains]
  all_goals
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; apply Nat.mod_eq_of_lt; omega)
      | (apply Nat.mod_eq_of_lt; omega)

/-- An offset in the slice of a rank belongs to the CTA of that rank. -/
theorem owner_sliceBase (w : Windows) (rank off : Nat) (h : off < w.slice) :
    w.owner (w.sliceBase rank + off) = rank := by
  have hs : 0 < w.slice := by omega
  unfold owner sliceBase
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt h, Nat.zero_add]

/-- Of the shared window, a CTA is in the `.shared` space exactly at its own slice
(`isspacep.shared`). -/
theorem inSpace_shared (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    (off rank : Nat) (h : off < w.shared.size) :
    w.inSpace .shared (w.shared.base + off) rank = (w.owner off == rank) := by
  have := resolve_generic w bits hw .shared w.shared rfl off h
  simp [inSpace, this]

/-- The shared memory of a cluster of `n` CTAs is its first `n` slices
(`isspacep.shared::cluster`). -/
theorem inCluster_shared (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    (off n : Nat) (h : off < w.shared.size) :
    w.inCluster n (w.shared.base + off) = decide (off < n * w.slice) := by
  have := resolve_generic w bits hw .shared w.shared rfl off h
  simp [inCluster, this]

/-- An address that resolves to shared memory is in the shared window, so the slices are
not empty. -/
theorem slice_pos_of_resolve (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    {addr : Nat} (hs : (w.resolve addr).1 = .shared) : 0 < w.slice := by
  have hc : w.shared.contains addr = true := by
    unfold resolve at hs
    repeat' split at hs
    all_goals simp_all
  simp only [wellFormed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hw
  simp only [Window.contains, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hw.2 with h | h <;> omega

/-- The `.shared::cluster` space is the `.shared` spaces of the CTAs of the cluster taken
together (5.1.7): an address is in the shared memory of a cluster of `n` CTAs exactly if
it is in the `.shared` space of a CTA of rank below `n`. -/
theorem inCluster_iff (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    (n addr : Nat) :
    w.inCluster n addr = true ↔ ∃ rank, rank < n ∧ w.inSpace .shared addr rank = true := by
  simp only [inCluster, inSpace, owner, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq, reduceCtorEq, false_and, or_false]
  constructor
  · rintro ⟨hs, hlt⟩
    exact ⟨_, (Nat.div_lt_iff_lt_mul (w.slice_pos_of_resolve bits hw hs)).mpr hlt, hs,
      Or.inr rfl⟩
  · rintro ⟨rank, hr, hs, ho⟩
    have ho : (w.resolve addr).2 / w.slice = rank := by
      rcases ho with ho | ho
      · exact absurd hs ho
      · exact ho
    exact ⟨hs, (Nat.div_lt_iff_lt_mul (w.slice_pos_of_resolve bits hw hs)).mp (ho ▸ hr)⟩

/-- Every address in the `.shared` space of a CTA is in the shared memory of its cluster
(5.1.7: `.shared::cta` is inside `.shared::cluster`). -/
theorem inCluster_of_inSpace (w : Windows) (bits : Nat) (hw : w.wellFormed bits = true)
    {n rank addr : Nat} (hr : rank < n) (h : w.inSpace .shared addr rank = true) :
    w.inCluster n addr = true :=
  (w.inCluster_iff bits hw n addr).mpr ⟨rank, hr, h⟩

end Windows

end PTX
