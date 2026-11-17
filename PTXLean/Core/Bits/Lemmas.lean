module

public import PTXLean.Core.Bits.Basic

/-!
# Views of raw bits: laws

The laws clients are meant to use instead of unfolding `pack` and `lane`:

* `lane_pack`: reading a lane of a packed value returns the element put there;
* `pack_lane`: without padding, packing the lanes of a value gives the value back;
* `padded_pack`: a packed value has zero padding;
* `resize_resize`: extending a value and chopping it again is the identity (a narrow value
  kept in a wide register survives the round trip, spec 9.4.1);
* `toNat_resize`, `toInt_resize`: extension preserves the unsigned, respectively signed, value.
-/

public section

namespace PTX.Bits

/-! ## Bit-level characterizations -/

@[simp] theorem getLsbD_ofFn (n : Nat) (f : Nat → Bool) (i : Nat) :
    (ofFn n f).getLsbD i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [ofFn]
  | succ n ih =>
    simp only [ofFn, BitVec.getLsbD_cons, ih]
    by_cases h : i = n
    · subst h; simp
    · by_cases h' : i < n
      · simp [h, h', Nat.lt_succ_of_lt h']
      · have : ¬ i < n + 1 := by omega
        simp [h, h', this]

theorem getLsbD_lane (stride w : Nat) {n : Nat} (v : BitVec n) (i b : Nat) :
    (lane stride w v i).getLsbD b = (decide (b < w) && v.getLsbD (i * stride + b)) := by
  simp [lane]

theorem getLsbD_pack (n stride : Nat) {w : Nat} (f : Nat → BitVec w) (j : Nat) :
    (pack n stride f).getLsbD j =
      (decide (j < n) && (f (j / stride)).getLsbD (j % stride)) := by
  simp [pack]

/-! ## Lanes -/

/-- `pack` only looks at the elements that fit in the container. -/
theorem pack_congr {n stride w : Nat} {f g : Nat → BitVec w}
    (h : ∀ i, i * stride < n → f i = g i) : pack n stride f = pack n stride g := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_pack, getLsbD_pack]
  by_cases hs : stride = 0
  · subst hs
    have := h 0 (by omega)
    simp [this]
  · have hle : j / stride * stride ≤ j := Nat.div_mul_le_self j stride
    rw [h (j / stride) (by omega)]

/-- Reading back a lane that lies inside the container returns the element put there. -/
theorem lane_pack {n stride w : Nat} (f : Nat → BitVec w) (i : Nat)
    (hw : w ≤ stride) (hi : i * stride + w ≤ n) :
    lane stride w (pack n stride f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [getLsbD_lane, getLsbD_pack]
  have hs : 0 < stride := by omega
  have hdiv : (i * stride + b) / stride = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega)]; omega
  have hmod : (i * stride + b) % stride = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hlt : i * stride + b < n := by omega
  simp [hdiv, hmod, hb, hlt]

/-- Without padding, a value is the packing of its lanes. -/
theorem pack_lane {n w : Nat} (v : BitVec n) (hw : 0 < w) : pack n w (lane w w v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_pack, getLsbD_lane]
  have hmod : j % w < w := Nat.mod_lt j hw
  have hsum : j / w * w + j % w = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j w
  simp [hj, hmod, hsum]

/-- A packed value has zero padding. -/
theorem padded_pack (n stride : Nat) {w : Nat} (f : Nat → BitVec w) :
    Padded stride w (pack n stride f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_pack, getLsbD_lane, getLsbD_pack, getLsbD_pack]
  have hsum : j / stride * stride + j % stride = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j stride
  rw [hsum]
  by_cases hb : j % stride < w
  · simp [hb]
  · have : (f (j / stride)).getLsbD (j % stride) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [this]

/-- A value without padding bits is always padded. -/
theorem padded_self {n w : Nat} (v : BitVec n) (hw : 0 < w) : Padded w w v := pack_lane v hw

/-- A padded value is determined by its lanes. -/
theorem eq_of_lane_eq {n stride w : Nat} {u v : BitVec n}
    (hu : Padded stride w u) (hv : Padded stride w v)
    (h : ∀ i, i * stride < n → lane stride w u i = lane stride w v i) : u = v := by
  rw [← hu, ← hv]
  exact pack_congr h

theorem lane_setLane_same {n w : Nat} (v : BitVec n) (i : Nat) (x : BitVec w)
    (hi : i * w + w ≤ n) : lane w w (setLane w v i x) i = x := by
  rw [setLane, lane_pack _ _ (Nat.le_refl w) hi]
  simp

theorem lane_setLane_of_ne {n w : Nat} (v : BitVec n) (i k : Nat) (x : BitVec w)
    (hk : k * w + w ≤ n) (h : k ≠ i) : lane w w (setLane w v i x) k = lane w w v k := by
  rw [setLane, lane_pack _ _ (Nat.le_refl w) hk]
  simp [h]

/-! ## Resizing -/

@[simp] theorem resize_false {n : Nat} (m : Nat) (v : BitVec n) :
    resize false m v = v.setWidth m := rfl

@[simp] theorem resize_true {n : Nat} (m : Nat) (v : BitVec n) :
    resize true m v = v.signExtend m := by simp [resize]

/-- Chopping does not depend on signedness. -/
theorem resize_of_le {n m : Nat} (signed : Bool) (v : BitVec n) (h : m ≤ n) :
    resize signed m v = v.setWidth m := by
  cases signed
  · rfl
  · rw [resize_true, BitVec.signExtend_eq_setWidth_of_le v h]

@[simp] theorem resize_self {n : Nat} (signed : Bool) (v : BitVec n) :
    resize signed n v = v := by
  rw [resize_of_le signed v (Nat.le_refl n)]; simp

/-- Zero extension preserves the unsigned value. -/
theorem toNat_resize {n m : Nat} (v : BitVec n) (h : n ≤ m) :
    (resize false m v).toNat = v.toNat := by
  rw [resize_false, BitVec.toNat_setWidth_of_le h]

/-- Sign extension preserves the signed value. -/
theorem toInt_resize {n m : Nat} (v : BitVec n) (h : n ≤ m) :
    (resize true m v).toInt = v.toInt := by
  rw [resize_true, BitVec.toInt_signExtend_of_le h]

/-- Extending a value, either way, and chopping it back to its width is the identity. -/
theorem resize_resize {n m : Nat} (s s' : Bool) (v : BitVec n) (h : n ≤ m) :
    resize s' n (resize s m v) = v := by
  rw [resize_of_le s' _ h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have him : i < m := by omega
  cases s
  · simp [hi, him]
  · rw [resize_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, him]

end PTX.Bits
