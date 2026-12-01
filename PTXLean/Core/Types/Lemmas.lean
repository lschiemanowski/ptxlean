module

public import PTXLean.Core.Types.Operand

/-!
# Data types: laws

* `DataType.lane_pack`, `DataType.padded_pack`, `DataType.eq_of_lane_eq`: a value of a
  well-formed type is its elements, nothing more.
* `DataType.narrow_self`, `DataType.widen_self`: an operand or a register as wide as the
  type is read or written whole.
* `DataType.narrow_widen`: a result written to a wider register and read back with the same
  instruction type is unchanged.
* `DataType.compatible_comm`, `DataType.compatible_refl`.
* `DataType.width_eq_of_accepts`, `DataType.toNat_narrow_of_width_eq`,
  `DataType.toNat_widen_of_width_eq`: under the ordinary rule the operand is as wide as
  the instruction type, and then nothing is chopped off or extended.
* `VarType.component_ofComponents`.
-/

public section

namespace PTX

namespace DataType

theorem lane_pack (t : DataType) (f : Nat → BitVec t.elem.width) (i : Nat)
    (ht : t.WellFormed) (hi : i < t.count) : t.lane (t.pack f) i = f i := by
  apply Bits.lane_pack f i ht.2
  have h1 : i * t.stride + t.stride ≤ t.count * t.stride := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have h2 := ht.2
  show i * t.stride + t.elem.width ≤ t.count * t.stride
  omega

theorem padded_pack (t : DataType) (f : Nat → BitVec t.elem.width) : t.Padded (t.pack f) :=
  Bits.padded_pack _ _ f

/-- Two values with zero padding are equal if their elements are. -/
theorem eq_of_lane_eq (t : DataType) {u v : BitVec t.width} (hu : t.Padded u) (hv : t.Padded v)
    (h : ∀ i, i < t.count → t.lane u i = t.lane v i) : u = v := by
  apply Bits.eq_of_lane_eq hu hv
  intro i hi
  apply h
  by_cases hs : t.stride = 0
  · simp [DataType.width, hs] at hi
  · exact Nat.lt_of_mul_lt_mul_right (a := t.stride) hi

/-- A type without padding puts no condition on its values. -/
theorem padded_of_stride_eq (t : DataType) (v : BitVec t.width)
    (h : t.stride = t.elem.width) (hpos : 0 < t.stride) : t.Padded v := by
  unfold DataType.Padded
  rw [← h]
  exact Bits.padded_self v hpos

theorem compatible_refl (t : DataType) : compatible t t = true := by
  simp [compatible]

theorem compatible_comm (a b : DataType) : compatible a b = compatible b a := by
  unfold compatible
  have h1 : (a == b) = (b == a) := BEq.comm
  have h2 : (a.width == b.width) = (b.width == a.width) := BEq.comm
  rw [h1, h2]
  generalize (b == a) = e
  generalize (b.width == a.width) = w
  generalize (a.elem != ElemType.pred) = pa
  generalize (b.elem != ElemType.pred) = pb
  generalize a.isScalar = sa
  generalize b.isScalar = sb
  generalize a.elem.isBits = ba
  generalize b.elem.isBits = bb
  generalize a.elem.isInt = ia
  generalize b.elem.isInt = ib
  cases e <;> cases w <;> cases pa <;> cases pb <;> cases sa <;> cases sb <;>
    cases ba <;> cases bb <;> cases ia <;> cases ib <;> rfl

/-- An operand as wide as the type is read whole. -/
@[simp] theorem narrow_self (t : DataType) (v : BitVec t.width) : t.narrow v = v := by
  simp [narrow]

/-- A result written to a register as wide as the type is written as it is. -/
@[simp] theorem widen_self (t : DataType) (v : BitVec t.width) : t.widen t.width v = v := by
  simp [widen]

/-- A narrow result kept in a wider register reads back unchanged (9.4.1). -/
theorem narrow_widen (t : DataType) {m : Nat} (v : BitVec t.width) (h : t.width ≤ m) :
    t.narrow (t.widen m v) = v := by
  have := Bits.resize_resize t.signExtends false v h
  simpa [narrow, widen] using this

/-- Widening a signed result preserves its signed value. -/
theorem toInt_widen (t : DataType) {m : Nat} (v : BitVec t.width) (h : t.width ≤ m)
    (hs : t.signExtends = true) : (t.widen m v).toInt = v.toInt := by
  rw [widen, hs]; exact Bits.toInt_resize v h

/-- Widening any other result preserves its unsigned value. -/
theorem toNat_widen (t : DataType) {m : Nat} (v : BitVec t.width) (h : t.width ≤ m)
    (hs : t.signExtends = false) : (t.widen m v).toNat = v.toNat := by
  rw [widen, hs]; exact Bits.toNat_resize v h

/-- Under the ordinary rule the operand is exactly as wide as the instruction type. -/
theorem width_eq_of_accepts {t o : DataType} (h : t.accepts o = true) : t.width = o.width := by
  unfold accepts at h
  split at h
  · simp only [compatible, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [h]
    · exact h.1.1.1
  · rw [beq_iff_eq.mp h]
    simp [scalar, width, ElemType.width]

/-- Reading a register that is as wide as the instruction type chops nothing off. -/
theorem toNat_narrow_of_width_eq (t : DataType) {m : Nat} (v : BitVec m) (h : m = t.width) :
    (t.narrow v).toNat = v.toNat := by
  subst h
  simp [narrow]

/-- Writing to a register that is as wide as the instruction type extends nothing. -/
theorem toNat_widen_of_width_eq (t : DataType) {m : Nat} (v : BitVec t.width)
    (h : m = t.width) : (t.widen m v).toNat = v.toNat := by
  have h1 := narrow_widen t v (Nat.le_of_eq h.symm)
  have h2 := toNat_narrow_of_width_eq t (t.widen m v) h
  rw [h1] at h2
  exact h2.symm

end DataType

namespace VarType

theorem lt_of_selects {t : VarType} {i : Nat} (h : t.selects i = true) : i < t.len := by
  simp only [selects, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem component_ofComponents (t : VarType) (f : Nat → BitVec t.base.width) (i : Nat)
    (hi : i < t.len) : t.component (t.ofComponents f) i = f i := by
  apply Bits.lane_pack f i (Nat.le_refl _)
  have h1 : i * t.base.width + t.base.width ≤ t.len * t.base.width := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  exact h1

end VarType

end PTX
