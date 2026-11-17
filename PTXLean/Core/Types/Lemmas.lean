module

public import PTXLean.Core.Types.Operand

/-!
# Data types: laws

* `DataType.lane_pack`, `DataType.padded_pack`, `DataType.eq_of_lane_eq`: a value of a
  well-formed type is its elements, nothing more.
* `DataType.narrow_widen`: a result written to a wider register and read back with the same
  instruction type is unchanged.
* `DataType.compatible_comm`, `DataType.compatible_refl`.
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

end DataType

namespace VarType

theorem component_ofComponents (t : VarType) (f : Nat → BitVec t.base.width) (i : Nat)
    (hi : i < t.len) : t.component (t.ofComponents f) i = f i := by
  apply Bits.lane_pack f i (Nat.le_refl _)
  have h1 : i * t.base.width + t.base.width ≤ t.len * t.base.width := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  exact h1

end VarType

end PTX
