module

public import PTXLean.Core.Float.Round
public import PTXLean.Core.Float.Encode

/-!
# Floating point: laws

A first set of laws. The exact operations are commutative; rounding leaves zeros,
infinities and NaN alone; and `isqrt` is the integer square root.

The laws that give error bounds (the result of `round` is a neighbour of the exact value
and within half a unit in the last place for the nearest modes) are stated over the reals
and belong to `PTXLean.Reals`.
-/

public section

namespace PTX

namespace FVal

@[simp] theorem neg_neg (x : FVal) : x.neg.neg = x := by
  cases x <;> simp [neg, Rat.neg_neg]

theorem add_comm (x y : FVal) (negZero : Bool) : x.add y negZero = y.add x negZero := by
  cases x <;> cases y <;> simp only [add]
  case inf.inf a b =>
    by_cases h : a = b
    · subst h; rfl
    · have h' : ¬ b = a := fun e => h e.symm
      simp [h, h']
  case zero.zero a b =>
    by_cases h : a = b
    · subst h; rfl
    · have h' : ¬ b = a := fun e => h e.symm
      simp [h, h']
  case finite.finite p q => rw [Rat.add_comm]

theorem mul_comm (x y : FVal) : x.mul y = y.mul x := by
  cases x <;> cases y <;> simp only [mul, isNeg]
  case inf.inf a b => rw [bne_comm]
  case inf.finite a q => rw [bne_comm]
  case finite.inf q a => rw [bne_comm]
  case zero.zero a b => rw [bne_comm]
  case zero.finite a q => rw [bne_comm]
  case finite.zero q a => rw [bne_comm]
  case finite.finite p q => rw [Rat.mul_comm]

theorem fma_comm (x y z : FVal) (negZero : Bool) : x.fma y z negZero = y.fma x z negZero := by
  simp [fma, mul_comm]

end FVal

namespace FloatFormat

@[simp] theorem round_nan (f : FloatFormat) (m : RoundingMode) : f.round m .nan = .nan := rfl

@[simp] theorem round_inf (f : FloatFormat) (m : RoundingMode) (n : Bool) :
    f.round m (.inf n) = .inf n := rfl

@[simp] theorem round_zero (f : FloatFormat) (m : RoundingMode) (n : Bool) :
    f.round m (.zero n) = .zero n := rfl

theorem add_comm (f : FloatFormat) (m : RoundingMode) (x y : FVal) : f.add m x y = f.add m y x := by
  simp [add, FVal.add_comm]

theorem mul_comm (f : FloatFormat) (m : RoundingMode) (x y : FVal) : f.mul m x y = f.mul m y x := by
  simp [mul, FVal.mul_comm]

theorem fma_comm (f : FloatFormat) (m : RoundingMode) (x y z : FVal) :
    f.fma m x y z = f.fma m y x z := by
  simp [fma, FVal.fma_comm]

end FloatFormat

/-! ## Integer square root -/

theorem isqrt.go_spec (n : Nat) : ∀ (b r : Nat), r * r ≤ n → n < (r + 2 ^ b) * (r + 2 ^ b) →
    isqrt.go n b r * isqrt.go n b r ≤ n ∧ n < (isqrt.go n b r + 1) * (isqrt.go n b r + 1)
  | 0, r, h1, h2 => by
    simp only [isqrt.go]
    exact ⟨h1, by simpa using h2⟩
  | b + 1, r, h1, h2 => by
    simp only [isqrt.go]
    by_cases hc : (r + 2 ^ b) * (r + 2 ^ b) ≤ n
    · rw [if_pos hc]
      apply isqrt.go_spec n b _ hc
      have e : r + 2 ^ b + 2 ^ b = r + 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
      rw [e]; exact h2
    · rw [if_neg hc]
      exact isqrt.go_spec n b r h1 (by omega)

/-- `isqrt n` is the largest natural number whose square is at most `n`. -/
theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  apply isqrt.go_spec n _ 0 (Nat.zero_le _)
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 n + 1 ≤ 2 * (Nat.log2 n / 2 + 1) := by omega
  have h3 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (2 * (Nat.log2 n / 2 + 1)) :=
    Nat.pow_le_pow_right (by decide) h2
  have h4 : (0 + 2 ^ (Nat.log2 n / 2 + 1)) * (0 + 2 ^ (Nat.log2 n / 2 + 1))
      = 2 ^ (2 * (Nat.log2 n / 2 + 1)) := by
    rw [Nat.zero_add, ← Nat.pow_add]; congr 1; omega
  omega

end PTX
