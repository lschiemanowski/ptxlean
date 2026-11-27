module

public import PTXLean.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Rounding: how far the result is from the exact value

The core rounds in one place, `FloatFormat.round` (`PTXLean/Core/Float/Round.lean`), and
every floating-point operation is an exact operation on rationals followed by it. This
file says how far that one step can move a value, which is what every error bound of a
program starts from.

**What is proved.** For every format and every rounding mode, and a rational `q` whose
magnitude is at most the largest finite number of the format:

* rounding gives a number, not an infinity: `toRat?_roundRat`, `toRat?_round`. The number
  is `f.roundValue m q`, a function on rationals that the further statements are about;
* its distance from `q` is at most half a unit in the last place when rounding to nearest
  (`.rn`, `.rna`), and at most one unit otherwise: `abs_roundValue_sub_le`. The unit
  `f.ulp q` is the spacing of the numbers of the format around `q`;
* in terms of `q` alone: the distance is at most `relErr * |q|` or at most `absErr`,
  whichever is larger (`abs_roundValue_sub_le_max`), and at most `relErr * |q|` when `q`
  is not below the smallest normal number (`abs_roundValue_sub_le_rel`). As an equation,
  the form in which bounds are combined: the result is `q * (1 + δ) + η` with
  `|δ| ≤ relErr`, `|η| ≤ absErr`, and one of the two zero (`roundValue_model`);
* the direction: `.rm` does not go above `q`, `.rp` not below, `.rz` not away from zero
  (`roundValue_rm_le`, `le_roundValue_rp`, `abs_roundValue_rz_le`), and the result has the
  sign of `q` (`roundValue_nonneg`, `roundValue_nonpos`).

Without the condition on `q`: the rounded value of a `q` of magnitude at least `2^B` has
magnitude at least `2^B`, for a `B` not below the lowest binade (`le_abs_roundValue`,
`le_abs_of_roundRat_eq_finite`). This is what the flushing of small results needs.

For single precision to nearest, `relErr` is `2^-24` and `absErr` is `2^-150`; for double
precision `2^-53` and `2^-1075` (`round_binary32_rn`, `round_binary64_rn`).

**Rationals and reals.** A value of the core is a rational number, and so is the exact
result of an addition, a multiplication or an `fma`. So the statements above are about
rationals, and they are proved for rationals. Statements about programs are over the
reals, because that is where analysis is; `FVal.toReal?` is the real number a value stands
for, and the theorems at the end of this file are the ones above for it
(`toReal?_round`, `toReal?_round_of_normal`, `toReal?_round_model`).

**What is not here.**

* That the result is a number of the format, and that no number of the format lies
  between it and `q`. This needs a description of the numbers of a format, and is what
  ties a result that is written as bits to the value read back.
* Anything about a `q` beyond the largest finite number. The result is then the largest
  finite number or an infinity. To nearest it is still the largest finite number for a
  `q` less than half a unit beyond it, where the bound would hold, and an infinity from
  there on; the other modes can give the largest finite number for any `q`, however far.
* That rounding is monotone, and that it leaves a number of the format unchanged.

Nothing here depends on PTX.
-/

@[expose] public section

namespace PTX

/-! ## Powers of two and the binary logarithm of the core -/

/-- The absolute value of the core's rationals is Mathlib's. -/
theorem ratAbs_eq (q : ℚ) : q.abs = |q| := by
  rcases le_total 0 q with h | h
  · rw [Rat.abs_of_nonneg h, abs_of_nonneg h]
  · rw [Rat.abs_of_nonpos h, abs_of_nonpos h]

theorem pow2_eq (e : ℤ) : pow2 e = (2 : ℚ) ^ e := by
  unfold pow2
  split
  · next h =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · next h =>
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = -(n : ℤ) := ⟨(-e).toNat, by omega⟩
    simp [Rat.mkRat_eq_div]

theorem pow2_pos (e : ℤ) : 0 < pow2 e := by rw [pow2_eq]; positivity

theorem pow2_add (a b : ℤ) : pow2 (a + b) = pow2 a * pow2 b := by
  simp only [pow2_eq]; exact zpow_add₀ (by norm_num) a b

theorem pow2_le_pow2 {a b : ℤ} : pow2 a ≤ pow2 b ↔ a ≤ b := by
  simp only [pow2_eq]; exact zpow_le_zpow_iff_right₀ (by norm_num)

theorem pow2_lt_pow2 {a b : ℤ} : pow2 a < pow2 b ↔ a < b := by
  simp only [pow2_eq]; exact zpow_lt_zpow_iff_right₀ (by norm_num)

theorem pow2_natCast (n : ℕ) : pow2 (n : ℤ) = ((2 ^ n : ℕ) : ℚ) := by
  rw [pow2_eq]; simp

/-- `ilog2 q` is the exponent of the binade of a positive `q`. -/
theorem ilog2_spec {q : ℚ} (hq : 0 < q) : pow2 (ilog2 q) ≤ q ∧ q < pow2 (ilog2 q + 1) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.num = n := ⟨q.num.natAbs, by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hd0 : q.den ≠ 0 := q.den_nz
  have hqe : q = (n : ℚ) / (q.den : ℚ) := by
    have := Rat.num_div_den q
    rw [hn] at this
    simpa using this.symm
  have a1 : ((2 ^ n.log2 : ℕ) : ℚ) ≤ n := by exact_mod_cast Nat.log2_self_le hn0
  have a2 : (n : ℚ) < ((2 ^ (n.log2 + 1) : ℕ) : ℚ) := by exact_mod_cast Nat.lt_log2_self
  have b1 : ((2 ^ q.den.log2 : ℕ) : ℚ) ≤ q.den := by exact_mod_cast Nat.log2_self_le hd0
  have b2 : (q.den : ℚ) < ((2 ^ (q.den.log2 + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.lt_log2_self
  have hdpos : (0 : ℚ) < q.den := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnat : q.num.natAbs = n := by omega
  -- With `a = log2 n` and `b = log2 d`: `2^(a-b-1) ≤ n/d < 2^(a-b+1)`.
  have lo : pow2 ((n.log2 : ℤ) - (q.den.log2 : ℤ) - 1) ≤ q := by
    have : (n.log2 : ℤ) - (q.den.log2 : ℤ) - 1 = (n.log2 : ℤ) + -((q.den.log2 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, pow2_add, pow2_natCast, pow2_eq, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    conv_rhs => rw [hqe]
    push_cast at a1 b2 ⊢
    exact div_le_div₀ hnpos.le a1 hdpos b2.le
  have hi : q < pow2 ((n.log2 : ℤ) - (q.den.log2 : ℤ) + 1) := by
    have : (n.log2 : ℤ) - (q.den.log2 : ℤ) + 1 = ((n.log2 + 1 : ℕ) : ℤ) + -(q.den.log2 : ℤ) := by
      push_cast; ring
    rw [this, pow2_add, pow2_natCast, pow2_eq, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    conv_lhs => rw [hqe]
    push_cast at a2 b1 ⊢
    exact div_lt_div₀ a2 b1 (by positivity) (by positivity)
  unfold ilog2
  simp only [hnat]
  split
  · next h => exact ⟨h, hi⟩
  · next h => exact ⟨lo, by simpa using lt_of_not_ge h⟩

/-! ## The choice between two neighbouring multiples -/

namespace RoundingMode

/-- Which multiple of the unit a magnitude of `t` units goes to: the one below, `⌊t⌋`, or
the next. This is the choice `FloatFormat.roundRat` makes. -/
def pick (m : RoundingMode) (neg : Bool) (t : ℚ) : ℕ :=
  let k := t.floor.toNat
  let frac := t - (k : ℚ)
  let half : Ordering := if frac < 1 / 2 then .lt else if frac = 1 / 2 then .eq else .gt
  if frac = 0 then k else if m.up neg (k % 2 == 1) half then k + 1 else k

/-- The modes that round to the nearest number. -/
def isNearest : RoundingMode → Bool
  | rn | rna => true
  | _        => false

/-- How many units a result can be away from the exact value: half a unit when rounding
to nearest, one unit otherwise. -/
def slack (m : RoundingMode) : ℚ := if m.isNearest then 1 / 2 else 1

theorem slack_pos (m : RoundingMode) : 0 < m.slack := by
  unfold slack; split <;> norm_num

theorem slack_le_one (m : RoundingMode) : m.slack ≤ 1 := by
  unfold slack; split <;> norm_num

theorem floor_toNat {t : ℚ} (ht : 0 ≤ t) :
    (t.floor.toNat : ℚ) ≤ t ∧ t < (t.floor.toNat : ℚ) + 1 := by
  have h0 : 0 ≤ t.floor := Rat.le_floor_iff.mpr (by simpa using ht)
  have hc : ((t.floor.toNat : ℕ) : ℚ) = ((t.floor : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [hc]
  refine ⟨Rat.floor_le t, ?_⟩
  have := Rat.lt_floor_add_one t
  push_cast at this
  exact this

/-- The choice is the multiple below, or the next one, and the next one only if `t` is not
itself a multiple. -/
theorem pick_cases (m : RoundingMode) (neg : Bool) (t : ℚ) :
    m.pick neg t = t.floor.toNat ∨
      (m.pick neg t = t.floor.toNat + 1 ∧ t - (t.floor.toNat : ℚ) ≠ 0) := by
  unfold pick
  dsimp only
  split_ifs <;> first | exact .inl rfl | exact .inr ⟨rfl, ‹_›⟩

theorem pick_zero (m : RoundingMode) (neg : Bool) : m.pick neg 0 = 0 := by
  have h0 : Rat.floor 0 = 0 := by decide
  simp [pick, h0]

/-- The choice is within `slack` of `t`. -/
theorem abs_pick_sub_le (m : RoundingMode) (neg : Bool) {t : ℚ} (ht : 0 ≤ t) :
    |(m.pick neg t : ℚ) - t| ≤ m.slack := by
  obtain ⟨hk1, hk2⟩ := floor_toNat ht
  rw [abs_le]
  unfold pick slack
  dsimp only
  cases m <;> simp only [up, isNearest] <;> split_ifs <;> simp_all <;>
    (try constructor) <;> linarith

/-- Rounding toward zero takes the multiple below. -/
theorem pick_rz (neg : Bool) {t : ℚ} (ht : 0 ≤ t) : (rz.pick neg t : ℚ) ≤ t := by
  obtain ⟨hk1, -⟩ := floor_toNat ht
  unfold pick
  dsimp only
  simp only [up]
  split_ifs <;> simp_all

/-- Rounding downward a positive value, or upward a negative one, takes the multiple
below. -/
theorem pick_down {m : RoundingMode} {neg : Bool}
    (h : m = rm ∧ neg = false ∨ m = rp ∧ neg = true) {t : ℚ} (ht : 0 ≤ t) :
    (m.pick neg t : ℚ) ≤ t := by
  obtain ⟨hk1, -⟩ := floor_toNat ht
  unfold pick
  dsimp only
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [up] <;> split_ifs <;>
    first | exact hk1 | simp_all

/-- Rounding downward a negative value, or upward a positive one, takes a multiple that
is not below. -/
theorem pick_up {m : RoundingMode} {neg : Bool}
    (h : m = rm ∧ neg = true ∨ m = rp ∧ neg = false) {t : ℚ} (ht : 0 ≤ t) :
    t ≤ (m.pick neg t : ℚ) := by
  obtain ⟨hk1, hk2⟩ := floor_toNat ht
  unfold pick
  dsimp only
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [up] <;> split_ifs
  all_goals first | linarith | (push_cast; linarith) | (simp_all; done) | (simp_all; linarith)

/-- A natural number that `t` does not exceed is not exceeded by the choice either. -/
theorem pick_le_of_le (m : RoundingMode) (neg : Bool) {t : ℚ} (ht : 0 ≤ t) {N : ℕ}
    (h : t ≤ N) : m.pick neg t ≤ N := by
  obtain ⟨hk1, hk2⟩ := floor_toNat ht
  have hk : t.floor.toNat ≤ N := by exact_mod_cast hk1.trans h
  rcases pick_cases m neg t with h1 | ⟨h1, h2⟩
  · omega
  · rw [h1]
    have : (t.floor.toNat : ℚ) < N := lt_of_le_of_ne (hk1.trans h) (by
      intro e
      apply h2
      have : t ≤ t.floor.toNat := by rw [e]; exact h
      linarith)
    have : t.floor.toNat < N := by exact_mod_cast this
    omega

/-- A natural number that does not exceed `t` does not exceed the choice either. -/
theorem le_pick_of_le (m : RoundingMode) (neg : Bool) {t : ℚ} (ht : 0 ≤ t) {N : ℕ}
    (h : (N : ℚ) ≤ t) : N ≤ m.pick neg t := by
  have h0 : 0 ≤ t.floor := Rat.le_floor_iff.mpr (by simpa using ht)
  have hN : (N : ℤ) ≤ t.floor := Rat.le_floor_iff.mpr (by simpa using h)
  have hk : N ≤ t.floor.toNat := by omega
  rcases pick_cases m neg t with h1 | ⟨h1, -⟩ <;> omega

end RoundingMode

namespace FloatFormat

/-! ## Rounding as a function on rationals -/

/-- The unit in the last place at `q`: the spacing of the numbers of the format in the
binade of `q`, and in the lowest binade for a smaller `q`, zero included. (The core's
`ilog2` has no meaning at zero, so zero is a case of its own.) -/
def ulp (f : FloatFormat) (q : ℚ) : ℚ :=
  if q = 0 then pow2 (f.emin - (f.manBits : ℤ))
  else pow2 (max (ilog2 q.abs) f.emin - (f.manBits : ℤ))

theorem ulp_zero (f : FloatFormat) : f.ulp 0 = pow2 (f.emin - (f.manBits : ℤ)) := by
  simp [ulp]

theorem ulp_of_ne_zero (f : FloatFormat) {q : ℚ} (hq : q ≠ 0) :
    f.ulp q = pow2 (max (ilog2 q.abs) f.emin - (f.manBits : ℤ)) := by
  simp [ulp, hq]

/-- How many units the magnitude of the rounded `q` has. -/
def steps (f : FloatFormat) (m : RoundingMode) (q : ℚ) : ℕ :=
  m.pick (decide (q < 0)) (q.abs / f.ulp q)

/-- What rounding `q` gives when the result is not beyond the largest finite number
(`toRat?_roundRat`). -/
def roundValue (f : FloatFormat) (m : RoundingMode) (q : ℚ) : ℚ :=
  if q < 0 then -((f.steps m q : ℚ) * f.ulp q) else (f.steps m q : ℚ) * f.ulp q

/-- `roundRat` in terms of `steps` and `ulp`. -/
theorem roundRat_eq (f : FloatFormat) (m : RoundingMode) {q : ℚ} (nz : Bool) (hq : q ≠ 0) :
    f.roundRat m q nz =
      if f.maxFinite < (f.steps m q : ℚ) * f.ulp q then
        if m.overflowsToInf (decide (q < 0)) then .inf (decide (q < 0))
        else .finite (if decide (q < 0) then -f.maxFinite else f.maxFinite)
      else if (f.steps m q : ℚ) * f.ulp q = 0 then .zero (decide (q < 0))
      else .finite (if decide (q < 0) then -((f.steps m q : ℚ) * f.ulp q)
        else (f.steps m q : ℚ) * f.ulp q) := by
  unfold roundRat steps
  simp only [hq, ↓reduceIte, f.ulp_of_ne_zero hq]
  rfl

theorem ulp_pos (f : FloatFormat) (q : ℚ) : 0 < f.ulp q := by
  unfold ulp; split <;> exact pow2_pos _

theorem ratio_nonneg (f : FloatFormat) (q : ℚ) : 0 ≤ q.abs / f.ulp q :=
  div_nonneg (by rw [ratAbs_eq]; exact abs_nonneg q) (f.ulp_pos q).le

theorem steps_zero (f : FloatFormat) (m : RoundingMode) : f.steps m 0 = 0 := by
  simp [steps, RoundingMode.pick_zero, ratAbs_eq]

theorem roundValue_zero (f : FloatFormat) (m : RoundingMode) : f.roundValue m 0 = 0 := by
  simp [roundValue, steps_zero]

theorem steps_mul_ulp_le {f : FloatFormat} {m : RoundingMode} {q : ℚ}
    (h : (f.steps m q : ℚ) ≤ q.abs / f.ulp q) : (f.steps m q : ℚ) * f.ulp q ≤ |q| := by
  rw [le_div_iff₀ (f.ulp_pos q)] at h
  rwa [ratAbs_eq] at h

theorem le_steps_mul_ulp {f : FloatFormat} {m : RoundingMode} {q : ℚ}
    (h : q.abs / f.ulp q ≤ (f.steps m q : ℚ)) : |q| ≤ (f.steps m q : ℚ) * f.ulp q := by
  rw [div_le_iff₀ (f.ulp_pos q)] at h
  rwa [ratAbs_eq] at h

/-! ## The distance, in units in the last place -/

/-- The rounded value is within half a unit in the last place of the exact one when
rounding to nearest, and within one unit otherwise. -/
theorem abs_roundValue_sub_le (f : FloatFormat) (m : RoundingMode) (q : ℚ) :
    |f.roundValue m q - q| ≤ m.slack * f.ulp q := by
  have hu := f.ulp_pos q
  have h := RoundingMode.abs_pick_sub_le m (decide (q < 0)) (f.ratio_nonneg q)
  have key : |(f.steps m q : ℚ) * f.ulp q - (|q|)| ≤ m.slack * f.ulp q := by
    have : (f.steps m q : ℚ) * f.ulp q - (|q|) =
        ((f.steps m q : ℚ) - q.abs / f.ulp q) * f.ulp q := by
      rw [ratAbs_eq]; field_simp
    rw [this, abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right h hu.le
  unfold roundValue
  split
  · next hneg =>
    rw [abs_of_neg hneg] at key
    rw [show -((f.steps m q : ℚ) * f.ulp q) - q = -((f.steps m q : ℚ) * f.ulp q - -q) by ring,
      abs_neg]
    exact key
  · next hpos =>
    rw [abs_of_nonneg (not_lt.mp hpos)] at key
    exact key

/-! ## The direction -/

theorem roundValue_nonneg (f : FloatFormat) (m : RoundingMode) {q : ℚ} (h : 0 ≤ q) :
    0 ≤ f.roundValue m q := by
  unfold roundValue
  simp only [not_lt.mpr h, ↓reduceIte]
  exact mul_nonneg (Nat.cast_nonneg _) (f.ulp_pos q).le

theorem roundValue_nonpos (f : FloatFormat) (m : RoundingMode) {q : ℚ} (h : q ≤ 0) :
    f.roundValue m q ≤ 0 := by
  rcases h.lt_or_eq with h | rfl
  · unfold roundValue
    simp only [h, ↓reduceIte]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (f.steps m q)) (f.ulp_pos q).le]
  · simp [roundValue_zero]

/-- Rounding toward negative infinity does not go above the exact value. -/
theorem roundValue_rm_le (f : FloatFormat) (q : ℚ) : f.roundValue .rm q ≤ q := by
  unfold roundValue
  split
  · next hn =>
    have := le_steps_mul_ulp (RoundingMode.pick_up (m := .rm) (neg := decide (q < 0))
      (.inl ⟨rfl, by simpa using hn⟩) (f.ratio_nonneg q))
    rw [abs_of_neg hn] at this
    linarith
  · next hn =>
    have := steps_mul_ulp_le (RoundingMode.pick_down (m := .rm) (neg := decide (q < 0))
      (.inl ⟨rfl, by simpa using hn⟩) (f.ratio_nonneg q))
    rwa [abs_of_nonneg (not_lt.mp hn)] at this

/-- Rounding toward positive infinity does not go below the exact value. -/
theorem le_roundValue_rp (f : FloatFormat) (q : ℚ) : q ≤ f.roundValue .rp q := by
  unfold roundValue
  split
  · next hn =>
    have := steps_mul_ulp_le (RoundingMode.pick_down (m := .rp) (neg := decide (q < 0))
      (.inr ⟨rfl, by simpa using hn⟩) (f.ratio_nonneg q))
    rw [abs_of_neg hn] at this
    linarith
  · next hn =>
    have := le_steps_mul_ulp (RoundingMode.pick_up (m := .rp) (neg := decide (q < 0))
      (.inr ⟨rfl, by simpa using hn⟩) (f.ratio_nonneg q))
    rwa [abs_of_nonneg (not_lt.mp hn)] at this

/-- Rounding toward zero does not go away from zero. -/
theorem abs_roundValue_rz_le (f : FloatFormat) (q : ℚ) : |f.roundValue .rz q| ≤ |q| := by
  have := steps_mul_ulp_le (RoundingMode.pick_rz (decide (q < 0)) (f.ratio_nonneg q))
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℚ) (f.steps .rz q)) (f.ulp_pos q).le
  unfold roundValue
  split
  · rw [abs_neg, abs_of_nonneg h0]; exact this
  · rw [abs_of_nonneg h0]; exact this

/-! ## No overflow below the largest finite number -/

/-- The significand of the largest finite number has at most `manBits + 1` bits. -/
theorem topSig_lt (f : FloatFormat) :
    f.fieldSig f.topFinite.1 f.topFinite.2 < 2 ^ (f.manBits + 1) := by
  have hp : 0 < 2 ^ f.manBits := Nat.two_pow_pos _
  rw [Nat.pow_succ]
  unfold fieldSig topFinite
  split <;> (try dsimp only) <;> split_ifs <;> omega

theorem emin_le_topExp (f : FloatFormat) : f.emin ≤ f.fieldExp f.topFinite.1 := by
  unfold emin fieldExp
  by_cases hs : f.subnormals = true <;> by_cases hE : f.topFinite.1 = 0 <;> simp [hs, hE]
  omega

/-- The largest finite number is a multiple of the unit in the last place at any `q` that
is not larger. -/
theorem exists_maxFinite_eq (f : FloatFormat) {q : ℚ} (hq : q ≠ 0) (h : |q| ≤ f.maxFinite) :
    ∃ N : ℕ, f.maxFinite = (N : ℚ) * f.ulp q := by
  have hM : f.maxFinite = (f.fieldSig f.topFinite.1 f.topFinite.2 : ℚ) *
      pow2 (f.fieldExp f.topFinite.1 - (f.manBits : ℤ)) := rfl
  have habs : 0 < q.abs := by rw [ratAbs_eq]; exact abs_pos.mpr hq
  have hlt : f.maxFinite < pow2 (f.fieldExp f.topFinite.1 + 1) := by
    rw [hM, show f.fieldExp f.topFinite.1 + 1 =
      ((f.manBits + 1 : ℕ) : ℤ) + (f.fieldExp f.topFinite.1 - (f.manBits : ℤ)) by push_cast; ring,
      pow2_add, pow2_natCast]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast f.topSig_lt) (pow2_pos _)
  have he : max (ilog2 q.abs) f.emin ≤ f.fieldExp f.topFinite.1 := by
    apply max_le
    · have h1 := (ilog2_spec habs).1
      rw [ratAbs_eq] at h1 ⊢
      have := pow2_lt_pow2.mp (lt_of_le_of_lt (h1.trans h) hlt)
      omega
    · exact f.emin_le_topExp
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr he)
  refine ⟨f.fieldSig f.topFinite.1 f.topFinite.2 * 2 ^ d, ?_⟩
  rw [hM, f.ulp_of_ne_zero hq, show f.fieldExp f.topFinite.1 - (f.manBits : ℤ) =
    (d : ℤ) + (max (ilog2 q.abs) f.emin - (f.manBits : ℤ)) by omega, pow2_add, pow2_natCast]
  push_cast
  ring

theorem steps_mul_ulp_le_maxFinite (f : FloatFormat) (m : RoundingMode) {q : ℚ}
    (h : |q| ≤ f.maxFinite) : (f.steps m q : ℚ) * f.ulp q ≤ f.maxFinite := by
  have hu := f.ulp_pos q
  by_cases hq : q = 0
  · subst hq
    simpa [steps_zero] using h
  · obtain ⟨N, hN⟩ := f.exists_maxFinite_eq hq h
    rw [hN]
    apply mul_le_mul_of_nonneg_right _ hu.le
    have : q.abs / f.ulp q ≤ N := by
      rw [div_le_iff₀ hu, ratAbs_eq, ← hN]; exact h
    exact_mod_cast RoundingMode.pick_le_of_le m _ (f.ratio_nonneg q) this

/-- The rounded value is not beyond the largest finite number either. -/
theorem abs_roundValue_le_maxFinite (f : FloatFormat) (m : RoundingMode) {q : ℚ}
    (h : |q| ≤ f.maxFinite) : |f.roundValue m q| ≤ f.maxFinite := by
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℚ) (f.steps m q)) (f.ulp_pos q).le
  unfold roundValue
  split
  · rw [abs_neg, abs_of_nonneg h0]; exact f.steps_mul_ulp_le_maxFinite m h
  · rw [abs_of_nonneg h0]; exact f.steps_mul_ulp_le_maxFinite m h

/-- Rounding a rational that is not beyond the largest finite number gives the number
`roundValue`. -/
theorem toRat?_roundRat (f : FloatFormat) (m : RoundingMode) {q : ℚ} (nz : Bool)
    (h : |q| ≤ f.maxFinite) : (f.roundRat m q nz).toRat? = some (f.roundValue m q) := by
  by_cases hq : q = 0
  · subst hq
    simp [roundRat, FVal.toRat?, roundValue_zero]
  · have hno := not_lt.mpr (f.steps_mul_ulp_le_maxFinite m h)
    rw [roundRat_eq f m nz hq]
    simp only [hno, ↓reduceIte]
    unfold roundValue
    by_cases h0 : (f.steps m q : ℚ) * f.ulp q = 0 <;> by_cases hn : q < 0 <;>
      simp [h0, hn, FVal.toRat?]

/-- What rounding a rational that is not beyond the largest finite number gives, as a
value: a zero with the sign of `q`, or the number `roundValue`. -/
theorem roundRat_of_le (f : FloatFormat) (m : RoundingMode) {q : ℚ} (nz : Bool) (hq : q ≠ 0)
    (h : |q| ≤ f.maxFinite) :
    f.roundRat m q nz =
      if f.roundValue m q = 0 then .zero (decide (q < 0)) else .finite (f.roundValue m q) := by
  have hno := not_lt.mpr (f.steps_mul_ulp_le_maxFinite m h)
  rw [roundRat_eq f m nz hq]
  simp only [hno, ↓reduceIte]
  unfold roundValue
  by_cases h0 : (f.steps m q : ℚ) * f.ulp q = 0 <;> by_cases hn : q < 0 <;> simp [h0, hn]

/-- Rounding a value that is a number not beyond the largest finite number gives the
number `roundValue`. -/
theorem toRat?_round (f : FloatFormat) (m : RoundingMode) {v : FVal} {q : ℚ}
    (hv : v.toRat? = some q) (h : |q| ≤ f.maxFinite) :
    (f.round m v).toRat? = some (f.roundValue m q) := by
  cases v with
  | nan => simp [FVal.toRat?] at hv
  | inf n => simp [FVal.toRat?] at hv
  | zero n =>
    simp only [FVal.toRat?, Option.some.injEq] at hv
    subst hv
    simp [round, FVal.toRat?, roundValue_zero]
  | finite p =>
    simp only [FVal.toRat?, Option.some.injEq] at hv
    subst hv
    exact f.toRat?_roundRat m false h

/-! ## A lower bound -/

/-- The largest finite number is below the end of its binade. -/
theorem maxFinite_lt (f : FloatFormat) :
    f.maxFinite < pow2 (f.fieldExp f.topFinite.1 + 1) := by
  have hM : f.maxFinite = (f.fieldSig f.topFinite.1 f.topFinite.2 : ℚ) *
      pow2 (f.fieldExp f.topFinite.1 - (f.manBits : ℤ)) := rfl
  rw [hM, show f.fieldExp f.topFinite.1 + 1 =
    ((f.manBits + 1 : ℕ) : ℤ) + (f.fieldExp f.topFinite.1 - (f.manBits : ℤ)) by push_cast; ring,
    pow2_add, pow2_natCast]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast f.topSig_lt) (pow2_pos _)

/-- In and above the lowest binade, the magnitude of the rounded value is not below the
start of the binade of the exact one. -/
theorem pow2_ilog2_le (f : FloatFormat) (m : RoundingMode) {q : ℚ} (hq : q ≠ 0)
    (h : f.emin ≤ ilog2 q.abs) : pow2 (ilog2 q.abs) ≤ (f.steps m q : ℚ) * f.ulp q := by
  have habs : 0 < q.abs := by rw [ratAbs_eq]; exact abs_pos.mpr hq
  have hu := f.ulp_pos q
  have hul : f.ulp q = pow2 (ilog2 q.abs - (f.manBits : ℤ)) := by
    rw [f.ulp_of_ne_zero hq, max_eq_left h]
  have hsplit : pow2 (ilog2 q.abs) = ((2 ^ f.manBits : ℕ) : ℚ) * f.ulp q := by
    rw [hul, ← pow2_natCast, ← pow2_add]; congr 1; ring
  rw [hsplit]
  apply mul_le_mul_of_nonneg_right _ hu.le
  have : ((2 ^ f.manBits : ℕ) : ℚ) ≤ q.abs / f.ulp q := by
    rw [le_div_iff₀ hu, ← hsplit]; exact (ilog2_spec habs).1
  exact_mod_cast RoundingMode.le_pick_of_le m _ (f.ratio_nonneg q) this

theorem pow2_le_steps_mul_ulp (f : FloatFormat) (m : RoundingMode) {q : ℚ} {B : ℤ}
    (hB : f.emin ≤ B) (hq : pow2 B ≤ |q|) : pow2 B ≤ (f.steps m q : ℚ) * f.ulp q := by
  have hpos : 0 < |q| := lt_of_lt_of_le (pow2_pos _) hq
  have hq0 : q ≠ 0 := abs_pos.mp hpos
  have habs : 0 < q.abs := by rw [ratAbs_eq]; exact hpos
  have hlog : B ≤ ilog2 q.abs := by
    have hq' : pow2 B ≤ q.abs := by rw [ratAbs_eq]; exact hq
    have := pow2_lt_pow2.mp (lt_of_le_of_lt hq' (ilog2_spec habs).2)
    omega
  exact (pow2_le_pow2.mpr hlog).trans (f.pow2_ilog2_le m hq0 (hB.trans hlog))

/-- If the exact value is at least `2^B` in magnitude, for a `B` not below the lowest
binade, the rounded value is too. -/
theorem le_abs_roundValue (f : FloatFormat) (m : RoundingMode) {q : ℚ} {B : ℤ}
    (hB : f.emin ≤ B) (hq : pow2 B ≤ |q|) : pow2 B ≤ |f.roundValue m q| := by
  have hlow := f.pow2_le_steps_mul_ulp m hB hq
  have h0 := (pow2_pos B).le.trans hlow
  unfold roundValue
  split
  · rw [abs_neg, abs_of_nonneg h0]; exact hlow
  · rw [abs_of_nonneg h0]; exact hlow

/-- If the exact value is at least `2^B` in magnitude, for a `B` in the range of the
format, a finite result of rounding is too. -/
theorem le_abs_of_roundRat_eq_finite (f : FloatFormat) (m : RoundingMode) {q r : ℚ} {B : ℤ}
    (nz : Bool) (hB : f.emin ≤ B) (hM : pow2 B ≤ f.maxFinite) (hq : pow2 B ≤ |q|)
    (h : f.roundRat m q nz = .finite r) : pow2 B ≤ |r| := by
  have hpos : 0 < |q| := lt_of_lt_of_le (pow2_pos _) hq
  have hq0 : q ≠ 0 := abs_pos.mp hpos
  have hlow : pow2 B ≤ (f.steps m q : ℚ) * f.ulp q := f.pow2_le_steps_mul_ulp m hB hq
  have hM0 : 0 ≤ f.maxFinite := (pow2_pos B).le.trans hM
  rw [roundRat_eq f m nz hq0] at h
  split_ifs at h <;> simp only [FVal.finite.injEq] at h <;> subst h
  all_goals first
    | (rw [abs_neg, abs_of_nonneg hM0]; exact hM)
    | (rw [abs_of_nonneg hM0]; exact hM)
    | (rw [abs_neg, abs_of_nonneg ((pow2_pos B).le.trans hlow)]; exact hlow)
    | (rw [abs_of_nonneg ((pow2_pos B).le.trans hlow)]; exact hlow)

/-! ## The size of the unit in the last place -/

theorem ulp_of_le {f : FloatFormat} {q : ℚ} (h : f.emin ≤ ilog2 q.abs) (hq : q ≠ 0) :
    f.ulp q ≤ pow2 (-(f.manBits : ℤ)) * |q| := by
  have habs : 0 < q.abs := by rw [ratAbs_eq]; exact abs_pos.mpr hq
  rw [f.ulp_of_ne_zero hq, max_eq_left h,
    show ilog2 q.abs - (f.manBits : ℤ) = -(f.manBits : ℤ) + ilog2 q.abs by ring, pow2_add]
  have := (ilog2_spec habs).1
  rw [ratAbs_eq] at this ⊢
  exact mul_le_mul_of_nonneg_left this (pow2_pos _).le

/-- The unit is at most `2^-manBits * |q|`, or it is the unit of the lowest binade. -/
theorem ulp_le_max (f : FloatFormat) (q : ℚ) :
    f.ulp q ≤ max (pow2 (-(f.manBits : ℤ)) * |q|) (pow2 (f.emin - (f.manBits : ℤ))) := by
  by_cases hq : q = 0
  · rw [hq, ulp_zero]; exact le_max_right _ _
  · rcases le_total f.emin (ilog2 q.abs) with h | h
    · exact (ulp_of_le h hq).trans (le_max_left _ _)
    · rw [f.ulp_of_ne_zero hq, max_eq_right h]; exact le_max_right _ _

/-- For a `q` that is not below the lowest binade, the unit is at most
`2^-manBits * |q|`. -/
theorem ulp_le_of_normal (f : FloatFormat) {q : ℚ} (h : pow2 f.emin ≤ |q|) :
    f.ulp q ≤ pow2 (-(f.manBits : ℤ)) * |q| := by
  have hpos : 0 < |q| := lt_of_lt_of_le (pow2_pos _) h
  have hq : q ≠ 0 := abs_pos.mp hpos
  have habs : 0 < q.abs := by rw [ratAbs_eq]; exact hpos
  have h2 := (ilog2_spec habs).2
  rw [ratAbs_eq] at h2
  have := pow2_lt_pow2.mp (lt_of_le_of_lt h h2)
  exact ulp_of_le (by rw [ratAbs_eq]; omega) hq

/-! ## The error in terms of the exact value -/

/-- The relative error of rounding: `2^-(manBits+1)` to nearest, `2^-manBits`
otherwise. -/
def relErr (f : FloatFormat) (m : RoundingMode) : ℚ := m.slack * pow2 (-(f.manBits : ℤ))

/-- The absolute error of rounding in the lowest binade: half the smallest positive
number of a format with subnormals when rounding to nearest, all of it otherwise. -/
def absErr (f : FloatFormat) (m : RoundingMode) : ℚ :=
  m.slack * pow2 (f.emin - (f.manBits : ℤ))

theorem relErr_pos (f : FloatFormat) (m : RoundingMode) : 0 < f.relErr m :=
  mul_pos m.slack_pos (pow2_pos _)

theorem absErr_pos (f : FloatFormat) (m : RoundingMode) : 0 < f.absErr m :=
  mul_pos m.slack_pos (pow2_pos _)

/-- The absolute error is at most the smallest normal number. -/
theorem absErr_le (f : FloatFormat) (m : RoundingMode) : f.absErr m ≤ pow2 f.emin := by
  unfold absErr
  calc m.slack * pow2 (f.emin - (f.manBits : ℤ)) ≤ 1 * pow2 f.emin :=
        mul_le_mul m.slack_le_one (pow2_le_pow2.mpr (by omega)) (pow2_pos _).le (by norm_num)
    _ = pow2 f.emin := one_mul _

/-- The error of rounding is at most the relative error times the magnitude, or at most
the absolute error. -/
theorem abs_roundValue_sub_le_max (f : FloatFormat) (m : RoundingMode) (q : ℚ) :
    |f.roundValue m q - q| ≤ max (f.relErr m * |q|) (f.absErr m) := by
  refine (f.abs_roundValue_sub_le m q).trans ?_
  have := mul_le_mul_of_nonneg_left (f.ulp_le_max q) m.slack_pos.le
  rw [mul_max_of_nonneg _ _ m.slack_pos.le, ← mul_assoc] at this
  exact this

theorem abs_roundValue_sub_le_add (f : FloatFormat) (m : RoundingMode) (q : ℚ) :
    |f.roundValue m q - q| ≤ f.relErr m * |q| + f.absErr m := by
  refine (f.abs_roundValue_sub_le_max m q).trans (max_le ?_ ?_)
  · linarith [f.absErr_pos m]
  · linarith [mul_nonneg (f.relErr_pos m).le (abs_nonneg q)]

/-- For an exact value that is not below the lowest binade, the error of rounding is at
most the relative error times the magnitude. -/
theorem abs_roundValue_sub_le_rel (f : FloatFormat) (m : RoundingMode) {q : ℚ}
    (h : pow2 f.emin ≤ |q|) : |f.roundValue m q - q| ≤ f.relErr m * |q| := by
  refine (f.abs_roundValue_sub_le m q).trans ?_
  have := mul_le_mul_of_nonneg_left (f.ulp_le_of_normal h) m.slack_pos.le
  rw [← mul_assoc] at this
  exact this

/-- The standard model of rounding: the result is `q * (1 + δ) + η` with a small relative
part `δ` and a small absolute part `η`, one of which is zero. -/
theorem roundValue_model (f : FloatFormat) (m : RoundingMode) (q : ℚ) :
    ∃ δ η : ℚ, f.roundValue m q = q * (1 + δ) + η ∧ |δ| ≤ f.relErr m ∧ |η| ≤ f.absErr m ∧
      δ * η = 0 := by
  by_cases h : |f.roundValue m q - q| ≤ f.relErr m * |q|
  · by_cases hq : q = 0
    · subst hq
      exact ⟨0, 0, by simp [roundValue_zero], by simpa using (f.relErr_pos m).le,
        by simpa using (f.absErr_pos m).le, by simp⟩
    · refine ⟨(f.roundValue m q - q) / q, 0, by field_simp; ring, ?_,
        by simpa using (f.absErr_pos m).le, by simp⟩
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hq)]
      exact h
  · refine ⟨0, f.roundValue m q - q, by ring, by simpa using (f.relErr_pos m).le, ?_, by simp⟩
    rcases le_max_iff.mp (f.abs_roundValue_sub_le_max m q) with h' | h'
    · exact absurd h' h
    · exact h'

/-! ## The constants of single and double precision -/

theorem binary32_maxFinite : binary32.maxFinite = 2 ^ 128 - 2 ^ 104 := by
  norm_num [maxFinite, topFinite, fieldValue, fieldSig, fieldExp, bias, binary32, pow2_eq]

theorem binary32_emin : binary32.emin = -126 := by decide

theorem binary32_relErr_rn : binary32.relErr .rn = 2 ^ (-24 : ℤ) := by
  norm_num [relErr, RoundingMode.slack, RoundingMode.isNearest, binary32, pow2_eq]

theorem binary32_absErr_rn : binary32.absErr .rn = 2 ^ (-150 : ℤ) := by
  rw [absErr, binary32_emin]
  norm_num [RoundingMode.slack, RoundingMode.isNearest, binary32, pow2_eq]

set_option exponentiation.threshold 2000 in
theorem binary64_maxFinite : binary64.maxFinite = 2 ^ 1024 - 2 ^ 971 := by
  norm_num [maxFinite, topFinite, fieldValue, fieldSig, fieldExp, bias, binary64, pow2_eq]

theorem binary64_emin : binary64.emin = -1022 := by decide

theorem binary64_relErr_rn : binary64.relErr .rn = 2 ^ (-53 : ℤ) := by
  norm_num [relErr, RoundingMode.slack, RoundingMode.isNearest, binary64, pow2_eq]

set_option exponentiation.threshold 2000 in
theorem binary64_absErr_rn : binary64.absErr .rn = 2 ^ (-1075 : ℤ) := by
  rw [absErr, binary64_emin]
  norm_num [RoundingMode.slack, RoundingMode.isNearest, binary64, pow2_eq]

end FloatFormat

/-! ## The real view -/

namespace FVal

/-- The real number a value stands for, if it is one. Both zeros are 0; an infinity and a
NaN are no number. -/
noncomputable def toReal? (v : FVal) : Option ℝ := v.toRat?.map fun q => (q : ℝ)

theorem toReal?_eq_some {v : FVal} {x : ℝ} :
    v.toReal? = some x ↔ ∃ q : ℚ, v.toRat? = some q ∧ (q : ℝ) = x := by
  unfold toReal?
  cases v.toRat? <;> simp

end FVal

namespace FloatFormat

/-- Rounding a number that is not beyond the largest finite number gives a number, and the
error is at most the relative error times the magnitude, or at most the absolute error. -/
theorem toReal?_round (f : FloatFormat) (m : RoundingMode) {v : FVal} {x : ℝ}
    (hv : v.toReal? = some x) (h : |x| ≤ (f.maxFinite : ℝ)) :
    ∃ y : ℝ, (f.round m v).toReal? = some y ∧
      |y - x| ≤ max ((f.relErr m : ℝ) * |x|) (f.absErr m) := by
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hv
  have hq' : |q| ≤ f.maxFinite := by exact_mod_cast h
  refine ⟨(f.roundValue m q : ℚ), ?_, ?_⟩
  · rw [FVal.toReal?_eq_some]; exact ⟨_, f.toRat?_round m hq hq', rfl⟩
  · exact_mod_cast f.abs_roundValue_sub_le_max m q

/-- Rounding a number between the smallest normal and the largest finite number: the error
is at most the relative error times the magnitude. -/
theorem toReal?_round_of_normal (f : FloatFormat) (m : RoundingMode) {v : FVal} {x : ℝ}
    (hv : v.toReal? = some x) (h : |x| ≤ (f.maxFinite : ℝ)) (hn : (pow2 f.emin : ℝ) ≤ |x|) :
    ∃ y : ℝ, (f.round m v).toReal? = some y ∧ |y - x| ≤ (f.relErr m : ℝ) * |x| := by
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hv
  have hq' : |q| ≤ f.maxFinite := by exact_mod_cast h
  have hn' : pow2 f.emin ≤ |q| := by exact_mod_cast hn
  refine ⟨(f.roundValue m q : ℚ), ?_, ?_⟩
  · rw [FVal.toReal?_eq_some]; exact ⟨_, f.toRat?_round m hq hq', rfl⟩
  · exact_mod_cast f.abs_roundValue_sub_le_rel m hn'

/-- The standard model of rounding, over the reals. -/
theorem toReal?_round_model (f : FloatFormat) (m : RoundingMode) {v : FVal} {x : ℝ}
    (hv : v.toReal? = some x) (h : |x| ≤ (f.maxFinite : ℝ)) :
    ∃ y δ η : ℝ, (f.round m v).toReal? = some y ∧ y = x * (1 + δ) + η ∧
      |δ| ≤ (f.relErr m : ℝ) ∧ |η| ≤ (f.absErr m : ℝ) ∧ δ * η = 0 := by
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hv
  have hq' : |q| ≤ f.maxFinite := by exact_mod_cast h
  obtain ⟨δ, η, h1, h2, h3, h4⟩ := f.roundValue_model m q
  refine ⟨(f.roundValue m q : ℚ), δ, η, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FVal.toReal?_eq_some]; exact ⟨_, f.toRat?_round m hq hq', rfl⟩
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

/-- Rounding toward negative infinity does not go above the exact value, and rounding
toward positive infinity not below. -/
theorem toReal?_round_directed (f : FloatFormat) {v : FVal} {x : ℝ}
    (hv : v.toReal? = some x) (h : |x| ≤ (f.maxFinite : ℝ)) :
    (∃ y : ℝ, (f.round .rm v).toReal? = some y ∧ y ≤ x) ∧
      ∃ y : ℝ, (f.round .rp v).toReal? = some y ∧ x ≤ y := by
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hv
  have hq' : |q| ≤ f.maxFinite := by exact_mod_cast h
  refine ⟨⟨(f.roundValue .rm q : ℚ), ?_, ?_⟩, ⟨(f.roundValue .rp q : ℚ), ?_, ?_⟩⟩
  · rw [FVal.toReal?_eq_some]; exact ⟨_, f.toRat?_round .rm hq hq', rfl⟩
  · exact_mod_cast f.roundValue_rm_le q
  · rw [FVal.toReal?_eq_some]; exact ⟨_, f.toRat?_round .rp hq hq', rfl⟩
  · exact_mod_cast f.le_roundValue_rp q

/-! ## Single and double precision, to nearest -/

/-- Single precision, to nearest: the error is at most `2^-24` of the magnitude, or at
most `2^-150`. -/
theorem round_binary32_rn {v : FVal} {x : ℝ} (hv : v.toReal? = some x)
    (hx : |x| ≤ 2 ^ 128 - 2 ^ 104) :
    ∃ y : ℝ, (binary32.round .rn v).toReal? = some y ∧
      |y - x| ≤ max (2 ^ (-24 : ℤ) * |x|) (2 ^ (-150 : ℤ)) := by
  have := binary32.toReal?_round .rn hv (by rw [binary32_maxFinite]; push_cast; exact hx)
  rw [binary32_relErr_rn, binary32_absErr_rn] at this
  push_cast at this
  exact this

/-- Single precision, to nearest, for a number that is not below the smallest normal
number `2^-126`: the error is at most `2^-24` of the magnitude. -/
theorem round_binary32_rn_of_normal {v : FVal} {x : ℝ} (hv : v.toReal? = some x)
    (hx : |x| ≤ 2 ^ 128 - 2 ^ 104) (hn : 2 ^ (-126 : ℤ) ≤ |x|) :
    ∃ y : ℝ, (binary32.round .rn v).toReal? = some y ∧ |y - x| ≤ 2 ^ (-24 : ℤ) * |x| := by
  have := binary32.toReal?_round_of_normal .rn hv
    (by rw [binary32_maxFinite]; push_cast; exact hx)
    (by rw [binary32_emin, pow2_eq]; push_cast; exact hn)
  rw [binary32_relErr_rn] at this
  push_cast at this
  exact this

set_option exponentiation.threshold 2000 in
/-- Double precision, to nearest: the error is at most `2^-53` of the magnitude, or at
most `2^-1075`. -/
theorem round_binary64_rn {v : FVal} {x : ℝ} (hv : v.toReal? = some x)
    (hx : |x| ≤ 2 ^ 1024 - 2 ^ 971) :
    ∃ y : ℝ, (binary64.round .rn v).toReal? = some y ∧
      |y - x| ≤ max (2 ^ (-53 : ℤ) * |x|) (2 ^ (-1075 : ℤ)) := by
  have := binary64.toReal?_round .rn hv (by rw [binary64_maxFinite]; push_cast; exact hx)
  rw [binary64_relErr_rn, binary64_absErr_rn] at this
  push_cast at this
  exact this

set_option exponentiation.threshold 2000 in
/-- Double precision, to nearest, for a number that is not below the smallest normal
number `2^-1022`: the error is at most `2^-53` of the magnitude. -/
theorem round_binary64_rn_of_normal {v : FVal} {x : ℝ} (hv : v.toReal? = some x)
    (hx : |x| ≤ 2 ^ 1024 - 2 ^ 971) (hn : 2 ^ (-1022 : ℤ) ≤ |x|) :
    ∃ y : ℝ, (binary64.round .rn v).toReal? = some y ∧ |y - x| ≤ 2 ^ (-53 : ℤ) * |x| := by
  have := binary64.toReal?_round_of_normal .rn hv
    (by rw [binary64_maxFinite]; push_cast; exact hx)
    (by rw [binary64_emin, pow2_eq]; push_cast; exact hn)
  rw [binary64_relErr_rn] at this
  push_cast at this
  exact this

end FloatFormat

end PTX
