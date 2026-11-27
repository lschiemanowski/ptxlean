module

public import PTXLean.Instructions
public import PTXLean.Reals.Round
public import PTXLean.Reals.Encode

/-!
# What the floating-point instructions share, on numbers

`PTXLean/Instructions/Floats.lean` has what an instruction does around the one rounding
step: `.ftz` on inputs and results, `.sat`. This file says what each of them does to a
value that is a number, so that the statement about an instruction (`Reals/Fma.lean`) is
put together from these and the rounding theorem (`Reals/Round.lean`).

* **The exact operations.** The exact product, sum and `x * y + z` of numbers is that
  number (`FVal.toRat?_mul`, `toRat?_add`, `toRat?_fma`, and `toReal?_mul`, `toReal?_add`,
  `toReal?_fma` over the reals). The signs of zeros, which the
  exact operations keep track of, do not show in the number.
* **An input with `.ftz`** is `flushValue`: zero if it is below the smallest normal number
  of the format, unchanged otherwise (`toRat?_flush`). It moves by at most the smallest
  normal number (`abs_flushValue_sub_le`), and not at all if it is zero or not below it
  (`flushValue_of_normal`).
* **A result with `.ftz`** is zero if `flushes fmt m q` holds for the exact value `q`, and
  the rounded value otherwise (`toRat?_roundFtz`). `flushes` is the test the instruction
  makes, on rationals: `q` rounded to the precision of the format without a lower bound
  on the exponent is not zero and below the smallest normal number
  (`isTiny_round_unbounded`). So the statement fixes the result; an instruction that
  never flushed would not satisfy it. What follows from it: a flushed `q` is below the
  smallest normal number (`abs_lt_of_flushes`), and a `q` that is not below it is never
  flushed (`not_flushes_of_normal`, `toRat?_roundFtz_of_normal`). For an error bound the
  weaker `toRat?_roundFtz_cases` is enough: the result is zero and `q` is below the
  smallest normal number, or it is the rounded value. What is needed of the format
  without a lower bound is proved for every format (`unbounded_emin_le`,
  `pow2_emin_le_unbounded_maxFinite`), and that it reaches above the format for every
  format with an exponent field (`maxFinite_le_unbounded`).
* **`.sat`** gives the number clamped to the range from 0 to 1 (`toRat?_saturate`), is a
  number from 0 to 1 for every value (`saturate_range`), and clamping does not move two
  numbers apart (`abs_clamp_sub_le`).
* **An operand that holds a number**: `ReadsNum d id t a s fmt x` says that thread `id`
  reads the operand `a` as bits that stand for the number `x` in the format. The laws of
  the instructions over the reals take their sources this way.
* **The result has an encoding** in a format laid out like the IEEE 754 ones, after the
  rounding step with `.ftz` or without and after `.sat` (`representable_roundFtz`,
  `representable_saturate`), so `writeFloat` writes it and does not stop
  (`writeFloat_of_encode?` in `PTXLean/Instructions/Floats.lean`).
-/

@[expose] public section

namespace PTX

/-! ## The exact operations -/

namespace FVal

theorem toRat?_ofRat (q : ℚ) (nz : Bool) : (ofRat q nz).toRat? = some q := by
  unfold ofRat
  split <;> simp_all [toRat?]

/-- The exact product of two numbers is their product. -/
theorem toRat?_mul {x y : FVal} {p q : ℚ} (hx : x.toRat? = some p) (hy : y.toRat? = some q) :
    (x.mul y).toRat? = some (p * q) := by
  cases x <;> cases y <;> simp only [toRat?, Option.some.injEq, reduceCtorEq] at hx hy <;>
    subst hx <;> subst hy <;> simp [toRat?, mul]

/-- The exact sum of two numbers is their sum. -/
theorem toRat?_add {x y : FVal} {p q : ℚ} (hx : x.toRat? = some p) (hy : y.toRat? = some q)
    (nz : Bool) : (x.add y nz).toRat? = some (p + q) := by
  cases x <;> cases y <;> simp only [toRat?, Option.some.injEq, reduceCtorEq] at hx hy <;>
    subst hx <;> subst hy <;> first | exact toRat?_ofRat _ _ | simp [toRat?, add]

/-- The exact `x * y + z` of three numbers is that number. -/
theorem toRat?_fma {x y z : FVal} {p q r : ℚ} (hx : x.toRat? = some p) (hy : y.toRat? = some q)
    (hz : z.toRat? = some r) (nz : Bool) : (x.fma y z nz).toRat? = some (p * q + r) :=
  toRat?_add (toRat?_mul hx hy) hz nz

/-- The same over the reals. -/
theorem toReal?_mul {a b : FVal} {x y : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y) :
    (a.mul b).toReal? = some (x * y) := by
  obtain ⟨p, hp, rfl⟩ := toReal?_eq_some.mp ha
  obtain ⟨q, hq, rfl⟩ := toReal?_eq_some.mp hb
  exact toReal?_eq_some.mpr ⟨_, toRat?_mul hp hq, by push_cast; rfl⟩

theorem toReal?_add {a b : FVal} {x y : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y)
    (nz : Bool) : (a.add b nz).toReal? = some (x + y) := by
  obtain ⟨p, hp, rfl⟩ := toReal?_eq_some.mp ha
  obtain ⟨q, hq, rfl⟩ := toReal?_eq_some.mp hb
  exact toReal?_eq_some.mpr ⟨_, toRat?_add hp hq nz, by push_cast; rfl⟩

theorem toReal?_fma {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x)
    (hb : b.toReal? = some y) (hc : c.toReal? = some z) (nz : Bool) :
    (a.fma b c nz).toReal? = some (x * y + z) :=
  toReal?_add (toReal?_mul ha hb) hc nz

end FVal

namespace Instructions

/-! ## Inputs with `.ftz` -/

/-- A number as `.ftz` sees it as an input: zero if it is below the smallest normal
number. -/
def flushValue (fmt : FloatFormat) (x : ℚ) : ℚ := if |x| < pow2 fmt.emin then 0 else x

theorem toRat?_flush (fmt : FloatFormat) {v : FVal} {x : ℚ} (h : v.toRat? = some x) :
    (flush fmt v).toRat? = some (flushValue fmt x) := by
  cases v with
  | nan => simp [FVal.toRat?] at h
  | inf n => simp [FVal.toRat?] at h
  | zero n =>
    simp only [FVal.toRat?, Option.some.injEq] at h
    subst h
    simp [flush, isTiny, flushValue, FVal.toRat?]
  | finite p =>
    simp only [FVal.toRat?, Option.some.injEq] at h
    subst h
    unfold flush flushValue
    simp only [isTiny, decide_eq_true_eq, ratAbs_eq]
    split <;> simp [FVal.toRat?]

theorem abs_flushValue_le (fmt : FloatFormat) (x : ℚ) : |flushValue fmt x| ≤ |x| := by
  unfold flushValue; split <;> simp

/-- Flushing moves an input by at most the smallest normal number. -/
theorem abs_flushValue_sub_le (fmt : FloatFormat) (x : ℚ) :
    |flushValue fmt x - x| ≤ pow2 fmt.emin := by
  unfold flushValue
  split
  · next h => simpa using h.le
  · simpa using (pow2_pos _).le

/-- An input that is zero or not below the smallest normal number is not changed. -/
theorem flushValue_of_normal {fmt : FloatFormat} {x : ℚ} (h : x = 0 ∨ pow2 fmt.emin ≤ |x|) :
    flushValue fmt x = x := by
  unfold flushValue
  rcases h with rfl | h
  · simp
  · simp [not_lt.mpr h]

/-! ## Results with `.ftz` -/

/-- The format without a lower bound reaches below the format. -/
theorem unbounded_emin_le (fmt : FloatFormat) : (unbounded fmt).emin ≤ fmt.emin := by
  have : 2 ^ (fmt.expBits - 1) ≤ 2 ^ (2 * fmt.expBits + 2 - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : fmt.bias ≤ (unbounded fmt).bias := Nat.sub_le_sub_right this 1
  have hs : (unbounded fmt).subnormals = fmt.subnormals := rfl
  unfold FloatFormat.emin
  rw [hs]
  split <;> omega

theorem unbounded_topExp (fmt : FloatFormat) :
    (unbounded fmt).topFinite.1 ≠ 0 ∧
      1 ≤ (unbounded fmt).fieldExp (unbounded fmt).topFinite.1 ∧
      ((2 ^ (2 * fmt.expBits + 1) : ℕ) : ℤ) - 1 ≤
        (unbounded fmt).fieldExp (unbounded fmt).topFinite.1 := by
  have hK : 2 ≤ 2 ^ (2 * fmt.expBits + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 * fmt.expBits + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2K : 2 ^ (2 * fmt.expBits + 2) = 2 * 2 ^ (2 * fmt.expBits + 1) := by
    rw [Nat.pow_succ]; omega
  have hb : (unbounded fmt).bias = 2 ^ (2 * fmt.expBits + 1) - 1 := by
    simp [FloatFormat.bias, unbounded]
  have hE : 2 * 2 ^ (2 * fmt.expBits + 1) - 2 ≤ (unbounded fmt).topFinite.1 := by
    cases hsp : fmt.specials <;> by_cases hm : fmt.manBits = 0 <;>
      simp only [FloatFormat.topFinite, unbounded, hsp, hm, ↓reduceIte] <;> omega
  refine ⟨by omega, ?_, ?_⟩ <;>
  · unfold FloatFormat.fieldExp
    rw [hb]
    split_ifs <;> omega

/-- The largest finite number of the format without a lower bound is at least the start
of its binade. -/
theorem pow2_topExp_le_unbounded_maxFinite (fmt : FloatFormat) :
    pow2 ((unbounded fmt).fieldExp (unbounded fmt).topFinite.1) ≤ (unbounded fmt).maxFinite := by
  obtain ⟨hE, -, -⟩ := unbounded_topExp fmt
  have hM : (unbounded fmt).maxFinite =
      ((unbounded fmt).fieldSig (unbounded fmt).topFinite.1 (unbounded fmt).topFinite.2 : ℚ) *
      pow2 ((unbounded fmt).fieldExp (unbounded fmt).topFinite.1 - (fmt.manBits : ℤ)) := rfl
  have hsig : 2 ^ fmt.manBits ≤
      (unbounded fmt).fieldSig (unbounded fmt).topFinite.1 (unbounded fmt).topFinite.2 := by
    unfold FloatFormat.fieldSig
    split_ifs with hc
    · exact absurd hc.1 hE
    · have hm : (unbounded fmt).manBits = fmt.manBits := rfl
      rw [hm]
      omega
  calc pow2 ((unbounded fmt).fieldExp (unbounded fmt).topFinite.1)
      = ((2 ^ fmt.manBits : ℕ) : ℚ) *
        pow2 ((unbounded fmt).fieldExp (unbounded fmt).topFinite.1 - (fmt.manBits : ℤ)) := by
        rw [← pow2_natCast, ← pow2_add]; congr 1; ring
    _ ≤ _ := by
        rw [hM]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsig) (pow2_pos _).le

/-- The smallest normal number of the format is in the range of the format without a
lower bound. -/
theorem pow2_emin_le_unbounded_maxFinite (fmt : FloatFormat) :
    pow2 fmt.emin ≤ (unbounded fmt).maxFinite := by
  obtain ⟨-, hexp, -⟩ := unbounded_topExp fmt
  have hemin : fmt.emin ≤ 1 := by
    simp only [FloatFormat.emin]; split <;> omega
  exact (pow2_le_pow2.mpr (by omega)).trans (pow2_topExp_le_unbounded_maxFinite fmt)

/-- The format without a lower bound reaches above the format too, if the format has an
exponent field at all. -/
theorem maxFinite_le_unbounded (fmt : FloatFormat) (h1 : 1 ≤ fmt.expBits) :
    fmt.maxFinite ≤ (unbounded fmt).maxFinite := by
  obtain ⟨-, -, hK⟩ := unbounded_topExp fmt
  have hA : 2 ^ fmt.expBits = 2 * 2 ^ (fmt.expBits - 1) := by
    have : 2 ^ (fmt.expBits - 1 + 1) = 2 ^ (fmt.expBits - 1) * 2 :=
      Nat.pow_succ 2 (fmt.expBits - 1)
    rw [Nat.sub_add_cancel h1] at this
    omega
  have hA1 : 1 ≤ 2 ^ (fmt.expBits - 1) := Nat.one_le_two_pow
  have hKA : 4 * 2 ^ (fmt.expBits - 1) ≤ 2 ^ (2 * fmt.expBits + 1) := by
    calc 4 * 2 ^ (fmt.expBits - 1) = 2 ^ (fmt.expBits - 1 + 2) := by rw [Nat.pow_add]; omega
      _ ≤ 2 ^ (2 * fmt.expBits + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hEt : fmt.topFinite.1 ≤ 2 ^ fmt.expBits - 1 := by
    cases hsp : fmt.specials <;> by_cases hm : fmt.manBits = 0 <;>
      simp only [FloatFormat.topFinite, hsp, hm, ↓reduceIte] <;> omega
  have htop : fmt.fieldExp fmt.topFinite.1 ≤ ((2 ^ (fmt.expBits - 1) : ℕ) : ℤ) := by
    unfold FloatFormat.fieldExp FloatFormat.bias
    split_ifs <;> omega
  have hexp : fmt.fieldExp fmt.topFinite.1 + 1 ≤
      (unbounded fmt).fieldExp (unbounded fmt).topFinite.1 := by omega
  exact (fmt.maxFinite_lt.le.trans (pow2_le_pow2.mpr hexp)).trans
    (pow2_topExp_le_unbounded_maxFinite fmt)

theorem roundFtz_false (fmt : FloatFormat) (m : RoundingMode) (e : FVal) :
    roundFtz fmt m false e = fmt.round m e := by
  simp [roundFtz]

/-- A result with `.ftz`, for an exact value not beyond the largest finite number: it is
zero, and then the exact value is below the smallest normal number, or it is the rounded
value. This is enough for an error bound and does not say which of the two it is;
`toRat?_roundFtz` does. -/
theorem toRat?_roundFtz_cases (fmt : FloatFormat) (m : RoundingMode) {e : FVal} {q : ℚ}
    (he : e.toRat? = some q) (h : |q| ≤ fmt.maxFinite) :
    ((roundFtz fmt m true e).toRat? = some 0 ∧ |q| < pow2 fmt.emin) ∨
      (roundFtz fmt m true e).toRat? = some (fmt.roundValue m q) := by
  by_cases ht : isTiny fmt ((unbounded fmt).round m e) = true
  · left
    refine ⟨by simp [roundFtz, ht, FVal.toRat?], ?_⟩
    by_contra hge
    rw [not_lt] at hge
    cases e with
    | nan => simp [FVal.toRat?] at he
    | inf n => simp [FVal.toRat?] at he
    | zero n => simp [FloatFormat.round, isTiny] at ht
    | finite p =>
      simp only [FVal.toRat?, Option.some.injEq] at he
      subst he
      simp only [FloatFormat.round] at ht
      cases hr : (unbounded fmt).roundRat m p with
      | nan => rw [hr] at ht; simp [isTiny] at ht
      | inf n => rw [hr] at ht; simp [isTiny] at ht
      | zero n => rw [hr] at ht; simp [isTiny] at ht
      | finite r =>
        rw [hr] at ht
        have := (unbounded fmt).le_abs_of_roundRat_eq_finite m false (unbounded_emin_le fmt)
          (pow2_emin_le_unbounded_maxFinite fmt) hge hr
        simp only [isTiny, decide_eq_true_eq, ratAbs_eq] at ht
        linarith
  · right
    have : roundFtz fmt m true e = fmt.round m e := by simp [roundFtz, ht]
    rw [this]
    exact fmt.toRat?_round m he h

/-- **When a result is flushed.** The exact value `q`, rounded to the precision of the
format without a lower bound on the exponent, is not zero and is below the smallest normal
number. It depends on the rounding mode: `(1 - 2^-24) * 2^-126` is flushed in every mode in
single precision, and `(1 - 2^-46) * 2^-126` is not when rounding to nearest. -/
def flushes (fmt : FloatFormat) (m : RoundingMode) (q : ℚ) : Prop :=
  (unbounded fmt).roundValue m q ≠ 0 ∧ |(unbounded fmt).roundValue m q| < pow2 fmt.emin

instance (fmt : FloatFormat) (m : RoundingMode) (q : ℚ) : Decidable (flushes fmt m q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The test the instruction makes is `flushes`. -/
theorem isTiny_round_unbounded (fmt : FloatFormat) (m : RoundingMode) (h1 : 1 ≤ fmt.expBits)
    {e : FVal} {q : ℚ} (he : e.toRat? = some q) (h : |q| ≤ fmt.maxFinite) :
    isTiny fmt ((unbounded fmt).round m e) = true ↔ flushes fmt m q := by
  have hu : |q| ≤ (unbounded fmt).maxFinite := h.trans (maxFinite_le_unbounded fmt h1)
  cases e with
  | nan => simp [FVal.toRat?] at he
  | inf n => simp [FVal.toRat?] at he
  | zero n =>
    simp only [FVal.toRat?, Option.some.injEq] at he
    subst he
    simp [FloatFormat.round, isTiny, flushes, FloatFormat.roundValue_zero]
  | finite p =>
    simp only [FVal.toRat?, Option.some.injEq] at he
    subst he
    by_cases hp : p = 0
    · subst hp
      simp [FloatFormat.round, FloatFormat.roundRat, isTiny, flushes,
        FloatFormat.roundValue_zero]
    · simp only [FloatFormat.round]
      rw [(unbounded fmt).roundRat_of_le m false hp hu]
      by_cases h0 : (unbounded fmt).roundValue m p = 0
      · simp [h0, isTiny, flushes]
      · simp [h0, isTiny, flushes, ratAbs_eq]

/-- **A result with `.ftz`, exactly.** For an exact value not beyond the largest finite
number, the result is zero if `flushes` holds and the rounded value otherwise. -/
theorem toRat?_roundFtz (fmt : FloatFormat) (m : RoundingMode) (h1 : 1 ≤ fmt.expBits)
    {e : FVal} {q : ℚ} (he : e.toRat? = some q) (h : |q| ≤ fmt.maxFinite) :
    (roundFtz fmt m true e).toRat? =
      some (if flushes fmt m q then 0 else fmt.roundValue m q) := by
  by_cases hf : flushes fmt m q
  · have ht := (isTiny_round_unbounded fmt m h1 he h).mpr hf
    simp [roundFtz, ht, hf, FVal.toRat?]
  · have ht : ¬ isTiny fmt ((unbounded fmt).round m e) = true :=
      fun ht => hf ((isTiny_round_unbounded fmt m h1 he h).mp ht)
    have : roundFtz fmt m true e = fmt.round m e := by simp [roundFtz, ht]
    rw [this]
    simp only [hf, ↓reduceIte]
    exact fmt.toRat?_round m he h

/-- A result that is flushed has an exact value below the smallest normal number. -/
theorem abs_lt_of_flushes {fmt : FloatFormat} {m : RoundingMode} {q : ℚ}
    (h : flushes fmt m q) : |q| < pow2 fmt.emin := by
  by_contra hge
  rw [not_lt] at hge
  have := (unbounded fmt).le_abs_roundValue m (unbounded_emin_le fmt) hge
  exact absurd h.2 (not_lt.mpr this)

/-- An exact value that is not below the smallest normal number is not flushed, so there
`.ftz` changes nothing. -/
theorem not_flushes_of_normal {fmt : FloatFormat} {m : RoundingMode} {q : ℚ}
    (h : pow2 fmt.emin ≤ |q|) : ¬ flushes fmt m q :=
  fun hf => absurd (abs_lt_of_flushes hf) (not_lt.mpr h)

/-- A result with `.ftz` for an exact value from the smallest normal number to the largest
finite one is the rounded value. -/
theorem toRat?_roundFtz_of_normal (fmt : FloatFormat) (m : RoundingMode) {e : FVal} {q : ℚ}
    (he : e.toRat? = some q) (h : |q| ≤ fmt.maxFinite) (hn : pow2 fmt.emin ≤ |q|) :
    (roundFtz fmt m true e).toRat? = some (fmt.roundValue m q) := by
  rcases toRat?_roundFtz_cases fmt m he h with ⟨-, hlt⟩ | h'
  · exact absurd hlt (not_lt.mpr hn)
  · exact h'

/-! ## `.sat` -/

/-- `.sat` on a number: the number clamped to the range from 0 to 1. -/
theorem toRat?_saturate {v : FVal} {q : ℚ} (h : v.toRat? = some q) :
    (saturate v).toRat? = some (max 0 (min 1 q)) := by
  cases v with
  | nan => simp [FVal.toRat?] at h
  | inf n => simp [FVal.toRat?] at h
  | zero n =>
    simp only [FVal.toRat?, Option.some.injEq] at h
    subst h
    simp [saturate, FVal.toRat?]
  | finite p =>
    simp only [FVal.toRat?, Option.some.injEq] at h
    subst h
    simp only [saturate]
    split_ifs with h1 h2
    · simp [FVal.toRat?, max_eq_left (le_trans (min_le_right _ _) h1.le)]
    · simp [FVal.toRat?, min_eq_left h2.le]
    · simp [FVal.toRat?, min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]

/-- A result with `.sat` is always a number from 0 to 1, whatever the result without it
was: an infinity and a NaN too. -/
theorem saturate_range (v : FVal) : ∃ r : ℚ, (saturate v).toRat? = some r ∧ 0 ≤ r ∧ r ≤ 1 := by
  cases v with
  | nan => exact ⟨0, by simp [saturate, FVal.toRat?]⟩
  | inf n => cases n <;> simp [saturate, FVal.toRat?]
  | zero n => exact ⟨0, by simp [saturate, FVal.toRat?]⟩
  | finite p =>
    simp only [saturate]
    split_ifs with h1 h2
    · exact ⟨0, by simp [FVal.toRat?]⟩
    · exact ⟨1, by simp [FVal.toRat?]⟩
    · exact ⟨p, by simp [FVal.toRat?], not_lt.mp h1, not_lt.mp h2⟩

/-- Clamping does not move two numbers apart. -/
theorem abs_clamp_sub_le (r q : ℚ) : |max 0 (min 1 r) - max 0 (min 1 q)| ≤ |r - q| :=
  by
  rw [abs_le]
  rcases abs_cases (r - q) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases max_cases 0 (min 1 r) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases max_cases 0 (min 1 q) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases min_cases 1 r with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  rcases min_cases 1 q with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
  constructor <;> linarith

/-! ## The result has an encoding -/

/-- A NaN stays a NaN through the rounding step, with `.ftz` or without. -/
theorem roundFtz_nan (fmt : FloatFormat) (m : RoundingMode) (ftz : Bool) :
    roundFtz fmt m ftz .nan = .nan := by
  simp [roundFtz, FloatFormat.round, isTiny]

/-- The rounding step, with `.ftz` or without, gives a value with an encoding, unless the
exact value is a NaN. -/
theorem representable_roundFtz {fmt : FloatFormat} (hI : fmt.Ieee) (m : RoundingMode)
    (ftz : Bool) {e : FVal} (he : e ≠ .nan) : fmt.Representable (roundFtz fmt m ftz e) := by
  unfold roundFtz
  split
  · simp [FloatFormat.Representable, FloatFormat.encode?, hI.subnormals, hI.signed]
  · exact FloatFormat.representable_round hI m he

/-- `.sat` gives a value with an encoding for every value that is a NaN or has one. -/
theorem representable_saturate {fmt : FloatFormat} (hI : fmt.Ieee)
    (h1 : fmt.Representable (.finite 1)) {v : FVal} (hv : v = .nan ∨ fmt.Representable v) :
    fmt.Representable (saturate v) := by
  have hz : fmt.Representable (.zero false) := by
    simp [FloatFormat.Representable, FloatFormat.encode?, hI.subnormals]
  cases v with
  | nan => exact hz
  | inf n => cases n <;> simpa [saturate]
  | zero n => exact hz
  | finite q =>
    simp only [saturate]
    split_ifs
    · exact hz
    · exact h1
    · exact hv.resolve_left (by simp)

/-! ## Operands that hold numbers -/

/-- **Thread `id` reads the operand `a` as the number `x`**: as bits that stand for `x` in
the format. -/
def ReadsNum (d : Decls) (id : ThreadId) (t : DataType) (a : LAtom) (s : Exec)
    (fmt : FloatFormat) (x : ℝ) : Prop :=
  ∃ bits : BitVec t.width, Interp.Reads d id t a s bits ∧ (fmt.decode bits).toReal? = some x

/-- An operand holds the same number where a step begins. -/
theorem ReadsNum.enter {d : Decls} {id id' : ThreadId} {t : DataType} {a : LAtom} {s : Exec}
    {fmt : FloatFormat} {x : ℝ} (h : ReadsNum d id t a s fmt x) :
    ReadsNum d id t a (Step.enter id' s) fmt x := by
  obtain ⟨bits, hb, hx⟩ := h
  exact ⟨bits, hb.enter, hx⟩

end Instructions

end PTX
