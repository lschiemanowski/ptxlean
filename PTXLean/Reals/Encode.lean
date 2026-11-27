module

public import PTXLean.Core
public import PTXLean.Reals.Round

/-!
# A rounded result is a number of the format

An instruction writes its result as bits, and the next instruction reads the bits back.
So two things are needed of the value `FloatFormat.round` returns, besides how far it is
from the exact value (`Reals/Round.lean`):

* **it has an encoding** (`representable_round`): `encode?` does not fail on it. This
  holds for every exact value that is not a NaN and every rounding mode, also where the
  exact value is beyond the largest finite number; the result is then an infinity or the
  largest finite number, and both have encodings;
* **decoding the encoding gives the value back** (`decodeNat_of_encode?`,
  `decode_ofNat_of_encode?`): for every value with an encoding, rounded or not. Zeros keep
  their sign.

**For which formats.** Not for all the core can describe. `.ue8m0` has no zero, and
`2^-129` rounded toward zero in it is a zero, which `encode?` then cannot hold. So both
statements are for a format that is laid out like the IEEE 754 ones (`Ieee`): a sign,
subnormal numbers, infinities, and an exponent field of at least two bits. That covers
`.f16`, `.bf16`, `.f32` and `.f64` (`ieee_binary16`, `ieee_binary32`, `ieee_binary64`;
`.bf16` when it is needed).

**How it is proved.** `encode?` accepts a number that is not zero, not beyond the largest
finite number, and a whole number of its own units in the last place
(`representable_finite`). The result of rounding is a whole number of units of the binade
of the exact value, at most `2 ^ (manBits + 1)` of them (`steps_le`); if it is exactly
that many, it is the first number of the next binade. Either way it is a whole number of
its own units (`exists_div_ulp`). The largest finite number is too.

Nothing here needs the real numbers; it is in this library for Mathlib's tactics.

**What is not here.** That no number of the format lies between the result and the exact
value. NaN has no encoding of its own in the core (`encode?` gives none; the instruction
asks the oracle which NaN), so there is no statement about it.
-/

@[expose] public section

namespace PTX

namespace FloatFormat

/-! ## The formats this is about -/

/-- A format laid out like the IEEE 754 formats: a sign bit, subnormal numbers and so a
zero, infinities and NaNs in the top exponent, and an exponent field of at least two bits,
so that there are normal numbers below the top exponent. `.f16`, `.bf16`, `.f32` and
`.f64` are such formats; `.e4m3` and `.ue8m0` are not. -/
structure Ieee (f : FloatFormat) : Prop where
  signed : f.signed = true
  subnormals : f.subnormals = true
  specials : f.specials = .ieee
  expBits : 2 ≤ f.expBits

/-! ## The fields of an assembled encoding -/

theorem assemble_eq (f : FloatFormat) (neg : Bool) (E M : ℕ) :
    f.assemble neg E M = M + ((if neg then 2 ^ f.expBits else 0) + E) * 2 ^ f.manBits := by
  unfold assemble
  cases neg <;> simp [Nat.pow_add] <;> ring

/-- The mantissa field of an assembled encoding. -/
theorem manField_assemble (f : FloatFormat) (neg : Bool) (E : ℕ) {M : ℕ}
    (hM : M < 2 ^ f.manBits) : f.manField (f.assemble neg E M) = M := by
  rw [manField, assemble_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hM]

theorem div_assemble (f : FloatFormat) (neg : Bool) (E : ℕ) {M : ℕ} (hM : M < 2 ^ f.manBits) :
    f.assemble neg E M / 2 ^ f.manBits = (if neg then 2 ^ f.expBits else 0) + E := by
  rw [assemble_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hM, Nat.zero_add]

/-- The exponent field of an assembled encoding. -/
theorem expField_assemble (f : FloatFormat) (neg : Bool) {E M : ℕ} (hE : E < 2 ^ f.expBits)
    (hM : M < 2 ^ f.manBits) : f.expField (f.assemble neg E M) = E := by
  rw [expField, div_assemble f neg E hM]
  cases neg <;> simp [Nat.mod_eq_of_lt hE]

/-- The sign of an assembled encoding. -/
theorem signField_assemble (f : FloatFormat) {neg : Bool} {E M : ℕ}
    (hs : neg = true → f.signed = true) (hE : E < 2 ^ f.expBits) (hM : M < 2 ^ f.manBits) :
    f.signField (f.assemble neg E M) = neg := by
  have hdiv : f.assemble neg E M / 2 ^ (f.expBits + f.manBits) = if neg then 1 else 0 := by
    rw [Nat.add_comm f.expBits, Nat.pow_add, ← Nat.div_div_eq_div_mul, div_assemble f neg E hM]
    cases neg
    · simp [Nat.div_eq_of_lt hE]
    · simp only [↓reduceIte]
      rw [Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hE]
  rw [signField, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  cases neg <;> simp_all

/-- An assembled encoding fits the width of the format. -/
theorem assemble_lt (f : FloatFormat) (neg : Bool) {E M : ℕ} (hE : E < 2 ^ f.expBits)
    (hM : M < 2 ^ f.manBits) (hs : neg = true → f.signed = true) :
    f.assemble neg E M < 2 ^ f.width := by
  have h1 : M + E * 2 ^ f.manBits < 2 ^ f.expBits * 2 ^ f.manBits := by
    calc M + E * 2 ^ f.manBits < 2 ^ f.manBits + E * 2 ^ f.manBits := by omega
      _ = (E + 1) * 2 ^ f.manBits := by ring
      _ ≤ 2 ^ f.expBits * 2 ^ f.manBits := Nat.mul_le_mul_right _ (by omega)
  rw [assemble_eq, width]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    calc M + E * 2 ^ f.manBits < 2 ^ f.expBits * 2 ^ f.manBits := h1
      _ = 2 ^ (f.expBits + f.manBits) := by rw [Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have := hs rfl
    simp only [this, ↓reduceIte]
    rw [show 1 + f.expBits + f.manBits = (f.expBits + f.manBits) + 1 by omega, Nat.pow_succ,
      Nat.pow_add]
    nlinarith

/-- Decoding an assembled encoding is decoding its fields. -/
theorem decodeNat_assemble (f : FloatFormat) {neg : Bool} {E M : ℕ}
    (hs : neg = true → f.signed = true) (hE : E < 2 ^ f.expBits) (hM : M < 2 ^ f.manBits) :
    f.decodeNat (f.assemble neg E M) = f.decodeFields neg E M := by
  rw [decodeNat, signField_assemble f hs hE hM, expField_assemble f neg hE hM,
    manField_assemble f neg E hM]

/-! ## Decoding an encoding -/

namespace Ieee

variable {f : FloatFormat}

theorem four_le (hI : f.Ieee) : 4 ≤ 2 ^ f.expBits := by
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ f.expBits := Nat.pow_le_pow_right (by norm_num) hI.expBits

theorem topFinite_fst (hI : f.Ieee) : f.topFinite.1 = 2 ^ f.expBits - 2 := by
  simp [topFinite, hI.specials]

theorem emin_eq (hI : f.Ieee) : f.emin = 1 - (f.bias : ℤ) := by
  simp [emin, hI.subnormals]

/-- The exponent of the top binade. -/
theorem topExp (hI : f.Ieee) :
    f.fieldExp f.topFinite.1 = ((2 ^ f.expBits - 2 : ℕ) : ℤ) - (f.bias : ℤ) := by
  have h4 := hI.four_le
  rw [hI.topFinite_fst, fieldExp]
  have : ¬ (2 ^ f.expBits - 2 = 0 ∧ f.subnormals = true) := fun h => by omega
  simp only [this, ↓reduceIte]

end Ieee

/-- A positive rational with denominator 1 is the cast of its numerator as a natural
number. -/
theorem natCast_num_toNat {t : ℚ} (ht : 0 < t) (hd : t.den = 1) : ((t.num.toNat : ℕ) : ℚ) = t := by
  have hn : 0 < t.num := Rat.num_pos.mpr ht
  have h1 : ((t.num.toNat : ℕ) : ℤ) = t.num := Int.toNat_of_nonneg hn.le
  have h2 : (t.num : ℚ) = t := by
    have := Rat.num_div_den t
    rw [hd] at this
    simpa using this
  rw [← h2]
  exact_mod_cast h1

/-- An encoding that is not of the top exponent and has a significand is a number. -/
theorem decodeFields_number {f : FloatFormat} (hI : f.Ieee) (neg : Bool) {E M : ℕ}
    (hE : E ≠ 2 ^ f.expBits - 1) (hsig : f.fieldSig E M ≠ 0) :
    f.decodeFields neg E M = .finite (if neg then -f.fieldValue E M else f.fieldValue E M) := by
  simp [decodeFields, hI.specials, hE, hsig]

/-- A rational with its sign taken off and put back. -/
theorem signed_abs (q : ℚ) : (if decide (q < 0) = true then -q.abs else q.abs) = q := by
  rw [ratAbs_eq]
  by_cases hn : q < 0
  · simp [hn, abs_of_neg hn]
  · simp [hn, abs_of_nonneg (not_lt.mp hn)]

/-- **Decoding the encoding of a value gives the value back**, and the encoding fits the
width of the format. -/
theorem decodeNat_of_encode? {f : FloatFormat} (hI : f.Ieee) {v : FVal} {n : ℕ} (h : f.encode? v = some n) :
    f.decodeNat n = v ∧ n < 2 ^ f.width := by
  have h4 := hI.four_le
  have hpos : 0 < 2 ^ f.manBits := Nat.two_pow_pos _
  have hsg : ∀ neg : Bool, neg = true → f.signed = true := fun _ _ => hI.signed
  cases v with
  | nan => simp [encode?] at h
  | inf neg =>
    simp only [encode?, hI.specials, hI.signed, implies_true, and_self, ↓reduceIte,
      Option.some.injEq] at h
    subst h
    have hE : 2 ^ f.expBits - 1 < 2 ^ f.expBits := by omega
    refine ⟨?_, assemble_lt f neg hE hpos (hsg neg)⟩
    rw [decodeNat_assemble f (hsg neg) hE hpos]
    simp [decodeFields, hI.specials]
  | zero neg =>
    simp only [encode?, hI.subnormals, hI.signed, implies_true, and_self, ↓reduceIte,
      Option.some.injEq] at h
    subst h
    have hE : 0 < 2 ^ f.expBits := by omega
    refine ⟨?_, assemble_lt f neg hE hpos (hsg neg)⟩
    rw [decodeNat_assemble f (hsg neg) hE hpos]
    have : ¬ (0 = 2 ^ f.expBits - 1) := by omega
    simp [decodeFields, hI.specials, fieldSig, hI.subnormals, this]
  | finite q =>
    simp only [encode?] at h
    by_cases hc : q = 0 ∨ (decide (q < 0) = true ∧ f.signed = false) ∨ f.maxFinite < q.abs
    · simp only [hc, ↓reduceIte, reduceCtorEq] at h
    simp only [hc, ↓reduceIte] at h
    have hq : q ≠ 0 := fun h0 => hc (.inl h0)
    have hM : q.abs ≤ f.maxFinite := not_lt.mp fun h0 => hc (.inr (.inr h0))
    have ha0 : 0 < q.abs := by rw [ratAbs_eq]; exact abs_pos.mpr hq
    generalize hae : q.abs = a at h hM ha0
    generalize hee : max (ilog2 a) f.emin = e at h
    have hu : 0 < pow2 (e - (f.manBits : ℤ)) := pow2_pos _
    generalize hte : a / pow2 (e - (f.manBits : ℤ)) = t at h
    by_cases hd : t.den = 1
    swap
    · simp [hd] at h
    simp only [ne_eq, hd, not_true_eq_false, ↓reduceIte] at h
    have ht0 : 0 < t := by rw [← hte]; exact div_pos ha0 hu
    have hst := natCast_num_toNat ht0 hd
    generalize hse : t.num.toNat = s at h hst
    have hat : a = (s : ℚ) * pow2 (e - (f.manBits : ℤ)) := by
      rw [hst, ← hte]; field_simp
    have hsplit : pow2 e = ((2 ^ f.manBits : ℕ) : ℚ) * pow2 (e - (f.manBits : ℤ)) := by
      rw [← pow2_natCast, ← pow2_add]; congr 1; ring
    have hspec := ilog2_spec ha0
    have hval : (if decide (q < 0) = true then -a else a) = q := by
      rw [← hae]; exact signed_abs q
    by_cases hs : s < 2 ^ f.manBits
    · -- a subnormal number
      simp only [hs, ↓reduceIte, hI.subnormals, Option.some.injEq] at h
      subst h
      have hlt : a < pow2 e := by
        rw [hat, hsplit]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hs) hu
      have hlog : ilog2 a < e := pow2_lt_pow2.mp (lt_of_le_of_lt hspec.1 hlt)
      have hemin : e = f.emin := by omega
      have hE : 0 < 2 ^ f.expBits := by omega
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [hat] at ha0
        simp at ha0
      refine ⟨?_, assemble_lt f _ hE hs (hsg _)⟩
      rw [decodeNat_assemble f (hsg _) hE hs,
        decodeFields_number hI _ (by omega) (by simpa [fieldSig, hI.subnormals] using hs0)]
      have hfv : f.fieldValue 0 s = a := by
        rw [hat, hemin, hI.emin_eq]
        simp [fieldValue, fieldSig, fieldExp, hI.subnormals]
      rw [hfv, hval]
    · -- a normal number
      simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hs' : 2 ^ f.manBits ≤ s := not_lt.mp hs
      have hle : pow2 e ≤ a := by
        rw [hat, hsplit]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs') hu.le
      have hs2 : s < 2 ^ (f.manBits + 1) := by
        have h1 : a < pow2 (e + 1) :=
          lt_of_lt_of_le hspec.2 (pow2_le_pow2.mpr (by omega))
        have h2 : pow2 (e + 1) = ((2 ^ (f.manBits + 1) : ℕ) : ℚ) * pow2 (e - (f.manBits : ℤ)) := by
          rw [← pow2_natCast, ← pow2_add]; congr 1; push_cast; ring
        rw [hat, h2] at h1
        exact_mod_cast lt_of_mul_lt_mul_right h1 hu.le
      have he1 : f.emin ≤ e := by omega
      have he2 : e ≤ f.fieldExp f.topFinite.1 := by
        have := pow2_lt_pow2.mp (lt_of_le_of_lt (hle.trans hM) f.maxFinite_lt)
        omega
      rw [hI.topExp] at he2
      rw [hI.emin_eq] at he1
      have hEf : (((e + (f.bias : ℤ)).toNat : ℕ) : ℤ) = e + (f.bias : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      generalize (e + (f.bias : ℤ)).toNat = Ef at hEf ⊢
      have hEf1 : 1 ≤ Ef := by omega
      have hEf2 : Ef ≤ 2 ^ f.expBits - 2 := by omega
      have hMf : s - 2 ^ f.manBits < 2 ^ f.manBits := by
        rw [Nat.pow_succ] at hs2; omega
      refine ⟨?_, assemble_lt f _ (by omega) hMf (hsg _)⟩
      have hsig : f.fieldSig Ef (s - 2 ^ f.manBits) = s := by
        have : ¬ (Ef = 0 ∧ f.subnormals = true) := fun h => by omega
        simp only [fieldSig, this, ↓reduceIte]
        omega
      rw [decodeNat_assemble f (hsg _) (by omega) hMf,
        decodeFields_number hI _ (by omega) (by rw [hsig]; omega)]
      have hfv : f.fieldValue Ef (s - 2 ^ f.manBits) = a := by
        have hexp : f.fieldExp Ef = e := by
          have : ¬ (Ef = 0 ∧ f.subnormals = true) := fun h => by omega
          simp only [fieldExp, this, ↓reduceIte]
          omega
        rw [fieldValue, hsig, hexp, hat]
      rw [hfv, hval]

/-! ## A rounded result has an encoding -/

/-- A number on the grid of a binade of the format, with at most `manBits + 1` bits of
significand and one more for a carry, is a whole number of its own units in the last
place. -/
theorem exists_div_ulp (f : FloatFormat) {r : ℚ} {S : ℕ} {g : ℤ} (hr : r ≠ 0)
    (hg : f.emin ≤ g) (hS : S ≤ 2 ^ (f.manBits + 1))
    (h : |r| = (S : ℚ) * pow2 (g - (f.manBits : ℤ))) : ∃ N : ℕ, |r| / f.ulp r = N := by
  have habs : 0 < r.abs := by rw [ratAbs_eq]; exact abs_pos.mpr hr
  have hspec := ilog2_spec habs
  rw [f.ulp_of_ne_zero hr]
  generalize he' : max (ilog2 r.abs) f.emin = e'
  rcases le_or_gt e' g with hle | hgt
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    refine ⟨S * 2 ^ d, ?_⟩
    rw [h, div_eq_iff (pow2_pos _).ne', show g - (f.manBits : ℤ) =
      (d : ℤ) + (e' - (f.manBits : ℤ)) by omega, pow2_add, pow2_natCast]
    push_cast
    ring
  · have hlog : e' = ilog2 r.abs := by omega
    have h1 : pow2 e' ≤ |r| := by rw [hlog, ← ratAbs_eq]; exact hspec.1
    have h2 : |r| ≤ pow2 (g + 1) := by
      rw [h, show g + 1 = ((f.manBits + 1 : ℕ) : ℤ) + (g - (f.manBits : ℤ)) by push_cast; ring,
        pow2_add, pow2_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (pow2_pos _).le
    have hle : e' ≤ g + 1 := pow2_le_pow2.mp (h1.trans h2)
    have he : e' = g + 1 := by omega
    have hr' : |r| = pow2 (g + 1) := le_antisymm h2 (he ▸ h1)
    refine ⟨2 ^ f.manBits, ?_⟩
    rw [hr', div_eq_iff (pow2_pos _).ne', he, ← pow2_natCast, ← pow2_add]
    congr 1
    ring

/-- A number that is not beyond the largest finite number and is a whole number of its
units in the last place has an encoding. -/
theorem representable_finite {f : FloatFormat} (hI : f.Ieee) {r : ℚ} (hr : r ≠ 0)
    (hM : |r| ≤ f.maxFinite) {N : ℕ} (hN : |r| / f.ulp r = N) : f.Representable (.finite r) := by
  have hc : ¬ (r = 0 ∨ (decide (r < 0) = true ∧ f.signed = false) ∨ f.maxFinite < r.abs) := by
    rw [ratAbs_eq]
    simp [hr, hI.signed, not_lt.mpr hM]
  have ht : r.abs / pow2 (max (ilog2 r.abs) f.emin - (f.manBits : ℤ)) = (N : ℚ) := by
    rw [← f.ulp_of_ne_zero hr, ratAbs_eq]; exact hN
  unfold Representable
  simp only [encode?, hc, ↓reduceIte, ht]
  simp [hI.subnormals]
  split_ifs <;> rfl

theorem Ieee.maxFinite_pos {f : FloatFormat} (hI : f.Ieee) : 0 < f.maxFinite := by
  have h4 := hI.four_le
  have hsig : 0 < f.fieldSig f.topFinite.1 f.topFinite.2 := by
    have : ¬ (f.topFinite.1 = 0 ∧ f.subnormals = true) := fun h => by
      rw [hI.topFinite_fst] at h; omega
    simp only [fieldSig, this, ↓reduceIte]
    have := Nat.two_pow_pos f.manBits
    omega
  exact mul_pos (by exact_mod_cast hsig) (pow2_pos _)

/-- The largest finite number has an encoding, with either sign. -/
theorem Ieee.representable_maxFinite {f : FloatFormat} (hI : f.Ieee) (neg : Bool) :
    f.Representable (.finite (if neg then -f.maxFinite else f.maxFinite)) := by
  have hpos := hI.maxFinite_pos
  have habs : |(if neg = true then -f.maxFinite else f.maxFinite)| = f.maxFinite := by
    cases neg <;> simp [abs_of_pos hpos]
  have hne : (if neg = true then -f.maxFinite else f.maxFinite) ≠ 0 := by
    cases neg <;> simp [hpos.ne']
  obtain ⟨N, hN⟩ := f.exists_div_ulp hne f.emin_le_topExp f.topSig_lt.le (by rw [habs]; rfl)
  exact representable_finite hI hne (by rw [habs]) hN

/-- The magnitude of a rounded value has at most `2 ^ (manBits + 1)` units. -/
theorem steps_le (f : FloatFormat) (m : RoundingMode) {q : ℚ} (hq : q ≠ 0) :
    f.steps m q ≤ 2 ^ (f.manBits + 1) := by
  have habs : 0 < q.abs := by rw [ratAbs_eq]; exact abs_pos.mpr hq
  have hu := f.ulp_pos q
  apply RoundingMode.pick_le_of_le m _ (f.ratio_nonneg q)
  rw [div_le_iff₀ hu, f.ulp_of_ne_zero hq, ← pow2_natCast, ← pow2_add]
  refine (ilog2_spec habs).2.le.trans (pow2_le_pow2.mpr ?_)
  push_cast
  have := le_max_left (ilog2 q.abs) f.emin
  omega

/-- **Rounding a rational gives a value with an encoding.** -/
theorem representable_roundRat {f : FloatFormat} (hI : f.Ieee) (m : RoundingMode) (q : ℚ)
    (nz : Bool) : f.Representable (f.roundRat m q nz) := by
  by_cases hq : q = 0
  · subst hq
    simp [roundRat, Representable, encode?, hI.subnormals, hI.signed]
  rw [roundRat_eq f m nz hq]
  by_cases h1 : f.maxFinite < (f.steps m q : ℚ) * f.ulp q
  · simp only [h1, ↓reduceIte]
    by_cases h2 : m.overflowsToInf (decide (q < 0)) = true
    · simp only [h2]
      simp [Representable, encode?, hI.specials, hI.signed]
    · simp only [h2]
      exact hI.representable_maxFinite _
  · simp only [h1, ↓reduceIte]
    by_cases h3 : (f.steps m q : ℚ) * f.ulp q = 0
    · simp only [h3, ↓reduceIte]
      simp [Representable, encode?, hI.subnormals, hI.signed]
    · simp only [h3, ↓reduceIte]
      have hx0 : 0 ≤ (f.steps m q : ℚ) * f.ulp q :=
        mul_nonneg (Nat.cast_nonneg _) (f.ulp_pos q).le
      have habs : |(if decide (q < 0) = true then -((f.steps m q : ℚ) * f.ulp q)
          else (f.steps m q : ℚ) * f.ulp q)| = (f.steps m q : ℚ) * f.ulp q := by
        split_ifs <;> simp [abs_of_nonneg hx0]
      have hne : (if decide (q < 0) = true then -((f.steps m q : ℚ) * f.ulp q)
          else (f.steps m q : ℚ) * f.ulp q) ≠ 0 := by
        split_ifs <;> simpa using h3
      obtain ⟨N, hN⟩ := f.exists_div_ulp hne (le_max_right (ilog2 q.abs) f.emin)
        (f.steps_le m hq) (by rw [habs, f.ulp_of_ne_zero hq])
      exact representable_finite hI hne (by rw [habs]; exact not_lt.mp h1) hN

/-- **Rounding gives a value with an encoding**, unless the exact value is a NaN. -/
theorem representable_round {f : FloatFormat} (hI : f.Ieee) (m : RoundingMode) {e : FVal}
    (he : e ≠ .nan) : f.Representable (f.round m e) := by
  cases e with
  | nan => exact absurd rfl he
  | inf n => simp [round, Representable, encode?, hI.specials, hI.signed]
  | zero n => simp [round, Representable, encode?, hI.subnormals, hI.signed]
  | finite q => exact representable_roundRat hI m q false

/-- **A value with an encoding is read back from it**, from a bit vector at least as wide
as the format. -/
theorem decode_ofNat_of_encode? {f : FloatFormat} (hI : f.Ieee) {v : FVal} {n w : ℕ}
    (h : f.encode? v = some n) (hw : f.width ≤ w) : f.decode (BitVec.ofNat w n) = v := by
  obtain ⟨hv, hn⟩ := decodeNat_of_encode? hI h
  have : n < 2 ^ w := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hw)
  rw [decode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, hv]

/-! ## The formats of PTX that are of this kind -/

theorem ieee_binary16 : binary16.Ieee := ⟨rfl, rfl, rfl, by decide⟩
theorem ieee_binary32 : binary32.Ieee := ⟨rfl, rfl, rfl, by decide⟩
theorem ieee_binary64 : binary64.Ieee := ⟨rfl, rfl, rfl, by decide⟩

/-- The number 1 has an encoding in single and in double precision; `.sat` needs it. -/
theorem representable_one_binary32 : binary32.Representable (.finite 1) := by decide +kernel

theorem representable_one_binary64 : binary64.Representable (.finite 1) := by decide +kernel

end FloatFormat

end PTX
