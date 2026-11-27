module

public import PTXLean.Instructions
public import PTXLean.Reals.Round
public import PTXLean.Reals.Floats

/-!
# `fma`: how far its value is from `a * b + c`

The value of `fma` is the pure function `Fma.valueOf` (`PTXLean/Instructions/Fma.lean`),
on what the bits of the three operands stand for (`value_eq`). This file says how far that
value is from the exact `x * y + z`, when the operands are the numbers `x`, `y`, `z`.

| Form | What the value is close to | How close |
|---|---|---|
| plain | `x * y + z` | relative error times its magnitude, or the absolute error |
| `.ftz` | `x * y + z` of the flushed inputs | relative error times its magnitude, or the smallest normal number |
| `.sat` | `x * y + z` clamped to the range from 0 to 1 | as without `.sat` |

For `fma.rn.f32` the relative error is `2^-24`, the absolute error `2^-150`, and the
smallest normal number `2^-126`; for `fma.rn.f64` they are `2^-53`, `2^-1075` and
`2^-1022`.

**Plain** (`toRat?_valueOf`, `toReal?_valueOf`, `toReal?_valueOf_of_normal`,
`toReal?_valueOf_model`): the value is `x * y + z` rounded once, so this is the rounding
theorem. The condition is that `x * y + z` is not beyond the largest finite number.

**`.ftz`** changes two things. An input below the smallest normal number counts as zero,
so the instruction rounds `flushed x y z` and not `x * y + z`; the two differ by at most
the smallest normal number times `|x| + |y| + 1` (`abs_flushed_sub_le`), and not at all
when no input is subnormal (`flushed_of_normal`). And a result that would be below the
smallest normal number is zero, so the absolute term of the bound is the smallest normal
number and not half the smallest subnormal one.

* `toRat?_valueOf_ftz` is the exact statement: the value is zero if
  `flushes fmt m (flushed x y z)` holds, and `flushed x y z` rounded otherwise. `flushes`
  is the test the instruction makes (`Reals/Floats.lean`), so this fixes the value; for
  `0.5 * 2^-126 + 0` in single precision it gives zero and nothing else (checked at the
  end of this file).
* `toRat?_valueOf_ftz_cases` is what an error bound needs, and less: the value is zero and
  `flushed x y z` is below the smallest normal number, or it is `flushed x y z` rounded.
  It does not say which, and an instruction that never flushed would satisfy it.
* The bounds: `toReal?_valueOf_ftz` for inputs that are not subnormal,
  `toReal?_valueOf_ftz_of_normal` where the exact result is not subnormal either (then
  `.ftz` changes nothing), `toReal?_valueOf_ftz_inputs` for all inputs.

**`.sat`** clamps last (`valueOf_sat`), and clamping does not move two numbers apart. With
`.sat` the value is a number from 0 to 1 whatever the operands are
(`valueOf_sat_range`).

**Written and read back.** For every form and all operands, the value is a NaN or has an
encoding (`valueOf_nan_or_representable`), and decoding the encoding gives the value
(`decode_valueOf`, `f32_decode`, `f64_decode`). So the number a later instruction reads
from the destination is the number the bounds above are about.

**An executed `fma`.** `behaves_exec_real` (and `_ftz`, `_sat`) is the law of the program
over the reals: if the sources read as the numbers `x`, `y`, `z` (`ReadsNum`) and the
destination can be written, the program has one behaviour, and in it the destination
holds a number within the bound. `step_real` is the same for one step of the machine:
the step has exactly one outcome, with the destination set, the thread at the next
instruction and nothing else changed. `f32_rn_step` and `f64_rn_step` have the constants
written out. The outcome is the state `Step.goNext id (Interp.setDest ...)`, so what the
step leaves alone can be read off it.

**What is not here.** The step-level laws with `.ftz`, `.sat` or a guard; they follow from
the laws of the program in the same way. The value for operands that are infinite or NaN,
where no real number is involved. `.sat` together with `.ftz`, which follows from
`toRat?_valueOf_sat` and the `.ftz` statements. That a later instruction reads the
destination as the number it holds (a rule for sequences of steps).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Fma

/-! ## The value on rationals -/

/-- Without `.ftz` and `.sat` the value is the core's rounded `fma`. -/
theorem valueOf_plain (fmt : FloatFormat) (m : RoundingMode) (a b c : FVal) :
    valueOf fmt m false false a b c = fmt.fma m a b c := by
  simp [valueOf, roundFtz, FloatFormat.fma]

/-- `.sat` is applied last. -/
theorem valueOf_sat (fmt : FloatFormat) (m : RoundingMode) (ftz : Bool) (a b c : FVal) :
    valueOf fmt m ftz true a b c = saturate (valueOf fmt m ftz false a b c) := by
  simp [valueOf]

/-- The value of a form is `valueOf` on what the bits of the operands stand for. -/
theorem value_eq (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b c : BitVec f.t.width) :
    value f a b c = valueOf fmt f.rnd f.ftz f.sat (fmt.decode a) (fmt.decode b) (fmt.decode c) := by
  simp [value, hf]

/-- **Plain `fma`.** For three numbers whose exact `x * y + z` is not beyond the largest
finite number, the value is that number rounded. -/
theorem toRat?_valueOf (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℚ}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (h : |x * y + z| ≤ fmt.maxFinite) :
    (valueOf fmt m false false a b c).toRat? = some (fmt.roundValue m (x * y + z)) := by
  rw [valueOf_plain]
  exact fmt.toRat?_round m (FVal.toRat?_fma ha hb hc _) h

/-- The exact result `.ftz` rounds: `x * y + z` of the flushed inputs. -/
def flushed (fmt : FloatFormat) (x y z : ℚ) : ℚ :=
  flushValue fmt x * flushValue fmt y + flushValue fmt z

/-- Without subnormal inputs it is `x * y + z`. -/
theorem flushed_of_normal {fmt : FloatFormat} {x y z : ℚ} (hx : x = 0 ∨ pow2 fmt.emin ≤ |x|)
    (hy : y = 0 ∨ pow2 fmt.emin ≤ |y|) (hz : z = 0 ∨ pow2 fmt.emin ≤ |z|) :
    flushed fmt x y z = x * y + z := by
  rw [flushed, flushValue_of_normal hx, flushValue_of_normal hy, flushValue_of_normal hz]

theorem abs_flushed_le (fmt : FloatFormat) (x y z : ℚ) :
    |flushed fmt x y z| ≤ |x| * |y| + |z| := by
  unfold flushed
  calc |flushValue fmt x * flushValue fmt y + flushValue fmt z|
      ≤ |flushValue fmt x * flushValue fmt y| + |flushValue fmt z| := abs_add_le _ _
    _ = |flushValue fmt x| * |flushValue fmt y| + |flushValue fmt z| := by rw [abs_mul]
    _ ≤ |x| * |y| + |z| := add_le_add
        (mul_le_mul (abs_flushValue_le fmt x) (abs_flushValue_le fmt y) (abs_nonneg _)
          (abs_nonneg _)) (abs_flushValue_le fmt z)

/-- Flushing the inputs moves the exact result by at most the smallest normal number times
`|x| + |y| + 1`. -/
theorem abs_flushed_sub_le (fmt : FloatFormat) (x y z : ℚ) :
    |flushed fmt x y z - (x * y + z)| ≤ pow2 fmt.emin * (|x| + |y| + 1) := by
  have hE := (pow2_pos fmt.emin).le
  have e : flushed fmt x y z - (x * y + z) =
      (flushValue fmt x - x) * flushValue fmt y + x * (flushValue fmt y - y) +
        (flushValue fmt z - z) := by
    unfold flushed; ring
  rw [e]
  calc _ ≤ |(flushValue fmt x - x) * flushValue fmt y| + |x * (flushValue fmt y - y)| +
        |flushValue fmt z - z| := abs_add_three _ _ _
    _ = |flushValue fmt x - x| * |flushValue fmt y| + |x| * |flushValue fmt y - y| +
        |flushValue fmt z - z| := by rw [abs_mul, abs_mul]
    _ ≤ pow2 fmt.emin * |y| + |x| * pow2 fmt.emin + pow2 fmt.emin :=
        add_le_add (add_le_add
          (mul_le_mul (abs_flushValue_sub_le fmt x) (abs_flushValue_le fmt y) (abs_nonneg _) hE)
          (mul_le_mul_of_nonneg_left (abs_flushValue_sub_le fmt y) (abs_nonneg _)))
          (abs_flushValue_sub_le fmt z)
    _ = pow2 fmt.emin * (|x| + |y| + 1) := by ring

/-- **`fma` with `.ftz`, exactly.** The value is zero if the exact result of the flushed
inputs is flushed (`flushes`), and that exact result rounded otherwise. -/
theorem toRat?_valueOf_ftz (fmt : FloatFormat) (m : RoundingMode) (h1 : 1 ≤ fmt.expBits)
    {a b c : FVal} {x y z : ℚ} (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hc : c.toRat? = some z) (h : |flushed fmt x y z| ≤ fmt.maxFinite) :
    (valueOf fmt m true false a b c).toRat? =
      some (if flushes fmt m (flushed fmt x y z) then 0
        else fmt.roundValue m (flushed fmt x y z)) := by
  have he := FVal.toRat?_fma (toRat?_flush fmt ha) (toRat?_flush fmt hb) (toRat?_flush fmt hc)
    m.negZero
  have hv : valueOf fmt m true false a b c =
      roundFtz fmt m true ((flush fmt a).fma (flush fmt b) (flush fmt c) m.negZero) := by
    simp [valueOf]
  rw [hv]
  exact toRat?_roundFtz fmt m h1 he h

/-- `fma` with `.ftz`, as far as an error bound needs it: the value is zero, and then the
exact result of the flushed inputs is below the smallest normal number, or it is that
exact result rounded. Which of the two, `toRat?_valueOf_ftz` says. -/
theorem toRat?_valueOf_ftz_cases (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal}
    {x y z : ℚ} (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (h : |flushed fmt x y z| ≤ fmt.maxFinite) :
    ((valueOf fmt m true false a b c).toRat? = some 0 ∧ |flushed fmt x y z| < pow2 fmt.emin) ∨
      (valueOf fmt m true false a b c).toRat? = some (fmt.roundValue m (flushed fmt x y z)) := by
  have he := FVal.toRat?_fma (toRat?_flush fmt ha) (toRat?_flush fmt hb) (toRat?_flush fmt hc)
    m.negZero
  have hv : valueOf fmt m true false a b c =
      roundFtz fmt m true ((flush fmt a).fma (flush fmt b) (flush fmt c) m.negZero) := by
    simp [valueOf]
  rw [hv]
  exact toRat?_roundFtz_cases fmt m he h

/-- `fma` with `.ftz` where the exact result of the flushed inputs is not below the
smallest normal number: the value is that result rounded, as without `.ftz`. -/
theorem toRat?_valueOf_ftz_of_normal (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal}
    {x y z : ℚ} (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (h : |flushed fmt x y z| ≤ fmt.maxFinite) (hn : pow2 fmt.emin ≤ |flushed fmt x y z|) :
    (valueOf fmt m true false a b c).toRat? = some (fmt.roundValue m (flushed fmt x y z)) := by
  rcases toRat?_valueOf_ftz_cases fmt m ha hb hc h with ⟨-, hlt⟩ | h'
  · exact absurd hlt (not_lt.mpr hn)
  · exact h'

/-- With `.ftz` the value is within the relative error of the exact result of the flushed
inputs, or within the smallest normal number of it. -/
theorem abs_valueOf_ftz_sub_le (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℚ}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (h : |flushed fmt x y z| ≤ fmt.maxFinite) :
    ∃ r : ℚ, (valueOf fmt m true false a b c).toRat? = some r ∧
      |r - flushed fmt x y z| ≤ max (fmt.relErr m * |flushed fmt x y z|) (pow2 fmt.emin) := by
  rcases toRat?_valueOf_ftz_cases fmt m ha hb hc h with ⟨h0, hlt⟩ | h1
  · refine ⟨0, h0, le_max_of_le_right ?_⟩
    simpa using hlt.le
  · exact ⟨_, h1, (fmt.abs_roundValue_sub_le_max m _).trans
      (max_le_max le_rfl (fmt.absErr_le m))⟩

/-- With `.ftz`, against `x * y + z` of the inputs as they are, subnormal or not. -/
theorem abs_valueOf_ftz_sub_le_inputs (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal}
    {x y z : ℚ} (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (h : |x| * |y| + |z| ≤ fmt.maxFinite) :
    ∃ r : ℚ, (valueOf fmt m true false a b c).toRat? = some r ∧
      |r - (x * y + z)| ≤ max (fmt.relErr m * (|x| * |y| + |z|)) (pow2 fmt.emin) +
        pow2 fmt.emin * (|x| + |y| + 1) := by
  have hf := abs_flushed_le fmt x y z
  obtain ⟨r, hr, hb'⟩ := abs_valueOf_ftz_sub_le fmt m ha hb hc (hf.trans h)
  refine ⟨r, hr, ?_⟩
  have h1 : |r - (x * y + z)| ≤ |r - flushed fmt x y z| + |flushed fmt x y z - (x * y + z)| := by
    have := abs_add_le (r - flushed fmt x y z) (flushed fmt x y z - (x * y + z))
    simpa using this
  have h2 : max (fmt.relErr m * |flushed fmt x y z|) (pow2 fmt.emin) ≤
      max (fmt.relErr m * (|x| * |y| + |z|)) (pow2 fmt.emin) :=
    max_le_max (mul_le_mul_of_nonneg_left hf (fmt.relErr_pos m).le) le_rfl
  linarith [abs_flushed_sub_le fmt x y z]

/-- **`fma` with `.sat`.** The value without `.sat`, clamped to the range from 0 to 1. -/
theorem toRat?_valueOf_sat (fmt : FloatFormat) (m : RoundingMode) (ftz : Bool) {a b c : FVal}
    {r : ℚ} (h : (valueOf fmt m ftz false a b c).toRat? = some r) :
    (valueOf fmt m ftz true a b c).toRat? = some (max 0 (min 1 r)) := by
  rw [valueOf_sat]; exact toRat?_saturate h

/-- With `.sat` the value is a number from 0 to 1 for all operands: infinities and NaNs
too, and whatever the size of the exact result. -/
theorem valueOf_sat_range (fmt : FloatFormat) (m : RoundingMode) (ftz : Bool) (a b c : FVal) :
    ∃ r : ℚ, (valueOf fmt m ftz true a b c).toRat? = some r ∧ 0 ≤ r ∧ r ≤ 1 := by
  rw [valueOf_sat]; exact saturate_range _

/-- With `.sat` the value is as close to the clamped exact result as the value without
`.sat` is to the exact result. -/
theorem abs_valueOf_sat_sub_le (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℚ}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y) (hc : c.toRat? = some z)
    (h : |x * y + z| ≤ fmt.maxFinite) :
    ∃ r : ℚ, (valueOf fmt m false true a b c).toRat? = some r ∧ 0 ≤ r ∧ r ≤ 1 ∧
      |r - max 0 (min 1 (x * y + z))| ≤ max (fmt.relErr m * |x * y + z|) (fmt.absErr m) := by
  have hr := toRat?_valueOf_sat fmt m false (toRat?_valueOf fmt m ha hb hc h)
  refine ⟨_, hr, le_max_left _ _, max_le (by norm_num) (min_le_left _ _), ?_⟩
  exact (abs_clamp_sub_le _ _).trans (fmt.abs_roundValue_sub_le_max m _)

/-! ## The value is written and read back -/

/-- **The value of `fma` is a NaN or has an encoding**, for all operands and all forms. -/
theorem valueOf_nan_or_representable {fmt : FloatFormat} (hI : fmt.Ieee)
    (h1 : fmt.Representable (.finite 1)) (m : RoundingMode) (ftz sat : Bool) (a b c : FVal) :
    valueOf fmt m ftz sat a b c = .nan ∨ fmt.Representable (valueOf fmt m ftz sat a b c) := by
  have hcore : ∀ e : FVal,
      roundFtz fmt m ftz e = .nan ∨ fmt.Representable (roundFtz fmt m ftz e) := fun e => by
    by_cases he : e = .nan
    · subst he; exact .inl (roundFtz_nan fmt m ftz)
    · exact .inr (representable_roundFtz hI m ftz he)
  cases sat
  · simpa [valueOf] using hcore _
  · right
    rw [valueOf_sat]
    exact representable_saturate hI h1 (by simpa [valueOf] using hcore _)

/-- **A value of `fma` that is not a NaN is read back as it was written**: it has an
encoding, and decoding that from a register at least as wide as the format gives the
value. -/
theorem decode_valueOf {fmt : FloatFormat} (hI : fmt.Ieee) (h1 : fmt.Representable (.finite 1))
    (m : RoundingMode) (ftz sat : Bool) (a b c : FVal)
    (hv : valueOf fmt m ftz sat a b c ≠ .nan) {w : ℕ} (hw : fmt.width ≤ w) :
    ∃ n : ℕ, fmt.encode? (valueOf fmt m ftz sat a b c) = some n ∧
      fmt.decode (BitVec.ofNat w n) = valueOf fmt m ftz sat a b c := by
  have hr := (valueOf_nan_or_representable hI h1 m ftz sat a b c).resolve_left hv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hr
  exact ⟨n, hn, FloatFormat.decode_ofNat_of_encode? hI hn hw⟩

/-- `fma` on `.f32`: a value that is not a NaN is read back from a 32-bit register as it
was written. -/
theorem f32_decode (m : RoundingMode) (ftz sat : Bool) (a b c : FVal)
    (hv : valueOf .binary32 m ftz sat a b c ≠ .nan) :
    ∃ n : ℕ, FloatFormat.binary32.encode? (valueOf .binary32 m ftz sat a b c) = some n ∧
      FloatFormat.binary32.decode (BitVec.ofNat 32 n) = valueOf .binary32 m ftz sat a b c :=
  decode_valueOf FloatFormat.ieee_binary32 FloatFormat.representable_one_binary32 m ftz sat a b c
    hv (by decide)

/-- `fma` on `.f64`: a value that is not a NaN is read back from a 64-bit register as it
was written. -/
theorem f64_decode (m : RoundingMode) (ftz sat : Bool) (a b c : FVal)
    (hv : valueOf .binary64 m ftz sat a b c ≠ .nan) :
    ∃ n : ℕ, FloatFormat.binary64.encode? (valueOf .binary64 m ftz sat a b c) = some n ∧
      FloatFormat.binary64.decode (BitVec.ofNat 64 n) = valueOf .binary64 m ftz sat a b c :=
  decode_valueOf FloatFormat.ieee_binary64 FloatFormat.representable_one_binary64 m ftz sat a b c
    hv (by decide)

/-! ## Over the reals -/

/-- Plain `fma`: the error is at most the relative error times the magnitude of
`x * y + z`, or at most the absolute error. -/
theorem toReal?_valueOf (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℝ}
    (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (h : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ r : ℝ, (valueOf fmt m false false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ max ((fmt.relErr m : ℝ) * |x * y + z|) (fmt.absErr m) := by
  rw [valueOf_plain]
  exact fmt.toReal?_round m (FVal.toReal?_fma ha hb hc _) h

/-- Plain `fma` with an exact result that is not below the smallest normal number. -/
theorem toReal?_valueOf_of_normal (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal}
    {x y z : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (h : |x * y + z| ≤ (fmt.maxFinite : ℝ)) (hn : (pow2 fmt.emin : ℝ) ≤ |x * y + z|) :
    ∃ r : ℝ, (valueOf fmt m false false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ (fmt.relErr m : ℝ) * |x * y + z| := by
  rw [valueOf_plain]
  exact fmt.toReal?_round_of_normal m (FVal.toReal?_fma ha hb hc _) h hn

/-- Plain `fma` in the standard model of rounding. -/
theorem toReal?_valueOf_model (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℝ}
    (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (h : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ r δ η : ℝ, (valueOf fmt m false false a b c).toReal? = some r ∧
      r = (x * y + z) * (1 + δ) + η ∧ |δ| ≤ (fmt.relErr m : ℝ) ∧ |η| ≤ (fmt.absErr m : ℝ) ∧
      δ * η = 0 := by
  rw [valueOf_plain]
  exact fmt.toReal?_round_model m (FVal.toReal?_fma ha hb hc _) h

/-- `fma` with `.ftz`, for inputs that are zero or not below the smallest normal number:
the error is at most the relative error times the magnitude of `x * y + z`, or at most
the smallest normal number. -/
theorem toReal?_valueOf_ftz (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℝ}
    (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (hx : x = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |x|) (hy : y = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |y|)
    (hz : z = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |z|) (h : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ r : ℝ, (valueOf fmt m true false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ max ((fmt.relErr m : ℝ) * |x * y + z|) (pow2 fmt.emin : ℚ) := by
  obtain ⟨p, hp, rfl⟩ := FVal.toReal?_eq_some.mp ha
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hb
  obtain ⟨s, hs, rfl⟩ := FVal.toReal?_eq_some.mp hc
  have hx' : p = 0 ∨ pow2 fmt.emin ≤ |p| := by exact_mod_cast hx
  have hy' : q = 0 ∨ pow2 fmt.emin ≤ |q| := by exact_mod_cast hy
  have hz' : s = 0 ∨ pow2 fmt.emin ≤ |s| := by exact_mod_cast hz
  have hfl := flushed_of_normal hx' hy' hz'
  have h' : |flushed fmt p q s| ≤ fmt.maxFinite := by rw [hfl]; exact_mod_cast h
  obtain ⟨r, hr, hb'⟩ := abs_valueOf_ftz_sub_le fmt m hp hq hs h'
  rw [hfl] at hb'
  exact ⟨r, FVal.toReal?_eq_some.mpr ⟨r, hr, rfl⟩, by exact_mod_cast hb'⟩

/-- `fma` with `.ftz` where neither an input nor `x * y + z` is subnormal: the error is at
most the relative error times the magnitude of `x * y + z`, as without `.ftz`. -/
theorem toReal?_valueOf_ftz_of_normal (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal}
    {x y z : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (hx : x = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |x|) (hy : y = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |y|)
    (hz : z = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |z|) (h : |x * y + z| ≤ (fmt.maxFinite : ℝ))
    (hn : (pow2 fmt.emin : ℝ) ≤ |x * y + z|) :
    ∃ r : ℝ, (valueOf fmt m true false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ (fmt.relErr m : ℝ) * |x * y + z| := by
  obtain ⟨p, hp, rfl⟩ := FVal.toReal?_eq_some.mp ha
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hb
  obtain ⟨s, hs, rfl⟩ := FVal.toReal?_eq_some.mp hc
  have hx' : p = 0 ∨ pow2 fmt.emin ≤ |p| := by exact_mod_cast hx
  have hy' : q = 0 ∨ pow2 fmt.emin ≤ |q| := by exact_mod_cast hy
  have hz' : s = 0 ∨ pow2 fmt.emin ≤ |s| := by exact_mod_cast hz
  have hfl := flushed_of_normal hx' hy' hz'
  have h' : |p * q + s| ≤ fmt.maxFinite := by exact_mod_cast h
  have hn' : pow2 fmt.emin ≤ |p * q + s| := by exact_mod_cast hn
  have hr := toRat?_valueOf_ftz_of_normal fmt m hp hq hs (by rw [hfl]; exact h')
    (by rw [hfl]; exact hn')
  rw [hfl] at hr
  exact ⟨_, FVal.toReal?_eq_some.mpr ⟨_, hr, rfl⟩,
    by exact_mod_cast fmt.abs_roundValue_sub_le_rel m hn'⟩

/-- `fma` with `.ftz`, for any inputs. -/
theorem toReal?_valueOf_ftz_inputs (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal}
    {x y z : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (h : |x| * |y| + |z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ r : ℝ, (valueOf fmt m true false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ max ((fmt.relErr m : ℝ) * (|x| * |y| + |z|)) (pow2 fmt.emin : ℚ) +
        (pow2 fmt.emin : ℚ) * (|x| + |y| + 1) := by
  obtain ⟨p, hp, rfl⟩ := FVal.toReal?_eq_some.mp ha
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hb
  obtain ⟨s, hs, rfl⟩ := FVal.toReal?_eq_some.mp hc
  obtain ⟨r, hr, hb'⟩ := abs_valueOf_ftz_sub_le_inputs fmt m hp hq hs (by exact_mod_cast h)
  exact ⟨r, FVal.toReal?_eq_some.mpr ⟨r, hr, rfl⟩, by exact_mod_cast hb'⟩

/-- `fma` with `.sat`, against the clamped `x * y + z`. -/
theorem toReal?_valueOf_sat (fmt : FloatFormat) (m : RoundingMode) {a b c : FVal} {x y z : ℝ}
    (ha : a.toReal? = some x) (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (h : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ r : ℝ, (valueOf fmt m false true a b c).toReal? = some r ∧ 0 ≤ r ∧ r ≤ 1 ∧
      |r - max 0 (min 1 (x * y + z))| ≤ max ((fmt.relErr m : ℝ) * |x * y + z|) (fmt.absErr m) := by
  obtain ⟨p, hp, rfl⟩ := FVal.toReal?_eq_some.mp ha
  obtain ⟨q, hq, rfl⟩ := FVal.toReal?_eq_some.mp hb
  obtain ⟨s, hs, rfl⟩ := FVal.toReal?_eq_some.mp hc
  obtain ⟨r, hr, h0, h1, hb'⟩ := abs_valueOf_sat_sub_le fmt m hp hq hs (by exact_mod_cast h)
  exact ⟨r, FVal.toReal?_eq_some.mpr ⟨r, hr, rfl⟩, by exact_mod_cast h0, by exact_mod_cast h1,
    by exact_mod_cast hb'⟩


/-! ## Single and double precision, to nearest -/

/-- `fma.rn.f32`: the error is at most `2^-24` of the magnitude of `x * y + z`, or at most
`2^-150`. -/
theorem f32_rn {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y)
    (hc : c.toReal? = some z) (h : |x * y + z| ≤ 2 ^ 128 - 2 ^ 104) :
    ∃ r : ℝ, (valueOf .binary32 .rn false false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ max (2 ^ (-24 : ℤ) * |x * y + z|) (2 ^ (-150 : ℤ)) := by
  rw [valueOf_plain]
  exact FloatFormat.round_binary32_rn (FVal.toReal?_fma ha hb hc _) h

/-- `fma.rn.f32` with an exact result that is not below `2^-126`: the error is at most
`2^-24` of its magnitude. -/
theorem f32_rn_of_normal {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x)
    (hb : b.toReal? = some y) (hc : c.toReal? = some z) (h : |x * y + z| ≤ 2 ^ 128 - 2 ^ 104)
    (hn : 2 ^ (-126 : ℤ) ≤ |x * y + z|) :
    ∃ r : ℝ, (valueOf .binary32 .rn false false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ 2 ^ (-24 : ℤ) * |x * y + z| := by
  rw [valueOf_plain]
  exact FloatFormat.round_binary32_rn_of_normal (FVal.toReal?_fma ha hb hc _) h hn

/-- `fma.rn.ftz.f32` for inputs that are zero or not below `2^-126`: the error is at most
`2^-24` of the magnitude of `x * y + z`, or at most `2^-126`. -/
theorem f32_rn_ftz {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x)
    (hb : b.toReal? = some y) (hc : c.toReal? = some z)
    (hx : x = 0 ∨ 2 ^ (-126 : ℤ) ≤ |x|) (hy : y = 0 ∨ 2 ^ (-126 : ℤ) ≤ |y|)
    (hz : z = 0 ∨ 2 ^ (-126 : ℤ) ≤ |z|) (h : |x * y + z| ≤ 2 ^ 128 - 2 ^ 104) :
    ∃ r : ℝ, (valueOf .binary32 .rn true false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ max (2 ^ (-24 : ℤ) * |x * y + z|) (2 ^ (-126 : ℤ)) := by
  have he : ((pow2 FloatFormat.binary32.emin : ℚ) : ℝ) = 2 ^ (-126 : ℤ) := by
    rw [FloatFormat.binary32_emin, pow2_eq]; push_cast; rfl
  have := toReal?_valueOf_ftz .binary32 .rn ha hb hc (by rw [he]; exact hx) (by rw [he]; exact hy)
    (by rw [he]; exact hz) (by rw [FloatFormat.binary32_maxFinite]; push_cast; exact h)
  rw [he, FloatFormat.binary32_relErr_rn] at this
  push_cast at this
  exact this

/-- `fma.rn.sat.f32`: a number from 0 to 1, as close to the clamped `x * y + z` as the
plain value is to `x * y + z`. -/
theorem f32_rn_sat {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x)
    (hb : b.toReal? = some y) (hc : c.toReal? = some z) (h : |x * y + z| ≤ 2 ^ 128 - 2 ^ 104) :
    ∃ r : ℝ, (valueOf .binary32 .rn false true a b c).toReal? = some r ∧ 0 ≤ r ∧ r ≤ 1 ∧
      |r - max 0 (min 1 (x * y + z))| ≤ max (2 ^ (-24 : ℤ) * |x * y + z|) (2 ^ (-150 : ℤ)) := by
  have := toReal?_valueOf_sat .binary32 .rn ha hb hc
    (by rw [FloatFormat.binary32_maxFinite]; push_cast; exact h)
  rw [FloatFormat.binary32_relErr_rn, FloatFormat.binary32_absErr_rn] at this
  push_cast at this
  exact this

set_option exponentiation.threshold 2000 in
/-- `fma.rn.f64`: the error is at most `2^-53` of the magnitude of `x * y + z`, or at most
`2^-1075`. -/
theorem f64_rn {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x) (hb : b.toReal? = some y)
    (hc : c.toReal? = some z) (h : |x * y + z| ≤ 2 ^ 1024 - 2 ^ 971) :
    ∃ r : ℝ, (valueOf .binary64 .rn false false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ max (2 ^ (-53 : ℤ) * |x * y + z|) (2 ^ (-1075 : ℤ)) := by
  rw [valueOf_plain]
  exact FloatFormat.round_binary64_rn (FVal.toReal?_fma ha hb hc _) h

set_option exponentiation.threshold 2000 in
/-- `fma.rn.f64` with an exact result that is not below `2^-1022`: the error is at most
`2^-53` of its magnitude. -/
theorem f64_rn_of_normal {a b c : FVal} {x y z : ℝ} (ha : a.toReal? = some x)
    (hb : b.toReal? = some y) (hc : c.toReal? = some z) (h : |x * y + z| ≤ 2 ^ 1024 - 2 ^ 971)
    (hn : 2 ^ (-1022 : ℤ) ≤ |x * y + z|) :
    ∃ r : ℝ, (valueOf .binary64 .rn false false a b c).toReal? = some r ∧
      |r - (x * y + z)| ≤ 2 ^ (-53 : ℤ) * |x * y + z| := by
  rw [valueOf_plain]
  exact FloatFormat.round_binary64_rn_of_normal (FVal.toReal?_fma ha hb hc _) h hn

/-! ## What executing it does, over the reals

The laws of `PTXLean/Instructions/Fma.lean` say which bits the destination gets. Here they
are put together with the bounds above and with the fact that the value has an encoding
and is read back from it: the destination holds a number, and the number is this close to
`x * y + z`. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **From the value to the destination.** If the value of the form for the operands is the
number `r`, the program has one behaviour, and in it the destination holds bits that stand
for `r`. -/
theorem behaves_exec_of_toReal? {s : Exec} (f : Form) {fmt : FloatFormat}
    (hf : formatOf f.t = some fmt) (hI : fmt.Ieee) (h1 : fmt.Representable (.finite 1))
    (hwid : fmt.width ≤ f.t.width) {x y z : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hw : Interp.Writes d id f.t f.dst s) {r : ℝ}
    (hr : (value f x y z).toReal? = some r) :
    ∃ bits : BitVec f.t.width,
      Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s)) ∧
      (fmt.decode bits).toReal? = some r := by
  have hv : value f x y z ≠ .nan := by
    intro h; rw [h] at hr; simp [FVal.toReal?, FVal.toRat?] at hr
  have hval := value_eq f hf x y z
  have hrep := (valueOf_nan_or_representable hI h1 f.rnd f.ftz f.sat _ _ _).resolve_left
    (by rw [← hval]; exact hv)
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hrep
  rw [← hval] at hn
  refine ⟨BitVec.ofNat _ n, behaves_exec f hf ha hb hc hw hv hn, ?_⟩
  rw [FloatFormat.decode_ofNat_of_encode? hI hn hwid]
  exact hr

/-- **The real-number law of `fma`**, without `.ftz` and `.sat`. If the sources read as the
numbers `x`, `y`, `z`, the destination can be written, and `x * y + z` is not beyond the
largest finite number, the program has one behaviour; in it the destination holds a
number `r` within the rounding error of `x * y + z`. -/
theorem behaves_exec_real {s : Exec} (f : Form) {fmt : FloatFormat}
    (hf : formatOf f.t = some fmt) (hI : fmt.Ieee) (h1 : fmt.Representable (.finite 1))
    (hwid : fmt.width ≤ f.t.width) (hftz : f.ftz = false) (hsat : f.sat = false) {x y z : ℝ}
    (ha : ReadsNum d id f.t f.a s fmt x) (hb : ReadsNum d id f.t f.b s fmt y)
    (hc : ReadsNum d id f.t f.c s fmt z) (hw : Interp.Writes d id f.t f.dst s)
    (hmax : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ (bits : BitVec f.t.width) (r : ℝ),
      Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s)) ∧
      (fmt.decode bits).toReal? = some r ∧
      |r - (x * y + z)| ≤ max ((fmt.relErr f.rnd : ℝ) * |x * y + z|) (fmt.absErr f.rnd) := by
  obtain ⟨bx, hbx, hx⟩ := ha
  obtain ⟨by', hby, hy⟩ := hb
  obtain ⟨bz, hbz, hz⟩ := hc
  obtain ⟨r, hr, hbound⟩ := toReal?_valueOf fmt f.rnd hx hy hz hmax
  have hval : value f bx by' bz =
      valueOf fmt f.rnd false false (fmt.decode bx) (fmt.decode by') (fmt.decode bz) := by
    rw [value_eq f hf, hftz, hsat]
  obtain ⟨bits, hbeh, hdec⟩ := behaves_exec_of_toReal? f hf hI h1 hwid hbx hby hbz hw
    (by rw [hval]; exact hr)
  exact ⟨bits, r, hbeh, hdec, hbound⟩

/-- **The real-number law of `fma` with `.ftz`**, for sources that are zero or not below the
smallest normal number: the destination holds a number within the relative error of
`x * y + z`, or within the smallest normal number of it. -/
theorem behaves_exec_real_ftz {s : Exec} (f : Form) {fmt : FloatFormat}
    (hf : formatOf f.t = some fmt) (hI : fmt.Ieee) (h1 : fmt.Representable (.finite 1))
    (hwid : fmt.width ≤ f.t.width) (hftz : f.ftz = true) (hsat : f.sat = false) {x y z : ℝ}
    (ha : ReadsNum d id f.t f.a s fmt x) (hb : ReadsNum d id f.t f.b s fmt y)
    (hc : ReadsNum d id f.t f.c s fmt z) (hw : Interp.Writes d id f.t f.dst s)
    (hx0 : x = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |x|) (hy0 : y = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |y|)
    (hz0 : z = 0 ∨ (pow2 fmt.emin : ℝ) ≤ |z|) (hmax : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ (bits : BitVec f.t.width) (r : ℝ),
      Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s)) ∧
      (fmt.decode bits).toReal? = some r ∧
      |r - (x * y + z)| ≤ max ((fmt.relErr f.rnd : ℝ) * |x * y + z|) (pow2 fmt.emin : ℚ) := by
  obtain ⟨bx, hbx, hx⟩ := ha
  obtain ⟨by', hby, hy⟩ := hb
  obtain ⟨bz, hbz, hz⟩ := hc
  obtain ⟨r, hr, hbound⟩ := toReal?_valueOf_ftz fmt f.rnd hx hy hz hx0 hy0 hz0 hmax
  have hval : value f bx by' bz =
      valueOf fmt f.rnd true false (fmt.decode bx) (fmt.decode by') (fmt.decode bz) := by
    rw [value_eq f hf, hftz, hsat]
  obtain ⟨bits, hbeh, hdec⟩ := behaves_exec_of_toReal? f hf hI h1 hwid hbx hby hbz hw
    (by rw [hval]; exact hr)
  exact ⟨bits, r, hbeh, hdec, hbound⟩

/-- **The real-number law of `fma` with `.sat`**: the destination holds a number from 0 to 1,
as close to the clamped `x * y + z` as the plain result is to `x * y + z`. -/
theorem behaves_exec_real_sat {s : Exec} (f : Form) {fmt : FloatFormat}
    (hf : formatOf f.t = some fmt) (hI : fmt.Ieee) (h1 : fmt.Representable (.finite 1))
    (hwid : fmt.width ≤ f.t.width) (hftz : f.ftz = false) (hsat : f.sat = true) {x y z : ℝ}
    (ha : ReadsNum d id f.t f.a s fmt x) (hb : ReadsNum d id f.t f.b s fmt y)
    (hc : ReadsNum d id f.t f.c s fmt z) (hw : Interp.Writes d id f.t f.dst s)
    (hmax : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ (bits : BitVec f.t.width) (r : ℝ),
      Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s)) ∧
      (fmt.decode bits).toReal? = some r ∧ 0 ≤ r ∧ r ≤ 1 ∧
      |r - max 0 (min 1 (x * y + z))| ≤
        max ((fmt.relErr f.rnd : ℝ) * |x * y + z|) (fmt.absErr f.rnd) := by
  obtain ⟨bx, hbx, hx⟩ := ha
  obtain ⟨by', hby, hy⟩ := hb
  obtain ⟨bz, hbz, hz⟩ := hc
  obtain ⟨r, hr, h0, h1', hbound⟩ := toReal?_valueOf_sat fmt f.rnd hx hy hz hmax
  have hval : value f bx by' bz =
      valueOf fmt f.rnd false true (fmt.decode bx) (fmt.decode by') (fmt.decode bz) := by
    rw [value_eq f hf, hftz, hsat]
  obtain ⟨bits, hbeh, hdec⟩ := behaves_exec_of_toReal? f hf hI h1 hwid hbx hby hbz hw
    (by rw [hval]; exact hr)
  exact ⟨bits, r, hbeh, hdec, h0, h1', hbound⟩

/-! ## One step of the machine -/

/-- The program of a statement whose form is an `fma` without a guard. -/
theorem program_eq {st : LStmt Instructions.Form} {f : Form} (hg : st.guard = none)
    (hform : st.form = .fma f) : Step.program semantics st = exec f := by
  rw [Step.program_of_guard_none hg, hform]; rfl

/-- **An executed `fma`, over the reals.** If the thread is at an `fma` without a guard,
`.ftz` or `.sat`, its sources read as the numbers `x`, `y`, `z`, its destination can be
written, and `x * y + z` is not beyond the largest finite number, then the step has exactly
one outcome: the destination holds a number `r` within the rounding error of `x * y + z`,
the thread is at the next instruction, and nothing else has changed. -/
theorem step_real {m : LModule Instructions.Form} {s : Exec} {st : LStmt Instructions.Form}
    (hat : Step.At m id s st d) (hg : st.guard = none) {f : Form} (hform : st.form = .fma f)
    {fmt : FloatFormat} (hf : formatOf f.t = some fmt) (hI : fmt.Ieee)
    (h1 : fmt.Representable (.finite 1)) (hwid : fmt.width ≤ f.t.width)
    (hftz : f.ftz = false) (hsat : f.sat = false) {x y z : ℝ}
    (ha : ReadsNum d id f.t f.a s fmt x) (hb : ReadsNum d id f.t f.b s fmt y)
    (hc : ReadsNum d id f.t f.c s fmt z) (hw : Interp.Writes d id f.t f.dst s)
    (hmax : |x * y + z| ≤ (fmt.maxFinite : ℝ)) :
    ∃ (bits : BitVec f.t.width) (r : ℝ),
      (∀ out, Step.Behaves semantics m id s out ↔
        out = .ok (Step.goNext id (Interp.setDest id f.t f.dst bits (Step.enter id s)))) ∧
      (fmt.decode bits).toReal? = some r ∧
      |r - (x * y + z)| ≤ max ((fmt.relErr f.rnd : ℝ) * |x * y + z|) (fmt.absErr f.rnd) := by
  obtain ⟨bits, r, hbeh, hdec, hbound⟩ := behaves_exec_real (id := id) f hf hI h1 hwid hftz hsat
    ha.enter hb.enter hc.enter (hw.enter (id' := id)) hmax
  refine ⟨bits, r, fun out => ?_, hdec, hbound⟩
  exact Step.behaves_goNext_setDest hat (by rw [program_eq hg hform]; exact hbeh) out

/-- **An executed `fma.rn.f32`.** The destination holds a number within `2^-24` of the
magnitude of `x * y + z`, or within `2^-150`. -/
theorem f32_rn_step {m : LModule Instructions.Form} {s : Exec} {st : LStmt Instructions.Form}
    (hat : Step.At m id s st d) (hg : st.guard = none) {f : Form} (hform : st.form = .fma f)
    (ht : f.t = .f32) (hrn : f.rnd = .rn) (hftz : f.ftz = false) (hsat : f.sat = false)
    {x y z : ℝ} (ha : ReadsNum d id f.t f.a s .binary32 x)
    (hb : ReadsNum d id f.t f.b s .binary32 y) (hc : ReadsNum d id f.t f.c s .binary32 z)
    (hw : Interp.Writes d id f.t f.dst s) (hmax : |x * y + z| ≤ 2 ^ 128 - 2 ^ 104) :
    ∃ (bits : BitVec f.t.width) (r : ℝ),
      (∀ out, Step.Behaves semantics m id s out ↔
        out = .ok (Step.goNext id (Interp.setDest id f.t f.dst bits (Step.enter id s)))) ∧
      (FloatFormat.binary32.decode bits).toReal? = some r ∧
      |r - (x * y + z)| ≤ max (2 ^ (-24 : ℤ) * |x * y + z|) (2 ^ (-150 : ℤ)) := by
  have := step_real hat hg hform (fmt := .binary32) (by rw [ht]; rfl) FloatFormat.ieee_binary32
    FloatFormat.representable_one_binary32 (by rw [ht]; decide) hftz hsat ha hb hc hw
    (by rw [FloatFormat.binary32_maxFinite]; push_cast; exact hmax)
  rw [hrn, FloatFormat.binary32_relErr_rn, FloatFormat.binary32_absErr_rn] at this
  push_cast at this
  exact this

set_option exponentiation.threshold 2000 in
/-- **An executed `fma.rn.f64`.** The destination holds a number within `2^-53` of the
magnitude of `x * y + z`, or within `2^-1075`. -/
theorem f64_rn_step {m : LModule Instructions.Form} {s : Exec} {st : LStmt Instructions.Form}
    (hat : Step.At m id s st d) (hg : st.guard = none) {f : Form} (hform : st.form = .fma f)
    (ht : f.t = .f64) (hrn : f.rnd = .rn) (hftz : f.ftz = false) (hsat : f.sat = false)
    {x y z : ℝ} (ha : ReadsNum d id f.t f.a s .binary64 x)
    (hb : ReadsNum d id f.t f.b s .binary64 y) (hc : ReadsNum d id f.t f.c s .binary64 z)
    (hw : Interp.Writes d id f.t f.dst s) (hmax : |x * y + z| ≤ 2 ^ 1024 - 2 ^ 971) :
    ∃ (bits : BitVec f.t.width) (r : ℝ),
      (∀ out, Step.Behaves semantics m id s out ↔
        out = .ok (Step.goNext id (Interp.setDest id f.t f.dst bits (Step.enter id s)))) ∧
      (FloatFormat.binary64.decode bits).toReal? = some r ∧
      |r - (x * y + z)| ≤ max (2 ^ (-53 : ℤ) * |x * y + z|) (2 ^ (-1075 : ℤ)) := by
  have := step_real hat hg hform (fmt := .binary64) (by rw [ht]; rfl) FloatFormat.ieee_binary64
    FloatFormat.representable_one_binary64 (by rw [ht]; decide) hftz hsat ha hb hc hw
    (by rw [FloatFormat.binary64_maxFinite]; push_cast; exact hmax)
  rw [hrn, FloatFormat.binary64_relErr_rn, FloatFormat.binary64_absErr_rn] at this
  push_cast at this
  exact this

/-- How an operand is shown to hold a number: it reads as bits, here those of 1.0, and
the bits stand for the number. -/
example {s : Exec} {a : LAtom}
    (h : Interp.Reads d id .f32 a s (0x3f800000 : BitVec DataType.f32.width)) :
    ReadsNum d id .f32 a s .binary32 1 :=
  ⟨_, h, FVal.toReal?_eq_some.mpr ⟨1, by decide +kernel, by norm_num⟩⟩

end Laws

/-! ## The exact statement on examples -/

/-- `0.5 * 2^-126 + 0` is flushed in single precision, so `toRat?_valueOf_ftz` gives zero
for it; the rounded value, which the statement does not allow, would be `2^-127`. -/
example : flushes .binary32 .rn (flushed .binary32 (1 / 2) (pow2 (-126)) 0) ∧
    FloatFormat.binary32.roundValue .rn (flushed .binary32 (1 / 2) (pow2 (-126)) 0)
      = pow2 (-127) := by
  decide +kernel

/-- `(1 - 2^-24) * 2^-126` is flushed in every rounding mode, although rounding it in the
format to nearest gives the smallest normal number. -/
example : flushes .binary32 .rn ((1 - pow2 (-24)) * pow2 (-126)) ∧
    flushes .binary32 .rna ((1 - pow2 (-24)) * pow2 (-126)) ∧
    flushes .binary32 .rz ((1 - pow2 (-24)) * pow2 (-126)) ∧
    flushes .binary32 .rm ((1 - pow2 (-24)) * pow2 (-126)) ∧
    flushes .binary32 .rp ((1 - pow2 (-24)) * pow2 (-126)) ∧
    FloatFormat.binary32.roundValue .rn ((1 - pow2 (-24)) * pow2 (-126)) = pow2 (-126) := by
  decide +kernel

/-- `(1 - 2^-46) * 2^-126` is not flushed when rounding to nearest or upward, and is
flushed when rounding toward zero. -/
example : ¬ flushes .binary32 .rn ((1 - pow2 (-46)) * pow2 (-126)) ∧
    ¬ flushes .binary32 .rp ((1 - pow2 (-46)) * pow2 (-126)) ∧
    flushes .binary32 .rz ((1 - pow2 (-46)) * pow2 (-126)) := by
  decide +kernel

end Fma

end Instructions

end PTX
