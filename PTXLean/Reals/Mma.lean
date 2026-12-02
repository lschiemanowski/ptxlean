module

public import PTXLean.Reals.Floats

/-!
# `mma.sync` with half-precision elements, over the reals

`PTXLean/Instructions/MmaFloat.lean` holds each element of the result to the bound the
launch lists for the device (`MmaFloat.allowed`), and says what that means in exact
rationals (`MmaFloat.allowed_bound`). Here it is said over the reals, with sums in place
of folds over lists:

* `MmaFloat.total_terms`, `magnitude_terms`: the sum of the terms of an element is
  `a 0 * b 0 + ... + a 15 * b 15 + c`, and the sum of their magnitudes is
  `|a 0 * b 0| + ... + |a 15 * b 15| + |c|`;
* `MmaFloat.allowed_bound_real`: a result the oracle is allowed, for an element whose
  inputs stand for the numbers `a k`, `b k` and `c`, is a real number `d` with
  `|d - (Σ a k * b k + c)| ≤ β * (Σ |a k * b k| + |c|)`, where `β` is the bound the launch
  lists, if the sum of the magnitudes is so small that the result cannot leave the format.

The bound `β` is not proved of any device (`docs/design.md`, 8.6). What is proved is what
follows from it.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MmaFloat

theorem foldl_add (ts : List ℚ) : ∀ a : ℚ, ts.foldl (· + ·) a = a + ts.sum := by
  induction ts with
  | nil => intro a; simp
  | cons t ts ih => intro a; rw [List.foldl_cons, ih, List.sum_cons]; ring

theorem foldl_abs (ts : List ℚ) :
    ∀ a : ℚ, ts.foldl (fun acc t => acc + t.abs) a = a + (ts.map (|·|)).sum := by
  induction ts with
  | nil => intro a; simp
  | cons t ts ih =>
    intro a
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ratAbs_eq]
    ring

theorem sum_map_range (f : ℕ → ℚ) :
    ∀ n, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n,
      Finset.sum_range_succ]
    simp

theorem cast_sum_range (f : ℕ → ℚ) :
    ∀ n, ((∑ k ∈ Finset.range n, f k : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Rat.cast_add, cast_sum_range f n]

/-- The sum of the terms of an element. -/
theorem total_terms (a b : ℕ → ℚ) (c : ℚ) :
    total ((List.range 16).map (fun k => a k * b k) ++ [c]) =
      ∑ k ∈ Finset.range 16, a k * b k + c := by
  unfold total
  rw [foldl_add, List.sum_append, sum_map_range]
  simp

/-- The sum of their magnitudes. -/
theorem magnitude_terms (a b : ℕ → ℚ) (c : ℚ) :
    magnitude ((List.range 16).map (fun k => a k * b k) ++ [c]) =
      ∑ k ∈ Finset.range 16, |a k * b k| + |c| := by
  unfold magnitude
  rw [foldl_abs, List.map_append, List.sum_append, List.map_map]
  rw [show ((fun x : ℚ => |x|) ∘ fun k => a k * b k) = fun k => |a k * b k| from rfl,
    sum_map_range]
  simp

/-- **The bound for an element of D, over the reals.** The launch lists the bound `β` for
the form. The sixteen elements of the row of A stand for the numbers `a k`, those of the
column of B for `b k`, and the accumulator for `c`, none of them a NaN, an infinity or a
subnormal number. If `(Σ |a k * b k| + |c|) (1 + β)` is within the format, a result the
oracle is allowed is a real number `d` with

  `|d - (Σ a k * b k + c)| ≤ β * (Σ |a k * b k| + |c|)`. -/
theorem allowed_bound_real {β : ℚ} {lane : ℕ} {own : List ℕ} {table : ℕ → Option (List ℕ)}
    {i v : ℕ} {a b : ℕ → ℚ} {c : ℚ}
    (ha : ∀ k < 16, regular .binary16 (bitsA table (Mma.rowOf lane i) k) = some (a k))
    (hb : ∀ k < 16, regular .binary16 (bitsB table k (Mma.colOf lane i)) = some (b k))
    (hc : regular .binary32 (own.getD (6 + i) 0) = some c)
    (h : allowed (some β) (terms? lane own table i) v = true)
    (hS : (∑ k ∈ Finset.range 16, |(a k : ℝ) * b k| + |(c : ℝ)|) * (1 + β) ≤
      (FloatFormat.binary32.maxFinite : ℝ)) :
    ∃ d : ℝ, (FloatFormat.binary32.decodeNat v).toReal? = some d ∧
      |d - (∑ k ∈ Finset.range 16, (a k : ℝ) * b k + c)| ≤
        β * (∑ k ∈ Finset.range 16, |(a k : ℝ) * b k| + |(c : ℝ)|) := by
  have hSq : magnitude ((List.range 16).map (fun k => a k * b k) ++ [c]) * (1 + β) ≤
      FloatFormat.binary32.maxFinite := by
    rw [magnitude_terms]
    have : (((∑ k ∈ Finset.range 16, |a k * b k| + |c|) * (1 + β) : ℚ) : ℝ) ≤
        ((FloatFormat.binary32.maxFinite : ℚ) : ℝ) := by
      simp only [cast_sum_range, Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_one]
      exact hS
    exact Rat.cast_le.mp this
  obtain ⟨d, hd, hbound⟩ := allowed_bound ha hb hc h hSq
  rw [ratAbs_eq, total_terms, magnitude_terms] at hbound
  refine ⟨(d : ℝ), FVal.toReal?_eq_some.mpr ⟨d, hd, rfl⟩, ?_⟩
  have := (Rat.cast_le (K := ℝ)).mpr hbound
  simp only [cast_sum_range, Rat.cast_mul, Rat.cast_abs, Rat.cast_add, Rat.cast_sub] at this
  exact this

end MmaFloat

end Instructions

end PTX
