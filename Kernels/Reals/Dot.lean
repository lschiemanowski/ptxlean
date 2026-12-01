module

public import Kernels.Dot.Proof
public import PTXLean.Reals

/-!
# The dot product, one thread: how far the result is from the exact dot product

`Kernels/Dot/Proof.lean` says which bits the kernel stores: those of `Dot.ref`, the sum of
the products with one rounding for each element. This file says how far the number those
bits stand for is from the exact dot product of the numbers in the two arrays.

**Numbers.** `val? w` is the real number the bits `w` stand for, if they stand for one: a
finite number or a zero, of either sign. `num w` is that number, and 0 otherwise. `dot`
and `absDot` are the exact `Σ xᵢ yᵢ` and `Σ |xᵢ yᵢ|` over the reals.

**The bound** (`ref_bound`). Write `u = 2^-24`, half the distance between neighbouring
single-precision numbers relative to their size. For `n` pairs of numbers, if

    (1 + u)^n * (Σ |xᵢ yᵢ| + 2^-126)  ≤  2^128 - 2^104

(the largest single-precision number), then `Dot.ref` has a value, it stands for a number
`r`, and

    |r - Σ xᵢ yᵢ|  ≤  ((1 + u)^n - 1) * (Σ |xᵢ yᵢ| + 2^-126).

* The condition is on the inputs. It says that no sum on the way can overflow; that is
  also why no sum is a NaN, which `Dot.Correct` had to ask for.
* The bound is in terms of `Σ |xᵢ yᵢ|` and not of the result: the result can be zero by
  cancellation while every product is large.
* `2^-126` is there for sums so small that they are rounded to a multiple of `2^-149`: an
  error of at most `2^-150` each, which is `u * 2^-126`.
* `ref_bound_gamma`: for `n * u < 1` the factor is at most `n u / (1 - n u)`, the form
  the bound is usually quoted in.

It comes from the error of one `fma` (`Fma.f32_rn`): with `S_k` the exact sum of the
first `k` products and `e_k` the error after `k` elements,
`|e_(k+1)| ≤ (1 + u) |e_k| + u |S_(k+1)| + 2^-150`. The proof is by induction on the
pairs left, for any sum so far (`fold_bound`).

**The kernel** (`correct_real`). For a launch as in `Dot.Correct`, with arrays of numbers
that meet the condition and an output cell that can be stored to: the launch ends, the
output cell holds bits that stand for a number `r`, and `r` is within the bound of the
exact dot product of the numbers in the arrays at the start.

Not here: arrays with an infinity or a NaN in them; the same for a kernel that multiplies
and adds without rounding modifiers, where the assembler chooses whether to fuse.
-/

@[expose] public section

namespace PTX.Kernels.Dot

open PTX.Instructions (semantics)

/-! ## Numbers -/

/-- The real number the bits stand for, if they stand for one. -/
noncomputable def val? (w : BitVec 32) : Option ℝ := (FloatFormat.binary32.decode w).toReal?

/-- The number the bits stand for; 0 for an infinity or a NaN. -/
noncomputable def num (w : BitVec 32) : ℝ := (val? w).getD 0

theorem val?_num {w : BitVec 32} (h : (val? w).isSome = true) : val? w = some (num w) := by
  unfold num
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  rw [hx]; rfl

/-- `+0` stands for 0. -/
theorem val?_zero : val? 0 = some 0 := by
  have h : FloatFormat.binary32.decode (0 : BitVec 32) = .zero false := by decide +kernel
  show (FloatFormat.binary32.decode (0 : BitVec 32)).toReal? = some 0
  rw [h]
  simp [FVal.toReal?, FVal.toRat?]

/-- The exact sum of the products of the pairs. -/
noncomputable def dotOf : List (BitVec 32 × BitVec 32) → ℝ
  | []          => 0
  | (a, b) :: ps => num a * num b + dotOf ps

/-- The sum of the magnitudes of the products. -/
noncomputable def absOf : List (BitVec 32 × BitVec 32) → ℝ
  | []          => 0
  | (a, b) :: ps => |num a * num b| + absOf ps

theorem absOf_nonneg : ∀ ps, 0 ≤ absOf ps
  | [] => le_refl 0
  | (_, _) :: ps => add_nonneg (abs_nonneg _) (absOf_nonneg ps)

/-- **The exact dot product** of the numbers in two arrays. -/
noncomputable def dot (xs ys : List (BitVec 32)) : ℝ := dotOf (xs.zip ys)

/-- The sum of the magnitudes of the products. -/
noncomputable def absDot (xs ys : List (BitVec 32)) : ℝ := absOf (xs.zip ys)

/-! ## One element -/

/-- **One step of the sum.** If the sum so far and the two elements are numbers and
`x * y + z` is not beyond the largest single-precision number, the new sum is a number
within `2^-24` of the magnitude of `x * y + z`, or within `2^-150`, of it. -/
theorem step_real {s a b : BitVec 32} {x y z : ℝ} (ha : val? a = some x) (hb : val? b = some y)
    (hs : val? s = some z) (h : |x * y + z| ≤ 2 ^ 128 - 2 ^ 104) :
    ∃ s' r, step s a b = some s' ∧ val? s' = some r ∧
      |r - (x * y + z)| ≤ max (2 ^ (-24 : ℤ) * |x * y + z|) (2 ^ (-150 : ℤ)) := by
  obtain ⟨r, hr, hbound⟩ := PTX.Instructions.Fma.f32_rn ha hb hs h
  have hv : PTX.Instructions.Fma.valueOf .binary32 .rn false false
      (FloatFormat.binary32.decode a) (FloatFormat.binary32.decode b)
      (FloatFormat.binary32.decode s) ≠ .nan := by
    intro e
    rw [e] at hr
    simp [FVal.toReal?, FVal.toRat?] at hr
  obtain ⟨k, hk, hdec⟩ := PTX.Instructions.Fma.f32_decode .rn false false _ _ _ hv
  refine ⟨BitVec.ofNat 32 k, r, ?_, ?_, hbound⟩
  · simp [step, hk]
  · rw [val?, hdec]; exact hr

/-! ## All elements -/

/-- `2^-150`, the error of a sum rounded to a multiple of `2^-149`, is `2^-24 * 2^-126`. -/
theorem eta_eq : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-24 : ℤ) * 2 ^ (-126 : ℤ) := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- **The sum of the pairs, from any sum so far.** With `z` the number the sum so far
stands for: if `(1 + u)^n * (|z| + Σ |xᵢ yᵢ| + 2^-126)` is not beyond the largest
single-precision number, the sum after the `n` pairs is a number within
`((1 + u)^n - 1) * (|z| + Σ |xᵢ yᵢ| + 2^-126)` of `z + Σ xᵢ yᵢ`. -/
theorem fold_bound : ∀ (ps : List (BitVec 32 × BitVec 32)) {acc : BitVec 32} {z : ℝ},
    (∀ p ∈ ps, (val? p.1).isSome = true ∧ (val? p.2).isSome = true) → val? acc = some z →
    (1 + 2 ^ (-24 : ℤ)) ^ ps.length * (|z| + absOf ps + 2 ^ (-126 : ℤ)) ≤ 2 ^ 128 - 2 ^ 104 →
    ∃ sum r, fold acc ps = some sum ∧ val? sum = some r ∧
      |r - (z + dotOf ps)| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ ps.length - 1) * (|z| + absOf ps + 2 ^ (-126 : ℤ))
  | [], acc, z, _, hacc, _ => ⟨acc, z, rfl, hacc, by simp [dotOf]⟩
  | (a, b) :: ps, acc, z, hps, hacc, hrange => by
    have hu : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
    have hk : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
    have hA := absOf_nonneg ps
    have hmem := hps (a, b) List.mem_cons_self
    have ha := val?_num hmem.1
    have hb := val?_num hmem.2
    -- Names for the quantities.
    generalize hx : num a = x at ha
    generalize hy : num b = y at hb
    have hP : (1 : ℝ) ≤ (1 + 2 ^ (-24 : ℤ)) ^ ps.length := one_le_pow₀ (by linarith)
    generalize hPdef : ((1 : ℝ) + 2 ^ (-24 : ℤ)) ^ ps.length = P at hP
    have hAdef : absOf ((a, b) :: ps) = |x * y| + absOf ps := by rw [← hx, ← hy]; rfl
    have hDdef : dotOf ((a, b) :: ps) = x * y + dotOf ps := by rw [← hx, ← hy]; rfl
    rw [List.length_cons, pow_succ, hPdef, hAdef] at hrange
    generalize hAp : absOf ps = A at hA hrange hAdef
    generalize hu' : (2 : ℝ) ^ (-24 : ℤ) = u at hu hrange hPdef
    generalize hk' : (2 : ℝ) ^ (-126 : ℤ) = κ at hk hrange
    have hxy := abs_nonneg (x * y)
    have hz := abs_nonneg z
    have htri : |x * y + z| ≤ |x * y| + |z| := abs_add_le _ _
    -- The step.
    have hT : |x * y| + |z| ≤ P * (1 + u) * (|z| + (|x * y| + A) + κ) := by
      have h1 : (1 : ℝ) ≤ P * (1 + u) := by nlinarith
      nlinarith
    obtain ⟨s1, r1, hs1, hv1, hb1⟩ := step_real ha hb hacc (by linarith)
    rw [eta_eq, hu', hk'] at hb1
    have hb1' : |r1 - (x * y + z)| ≤ u * |x * y + z| + u * κ := by
      refine le_trans hb1 (max_le ?_ ?_)
      · nlinarith [abs_nonneg (x * y + z)]
      · nlinarith [abs_nonneg (x * y + z)]
    have hr1 : |r1| ≤ |r1 - (x * y + z)| + |x * y + z| := by
      have := abs_add_le (r1 - (x * y + z)) (x * y + z)
      simpa using this
    have hii : |r1| + A + κ ≤ (1 + u) * (|z| + (|x * y| + A) + κ) := by nlinarith
    -- The pairs left.
    have hrange2 : (1 + u) ^ ps.length * (|r1| + absOf ps + κ) ≤ 2 ^ 128 - 2 ^ 104 := by
      rw [hPdef, hAp]
      have := mul_le_mul_of_nonneg_left hii (by linarith : (0 : ℝ) ≤ P)
      nlinarith
    obtain ⟨sum, r, hf, hv, hb2⟩ := fold_bound ps (acc := s1) (z := r1)
      (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hv1 (by rw [hu', hk']; exact hrange2)
    rw [hu', hk', hPdef, hAp] at hb2
    refine ⟨sum, r, by simp [fold_cons, hs1, hf], hv, ?_⟩
    rw [List.length_cons, pow_succ, hAdef, hDdef, hPdef]
    have hsplit : r - (z + (x * y + dotOf ps)) = (r - (r1 + dotOf ps)) + (r1 - (x * y + z)) := by
      ring
    have h1 : |r - (z + (x * y + dotOf ps))| ≤ |r - (r1 + dotOf ps)| + |r1 - (x * y + z)| := by
      rw [hsplit]; exact abs_add_le _ _
    have h2 : (P - 1) * (|r1| + A + κ) ≤ (P - 1) * ((1 + u) * (|z| + (|x * y| + A) + κ)) :=
      mul_le_mul_of_nonneg_left hii (by linarith)
    have h3 : (P - 1) * ((1 + u) * (|z| + (|x * y| + A) + κ)) + u * (|z| + (|x * y| + A) + κ)
        = (P * (1 + u) - 1) * (|z| + (|x * y| + A) + κ) := by ring
    nlinarith

/-- **The dot product as the kernel computes it, against the exact one.** For arrays of
numbers: if `(1 + u)^n * (Σ |xᵢ yᵢ| + 2^-126)` is not beyond the largest single-precision
number, `ref` has a value, which stands for a number within
`((1 + u)^n - 1) * (Σ |xᵢ yᵢ| + 2^-126)` of `Σ xᵢ yᵢ`. Here `u = 2^-24`, and `n` is the
number of pairs. -/
theorem ref_bound (xs ys : List (BitVec 32)) (hx : ∀ w ∈ xs, (val? w).isSome = true)
    (hy : ∀ w ∈ ys, (val? w).isSome = true)
    (hrange : (1 + 2 ^ (-24 : ℤ)) ^ (xs.zip ys).length * (absDot xs ys + 2 ^ (-126 : ℤ)) ≤
      2 ^ 128 - 2 ^ 104) :
    ∃ sum r, ref xs ys = some sum ∧ val? sum = some r ∧
      |r - dot xs ys| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ (xs.zip ys).length - 1) * (absDot xs ys + 2 ^ (-126 : ℤ)) := by
  obtain ⟨sum, r, hf, hv, hb⟩ := fold_bound (xs.zip ys) (acc := 0) (z := 0)
    (fun p hp => ⟨hx _ (List.of_mem_zip hp).1, hy _ (List.of_mem_zip hp).2⟩) val?_zero
    (by simpa [absDot] using hrange)
  exact ⟨sum, r, hf, hv, by simpa [absDot, dot] using hb⟩

/-- `(1 + v)^n - 1` is at most `n v / (1 - n v)`. -/
theorem pow_sub_one_le_gamma (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (h : n * v < 1) :
    (1 + v) ^ n - 1 ≤ n * v / (1 - n * v) := by
  have key : ∀ k : ℕ, (1 + v) ^ k * (1 - k * v) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : (0 : ℝ) ≤ (1 + v) ^ k := by positivity
      have : (1 + v) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * v)
          = (1 + v) ^ k * (1 - k * v) - (1 + v) ^ k * ((k + 1) * v ^ 2) := by
        push_cast; ring
      rw [this]
      have : 0 ≤ (1 + v) ^ k * ((k + 1) * v ^ 2) := by positivity
      linarith
  have hpos : 0 < 1 - n * v := by linarith
  rw [le_div_iff₀ hpos]
  have := key n
  nlinarith

/-- The bound in the form it is usually quoted in: for `n * u < 1` the factor is at most
`n u / (1 - n u)`. -/
theorem ref_bound_gamma (xs ys : List (BitVec 32)) (hx : ∀ w ∈ xs, (val? w).isSome = true)
    (hy : ∀ w ∈ ys, (val? w).isSome = true)
    (hrange : (1 + 2 ^ (-24 : ℤ)) ^ (xs.zip ys).length * (absDot xs ys + 2 ^ (-126 : ℤ)) ≤
      2 ^ 128 - 2 ^ 104)
    (hn : ((xs.zip ys).length : ℝ) * 2 ^ (-24 : ℤ) < 1) :
    ∃ sum r, ref xs ys = some sum ∧ val? sum = some r ∧
      |r - dot xs ys| ≤
        ((xs.zip ys).length * 2 ^ (-24 : ℤ) / (1 - (xs.zip ys).length * 2 ^ (-24 : ℤ))) *
          (absDot xs ys + 2 ^ (-126 : ℤ)) := by
  obtain ⟨sum, r, hf, hv, hb⟩ := ref_bound xs ys hx hy hrange
  refine ⟨sum, r, hf, hv, le_trans hb ?_⟩
  have hA : 0 ≤ absDot xs ys + 2 ^ (-126 : ℤ) :=
    add_nonneg (absOf_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_sub_one_le_gamma _ (by positivity) hn) hA

/-! ## The kernel -/

/-- A store that the memory allows for one value it allows for every value. -/
theorem store_any {g g' : Mem} {a n : Nat} {v : BitVec (8 * n)} (h : g.store a n v = .ok g')
    (w : BitVec (8 * n)) : ∃ g'', g.store a n w = .ok g'' := by
  obtain ⟨hal, r, hr, _, _, hw⟩ := Mem.store_inv h
  simp [Mem.store, hal, Mem.writeBytes, hr, hw]

/-- **The kernel computes the dot product to within the bound.** For a launch with one
thread whose arguments are `x`, `y`, `out` and `n`: if memory holds `n` words at `x` and
at `y` that are all numbers, `(1 + u)^n * (Σ |xᵢ yᵢ| + 2^-126)` is not beyond the largest
single-precision number, and the cell at `out` can be stored to, then the launch ends, the
cell holds bits that stand for a number `r`, global memory is otherwise as it was, and

    |r - Σ xᵢ yᵢ|  ≤  ((1 + u)^n - 1) * (Σ |xᵢ yᵢ| + 2^-126),    u = 2^-24. -/
theorem correct_real {l : Launch} {st : Start} {M : Machine} {oracle : List Nat}
    {x y out : BitVec 64} {n : BitVec 32} {xs ys : List (BitVec 32)}
    (hinit : Machine.init linked l st = some M) (hg : l.grid.count = 1)
    (hb : l.block.count = 1) (hargs : st.args = [arg 8 x, arg 8 y, arg 8 out, arg 4 n])
    (hxs : words? st.global x.toNat n.toNat = some xs)
    (hys : words? st.global y.toNat n.toNat = some ys)
    (hx : ∀ w ∈ xs, (val? w).isSome = true) (hy : ∀ w ∈ ys, (val? w).isSome = true)
    (hrange : (1 + 2 ^ (-24 : ℤ)) ^ n.toNat * (absDot xs ys + 2 ^ (-126 : ℤ)) ≤
      2 ^ 128 - 2 ^ 104)
    (hstore : ∀ v : BitVec 32, ∃ g', st.global.store out.toNat 4 v = .ok g') :
    ∃ s' sum r, Run.Ends semantics linked ⟨M, oracle⟩ s' ∧
      st.global.store out.toNat 4 sum = .ok s'.machine.global ∧
      s'.machine.global.load out.toNat 4 = .ok sum ∧ val? sum = some r ∧
      |r - dot xs ys| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ n.toNat - 1) * (absDot xs ys + 2 ^ (-126 : ℤ)) := by
  have hlen : (xs.zip ys).length = n.toNat := by
    rw [List.length_zip, (load_of_words hxs).1, (load_of_words hys).1, Nat.min_self]
  obtain ⟨sum, r, href, hval, hbound⟩ := ref_bound xs ys hx hy (by rw [hlen]; exact hrange)
  obtain ⟨g', hg'⟩ := hstore sum
  obtain ⟨s', hends, hglob, _, _⟩ :=
    correct l st M oracle x y out n xs ys sum g' hinit hg hb hargs hxs hys href hg'
  rw [hlen] at hbound
  exact ⟨s', sum, r, hends, by rw [hglob]; exact hg',
    by rw [hglob]; exact Mem.load_store_same hg', hval, hbound⟩

end PTX.Kernels.Dot
