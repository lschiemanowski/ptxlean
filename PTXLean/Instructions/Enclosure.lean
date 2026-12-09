module

public import PTXLean.Core

/-!
# An enclosure of the exponential

Some instructions have an exact result that is not a rational number: `ex2` (9.7.3.21) has
`2^a`, and `tanh` (9.7.3.22) has an expression in `e^x`. The model stays computable over
the rationals by computing, in exact integer arithmetic, a narrow interval `[lo, hi]` that
contains the exact value (a computed enclosure); the instruction then allows what the spec
allows for some point of the interval, which is slightly more than the spec where the
interval is not a point, and so on the safe side.

* `exp2 a`, for a rational `a`: an enclosure of `2^a`;
* `exp x`, for a rational `x`: an enclosure of `e^x`.

Both have the same parts: an exact reduction of the argument, a Taylor series of `e^y` for
`0 ≤ y ≤ 1` with a fixed number of terms and a bound for the rest (`expLo`, `expHi`), and
two constants that enclose `ln 2` (`ln2Lo`, `ln2Hi`, on a grid of `2^-112`). Everything else
is computed on a grid: an
integer `m` stands for `m / 2^96` (`prec`, `one`), and every step rounds outward to it, the
lower end down and the upper end up, so that no number has more than about a hundred bits
beside the power of two in front.

**What is proved here, with the standard library only:** that the lower end is not above
the upper end (`exp2_lo_le_hi`, `exp_lo_le_hi`), from the monotonicity of each step
(`expLo_le_expHi`); and that the constants of `ln 2` hold the interval a series for `ln 2`
gives (`ln2_series`), checked by the kernel.
Not proved: the bound on the width below (it is checked on every argument of the tests), and
that the ends grow with the argument (cheap for the series, not across the integer of the
reduction). Neither is needed for `ex2` to be right: it allows what is near any value of
the format between the rounded ends (`Ex2.allowed`), so a wider interval only allows more.

**What is owed: the proof that the interval contains the real value.** It needs the real
numbers and is a later piece of work in the library over the reals (`PTXLean.Reals`), not
here. It is to show, for every rational `a` and `x`:

    (exp2 a).1 ≤ 2^a ≤ (exp2 a).2    and    (exp x).1 ≤ e^x ≤ (exp x).2

(for `exp`, at least for `|x| ≤ 2^64`; see below). Each step below states the claim it
makes, as a comment that such a proof can follow; together they are the proof.

**How narrow.** Over the arguments the tests run (`Tests/Instructions/Ex2Enclosure.lean`,
every one of which also checks this: 1,050 arguments of `exp2` and 111 of `exp`, with
`|x| ≤ 1000`), `hi - lo ≤ 2^-88 · lo`: the upper end is at most
`2^-88` above the lower relative to it. This is not proved here. Why it holds: the argument
of the series is off by at most about three units of the grid (`2^-96`) between the two
ends, which moves `e^y ≤ e` by at most about eight units; each of the thirty terms is
rounded by at most one unit in either direction, and a rounding error in one term is
carried into the next ones scaled down by at least `y / 1 ≤ 1`, then by `y / 2`, ...; and
the rest after thirty terms is below `2^-100`. In all a few hundred units of `2^-96` on a
value between 1 and `e`: below `2^-88` relatively. A unit in the last place of single
precision is `2^-23` relative to the value (at most), so half of it is `2^-24`: the
interval is more than `2^60` times narrower than that, at every argument for which
single-precision `ex2` uses the series (below).

**The range that matters** for single precision. `2^a` is above the largest number of the
format when `a ≥ 128`, and at most half the smallest subnormal number `2^-149` when
`a ≤ -150`: rounded to nearest these are `+Inf` and `+0` without any series, and the
instruction does not call `exp2` there (`Instructions/Ex2.lean`). Between, `2^a` is between
`2^-150` and `2^128`, and the numbers here have at most about `96 + 150` bits.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Enclosure

/-! ## The grid -/

/-- The grid: an integer `m` stands for `m / 2^prec`. -/
def prec : Nat := 96

/-- `1` on the grid. -/
def one : Nat := 2 ^ prec

/-- Division rounded up: the least `q` with `a ≤ q * b`, for `b > 0`. -/
def divUp (a b : Nat) : Nat := (a + b - 1) / b

/-! ## `ln 2`

`ln 2 = 0.693147180559945309417232121458176568075500134360255254120680...`. It is kept on a
finer grid than the rest, `2^-112` (`ln2Prec`), so that `e^x` can take `n · ln 2` off its
argument for an `n` of some thousands and still lose less than a unit of `2^-96`:
`ln2Lo = ⌊ln 2 · 2^112⌋`. The claim: `ln2Lo ≤ ln 2 · 2^112 ≤ ln2Hi`.

Where the constant comes from, so that the claim can be proved: `ln 2 = Σ_{k ≥ 1} 1 / (k · 2^k)`
(the series of `-ln (1 - u)` at `u = 1/2`). On the finer grid `2^-(112 + 16)`, the sum of
the first 130 terms rounded down (`ln2Sum false`) is at most the sum of the first 130 terms,
which is at most `ln 2`; the sum of the first 130 terms rounded up (`ln2Sum true`) is at
least it, and the rest `Σ_{k > 130} 1 / (k · 2^k)` is at most
`1 / 131 · Σ_{k > 130} 2^-k = 1 / (131 · 2^130)`, which the last summand of `ln2SeriesHi`
bounds from above. So `ln2SeriesLo ≤ ln 2 · 2^128 ≤ ln2SeriesHi`, and `ln2_series` says
that this interval lies within `[ln2Lo · 2^16, ln2Hi · 2^16]`. -/

/-- The grid of `ln 2`. -/
def ln2Prec : Nat := 112

def ln2Lo : Nat := 3599025928123676973540407451845618
def ln2Hi : Nat := ln2Lo + 1

/-- The guard bits of the series for `ln 2`, and its number of terms. -/
def ln2Guard : Nat := 16
def ln2Terms : Nat := 130

/-- `Σ_{k=1}^{n} 1 / (k · 2^k)` on the grid `2^-(ln2Prec + ln2Guard)`, each summand rounded
down, or with `up` rounded up. -/
def ln2Sum (up : Bool) : Nat → Nat
  | 0     => 0
  | k + 1 =>
    let num := 2 ^ (ln2Prec + ln2Guard)
    let den := (k + 1) * 2 ^ (k + 1)
    ln2Sum up k + (if up then divUp num den else num / den)

/-- The series for `ln 2` rounded down: at most `ln 2 · 2^(ln2Prec + ln2Guard)`. -/
def ln2SeriesLo : Nat := ln2Sum false ln2Terms

/-- The series for `ln 2` rounded up, with the bound of the rest: at least
`ln 2 · 2^(ln2Prec + ln2Guard)`. -/
def ln2SeriesHi : Nat :=
  ln2Sum true ln2Terms + divUp (2 ^ (ln2Prec + ln2Guard)) ((ln2Terms + 1) * 2 ^ ln2Terms)

/-- The constants hold the interval of the series. -/
theorem ln2_series :
    ln2Lo * 2 ^ ln2Guard ≤ ln2SeriesLo ∧ ln2SeriesHi ≤ ln2Hi * 2 ^ ln2Guard := by
  decide +kernel

/-! ## The series of `e^y`

For `y` on the grid with `0 ≤ y ≤ one` (that is, `0 ≤ y / 2^96 ≤ 1`), write `ỹ = y / 2^96`.
`e^ỹ = Σ_{k ≥ 0} ỹ^k / k!`, every term positive. -/

/-- The number of terms of the series. -/
def terms : Nat := 30

/-- The terms rounded down, summed. `t` is the term of index `k` on the grid, `acc` the sum
of those before it.

The claim: if `t ≤ ỹ^k / k! · 2^96`, then the next term
`⌊t · y / ((k + 1) · 2^96)⌋ ≤ ỹ^(k+1) / (k+1)! · 2^96`. Started at `k = 0` with `t = one`, every
term is at most the exact one, so the result is at most `Σ_{k < terms} ỹ^k / k! · 2^96`, which
is at most `e^ỹ · 2^96`, the left-out terms being positive. -/
def expLoGo (y : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, acc => acc
  | n + 1, k, t, acc => expLoGo y n (k + 1) (t * y / ((k + 1) * one)) (acc + t)

/-- The terms rounded up, summed, and twice the first term left out added.

The claim: if `t ≥ ỹ^k / k! · 2^96`, then `divUp (t · y) ((k + 1) · 2^96) ≥ ỹ^(k+1) / (k+1)! · 2^96`.
Started at `k = 0` with `t = one`, every term is at least the exact one. After `terms` terms
`t ≥ ỹ^N / N! · 2^96` with `N = terms`, and the rest of the series is at most twice that:
`Σ_{k ≥ N} ỹ^k / k! ≤ ỹ^N / N! · Σ_{j ≥ 0} (ỹ / (N + 1))^j ≤ 2 · ỹ^N / N!` for
`ỹ ≤ (N + 1) / 2`, which holds for `ỹ ≤ 1`. So the result is at least `e^ỹ · 2^96`. -/
def expHiGo (y : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,     _, t, acc => acc + 2 * t
  | n + 1, k, t, acc => expHiGo y n (k + 1) (divUp (t * y) ((k + 1) * one)) (acc + t)

/-- At most `e^(y / 2^96) · 2^96`, for `y ≤ one`. -/
def expLo (y : Nat) : Nat := expLoGo y terms 0 one 0

/-- At least `e^(y / 2^96) · 2^96`, for `y ≤ one`. -/
def expHi (y : Nat) : Nat := expHiGo y terms 0 one 0

/-! ## `2^a`

`a = n + f` with `n = ⌊a⌋` an integer and `0 ≤ f < 1`, exactly; `2^a = 2^n · e^(f · ln 2)`.
With `s = f · 2^96`: `⌊s⌋ ≤ f · 2^96 ≤ ⌈s⌉ ≤ 2^96`, so

* `yLo = ⌊⌊s⌋ · ln2Lo / 2^112⌋ ≤ f · ln 2 · 2^96`;
* `yHi = ⌈⌈s⌉ · ln2Hi / 2^112⌉ ≥ f · ln 2 · 2^96`, and `yHi ≤ ln2Hi / 2^16 + 1 < one`,
  because `⌈s⌉ ≤ 2^96`;

and since `e^y` grows with `y`,
`expLo yLo / 2^96 ≤ e^(f · ln 2) = 2^f ≤ expHi yHi / 2^96`. Multiplied by `2^n`, exactly. -/

/-- An enclosure of `2^a`: `(lo, hi)` with `lo ≤ 2^a ≤ hi` (the claim owed; see the header). -/
def exp2 (a : Rat) : Rat × Rat :=
  let n := a.floor
  let s := (a - n) * (one : Rat)
  let yLo := s.floor.toNat * ln2Lo / 2 ^ ln2Prec
  let yHi := divUp (s.ceil.toNat * ln2Hi) (2 ^ ln2Prec)
  ((expLo yLo : Rat) * pow2 (n - prec), (expHi yHi : Rat) * pow2 (n - prec))

/-! ## `e^x`

`x = n · ln 2 + r` with an integer `n` and `r ≥ 0`; `e^x = 2^n · e^r`. The reduction is
done on the grid of `ln 2`: with `s = x · 2^112`,

* `n = ⌊s / ln2Hi⌋` if `x ≥ 0`, so `n ≥ 0` and `n · ln 2 · 2^112 ≤ n · ln2Hi ≤ s`;
  `n = ⌊s / ln2Lo⌋` if `x < 0`, so `n < 0` and `n · ln 2 · 2^112 ≤ n · ln2Lo ≤ s`. Either way
  `r ≥ 0`. (Any integer would do for the claim; this one keeps `r` small.)
* `r · 2^112 = s - n · ln 2 · 2^112`, which lies between `s - n · ln2Hi` and
  `s - n · ln2Lo`; for `n ≥ 0` the first is the smaller, for `n < 0` the second. Call the
  smaller `u`; the larger is `u + |n|`, since `ln2Hi = ln2Lo + 1`. So, on the grid of the
  series, `rLo = ⌊u / 2^16⌋ ≤ r · 2^96 ≤ ⌈(u + |n|) / 2^16⌉ = rHi`, and `u ≥ 0` by the choice
  of `n`.
* `rHi ≤ (ln2Hi + |n|) / 2^16 + 1`, by the choice of `n`: at most `one` for `|n| ≤ 2^110`;
  the claim of the series needs `rHi ≤ one` (the bound of its rest holds up to
  `rHi ≤ 15 · one`). The claim is made for `|x| ≤ 2^64`.

Then `2^n · expLo rLo / 2^96 ≤ e^x ≤ 2^n · expHi rHi / 2^96`. The width grows with `|n|` by
`|n| · 2^-112` relative, which stays below `2^-96` for `|x| ≤ 45000`. -/

/-- An enclosure of `e^x`: `(lo, hi)` with `lo ≤ e^x ≤ hi` (the claim owed, for `|x| ≤ 2^64`;
see the header). -/
def exp (x : Rat) : Rat × Rat :=
  let g : Rat := pow2 ((prec : Int) - ln2Prec)
  let s := x * ((2 ^ ln2Prec : Nat) : Rat)
  let n : Int := (s / ((if 0 ≤ x then ln2Hi else ln2Lo : Nat) : Rat)).floor
  let u := s - (n : Rat) * ((if 0 ≤ n then ln2Hi else ln2Lo : Nat) : Rat)
  let rLo := (u * g).floor.toNat
  let rHi := ((u + (n.natAbs : Rat)) * g).ceil.toNat
  ((expLo rLo : Rat) * pow2 (n - prec), (expHi rHi : Rat) * pow2 (n - prec))

/-! ## The lower end is not above the upper end -/

theorem div_le_divUp (a b : Nat) : a / b ≤ divUp a b := by
  unfold divUp
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h; simp
  · exact Nat.div_le_div_right (by omega)

/-- Each step of the series rounded down is at most that rounded up, from a smaller
argument, a smaller term and a smaller sum. -/
theorem expLoGo_le_expHiGo {y y' : Nat} (hy : y ≤ y') :
    ∀ (n k t t' acc acc' : Nat), t ≤ t' → acc ≤ acc' →
      expLoGo y n k t acc ≤ expHiGo y' n k t' acc'
  | 0, _, _, _, _, _, _, ha => by
    simp only [expLoGo, expHiGo]; omega
  | n + 1, k, t, t', acc, acc', ht, ha => by
    simp only [expLoGo, expHiGo]
    apply expLoGo_le_expHiGo hy n (k + 1)
    · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul ht hy)) (div_le_divUp _ _)
    · omega

theorem expLo_le_expHi {y y' : Nat} (hy : y ≤ y') : expLo y ≤ expHi y' :=
  expLoGo_le_expHiGo hy _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem pow2_nonneg (e : Int) : 0 ≤ pow2 e := by
  unfold pow2
  split
  · exact Rat.natCast_nonneg
  · rw [← Rat.divInt_ofNat]
    exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)

/-- The enclosure from two arguments of the series, one at most the other. -/
theorem scaled_le {y y' : Nat} (hy : y ≤ y') (e : Int) :
    (expLo y : Rat) * pow2 e ≤ (expHi y' : Rat) * pow2 e :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (expLo_le_expHi hy))
    (pow2_nonneg e)

theorem le_add_natCast (u : Rat) (k : Nat) : u ≤ u + (k : Rat) := by
  have h := (Rat.add_le_add_left (c := u)).mpr (Rat.natCast_nonneg (a := k))
  rwa [Rat.add_zero] at h

theorem floor_le_ceil (q : Rat) : q.floor ≤ q.ceil :=
  Rat.intCast_le_intCast.mp (Rat.le_trans (Rat.floor_le q) Rat.le_ceil)

theorem exp2_lo_le_hi (a : Rat) : (exp2 a).1 ≤ (exp2 a).2 := by
  simp only [exp2]
  apply scaled_le
  exact Nat.le_trans (Nat.div_le_div_right
    (Nat.mul_le_mul (Int.toNat_le_toNat (floor_le_ceil _)) (Nat.le_succ _))) (div_le_divUp _ _)

theorem exp_lo_le_hi (x : Rat) : (exp x).1 ≤ (exp x).2 := by
  simp only [exp]
  apply scaled_le
  apply Int.toNat_le_toNat
  apply Rat.intCast_le_intCast.mp
  exact Rat.le_trans (Rat.floor_le _) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (le_add_natCast _ _) (pow2_nonneg _)) Rat.le_ceil)

end Enclosure

end Instructions

end PTX
