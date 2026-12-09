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

/-! ## `tanh x`

Written for `tanh` (9.7.3.22), from the enclosure of `e^x`. `tanh` is odd, so it is
enough to enclose it for `x ≥ 0` (`tanhPos`); for `x < 0` the enclosure of `tanh (-x)` is
negated and its ends swapped (`tanh`). For `x ≥ 0` there are three branches, by the size of
`x`, each with the claim it makes:

1. **`0 ≤ x < 2^-16` (`tanhSmall`): the series.** `tanh x = x - x³/3 + 2x⁵/15 - 17x⁷/315 + ...`.
   The claim: for `0 ≤ x ≤ 2^-16`,

       x - x³/3  ≤  tanh x  ≤  x - x³/3 + 2x⁵/15        (`tanhSeries`)

   (both hold for every `x ≥ 0`; the proof may use the range). The ends are exact rationals,
   nothing is rounded. The exponential is not used here because `e^(2x) - 1` cancels: its
   enclosure is some units of `2^-96` wide, which against `tanh x ≈ x` is no relative
   accuracy at all once `x` is near `2^-96`, and for a subnormal `x` (`2^-149`) none.
   Relative width: `(2x⁵/15) / (x - x³/3) < 2^-66` for `0 < x < 2^-16`.

2. **`2^-16 ≤ x < 32` (`tanhBig`): from `e^(2x)`.** `tanh x = (e^(2x) - 1) / (e^(2x) + 1)`
   (`tanhOfExp`), and `(E - 1) / (E + 1) = 1 - 2 / (E + 1)` grows with `E > -1`. So with
   `(eLo, eHi) = exp (2x)`, the claim of `exp` (`eLo ≤ e^(2x) ≤ eHi`) gives

       tanhOfExp eLo  ≤  tanh x  ≤  tanhOfExp eHi,

   given `eLo ≥ 0`, which holds (`exp_lo_nonneg`). The two
   quotients are exact rationals. Relative width: the enclosure of `e^(2x)` is at most
   `2^-88` wide relative (where the tests check it), and the derivative of `tanhOfExp` turns
   a relative width `w` of `E` into `2 E² w / (E² - 1)` relative of `tanh x`, which is
   largest at the smallest `x`: about `2^-88 / (2x)`, so below `2^-72` from `x = 2^-16` on
   (measured: below `2^-76`).
   (The thresholds are the place where the two branches are about equally narrow.)

3. **`x ≥ 32`: cut off.** `tanh x` grows and is below 1, so for `x ≥ 32`

       tanhOfExp eLo(64)  ≤  tanh 32  ≤  tanh x  ≤  1,

   with `eLo(64)` the lower end of `exp 64`. `1 - tanh 32 = 2 / (e^64 + 1) < 2^-91`, so the
   relative width is below `2^-91`. No power of `e` beyond `e^64` is computed. The upper end
   1 is not a value of `tanh`, which is below 1 for every `x`: an instruction that uses this
   enclosure may (and `tanh.approx` does) leave the point 1 out
   (`Instructions/Tanh.lean`).

**What is owed: the proof that the interval contains the real value**, in the library over
the reals: for every rational `x`,

    (tanh x).1 ≤ Real.tanh x ≤ (tanh x).2,

from the claim of `exp` for `|x| ≤ 32` (`exp` is called at `2|x| ≤ 64` only), the two
inequalities of the series for `0 ≤ x ≤ 2^-16`, that `(E - 1) / (E + 1)` grows for `E > 0`,
that `tanh` grows and is odd, and that `tanh x < 1` (which the instruction also uses, to
leave the point 1 out).

**How narrow, as measured.** The relative width `(hi - lo) / lo` (to the end of the smaller
magnitude) is checked to be at most `2^-66` on every argument of
`Tests/Instructions/TanhEnclosure.lean` (875). `scripts/probes/tanh-width.lean` evaluates
`tanh` itself on 49,276 positive numbers of single precision, 129 in every binade and every
number near the two changes of branch, and found it below `2^-66` in the series branch (the
largest at `0x377fffff`, just below `2^-16`), below `2^-76` in the branch from `e^(2x)` and
below `2^-91` where it is cut off. Not proved here.

**Proved here:** that the lower end is not above the upper end (`tanh_lo_le_hi`). -/

/-- Below this, the series (`tanhSeries`). -/
def tanhSmall : Rat := pow2 (-16)

/-- From this on, the enclosure is cut off at `tanh tanhBig` and 1. -/
def tanhBig : Rat := 32

/-- The series for `0 ≤ x ≤ 2^-16`: `x - x³/3 ≤ tanh x ≤ x - x³/3 + 2x⁵/15`. -/
def tanhSeries (x : Rat) : Rat × Rat :=
  let b := x - x * x * x / 3
  (b, b + 2 * (x * x * x * x * x) / 15)

/-- `(E - 1) / (E + 1)`, which is `tanh x` for `E = e^(2x)` and grows with `E > 0`. -/
def tanhOfExp (e : Rat) : Rat := (e - 1) / (e + 1)

/-- An enclosure of `tanh x` for `x ≥ 0`: `(lo, hi)` with `lo ≤ tanh x ≤ hi`. -/
def tanhPos (x : Rat) : Rat × Rat :=
  if x < tanhSmall then tanhSeries x
  else if x < tanhBig then
    let e := exp (2 * x)
    (tanhOfExp e.1, tanhOfExp e.2)
  else (tanhOfExp (exp (2 * tanhBig)).1, 1)

/-- An enclosure of `tanh x`: `(lo, hi)` with `lo ≤ tanh x ≤ hi` (the claim owed; see
above). `tanh` is odd. -/
def tanh (x : Rat) : Rat × Rat :=
  if x < 0 then
    let e := tanhPos (-x)
    (-e.2, -e.1)
  else tanhPos x

/-! ### The lower end is not above the upper end -/

theorem exp_lo_nonneg (x : Rat) : 0 ≤ (exp x).1 :=
  Rat.mul_nonneg (Rat.natCast_nonneg) (pow2_nonneg _)

theorem tanhOfExp_le {e e' : Rat} (h0 : 0 ≤ e) (h : e ≤ e') : tanhOfExp e ≤ tanhOfExp e' := by
  unfold tanhOfExp
  have hb : 0 < e + 1 := by grind
  have hb' : 0 < e' + 1 := by grind
  rw [Rat.div_def, Rat.div_def]
  have i1 : (e + 1) * (e + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have i2 : (e' + 1) * (e' + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have p1 : 0 < (e + 1)⁻¹ := Rat.inv_pos.mpr hb
  have p2 : 0 < (e' + 1)⁻¹ := Rat.inv_pos.mpr hb'
  have q : (e' + 1)⁻¹ ≤ (e + 1)⁻¹ := by
    have h3 : (e + 1) * ((e' + 1)⁻¹ * (e + 1)⁻¹) ≤ (e' + 1) * ((e' + 1)⁻¹ * (e + 1)⁻¹) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (Rat.mul_pos p2 p1))
    have l : (e + 1) * ((e' + 1)⁻¹ * (e + 1)⁻¹) = (e' + 1)⁻¹ := by
      rw [Rat.mul_comm (e' + 1)⁻¹, ← Rat.mul_assoc, i1, Rat.one_mul]
    have r : (e' + 1) * ((e' + 1)⁻¹ * (e + 1)⁻¹) = (e + 1)⁻¹ := by
      rw [← Rat.mul_assoc, i2, Rat.one_mul]
    rwa [l, r] at h3
  grind

theorem tanhPos_lo_le_hi {x : Rat} (hx : 0 ≤ x) : (tanhPos x).1 ≤ (tanhPos x).2 := by
  unfold tanhPos
  split
  · simp only [tanhSeries]
    have : 0 ≤ x * x * x * x * x :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hx hx) hx) hx) hx
    grind
  · split
    · exact tanhOfExp_le (exp_lo_nonneg _) (exp_lo_le_hi _)
    · simp only [tanhOfExp]
      have := exp_lo_nonneg (2 * tanhBig)
      generalize (exp (2 * tanhBig)).1 = e at this ⊢
      have hb : 0 < e + 1 := by grind
      apply Rat.not_lt.mp
      rw [Rat.lt_div_iff hb]
      grind

theorem tanh_lo_le_hi (x : Rat) : (tanh x).1 ≤ (tanh x).2 := by
  unfold tanh
  split
  · exact Rat.neg_le_neg (tanhPos_lo_le_hi (by grind))
  · exact tanhPos_lo_le_hi (by grind)

/-! ## `log2 a`

Written for `lg2` (9.7.3.20). For a rational `a > 0` an enclosure of `log2 a`, in four exact
or outward steps, each with the claim it makes:

1. **The reduction, exact.** `e = ⌊log2 a⌋` (`ilog2`, exact on the rationals) and
   `m = a / 2^e`, so `1 ≤ m < 2` and `log2 a = e + ln m / ln 2`. With
   `z = (m - 1) / (m + 1) = (a - 2^e) / (a + 2^e)`: `0 ≤ z < 1/3`, and
   `ln m = 2 · atanh z = 2 · Σ_{k ≥ 0} z^(2k+1) / (2k+1)`, every term positive.
2. **`z` on the grid.** `zLo = ⌊z · 2^96⌋ ≤ z · 2^96 ≤ ⌈z · 2^96⌉ = zHi`.
3. **The series of `atanh`, rounded outward** (`atanhLo`, `atanhHi`, the claims at
   `atanhLoGo` and `atanhHiGo`), with 32 terms and a bound for the rest:
   `atanhLo zLo ≤ atanh z · 2^96 ≤ atanhHi zHi`. So `lnLo = 2 · atanhLo zLo ≤ ln m · 2^96`
   and `ln m · 2^96 ≤ 2 · atanhHi zHi = lnHi`.
4. **The division by `ln 2`, rounded outward.** `ln2Lo ≤ ln 2 · 2^112 ≤ ln2Hi` (the claim of
   the constants, above) and `ln m ≥ 0`, so
   `fLo = ⌊lnLo · 2^112 / ln2Hi⌋ ≤ ln m / ln 2 · 2^96 ≤ ⌈lnHi · 2^112 / ln2Lo⌉ = fHi`.

Then `e + fLo / 2^96 ≤ log2 a ≤ e + fHi / 2^96`; `e` is added exactly.

**What is owed: the proof that the interval contains the real value**, in the library over
the reals: for every rational `a > 0`,

    (log2 a).1 ≤ Real.logb 2 a ≤ (log2 a).2,

from the four claims: that `ilog2` is `⌊log2⌋` on the positive rationals, the series of
`atanh` for `0 ≤ z < 1/3` with its rest (step 3), the claim of the constants of `ln 2`, and
`ln m ≥ 0` for `m ≥ 1`. For `a ≤ 0` the function gives `(0, 0)`, which encloses nothing;
`lg2` does not call it there.

**How narrow.** The interval is a width in the units of the grid around `e + ln m / ln 2`,
and does not depend on `e`: the absolute width `hi - lo` is a function of `m` alone. At
`m = 1` (`a` a power of two) it is zero: `z = 0`, every term is 0 rounded either way, and the
enclosure is the integer `e` exactly. Otherwise each of the 32 terms of the upper sum is at
least one unit above the lower one's (a term rounded up is at least 1 once it is positive),
and the ends of `z` differ by one unit: about a hundred units of `2^-96` in `ln m`, divided by
`ln 2`. Measured with a copy of these steps in Python on every `m` of single precision (all
`2^23` fractions; `scripts/probes/lg2-width.py`) and with the definition itself on a sample
of them (`scripts/probes/lg2-width.lean`): the absolute width is at most `111 · 2^-96`, below
`2^-89`, on every positive number of single precision, normal or subnormal, since their
`m` are these. The relative width `(hi - lo) / min(|lo|, |hi|)` is largest where `log2 a` is nearest zero, at the numbers
next to 1 (`|log2 a| ≥ 2^-24`, at `1 - 2^-24`): below `2^-65` there; where `|log2 a| ≥ 1`
(`a ≤ 1/2` or `a ≥ 2`) it is at most the absolute width. The bound `2^-89` on the absolute
width is also checked on every argument of `Tests/Instructions/Lg2Enclosure.lean` (2,085);
neither width is proved here.

**Proved here:** that the lower end is not above the upper end (`log2_lo_le_hi`). -/

/-- The number of terms of the series of `atanh`. -/
def atanhTerms : Nat := 32

/-- The terms of `atanh z` rounded down, summed: `p` is `z^(2k+1)` on the grid, `z2` is `z²`
on the grid rounded down, `acc` the sum of the terms before.

The claim: if `p ≤ z^(2k+1) · 2^96` and `z2 ≤ z² · 2^96`, then the next power
`⌊p · z2 / 2^96⌋ ≤ z^(2k+3) · 2^96`, and the term `⌊p / (2k+1)⌋ ≤ z^(2k+1) / (2k+1) · 2^96`.
Started at `k = 0` with `p = zLo ≤ z · 2^96`, the result is at most the sum of the first 32
terms, which is at most `atanh z · 2^96`, the terms left out being positive. -/
def atanhLoGo (z2 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, acc => acc
  | n + 1, k, p, acc => atanhLoGo z2 n (k + 1) (p * z2 / one) (acc + p / (2 * k + 1))

/-- The terms of `atanh z` rounded up, summed, and the bound of the rest added.

The claim: if `p ≥ z^(2k+1) · 2^96` and `z2 ≥ z² · 2^96`, then `divUp (p · z2) 2^96 ≥
z^(2k+3) · 2^96` and `divUp p (2k+1) ≥ z^(2k+1) / (2k+1) · 2^96`. Started at `k = 0` with
`p = zHi ≥ z · 2^96`, after 32 terms `p ≥ z^65 · 2^96`, and the rest of the series is at most
that: `Σ_{k ≥ 32} z^(2k+1) / (2k+1) ≤ z^65 / 65 · Σ_{j ≥ 0} z^(2j) = z^65 / (65 · (1 - z²)) ≤ z^65`
for `z² ≤ 1/9`. (`z^65 < 3^-65 < 2^-103`: the rest is below a unit of the grid.) So the
result is at least `atanh z · 2^96`. -/
def atanhHiGo (z2 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0,     _, p, acc => acc + p
  | n + 1, k, p, acc =>
    atanhHiGo z2 n (k + 1) (divUp (p * z2) one) (acc + divUp p (2 * k + 1))

/-- At most `atanh (z / 2^96) · 2^96`, for `z / 2^96 < 1/3`. -/
def atanhLo (z : Nat) : Nat := atanhLoGo (z * z / one) atanhTerms 0 z 0

/-- At least `atanh (z / 2^96) · 2^96`, for `z / 2^96` at least the exact argument, which is
below `1/3`. -/
def atanhHi (z : Nat) : Nat := atanhHiGo (divUp (z * z) one) atanhTerms 0 z 0

/-- An enclosure of `log2 a` for `a > 0`: `(lo, hi)` with `lo ≤ log2 a ≤ hi` (the claim owed;
see above). `(0, 0)` for `a ≤ 0`. -/
def log2 (a : Rat) : Rat × Rat :=
  if a ≤ 0 then (0, 0)
  else
    let e := ilog2 a
    let z := (a - pow2 e) / (a + pow2 e) * (one : Rat)
    let lnLo := 2 * atanhLo z.floor.toNat
    let lnHi := 2 * atanhHi z.ceil.toNat
    let fLo := lnLo * 2 ^ ln2Prec / ln2Hi
    let fHi := divUp (lnHi * 2 ^ ln2Prec) ln2Lo
    ((e : Rat) + (fLo : Rat) * pow2 (-(prec : Int)), (e : Rat) + (fHi : Rat) * pow2 (-(prec : Int)))

/-! ### The lower end is not above the upper end -/

theorem atanhLoGo_le_atanhHiGo {z2 z2' : Nat} (hz : z2 ≤ z2') :
    ∀ (n k p p' acc acc' : Nat), p ≤ p' → acc ≤ acc' →
      atanhLoGo z2 n k p acc ≤ atanhHiGo z2' n k p' acc'
  | 0, _, _, _, _, _, _, ha => by
    simp only [atanhLoGo, atanhHiGo]; omega
  | n + 1, k, p, p', acc, acc', hp, ha => by
    simp only [atanhLoGo, atanhHiGo]
    apply atanhLoGo_le_atanhHiGo hz n (k + 1)
    · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul hp hz)) (div_le_divUp _ _)
    · exact Nat.add_le_add ha (Nat.le_trans (Nat.div_le_div_right hp) (div_le_divUp _ _))

theorem atanhLo_le_atanhHi {z z' : Nat} (hz : z ≤ z') : atanhLo z ≤ atanhHi z' :=
  atanhLoGo_le_atanhHiGo
    (Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul hz hz)) (div_le_divUp _ _))
    _ _ _ _ _ _ hz (Nat.le_refl _)

theorem log2_lo_le_hi (a : Rat) : (log2 a).1 ≤ (log2 a).2 := by
  unfold log2
  split
  · exact Rat.le_refl
  · simp only
    apply Rat.add_le_add_left.mpr
    apply Rat.mul_le_mul_of_nonneg_right _ (pow2_nonneg _)
    apply Rat.natCast_le_natCast.mpr
    refine Nat.le_trans ?_ (div_le_divUp _ _)
    apply Nat.div_le_div _ (by simp [ln2Hi]) (by simp [ln2Lo])
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    exact atanhLo_le_atanhHi (Int.toNat_le_toNat (floor_le_ceil _))

/-! ## The trigonometric functions

Written by the unit of `sin` (9.7.3.18) for the trigonometric group: `cos` (9.7.3.19) has only
its instruction left. Nothing above is changed; this section uses the grid (`prec`, `one`)
and `divUp`.

* `sin x`, `cos x`, for a rational `x` in radians: enclosures of `sin x` and `cos x`;
* `sinCycles x`, `cosCycles x`, for a rational `x` in cycles (`1` is a whole turn):
  enclosures of `sin (2πx)` and `cos (2πx)`.

All four have the same parts, in this order, each with the claim it makes:

1. two constants that enclose `π/2` (`halfPiLo`, `halfPiHi`, on a grid of `2^-128`), checked
   by the kernel against Machin's formula (`halfPi_series`);
2. the series of `sin y` and `cos y` for `0 ≤ y ≤ 1` on the grid `2^-96`, every term rounded
   outward, with a bound for the rest (`sinLo`, `sinHi`, `cosLo`, `cosHi`);
3. an enclosure of `sin r` and of `cos r` for `r` in an interval `[rLo, rHi]` of the grid
   within `[-1, 1]` (`sinOn`, `cosOn`): `sin` grows there, and `cos` has its maximum at `0`,
   which is where the care for an extremum is taken;
4. the reduction of the argument: an integer `n` and an interval of the grid that holds
   `r = x - n · π/2` (`reduceRadians`), or `r = (4x - n) · π/2` (`reduceCycles`, where
   `4x - n` is exact);
5. the quadrant: `sin (n · π/2 + r)` is `sin r`, `cos r`, `-sin r` or `-cos r` as `n` is `0`, `1`,
   `2` or `3` modulo 4, and `cos (n · π/2 + r) = sin ((n + 1) · π/2 + r)` (`quadrant`).

**What is proved here, with the standard library only:** that the lower end is not above
the upper end (`sin_lo_le_hi` and the three others), which holds by construction: the
lower end of steps 3 is taken as at most the upper end (where the claim of the step holds,
this changes nothing); and that the constants of `π/2` hold the interval Machin's formula
gives (`halfPi_series`), checked by the kernel.

**What is owed: the proof that the interval contains the real value**, in the library over
the reals (`PTXLean.Reals`). It is to show, for every rational `x`:

    (sinCycles x).1 ≤ sin (2πx) ≤ (sinCycles x).2    (cosCycles x).1 ≤ cos (2πx) ≤ (cosCycles x).2

and, for every rational `x` with `|x| ≤ 2^64`,

    (sin x).1 ≤ sin x ≤ (sin x).2    and    (cos x).1 ≤ cos x ≤ (cos x).2.

Each step below states the claim it makes; together they are the proof.

**How narrow.** The interval is measured in absolute terms, as the bounds of the
instructions are: over the arguments of the tests (`Tests/Instructions/SinEnclosure.lean`,
every one of which checks it) `hi - lo ≤ 2^-88`, against bounds of at least `2^-20.5`. Why:
the reduced argument is off by at most two units of the grid `2^-96` and `|n| · 2^-128`
(`|n| ≤ 200` for `|x| ≤ 100π`; none of that for cycles, whose reduction is exact); a change
of the argument by `d` moves `sin` and `cos` by at most `d`; each of the 28 terms is rounded
by at most a unit, and a rounding error in one term is carried into the next ones scaled
down by `y / (k + 1) ≤ 1`; the rest after 28 terms is at most `2 / 28! < 2^-96`. In all a
few dozen units of `2^-96`; measured, at most 23 on every 4,099th number of single precision
in the ranges of the instructions (`scripts/probes/sin-width.lean`, run by hand). Not proved
here: neither is needed for the instructions to be right, since a wider interval only allows
more. -/

/-! ### `π/2`

`π/2 = 1.5707963267948966192313216916397514420985846996875529104874722961539082...`, kept on the
grid `2^-128` (`piPrec`), finer than the series', so that the reduction of an argument in
radians can take `n · π/2` off for an `n` of some thousands and lose less than a unit of
`2^-96`: `halfPiLo = ⌊π/2 · 2^128⌋`. The claim: `halfPiLo ≤ π/2 · 2^128 ≤ halfPiHi`.

Where the constant comes from, so that the claim can be proved: Machin's formula
`π/4 = 4 · arctan (1/5) - arctan (1/239)`, so `π/2 = 8 · arctan (1/5) - 2 · arctan (1/239)`, and
`arctan (1/m) = Σ_{j ≥ 0} (-1)^j / ((2j + 1) · m^(2j + 1))` for `m ≥ 1`: an alternating series
whose terms fall to zero, so that the sum of its first `J` terms is within the term of index
`J` of the whole. On the grid `2^-(128 + 16)`, `atanSum m false J` is the sum of the first `J`
terms with each positive term rounded down and each negative one rounded up, so it is at
most the exact sum; `atanSum m true J` the other way round, at least it. `atanLo m J`
subtracts the term of index `J` rounded up, `atanHi m J` adds it: so
`atanLo m J ≤ arctan (1/m) · 2^144 ≤ atanHi m J`. With 32 terms for `m = 5` and 10 for
`m = 239` the term left out is below `2^-150`. `halfPi_series` says that
`[8 · atanLo 5 32 - 2 · atanHi 239 10, 8 · atanHi 5 32 - 2 · atanLo 239 10]`, which holds
`π/2 · 2^144`, lies within `[halfPiLo · 2^16, halfPiHi · 2^16]`. -/

/-- The grid of `π/2`. -/
def piPrec : Nat := 128

def halfPiLo : Nat := 534514292032483373929840186580935391650
def halfPiHi : Nat := halfPiLo + 1

/-- The guard bits of Machin's formula. -/
def piGuard : Nat := 16

/-- The first `J` terms of `arctan (1/m)`, `Σ_{j < J} (-1)^j / ((2j + 1) · m^(2j + 1))`, on the
grid `2^-(piPrec + piGuard)`: each term rounded towards the lower end, or with `up` towards
the upper end. -/
def atanSum (m : Nat) (up : Bool) : Nat → Int
  | 0     => 0
  | j + 1 =>
    let num := 2 ^ (piPrec + piGuard)
    let den := (2 * j + 1) * m ^ (2 * j + 1)
    atanSum m up j +
      (if j % 2 == 0 then ((if up then divUp num den else num / den : Nat) : Int)
       else -((if up then num / den else divUp num den : Nat) : Int))

/-- The term of index `J` of `arctan (1/m)`, in magnitude, rounded up: the bound of the rest. -/
def atanRest (m J : Nat) : Nat := divUp (2 ^ (piPrec + piGuard)) ((2 * J + 1) * m ^ (2 * J + 1))

/-- At most `arctan (1/m) · 2^(piPrec + piGuard)`. -/
def atanLo (m J : Nat) : Int := atanSum m false J - atanRest m J

/-- At least `arctan (1/m) · 2^(piPrec + piGuard)`. -/
def atanHi (m J : Nat) : Int := atanSum m true J + atanRest m J

/-- Machin's formula, rounded down: at most `π/2 · 2^(piPrec + piGuard)`. -/
def halfPiSeriesLo : Int := 8 * atanLo 5 32 - 2 * atanHi 239 10

/-- Machin's formula, rounded up: at least `π/2 · 2^(piPrec + piGuard)`. -/
def halfPiSeriesHi : Int := 8 * atanHi 5 32 - 2 * atanLo 239 10

/-- The constants hold the interval of the series. -/
theorem halfPi_series :
    ((halfPiLo * 2 ^ piGuard : Nat) : Int) ≤ halfPiSeriesLo ∧
      halfPiSeriesHi ≤ ((halfPiHi * 2 ^ piGuard : Nat) : Int) := by
  decide +kernel

/-! ### The series of `sin y` and `cos y`

For `y` on the grid with `0 ≤ y ≤ one`, write `ỹ = y / 2^96`. `sin ỹ` is the sum of the terms
`ỹ^k / k!` of odd `k`, those with `k % 4 = 1` added and those with `k % 4 = 3` subtracted;
`cos ỹ` the same of even `k`, `k % 4 = 0` added and `k % 4 = 2` subtracted. The terms are those
of the series of `e^ỹ` (`expLoGo`, `expHiGo`), and so is the bound of the rest: the terms of
index `N` and above, with any signs, are at most `Σ_{k ≥ N} ỹ^k / k! ≤ 2 · ỹ^N / N!` in
magnitude, for `ỹ ≤ (N + 1) / 2`. -/

/-- The number of terms of the series of `sin` and `cos`. -/
def trigTerms : Nat := 28

/-- Sums of terms by their index modulo 4, and the term after the last one summed. -/
structure Sums where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  next : Nat
deriving Repr

/-- Add the term `t` of index `k` to the sum of its class. -/
def Sums.add (a : Sums) (k t : Nat) : Sums :=
  if k % 4 == 0 then { a with s0 := a.s0 + t }
  else if k % 4 == 1 then { a with s1 := a.s1 + t }
  else if k % 4 == 2 then { a with s2 := a.s2 + t }
  else { a with s3 := a.s3 + t }

/-- The terms from index `k` on, `t` the one of index `k`, each next one rounded down, or with
`up` rounded up, summed by their index modulo 4.

The claim, as for `expLoGo` and `expHiGo`: started at `k = 0` with `t = one`, every term rounded
down is at most `ỹ^k / k! · 2^96` and every term rounded up at least it; so each sum rounded
down is at most the exact sum of its class, and each sum rounded up at least it; and the term
after the last, `next`, is at least `ỹ^N / N! · 2^96` (`N = trigTerms`) where rounded up. -/
def trigGo (y : Nat) (up : Bool) : Nat → Nat → Nat → Sums → Sums
  | 0,     _, t, acc => { acc with next := t }
  | n + 1, k, t, acc =>
    trigGo y up n (k + 1) (if up then divUp (t * y) ((k + 1) * one) else t * y / ((k + 1) * one))
      (acc.add k t)

/-- The first `trigTerms` terms of `e^ỹ` rounded down (`up = false`) or up, summed by their
index modulo 4. -/
def trigSums (y : Nat) (up : Bool) : Sums := trigGo y up trigTerms 0 one ⟨0, 0, 0, 0, 0⟩

/-- At most `sin (y / 2^96) · 2^96`, for `0 ≤ y ≤ one`: the added terms rounded down, the
subtracted ones rounded up, and twice the first term left out subtracted. -/
def sinLo (y : Nat) : Int :=
  let d := trigSums y false
  let u := trigSums y true
  (d.s1 : Int) - u.s3 - 2 * u.next

/-- At least `sin (y / 2^96) · 2^96`, for `0 ≤ y ≤ one`. -/
def sinHi (y : Nat) : Int :=
  let d := trigSums y false
  let u := trigSums y true
  (u.s1 : Int) - d.s3 + 2 * u.next

/-- At most `cos (y / 2^96) · 2^96`, for `0 ≤ y ≤ one`. -/
def cosLo (y : Nat) : Int :=
  let d := trigSums y false
  let u := trigSums y true
  (d.s0 : Int) - u.s2 - 2 * u.next

/-- At least `cos (y / 2^96) · 2^96`, for `0 ≤ y ≤ one`. -/
def cosHi (y : Nat) : Int :=
  let d := trigSums y false
  let u := trigSums y true
  (u.s0 : Int) - d.s2 + 2 * u.next

/-! ### On an interval of the reduced argument

`rLo ≤ rHi` are integers of the grid with `|rLo|, |rHi| ≤ one`, and `r` is real with
`rLo ≤ r · 2^96 ≤ rHi`; so `|r| ≤ 1 < π/2`.

* `sin` grows on `[-π/2, π/2]` and is odd: `sin r ≥ sin (rLo / 2^96)`, which is at least
  `sinLo rLo` for `rLo ≥ 0` and at least `-sinHi (-rLo)` for `rLo < 0`; and the same way up from
  `rHi`.
* `cos` is even and falls on `[0, π/2]`: `cos r = cos |r|`, and `|r|` lies between `0` (where
  `rLo ≤ 0 ≤ rHi`; the maximum of `cos` is then in the interval) or else the smaller of `|rLo|`
  and `|rHi|`, and the larger of them. So `cosLo (max |rLo| |rHi|) ≤ cos r · 2^96`, and
  `cos r · 2^96 ≤ cosHi` of the smaller (or of `0`).

The lower end is taken as at most the upper end (`min`); where the claim holds the two are
in that order already, and this changes nothing. -/

/-- An enclosure of `sin r · 2^96`. -/
def sinOn (rLo rHi : Int) : Int × Int :=
  let a := if 0 ≤ rLo then sinLo rLo.toNat else -sinHi (-rLo).toNat
  let b := if 0 ≤ rHi then sinHi rHi.toNat else -sinLo (-rHi).toNat
  (min a b, b)

/-- An enclosure of `cos r · 2^96`. -/
def cosOn (rLo rHi : Int) : Int × Int :=
  let far := max rLo.natAbs rHi.natAbs
  let near := if rLo ≤ 0 ∧ 0 ≤ rHi then 0 else min rLo.natAbs rHi.natAbs
  let a := cosLo far
  let b := cosHi near
  (min a b, b)

/-- The enclosure of the negated value: `[-hi, -lo]`. -/
def negEnc (p : Int × Int) : Int × Int := (-p.2, -p.1)

/-- An enclosure of `sin (n · π/2 + r) · 2^96`, from `sin (r + π/2) = cos r`,
`sin (r + π) = -sin r`, `sin (r + 3π/2) = -cos r` and the period `2π`; `n % 4` is the
remainder in `[0, 4)`. -/
def quadrant (n rLo rHi : Int) : Int × Int :=
  if n % 4 = 0 then sinOn rLo rHi
  else if n % 4 = 1 then cosOn rLo rHi
  else if n % 4 = 2 then negEnc (sinOn rLo rHi)
  else negEnc (cosOn rLo rHi)

/-- An enclosure on the grid as two rationals. -/
def scaled (p : Int × Int) : Rat × Rat :=
  ((p.1 : Rat) * pow2 (-(prec : Int)), (p.2 : Rat) * pow2 (-(prec : Int)))

/-! ### The reduction of the argument

**In radians.** With `s = x · 2^128`, `n = ⌊s / halfPiLo + 1/2⌋`, the integer nearest to
`x / (π/2)` but for the width of the constant, and `r = x - n · π/2`. Then `r · 2^128` lies in
`[uLo, uLo + |n|]`, where `uLo = s - n · halfPiHi` for `n ≥ 0` and `uLo = s - n · halfPiLo` for
`n < 0` (`n · π/2 · 2^128` lies between `n · halfPiLo` and `n · halfPiHi`, and
`halfPiHi = halfPiLo + 1`). On the grid of the series, rounded outward:
`rLo = ⌊uLo / 2^32⌋ ≤ r · 2^96 ≤ ⌈(uLo + |n|) / 2^32⌉ = rHi`. By the choice of `n`,
`|s - n · halfPiLo| ≤ halfPiLo / 2`, so `|r| · 2^128 ≤ halfPiLo / 2 + |n|`, and `|rLo|, |rHi|` are
at most `π/4 · 2^96 + |n| / 2^32 + 1`, which is at most `one` for `|n| ≤ 2^126`: for
`|x| ≤ 2^64` with room to spare. The reduced argument is `|n| / 2^32 + 2` units of the grid
wide, at most: for `|x| ≤ 100π`, where `|n| ≤ 200`, two units and a fraction (`2^-95`).

**In cycles.** `sin (2πx) = sin (n · π/2 + f · π/2)` with `t = 4x`, `n = ⌊t + 1/2⌋` and
`f = t - n`, exactly, `-1/2 ≤ f < 1/2`. Then `r = f · π/2` lies between `f · halfPiLo / 2^128` and
`f · halfPiHi / 2^128` (in that order for `f ≥ 0`, the other for `f < 0`), and, rounded outward
on the grid, `rLo ≤ r · 2^96 ≤ rHi` with `|rLo|, |rHi| ≤ π/4 · 2^96 + 1 < one`, for every rational
`x`. The reduced argument is at most two units of the grid wide, and `π` enters once. At a
multiple of a quarter turn `f = 0`, `r = 0` exactly, and the enclosure is the exact value
`0`, `1` or `-1`. -/

/-- `(n, rLo, rHi)` for `x` in radians: `x = n · π/2 + r` with `rLo ≤ r · 2^96 ≤ rHi`. -/
def reduceRadians (x : Rat) : Int × Int × Int :=
  let s := x * ((2 ^ piPrec : Nat) : Rat)
  let n : Int := (s / (halfPiLo : Rat) + 1 / 2).floor
  let uLo := s - (n : Rat) * ((if 0 ≤ n then halfPiHi else halfPiLo : Nat) : Rat)
  let g : Rat := pow2 ((prec : Int) - piPrec)
  (n, (uLo * g).floor, ((uLo + (n.natAbs : Rat)) * g).ceil)

/-- `(n, rLo, rHi)` for `x` in cycles: `2πx = n · π/2 + r` with `rLo ≤ r · 2^96 ≤ rHi`. -/
def reduceCycles (x : Rat) : Int × Int × Int :=
  let t := 4 * x
  let n : Int := (t + 1 / 2).floor
  let f := t - n
  let g : Rat := pow2 ((prec : Int) - piPrec)
  let lo := f * ((if 0 ≤ f then halfPiLo else halfPiHi : Nat) : Rat)
  let hi := f * ((if 0 ≤ f then halfPiHi else halfPiLo : Nat) : Rat)
  (n, (lo * g).floor, (hi * g).ceil)

/-! ### The four enclosures -/

/-- An enclosure of `sin x`, `x` in radians: `(lo, hi)` with `lo ≤ sin x ≤ hi` (the claim owed,
for `|x| ≤ 2^64`; see the header of the section). -/
def sin (x : Rat) : Rat × Rat :=
  let r := reduceRadians x
  scaled (quadrant r.1 r.2.1 r.2.2)

/-- An enclosure of `cos x`, `x` in radians: `cos x = sin (x + π/2)`, so the quadrant is one
further (the claim owed, for `|x| ≤ 2^64`). -/
def cos (x : Rat) : Rat × Rat :=
  let r := reduceRadians x
  scaled (quadrant (r.1 + 1) r.2.1 r.2.2)

/-- An enclosure of `sin (2πx)`, `x` in cycles (the claim owed, for every rational `x`). -/
def sinCycles (x : Rat) : Rat × Rat :=
  let r := reduceCycles x
  scaled (quadrant r.1 r.2.1 r.2.2)

/-- An enclosure of `cos (2πx)`, `x` in cycles (the claim owed, for every rational `x`). -/
def cosCycles (x : Rat) : Rat × Rat :=
  let r := reduceCycles x
  scaled (quadrant (r.1 + 1) r.2.1 r.2.2)

/-! ### The lower end is not above the upper end -/

theorem sinOn_le (rLo rHi : Int) : (sinOn rLo rHi).1 ≤ (sinOn rLo rHi).2 := by
  simp only [sinOn]; exact Int.min_le_right _ _

theorem cosOn_le (rLo rHi : Int) : (cosOn rLo rHi).1 ≤ (cosOn rLo rHi).2 := by
  simp only [cosOn]; exact Int.min_le_right _ _

theorem negEnc_le {p : Int × Int} (h : p.1 ≤ p.2) : (negEnc p).1 ≤ (negEnc p).2 := by
  simp only [negEnc]; omega

theorem quadrant_le (n rLo rHi : Int) : (quadrant n rLo rHi).1 ≤ (quadrant n rLo rHi).2 := by
  unfold quadrant
  split
  · exact sinOn_le _ _
  · split
    · exact cosOn_le _ _
    · split
      · exact negEnc_le (sinOn_le _ _)
      · exact negEnc_le (cosOn_le _ _)

theorem scaled_le_of {p : Int × Int} (h : p.1 ≤ p.2) : (scaled p).1 ≤ (scaled p).2 :=
  Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) (pow2_nonneg _)

theorem sin_lo_le_hi (x : Rat) : (sin x).1 ≤ (sin x).2 := scaled_le_of (quadrant_le _ _ _)
theorem cos_lo_le_hi (x : Rat) : (cos x).1 ≤ (cos x).2 := scaled_le_of (quadrant_le _ _ _)
theorem sinCycles_lo_le_hi (x : Rat) : (sinCycles x).1 ≤ (sinCycles x).2 :=
  scaled_le_of (quadrant_le _ _ _)
theorem cosCycles_lo_le_hi (x : Rat) : (cosCycles x).1 ≤ (cosCycles x).2 :=
  scaled_le_of (quadrant_le _ _ _)

end Enclosure

end Instructions

end PTX
