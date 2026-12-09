import PTXLean.Instructions

/-!
# The width of the enclosures of the cosine, measured

A measurement run by hand, not by the gate (a few minutes, single-threaded, by the evaluator
of Lean; it changes nothing):

    lake env lean scripts/probes/cos-width.lean

It evaluates the model's own enclosures of the cosine, `Enclosure.cos` (radians) and
`Enclosure.cosCycles` (cycles) of `PTXLean/Instructions/Enclosure.lean`, on the arguments of
single precision in the ranges of `cos.approx` (9.7.3.19), and prints for each function and
each set of arguments how many arguments it took and the largest width `hi - lo`, as a number
of units of `2^-96` rounded up, with the argument where it is. The sets:

* every 4,093rd encoding from the smallest subnormal number up to the end of the range
  (`100π` in radians, `50` in cycles), of either sign (`scripts/probes/sin-width.lean` takes
  every 4,099th; another stride gives other arguments);
* every encoding within 256 of the number of single precision nearest to each odd multiple
  of `π/2` in `[-100π, 100π]` (each odd multiple of a quarter turn in `[-50, 50]`), the zeros of
  the cosine, where the reduction changes its quadrant and the value is near `0`;
* every encoding within 256 of the nearest to each even multiple of `π/2` (each multiple of a
  half turn), where the value is near `±1`, `0` itself included.

Observed on 2026-12-09, in 240 s: `Enclosure.cos`, 277,149 arguments of each sign every
4,093rd, at most 22 units of `2^-96` (at `±0x3f550dd4`); 102,600 near the odd multiples of `π/2`,
at most 19 (at `0x421d13cb`); 103,626 near the even multiples, at most 18 (at `0x41490f05`).
`Enclosure.cosCycles`, 271,687 of each sign every 4,093rd, at most 23 (at `±0x3def50f4`);
102,600 near the odd multiples of a quarter turn, at most 19 (at `0x4200ff16`); 103,626 near the
multiples of a half turn, at most 18 (at `0x418000f7`). So at most 23 units, below `2^-91.4`,
on every argument taken (760,524 for `cos`, 749,600 for `cosCycles`, a few of them twice).
-/

open PTX PTX.Instructions

def fmt : FloatFormat := FloatFormat.binary32

/-- The width of `f` at the encoding `i`, in units of `2^-96` rounded up, if it is a number. -/
def width (f : Rat → Rat × Rat) (i : Nat) : Option Int :=
  match fmt.decodeNat i with
  | .finite x => let e := f x; some ((e.2 - e.1) * pow2 96).ceil
  | .zero _   => let e := f 0; some ((e.2 - e.1) * pow2 96).ceil
  | _         => none

/-- Over the encodings `is`: how many are numbers, the largest width in units of `2^-96`, and
the encoding where it is. -/
def widest (f : Rat → Rat × Rat) (is : List Nat) : Nat × Int × Nat := Id.run do
  let mut w : Int := -1
  let mut at_ := 0
  let mut n := 0
  for i in is do
    match width f i with
    | some u =>
      n := n + 1
      if u > w then
        w := u
        at_ := i
    | none => pure ()
  return (n, w, at_)

/-- Every `stride`-th encoding from `lo` to `hi`. -/
def strided (lo hi stride : Nat) : List Nat :=
  (List.range ((hi - lo) / stride + 1)).map fun k => lo + k * stride

/-- The encodings within 256 of `b` (a positive one), and of its negative. -/
def near (b : Nat) : List Nat :=
  ((List.range 513).map fun k => b + k - 256) ++ ((List.range 513).map fun k => 0x80000000 + b + k - 256)

/-- The encoding of the number of single precision nearest to the positive rational `q`. -/
def nearest (q : Rat) : Nat :=
  (fmt.encode? (fmt.roundRat .rn q)).getD 0

def hexOf (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def report (name what : String) (f : Rat → Rat × Rat) (is : List Nat) : IO Unit := do
  let (n, units, at_) := widest f is
  IO.println s!"ok    {name}, {what}: {n} taken; the largest width is {units} units of 2^-96 (at {hexOf at_})"

/-- `n · π/2` from the constants of the model (its lower end), for finding the nearest number. -/
def halfPis (n : Nat) : Rat := (n * Enclosure.halfPiLo : Nat) * pow2 (-(Enclosure.piPrec : Int))

-- 0x439d1462 is the largest number of single precision below 100π, 0x42480000 is 50.
#eval report "Enclosure.cos" "every 4,093rd, positive" Enclosure.cos (strided 1 0x439d1462 4093)
#eval report "Enclosure.cos" "every 4,093rd, negative" Enclosure.cos
  (strided 0x80000001 0xc39d1462 4093)
#eval report "Enclosure.cos" "near the odd multiples of π/2, both signs" Enclosure.cos
  (((List.range 100).map fun k => nearest (halfPis (2 * k + 1))).flatMap near)
#eval report "Enclosure.cos" "near the even multiples of π/2, both signs" Enclosure.cos
  (near 256 ++ ((List.range 100).map fun k => nearest (halfPis (2 * k + 2))).flatMap near)
#eval report "Enclosure.cosCycles" "every 4,093rd, positive" Enclosure.cosCycles
  (strided 1 0x42480000 4093)
#eval report "Enclosure.cosCycles" "every 4,093rd, negative" Enclosure.cosCycles
  (strided 0x80000001 0xc2480000 4093)
#eval report "Enclosure.cosCycles" "near the odd multiples of a quarter turn, both signs"
  Enclosure.cosCycles (((List.range 100).map fun k => nearest ((2 * k + 1 : Nat) / 4)).flatMap near)
#eval report "Enclosure.cosCycles" "near the multiples of a half turn, both signs"
  Enclosure.cosCycles (near 256 ++ ((List.range 100).map fun k => nearest ((k + 1 : Nat) / 2)).flatMap near)
