import PTXLean.Instructions.Ex2Half

/-!
# The width of the enclosure of `2^x` on the operands of half-precision `ex2`, measured

Run by hand, needs no GPU and is not checked by the gate (`lake env lean --run
scripts/probes/ex2-half-width.lean`). For every one of the 65,536 encodings of binary16 and
of the format of `.bf16` it evaluates the model's own `Ex2Half.bounds` (the definition, not a
copy of it: `Enclosure.exp2` where the model computes the enclosure) and prints the largest
relative width `(hi - lo) / lo` of those where it is not a point, as `⌊log2⌋`, against the
bound of the type, with the operand where it is and the number of operands for which the
enclosure is computed; and how many `.f16` operands `Ex2Half.refusedElem` refuses (D36). A NaN or an infinity is not a number and has no enclosure; with
`.ftz` (the `.bf16` types) a subnormal operand is a zero, which has none either.

What it printed on 2026-12-10:

    .f16: 12366 operands refused (D36), 0 of them because the enclosure does not decide the rounding toward zero
    .f16: 63486 operands are numbers; the largest relative width has ⌊log2⌋ = -91, at 0x28a6
    .bf16: 65024 operands are numbers; the largest relative width has ⌊log2⌋ = -91, at 0xf81

So the model refuses the same 12,366 operands as the reference of `scripts/probes/ex2-half.py`
(which counts them on the device's sweep), and the enclosure decides every one. And the
enclosure is less than `2^-90` wide relative to its lower end on every operand, where
the bounds are `2^-9.9` and `2^-7`: it widens the allowed set by less than `2^-80` of the
bound.
-/

open PTX PTX.Instructions

def floorLog2 (q : Rat) : Int := ilog2 q

def widthOf (name : String) (fmt : FloatFormat) (ftz : Bool) : IO Unit := do
  let mut worst : Rat := 0
  let mut at_ : Nat := 0
  let mut n : Nat := 0
  for b in [0:65536] do
    let v := fmt.decodeNat b
    match (if ftz then flush fmt v else v) with
    | .finite x =>
      n := n + 1
      let e := Ex2Half.bounds fmt x
      let w := (e.2 - e.1) / e.1
      if w > worst then
        worst := w
        at_ := b
    | _ => pure ()
  IO.println s!"{name}: {n} operands are numbers; the largest relative width has ⌊log2⌋ = \
    {if worst == 0 then "none (every enclosure a point)" else toString (floorLog2 worst)}, at \
    0x{String.ofList (Nat.toDigits 16 at_)}"

/-- For `.f16`: how many operands `Ex2Half.refusedElem` refuses (D36), and for how many of
those the two ends of the enclosure round toward zero to different numbers. -/
def refusals : IO Unit := do
  let fmt := FloatFormat.binary16
  let s := pow2 (fmt.emin - fmt.manBits)
  let mut n := 0
  let mut undecided := 0
  for b in [0:65536] do
    let v := fmt.decodeNat b
    if Ex2Half.refusedElem fmt false Ex2Half.f16Bound v then
      n := n + 1
      match v with
      | .finite x =>
        let e := Ex2Half.bounds fmt x
        if (e.1 / s).floor != (e.2 / s).floor then undecided := undecided + 1
      | _ => pure ()
  IO.println s!".f16: {n} operands refused (D36), {undecided} of them because the enclosure \
    does not decide the rounding toward zero"

def main : IO Unit := do
  refusals
  widthOf ".f16" .binary16 false
  widthOf ".bf16" ({ expBits := 8, manBits := 7 } : FloatFormat) true
