import PTXLean.Instructions.Ex2Half

/-!
# The width of the enclosure of `2^x` on the operands of half-precision `ex2`, measured

Run by hand, needs no GPU and is not checked by the gate (`lake env lean --run
scripts/probes/ex2-half-width.lean`). For every one of the 65,536 encodings of binary16 and
of the format of `.bf16` it evaluates the model's own `Ex2Half.bounds` (the definition, not a
copy of it: `Enclosure.exp2` where the model computes the enclosure) and prints the largest
relative width `(hi - lo) / lo` of those where it is not a point, as `⌊log2⌋`, against the
bound of the type, with the operand where it is and the number of operands for which the
enclosure is computed. A NaN or an infinity is not a number and has no enclosure; with
`.ftz` (the `.bf16` types) a subnormal operand is a zero, which has none either.

What it printed on 2026-12-10, in 19 s:

    .f16: 63486 operands are numbers; the largest relative width has ⌊log2⌋ = -91, at 0x28a6
    .bf16: 65024 operands are numbers; the largest relative width has ⌊log2⌋ = -91, at 0xf81

So the enclosure is less than `2^-90` wide relative to its lower end on every operand, where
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

def main : IO Unit := do
  widthOf ".f16" .binary16 false
  widthOf ".bf16" ({ expBits := 8, manBits := 7 } : FloatFormat) true
