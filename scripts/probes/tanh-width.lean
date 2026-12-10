import PTXLean.Instructions.Enclosure

/-!
# The width of the enclosure of `tanh`, measured

Run by hand, needs no GPU and is not checked by the gate (`lake env lean --run
scripts/probes/tanh-width.lean`). It evaluates the model's own `Enclosure.tanh` (the
definition, not a copy of it) on positive numbers of single precision, and prints for each
branch of the enclosure the largest relative width `(hi - lo) / lo`, as `⌊log2⌋`, with the
argument where it is; `tanh` is odd, so the negative numbers have the same widths.

The arguments: in every binade of single precision (biased exponent 0 to 254, the subnormal
numbers being the binade of exponent 0), the numbers whose fraction is a multiple of `2^16`
(128 of them) and the largest one; and every number within 4,096 numbers of the format of
`2^-16` and of 32, where the branches change: 49,276 different positive numbers, of the
2^31 - 2^23 - 1 there are.

What it printed on 2026-12-09, in 27 s:

    49276 arguments
    series, x < 2^-16: 18413 arguments; the largest relative width has ⌊log2⌋ = -67, at 0x377fffff
    from e^(2x), 2^-16 ≤ x < 32: 10900 arguments; the largest relative width has ⌊log2⌋ = -77, at 0x37800000
    cut off, x ≥ 32: 19963 arguments; the largest relative width has ⌊log2⌋ = -92, at 0x42000000
-/

open PTX PTX.Instructions

def decodePos (b : Nat) : Rat :=
  let e : Nat := b / 2 ^ 23
  let m : Nat := b % 2 ^ 23
  if e == 0 then (m : Rat) * pow2 (-149) else ((2 ^ 23 + m : Nat) : Rat) * pow2 ((e : Int) - 150)

def branch (x : Rat) : Nat :=
  if x < Enclosure.tanhSmall then 0 else if x < Enclosure.tanhBig then 1 else 2

def main : IO Unit := do
  let mut args : Array Nat := #[]
  for e in [0:255] do
    for j in [0:128] do
      args := args.push (e * 2 ^ 23 + j * 2 ^ 16)
    args := args.push (e * 2 ^ 23 + 2 ^ 23 - 1)
  for c in [0x37800000, 0x42000000] do
    for d in [0:8193] do
      args := args.push (c + d - 4096)
  let xs := args.toList.filter (· != 0) |>.eraseDups
  let mut worst : Array (Rat × Nat) := #[(0, 0), (0, 0), (0, 0)]
  let mut count : Array Nat := #[0, 0, 0]
  for b in xs do
    let x := decodePos b
    let e := Enclosure.tanh x
    let w := (e.2 - e.1) / e.1
    let k := branch x
    count := count.set! k (count[k]! + 1)
    if w > worst[k]!.1 then worst := worst.set! k (w, b)
  IO.println s!"{xs.length} arguments"
  for (name, k) in [("series, x < 2^-16", 0), ("from e^(2x), 2^-16 ≤ x < 32", 1),
      ("cut off, x ≥ 32", 2)] do
    let (w, b) := worst[k]!
    IO.println s!"{name}: {count[k]!} arguments; the largest relative width has ⌊log2⌋ = {ilog2 w}, at 0x{String.ofList (Nat.toDigits 16 b)}"
