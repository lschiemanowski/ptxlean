import PTXLean.Instructions.Enclosure

/-!
# The width of the enclosure of `tanh` on every half-precision operand, measured

Run by hand, needs no GPU and is not checked by the gate (`lake env lean --run
scripts/probes/tanh-half-width.lean`). It evaluates the model's own `Enclosure.tanh` (the
definition, not a copy of it) on every positive number of binary16 (`.f16`, 31,743 of them)
and of the format with 8 exponent bits (`.bf16`, 32,639), decoded by the core's
`FloatFormat.decode`, and prints for each format and each branch of the enclosure the
largest absolute width `hi - lo`, as `⌊log2⌋`, with the operand where it is. `tanh` is odd and
the enclosure of a negative operand is that of its magnitude mirrored, so the negative
numbers have the same widths. The bound of half-precision `tanh` is absolute (`2^-10.987`
for `.f16`, `2^-8` for `.bf16`), so the absolute width is what is compared with it.

What it printed on 2026-12-10, in about 5 s:

    f16: 31743 positive numbers
      series, x < 2^-16: 255 numbers; the largest absolute width has ⌊log2⌋ = -83, at 0xff; the largest width relative to x has ⌊log2⌋ = -67, at 0xff
      from e^(2x), 2^-16 ≤ x < 32: 20224 numbers; the largest absolute width has ⌊log2⌋ = -93, at 0x166a; the largest width relative to x has ⌊log2⌋ = -77, at 0x100
      cut off, x ≥ 32: 11264 numbers; the largest absolute width has ⌊log2⌋ = -92, at 0x5000; the largest width relative to x has ⌊log2⌋ = -97, at 0x5000
    bf16: 32639 positive numbers
      series, x < 2^-16: 14207 numbers; the largest absolute width has ⌊log2⌋ = -83, at 0x377f; the largest width relative to x has ⌊log2⌋ = -67, at 0x377f
      from e^(2x), 2^-16 ≤ x < 32: 2688 numbers; the largest absolute width has ⌊log2⌋ = -93, at 0x3c7e; the largest width relative to x has ⌊log2⌋ = -77, at 0x3780
      cut off, x ≥ 32: 15744 numbers; the largest absolute width has ⌊log2⌋ = -92, at 0x4200; the largest width relative to x has ⌊log2⌋ = -97, at 0x4200
-/

open PTX PTX.Instructions

def branch (x : Rat) : Nat :=
  if x < Enclosure.tanhSmall then 0 else if x < Enclosure.tanhBig then 1 else 2

def hex (b : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 b)

def widths (name : String) (fmt : FloatFormat) : IO Unit := do
  let mut worst : Array (Rat × Nat) := #[(0, 0), (0, 0), (0, 0)]
  let mut rel : Array (Rat × Nat) := #[(0, 0), (0, 0), (0, 0)]
  let mut count : Array Nat := #[0, 0, 0]
  for b in [1:2 ^ 15] do
    match fmt.decode (BitVec.ofNat 16 b) with
    | .finite x =>
      let e := Enclosure.tanh x
      let w := e.2 - e.1
      let k := branch x
      count := count.set! k (count[k]! + 1)
      if w > worst[k]!.1 then worst := worst.set! k (w, b)
      if w / x > rel[k]!.1 then rel := rel.set! k (w / x, b)
    | _ => pure ()
  IO.println s!"{name}: {count[0]! + count[1]! + count[2]!} positive numbers"
  for (bname, k) in [("series, x < 2^-16", 0), ("from e^(2x), 2^-16 ≤ x < 32", 1),
      ("cut off, x ≥ 32", 2)] do
    let (w, b) := worst[k]!
    let (v, c) := rel[k]!
    let lg (q : Rat) := if q == 0 then "(width 0)" else s!"⌊log2⌋ = {ilog2 q}"
    IO.println s!"  {bname}: {count[k]!} numbers; the largest absolute width has {lg w}, at \
      {hex b}; the largest width relative to x has {lg v}, at {hex c}"

def main : IO Unit := do
  widths "f16" FloatFormat.binary16
  widths "bf16" { expBits := 8, manBits := 7 }
