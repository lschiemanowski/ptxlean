import PTXLean.Instructions.Enclosure

/-!
# The width of the enclosure of `log2`, measured on the definition

Run by hand, needs no GPU and is not checked by the gate (`lake env lean --run
scripts/probes/lg2-width.lean`). It evaluates the model's own `Enclosure.log2` (the
definition, not a copy of it) on the sample of `scripts/probes/lg2-width.py --sample`, and
prints what that script prints: the largest absolute width `hi - lo` over the numbers
`m = 1 + k · 2^-23` of `[1, 2)` (the absolute width does not depend on the power of two of
`a`), and the largest relative width `(hi - lo) / min(|lo|, |hi|)` for `a = m` and for
`a = m / 2`, where `|log2 a|` is below 1. The Python script runs a copy of the integer steps
on every `k`; that the two print the same here is the check that the copy is the
definition's.

The sample: every `k` that is a multiple of `2^7`, and every `k` within 4,096 of 0 and of
`2^23` (the numbers next to 1 and next to 2): 73,664 fractions.

What it printed on 2026-12-09:

    73664 fractions m = 1 + k * 2^-23
    absolute width: at most 108 units of 2^-96 (floor log2 of the width: -90), first at k = 4839936 (m = 0x3fc9da00)
    relative width for e = 0: floor log2 = -67, at a = 0x3f800001
    relative width for e = -1: floor log2 = -66, at a = 0x3f7fffff

in 30 s; `lg2-width.py --sample` printed the same lines.
-/

open PTX PTX.Instructions

def ks : List Nat :=
  ((List.range (2 ^ 16)).map (· * 2 ^ 7) ++ List.range 4097 ++
    (List.range 4096).map (2 ^ 23 - 4096 + ·)).eraseDups

def main : IO Unit := do
  let xs := (ks.toArray.qsort (· < ·)).toList
  let mut wmax : Rat := -1
  let mut wk := 0
  let mut r0 : Rat := 0
  let mut k0 := 0
  let mut r1 : Rat := 0
  let mut k1 := 0
  for k in xs do
    let m : Rat := ((2 ^ 23 + k : Nat) : Rat) * pow2 (-23)
    let e := Enclosure.log2 m
    let w := e.2 - e.1
    if w > wmax then
      wmax := w
      wk := k
    if w != 0 then
      let r := w / e.1.abs
      if r > r0 then
        r0 := r
        k0 := k
      let h := Enclosure.log2 (m / 2)
      let r' := (h.2 - h.1) / (if h.1.abs < h.2.abs then h.1.abs else h.2.abs)
      if r' > r1 then
        r1 := r'
        k1 := k
  let hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
  IO.println s!"{xs.length} fractions m = 1 + k * 2^-23"
  IO.println s!"absolute width: at most {wmax * pow2 96} units of 2^-96 (floor log2 of the width: {ilog2 wmax}), first at k = {wk} (m = {hex (0x3f800000 + wk)})"
  IO.println s!"relative width for e = 0: floor log2 = {ilog2 r0}, at a = {hex (0x3f800000 + k0)}"
  IO.println s!"relative width for e = -1: floor log2 = {ilog2 r1}, at a = {hex (0x3f000000 + k1)}"
