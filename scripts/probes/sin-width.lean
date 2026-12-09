import PTXLean.Instructions

/-!
# The width of the enclosures of the sine and the cosine, measured

A measurement run by hand, not by the gate (about six minutes, single-threaded, by the
evaluator of Lean; it changes nothing):

    lake env lean scripts/probes/sin-width.lean

It evaluates the model's own enclosures (`Enclosure.sin`, `Enclosure.cos`,
`Enclosure.sinCycles`, `Enclosure.cosCycles` of `PTXLean/Instructions/Enclosure.lean`) on every
4,099th encoding of single precision from the smallest subnormal number up to the end of the
range of the instruction (`100π` in radians, `50` in cycles), of either sign, and prints for
each function and sign how many arguments it took and the largest width `hi - lo`, as a
number of units of `2^-96` rounded up, with the argument where it is. It also prints the
enclosure of `sin (2π · 2^-126)` (cycles), the witness of the review for the width near zero.

Observed on 2026-12-09, in 341 s: `Enclosure.sin`, 276,743 arguments of each sign, at most 22
units of `2^-96` (at `0x3f469b05` and its negative); `Enclosure.cos`, the same arguments, at most
23 (at `±0x43063ed2`); `Enclosure.sinCycles`, 271,290 arguments of each sign, at most 23 (at
`±0x3daa5dc8`); `Enclosure.cosCycles`, the same, at most 23 (at `±0x424179f4`). So at most 23
units, below `2^-91.4`, on every argument taken. `sinCycles (2^-126)` is `[0, 9]` units of
`2^-96`: the reduced angle `2π · 2^-126` is far below a unit of the grid, its lower end is
rounded down to `0`.
-/

open PTX PTX.Instructions

def fmt : FloatFormat := FloatFormat.binary32

/-- From the encoding `lo` to `hi`, every `stride`-th: how many, the largest width in units of
`2^-96` rounded up, and the encoding where it is. -/
def widest (f : Rat → Rat × Rat) (lo hi stride : Nat) : Nat × Int × Nat := Id.run do
  let mut w : Rat := 0
  let mut at_ := lo
  let mut n := 0
  let mut i := lo
  while i ≤ hi do
    match fmt.decodeNat i with
    | .finite x =>
      n := n + 1
      let e := f x
      if e.2 - e.1 > w then
        w := e.2 - e.1
        at_ := i
    | _ => pure ()
    i := i + stride
  return (n, (w * pow2 96).ceil, at_)

def report (name : String) (f : Rat → Rat × Rat) (top : Nat) : IO Unit := do
  for (sign, base) in [("positive", 0), ("negative", 0x80000000)] do
    let (n, units, at_) := widest f (base + 1) (base + top) 4099
    IO.println s!"ok    {name}, {sign} arguments: {n} taken; the largest width is {units} units of 2^-96 (at 0x{String.ofList (Nat.toDigits 16 at_)})"

-- 0x439d1462 is the largest number of single precision below 100π, 0x42480000 is 50.
#eval report "Enclosure.sin" Enclosure.sin 0x439d1462
#eval report "Enclosure.cos" Enclosure.cos 0x439d1462
#eval report "Enclosure.sinCycles" Enclosure.sinCycles 0x42480000
#eval report "Enclosure.cosCycles" Enclosure.cosCycles 0x42480000
#eval do
  let e := Enclosure.sinCycles (pow2 (-126))
  IO.println s!"ok    sinCycles 2^-126 = sin (2π · 2^-126): [{(e.1 * pow2 96)} , {(e.2 * pow2 96)}] in units of 2^-96"
