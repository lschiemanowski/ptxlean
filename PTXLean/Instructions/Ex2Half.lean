module

public import PTXLean.Instructions.Ex2
public import PTXLean.Instructions.Half

/-!
# `ex2`, half precision (9.7.4.10)

```
ex2.approx.atype     d, a;      .atype = { .f16, .f16x2 }
ex2.approx.ftz.btype d, a;      .btype = { .bf16, .bf16x2 }
```

"Raise 2 to the power a." For `.f16x2` and `.bf16x2` "each of the half-word operands are
operated in parallel and the results are packed appropriately".

| Form | | How it was checked |
|---|---|---|
| `ex2.approx.f16` | defined, as a set of results (below), but for the operands of D36 | against an RTX 5090, with the module assembled by `ptxas -O0`: every one of the 65,536 operands (`scripts/probes/ex2-half.py`, a loop on the device), each result tested by the probe's own reference in Python (`decimal` at 80 digits, not the model): every result of an operand the model defines is allowed; 19,569 of the results recorded in `Tests/Instructions/Ex2HalfVectors.lean` and checked there by the kernel against the model (which ones: below); the 435 cases of the probe for operands and destinations; random programs (`lake exe instrfuzz`), where the oracle is answered with the device's result |
| `ex2.approx.f16x2` | defined: the same, element by element | the same: every one of the 65,536 values of element 0 beside `-1.5` in element 1, every one of element 1 beside a negative signalling NaN (`0xfc05`) in element 0, and a grid of 24 kinds of element against the same 24 (zeros, the edges of the subnormal and the normal numbers, one, the infinities, NaNs, and the operands at the edges of the result); every element of every result is the result of `ex2.approx.f16` for the same operand, bit for bit (the probe compares them); the 484 results of the grid with no element refused recorded and checked by the kernel |
| `ex2.approx.f16` and `ex2.approx.f16x2` with an element `x` for which `2^x` is below the smallest normal number `2^-14` and `2^x` rounded toward zero to the format is not within `2^-9.9` of `2^x`: 12,366 of the 65,536 values of an element, the greatest `x = -14.171875` (`refused`) | **refused at run time** (`unsupported`, `refusedReason`): the device gives `2^x` rounded toward zero there, which is outside the section's bound (`docs/deviations.md`, D36). The decoder accepts the form; the check is on the operand's bits | the probe: for each of the 12,543 values of an element with `2^x` below `2^-14` the device's result is `2^x` rounded toward zero, in the scalar sweep and in each element of the packed sweeps; 12,366 of them are refused and 177 defined; `scripts/probes/ex2-half-width.lean` counts the same 12,366 with the model's `refusedElem`, all decided by the enclosure |
| `ex2.approx.ftz.bf16`, `ex2.approx.ftz.bf16x2` (PTX 7.8, `sm_90`) | defined: the same, in the format with 8 exponent bits, with `.ftz` | the same, `0xff85` the NaN beside element 1; 35,751 results of `ex2.approx.ftz.bf16` and the 576 of the grid recorded and checked by the kernel |
| sources and destinations: registers of the types the section lists (`.f16` and `.b16` for `.f16`; `.f16x2` and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the four forms: each register type as the source and as the destination, components `.x` and `.y` of a `.v2` and `.z` and `.w` of a `.v4` register of each of those types as the source (without a guard, under one that holds and one that does not) and as the destination without a guard; random programs (the registers of the fuzzer's pool that the type takes, and components of its vector register for the packed types, as the source and as the destination) |
| a guard, with a register as destination, also the source | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the four forms and each register type |
| `ex2.approx.ftz.f16`, `ex2.approx.ftz.f16x2` | invalid: `.ftz` is in the syntax line of `.btype` only | `ptxas` rejects them ("Illegal modifier '.ftz' for instruction 'ex2'") |
| `ex2.approx.bf16`, `ex2.approx.bf16x2` | invalid: the syntax line of `.btype` has `.ftz` | `ptxas` rejects them (".ftz modifier required for instruction 'ex2.bf16'") |
| no `.approx`; `.ftz` twice; a rounding modifier, `.sat`, `.relu`, `.full`; two types; a constant as the source (a hexadecimal, a `0f` and a decimal one; `ptxas` takes none for any of the four types); a register or a component of another type; the bit bucket as destination; a special register as the source | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `ex2h-`; `ex2h-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as the source and as the destination: `ptxas` takes exactly what the section lists) |
| the modifiers in another order than the syntax's (`.approx`, `.ftz`, the type); `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section does not have them, and its operands are registers (`units/9.7.4.10.marks`) |
| `ex2.approx{.ftz}.f32` | not claimed: `ex2` of 9.7.3.21 (`Ex2.lean`), whose verdicts are unchanged (its sweep is ok on this tree) | |

**The result.** "Raise 2 to the power a", "a fast approximation to 2^a" (the superscript is
lost in the text of the spec); "The maximum relative error for `.f16` type is 2^-9.9. The
maximum relative error for `.bf16` type is 2^-7." The spec gives a bound and not a result, so
each element has a set of results (`allowedElem`), and the oracle chooses the bits of the
whole register among those whose every element is allowed (`allows`, `result`), as for
`ex2.approx.f32` (`Instructions/Ex2.lean`), whose way of enclosing `2^x` this file takes:

* **the tables of the section** are part of the definition, exactly: `-Inf` gives `+0`, a
  zero of either sign gives `+1`, `+Inf` gives `+Inf`, a NaN gives a NaN (which NaN is the
  oracle's); with `.ftz` a subnormal operand of either sign is a zero and gives `+1`, the
  rows "`-subnormal`" and "`+subnormal`" of the table of `.ftz.bf16`;
* **for a number `x`**, a result `r` within the relative bound `E` of the type of some point
  `y` of the enclosure of `2^x`: `|r - y| ≤ E · y`, literally (`allowedElem`). `+Inf`
  counts as the power of two above the largest number (see "The edges"); no zero is within
  a relative bound below 1, so `+0` is a result only by flushing, with `.ftz`.
* `2^-9.9` is not rational. It is replaced by the least `m · 2^-52` above it,
  `4713709537602 · 2^-52` (`f16Bound`), which is above it by `8.5 · 10^-14` of it; `2^-7`
  is exact (`bf16Bound`). So the model allows slightly more than the text, on the safe side.

**How the model knows `2^x`** without the real numbers: as `Ex2.lean` does, by an enclosure
`lo ≤ 2^x ≤ hi` computed in integer arithmetic (`Enclosure.exp2`, `Instructions/Enclosure.lean`,
unchanged); a result is allowed if it is within the bound of some point of `[lo, hi]`, and
that is `lo · (1 - E) ≤ r ≤ hi · (1 + E)`. So the set holds what is within the bound of a
point of the enclosure, also where that is not within the bound of `2^x` itself: an outer
set of the section's, by at most the width of the enclosure. For example `.bf16` `0x0080`,
`x = 2^-126`: the lower end of the enclosure is exactly 1, while `2^x > 1`, and `0x3f7e`
(`127/128 = 1 · (1 - 2^-7)`) is admitted, though it is below `2^x · (1 - 2^-7)`. The proof
owed over the reals can show no more than this bound through the enclosure. On every operand of both formats the
enclosure is less than `2^-90` wide relative to `lo` (`scripts/probes/ex2-half-width.lean`,
run by hand), against bounds of `2^-9.9` and `2^-7`. That the enclosure holds `2^x` is the
proof owed to the library over the reals (`Instructions/Enclosure.lean`). From `x = 17` on
for `.f16` (129 for `.bf16`) and from `x = -26` down (-135), `bounds` takes the power of two
there for `2^x` without computing the enclosure: every value beyond it gives the same
verdict: `+Inf` alone above; below, nothing for `.f16`, whose operands there are refused
(D36), and `+0` alone for `.bf16`.

**The edges**, and what the text determines there:

* **Overflow.** `+Inf` counts as the power of two above the largest number (`beyond`: `2^16`
  for `.f16`, `2^128` for `.bf16`), as in `withinRel` (`Instructions/Floats.lean`): it is
  allowed where that power of two is within the bound of `2^x` or below it, and it is the
  only result where `2^x` is so far above the largest number that no number is within the
  bound. For `.f16`: at `x = 16`, `2^x = 2^16`, and `+Inf`, 65504 and 65472
  are allowed; from the next number of the format, `16.015625`, on, only `+Inf`; at
  `15.9921875`, the largest number below 16, `2^x = 65181.7` and no `+Inf` and not 65504
  (65120 to 65216 are). For `.bf16`: at `x = 128` `+Inf`, the largest
  number and the one below it; from 129 on only `+Inf`; at 127.5 no `+Inf`. The device gives
  `+Inf` from `x = 16` (`.f16`) and from `x = 128` (`.bf16`) on, and a number below.
* **Results below the smallest normal number** (`.f16`, `x < -14`). The notes speak of
  subnormal *inputs* only ("For the .f16 type, subnormal inputs are supported"). The numbers
  there are `2^-24` apart, which relative to `2^x` is more than `2^-9.9` as soon as `2^x` is
  below about `2^-14.1`: for 12,264 of the 12,543 values of an element with `2^x` below
  `2^-14` no number of the format is within the bound (neither neighbour of `2^x`: counted
  by `scripts/probes/ex2-half.py`), every `x` from -25 down among them, as `+0` is never within a relative bound
  below 1. The
  model takes the bound literally there too, and the device does not keep it: it gives
  `2^x` rounded toward zero to the format, for each of the 12,543 values of an element with
  `2^x` below `2^-14` (so `+0` from `x = -24.015625` down; at `x = -25` `+0`, relative error
  1). Where that rounding is within the bound the operand is defined (177 values: every
  integer `x` from -24 to -15, where `2^x` is a number, 96 between -15 and -14, and 71
  others below -15); where
  it is not, the operand is refused at run time (12,366 values, `refused`, D36). The
  enclosure decides the rounding for every operand (`refusedElem` refuses where it would
  not, and that never happens: `scripts/probes/ex2-half-width.lean`).
* **`.ftz`** "flushes subnormal inputs and results to sign-preserving zero". Inputs: a
  subnormal operand is a zero of its sign and gives `+1` exactly (the table). Results: as
  `Ex2.lean` does, the set of allowed results is flushed: a result below the smallest normal
  number is none, and `+0` is allowed where some value within the bound of `2^x` is below the
  smallest normal number, `2^x (1 - 2^-7) < 2^-126` (`.bf16`), that is
  `x < -126 - log2 (1 - 2^-7) = -125.9887`. On the numbers of the format: at `x = -126`
  `+0`, `2^-126` and the number above it are allowed; at -125.5, the next number, no `+0`;
  at -127 only `+0`. The device is within this set on all 65,536 operands: it gives a
  number at `x = -126`, and `+0` at -126.5, the greatest operand for which it does. The
  result has the sign of `2^x`: `-0` is never allowed.
* **The sign.** `2^x` is positive, and no negative result and no `-0` is allowed.
* Subnormal operands of `.f16` are numbers: `2^x` is next to 1, and the results from
  `1 - 2^-10` to `1 + 2^-10` are within the bound.

**A NaN.** On the RTX 5090, with `ptxas -O0` (and with `-O3`, whose results are the same bit
for bit), a NaN element gives `0x7fff`,
in both formats and in each element, whatever the other element is, for every NaN operand of
the sweeps and the cases (quiet and signalling, either sign, any payload; counted by the
probe). The model leaves the NaN to the oracle.

**A packed type** has two elements, element 0 in the low 16 bits (`a[0:15]` in the spec),
and each element is allowed by itself (`allows`). On the device every element of every
result of the packed sweeps is the result of the scalar form for the same operand, bit for
bit (262,144 elements of each packed form, and 1,152 of its grid): the elements do not
depend on each other.

**What an RTX 5090 does.** Every result of an operand the model defines is allowed: the
largest relative error of such a result of `ex2.approx.f16` is `2^-9.905` (at `0xcbc5`, where
`2^x` is a subnormal number and the device's result `2^x` rounded toward zero), against
`2^-9.9`; of `ex2.approx.ftz.bf16` it is `2^-7.019` (at `0x3c37`), against `2^-7`. Rounding
toward zero is established for the elements with `2^x` below `2^-14`, exhaustively (above).
Elsewhere it was not checked as such: where `RN(2^x)` is a normal number the result is
`RN(2^x)` or the number below it (19,670 and 18,985 values of `.f16`, 30,549 and 3,496 of
`.bf16`), which need not be the rounding toward zero (`0x8001` gives `0x3c00`, which is
above `2^x`). The model does not have the device's function: another device may have
another.

**What is checked by the kernel, and what by the reference only.** A result for which the
model computes the enclosure costs the kernel about 15 ms, so not all are recorded
(`scripts/probes/ex2-half-vectors.py` says which): of each scalar form every operand for
which the model computes no enclosure, every one at the edges of the result (`.f16`:
`15 ≤ x < 17`, `-27 ≤ x < -13`; `.bf16`: `127 ≤ x < 129`, `-136 ≤ x < -124`) and an eighth of
the others; the grids of the packed forms; the cases; never an operand the model refuses.
The other results of the sweeps are checked by the probe's reference, which follows the
reading above and is not the model.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does: the module for the GPU logs the result of every `ex2` that runs, both elements
in one entry, and a result the model does not allow stops the comparison
(`Harness/InstrFuzz.lean`). So random programs show that each result the device computed
there is one the model allows, and that the registers and the memory agree at the end. For
`.f16` and `.f16x2` the generator takes the absolute value of the source first (an `abs`), so
that no operand of D36 comes up; the probe has those.

**Versions and targets.** "Introduced in PTX ISA version 7.0. `ex2.approx.ftz.{bf16/bf16x2}`
introduced in PTX ISA version 7.8"; "Requires `sm_75` or higher.
`ex2.approx.ftz.{bf16/bf16x2}` requires `sm_90` or higher". The `.f16` forms name the
feature `ptxas` calls "ex2.f16/f16x2" (`f16Feature`, PTX 7.0, `sm_75`), the `.bf16` forms one
each (`bf16Feature`, `bf16x2Feature`, PTX 7.8, `sm_90`); `ptxas` agrees on its grid of 18
versions and 9 targets (`scripts/probes/gating.py`, the cases `ex2-f16`, `ex2-f16x2`,
`ex2-bf16`, `ex2-bf16x2`); targets below `sm_75` are from the spec only.

**The other instructions with this opcode.** `ex2` of 9.7.3.21 claims every `ex2` that
names `.f32` or no half-precision type (`Ex2.claims`); this file claims the others
(`claims`), which name a half-precision type and not `.f32`.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1); the probe
run by hand with `-O3` assembles every kernel with `ptxas -O3` and with `-O0` and finds every
result of its sweeps and cases the same, bit for bit.

What the half-precision instructions share is in `Instructions/Half.lean`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Ex2Half

/-- `ex2.approx.t dst, a`, with `.ftz` exactly where `t` is `.bf16` or `.bf16x2`. -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The instruction is half-precision `ex2`: an `ex2` that `ex2` of 9.7.3.21 does not claim
(`Ex2.claims`: it names `.f32`, or no half-precision type). So it names a half-precision
type and not `.f32`. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "ex2" && !Ex2.claims i

/-- The modifiers of the section that are not a type. -/
def flags : List String := ["approx", "ftz"]

/-- The syntax `ex2.approx{.ftz}.type`, as groups of modifiers before the type. -/
def groups : List (List String) := [["approx"], ["ftz"]]

/-- The operands of the form can be read and written with its type, which is one of the
four. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

`.ftz` is in the syntax line of `.bf16` and `.bf16x2` and not in that of `.f16` and
`.f16x2`: required with the first two, and not PTX with the others. The operands are
registers of the types this section lists, which are those of half-precision `abs`
(`Half.operandTypesAbs`: for `.f16x2` an `.f16x2` register too), or components of vector
registers of those types. A component as destination is defined without a guard; under a
guard it is not: where the guard does not hold the device writes the first component into
the others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "ex2: a modifier twice"
  else if !has "approx" then invalid "ex2: the modifier .approx is required"
  else if !Half.inOrder groups i.mods then
    invalid "ex2: the modifiers are not in the order of the syntax: .approx, .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "ex2: not a type"
      | some t =>
        if !Half.types.contains t then invalid "ex2: a type the instruction does not have"
        else if Half.brain t && !has "ftz" then
          invalid "ex2: .bf16 and .bf16x2 require .ftz"
        else if !Half.brain t && has "ftz" then
          invalid "ex2: .ftz does not go with .f16 and .f16x2"
        else if !Half.registersFitIn Half.operandTypesAbs t dst [a] then
          invalid "ex2: an operand does not fit the type"
        else
          match Half.componentRefusal "ex2" i.guarded false dst with
          | some why => unsupported why
          | none     => .ok ⟨t, dst, a⟩
    | _, _ => invalid "ex2: one type, a destination and a source, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `ex2.approx.f16` and `ex2.approx.f16x2` (PTX 7.0, `sm_75`), as `ptxas`
calls it. -/
def f16Feature : Feature := ⟨"ex2.f16/f16x2"⟩

/-- The feature of `ex2.approx.ftz.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"ex2.bf16"⟩

/-- The feature of `ex2.approx.ftz.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"ex2.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
"Introduced in PTX ISA version 7.0. `ex2.approx.ftz.{bf16/bf16x2}` introduced in PTX ISA
version 7.8"; "Requires `sm_75` or higher. `ex2.approx.ftz.{bf16/bf16x2}` requires `sm_90` or
higher". -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [f16Feature])

/-! ## The value of an element -/

/-- "The maximum relative error for `.f16` type is `2^-9.9`", which is not rational: the
least `m · 2^-52` above it, `4713709537602 · 2^-52`, which is above it by `8.5 · 10^-14` of
it. -/
def f16Bound : Rat := 4713709537602 * pow2 (-52)

/-- "The maximum relative error for `.bf16` type is `2^-7`." -/
def bf16Bound : Rat := pow2 (-7)

/-- The bound of the type. -/
def bound (t : DataType) : Rat := if Half.brain t then bf16Bound else f16Bound

/-- Two rationals `lo ≤ 2^x ≤ hi` (`Enclosure.exp2`), where the bound decides something. From
`x = top + 1` on (17 for `.f16`, 129 for `.bf16`) and from `x = bottom - 1` down (-26 and
-135) the power of two there stands for `2^x`: every value beyond it gives the same verdict
(`allowedElem`: above, only `+Inf`; below, only `+0` and the smallest subnormal number), and
the enclosure is not computed. -/
def bounds (fmt : FloatFormat) (x : Rat) : Rat × Rat :=
  if ((Ex2.top fmt + 1 : Int) : Rat) ≤ x then (pow2 (Ex2.top fmt + 1), pow2 (Ex2.top fmt + 1))
  else if x ≤ ((Ex2.bottom fmt - 1 : Int) : Rat) then
    (pow2 (Ex2.bottom fmt - 1), pow2 (Ex2.bottom fmt - 1))
  else Enclosure.exp2 x

/-- The results the section allows for one element `a`, in the format `fmt`, with the bound
`e` and `.ftz` if `ftz`: the table of the section for the special operands, `+0` for `-Inf`,
`+1` for a zero, `+Inf` for `+Inf`, a NaN for a NaN; for a number `x`, a result `r` with
`|r - y| ≤ e · y` for some point `y` of the enclosure of `2^x` (`bounds`), that is
`lo · (1 - e) ≤ r ≤ hi · (1 + e)`: the relative bound, literally. `+Inf` counts as the power
of two above the largest number (`beyond`), as in `withinRel`, and is allowed where that is
within the bound of `2^x` or below it. With `ftz` the operand is flushed, and the set is
flushed: no result below the smallest normal number, and `+0` where some value within the
bound is below it. Without `.ftz` no zero is within a relative bound below 1. -/
def allowedElem (fmt : FloatFormat) (ftz : Bool) (e : Rat) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan       => r.isNaN
  | .inf true  => r == .zero false
  | .inf false => r == .inf false
  | .zero _    => r == .finite 1
  | .finite x  =>
    let b := bounds fmt x
    let m := pow2 fmt.emin
    let lo := b.1 * (1 - e)
    let hi := b.2 * (1 + e)
    match r with
    | .finite v => decide (0 < v) && decide (lo ≤ v) && decide (v ≤ hi) && !(ftz && v < m)
    | .zero neg => !neg && ftz && decide (lo < m)
    | .inf neg  => !neg && decide (beyond fmt ≤ hi)
    | .nan      => false

/-- An element the model does not define (`docs/deviations.md`, D36): without `.ftz` (so
for `.f16` and `.f16x2`), a number `x` for which `2^x` is below the smallest normal number and
`2^x` rounded toward zero to the format, which the device gives there, is not within the
bound of `2^x`; or for which the enclosure does not decide that rounding (its two ends round
toward zero to different numbers). Where that rounding is within the bound the element is
defined, with the set of `allowedElem`. -/
def refusedElem (fmt : FloatFormat) (ftz : Bool) (e : Rat) (a : FVal) : Bool :=
  match ftz, a with
  | false, .finite x =>
    let b := bounds fmt x
    let s := pow2 (fmt.emin - fmt.manBits)
    let k := (b.1 / s).floor
    decide (b.2 < pow2 fmt.emin) &&
      (decide (k ≠ (b.2 / s).floor) || decide ((k : Rat) * s < b.1 * (1 - e)))
  | _, _ => false

/-- The bits `b` are a result the model allows for the operand `a`: each element of `b` is
allowed for the same element of `a` (element 0 in the low 16 bits). The four types have no
padding between elements. -/
def allows (f : Form) (a b : BitVec f.t.width) : Bool :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).all fun i =>
      allowedElem fmt (Half.brain f.t) (bound f.t) (fmt.decode (f.t.lane a i))
        (fmt.decode (f.t.lane b i))
  | none => false

/-- Some element of the operand is one the model does not define (`refusedElem`, D36). -/
def refused (f : Form) (a : BitVec f.t.width) : Bool :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).any fun i =>
      refusedElem fmt (Half.brain f.t) (bound f.t) (fmt.decode (f.t.lane a i))
  | none => false

/-- Why an operand of `refused` is refused, naming the form that was decoded. -/
def refusedReason (t : DataType) : String :=
  s!"ex2.approx.{if t == .f16x2 then "f16x2" else "f16"}: 2^a of an element is below the " ++
  "smallest normal number, and the device's result there, 2^a rounded toward zero, is not " ++
  "within the relative bound (docs/deviations.md, D36)"

/-- Write the result for the bits of the operand: bits the oracle chooses among those
allowed, one answer for the instruction. -/
def result (f : Form) (a : BitVec f.t.width) : Prog Eff Unit :=
  (Sem.choose (.bits f.t.width) fun bits => allows f a bits = true).bind fun bits =>
    Sem.write f.t f.dst bits

/-- The program: the source is read, and the result written; an operand of `refused` has no
meaning in the model (D36). -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a =>
    if refused f a then Sem.unsupported (refusedReason f.t)
    else (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

Where the operand is not refused (D36) the instruction always asks the oracle, also where
one result is allowed: the destination is set to the answer, if `allows` allows it, and an
answer that is not allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What half-precision `ex2` does.** The oracle is asked for the bits; if its answer is
allowed for the operand, the program has one behaviour: the destination is set to the
answer, the answer is used up, and control goes on. -/
theorem behaves_exec {s s' : Exec} (f : Form) {x bits : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hr : refused f x = false)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s')) (hok : allows f x bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  unfold result
  rw [Prog.bind_assoc, Interp.behaves_choose_bind hask hok]
  rw [(hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operand is no behaviour of
half-precision `ex2`. -/
theorem not_behaves_exec {s s' : Exec} (f : Form) {x bits : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hr : refused f x = false)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s')) (hok : allows f x bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  unfold result
  rw [Prog.bind_assoc]
  exact Interp.not_behaves_choose_bind hask (by simp [hok]) _ out

/-- **An operand of `refused` has no meaning in the model** (D36): the program stops as
unsupported, with `refusedReason` of its type, and changes nothing. -/
theorem behaves_exec_refused {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hr : refused f x = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported (refusedReason f.t))) := by
  unfold exec
  rw [ha.behaves_bind]
  simp only [hr, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Laws

end Ex2Half

end Instructions

end PTX
