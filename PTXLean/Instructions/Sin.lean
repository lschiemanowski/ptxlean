module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Enclosure

/-!
# `sin` (9.7.3.18)

```
sin.approx{.2pi}{.ftz}.f32  d, a;
```

| Form | | How it was checked |
|---|---|---|
| `sin.approx.f32`, `sin.approx.ftz.f32`, as a set of results | defined | against an RTX 5090: both forms on the same 1,598 operands (`scripts/probes/sin.py`), every result of the device in the set, recorded as such in `Tests/Instructions/SinVectors.lean` (3,228 rows) and checked there by the kernel; all 2^32 operands, by hand (`scripts/probes/sin-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| `sin.approx.2pi.ftz.f32` (cycles), as a set of results | defined, **from the spec only** | `.2pi` is from PTX 9.5, and the `ptxas` of CUDA 13.2 goes to `.version 9.2` and does not parse it ("Parsing error near 'pi'"; `scripts/probes/sin.py` checks for that diagnostic, with the same kernel assembling with `sin.approx.ftz.f32`, so that the assembler does not know the qualifier at all rather than gate it by the version; any other rejection fails the probe; `sin-2pi` in `scripts/probes/instructions.sh`); examples of its results in `Tests/Instructions/Sin.lean`, and its enclosure against `mpmath` |
| `sin.approx.2pi.f32` | invalid: "The `.ftz` qualifier is required when `.2pi` is specified" | the text only; `ptxas` cannot tell |
| sources: registers of `.f32` and `.b32`, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for both forms that run; random programs, for registers, components and `0f` and `0d` constants (a decimal constant only in the probe) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN result too; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both forms that run |
| no `.approx`; `.ftz` or `.2pi` twice; a rounding modifier, `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; `.f64`, a half-precision or another type; two types | invalid | `ptxas` rejects each (`.2pi` with these: from the text) |
| the modifiers in another order than the syntax's, `.approx`, `.2pi`, `.ftz`, the type | invalid (`STRICTER` where `ptxas` accepts) | `ptxas` accepts every order of `.approx`, `.ftz` and the type tried (`units/9.7.3.18.marks`) and parses no `.2pi` |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not |
| a special register as the source; the bit bucket as destination | invalid | `ptxas` rejects them ("Special register argument not allowed", "Result discard mode is not allowed"), the second narrower than the text, and the model follows it |

**The result.** "Find the sine of the angle a. By default, a is assumed to be in radians.
When the `.2pi` qualifier is specified, the input operand a is interpreted in cycles", "1.0
represents one complete turn": the exact value is `sin a`, with `.2pi` `sin (2πa)`. "The
maximum absolute error over input range" is `2^-20.5` on `[-2π, 2π]` and `2^-14.7` on
`[-100π, 100π]` in radians, `2^-20` on `[-1, 1]` and `2^-14.2` on `[-50, 50]` in cycles. The spec
gives a bound and not a result, so the instruction has a set of results, `allowed`, and the
oracle chooses one of them (`writeAmong`), as for `ex2`:

* **the table of the section** for the special operands is part of the definition, exactly:
  `-Inf` and `+Inf` give a NaN, `-0.0` gives `-0.0`, `+0.0` gives `+0.0`, a NaN gives a NaN (which
  NaN is the oracle's);
* **for a number `x` in a range**, a result whose value is within the bound `E` of the range
  of `sin x` (of `sin (2πx)`), the smaller range taking its smaller bound: a number, or a zero
  of either sign where `0` is within it; no infinity and no NaN. The bound is absolute, so
  there is no rule about the sign of the result: near a zero of `sin` numbers of the other
  sign than the exact value are allowed, and so are both zeros (the rule of the group about
  the sign is for relative bounds);
* **for a number beyond `[-100π, 100π]`** (beyond `[-50, 50]` in cycles), where "only best
  effort is provided. There are no defined error guarantees": any encoding of the type,
  chosen by the oracle, a NaN or an infinity among them; but with `.ftz` none that is
  subnormal, since "flushes subnormal inputs and results to sign-preserving zero" holds for
  every operand (a zero of either sign is allowed there). This is not undefined behaviour and
  not a refusal: the instruction has a result, of which nothing is known but that.

**How the model knows `sin x`** without the real numbers: the exact value is not rational
(but at `x = 0`, and in cycles at a multiple of a quarter turn). The model computes, in
integer arithmetic, an enclosure `lo ≤ sin x ≤ hi` (`Enclosure.sin`, `Enclosure.sinCycles`,
`Instructions/Enclosure.lean`), at most `2^-88` wide on every argument the tests run
(`Tests/Instructions/SinEnclosure.lean` checks it on each); and at most 23 units of `2^-96`
(below `2^-91.4`) on every 4,099th encoding of single precision in the ranges, of either sign,
about 271,000 to 277,000 for each of the four enclosures, as `scripts/probes/sin-width.lean`
measures by evaluating the model (run by hand, about six minutes). It allows a result in
`[lo - E', hi + E']`, where `E'` is the implemented tolerance: the section's bound `E` where that
is rational (`2^-20`), and otherwise the rational above it (`errRadiansNear`, `errRadiansFar`,
`errCyclesFar`; "The bounds" below). So it allows every result the text allows, and more by
two excesses, kept apart here, both on the safe side and both the price of a computed model
(`docs/design.md`, 9.3):

* **the excess of the rounded bound**, `E' - E`: `2^-57.38` for `2^-20.5`, `2^-52.04` for
  `2^-14.7`, `2^-48.96` for `2^-14.2`, none for `2^-20`. For instance `0f284ffd96`
  (`1.1546 · 10^-14`, on the sample of `scripts/probes/sin-width.lean`) allows `0xb53504f3`,
  whose error is above `2^-20.5` by about `4.8 · 10^-18`;
* **the excess of the enclosure**, its width `hi - lo` (what `scripts/probes/sin-width.lean`
  measures): at most `23 · 2^-96` on the arguments measured, `2^-88` on those of the tests. For
  instance, with `.2pi`, for `a = 2^-126` the enclosure of `sin (2π · 2^-126)` is `[0, 9 · 2^-96]`
  (the reduced angle is far below a unit of the grid, and its lower end is rounded down to
  `0`), so `-2^-20` is allowed, though its true error is `2^-20 + sin (2π · 2^-126)`.

In all, the model allows errors up to `E' + 23 · 2^-96` on the arguments measured: the
implemented tolerance plus the width, and not the section's `E` plus the width.

That the enclosure holds `sin x` is not proved here; it is the proof owed to the library over the reals (`Instructions/Enclosure.lean` says
what it is to show). Without it, "every result the text allows is allowed" rests on the
checks of the enclosure against `mpmath` (`Tests/Instructions/SinEnclosure.lean`, 1,804
arguments) and on the probe's own reference, which the device's results meet on every case.

**The bounds.** `2^-20` is rational; `2^-20.5`, `2^-14.7` and `2^-14.2` are not, and each is
replaced by the least `m · 2^-52` or `m · 2^-47` with an integer `m` above it
(`errRadiansNear`, `errRadiansFar`, `errCyclesFar`): above, which `errRadiansNear_above` and
the others check by the kernel (a square, a tenth power), and by less than `2^-34` relative,
which `errRadiansNear_close` and the others check the same way. So the model allows at least
what the text allows, and more by `2^-57.38`, `2^-52.04` and `2^-48.96` absolutely (the
section on the bounds below has a witness).

**The ranges.** In cycles they are rational, and an operand is put in one exactly, the ends
included. In radians `|x| ≤ 2π` is a comparison with an irrational number, never an
equality: the model compares with the lower end of its enclosure of `2π` (`twoPiLo`, from
the constants of `π/2`), and of `100π`. An operand between the two ends of the enclosure would
be put outside, in the next range with the larger bound, or with none, which allows more;
no number of single precision is there (the numbers next to `2π` are `1.7 · 10^-7` and
`3.0 · 10^-7` away from it, next to `100π` `5.9 · 10^-6` and `2.5 · 10^-5`; the enclosure is
`2^-126` wide; `Tests/Instructions/Sin.lean` checks it at the neighbours).

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
is a zero of its sign first, and the table gives that zero; no result is subnormal, and a zero
of a sign is allowed where a subnormal number of that sign would be (`within`, `tinyIn`). Where
`0` itself is within the bound, both zeros are allowed, with `.ftz` and without. Without `.ftz`
("By default, subnormal numbers are supported") a subnormal operand is a number like any
other, `sin x` is next to it, and every result within `2^-20.5` of it is allowed: zeros of both
signs, subnormal numbers of both signs, and normal numbers up to `2^-20.5`. With `.2pi`, `.ftz`
is always there.

The instruction always asks the oracle, also where one result is allowed. A statement about
a program with `sin` is a statement about every allowed result.

**What an RTX 5090 does** (observations, not part of the definition). On all 2^32 operands
(`scripts/probes/sin-exhaustive.c`, both forms that run, by hand on 2026-12-09, the module
assembled by `ptxas -O0`; the reference the host's `sin` in double precision, with `sinq` in
128-bit floating point near a bound, which no case needed) every result is allowed: the
largest error is `2^-20.552` on `[-2π, 2π]` (at `a = 0x40527e14`), against `2^-20.5`, and
`2^-14.740` on the rest of `[-100π, 100π]` (at `a = 0x439b846e`), against `2^-14.7`. No result in
the ranges is subnormal, without `.ftz` too: on the tiny operands of the probe, up to `2^-30`,
the device gives a zero of the sign of `a` (of the operands in `[-100π, 100π]`, the zeros and the
subnormal ones included, 877,203,531 give `-0`, with `.ftz` and without);
100 results are numbers of the other sign than `sin a`, near its zeros. Beyond `100π`
(2,009,454,394 operands) no result is a NaN or an infinity, and none is outside `[-1, 1]`; the
error there is as large as it can be (`0.995` on the operands of the probe). A NaN result is
`0x7fffffff`, in the cases of the probe and on all 2^32 operands. The model does not have the
device's function: another device may have another.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `sin` that runs, the model is run with that log as the answers, and a result the
model does not allow stops the comparison. So random programs with `sin` show that each
result the device computed there is one the model allows, and that the registers and the
memory agree at the end of the program. They have no `.2pi`.

**Versions and targets.** "`sin.f32` introduced in PTX ISA version 1.0. Explicit modifiers
`.approx` and `.ftz` introduced in PTX ISA version 1.4. For PTX ISA version 1.4 and later, the
`.approx` modifier is required. For PTX ISA versions 1.0 through 1.3, `sin.f32` defaults to
`sin.approx.ftz.f32`. Support for `.2pi` qualifier introduced in PTX ISA version 9.5."
"Supported on all target architectures." So the forms without `.2pi` need nothing but their
type (`features`), and `.2pi` has a feature row of its own, PTX 9.5 on every target
(`cyclesFeature`, `Instructions/Features.lean`); the default of PTX 1.0 to 1.3 is not
modelled. Single precision on `sm_1x` "flushes subnormal inputs and results to
sign-preserving zero": a target below the floor of the model's semantics (`sm_70`).

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Sin.lean`) and by the sweep (`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Sin

/-- `sin.approx.f32 dst, a`, with `.2pi` (`cycles`: the operand in turns) and `.ftz` if set.
The type is always `.f32`; it is kept in the form so that the operands are read and written
as for the other floating-point instructions. -/
structure Form where
  cycles : Bool
  ftz    : Bool
  t      : DataType
  dst    : LAtom
  a      : LAtom
deriving DecidableEq, Repr

/-- The modifiers of `sin` that are not a type. -/
def flags : List String := ["approx", "2pi", "ftz"]

/-- The operands of the form can be read and written with its type, which is `.f32`. -/
def Form.typed (f : Form) : Bool :=
  f.t == .f32 && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `sin.approx{.2pi}{.ftz}.f32`. -/
def rank (m : String) : Nat :=
  if m == "approx" then 0 else if m == "2pi" then 1 else if m == "ftz" then 2 else 3

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

"The `.ftz` qualifier is required when `.2pi` is specified": `.2pi` without `.ftz` is
invalid. A component of a vector register as destination is defined without a guard. Under
a guard it is not: where the guard does not hold the device writes the first component into
the others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "sin: a modifier twice"
  else if !has "approx" then invalid "sin: the modifier .approx is required"
  else if !inOrder i.mods then
    invalid "sin: the modifiers are not in the order of the syntax: .approx, .2pi, .ftz, the type"
  else if has "2pi" && !has "ftz" then
    invalid "sin: the .ftz qualifier is required when .2pi is specified"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "sin: not a type"
      | some t =>
        if t != .f32 then invalid "sin: a type the instruction does not have"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "sin: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "sin: a guarded write to a component of a vector register"
        else .ok ⟨has "2pi", has "ftz", t, dst, a⟩
    | _, _ => invalid "sin: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Support for `.2pi` qualifier introduced in PTX ISA version 9.5"; on all targets. -/
def cyclesFeature : Feature := ⟨"sin.approx.2pi"⟩

/-- What the form needs to be available: its type, and with `.2pi` the qualifier.
`sin.approx.f32` is "supported on all target architectures"; `.approx` and `.ftz` are from
PTX 1.4, below the versions of the model. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.cycles then [cyclesFeature] else [])

/-! ## The bounds of the section

"The maximum absolute error over input range is as follows": for radians `2^-20.5` on
`[-2π, 2π]` and `2^-14.7` on `[-100π, 100π]`; for cycles `2^-20` on `[-1, 1]` and `2^-14.2` on
`[-50, 50]`. Three of the four are not rational. Each is replaced by the least rational
`m · 2^-k` with a 32-bit `m` that is at least it, so that the model allows at least what
the text allows. The theorems below check by the kernel, each as a power of integers, that
it is at least the bound and that `m - 1` would not be (`_above`), and that it is at most the
bound times `1 + 2^-34` (`_close`). By how much each is above, absolutely: `2^-57.38` for
`2^-20.5`, `2^-52.04` for `2^-14.7`, `2^-48.96` for `2^-14.2` (`7.9`, `5.8` and `34.4` parts in
`10^12` of the bound). A result whose distance from the exact value lies in that margin is
allowed by the model and not by the text; for instance, for `a = 52 · 2^-52`
(`sin a ≈ 1.15 · 10^-14`), `0xb53504f3`, `-2^-20.5 · (1 - 1.7 · 10^-8)`, is at a distance
between `2^-20.5` and `errRadiansNear` from `sin a` and is allowed. -/

/-- `2^-20.5` from above: `3037000500 · 2^-52`, `7.9 · 10^-12` relative above it. -/
def errRadiansNear : Rat := 3037000500 * pow2 (-52)

/-- `2^-14.7` from above: `5287724992 · 2^-47`, `5.8 · 10^-12` relative above it. -/
def errRadiansFar : Rat := 5287724992 * pow2 (-47)

/-- `2^-20`, exactly. -/
def errCyclesNear : Rat := pow2 (-20)

/-- `2^-14.2` from above: `7477972398 · 2^-47`, `3.4 · 10^-11` relative above it. -/
def errCyclesFar : Rat := 7477972398 * pow2 (-47)

/-- `(3037000500 · 2^-52)² ≥ 2^-41`, that is `3037000500² ≥ 2^63`, and not so for one less. -/
theorem errRadiansNear_above :
    2 ^ 63 ≤ (3037000500 : Nat) ^ 2 ∧ (3037000499 : Nat) ^ 2 < 2 ^ 63 := by decide +kernel

/-- `(5287724992 · 2^-47)^10 ≥ 2^-147`, that is `5287724992^10 ≥ 2^323`, and not so for one
less. -/
theorem errRadiansFar_above :
    2 ^ 323 ≤ (5287724992 : Nat) ^ 10 ∧ (5287724991 : Nat) ^ 10 < 2 ^ 323 := by decide +kernel

/-- `(7477972398 · 2^-47)^10 ≥ 2^-142`, that is `7477972398^10 ≥ 2^328`, and not so for one
less. -/
theorem errCyclesFar_above :
    2 ^ 328 ≤ (7477972398 : Nat) ^ 10 ∧ (7477972397 : Nat) ^ 10 < 2 ^ 328 := by decide +kernel

/-- `3037000500 · 2^-52 ≤ 2^-20.5 · (1 + 2^-34)`: squared and multiplied by `2^172`,
`3037000500² · 2^68 ≤ 2^131 · (2^34 + 1)² / 2^68 · 2^68`, that is
`3037000500² · 2^5 ≤ (2^34 + 1)²`. -/
theorem errRadiansNear_close :
    (3037000500 : Nat) ^ 2 * 2 ^ 5 ≤ (2 ^ 34 + 1) ^ 2 := by decide +kernel

/-- `5287724992 · 2^-47 ≤ 2^-14.7 · (1 + 2^-34)`: to the tenth power,
`5287724992^10 · 2^-470 ≤ 2^-147 · (2^34 + 1)^10 · 2^-340`, that is
`5287724992^10 · 2^17 ≤ (2^34 + 1)^10`. -/
theorem errRadiansFar_close :
    (5287724992 : Nat) ^ 10 * 2 ^ 17 ≤ (2 ^ 34 + 1) ^ 10 := by decide +kernel

/-- `7477972398 · 2^-47 ≤ 2^-14.2 · (1 + 2^-34)`: to the tenth power,
`7477972398^10 · 2^-470 ≤ 2^-142 · (2^34 + 1)^10 · 2^-340`, that is
`7477972398^10 · 2^12 ≤ (2^34 + 1)^10`. -/
theorem errCyclesFar_close :
    (7477972398 : Nat) ^ 10 * 2 ^ 12 ≤ (2 ^ 34 + 1) ^ 10 := by decide +kernel

/-- `2π` from below: `4 · halfPiLo · 2^-128`. -/
def twoPiLo : Rat := ((4 * Enclosure.halfPiLo : Nat) : Rat) * pow2 (-(Enclosure.piPrec : Int))

/-- `100π` from below: `200 · halfPiLo · 2^-128`. -/
def hundredPiLo : Rat :=
  ((200 * Enclosure.halfPiLo : Nat) : Rat) * pow2 (-(Enclosure.piPrec : Int))

/-- The bound of the section for a number `x`, or none outside the ranges, where "only best
effort is provided. There are no defined error guarantees."

In cycles the ranges are rational and compared exactly. In radians `|x| ≤ 2π` is decided by
`|x| ≤ twoPiLo`, which is never an equality (`π` is not rational) and holds for every `x` in
the range but those between `twoPiLo` and `2π`; such an `x` is taken as outside, with the
larger bound of the next range, which allows more. The same at `100π`, where the next is no
bound. No number of single precision is between the two ends of the enclosure of `2π` or of
`100π` (`Tests/Instructions/Sin.lean` checks it at the neighbours of both), so for single
precision the model puts every operand in the range the text puts it in. -/
def bound (cycles : Bool) (x : Rat) : Option Rat :=
  if cycles then
    if x.abs ≤ 1 then some errCyclesNear
    else if x.abs ≤ 50 then some errCyclesFar
    else none
  else
    if x.abs ≤ twoPiLo then some errRadiansNear
    else if x.abs ≤ hundredPiLo then some errRadiansFar
    else none

/-! ## Results within an absolute bound -/

/-- A number below the smallest normal number, not zero, of the sign `neg`, lies in
`[lo, hi]`: a multiple `k · 2^(emin - manBits)` with `1 ≤ k < 2^manBits`. -/
def tinyIn (fmt : FloatFormat) (neg : Bool) (lo hi : Rat) : Bool :=
  let u := pow2 (fmt.emin - fmt.manBits)
  let l := if neg then -hi else lo
  let h := if neg then -lo else hi
  decide (max 1 (l / u).ceil ≤ min ((2 ^ fmt.manBits : Nat) - 1 : Int) (h / u).floor)

/-- A result whose value lies in `[lo, hi]`. A zero of either sign where `0` does; with
`ftz` no number below the smallest normal number is a result, and a zero of its sign is one
where such a number lies in `[lo, hi]` ("flushes subnormal ... results to sign-preserving
zero"). No infinity and no NaN. -/
def within (fmt : FloatFormat) (ftz : Bool) (lo hi : Rat) : FVal → Bool
  | .finite v => decide (lo ≤ v ∧ v ≤ hi) && !(ftz && isTiny fmt (.finite v))
  | .zero neg => decide (lo ≤ 0 ∧ 0 ≤ hi) || (ftz && tinyIn fmt neg lo hi)
  | _         => false

/-- The enclosure of the exact value: of `sin x` in radians, of `sin (2πx)` in cycles. -/
def enclosure (cycles : Bool) (x : Rat) : Rat × Rat :=
  if cycles then Enclosure.sinCycles x else Enclosure.sin x

/-- The results `sin.approx` may give for a value: the table of the section for the special
operands, a NaN for an infinity or a NaN, a zero of its sign for a zero; for a number `x` in
a range of the section, a result within its bound `E` of some point of the enclosure
`[lo, hi]` of the exact value, that is in `[lo - E, hi + E]`; for a number outside the ranges,
any encoding, but with `ftz` none that is subnormal ("flushes subnormal inputs and results to
sign-preserving zero" holds for every operand). With `ftz` the input is flushed first. -/
def allowed (fmt : FloatFormat) (cycles ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan      => r.isNaN
  | .inf _    => r.isNaN
  | .zero neg => r == .zero neg
  | .finite x =>
    match bound cycles x with
    | none   => !(ftz && isTiny fmt r)
    | some e =>
      let c := enclosure cycles x
      within fmt ftz (c.1 - e) (c.2 + e) r

/-- The results the form may give for the bits of its operand. -/
def allows (f : Form) (a : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed fmt f.cycles f.ftz (fmt.decode a) r
  | none     => false

/-- Write the result for an operand: one the oracle chooses among those allowed. -/
def result (f : Form) (a : BitVec f.t.width) : Prog Eff Unit :=
  writeAmong f.t f.dst (allows f a)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The instruction always asks the oracle: the destination is set to the answer, if `allows`
allows it, and an answer that is not allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `sin.approx` does.** The oracle is asked for the bits; if its answer is one of
the results allowed for the operand, the program has one behaviour: the destination is set
to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [behaves_writeAmong_bind hf hask hok hw]
  exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operand is no behaviour of
`sin.approx`. -/
theorem not_behaves_exec {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  exact not_behaves_writeAmong_bind hf hask hok _ out

end Laws

end Sin

end Instructions

end PTX
