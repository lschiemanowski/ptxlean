module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Enclosure
public import PTXLean.Instructions.Sin

/-!
# `cos` (9.7.3.19)

```
cos.approx{.2pi}{.ftz}.f32  d, a;
```

| Form | | How it was checked |
|---|---|---|
| `cos.approx.f32`, `cos.approx.ftz.f32`, as a set of results | defined | against an RTX 5090: both forms on the same 2,006 operands (`scripts/probes/cos.py`), every result of the device in the set, recorded as such in `Tests/Instructions/CosVectors.lean` (4,044 rows) and checked there by the kernel; all 2^32 operands, by hand (`scripts/probes/cos-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| `cos.approx.2pi.ftz.f32` (cycles), as a set of results | defined, **from the spec only** | `.2pi` is from PTX 9.5, and the `ptxas` of CUDA 13.2 goes to `.version 9.2` and does not parse it: `scripts/probes/cos.py` checks that the same module without `.2pi` is taken and that with it `ptxas` stops with "Parsing error near 'pi'" (not with a refusal for the version, which would mean it knew the qualifier), and fails on any other outcome; `cos-2pi` in `scripts/probes/instructions.sh` checks only that it is rejected; examples of its results in `Tests/Instructions/Cos.lean`, and its enclosure against `mpmath` and `decimal` |
| `cos.approx.2pi.f32` | invalid: "The `.ftz` qualifier is required when `.2pi` is specified" | the text only; `ptxas` cannot tell |
| sources: registers of `.f32` and `.b32`, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for both forms that run; random programs, for registers, components and `0f` and `0d` constants (a decimal constant only in the probe) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN result and a zero result too; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both forms that run |
| no `.approx`; `.ftz` or `.2pi` twice; a rounding modifier, `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; `.f64`, a half-precision or another type; two types | invalid | `ptxas` rejects each (`.2pi` with these: from the text) |
| the modifiers in another order than the syntax's, `.approx`, `.2pi`, `.ftz`, the type | invalid (`STRICTER` where `ptxas` accepts) | `ptxas` accepts every order of `.approx`, `.ftz` and the type tried (`units/9.7.3.19.marks`) and parses no `.2pi` |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not |
| a special register as the source; the bit bucket as destination | invalid | `ptxas` rejects them ("Special register argument not allowed", "Result discard mode is not allowed"), the second narrower than the text, and the model follows it |

**What it shares with `sin`.** The modifiers, their order and the rule of `.2pi` and `.ftz`
are those of `sin` (9.7.3.18), and so are the ranges and how an operand is put in one, the
far bounds `2^-14.7` and `2^-14.2` with their rationals, and the set of results within an
interval (`Sin.within`, with its rule for `.ftz`): this file uses them from
`Instructions/Sin.lean`, which it does not change. Its own are the near bounds, the table,
the enclosure of the cosine and the decoder's messages.

**The result.** "Find the cosine of the angle a. By default, a is assumed to be in radians.
When the `.2pi` qualifier is specified, the input operand a is interpreted in cycles", "1.0
represents one complete turn": the exact value is `cos a`, with `.2pi` `cos (2πa)`. "The
maximum absolute error over input range" is `2^-20.4` on `[-2π, 2π]` and `2^-14.7` on
`[-100π, 100π]` in radians, `2^-19.9` on `[-1, 1]` and `2^-14.2` on `[-50, 50]` in cycles. The
spec gives a bound and not a result, so the instruction has a set of results, `allowed`, and
the oracle chooses one of them (`writeAmong`), as for `sin`:

* **the table of the section** for the special operands is part of the definition, exactly:
  `-Inf` and `+Inf` give a NaN, `-0.0` and `+0.0` give `+1.0` (the encoding `0x3f800000` and
  nothing else, though a bound would allow numbers next to it), a NaN gives a NaN (which NaN
  is the oracle's);
* **for a number `x` in a range**, a result whose value is within the bound `E` of the range
  of `cos x` (of `cos (2πx)`), the smaller range taking its smaller bound: a number, or a zero
  of either sign where `0` is within it; no infinity and no NaN. The bound is absolute, so
  there is no rule about the sign of the result: near a zero of `cos`, at the odd multiples
  of `π/2` (of a quarter turn), small numbers of either sign are allowed, subnormal ones
  among them without `.ftz`, and both zeros; near `±1` numbers above `1` and below `-1` within
  the bound are allowed;
* **for a number beyond `[-100π, 100π]`** (beyond `[-50, 50]` in cycles), where "only best
  effort is provided. There are no defined error guarantees": any encoding of the type,
  chosen by the oracle, a NaN or an infinity among them; but with `.ftz` none that is
  subnormal, since "flushes subnormal inputs and results to sign-preserving zero" holds for
  every operand (a zero of either sign is allowed there). This is not undefined behaviour and
  not a refusal: the instruction has a result, of which nothing is known but that.

**How the model knows `cos x`** without the real numbers: the exact value is not rational
(but at `x = 0`, and in cycles at a multiple of a quarter turn). The model computes, in
integer arithmetic, an enclosure `lo ≤ cos x ≤ hi` (`Enclosure.cos`, `Enclosure.cosCycles`,
`Instructions/Enclosure.lean`, written by the unit of `sin` and used by an instruction here for
the first time), at most `2^-88` wide on every argument the tests run
(`Tests/Instructions/CosEnclosure.lean` checks it on each of its 3,525), and at most 23 units of
`2^-96` (below `2^-91.4`) on the 760,524 arguments in radians and 749,600 in cycles that
`scripts/probes/cos-width.lean` takes (every 4,093rd encoding in the ranges, of either sign,
and every encoding within 256 of the multiples of `π/2` up to `100π` and of a quarter turn up
to `50`, a few just beyond the ranges; run by hand,
four minutes), and allows a result in `[lo - E, hi + E]`: every result the text allows, and
those up to the width of the enclosure further, on the safe side. That is the price of the
computed enclosure (`docs/design.md`, 9.3): measured in the bound's own measure, the model
allows errors up to `E` plus the width of the enclosure at the operand, so up to
`E + 23 · 2^-96` on the arguments measured and `E + 2^-88` on those of the tests; it is not
exact. Where the enclosure is a point (`x = 0`, and in cycles the multiples of a quarter
turn) nothing is added. That the enclosure holds `cos x` is not proved here; it is the proof
owed to the library over the reals (`Instructions/Enclosure.lean` says what it is to show:
`lo ≤ cos x ≤ hi` for `|x| ≤ 2^64` in radians, `lo ≤ cos (2πx) ≤ hi` for every rational `x` in
cycles). Without it, "every result the text allows is allowed" rests on the checks of the
enclosure against `mpmath` and against a computation of its own in Python's `decimal`, both
run on each of the 3,525 arguments (`scripts/probes/cos-enclosure-vectors.py`), and on the
probe's own reference, which the device's results meet on every case.

**The bounds.** `2^-14.7` and `2^-14.2` are `sin`'s, replaced as there by rationals above them
by less than `2^-34` relative (`Sin.errRadiansFar_close`, `Sin.errCyclesFar_close`). `2^-20.4`
and `2^-19.9` are new and not rational either; each is replaced by the least `m · 2^-52` with
an integer `m` above it (`errRadiansNear`, `errCyclesNear`): above, which
`errRadiansNear_above` and `errCyclesNear_above` check by the kernel (a fifth and a tenth
power), and by less than `2^-32` relative, which `errRadiansNear_close` and
`errCyclesNear_close` check the same way. So the model allows at least what the text allows,
and, from the rational bound, more by less than `2^-52.4` (radians) and `2^-51.9` (cycles)
absolutely near, `2^-48.7` and `2^-48.2` far. The witness of the excess of `errCyclesNear`:
for `a = 0x3e7ffff5`, `cos.approx.2pi.ftz.f32` may give `0x3205836f`, which is farther than
`2^-19.9` from `cos (2πa)` and within `errCyclesNear` (`Tests/Instructions/Cos.lean`); in
radians none was found near the zeros of the cosine. Together with the enclosure: an error
up to the rational bound plus the width of the enclosure is allowed.

**The ranges** are those of `sin` (`Sin.bound` says how they are decided): in cycles exactly;
in radians with the lower end of the model's enclosure of `2π` and of `100π`, between which and
`2π`, `100π` no number of single precision lies (`Tests/Instructions/Sin.lean` checks it at the
neighbours), so every operand of single precision is put in the range the text puts it in
(`Tests/Instructions/Cos.lean` checks the bound on either side of each end).

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
is a zero of its sign first, and the table gives `+1.0`, exactly; no result is subnormal, in
the ranges or beyond them, and a zero of a sign is allowed where a subnormal number of that
sign would be (`Sin.within`, `Sin.tinyIn`). Near a zero of the cosine `0` itself is within the
bound, so both zeros are allowed there, with `.ftz` and without; with `.ftz` the subnormal
numbers of either sign there are not, and the zero of their sign takes their place. Without
`.ftz` ("By default, subnormal numbers are supported") a subnormal operand is a number like
any other, `cos x` is next to `1`, and every result within `2^-20.4` of it is allowed, `1`
among them and the numbers next to it, which `.ftz` does not allow (`Tests/Instructions/Cos.lean`).
With `.2pi`, `.ftz` is always there.

The instruction always asks the oracle, also where one result is allowed. A statement about
a program with `cos` is a statement about every allowed result.

**What an RTX 5090 does** (observations, not part of the definition). On all 2^32 operands
(`scripts/probes/cos-exhaustive.c`, both forms that run, by hand on 2026-12-09, the module
assembled by `ptxas -O0`; the reference the host's `cos` in double precision, with `cosq` in
128-bit floating point near a bound, which no case needed; every operand counted as special,
in the ranges or beyond, the counts adding up to 2^32) every result is allowed: the largest
error is `2^-20.427` on `[-2π, 2π]` (at `a = 0x409ccdb6`), against `2^-20.4`, and `2^-14.738` on
the rest of `[-100π, 100π]` (at `a = 0x439c53b9`), against `2^-14.7`. A zero gives `+1.0` and,
with `.ftz`, so does every subnormal operand (the table asks it, and every result is allowed);
without `.ftz` the subnormal operands of the probe give `+1.0` too. Of the results of the operands in
`[-100π, 100π]`, the zeros and the subnormal ones included, none is subnormal (without `.ftz`
too) and none is above `1`; 110 are `-0` and 110 `+0`, near the zeros of the cosine, where the
device gives a zero of either sign rather than a small number, and not always of the sign of
`cos a` (`0x3fc90fdb`, where `cos a = -4.4 · 10^-8`, gives `+0`); 92 are numbers of the other
sign than `cos a`. Beyond `100π` (2,009,454,394 operands) no result is a NaN, an infinity or
subnormal, and none is outside `[-1, 1]`; the error there is as large as it can be (`1.99` on
the operands of the probe). A NaN result is `0x7fffffff`, in the cases of the probe and on all
2^32 operands. The model does not have the device's function: another device may have
another.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `cos` that runs, the model is run with that log as the answers, and a result the
model does not allow stops the comparison. So random programs with `cos` show that each
result the device computed there is one the model allows, and that the registers and the
memory agree at the end of the program. They have no `.2pi`.

**Versions and targets.** "`cos.f32` introduced in PTX ISA version 1.0. Explicit modifiers
`.approx` and `.ftz` introduced in PTX ISA version 1.4. For PTX ISA version 1.4 and later, the
`.approx` modifier is required. For PTX ISA versions 1.0 through 1.3, `cos.f32` defaults to
`cos.approx.ftz.f32`. Support for `.2pi` qualifier introduced in PTX ISA version 9.5."
"Supported on all target architectures." So the forms without `.2pi` need nothing but their
type (`features`), and `.2pi` has a feature row of its own, PTX 9.5 on every target
(`cyclesFeature`, `Instructions/Features.lean`); the default of PTX 1.0 to 1.3 is not
modelled. Single precision on `sm_1x` "flushes subnormal inputs and results to sign-preserving
zero": a target below the floor of the model's semantics (`sm_70`).

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Cos.lean`) and by the sweep (`scripts/sweep.py`).

-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Cos

/-- `cos.approx.f32 dst, a`, with `.2pi` (`cycles`: the operand in turns) and `.ftz` if set.
The type is always `.f32`; it is kept in the form so that the operands are read and written
as for the other floating-point instructions. -/
structure Form where
  cycles : Bool
  ftz    : Bool
  t      : DataType
  dst    : LAtom
  a      : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with its type, which is `.f32`. -/
def Form.typed (f : Form) : Bool :=
  f.t == .f32 && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. The modifiers and
their order are those of `sin` (`Sin.flags`, `Sin.inOrder`: `.approx`, `.2pi`, `.ftz`, the
type).

"The `.ftz` qualifier is required when `.2pi` is specified": `.2pi` without `.ftz` is
invalid. A component of a vector register as destination is defined without a guard. Under
a guard it is not: where the guard does not hold the device writes the first component into
the others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => !Sin.flags.contains m
  if Sin.flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "cos: a modifier twice"
  else if !has "approx" then invalid "cos: the modifier .approx is required"
  else if !Sin.inOrder i.mods then
    invalid "cos: the modifiers are not in the order of the syntax: .approx, .2pi, .ftz, the type"
  else if has "2pi" && !has "ftz" then
    invalid "cos: the .ftz qualifier is required when .2pi is specified"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "cos: not a type"
      | some t =>
        if t != .f32 then invalid "cos: a type the instruction does not have"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "cos: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "cos: a guarded write to a component of a vector register"
        else .ok ⟨has "2pi", has "ftz", t, dst, a⟩
    | _, _ => invalid "cos: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Support for `.2pi` qualifier introduced in PTX ISA version 9.5"; on all targets. -/
def cyclesFeature : Feature := ⟨"cos.approx.2pi"⟩

/-- What the form needs to be available: its type, and with `.2pi` the qualifier.
`cos.approx.f32` is "supported on all target architectures"; `.approx` and `.ftz` are from
PTX 1.4, below the versions of the model. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.cycles then [cyclesFeature] else [])

/-! ## The bounds of the section

"The maximum absolute error over input range is as follows": for radians `2^-20.4` on
`[-2π, 2π]` and `2^-14.7` on `[-100π, 100π]`; for cycles `2^-19.9` on `[-1, 1]` and `2^-14.2`
on `[-50, 50]`. None of the four is rational. The two far ones are those of `sin`, and so are
their rationals (`Sin.errRadiansFar`, `Sin.errCyclesFar`, with their theorems). The two near
ones are new: each is replaced by the least `m · 2^-52` with an integer `m` that is at least
it, the grid of `Sin.errRadiansNear`, so that the model allows at least what the text allows.
The theorems below check by the kernel, each as a power of integers, that it is at least the
bound and that `m - 1` would not be (`_above`), and that it is at most the bound times
`1 + 2^-32` (`_close`): so above the bound by less than `2^-32 · 2^-20.4 = 2^-52.4` and
`2^-32 · 2^-19.9 = 2^-51.9` absolutely. A result whose distance from the exact value lies in
that margin is allowed by the model and not by the text: with `.2pi`, for `a = 0x3e7ffff5`
(`cos (2πa) = 1.0298943 · 10^-6`) the result `0x3205836f` is farther than `2^-19.9` from it and
within `errCyclesNear` (`Tests/Instructions/Cos.lean`). In radians none was found near the
zeros of the cosine in `[-2π, 2π]`. -/

/-- `2^-20.4` from above: `3254976542 · 2^-52`. -/
def errRadiansNear : Rat := 3254976542 * pow2 (-52)

/-- `2^-19.9` from above: `4603231971 · 2^-52`. -/
def errCyclesNear : Rat := 4603231971 * pow2 (-52)

/-- `2^-14.7` from above, as for `sin`. -/
abbrev errRadiansFar : Rat := Sin.errRadiansFar

/-- `2^-14.2` from above, as for `sin`. -/
abbrev errCyclesFar : Rat := Sin.errCyclesFar

/-- `(3254976542 · 2^-52)^5 ≥ 2^-102`, that is `3254976542^5 ≥ 2^158`, and not so for one
less. -/
theorem errRadiansNear_above :
    2 ^ 158 ≤ (3254976542 : Nat) ^ 5 ∧ (3254976541 : Nat) ^ 5 < 2 ^ 158 := by decide +kernel

/-- `(4603231971 · 2^-52)^10 ≥ 2^-199`, that is `4603231971^10 ≥ 2^321`, and not so for one
less. -/
theorem errCyclesNear_above :
    2 ^ 321 ≤ (4603231971 : Nat) ^ 10 ∧ (4603231970 : Nat) ^ 10 < 2 ^ 321 := by decide +kernel

/-- `3254976542 · 2^-52 ≤ 2^-20.4 · (1 + 2^-32)`: to the fifth power and multiplied by
`2^260`, `3254976542^5 ≤ 2^158 · (2^32 + 1)^5 · 2^-160`, that is
`3254976542^5 · 2^2 ≤ (2^32 + 1)^5`. -/
theorem errRadiansNear_close :
    (3254976542 : Nat) ^ 5 * 2 ^ 2 ≤ (2 ^ 32 + 1) ^ 5 := by decide +kernel

/-- `4603231971 · 2^-52 ≤ 2^-19.9 · (1 + 2^-32)`: to the tenth power and multiplied by
`2^520`, `4603231971^10 ≤ 2^321 · (2^32 + 1)^10 · 2^-320`, that is
`4603231971^10 ≤ 2 · (2^32 + 1)^10`. -/
theorem errCyclesNear_close :
    (4603231971 : Nat) ^ 10 ≤ 2 * (2 ^ 32 + 1) ^ 10 := by decide +kernel

/-- The bound of the section for a number `x`, or none outside the ranges, where "only best
effort is provided. There are no defined error guarantees."

The ranges are those of `sin` and are decided as there (`Sin.bound`): in cycles exactly; in
radians with the lower ends of the enclosures of `2π` and `100π` (`Sin.twoPiLo`,
`Sin.hundredPiLo`), between which and `2π`, `100π` no number of single precision lies, so
that the model puts every operand of single precision in the range the text puts it in. -/
def bound (cycles : Bool) (x : Rat) : Option Rat :=
  if cycles then
    if x.abs ≤ 1 then some errCyclesNear
    else if x.abs ≤ 50 then some errCyclesFar
    else none
  else
    if x.abs ≤ Sin.twoPiLo then some errRadiansNear
    else if x.abs ≤ Sin.hundredPiLo then some errRadiansFar
    else none

/-- The enclosure of the exact value: of `cos x` in radians, of `cos (2πx)` in cycles. -/
def enclosure (cycles : Bool) (x : Rat) : Rat × Rat :=
  if cycles then Enclosure.cosCycles x else Enclosure.cos x

/-- The results `cos.approx` may give for a value: the table of the section for the special
operands, a NaN for an infinity or a NaN, `+1.0` for a zero of either sign; for a number `x`
in a range of the section, a result within its bound `E` of some point of the enclosure
`[lo, hi]` of the exact value, that is in `[lo - E, hi + E]` (`Sin.within`: a zero of either
sign where `0` is in it; with `ftz` no subnormal number, and a zero of a sign where one of
that sign is in it); for a number outside the ranges, any encoding, but with `ftz` none that
is subnormal ("flushes subnormal inputs and results to sign-preserving zero" holds for every
operand). With `ftz` the input is flushed first. -/
def allowed (fmt : FloatFormat) (cycles ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan      => r.isNaN
  | .inf _    => r.isNaN
  | .zero _   => r == .finite 1
  | .finite x =>
    match bound cycles x with
    | none   => !(ftz && isTiny fmt r)
    | some e =>
      let c := enclosure cycles x
      Sin.within fmt ftz (c.1 - e) (c.2 + e) r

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

/-- **What `cos.approx` does.** The oracle is asked for the bits; if its answer is one of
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
`cos.approx`. -/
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

end Cos

end Instructions

end PTX
