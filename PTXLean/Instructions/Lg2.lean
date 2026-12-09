module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Enclosure

/-!
# `lg2` (9.7.3.20)

```
lg2.approx{.ftz}.f32  d, a;
```

| Form | | How it was checked |
|---|---|---|
| `lg2.approx.f32`, `lg2.approx.ftz.f32`, as a set of results | defined | against an RTX 5090: both forms on the same 2,139 operands (`scripts/probes/lg2.py`), every result of the device in the set, recorded as such in `Tests/Instructions/Lg2Vectors.lean` (4,314 rows) and checked there by the kernel; all 2^32 operands, by hand (`scripts/probes/lg2-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| sources: registers of `.f32` and `.b32`, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for both forms; random programs, for registers, components and `0f` and `0d` constants (a decimal constant only in the probe) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN and an infinite result too; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both forms |
| no `.approx`; `.ftz` twice; a rounding modifier, `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; `.f64`, a half-precision or another type; two types | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.approx`, `.ftz`, the type | invalid (`STRICTER`) | `ptxas` accepts every order tried (`units/9.7.3.20.marks`) |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not |
| a special register as the source | invalid | `ptxas` rejects it ("Special register argument not allowed") |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here ("Result discard mode is not allowed"), and the model follows it |

The spec has no half-precision `lg2`, and `ptxas` rejects `lg2` with a half-precision type
("Unexpected instruction types specified for 'lg2'").

**The result.** "Determine the log2 of a", "a fast approximation to log2(a)", the table of
the section, and "The maximum absolute error is 2^-22 when the input operand is in the range
(0.5, 2). For positive finite inputs outside of this interval, maximum relative error is
2^-22." The spec gives a bound and not a result, so the instruction has a set of results,
`allowed`, and the oracle chooses one of them (`writeAmong`), as for `ex2.approx`:

* **the table of the section** for the special operands is part of the definition, exactly:
  `-Inf` and a negative number give a NaN, `-0.0` and `+0.0` give `-Inf`, `+Inf` gives
  `+Inf`, a NaN gives a NaN (which NaN is the oracle's).
* **a negative subnormal operand without `.ftz`** gives a NaN (any NaN the oracle picks).
  This is a reading, not the table: the table has "-normal" only, and the semantics line
  `d = log(a) / log(2)` has no value for a negative number. The device gives a NaN
  (`0x7fffffff`) for each of the 8,388,607 negative subnormal operands
  (`scripts/probes/lg2-exhaustive.c`), and the probe records three of them
  (`0x80000001`, `0x80400000`, `0x807fffff`, in `Tests/Instructions/Lg2Vectors.lean`).
* **for a positive number `x`**, a result `r` with `|r - y| ≤ 2^-22` for some `y` in the
  enclosure of `log2 x` where `0.5 < x < 2`, and with `|r - y| ≤ 2^-22 · |y|` for some such
  `y` otherwise (`reach`: the set is the interval from `lo - 2^-22` to `hi + 2^-22`, and from
  `lo - 2^-22 · |lo|` to `hi + 2^-22 · |hi|`). A zero, of either sign, is a result where `0`
  is in that interval. An infinity and a NaN are no result for a number: `|log2 x| < 150`.
  Since `|log2 x| < 1` exactly inside the range, the two bounds together are
  `|r - y| ≤ 2^-22 · max(1, |y|)`; at `x = 0.5` and `x = 2`, where the range is open,
  `|y| = 1` and the two agree.

**How the model knows `log2 x`** without the real numbers: `log2 x` is not rational except
at a power of two. The model computes, in integer arithmetic, an enclosure `lo ≤ log2 x ≤ hi`
(`Enclosure.log2`, `Instructions/Enclosure.lean`), at most `2^-89` wide on every positive
number of single precision (measured on all of them; `scripts/probes/lg2-width.py` and
`scripts/probes/lg2-width.lean`), and exact at a power of two. A result is allowed if it is
within the bound of some point of the enclosure: so the set holds every result the text
allows, and, by at most the width of the enclosure, slightly more, on the safe side. The
width is far below the bound in the measure it uses: `2^-89` against the absolute `2^-22`
inside the range; outside it `|y| ≥ 1`, so the width relative to `y` is at most `2^-89`
against the relative `2^-22`. That the enclosure holds `log2 x` is not proved here; it is the
proof owed to the library over the reals (`Instructions/Enclosure.lean` says what it is to
show). Without it, the statement "every result the text allows is allowed" rests on the
checks of the enclosure in `Tests/Instructions/Lg2Enclosure.lean`, on 2,085 arguments of two
kinds: at 1,807 against both `decimal` and `mpmath`, and at the 278 powers of two (`2^-149` to
`2^127`, and `2^-1000`) against the exact integer, where neither library is asked; and on the
probe's own reference, which agrees with the model on every result the device gave.

**The price of the enclosure.** `reach` applies the bound to the ends of the enclosure, and
the spec applies it to `log2 x` itself. So where an end of the set the text allows falls
between the bound taken at `log2 x` and the bound taken at an end of the enclosure, the model
allows numbers of the format the text does not: the safe side. They lie beyond an end of the
text's set by at most the width of the enclosure times `1 + 2^-22` (the relative bound moves
with `y`), below `2^-88` by the measured width `111 · 2^-96`; against the bound `2^-22` that is
an excess below `2^-66`. Mostly that is no number at all, sometimes one, and several only
where an end lies next to zero, among the subnormal numbers. Given that the enclosure holds
`log2 x`, a result the text allows is never refused. Where the enclosure is exact, at a power
of two, the model's set is the text's.

**The sign.** The rule of the group is that a result of an approximate instruction has the
sign of the exact value. Inside the range the bound is absolute, and `log2 x` is within
`2^-22` of zero next to `x = 1`: the text allows results of either sign there, and zeros,
and the model asks no sign (at `x = 1 + 2^-23`, `log2 x = 1.72 · 10^-7`, a result down to
`-6.6 · 10^-8` is allowed). Outside the range the bound is relative, and `2^-22 < 1`, so a
result within it has the sign of `y`, and is not a zero: the sign test is implied by the
bound, and is not made separately.

**The edges**, and what the text determines there:

* `x = 1`: `log2 1 = 0` exactly (the enclosure is `[0, 0]`), with the absolute bound: every
  number from `-2^-22` to `2^-22`, both zeros and the subnormal numbers among them, is a
  result. The device gives `+0`.
* `x = 0.5` and `x = 2`: the range is open, so the bound is relative, around `-1` and `1`
  exactly: from `1 - 2^-22` (`0x3f7ffffc`) to `1 + 2^-22` (`0x3f800002`), mirrored for 0.5.
  The absolute bound would give the same.
* a power of two `2^e`: the exact value is the integer `e`, the enclosure is exact, and the
  bound relative (except at `e = 0`): `|r - e| ≤ 2^-22 · |e|`, at `2^127` three numbers of the
  format on either side of 127, at `2^-149` two on either side of -149.
* a subnormal operand without `.ftz` is a positive number like any other, outside the range,
  with the relative bound.
* a subnormal result: the bound inside the range is absolute, so where `log2 x` is within
  `2^-22` of zero, next to `x = 1`, the text allows results down to zero and of either sign,
  subnormal numbers among them. Without `.ftz` the model allows them there, of either sign;
  with `.ftz` it allows no subnormal result, and in its place a zero of the sign the
  subnormal number has (`flushedIn`). This is what the text allows, not what the device
  does: on all 2^32 operands the device gives no subnormal result in either form (counted by
  `scripts/probes/lg2-exhaustive.c`, 0 and 0), and its only zero result is `+0` at
  `x = 1`. So the model allows more than the device gives there, which is the safe side.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero". The order is:
flush the input, then the table. A subnormal operand is a zero of its sign, and the table
gives `-Inf` for either zero: so a positive subnormal operand gives `-Inf` through `+0.0`, and
a negative one `-Inf` through `-0.0` (and not the NaN it gives without `.ftz`). The device
gives `-Inf` for every subnormal operand of either sign with `.ftz`
(`scripts/probes/lg2-exhaustive.c`); the smallest normal numbers of either sign are not
flushed (`2^-126` gives `-126` within the bound, `-2^-126` a NaN). No result is subnormal,
and a zero of a sign is a result where a subnormal number of that sign, or zero, would be
one (`flushedIn`). The text does not say whether a result is flushed before or after the bound is
applied; the model flushes the allowed results, as the group does for `rcp` and `ex2`.

The instruction always asks the oracle, also where one result is allowed. A statement about
a program with `lg2` is a statement about every allowed result.

**What an RTX 5090 does.** On all 2^32 operands (`scripts/probes/lg2-exhaustive.c`, both
forms, run by hand on 2026-12-09, the module assembled by `ptxas -O0`, the toolchain the
model is of, and loaded as an image; the reference there is the host's `log2` in double
precision, with `log2q` in 128-bit floating point near the edge of the bound) every result is
allowed. The largest error, in units of the bound of the range, is 0.9027 in `(0.5, 2)` (at
`x = 0x3f075fff`, absolute), 0.9615 for normal `x ≤ 0.5` (at `0x3ef3ffde`, relative), 0.6376
for `x ≥ 2` (at `0x40028060`) and 0.5029 for subnormal `x` without `.ftz` (at `0x001e7e33`),
the same with `.ftz` for normal operands. Every negative subnormal operand gives
`0x7fffffff` without `.ftz` and `-Inf` with it. The only zero result is `+0` at `x = 1`; no
result is subnormal, in either form; every NaN result is `0x7fffffff`; the infinite results
are those of the table, and with `.ftz` those of the subnormal operands.
The probe's operands give the same largest errors. The model does not have the device's
function: another device may have another.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `lg2` that runs, the model is run with that log as the answers, and a result the
model does not allow stops the comparison. So random programs with `lg2` show that each
result the device computed there is one the model allows, and that the registers and the
memory agree at the end of the program; a value overwritten in between is not compared.

**Versions and targets.** "`lg2.f32` introduced in PTX ISA version 1.0. Explicit modifiers
`.approx` and `.ftz` introduced in PTX ISA version 1.4. For PTX ISA version 1.4 and later, the
`.approx` modifier is required. For PTX ISA versions 1.0 through 1.3, `lg2.f32` defaults to
`lg2.approx.ftz.f32`." "Supported on all target architectures." So both forms need nothing
but their type (`features`), and there is no feature row: the project's range is PTX 7.0 to
9.5, where `.approx` is required always, and the default of PTX 1.0 to 1.3 is not modelled.
Single precision on `sm_1x` "Subnormal inputs and results to sign-preserving zero": that is
a target below the floor of the model's semantics (`sm_70`), as for `add`.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Lg2.lean`) and by the sweep
(`scripts/sweep.py`).

-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Lg2

/-- `lg2.approx.f32 dst, a`, with `.ftz` if set. The type is always `.f32`; it is kept in the
form so that the operands are read and written as for the other floating-point
instructions. -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The modifiers of `lg2` that are not a type. -/
def flags : List String := ["approx", "ftz"]

/-- The operands of the form can be read and written with its type, which is `.f32`. -/
def Form.typed (f : Form) : Bool :=
  f.t == .f32 && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `lg2.approx{.ftz}.f32`. -/
def rank (m : String) : Nat :=
  if m == "approx" then 0 else if m == "ftz" then 1 else 2

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

A component of a vector register as destination is defined without a guard. Under a guard
it is not: where the guard does not hold the device writes the first component into the
others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "lg2: a modifier twice"
  else if !has "approx" then invalid "lg2: the modifier .approx is required"
  else if !inOrder i.mods then
    invalid "lg2: the modifiers are not in the order of the syntax: .approx, .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "lg2: not a type"
      | some t =>
        if t != .f32 then invalid "lg2: a type the instruction does not have"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "lg2: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "lg2: a guarded write to a component of a vector register"
        else .ok ⟨has "ftz", t, dst, a⟩
    | _, _ => invalid "lg2: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. `lg2.approx.f32` is "supported on all
target architectures"; `.approx` and `.ftz` are from PTX 1.4, below the versions of the
model. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The bound of the section, `2^-22`: "The maximum absolute error is 2^-22 when the input
operand is in the range (0.5, 2). For positive finite inputs outside of this interval,
maximum relative error is 2^-22." -/
def bound : Rat := pow2 (-22)

/-- The operand is in the open range `(0.5, 2)`, where the bound is absolute. -/
def inRange (x : Rat) : Bool := decide (1 / 2 < x) && decide (x < 2)

/-- The numbers within the bound of some point of the enclosure `[lo, hi]` of `log2 x`, for
`x > 0`, as an interval `[lo', hi']`; the bound of `x` is absolute or relative by its range.

* Absolute: `|r - y| ≤ 2^-22` for some `y` in `[lo, hi]` exactly when
  `lo - 2^-22 ≤ r ≤ hi + 2^-22`.
* Relative: `|r - y| ≤ 2^-22 · |y|` for some `y` in `[lo, hi]` exactly when
  `lo - 2^-22 · |lo| ≤ r ≤ hi + 2^-22 · |hi|`: the ends of the interval around one `y`,
  `y - 2^-22 · |y|` and `y + 2^-22 · |y|`, grow with `y` (`2^-22 < 1`), and the intervals of
  the points of `[lo, hi]` each hold their point, so their union is the interval from the
  lowest lower end, at `lo`, to the highest upper end, at `hi`. -/
def reach (x : Rat) (e : Rat × Rat) : Rat × Rat :=
  if inRange x then (e.1 - bound, e.2 + bound)
  else (e.1 - bound * e.1.abs, e.2 + bound * e.2.abs)

/-- A number of the format at least `lo` and at most `hi`, of magnitude below the smallest
normal number and of the sign `neg`, or zero: what `.ftz` flushes to a zero of that sign.
The numbers there are the multiples of the smallest subnormal number `s`; for `neg = false`
the least of them at least `max lo 0` is `⌈max lo 0 / s⌉ · s`, which has to be at most `hi`
and below the smallest normal number; for `neg = true` the same mirrored. -/
def flushedIn (fmt : FloatFormat) (neg : Bool) (lo hi : Rat) : Bool :=
  let s := pow2 (fmt.emin - fmt.manBits)
  let lo' := if neg then -hi else lo
  let hi' := if neg then -lo else hi
  let c := (((if lo' < 0 then 0 else lo') / s).ceil : Rat) * s
  decide (c ≤ hi') && decide (c < pow2 fmt.emin)

/-- The results `lg2.approx` may give for a value: the table of the section for the special
operands, a NaN for `-Inf` and for a negative number, `-Inf` for a zero, `+Inf` for `+Inf`, a
NaN for a NaN; and for a positive number `x`, a number within the bound of some point of
the enclosure of `log2 x` (`reach`); a zero where `0` is within it. With `ftz` the input is
flushed, no result is below the smallest normal number, and a zero of a sign is allowed
where a number of that sign below the smallest normal number, or zero, would be. -/
def allowed (fmt : FloatFormat) (ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan       => r.isNaN
  | .inf true  => r.isNaN
  | .inf false => r == .inf false
  | .zero _    => r == .inf true
  | .finite x  =>
    if x < 0 then r.isNaN
    else
      let b := reach x (Enclosure.log2 x)
      match r with
      | .finite y => !(ftz && isTiny fmt r) && decide (b.1 ≤ y) && decide (y ≤ b.2)
      | .zero n   => if ftz then flushedIn fmt n b.1 b.2 else decide (b.1 ≤ 0) && decide (0 ≤ b.2)
      | _         => false

/-- The results the form may give for the bits of its operand. -/
def allows (f : Form) (a : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed fmt f.ftz (fmt.decode a) r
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

/-- **What `lg2.approx` does.** The oracle is asked for the bits; if its answer is one of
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
`lg2.approx`. -/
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

end Lg2

end Instructions

end PTX
