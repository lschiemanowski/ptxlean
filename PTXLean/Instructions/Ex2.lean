module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Enclosure

/-!
# `ex2` (9.7.3.21)

```
ex2.approx{.ftz}.f32  d, a;
```

| Form | | How it was checked |
|---|---|---|
| `ex2.approx.f32`, `ex2.approx.ftz.f32`, as a set of results | defined | against an RTX 5090: both forms on the same 1,530 operands (`scripts/probes/ex2.py`), every result of the device in the set, recorded as such in `Tests/Instructions/Ex2Vectors.lean` (3,092 rows) and checked there by the kernel; all 2^32 operands, by hand (`scripts/probes/ex2-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| sources: registers of `.f32` and `.b32`, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for both forms; random programs, for registers, components and `0f` and `0d` constants (a decimal constant only in the probe) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN and a subnormal result too; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both forms |
| no `.approx`; `.ftz` twice; a rounding modifier, `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; `.f64` or another type; two types | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.approx`, `.ftz`, the type | invalid (`STRICTER`) | `ptxas` accepts every order tried (`units/9.7.3.21.marks`) |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not |
| a special register as the source | invalid | `ptxas` rejects it ("Special register argument not allowed") |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here ("Result discard mode is not allowed"), and the model follows it |
| `ex2` with a half-precision type (`.f16`, `.f16x2`, `.bf16`, `.bf16x2`) | not claimed: half-precision `ex2` (9.7.4.10), an instruction of its own, not defined yet | |

**The result.** "Raise 2 to the power a", "a fast approximation to 2^a" (the superscript is
lost in the text of the spec), and "The maximum ulp error is 2 ulp from correctly rounded
result across the full range of inputs." The spec gives a bound and not a result, so the
instruction has a set of results, `allowed`, and the oracle chooses one of them
(`writeAmong`), as for `sqrt.approx` and `rcp.approx`:

* **the table of the section** for the special operands is part of the definition, exactly:
  `-Inf` gives `+0.0`, `-0.0` and `+0.0` give `+1.0`, `+Inf` gives `+Inf`, a NaN gives a NaN
  (which NaN is the oracle's);
* **for a number `x`**, a result within two units in the last place of the correctly rounded
  `2^x`. "Correctly rounded" is read as rounded to nearest, ties to even, the default of
  IEEE 754 and of the instructions with a rounding modifier; the text does not name a mode.
  The unit is the larger of the one at the correctly rounded value and the one at the
  result (`withinUlpsOfRounded`, `Instructions/Floats.lean`): the text does not say which, and the
  larger allows more, so at a power of two four numbers below are allowed and two above.

**How the model knows the correctly rounded `2^x`** without the real numbers: `2^x` is not
rational except at an integer `x`. The model computes, in integer arithmetic, an enclosure
`lo ≤ 2^x ≤ hi` (`Enclosure.exp2`, `Instructions/Enclosure.lean`, at most `2^-88` wide
relative to `lo` on every argument the tests run), and rounds both ends to nearest
(`rounded`). Rounding is monotone, so the correctly rounded `2^x` is one of the values of
the format from `RN(lo)` to `RN(hi)`; a result is allowed if it is within two units of one
of them (`allowed` goes through the encodings between the two, which are one or two). So the
set holds every result the text allows, and, where the enclosure straddles a midpoint
between two numbers of the format, also those within two units of the other one: slightly
more than the text, on the safe side. That the enclosure holds `2^x` is not proved here; it
is the proof owed to the library over the reals (`Instructions/Enclosure.lean` says what it
is to show). Without it, the statement "every result the text allows is allowed" rests on
the checks of the enclosure against Python's `decimal` (`Tests/Instructions/Ex2Enclosure.lean`,
1,050 arguments of `exp2`) and on the probe's own reference, which agrees with the model on
every result the device gave.

**The edges**, and what the text determines there:

* `2^x` is beyond the largest number from `x = 128` on (`top`), and rounds to `+Inf`. Where
  the correctly rounded result is `+Inf`, "2 ulp from" it is read as `withinUlps` reads an
  infinity: it counts as `2^128`, the power of two above the largest number, so `+Inf` and
  the four largest numbers are within two of its units (the unit being that of `2^128`). The
  text leaves open whether a finite result is allowed there at all; the model allows these,
  which is the larger set. This is no allowance of its own at overflow: it is the rule of
  every power of two (the unit below it is half the one above, and the larger is taken), at
  the power of two `2^128` that an infinity counts as. Below 128, the largest number of the
  format, `128 - 2^-17`, gives `2^128 · (1 - 5.3 · 10^-6)`, correctly rounded `0x7f7fffa7`,
  88 numbers below the largest: `+Inf` is not allowed there.
* `2^x` is at most half the smallest subnormal number from `x = -150` down (`bottom`), and
  rounds to `+0` (at -150 exactly a tie, to the even `+0`). Within two units of `+0` are `+0`
  and the two smallest subnormal numbers, positive.
* The result has the sign of `2^x`, which is positive: no negative number and no `-0` is
  allowed, also where its magnitude is within the bound (`withinUlpsOfRounded` asks for the
  sign of the rounded value; at `x = -149`, `-2^-149` is two of its units from `2^-149`). Between -150 and -126 `2^x` is subnormal, and a unit is the smallest
  subnormal number.
* "across the full range of inputs": the bound is taken for every number, subnormal
  operands among them; without `.ftz` a subnormal `x` gives `2^x` next to 1, and the bound is
  that of 1.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
operand is a zero of its sign, and the table gives `+1.0` exactly; a result is never
subnormal, and `+0` is allowed where a subnormal number would be (`withinUlpsFtz`): so
`2^x` for `x` just below -126 gives `+0`, and `2^-126` itself the smallest normal number or
`+0`. The text does not say whether a result is flushed before or after the bound is
applied; the model flushes the allowed results, which is what the group does for `rcp`.

The instruction always asks the oracle, also where one result is allowed. A statement about
a program with `ex2` is a statement about every allowed result.

**What an RTX 5090 does.** On the operands of the probe every result is allowed; the largest
distance from the correctly rounded `2^x` is one number of the format, and the largest error
against `2^x` 1.3962 units in the last place (at `x = -126.25`, without `.ftz`).
On all 2^32 operands (`scripts/probes/ex2-exhaustive.c`, both forms, run by hand on
2026-12-08, the module assembled by `ptxas -O0`, the toolchain the model is of, and loaded as
an image; the reference for `RN(2^x)` there is the host's `exp2` in double precision, with
`exp2q` in 128-bit floating point near a midpoint) every result is allowed. Without `.ftz`,
of the 3,262,906,367 operands for which `RN(2^x)` is a normal number or `+Inf`,
3,073,860,188 results are `RN(2^x)`, 106,067,572 the number below it, 978,574 the second
number below it and 82,000,033 the number above it; of the 1,015,283,711 for which it is
subnormal or `+0`, 1,015,137,432, 140,177, 5,063 and 1,039. The largest error against `2^x`,
over every `x` with `-150 < x < 128` (where `2^x` is a number of the format or rounds to
one), is 2.055 units in the last place where `2^x` is normal (at `x = -0.0781555`), and 2.383
where it is subnormal (at `x = -126.156`): the device is within two units of the correctly
rounded result, as the text says, but not always within two units of `2^x` itself, so the
reading of "from correctly rounded result" matters. With `.ftz` the same, and every result
for which `RN(2^x)` is subnormal or `+0` is `+0`.
The model does not have the device's function: another device may have another.

**A NaN.** On the RTX 5090, with `ptxas -O0`, a NaN result is `0x7fffffff`, in the cases of
the probe and on all 2^32 operands (the exhaustive program counts the others). The model
leaves the NaN to the oracle.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `ex2` that runs, the model is run with that log as the answers, and a result the
model does not allow stops the comparison (the test runs the enclosure, compiled). So random
programs with `ex2` show that each result the device computed there is one the model allows,
and that the registers and the memory agree at the end of the program; a value overwritten
in between is not compared.

**Versions and targets.** "`ex2.f32` introduced in PTX ISA version 1.0. Explicit modifiers
`.approx` and `.ftz` introduced in PTX ISA version 1.4. For PTX ISA version 1.4 and later, the
`.approx` modifier is required. For PTX ISA versions 1.0 through 1.3, `ex2.f32` defaults to
`ex2.approx.ftz.f32`." "Supported on all target architectures." So both forms need nothing
but their type (`features`), and there is no feature row: the project's range is PTX 7.0 to
9.5, where `.approx` is required always, and the default of PTX 1.0 to 1.3 is not modelled.
Single precision on `sm_1x` "flushes subnormal inputs and results to sign-preserving zero":
that is a target below the floor of the model's semantics (`sm_70`), as for `add`.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Ex2.lean`) and by the sweep
(`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Ex2

/-- `ex2.approx.f32 dst, a`, with `.ftz` if set. The type is always `.f32`; it is kept in the
form so that the operands are read and written as for the other floating-point
instructions. -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The half-precision types of `ex2` (9.7.4.10), an instruction of its own. -/
def halfTypes : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The `ex2` of this section: one that names `.f32`, or no half-precision type. An `ex2`
that names a half-precision type and not `.f32` is half-precision `ex2` (9.7.4.10), which is
not defined yet. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "ex2" && (i.mods.contains "f32" || !i.mods.any (halfTypes.contains ·))

/-- The modifiers of `ex2` that are not a type. -/
def flags : List String := ["approx", "ftz"]

/-- The operands of the form can be read and written with its type, which is `.f32`. -/
def Form.typed (f : Form) : Bool :=
  f.t == .f32 && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `ex2.approx{.ftz}.f32`. -/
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
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "ex2: a modifier twice"
  else if !has "approx" then invalid "ex2: the modifier .approx is required"
  else if !inOrder i.mods then
    invalid "ex2: the modifiers are not in the order of the syntax: .approx, .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "ex2: not a type"
      | some t =>
        if t != .f32 then invalid "ex2: a type the instruction does not have"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "ex2: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "ex2: a guarded write to a component of a vector register"
        else .ok ⟨has "ftz", t, dst, a⟩
    | _, _ => invalid "ex2: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. `ex2.approx.f32` is "supported on all
target architectures"; `.approx` and `.ftz` are from PTX 1.4, below the versions of the
model. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The bound of the section: "The maximum ulp error is 2 ulp from correctly rounded result
across the full range of inputs." -/
def approxUlps : Nat := 2

/-- The exponent from which `2^a` is beyond the largest number of the format: `128` for
single precision. -/
def top (fmt : FloatFormat) : Int := ilog2 fmt.maxFinite + 1

/-- The exponent at and below which `2^a` is at most half the smallest subnormal number, and
rounds to nearest to `+0`: `-150` for single precision. -/
def bottom (fmt : FloatFormat) : Int := fmt.emin - fmt.manBits - 1

/-- The values of the format, rounded to nearest, of the two ends of the enclosure of `2^x`
(`Enclosure.exp2`). Rounding is monotone, so the correctly rounded `2^x` lies between them,
inclusive, given that the enclosure holds `2^x`. Beyond the format and at most half its
smallest subnormal number no enclosure is needed: there `2^x` rounds to `+Inf` and to
`+0`. -/
def rounded (fmt : FloatFormat) (x : Rat) : FVal × FVal :=
  if ((top fmt : Int) : Rat) ≤ x then (.inf false, .inf false)
  else if x ≤ ((bottom fmt : Int) : Rat) then (.zero false, .zero false)
  else
    let e := Enclosure.exp2 x
    (fmt.round .rn (.finite e.1), fmt.round .rn (.finite e.2))

/-- The results `ex2.approx` may give for a value: the table of the section for the special
operands, `+0` for `-Inf`, `+1` for a zero, `+Inf` for `+Inf`, a NaN for a NaN; and for a
number `x`, a result within two units in the last place of a value of the format between
the correctly rounded ends of the enclosure of `2^x` (`rounded`), one of which is the
correctly rounded `2^x`. With `ftz` the input is flushed, and no result is below the
smallest normal number. -/
def allowed (fmt : FloatFormat) (ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan       => r.isNaN
  | .inf true  => r == .zero false
  | .inf false => r == .inf false
  | .zero _    => r == .finite 1
  | .finite x  =>
    let c := rounded fmt x
    match fmt.encode? c.1, fmt.encode? c.2 with
    | some lo, some hi =>
      (List.range (hi + 1 - lo)).any fun i =>
        withinUlpsOfRounded fmt approxUlps ftz (fmt.decodeNat (lo + i)) r
    | _, _ => false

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

/-- **What `ex2.approx` does.** The oracle is asked for the bits; if its answer is one of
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
`ex2.approx`. -/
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

end Ex2

end Instructions

end PTX
