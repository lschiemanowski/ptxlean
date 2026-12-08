module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.DivInt

/-!
# `div`, floating point (9.7.3.8)

```
div.approx{.ftz}.f32  d, a, b;  // fast, approximate divide
div.full{.ftz}.f32    d, a, b;  // full-range approximate divide
div.rnd{.ftz}.f32     d, a, b;  // IEEE 754 compliant rounding
div.rnd.f64           d, a, b;  // IEEE 754 compliant rounding

.rnd = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `div.rnd{.ftz}.f32`, `div.rnd.f64`: the twelve rounded forms (`Mode.rounded`) | defined: the value of the operands (`valueOf`) | against an RTX 5090: each form on the same 527 pairs of operands of its type (`scripts/probes/div-float.py`), and 1,024 pairs drawn on the device for each of nine ranges of operands (six for `.f64`), each result compared with the exact one, where that is a NaN with any NaN; of the cases of the probe, those in which the instruction is executed and whose form the model defines (not those under a guard that does not hold, nor a component as destination under a guard) recorded in `Tests/Instructions/DivFloatVectors.lean` and checked there by the kernel; random programs (`lake exe instrfuzz`) |
| `div.approx{.ftz}.f32`, `div.full{.ftz}.f32`: the four approximate forms (`Mode.approx`, `Mode.full`) | defined: a set of results (`approxAllowed`, `fullAllowed`), of which the oracle chooses one | against the RTX 5090: the 527 pairs and 460 more at the edges of the range of `div.approx` for each form, and 8,192 pairs drawn on the device for each of nine ranges, each result tested against the set; recorded as above, where a row says that the device's result is allowed; random programs, where the harness answers the oracle with the device's result and tests that it is allowed |
| sources: registers of the type or of the bit-size type of its size, components of a vector register (not with `.rz`, `.rm`, `.rp`), constants `0f`, `0d` and decimal | defined | the probe, for ten forms; random programs |
| a component of a vector register as destination, without a guard (not with `.rz`, `.rm`, `.rp`) | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32` register, for seven forms; random programs (`.approx`, `.full`, `.rn`; the state at the end of a program is compared) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the value of the first component into the second, third or fourth (`docs/deviations.md`, D1; each component starts with a value of its own in the probe, so the value written shows where it came from); the first keeps its value and is refused with the others | the probe records it, for `.f32` (`.approx`, `.full` and `.rn`, with `.ftz` and without) and `.f64` (`.rn`) |
| with `.rz`, `.rm` or `.rp`, a component of a vector register as destination or as a source | invalid: `ptxas` takes none ("Parsing error near '.x'", for either type, without a guard and under a guard that holds or is negated), which is narrower than the text of the spec (`docs/deviations.md`, section 4) | `scripts/probes/instructions.sh` |
| `.approx`, `.full` or `.ftz` with `.f64`; no mode, or two of `.approx`, `.full` and a rounding modifier; a modifier twice but `.approx`; `.sat`, `.cc`, `.satfinite`, `.pred`; another type | invalid | `ptxas` rejects each; "one of `.approx`, `.full`, or `.rnd` is required" (PTX 1.4 and later) |
| `.approx` twice; the modifiers in another order than the syntax's (a mode or `.ftz` after the type, `.ftz` before the mode); the name of a device function or of the kernel as a source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them (`units/9.7.3.8.marks`); `ptxas` takes `.full` only right after the opcode. The device reads such a constant in `div.rnd.f64` as its 32 bits extended with zeros (the probe) |
| a special register as a source; the bit bucket as destination; a variable, an address | invalid | `ptxas` rejects them |

**The rounded forms** divide "with IEEE 754 compliant rounding": the exact quotient of the
two values the encodings stand for, with the rules of IEEE 754 for zeros and infinities
(`FVal.div`: a number other than zero by a zero is the infinity of the sign of the
quotient, zero by zero and an infinity by an infinity are invalid, a number by an infinity
is a zero), rounded once in the mode the instruction names (`FloatFormat.round`; without
`.ftz` that is `FloatFormat.div` of the core, `valueOf_eq_div`). That is `value`, a function
of the two operands, and the law `behaves_exec_rounded` says so. If it is a NaN the oracle
chooses which (`Instructions/Floats.lean`): "Single-precision instructions return an
unspecified NaN", and for double precision "NaN payloads are supported" without a rule
for which of two. On the RTX 5090 a single-precision NaN result is always `0x7fffffff`; a
double-precision one is the NaN operand made quiet, the first where both are, and
`0xfff8000000000000` for zero by zero and an infinity by an infinity (the probe prints
them; the vectors have them). A tie of the rounding to nearest occurs only among subnormal quotients (a quotient
of two numbers of the format that needs one bit more than the format has is not one), and
the probe has those, and quotients a little beside a tie and beside a number of the format.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero", as
`Instructions/Floats.lean` says (`flush`, `roundFtz`). Whether a result is flushed by its
exact value or after rounding does not matter for `div`: a quotient of two normal numbers
below the smallest normal number is at least one unit of the next precision below it, and
so is its rounding (the probe's `ftz_boundary`, which also runs such cases).

**The approximate forms** have a set of results and not a result, as `rcp.approx`
(`Instructions/Rcp.lean`). The oracle chooses among the results the text allows
(`writeAmong`, with `allows`), always, also where the set has one element; a statement about
a program holds for every allowed result. The Notes, sentence by sentence:

* "`div.approx.f32` implements a fast approximation to divide, computed as
  `d = a * (1/b)`. For `|b|` in `[2^-126, 2^126]`, the maximum ulp error is 2." For a number
  `a` other than zero, a result within two units in the last place of the exact `a / b`
  (`withinUlps` with 2, which says which unit, and what a zero or an infinity counts as),
  and of the sign of the quotient, a zero result the zero of that sign: the bound alone
  allows a result of the other sign next to zero (the smallest subnormal number by 2 is
  within two units of the smallest negative one), and this is read from the formula, a
  product having the sign its factors give (review round 1, finding 3). For a zero, an
  infinity or a NaN `a` the bound says nothing; the formula does: `a * c` for a number `c`
  other than zero, which `1/b` is in the range whatever its error, is the zero or the
  infinity of the sign of the quotient, or a NaN. The model takes that value.
* "For `2^126 < |b| < 2^128`, if `a` is infinity, `div.approx.f32` returns NaN, otherwise it
  returns a sign-preserving zero." These are the values, for every number of the format
  above `2^126`: a NaN for an infinite `a`, the zero of the sign of the quotient for a zero
  or a number. For a NaN `a` the text has two readings: "otherwise" a zero, read by the
  letter, and a NaN, read with "computed as `d = a * (1/b)`", where `1/b` is a zero above
  the range (which the two other cases of the sentence say) and a NaN times anything is a
  NaN. The model allows both, so a statement proved for it holds under either; the device
  gives a NaN. The reviewer of the unit reads the letter only, and would call the device's
  NaN a deviation (review rounds 1 and 2; the merger kept both readings).
* For a `b` that is a zero, an infinity or a NaN the range limits the bound and not the
  formula, and `1/b` is a definite value: of a zero the infinity of its sign, of an
  infinity the zero of its sign, of a NaN a NaN (`recipOf`). The result is `a` times it by
  IEEE 754 (`FVal.mul`): a zero or an infinity of the sign the product gives, or any NaN
  (`0 * inf` and `inf * 0` are invalid) (review round 1, finding 2).
* For a subnormal `b` (below `2^-126` and not zero) **the text says nothing**: it gives no
  bound there, and `1/b` is no definite value (it may be beyond the format or not). For a
  NaN `a` the result is a NaN whatever `1/b` is taken to be (review round 2, finding 1).
  Otherwise the oracle chooses any value of the type, but with `.ftz` no subnormal one
  (`approxAllowed`, the last case of a number `b`; with `.ftz` a subnormal `b` is a zero,
  so the case arises without it). The alternative was to refuse those operands at run
  time; any value is what "unspecified" is in the model, and a program that never divides
  by such a `b` loses nothing.
* "`div.full.f32` implements a relatively fast, full-range approximation that scales
  operands to achieve better accuracy, but is not fully IEEE 754 compliant and does not
  support rounding modifiers. The maximum ulp error is 2 across the full range of inputs."
  Within two units of the exact quotient for every pair of operands whose quotient is a
  number or a zero (`withinUlpsOf`, added to `Instructions/Floats.lean` for this): for a
  zero quotient, a zero of either sign (an error in units in the last place is no
  statement about a sign) or a number at most two units of the smallest subnormal number
  from zero; for a number beyond the largest one, as `withinUlps` measures it, an
  infinity counting as `2^128`, the group's convention for a result at the top of the
  range. A quotient that is exactly infinite by the rules of IEEE 754 (an infinity by a
  number, a number by a zero) has that infinity as its one result: a finite result is not
  within two units of it (review round 2, finding 2; in round 1 the convention covered
  these too, and allowed the four largest numbers for `1/0`). Where the quotient is no number
  (a NaN operand, `0/0`, `inf/inf`) an error in units is not defined, and "not fully IEEE
  754 compliant" does not make a NaN operand give a number: the rule of 9.7.3 holds,
  "Single-precision instructions return an unspecified NaN", and the result is any NaN
  (review round 1, finding 4). What the text leaves open is thus the sign of a zero
  result and which NaN.
* `.ftz` with an approximate form, as `Rcp.lean` has it: the inputs flushed, and no
  result subnormal, wherever the set is otherwise open too (review round 1, finding 1;
  `withinUlpsFtz`, `withinUlpsOfFtz`): the zero of the sign of the quotient is allowed
  where a subnormal result would be within the bound. ("`div.ftz.f32` flushes subnormal
  inputs and results", under the rounded forms, names `div.ftz.f32` without a mode.)

**What the RTX 5090 does**, observed and not the definition (the probe, `ptxas -O0`): every
result of every case and of every pair drawn is in the set. Where the Notes give a bound
the largest error seen, in units in the last place at the exact quotient, is 1.82 for
both forms, with `.ftz` and without (the lines "observed, not a check" of the probe, per range
of operands).
At special values both forms give what IEEE 754 gives, a NaN being `0x7fffffff`, except
where the Notes say otherwise: `div.approx` gives a zero for every number `a` above the
range, also where the quotient is a normal number (`2^127` by the number after `2^126`
gives 0), and a NaN for a NaN `a` there; below the range, by a subnormal number, it gave
what `div.full` gives on each of the 135 such pairs of the vectors, and by a zero or an
infinity the IEEE 754 value. The
model does not have these functions: another device may have others.

**The random programs** have the four approximate forms in this way: the device logs each
result, the model is run with the log as the answers of the oracle, and the harness tests
that each is allowed (`Harness/InstrFuzz.lean`, "The oracle"). So what they show of an
approximate form is that the device's results there are allowed and that the rest of the
program agrees with whichever result it was; they do not show a value the model computes.
The rounded forms are compared with the device in the state at the end of a program, so
a result a later instruction overwrites is not compared; a NaN of a register destination
is replaced at once by a fixed one (`genDivFloat`), so which NaN it was is not compared
either. The probe, which compares each result where it is written, accepts any NaN where
the section gives a NaN.

**Versions and targets.** "`div.f32` and `div.f64` introduced in PTX ISA version 1.0.
Explicit modifiers `.approx`, `.full`, `.ftz`, and rounding introduced in PTX ISA version
1.4." "`div.approx.f32` and `div.full.f32` supported on all target architectures";
"`div.rnd.f32` requires `sm_20` or higher" (`roundedFeature`); "`div.rn.f64` requires
`sm_13` or higher, or `.target map_f64_to_f32`" (the feature of `.f64`; the target option
is not in the model, `Features.lean`); "`div.{rz,rm,rp}.f64` requires `sm_20` or higher"
(`directedFeature`). Both rows from PTX 1.4. As for `rcp.approx`, `.approx`, `.full` and
`.ftz` are gated by no version: before 1.4 `div.f32` without a mode was PTX ("defaults to
`div.approx.ftz.f32`"), which the decoder refuses, as `ptxas` does; versions before 7.0 are
not what the model is for. `sm_1x`, where "`div.f32` flushes subnormal inputs and results",
is below the floor of the model's semantics (`sm_70`).

**The other instruction with this opcode.** Integer `div` (9.7.1.9, `DivInt.lean`) claims a
`div` that names an integer type or no floating-point type; this file claims every other
one (`claims`), so `div.rn.f32` is this file's and `div.u32.f32` integer `div`'s, which
says it is not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1).

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, 125 probes
with an example each in `Tests/Instructions/DivFloat.lean`, and five under integer `div` in
`Tests/Instructions/DivInt.lean`) and by the sweep (`scripts/sweep.py`); the reference of
the probe against the host's double division (20,489 pairs with a divisor other than zero;
the 38 with a zero divisor are left out and counted apart, since the host's division
raises there). The arithmetic itself is the
core's.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace DivFloat

/-- How the result is determined: rounded once in a mode, or approximate, fast
(`.approx`) or over the full range (`.full`). -/
inductive Mode where
  | rounded (rnd : RoundingMode)
  | approx
  | full
deriving DecidableEq, Repr

/-- `div.mode.t dst, a, b`, with `.ftz` if set. -/
structure Form where
  mode : Mode
  ftz  : Bool
  t    : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
deriving DecidableEq, Repr

def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

def types : List DataType := [.f32, .f64]

/-- The modifiers of floating-point `div` that are not a rounding mode or a type. -/
def flags : List String := ["approx", "full", "ftz"]

/-- The modifiers of an instruction that are neither a rounding mode nor a flag: its
types, and anything else it names. -/
def typeMods (i : LInstr) : List String :=
  i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m

/-- A `div` is this file's if integer `div` does not claim it: it names a floating-point
type and no integer type (`DivInt.claims`). -/
def claims (i : LInstr) : Bool :=
  i.opcode == "div" && !DivInt.claims i

/-- A component of a vector register. -/
def isComponent : LAtom → Bool
  | .reg _ (some _) => true
  | _               => false

/-- The operands of the form can be read and written with its type, which is one that is
defined; the approximate forms and `.ftz` are single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.t == .f32 || (!f.ftz && f.mode != .approx && f.mode != .full)) &&
    Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- The place of a modifier in the syntax of the section: `.approx`, `.full` or the rounding
modifier, then `.ftz`, then the type. -/
def rank (m : String) : Nat :=
  if m == "approx" || m == "full" || (roundings.lookup m).isSome then 0
  else if m == "ftz" then 1 else 2

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  let modes := rnds.length + (if has "approx" then 1 else 0) + (if has "full" then 1 else 0)
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "div: a modifier twice"
  else if rnds.length > 1 then invalid "div: more than one rounding modifier"
  else if modes != 1 then
    invalid "div: one of .approx, .full and a rounding modifier is required, and only one"
  else if !inOrder i.mods then
    invalid "div: the modifiers are not in the order of the syntax: .approx, .full or .rnd, .ftz, the type"
  else
    match typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "div: not a type"
      | some t =>
        if !types.contains t then invalid "div: a type floating-point div does not have"
        else if t == .f64 && (has "approx" || has "full" || has "ftz") then
          invalid "div: .approx, .full and .ftz go with single precision only"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b &&
            Sem.canRead t a && Sem.canRead t b) then
          invalid "div: an operand does not fit the type"
        else if (rnds.any (· != .rn)) && [dst, a, b].any isComponent then
          invalid "div: ptxas takes no component of a vector register with .rz, .rm or .rp"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "div: a guarded write to a component of a vector register"
        else
          let mode : Mode :=
            match rnds with
            | [rnd] => .rounded rnd
            | _     => if has "approx" then .approx else .full
          .ok ⟨mode, has "ftz", t, dst, a, b⟩
    | _, _ => invalid "div: one type and three operands, each a register or a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `div.f32` with a rounding modifier: "`div.rnd.f32` requires `sm_20` or
higher"; rounding was "introduced in PTX ISA version 1.4". -/
def roundedFeature : Feature := ⟨"div.f32 with a rounding modifier"⟩

/-- The feature of `div.f64` rounded in another mode than to nearest:
"`div.{rz,rm,rp}.f64` requires `sm_20` or higher". -/
def directedFeature : Feature := ⟨"div.f64 with .rz, .rm or .rp"⟩

/-- What the form needs to be available: its type, and for a rounded form what the spec
says of its rounding. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    match f.mode with
    | .rounded rnd =>
      if f.t == .f32 then [roundedFeature]
      else if rnd != .rn then [directedFeature]
      else []
    | _ => []

/-! ## The value of a rounded form -/

/-- What `div` with a rounding modifier gives for two values: the exact quotient, rounded
once; with `ftz` the inputs and the result flushed. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz : Bool) (a b : FVal) : FVal :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  roundFtz fmt rnd ftz ((input a).div (input b))

/-! ## The results of the approximate forms -/

/-- The ends of the range of the divisor in which `div.approx.f32` is within its bound:
"for `|b|` in `[2^-126, 2^126]`". -/
def approxLow : Rat := pow2 (-126)
def approxHigh : Rat := pow2 126

/-- The reciprocal `1/b` where it is a definite value without a bound: of a zero the
infinity of its sign, of an infinity the zero of its sign, of a NaN a NaN. -/
def recipOf : FVal → FVal
  | .zero neg => .inf neg
  | .inf neg  => .zero neg
  | _         => .nan

/-- The results `div.approx` may give for two values, read from "computed as
`d = a * (1/b)`" and the bound. With `ftz` the inputs are flushed, and a result is not
subnormal.

* `|b|` in `[2^-126, 2^126]`: for a number `a` other than zero, a result of the sign of
  the quotient (a product of two factors has the sign their signs give) within two units
  in the last place of the exact `a / b`; for a zero, an infinity or a NaN, what `a * c` is
  for every number `c` other than zero: the zero or the infinity of the sign of the
  quotient, or a NaN.
* `2^126 < |b|` (and `< 2^128`, which every number of the format is): for an infinite `a`
  a NaN; for a zero or a number, the zero of the sign of the quotient; for a NaN either a
  NaN or a zero, the two readings of the text (header).
* `b` a zero, an infinity or a NaN: `1/b` is a definite value (`recipOf`), and the result
  is `a` times it by IEEE 754 (`FVal.mul`): a zero or an infinity of the sign it gives, or
  any NaN.
* `b` subnormal: neither a bound nor a definite reciprocal; for a NaN `a` a NaN (a NaN
  times anything is one), and otherwise every result, but with `ftz` no subnormal one (with
  `ftz` a subnormal `b` is a zero, so this is reached without it). -/
def approxAllowed (fmt : FloatFormat) (ftz : Bool) (a b r : FVal) : Bool :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  match input b with
  | .finite y =>
    if approxLow ≤ y.abs ∧ y.abs ≤ approxHigh then
      match input a with
      | .finite x =>
        r.isNeg == decide (x / y < 0) &&
          (if ftz then withinUlpsFtz fmt 2 (x / y) r else withinUlps fmt 2 (x / y) r)
      | .zero neg => r == .zero (neg != decide (y < 0))
      | .inf neg  => r == .inf (neg != decide (y < 0))
      | .nan      => r.isNaN
    else if approxHigh < y.abs then
      match input a with
      | .inf _ => r.isNaN
      | .nan   => r.isNaN || r == .zero false || r == .zero true
      | v      => r == .zero (v.isNeg != decide (y < 0))
    else
      match input a with
      | .nan => r.isNaN
      | _    => !ftz || !isTiny fmt r
  | v =>
    let p := (input a).mul (recipOf v)
    if p.isNaN then r.isNaN else r == p

/-- The results `div.full` may give for two values: within two units in the last place of
the exact quotient where that is a number or a zero (`withinUlpsOf`; a number beyond the
largest one is measured as `withinUlps` does); where the quotient is an infinity by the
rules of IEEE 754 (an infinity by a number, a number by a zero), that infinity, since a
finite result is within no number of units of it; where the quotient is no number (a NaN
operand, zero by zero, an infinity by an infinity) any NaN, the rule of 9.7.3
("Single-precision instructions return an unspecified NaN"). With `ftz` the inputs are
flushed, and a result is not subnormal. -/
def fullAllowed (fmt : FloatFormat) (ftz : Bool) (a b r : FVal) : Bool :=
  let input (v : FVal) : FVal := if ftz then flush fmt v else v
  match (input a).div (input b) with
  | .nan     => r.isNaN
  | .inf neg => r == .inf neg
  | v        => if ftz then withinUlpsOfFtz fmt 2 v r else withinUlpsOf fmt 2 v r

/-- The results a form may give for two values: for a rounded form its value, any NaN for
a NaN; for an approximate one those `approxAllowed` and `fullAllowed` allow. -/
def allowed (fmt : FloatFormat) (mode : Mode) (ftz : Bool) (a b r : FVal) : Bool :=
  match mode with
  | .rounded rnd =>
    let v := valueOf fmt rnd ftz a b
    if v.isNaN then r.isNaN else r == v
  | .approx => approxAllowed fmt ftz a b r
  | .full   => fullAllowed fmt ftz a b r

/-- The value of a rounded form for the bits of its operands; a NaN stands for whichever
NaN the oracle chooses. -/
def value (f : Form) (rnd : RoundingMode) (a b : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt rnd f.ftz (fmt.decode a) (fmt.decode b)
  | none     => .nan

/-- The results the form may give for the bits of its operands. -/
def allows (f : Form) (a b : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed fmt f.mode f.ftz (fmt.decode a) (fmt.decode b) r
  | none     => false

/-- Write the result for two operands: the value of a rounded form, or for an approximate
one a result the oracle chooses among those allowed. -/
def result (f : Form) (a b : BitVec f.t.width) : Prog Eff Unit :=
  match f.mode with
  | .rounded rnd => writeFloat f.t f.dst (value f rnd a b)
  | _            => writeAmong f.t f.dst (allows f a b)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (result f a b).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The value of a rounded form is the exact quotient rounded once (`FloatFormat.div` of the
core), without `.ftz`. -/
theorem valueOf_eq_div (fmt : FloatFormat) (rnd : RoundingMode) (a b : FVal) :
    valueOf fmt rnd false a b = fmt.div rnd a b := by
  simp [valueOf, roundFtz, FloatFormat.div]

/-- A result a rounded form allows is its value, or for a NaN a NaN. -/
theorem allowed_rounded {fmt : FloatFormat} {rnd : RoundingMode} {ftz : Bool} {a b r : FVal}
    (h : allowed fmt (.rounded rnd) ftz a b r = true) :
    r = valueOf fmt rnd ftz a b ∨ (valueOf fmt rnd ftz a b = .nan ∧ r = .nan) := by
  unfold allowed at h
  simp only at h
  split at h
  · next hv =>
    right
    refine ⟨?_, ?_⟩
    · cases hvv : valueOf fmt rnd ftz a b <;> simp_all [FVal.isNaN]
    · cases r <;> simp_all [FVal.isNaN]
  · left; exact (beq_iff_eq.mp h)

/-! ## What executing it does

A rounded form behaves like the other rounded instructions: the destination is set to the
encoding of `value`, or for a NaN to the answer of the oracle. An approximate form always
asks: the destination is set to the answer, if `allows` allows it, and an answer that is not
allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What a rounded `div` does, for a result that is not a NaN.** If the sources read as
`x` and `y`, the destination can be written, and the value has the encoding `n`, the
program has one behaviour: the destination is set to `n`, nothing else changes, and control
goes on. -/
theorem behaves_exec_rounded {s : Exec} (f : Form) {rnd : RoundingMode} {fmt : FloatFormat}
    {x y : BitVec f.t.width} {n : Nat} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f rnd x y ≠ .nan) (hn : fmt.encode? (value f rnd x y) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  rw [hm]
  rw [behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What a rounded `div` does, for a NaN.** The oracle is asked for the bits; if its
answer is a NaN of the type, the destination is set to it, the answer is used up, and
control goes on. -/
theorem behaves_exec_rounded_nan {s s' : Exec} (f : Form) {rnd : RoundingMode}
    {fmt : FloatFormat} {x y bits : BitVec f.t.width} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f rnd x y = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  rw [hm]
  simp only
  rw [hv, behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour of a rounded
`div`. -/
theorem not_behaves_exec_rounded_nan {s s' : Exec} (f : Form) {rnd : RoundingMode}
    {fmt : FloatFormat} {x y bits : BitVec f.t.width} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hv : value f rnd x y = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  rw [hm]
  simp only
  rw [hv]
  exact not_behaves_writeFloat_nan_bind hf hask hnan _ out

/-- **What `div.approx` and `div.full` do.** The oracle is asked for the bits; if its answer
is one of the results allowed for the operands, the program has one behaviour: the
destination is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_approx {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hm : ∀ rnd, f.mode ≠ .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x y (fmt.decode bits) = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  split
  · next rnd h => exact absurd h (hm rnd)
  · rw [behaves_writeAmong_bind hf hask hok hw]
    exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operands is no behaviour of
`div.approx` and `div.full`. -/
theorem not_behaves_exec_approx {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hm : ∀ rnd, f.mode ≠ .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x y (fmt.decode bits) = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  split
  · next rnd h => exact absurd h (hm rnd)
  · exact not_behaves_writeAmong_bind hf hask hok _ out

end Laws

end DivFloat

end Instructions

end PTX
