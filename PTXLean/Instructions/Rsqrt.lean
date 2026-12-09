module

public import PTXLean.Instructions.Floats

/-!
# `rsqrt` (9.7.3.16)

```
rsqrt.approx{.ftz}.f32  d, a;
rsqrt.approx.f64        d, a;
```

| Form | | How it was checked |
|---|---|---|
| `rsqrt.approx.f32`, `rsqrt.approx.ftz.f32` | defined, as a set of results (`allowed`) | against an RTX 5090: every result of the device is in the set, on the same 132 operands of each form and the kinds of operand below (`scripts/probes/rsqrt.py`), recorded as such in `Tests/Instructions/RsqrtVectors.lean` (2,437 rows for the three forms) and checked there by the kernel; all 2^32 operands, by hand (`scripts/probes/rsqrt-exhaustive.c`); random programs (`lake exe instrfuzz`), where the oracle is answered with the device's result |
| `rsqrt.approx.f64` | defined, as a set of results: the table of the section, and for a positive finite number any positive finite result. The section gives no bound, so the model gives no error bound for this form | the same probe, on 132 operands and 2,000 more positive ones, recorded in `Tests/Instructions/RsqrtVectors.lean`; 2^28 positive operands by hand, as an observation (`scripts/probes/rsqrt-exhaustive.c`); random programs |
| sources: registers of the type or of the bit-size type of its size, components of a vector register (`.v2`, and `.v4` for `.f32`), constants `0f`, `0d` and decimal | defined | the probe, for each of the three forms; random programs, without decimal constants (the fuzzer writes a floating-point constant as `0f` or `0d` only; the decimal spelling is covered by the probe alone) and with components for `.f32` only (the fuzzer's vector register is `.v4 .b32`) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2` for each form, `.z` and `.w` of a `.v4 .f32`, each component starting with a value of its own, and with a NaN and an infinity as result too; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the destination (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the three forms |
| `rsqrt.approx.ftz.f64` | not defined yet | it is section 9.7.3.17, an instruction of its own |
| no `.approx`; a rounding modifier; `.ftz` twice; `.sat`, `.full`, `.relu`, `.cc`; another type, or two | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.approx`, `.ftz`, the type | invalid (`STRICTER`) | `ptxas` accepts every order tried (`units/9.7.3.16.marks`) |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not. The device reads such a constant in `rsqrt.approx.f64` as its 32 bits extended with zeros (the probe) |
| a special register as the source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` rejects it ("Result discard mode is not allowed"); it is narrower than the text here, and the model follows it |

**Every form is approximate.** "Compute 1/sqrt(a) and store the result in d." "rsqrt.approx
implements an approximation to the reciprocal square root." The spec gives a bound and not a
result, so the instruction has a set of results, `allowed`, and the oracle chooses one of
them, as for `sqrt.approx` and `rcp.approx` (`Instructions/Sqrt.lean`, `Instructions/Rcp.lean`).
The instruction always asks the oracle, also where one result is allowed. A statement about a
program with `rsqrt` is a statement about every allowed result.

**The table of the section** for special operands is part of the definition: `-Inf` gives a
NaN, a negative normal number a NaN, `-0` gives `-Inf`, `+0` gives `+Inf`, `+Inf` gives `+0`,
a NaN a NaN. Where it gives an infinity or a zero, that is the one result allowed; where it
gives a NaN, any NaN is (the oracle's choice, `Instructions/Floats.lean`). The table has no row
for a negative subnormal number; it is a negative number, whose square root is not real, and
the model gives a NaN for it, as for a negative normal number.

**The bound of `.f32`.** "The maximum relative error for rsqrt.f32 over the entire positive
finite floating-point range is 2-22.9." The text of the spec lost the superscript; its HTML
has `2<sup>-22.9</sup>`, so the bound is `2^-22.9`: read as `2 - 22.9`, a negative bound,
nothing would be allowed; and `2^-22.9` sits beside the `2^-23` of `sqrt.approx.f32` in the
section before. `2^-22.9 = 2^0.1 * 2^-23` is irrational (`2^0.1 = 1.0717734625...`), and the
library has the rationals only. So the model takes the rational
`approxBound = 1.071773462537 * 2^-23` (`1071773462537 / 10^12 * 2^-23`): `2^0.1` rounded up at
the twelfth decimal. It is not below `2^-22.9`, so the model admits no less than the spec:
`1.071773462537^10 ≥ 2`; and it is the least of twelve decimals that is not, so it admits
little more: `1.071773462536^10 < 2` (`Tests/Instructions/Rsqrt.lean` checks both by the
kernel). It is larger than `2^-22.9` by the factor `1.071773462537 / 2^0.1 = 1 + 6.6 * 10^-13`,
about `8 * 10^-20` in absolute terms. (A first version took `1.07178 * 2^-23`, which the review
found needlessly wide.)

**The test without real numbers.** The exact value `1/√x` is irrational in general. For
`x > 0` and a positive result `r`, `|r - 1/√x| ≤ e/√x` holds exactly when `|r √x - 1| ≤ e`,
that is `1 - e ≤ r √x ≤ 1 + e`, and since all three are positive (for `e < 1`), squaring keeps
the order: `(1 - e)^2 ≤ r^2 x ≤ (1 + e)^2`, a statement about rationals. The model says it with
the test of `sqrt.approx`, `withinRel` (`Instructions/Floats.lean`), and the cut of `1/√x`,
`recipRootCut`: a rational `p ≥ 0` is below `1/√x` exactly if `p^2 x < 1`. `withinRel` asks
`r / (1 + e) ≤ 1/√x ≤ r / (1 - e)`, which is the same: squared, `r^2 x ≤ (1 + e)^2` and
`(1 - e)^2 ≤ r^2 x`. A zero, an infinity, a negative number and a NaN are never within the
bound of a positive exact value (`withinRel` says so for each).

**The range of the bound.** It is for "the entire positive finite floating-point range", which
holds the subnormal numbers: without `.ftz` the bound is taken for a subnormal operand too.
What the text leaves open: whether "positive finite range" was meant to hold the subnormal
numbers, and what a negative subnormal number gives (the model: a NaN, as above). No result of
`.f32` is subnormal or beyond the format: for a positive number of single precision `1/√x` lies
between `2^-64` and `2^74.5`, and a result within the bound is near it.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal operand
is a zero of its sign, whose result is the infinity of that sign (the table). A result is never
subnormal (above), so there is nothing to flush in it.

**`rsqrt.approx.f64`.** The section bounds the error for `.f32` only: "The maximum relative
error for rsqrt.f32 [...]". For `.f64` it says only that `rsqrt.approx` "implements an
approximation to the reciprocal square root" and that "rsqrt.approx.f64 is emulated in
software and is relatively slow". The accuracy is left unspecified, and what the spec leaves
unspecified is an answer of the oracle. What the section does say is that the result
approximates `1/√x`, which for a positive finite `x` of double precision is a positive number
between `2^-512` and `2^537`, well inside the range of the format. So for a positive finite
operand the result is any positive finite number the oracle picks: not a NaN, not an infinity,
not a zero, not negative (`bound? .f64 = none`; `allowed_none_pos`). Nothing more is asked: no
bound is invented. The table of special operands is not restricted to a type, so it holds for
`.f64` too. **So the model gives a proof about a kernel no error bound for
`rsqrt.approx.f64`**: a proof that uses it has nothing to stand on, and should use
`sqrt.rn.f64` and `rcp.rn.f64` or `div.rn.f64` instead, whose results the model gives exactly
(rounded once, to nearest). What an RTX 5090 does, as an observation that is not part of the
model: the largest relative error among the operands of the probe is `0.5000 * 2^-52`, and on
2^28 positive operands (`scripts/probes/rsqrt-exhaustive.c`) `0.508 * 2^-52`; see below.
(Decided by the merger of the unit. A first version allowed any result that is not a NaN,
`+Inf`, a zero and a negative number among them; the review found that wider than the section,
which asks for an approximation of a positive finite number.)

**Subnormal numbers** "sm_20+: By default, subnormal numbers are supported"; "sm_1x:
`rsqrt.f64` supports subnormal numbers. `rsqrt.f32` flushes subnormal inputs and results to
sign-preserving zero." `sm_1x` is a target below the floor of the model's semantics (`sm_70`),
as for `add`. "Note that rsqrt.approx.f64 is emulated in software and is relatively slow":
nothing of the result.

**What an RTX 5090 does.** Every result the probe saw is allowed. On all 2^32 operands
(`scripts/probes/rsqrt-exhaustive.c`, with and without `.ftz`, run by hand on 2026-12-08 and
again with the bound of twelve decimals; the
module assembled by `ptxas -O0`, the toolchain the model is of, and loaded as an image, so
this is of that module and of nothing else) every single-precision result is allowed. The
largest relative error is `1.045795 * 2^-23`, 0.976 of `approxBound` and of `2^-22.9`
(at the subnormal operand `0x00000041` without `.ftz`, and at `0x01020000` with it). Of the
2,139,095,039 positive finite operands without `.ftz`, 1,675,780,935 give `1/√x` rounded to
nearest (decided exactly, in integers), 298,845,300 the number below it, 164,467,786 the number
above it, 1,018 the second number below it, none the second number above it, and none
another number (the program counts each apart). For double precision the same program ran
2^28 positive finite operands of pseudo-random bits: every result is a positive finite
number, as the model asks, and, as an observation, within `0.508 * 2^-52` of `1/√x`,
268,302,083 of them `1/√x` rounded to nearest (decided exactly), 124,175 the number below and
9,198 the number above, none another. (A first count took the host's `1/sqrt` in
`long double` rounded to a double as the rounded value; that rounds twice, and was wrong for
67,671 of these operands.) The model does not have these functions: another device may have another.

**A NaN.** On the RTX 5090, with `ptxas -O0`, a single-precision NaN result is `0x7fffffff`:
in the cases of the probe, and on all 2^32 operands (the exhaustive program counts the
others: none). A double-precision one is, for a NaN operand, that NaN made quiet, and for
`-Inf` or a negative number `0xfff8000000000000` (the probe prints them). The model leaves
the NaN to the oracle.

**What the random programs show.** The harness of the fuzzer answers the oracle as the device
does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result of every
`rsqrt` that runs, the model is run with that log as the answers, and a result the model does
not allow stops the comparison. So random programs with `rsqrt` show that each result the
device computed there is one the model allows, and that the registers and the memory agree at
the end of the program; a value overwritten in between is not compared.

**Versions and targets.** "rsqrt.f32 and rsqrt.f64 were introduced in PTX ISA version 1.0.
Explicit modifiers .approx and .ftz were introduced in PTX ISA version 1.4. For PTX ISA version
1.4 and later, the .approx modifier is required. For PTX ISA versions 1.0 through 1.3,
rsqrt.f32 defaults to rsqrt.approx.ftz.f32, and rsqrt.f64 defaults to rsqrt.approx.f64."
"rsqrt.f32 supported on all target architectures. rsqrt.f64 requires sm_13 or higher." The
project's range is PTX 7.0 to 9.5, so `.approx` is required always, and the defaults of PTX
1.0 to 1.3 are not modelled; `.f64` needs `sm_13`, which is what the type `.f64` needs
already. So a form needs nothing but its type, and there are no feature rows.

**`rsqrt.approx.ftz.f64`** is section 9.7.3.17, an instruction of its own with another
result (the upper word of the operand only, the lower word of the result zero): it is valid
PTX, and decodes as not defined yet, for the unit of that section.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Rsqrt.lean`) and by the sweep
(`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Rsqrt

/-- `rsqrt.approx.t dst, a`, with `.ftz` if set. -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

def types : List DataType := [.f32, .f64]

/-- The modifiers of `rsqrt` that are not a type. -/
def flags : List String := ["approx", "ftz"]

/-- The operands of the form can be read and written with its type, which is one that is
defined; `.ftz` is single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (!f.ftz || f.t == .f32) && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `rsqrt.approx{.ftz}.f32`,
`rsqrt.approx.f64`: `.approx`, `.ftz`, then the type. -/
def rank (m : String) : Nat :=
  if m == "approx" then 0 else if m == "ftz" then 1 else 2

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

`rsqrt.approx.ftz.f64` is the instruction of section 9.7.3.17, not defined yet. A component of
a vector register as destination is defined without a guard. Under a guard it is not: where
the guard does not hold the device writes the first component into the others
(`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "rsqrt: a modifier twice"
  else if !has "approx" then invalid "rsqrt: .approx is required"
  else if !inOrder i.mods then
    invalid "rsqrt: the modifiers are not in the order of the syntax: .approx, .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "rsqrt: not a type"
      | some t =>
        if !types.contains t then invalid "rsqrt: a type the instruction does not have"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "rsqrt: an operand does not fit the type"
        else if t == .f64 && has "ftz" then unsupported "rsqrt.approx.ftz.f64: not defined yet"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "rsqrt: a guarded write to a component of a vector register"
        else .ok ⟨has "ftz", t, dst, a⟩
    | _, _ => invalid "rsqrt: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type ("rsqrt.f64 requires sm_13 or higher",
which is what `.f64` needs). -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The relative error `rsqrt.approx.f32` may have: `1.071773462537 * 2^-23`, the least rational
of twelve decimals not below `2^-22.9`. -/
def approxBound : Rat := 1071773462537 / 1000000000000 * pow2 (-23)

/-- The cut of `1/√x`, for `x > 0`: a rational `p` that is not negative is below `1/√x`
exactly if `p * p * x` is below 1. -/
def recipRootCut (x : Rat) (p : Rat) : Ordering :=
  if p * p * x < 1 then .lt else if p * p * x = 1 then .eq else .gt

/-- The bound of a type: `approxBound` for single precision; none for double precision,
for which the section gives none. -/
def bound? (t : DataType) : Option Rat := if t == .f32 then some approxBound else none

/-- The results `rsqrt.approx` may give for a value: a NaN for a NaN, for `-Inf` and for a
negative number; `+0` for `+Inf`; the infinity of its sign for a zero; and for a positive
number `x` a result within the relative error `e` of `1/√x` if the bound is `some e`, and with
`none` any positive finite result. With `ftz` the input is flushed. -/
def allowed (fmt : FloatFormat) (e : Option Rat) (ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan       => r.isNaN
  | .inf false => r == .zero false
  | .inf true  => r.isNaN
  | .zero neg  => r == .inf neg
  | .finite x  =>
    if x < 0 then r.isNaN
    else match e with
      | some e => withinRel fmt e false (recipRootCut x) r
      | none   => match r with
        | .finite y => decide (0 < y)
        | _         => false

/-- **Without a bound, the result is still a positive finite number.** For a positive finite
operand, a result `allowed` gives with no bound (`rsqrt.approx.f64`) is a positive finite
number: the section says it approximates `1/√x`, and nothing more. -/
theorem allowed_none_pos {fmt : FloatFormat} {x : Rat} {r : FVal} (hx : 0 < x)
    (h : allowed fmt none false (.finite x) r = true) : ∃ y, r = .finite y ∧ 0 < y := by
  have hn : ¬ x < 0 := Rat.not_lt.mpr (Rat.le_of_lt hx)
  simp only [allowed, Bool.false_eq_true, ite_false, hn] at h
  cases r with
  | finite y => exact ⟨y, rfl, of_decide_eq_true h⟩
  | _ => cases h

/-- The results the form may give for the bits of its operand. -/
def allows (f : Form) (a : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed fmt (bound? f.t) f.ftz (fmt.decode a) r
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

The destination is set to the answer of the oracle, if `allows` allows it, and an answer that
is not allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `rsqrt` does.** The oracle is asked for the bits; if its answer is one of the
results allowed for the operand, the program has one behaviour: the destination is set to the
answer, the answer is used up, and control goes on. -/
theorem behaves_exec {s s' : Exec} (f : Form) {fmt : FloatFormat} {x bits : BitVec f.t.width}
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hw : Interp.Writes d id f.t f.dst s) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [behaves_writeAmong_bind hf hask hok hw]
  exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operand is no behaviour of `rsqrt`. -/
theorem not_behaves_exec {s s' : Exec} (f : Form) {fmt : FloatFormat} {x bits : BitVec f.t.width}
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  exact not_behaves_writeAmong_bind hf hask hok _ out

end Laws

end Rsqrt

end Instructions

end PTX
