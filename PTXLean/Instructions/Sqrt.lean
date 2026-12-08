module

public import PTXLean.Instructions.Floats

/-!
# `sqrt` (9.7.3.15)

```
sqrt.approx{.ftz}.f32  d, a; // fast, approximate square root
sqrt.rnd{.ftz}.f32     d, a; // IEEE 754 compliant rounding
sqrt.rnd.f64           d, a; // IEEE 754 compliant rounding

.rnd = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `sqrt.rnd{.ftz}.f32`: the eight forms with a rounding modifier (`Mode.rounded`) | defined | against an RTX 5090: each form on the same 132 operands (`scripts/probes/sqrt.py`), the results recorded in `Tests/Instructions/SqrtVectors.lean` (1,922 rows for the fourteen forms) and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `sqrt.rnd.f64`: four forms | defined | the same, on 132 double-precision operands |
| `sqrt.approx{.ftz}.f32`: two forms (`Mode.approx`) | defined, as a set of results | the probe: every result of the device is in the set, on the same 132 operands and the kinds of operand below, recorded as such in `Tests/Instructions/SqrtVectors.lean`; all 2^32 operands, by hand (`scripts/probes/sqrt-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for six forms (both approximate ones, `sqrt.rn.f32`, `sqrt.rp.ftz.f32`, `sqrt.rn.f64`, `sqrt.rm.f64`, the last without components); random programs |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN result too; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for five forms |
| `sqrt.{rz,rm,rp}.f64` with a component of a vector register as destination or as source | invalid | `ptxas` rejects it ("Parsing error near '.x'"); it treats these three forms as a call. The text of the spec does not exclude it; the model follows `ptxas` (`docs/deviations.md`, section 4) |
| `.approx` or `.ftz` with `.f64`; neither `.approx` nor a rounding modifier, or both; `.rna`; `.ftz` twice; two rounding modifiers; `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; another type | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.approx` or `.rnd`, `.ftz`, the type | invalid (`STRICTER`) | `ptxas` accepts every order tried (`units/9.7.3.15.marks`) |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not. The device reads such a constant in `sqrt.rnd.f64` as its 32 bits extended with zeros (the probe) |
| a special register as the source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

**With a rounding modifier** the result is the square root of the value the encoding stands
for, rounded once in the mode the instruction names: `FloatFormat.sqrt` of the core. That is
`value`, a function of the operand with no part in the machine, so a statement about the
error of a rounded `sqrt` is a statement about it. If it is a NaN, the oracle chooses which
(`Instructions/Floats.lean`).

*Why the core's result is the correctly rounded root.* A root is not rational in general,
so the core rounds a stand-in (`FloatFormat.sqrtStandIn`): with the integer square root `s`
of the operand scaled by `4^k` (`isqrt`, proved to be the integer square root:
`isqrt_spec`), the root lies in `[s * 2^-k, (s + 1) * 2^-k)`, and `k` is chosen so that
`2^-k` is below a quarter of the unit in the last place of the root, so the open interval
holds no number of the format and no midpoint between two of them; the stand-in is the root
itself where `s * s` is the scaled operand, and otherwise the midpoint of the interval, which
lies on the same side of every number and every midpoint as the root, so every mode rounds
the two alike. The core does not prove this last step as a theorem: it is the argument of
its comment (`PTXLean/Core/Float/Round.lean`), and the core's `sqrt` was compared with an
RTX 5090 in all four modes, single and double precision (`Tests/Core/FloatGpu.lean`), and is
compared again here (`scripts/probes/sqrt.py`, with a reference that computes the root with
integer square roots and nothing of the model).

**The table of the section** for special operands is part of the definition: `-Inf` gives
a NaN, a negative normal number a NaN, `-0` gives `-0`, `+0` gives `+0`, `+Inf` gives
`+Inf`, a NaN a NaN. The table has no row for a negative subnormal number; it is a negative
number with no square root, and IEEE 754 (5.4.1, `squareRoot`, "invalid operation" for an
operand less than zero), which the rounded forms are "compliant" with, gives a NaN. So does
the model, for the rounded and the approximate forms, and so does the device (the probe).
`FloatFormat.sqrt` has the table: a zero keeps its sign, a negative number and `-Inf` give
a NaN.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
operand is a zero of its sign, whose root is that zero. A result is never subnormal: the
root of the smallest subnormal number `2^-149` is `2^-74.5`, far above the smallest normal
number `2^-126`, and a root lies between 1 and its operand. So `.ftz` has nothing to flush in
a result, and the model flushes the input only.

**`sqrt.approx.f32`** "implements a fast approximation to square root. The maximum relative
error over the entire positive finite floating-point range is 2^-23." (The text of the spec
has "2-23"; its HTML has `2<sup>-23</sup>`, and a relative error of 2 would allow nearly
anything, so the bound is `2^-23`, `approxBound`.) The spec gives a bound and not a result,
so the instruction has a set of results, `allowed`, and the oracle chooses one of them, as
for `rcp.approx` (`Instructions/Rcp.lean`):

* for the special operands, the table: a NaN for a NaN, `-Inf` and a negative number that is
  not zero, `+Inf` for `+Inf`, the zero itself for a zero;
* for a positive number, a result within the relative error `2^-23` of the exact root
  (`withinRel` with `rootCut`, `Instructions/Floats.lean`): `|r - √x| ≤ 2^-23 * √x`, tested
  exactly in rationals as `r / (1 + 2^-23) ≤ √x ≤ r / (1 - 2^-23)`, by squaring.

The bound is on "the entire positive finite floating-point range", which holds the subnormal
numbers: without `.ftz` the bound is taken for a subnormal operand too. What the text leaves
open: whether "positive finite range" was meant to hold the subnormal numbers, and what a
negative subnormal number gives (the model: a NaN, as above). No result can be subnormal,
with `.ftz` or without, because a result within the bound of the root of a positive number of
the format is above `2^-75`. With `.ftz` a subnormal operand is a zero, and its root is that
zero.

The instruction always asks the oracle, also where one result is allowed. A statement about
a program with `sqrt.approx` is a statement about every allowed result. What an RTX 5090 does: every result
the probe saw is allowed, the largest relative error among its operands being 0.73 of the
bound; on all 2^32 operands (`scripts/probes/sqrt-exhaustive.c`, with and without `.ftz`,
run by hand on 2026-12-08) every result is allowed (that program hands the text of the module to the driver, which
compiles it with its own settings, not with `ptxas -O0`, the toolchain the model is of: it
shows what the driver's compiler gives for every operand, and the probe what `-O0` gives on
its smaller set), the largest relative error is
0.839 of the bound (at the subnormal operand `0x0021202a` without `.ftz`, and at
`0x008480a8` with it), and of the 2,139,095,039 positive finite operands without `.ftz`
1,778,281,860 give the correctly rounded root, 331,824,969 the number below it and 28,988,210
the number above it. The model does not have that function: another device may have
another.

**A NaN.** On the RTX 5090, in the cases of the probe and of its recorded results (`ptxas -O0`),
a single-precision NaN result is `0x7fffffff`; the check of all operands tests only that a NaN
is a NaN. A
double-precision one is, for a NaN operand, that NaN made quiet, and for `-Inf` or a negative
number `0xfff8000000000000` (the probe prints them). The model leaves the NaN to the oracle.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `sqrt.approx` that runs, the model is run with that log as the answers, and a
result the model does not allow stops the comparison. So random programs with
`sqrt.approx` show that each result the device computed there is one the model allows, and
that the registers and the memory agree at the end of the program; a value overwritten in
between is not compared. A NaN of a rounded form in a
register is replaced at once by a fixed NaN, and in a component the harness answers with
`0x7fffffff`.

**Versions and targets.** "`sqrt.f32` and `sqrt.f64` introduced in PTX ISA version 1.0.
`sqrt.rn.f64` and explicit modifiers `.approx` and `.ftz` were introduced in PTX ISA version
1.4. General rounding modifiers were added in PTX ISA version 2.0." "`sqrt.approx.f32`
supported on all target architectures. `sqrt.rnd.f32` requires `sm_20` or higher.
`sqrt.rn.f64` requires `sm_13` or higher, or `.target map_f64_to_f32`.
`sqrt.{rz,rm,rp}.f64` requires `sm_20` or higher." So `sqrt.rnd.f32` names
`roundedFeature` and `sqrt.{rz,rm,rp}.f64` `directedFeature`, both PTX 2.0 and `sm_20`
(`Instructions/Features.lean`); `sqrt.rn.f64` needs what `.f64` needs (`sm_13`), and
`sqrt.approx.f32` nothing but its type. "For PTX ISA version 1.4 and later, one of `.approx`
or `.rnd` is required"; the project's range is PTX 7.0 to 9.5, so the decoder requires one
always, and the defaults of PTX 1.0 to 1.3 are not modelled. Single precision on `sm_1x`
"flushes subnormal inputs and results to sign-preserving zero": that is a target below the
floor of the model's semantics (`sm_70`), as for `add`. `map_f64_to_f32` is not modelled
(`Instructions/Features.lean`).

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Sqrt.lean`) and by the sweep
(`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Sqrt

/-- How the result is determined: rounded in a mode, or approximate. -/
inductive Mode where
  | rounded (rnd : RoundingMode)
  | approx
deriving DecidableEq, Repr

/-- `sqrt.rnd.t dst, a` or `sqrt.approx.t dst, a`, with `.ftz` if set. -/
structure Form where
  mode : Mode
  ftz  : Bool
  t    : DataType
  dst  : LAtom
  a    : LAtom
deriving DecidableEq, Repr

def roundings : List (String × RoundingMode) :=
  [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

def types : List DataType := [.f32, .f64]

/-- The modifiers of `sqrt` that are not a rounding mode or a type. -/
def flags : List String := ["approx", "ftz"]

/-- The operands of the form can be read and written with its type, which is one that is
defined; the approximate form and `.ftz` are single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.mode != .approx || f.t == .f32) && (!f.ftz || f.t == .f32) &&
    Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `sqrt.approx{.ftz}.f32`,
`sqrt.rnd{.ftz}.f32`, `sqrt.rnd.f64`: `.approx` or the rounding modifier, `.ftz`, then the
type. -/
def rank (m : String) : Nat :=
  if m == "approx" || (roundings.lookup m).isSome then 0 else if m == "ftz" then 1 else 2

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

A component of a vector register as destination is defined without a guard. Under a guard
it is not: where the guard does not hold the device writes the first component into the
others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  let names := i.mods.filter fun m => (roundings.lookup m).isNone && !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "sqrt: a modifier twice"
  else if rnds.length > 1 then invalid "sqrt: more than one rounding modifier"
  else if has "approx" == !rnds.isEmpty then
    invalid "sqrt: one of .approx and a rounding modifier is required"
  else if !inOrder i.mods then
    invalid "sqrt: the modifiers are not in the order of the syntax: .approx or .rnd, .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "sqrt: not a type"
      | some t =>
        if !types.contains t then invalid "sqrt: a type the instruction does not have"
        else if t == .f64 && (has "ftz" || has "approx") then
          invalid "sqrt: .approx and .ftz apply only to single precision"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "sqrt: an operand does not fit the type"
        -- `ptxas` takes no component of a vector register in `sqrt.{rz,rm,rp}.f64`, as
        -- destination or as source ("Parsing error near '.x'"), which it treats as a call.
        else if t == .f64 && rnds != [.rn] && !(Sem.guardSafe dst && Sem.guardSafe a) then
          invalid "sqrt.{rz,rm,rp}.f64: ptxas takes no component of a vector register"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "sqrt: a guarded write to a component of a vector register"
        else
          match rnds with
          | [rnd] => .ok ⟨.rounded rnd, has "ftz", t, dst, a⟩
          | _     => .ok ⟨.approx, has "ftz", t, dst, a⟩
    | _, _ => invalid "sqrt: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `sqrt.f32` with a rounding modifier: "`sqrt.rnd.f32` requires `sm_20` or
higher". -/
def roundedFeature : Feature := ⟨"sqrt.f32 with a rounding modifier"⟩

/-- The feature of `sqrt.f64` rounded in another mode than to nearest:
"`sqrt.{rz,rm,rp}.f64` requires `sm_20` or higher". -/
def directedFeature : Feature := ⟨"sqrt.f64 with .rz, .rm or .rp"⟩

/-- What the form needs to be available: its type, and for a rounded form what the spec
says of its rounding. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    match f.mode with
    | .approx      => []
    | .rounded rnd =>
      if f.t == .f32 then [roundedFeature]
      else if rnd != .rn then [directedFeature]
      else []

/-- What `sqrt` with a rounding modifier gives for a value: the square root, rounded once
(`FloatFormat.sqrt`); with `ftz` the input flushed. A result is never subnormal, so there is
nothing to flush in it. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz : Bool) (a : FVal) : FVal :=
  fmt.sqrt rnd (if ftz then flush fmt a else a)

/-- The relative error `sqrt.approx.f32` may have: `2^-23`. -/
def approxBound : Rat := pow2 (-23)

/-- The results `sqrt.approx` may give for a value: a NaN for a NaN, for `-Inf` and for a
negative number; `+Inf` for `+Inf`; a zero for itself; and for a positive number a result
within the relative error `2^-23` of the exact root. With `ftz` the input is flushed. -/
def allowed (fmt : FloatFormat) (ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan       => r.isNaN
  | .inf false => r == .inf false
  | .inf true  => r.isNaN
  | .zero neg  => r == .zero neg
  | .finite x  => if x < 0 then r.isNaN else withinRel fmt approxBound false (rootCut x) r

/-- The value of a rounded form for the bits of its operand; a NaN stands for whichever
NaN the oracle chooses. -/
def value (f : Form) (rnd : RoundingMode) (a : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt rnd f.ftz (fmt.decode a)
  | none     => .nan

/-- The results the approximate form may give for the bits of its operand. -/
def allows (f : Form) (a : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed fmt f.ftz (fmt.decode a) r
  | none     => false

/-- Write the result for an operand: the value of a rounded form, or for the approximate
form a result the oracle chooses among those allowed. -/
def result (f : Form) (a : BitVec f.t.width) : Prog Eff Unit :=
  match f.mode with
  | .rounded rnd => writeFloat f.t f.dst (value f rnd a)
  | .approx      => writeAmong f.t f.dst (allows f a)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

A rounded form behaves like the other rounded instructions: the destination is set to the
encoding of `value`, or for a NaN to the answer of the oracle. The approximate form always
asks: the destination is set to the answer, if `allows` allows it, and an answer that is
not allowed is no behaviour. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What a rounded `sqrt` does, for a result that is not a NaN.** If the source reads as
`x`, the destination can be written, and the value has the encoding `n`, the program has
one behaviour: the destination is set to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec_rounded {s : Exec} (f : Form) {rnd : RoundingMode} {fmt : FloatFormat}
    {x : BitVec f.t.width} {n : Nat} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f rnd x ≠ .nan)
    (hn : fmt.encode? (value f rnd x) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  rw [behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What a rounded `sqrt` does, for a NaN.** The oracle is asked for the bits; if its
answer is a NaN of the type, the destination is set to it, the answer is used up, and
control goes on. -/
theorem behaves_exec_rounded_nan {s s' : Exec} (f : Form) {rnd : RoundingMode}
    {fmt : FloatFormat} {x bits : BitVec f.t.width} (hm : f.mode = .rounded rnd)
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f rnd x = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  simp only
  rw [hv, behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-- **What `sqrt.approx` does.** The oracle is asked for the bits; if its answer is one of
the results allowed for the operand, the program has one behaviour: the destination is set
to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_approx {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hm : f.mode = .approx) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  simp only
  rw [behaves_writeAmong_bind hf hask hok hw]
  exact Interp.behaves_pure _ _

/-- An answer of the oracle that is not allowed for the operand is no behaviour of
`sqrt.approx`. -/
theorem not_behaves_exec_approx {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hm : f.mode = .approx) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hok : allows f x (fmt.decode bits) = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  rw [hm]
  exact not_behaves_writeAmong_bind hf hask hok _ out

end Laws

end Sqrt

end Instructions

end PTX
