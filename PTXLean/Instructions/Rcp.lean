module

public import PTXLean.Instructions.Floats

/-!
# `rcp` (9.7.3.13)

```
rcp.approx{.ftz}.f32  d, a;  // fast, approximate reciprocal
rcp.rnd{.ftz}.f32     d, a;  // IEEE 754 compliant rounding
rcp.rnd.f64           d, a;  // IEEE 754 compliant rounding

.rnd = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `rcp.rnd{.ftz}.f32`: the eight forms with a rounding modifier (`Mode.rounded`) | defined | against an RTX 5090: each form on the same 156 operands (`scripts/probes/rcp.py`), the results recorded in `Tests/Instructions/RcpResults.lean` (2,271 rows for the fourteen forms) and checked there by the kernel; the pilot's table, `Tests/Instructions/RcpVectors.lean` (4,965 operands, six of the eight forms; checked by `Tests/Instructions/RcpGpu.lean`); in random programs (`lake exe instrfuzz`) |
| `rcp.rnd.f64`: four forms | defined | the same, on 154 double-precision operands; the pilot's table, 2,418 operands |
| `rcp.approx{.ftz}.f32`: two forms (`Mode.approx`) | defined, as a set of results | the probe: every result of the device is in the set, on the same 156 operands and the kinds of operand below, recorded as such in `Tests/Instructions/RcpResults.lean`; the pilot's table; all 2^32 operands, by hand (`scripts/probes/rcp-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for seven forms (both approximate ones, `rcp.rn.f32`, `rcp.rz.ftz.f32`, `rcp.rm.f32`, `rcp.rn.f64`, `rcp.rp.f64`, the last without components), a component as the source also under a guard that holds and one that does not; random programs (components `.f32` only) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN result too, each other component starting with a value of its own and keeping it; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for six forms |
| `rcp.{rz,rm,rp}.f64` with a component of a vector register as destination or as source, guarded or not | invalid | `ptxas` rejects it ("Parsing error near '.x'"), as for `sqrt`. The text of the spec does not exclude it; the model follows `ptxas` (`docs/deviations.md`, section 4) |
| `rcp.approx.ftz.f64` | **refused** (`unsupported`) | it is section 9.7.3.14, a unit of its own, and not a form of the syntax of this section; the sweep of 9.7.3.13 does not count it |
| `.approx` with `.f64` but without `.ftz`; neither `.approx` nor a rounding modifier, or both; `.rna`; `.ftz` twice; two rounding modifiers; `.sat`, `.relu`, `.full`, `.cc`; another type | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.approx` or `.rnd`, `.ftz`, the type | invalid (`STRICTER`) | `ptxas` accepts every order tried (`units/9.7.3.13.marks`) |
| `.approx` twice; `.ftz` with `rcp.rnd.f64`; `.pred` as a modifier; the name of a device function or of the kernel as the source, except in `rcp.{rz,rm,rp}.f64`; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not. In `rcp.{rz,rm,rp}.f64` `ptxas` rejects a function name as the source ("Call argument 'fn' has illegal state space"); the model says invalid to a function name everywhere. The device reads such a constant in `rcp.rnd.f64` as its 32 bits extended with zeros, also with the sign bit set: `rcp.rn.f64` of `0fc0400000` gives `+Inf`, where a sign extension would give a NaN (the probe, `STRICT_CASES`) |
| a special register as the source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

**With a rounding modifier** `rcp` is the reciprocal "with IEEE 754 compliant rounding":
the exact `1 / a` on the value the encoding stands for (`FVal.div`), rounded once in the
mode the instruction names. That is `value`, a function of the operand. If it is a NaN,
the oracle chooses which (`Instructions/Floats.lean`). The reciprocal of a number of the
format is never a tie (it is a midpoint only for a power of two whose reciprocal is half the
smallest subnormal number, and none is a number of the format). The probe has the operands
whose reciprocals come nearest a midpoint, and those nearest a number of the format: in
single precision the eight nearest of each among all 2^23 significands of `[1, 2)` (whose
reciprocals have the significands of every binade with normal reciprocals) and among all of
`[2^127, 2^128)` (subnormal reciprocals); in double precision, where a binade has 2^52
significands, the four nearest of each among the 65,536 significands at either end of
`[1, 2)` and of `[2^1023, 2^1024)`, which are not the nearest of the binade.

**The table of the section** for the special operands: `-Inf` gives `-0`, `-0` gives
`-Inf`, `+0` gives `+Inf`, `+Inf` gives `+0`, a NaN a NaN. `FVal.div` has it, and so has
`allowed`.

**`rcp.approx.f32`** "implements a fast approximation to reciprocal. The maximum ulp error
is 1 across the full range of inputs." The spec gives a bound and not a result, so the
instruction has a set of results, `allowed`, and the oracle chooses one of them:

* for a NaN, a NaN; for an infinity, the zero of its sign; for a zero, the infinity of its
  sign (the table of the spec);
* for any other operand, a result within one unit in the last place of the exact `1 / a`
  (`withinUlps`, which says what that means at a power of two, at zero and at infinity: the
  unit is the larger of the one at `1 / a` and the one at the result, an infinity counts as
  `2^128`, a zero or an infinity has the sign of `1 / a`).

So the set has no result of the other sign: a number of the other sign is farther from
`1 / a` than its own size and than `|1 / a|`, each more than a unit at itself, and a zero is
allowed only where `|1 / a|` is at most the smallest subnormal number, which no reciprocal
is (`|1 / a|` is above `2^-128`). Where the exact result is an
infinity, the reciprocal of a zero, the table allows that infinity alone. Where it is a
number beyond the format, the reciprocal of a subnormal number of at most `2^-128`, the infinity
is allowed, and the largest number only if `1 / a` is within one unit of it, which
`withinUlps` measures as though the exponent had no upper bound: at `2^-128`, whose
reciprocal is `2^128`, both are allowed (`Tests/Instructions/Rcp.lean` has these as
examples).

The instruction always asks the oracle, also where one result is allowed. A statement
about a program with `rcp.approx` is a statement about every allowed result.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
operand is a zero, so its reciprocal is the infinity of its sign. A rounded result is
flushed as for `fma` (`roundFtz`): after rounding with no lower bound on the exponent. For
`rcp` that is the same as by the exact value: the reciprocal of the number after `2^126` is
about `2^-149` below `2^-126`, two units of the precision of the format there, so no
rounding brings it up to `2^-126`. An approximate result is not subnormal, and is
the zero of the sign of `1 / a` where a subnormal number would be allowed
(`withinUlpsFtz`), that is where `|1 / a| ≤ 2^-126`; not a zero of the other sign.

**What an RTX 5090 does.** On every operand of the probe, every recorded row and every
operand of the pilot's table the device gives a result of the set; the largest error the
probe saw where the result is a number is printed by it as an observation. On all 2^32
operands (`scripts/probes/rcp-exhaustive.c`, with and without `.ftz`, the module assembled
by `ptxas -O0` and loaded as an image, run by hand on 2026-12-08) every result is allowed; of
the 4,278,190,082 operands that are numbers or infinities or zeros, `rcp.approx.f32` gives
the correctly rounded reciprocal for 3,711,541,618, the number below it in value for
283,324,232 and the number above it for 283,324,232 (`.ftz`: 3,719,494,994, 279,347,544 and
279,347,544); the
largest error where the result is a number is 0.985 units in the last place at `1/a` (at
`0x7e81dfff`, whose reciprocal is subnormal), with `.ftz` 0.975 (at `0x0081cfff`). The pilot's
run, with the text handed to the driver, had the same counts. The model does not have that
function: another device may have another. A single-precision NaN
result is `0x7fffffff` in every case of the probe and on all 2^32 operands of `rcp.approx`; a double-precision one is, for a NaN
operand, that NaN made quiet. The model leaves the NaN to the oracle.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `rcp.approx` that runs, the model is run with that log as the answers, and a result
the model does not allow stops the comparison. So random programs with `rcp.approx` show
that each result the device computed there is one the model allows, and that the registers
and the memory agree at the end of the program; a value overwritten in between is not
compared. A NaN of a rounded form in a register is replaced at once by a fixed NaN, and in a
component the harness answers with `0x7fffffff`.

**Versions and targets.** "`rcp.f32` and `rcp.f64` introduced in PTX ISA version 1.0.
`rcp.rn.f64` and explicit modifiers `.approx` and `.ftz` were introduced in PTX ISA version
1.4. General rounding modifiers were added in PTX ISA version 2.0." "`rcp.approx.f32`
supported on all target architectures. `rcp.rnd.f32` requires `sm_20` or higher.
`rcp.rn.f64` requires `sm_13` or higher, or `.target map_f64_to_f32`.
`rcp.{rz,rm,rp}.f64` requires `sm_20` or higher." So `rcp.rnd.f32` names `roundedFeature`
and `rcp.{rz,rm,rp}.f64` `directedFeature`, both PTX 2.0 and `sm_20`
(`Instructions/Features.lean`); `rcp.rn.f64` needs what `.f64` needs (`sm_13`), and
`rcp.approx.f32` nothing but its type. "For PTX ISA version 1.4 and later, one of `.approx`
or `.rnd` is required"; the project's range is PTX 7.0 to 9.5, so the decoder requires one
always, and the defaults of PTX 1.0 to 1.3 are not modelled. Single precision on `sm_1x`
"flushes subnormal inputs and results to sign-preserving zero": that is a target below the
floor of the model's semantics (`sm_70`). `map_f64_to_f32` is not modelled
(`Instructions/Features.lean`).

**The order of the modifiers** is that of the syntax: `.approx` or the rounding modifier,
`.ftz`, the type. `rcp.approx.ftz.f64` of 9.7.3.14 has the same order, and another order of
it is invalid as well; written in its order it decodes as before, `unsupported`.

The model is of a module assembled with `ptxas -O0`. The pilot's table
(`scripts/probes/rcp-vectors.py`) was computed from the text handed to the driver, which
compiles it with its own settings; the probe, the recorded rows, the exhaustive program and
the fuzzer use `ptxas -O0`.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Rcp.lean`) and by the sweep
(`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Rcp

/-- How the result is determined: rounded in a mode, or approximate. -/
inductive Mode where
  | rounded (rnd : RoundingMode)
  | approx
deriving DecidableEq, Repr

/-- `rcp.rnd.t dst, a` or `rcp.approx.t dst, a`, with `.ftz` if set. -/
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

/-- The modifiers of `rcp` that are not a rounding mode or a type. -/
def flags : List String := ["approx", "ftz"]

/-- The operands of the form can be read and written with its type, which is one that is
defined; the approximate form is single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (f.mode != .approx || f.t == .f32) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `rcp.approx{.ftz}.f32`,
`rcp.rnd{.ftz}.f32`, `rcp.rnd.f64`: `.approx` or the rounding modifier, `.ftz`, then the
type. (`rcp.approx.ftz.f64` of 9.7.3.14 has the same order.) -/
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
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "rcp: a modifier twice"
  else if rnds.length > 1 then invalid "rcp: more than one rounding modifier"
  else if has "approx" == !rnds.isEmpty then
    invalid "rcp: one of .approx and a rounding modifier is required"
  else if !inOrder i.mods then
    invalid "rcp: the modifiers are not in the order of the syntax: .approx or .rnd, .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "rcp: not a type"
      | some t =>
        if !types.contains t then invalid "rcp: a type the instruction does not have"
        -- `rcp.rnd.f64` has no `.ftz`, and the approximate double-precision reciprocal
        -- is `rcp.approx.ftz.f64`.
        else if t == .f64 && has "ftz" != has "approx" then
          invalid "rcp: .ftz goes with .approx for double precision, and with nothing else"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "rcp: an operand does not fit the type"
        else if t == .f64 && has "approx" then unsupported "rcp.approx.ftz.f64"
        -- `ptxas` takes no component of a vector register in `rcp.{rz,rm,rp}.f64`, as
        -- destination or as source ("Parsing error near '.x'").
        else if t == .f64 && rnds != [.rn] && !(Sem.guardSafe dst && Sem.guardSafe a) then
          invalid "rcp.{rz,rm,rp}.f64: ptxas takes no component of a vector register"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "rcp: a guarded write to a component of a vector register"
        else
          match rnds with
          | [rnd] => .ok ⟨.rounded rnd, has "ftz", t, dst, a⟩
          | _     => .ok ⟨.approx, has "ftz", t, dst, a⟩
    | _, _ => invalid "rcp: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `rcp.f32` with a rounding modifier: "`rcp.rnd.f32` requires `sm_20` or
higher". -/
def roundedFeature : Feature := ⟨"rcp.f32 with a rounding modifier"⟩

/-- The feature of `rcp.f64` rounded in another mode than to nearest:
"`rcp.{rz,rm,rp}.f64` requires `sm_20` or higher". -/
def directedFeature : Feature := ⟨"rcp.f64 with .rz, .rm or .rp"⟩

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

/-- What `rcp` with a rounding modifier gives for a value: the exact reciprocal, rounded
once; with `ftz` the input and the result flushed. -/
def valueOf (fmt : FloatFormat) (rnd : RoundingMode) (ftz : Bool) (a : FVal) : FVal :=
  roundFtz fmt rnd ftz ((FVal.finite 1).div (if ftz then flush fmt a else a))

/-- The results `rcp.approx` may give for a value: a NaN for a NaN, the zero of its sign
for an infinity, the infinity of its sign for a zero, and otherwise a result within one
unit in the last place of the exact reciprocal. With `ftz` the input is flushed, and a
result is not subnormal. -/
def allowed (fmt : FloatFormat) (ftz : Bool) (a r : FVal) : Bool :=
  match if ftz then flush fmt a else a with
  | .nan      => r.isNaN
  | .inf neg  => r == .zero neg
  | .zero neg => r == .inf neg
  | .finite x => if ftz then withinUlpsFtz fmt 1 (1 / x) r else withinUlps fmt 1 (1 / x) r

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

/-- **What a rounded `rcp` does, for a result that is not a NaN.** If the source reads as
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

/-- **What a rounded `rcp` does, for a NaN.** The oracle is asked for the bits; if its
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

/-- **What `rcp.approx` does.** The oracle is asked for the bits; if its answer is one of
the results allowed for the operand, the program has one behaviour: the destination is
set to the answer, the answer is used up, and control goes on. -/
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
`rcp.approx`. -/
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

end Rcp

end Instructions

end PTX
