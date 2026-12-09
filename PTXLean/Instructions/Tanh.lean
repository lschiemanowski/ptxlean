module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Enclosure

/-!
# `tanh` (9.7.3.22)

```
tanh.approx.f32 d, a;
```

| Form | | How it was checked |
|---|---|---|
| `tanh.approx.f32`, as a set of results | defined | against an RTX 5090: the probe (`scripts/probes/tanh.py`) on 1,011 operands and 48 cases of operands and destinations, every result of the device in the set, recorded as such in `Tests/Instructions/TanhVectors.lean` (1,027 rows) and checked there by the kernel; all 2^32 operands, by hand (`scripts/probes/tanh-exhaustive.c`); random programs, where the oracle is answered with the device's result |
| sources: registers of `.f32` and `.b32`, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe; random programs, for registers, components and `0f` and `0d` constants (a decimal constant only in the probe) |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN and a subnormal result too; random programs |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): D1 of `docs/deviations.md`, the decision for every guarded write to a component; the first component is refused with the others | the probe records what the device does |
| no `.approx`; `.ftz`; a rounding modifier, `.sat`, `.relu`, `.satfinite`, `.full`, `.cc`; `.f64` or another type; two types | invalid | `ptxas` rejects each |
| the type before `.approx` | invalid (`STRICTER`) | `ptxas` accepts it (`units/9.7.3.22.marks`) |
| `.approx` twice; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not |
| a special register as the source | invalid | `ptxas` rejects it ("Special register argument not allowed") |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here ("Result discard mode is not allowed"), and the model follows it |
| `tanh` with a half-precision type (`.f16`, `.f16x2`, `.bf16`, `.bf16x2`) | not claimed: half-precision `tanh` (9.7.4.9), an instruction of its own, not defined yet | |

**The result.** "Take hyperbolic tangent value of a", "a fast approximation to FP32
hyperbolic-tangent", and "The maximum relative error over the entire floating point range
is 2^-11" (the superscript is lost in the text of the spec, as in `ex2`). The spec gives a
bound and not a result, so the instruction has a set of results, `allowed`, and the oracle
chooses one of them (`writeAmong`), as for `ex2.approx`:

* **the table of the section** for the special operands is part of the definition, exactly:
  `-Inf` gives `-1.0`, `-0.0` gives `-0.0`, `+0.0` gives `+0.0`, `+Inf` gives `+1.0`, a NaN
  gives a NaN (which NaN is the oracle's);
* **for a number `x`**, a number `r` of the format with the sign of `tanh x` (that of `x`)
  and `|r - tanh x| ≤ 2^-11 · |tanh x|`, the relative error of the text. The bound
  `2^-11` is a power of two and exact. "Over the entire floating point range" is read as
  for every number, subnormal ones among them ("The subnormal numbers are supported"):
  there is no `.ftz`, and a subnormal operand is a number like any other.

**How the model knows `tanh x`** without the real numbers: it is not rational for a
rational `x ≠ 0`. The model computes, in integer arithmetic, an enclosure
`lo ≤ tanh |x| ≤ hi` (`Enclosure.tanh`, `Instructions/Enclosure.lean`, at most `2^-66`
wide relative to `lo` where the tests check it and where it was measured), and allows `r`
if it is within the bound of some point `y` of the enclosure (`near`). For `x > 0`, `y ≥ 0`:
`|r - y| ≤ 2^-11 · y` is `y · (1 - 2^-11) ≤ r ≤ y · (1 + 2^-11)`, and such a `y` in `[lo, hi]`
exists exactly if `lo · (1 - 2^-11) ≤ r ≤ hi · (1 + 2^-11)`. `tanh` is odd, so for `x < 0`
the same is asked of `-r`. That `r` has the sign of `x` is a test of its own, as `near`
looks at magnitudes only (a result of an approximate instruction has the sign of the exact
value); a zero is a result of no number, as `|0 - y| = |y|` is beyond the bound.

Where the enclosure is not a point this allows slightly more than the text, on the safe
side: where `tanh x · (1 ± 2^-11)` and `hi · (1 + 2^-11)` or `lo · (1 - 2^-11)` lie on two
sides of a number of the format, that one number is allowed by the model and not by the
exact bound (the enclosure is at most `2^-66` wide relative, against a spacing of the format
of at least `2^-24`, so this is rare, and it is at most one number at each end). That the
enclosure holds `tanh x` is not proved here, it is the proof owed to the library over the
reals (`Instructions/Enclosure.lean` says what it is to show). Without it, "every result the
text allows is allowed" rests on the checks of the enclosure in
`Tests/Instructions/TanhEnclosure.lean` (823 arguments below 400 against `mpmath` and
`decimal`, 52 from 400 on against the interval `[1 - 2^-1150, 1]`, which holds `tanh x` as
`tanh` grows and is below 1) and on the probe's own reference.

**`tanh x` is below 1.** For a large `x` the enclosure is cut off at 1 (from `x = 32` on),
which is not a value of `tanh`. So where the upper end is 1, the point 1 is left out, and
`r < 1 + 2^-11` is asked in place of `r ≤ 1 + 2^-11`: no `y < 1` has `y · (1 + 2^-11) =
1 + 2^-11`, which is a number of the format (`0x3f801000`), and so never a result.

**The edges**, and what the relative bound means there:

* **A large `x`.** `1.0` is a result where `tanh x ≥ 1 / (1 + 2^-11)`, from `0x40851692`
  (4.159) on (`tests`). The bound is relative to the exact value, which is below 1, so
  results above 1 are allowed too: up to the largest number not above
  `tanh x · (1 + 2^-11)`; from `0x41051692` (8.318) on that is `1 + 2^-11 - 2^-23`
  (`0x3f800fff`), and from `0x410aa023` (8.664) on, where `0x3f7fdfff` stops being one
  (`tests`, with `0x410aa022`), the results are exactly the numbers from `1 - 2^-11`
  (`0x3f7fe000`) to `0x3f800fff`, 12,288 encodings. The text does not say that
  the result is at most 1, and the model does not add it. `+Inf` gives `1.0` exactly, by the
  table.
* **A small `x`.** `tanh x = x - x³/3 + ...` is a little below `x`. For a normal `x` the
  bound is between about 2,048 and 4,096 units in the last place of `x` on either side
  (`2^-11` against a unit of `2^-23` to `2^-24` relative), and `x` itself is allowed. For a subnormal `x = k · 2^-149` the unit is
  `2^-149` and the bound `2^-11 · |tanh x|` a little below `k · 2^-160`: for `k < 2^11` it
  is below one unit, and the only number within it is `x` itself (`|tanh x - x| < x³/3`);
  at `k = 2^11` the number below `x` joins (`tanh x < x`), from `2^11 + 1` on the number
  above too, and for larger `k` about `k / 2^11` units on either side (`tests`). No zero is
  allowed for any `x ≠ 0`, nor a number of the other sign.
* There is no overflow and no underflow to zero: `|tanh x| ≤ 1`, and `|tanh x| ≥ |x| / 2`
  for `|x| ≤ 1`.

The instruction always asks the oracle, also where one result is allowed. A statement about
a program with `tanh` is a statement about every allowed result.

**What an RTX 5090 does.** On the operands of the probe every result is allowed; the largest
relative error against `tanh x` is `9.27 · 10^-6` (`2^-16.7`, at `0x3ca0fb03`). On all 2^32
operands (`scripts/probes/tanh-exhaustive.c`, run by hand on 2026-12-09, the module assembled
by `ptxas -O0`, the toolchain the model is of, and loaded as an image; the reference there is
the host's `tanh` in double precision, with `tanhq` in 128-bit floating point near the bound,
which no result needed) every result is allowed: of the 4,278,190,078 operands that are
numbers, the largest relative error against `tanh x` is `1.1126 · 10^-5` (`2^-16.456`, at
`x = 0x3f17040f`, 0.5899, result `0x3f07a268`), so about `2^5.5` times within the bound; the
16,777,218 special operands give what the table says. A NaN result is `0x7fffffff`, in the
cases of the probe and on all 2^32 operands. The device flushes no subnormal operand or
result: the smallest subnormal numbers give themselves. The model does not have the device's
function, and leaves the NaN to the oracle: another device may differ.

**What the random programs show.** The harness of the fuzzer answers the oracle as the
device does (`Harness/InstrFuzz.lean`, "The oracle"): the module for the GPU logs the result
of every `tanh` that runs, the model is run with that log as the answers, and a result the
model does not allow stops the comparison (the test runs the enclosure, compiled). So random
programs with `tanh` show that each result the device computed there is one the model allows,
and that the registers and the memory agree at the end of the program; a value overwritten
in between is not compared.

**Versions and targets.** "Introduced in PTX ISA version 7.0." "Requires `sm_75` or
higher." The form names its feature (`feature`, `Instructions/Features.lean`).
`scripts/probes/gating.py` has the case `tanh`, on its grid of the versions 6.3, 6.4, 7.0,
7.5, 7.6, 7.7, 7.8, 8.0, 8.1, 8.2, 8.3, 8.5, 8.6, 8.7, 8.8, 9.0, 9.1 and 9.2 and the targets
`sm_75`, `sm_80`, `sm_90`, `sm_90a`, `sm_100`, `sm_100f`, `sm_120`, `sm_120f` and `sm_120a`:
`ptxas` takes it under each of these versions from 7.0 on, on each of these targets that the
version has, and not under 6.3 or 6.4, as the model says (`Tests/Instructions/Gating.lean`,
on a part of that grid). The other versions and targets, `sm_86` and PTX 7.1 among them, are
from the text of the spec.
`ptxas` of CUDA 13.2 has no target below `sm_75`, so that `sm_75` is the first target is
from the text alone.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/Tanh.lean`) and by the sweep
(`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Tanh

/-- `tanh.approx.f32 dst, a`. The type is always `.f32`; it is kept in the form so that the
operands are read and written as for the other floating-point instructions. -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The half-precision types of `tanh` (9.7.4.9), an instruction of its own. -/
def halfTypes : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The `tanh` of this section: one that names `.f32`, or no half-precision type. A `tanh`
that names a half-precision type and not `.f32` is half-precision `tanh` (9.7.4.9), which is
not defined yet. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "tanh" && (i.mods.contains "f32" || !i.mods.any (halfTypes.contains ·))

/-- The operands of the form can be read and written with its type, which is `.f32`. -/
def Form.typed (f : Form) : Bool :=
  f.t == .f32 && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

The syntax is `tanh.approx.f32`: `.approx` once and first, then the type. A component of a
vector register as destination is defined without a guard, and refused under one (D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  if (i.mods.filter (· == "approx")).length > 1 then invalid "tanh: a modifier twice"
  else if !i.mods.contains "approx" then invalid "tanh: the modifier .approx is required"
  else
    match i.mods, i.operands.mapM atom? with
    | ["approx", name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "tanh: not a type"
      | some t =>
        if t != .f32 then invalid "tanh: a type the instruction does not have"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "tanh: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "tanh: a guarded write to a component of a vector register"
        else .ok ⟨t, dst, a⟩
    | ["approx", _], _ => invalid "tanh: a destination and a source are expected"
    | _, _ => invalid "tanh: the modifiers are .approx and then the type, and nothing else"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 7.0", "requires `sm_75` or higher". -/
def feature : Feature := ⟨"tanh.approx.f32"⟩

/-- What the form needs to be available: its type and the instruction. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- The bound of the section: "The maximum relative error over the entire floating point
range is 2^-11." -/
def approxBound : Rat := pow2 (-11)

/-- A positive `r` is within the relative bound of some point `y` of `[lo, hi]`, for
`0 ≤ lo ≤ hi`: `lo · (1 - 2^-11) ≤ r ≤ hi · (1 + 2^-11)`. Where `hi` is 1 or more (the
enclosure cut off for a large `x`), the points from 1 on are not values of `tanh`, which is
below 1, and the upper test is strict: `r < 1 + 2^-11`. -/
def near (lo hi r : Rat) : Bool :=
  decide (lo * (1 - approxBound) ≤ r) &&
    if hi < 1 then decide (r ≤ hi * (1 + approxBound)) else decide (r < 1 + approxBound)

/-- The results `tanh.approx` may give for a value: the table of the section for the special
operands, `-1` for `-Inf`, the zero itself for a zero, `+1` for `+Inf`, a NaN for a NaN;
and for a number `x`, a number of the sign of `x` whose magnitude is within the relative
bound of a point of the enclosure of `tanh |x| = |tanh x|` (`near`). -/
def allowed (a r : FVal) : Bool :=
  match a with
  | .nan       => r.isNaN
  | .inf neg   => r == .finite (if neg then -1 else 1)
  | .zero neg  => r == .zero neg
  | .finite x  =>
    match r with
    | .finite y =>
      decide (y < 0) == decide (x < 0) &&
        let e := Enclosure.tanh x.abs
        near e.1 e.2 y.abs
    | _ => false

/-- The results the form may give for the bits of its operand. -/
def allows (f : Form) (a : BitVec f.t.width) (r : FVal) : Bool :=
  match formatOf f.t with
  | some fmt => allowed (fmt.decode a) r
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

/-- **What `tanh.approx` does.** The oracle is asked for the bits; if its answer is one of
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
`tanh.approx`. -/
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

end Tanh

end Instructions

end PTX
