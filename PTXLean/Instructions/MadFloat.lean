module

public import PTXLean.Instructions.Fma
public import PTXLean.Instructions.MadInt

/-!
# `mad`, floating point (9.7.3.7)

```
mad{.ftz}{.sat}.f32      d, a, b, c;    // .target sm_1x
mad.rnd{.ftz}{.sat}.f32  d, a, b, c;    // .target sm_20
mad.rnd.f64              d, a, b, c;    // .target sm_13 and higher

.rnd = { .rn, .rz, .rm, .rp };
```

| Form | | How it was checked |
|---|---|---|
| `mad.rnd{.ftz}{.sat}.f32`: the sixteen forms (`Form`) | defined: the `fma` with the same modifiers (`exec_eq_fma`) | against an RTX 5090: each form on the same 297 triples of operands, those of the probe of `fma` (`scripts/probes/mad-float.py`), the results recorded in `Tests/Instructions/MadFloatVectors.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `mad.rnd.f64`: four forms (`Form`) | defined: the `fma` with the same modifiers | the same, on 297 triples of double-precision operands |
| sources: registers of the type or of the bit-size type of its size, components of a vector register (with every rounding modifier); constants, `0f`, `0d` and decimal, in each position | defined | the probe, for eight forms (`mad.rn.f32`, `mad.rz.ftz.f32`, `mad.rm.sat.f32`, `mad.rp.ftz.sat.f32`, and `.f64` with each rounding modifier); random programs |
| a component of a vector register as destination, without a guard, and for `.f32` without `.sat` | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4 .f32` register, each component with a starting value of its own; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for both types (16 cases) |
| `mad.sat.f32` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2), as for `fma` | the probe records it (58 cases) |
| `mad{.ftz}{.sat}.f32` without a rounding modifier, on a target below `sm_20` (the syntax line of `sm_1x`) | **refused** (`unsupported`): the text does not fix the result for every operand (below) | `ptxas -O0 -arch=sm_120` takes each of the four spellings (`mad.f32`, `mad.ftz.f32`, `mad.sat.f32`, `mad.ftz.sat.f32`) in a module with `.version 7.0`, `7.8`, `8.6` or `9.2` and `.target sm_10`, `sm_11`, `sm_12` or `sm_13` (the probe's assembler cases); run on the device under `.version 9.2` with `.target sm_10` and `sm_13`, the four compute `fma.rn.ftz.f32` (with `.sat` where the form has it) on every case run, 2,380 (the probe, an observation) |
| the same on `sm_20` and higher | invalid: "In PTX ISA versions 2.0 and later, a rounding modifier is required for `mad.f32` for `sm_20` and higher targets" | `ptxas` rejects them under PTX 7.0 to 9.2. Outside the range of the project, from the text: `ptxas` rejects them from PTX 3.2 on and takes them under 2.0 to 3.1, as the Errata say (`STRICTER`) |
| `mad.f64` without a rounding modifier, under a PTX version before 1.4 | defined, from the text and outside the range of the project (PTX 7.0 to 9.5): "Legacy `mad.f64` instructions having no rounding modifier will map to `mad.rn.f64`" | not a check of the unit; `ptxas` takes it under PTX 1.3 (`madf-v13-f64-no-rounding`); not run |
| `mad.f64` without a rounding modifier, from PTX 1.4 on | invalid: "a rounding modifier is required" | `ptxas` rejects it |
| `mad.rnd.f32` on a target below `sm_20` | not available (`roundedFeature`): "`.rn`, `.rz`, `.rm`, `.rp` for `mad.f32`, requires `sm_20` or higher" | `ptxas` rejects it ("Illegal rounding modifier") |
| `mad.rnd.f64` on `sm_10` to `sm_12` | not available (the feature of `.f64`): "`mad.f64` requires `sm_13` or higher" | `ptxas` takes it (`STRICTER`, `madf-sm10-f64`): a module of `.target sm_10` without the option `map_f64_to_f32`, assembled with `-arch=sm_120`, gets a double-precision `DFMA`; with the option it gets the same `DFMA` (seen once by hand, `cuobjdump -sass`) |
| `.ftz` on a form of `sm_1x` under a PTX version before 1.4 | invalid, outside the range of the project | `ptxas` is narrower than the text here ("Feature '.ftz' requires PTX ISA .version 1.4 or later"), and the model follows it |
| two rounding modifiers, `.rna`, `.ftz` twice, `.sat` or `.ftz` with `.f64`, a type that is not `.f32` or `.f64` (`.f16`, `.f16x2`, `.bf16`, `.f32x2`), two types, `.relu`, `.satfinite`, `.oob`, `.cc`, `.approx`, `.pred` as a modifier, an integer constant, a register of another type | invalid | `ptxas` rejects each |
| the modifiers in another order than the syntax's, `.rnd`, `.ftz`, `.sat`, the type | invalid (`STRICTER`) | `ptxas` accepts every order that was tried: by the sweep, and in the assembler cases a modifier after the type, the rounding modifier after `.ftz` or `.sat`, `.ftz` after `.sat`, and the whole order reversed (`mad.f32.sat.ftz.rm`). The model follows the syntax of the section, as `fma` does |
| `.sat` twice; the name of a device function or of the kernel as a source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 4.5.2 and 6.4.4 do not (`units/9.7.3.7.marks`). The device reads such a constant in `mad.f64` as its 32 bits extended with zeros (the probe, 37 cases) |
| a special register as a source | invalid | the spec says it: special registers are read by `mov` or `cvt` (chapter 10); `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

**The value.** For `sm_20` and higher "`mad.f32` computes the product of `a` and `b` to
infinite precision and then adds `c` to this product, again in infinite precision. The
resulting value is then rounded to single precision using the rounding mode specified by
`.rnd`", the same for `mad.f64`, and "`mad.{f32,f64}` is the same as `fma.{f32,f64}`". So a
form is the `fma` with the same rounding mode, `.ftz`, `.sat`, type and operands
(`Form.toFma`), and its program is that `fma`'s: `exec_eq_fma` and `value_eq_fma` hold by
definition, so a `mad` and its `fma` have the same behaviours from every state, and the laws
of `fma` are those of `mad` (`behaves_exec` and the two after it). The value is the exact
`a * b + c` on the values the encodings stand for, with the rules of IEEE 754 for zeros,
infinities and invalid operations, rounded once (`Fma.valueOf`, `value_eq_valueOf`); with
`.ftz` the inputs and the result are flushed, with `.sat` the result is clamped to
`[0.0, 1.0]` and a NaN and `-0` give `+0` (`Instructions/Floats.lean`), which is what "`mad.sat.f32`
clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f" says. A NaN result is the
oracle's. The decoder gives a `mad` and the `fma` with the same modifiers and operands as
one form but for the name (`sameAsFma` in `Tests/Instructions/MadFloat.lean`, for the
twenty forms and for operands of each kind).

On the device the probe compares each case with the section read in Python, with the exact
reference of the probe of `fma` (`scripts/probes/fma.py`), and runs the same case with
`fma` beside it: the two instructions gave the same bits in all 6,490 cases, the
destination and the other components. In 1,090 of them the device's destination is a NaN
(1,072 where the section gives a NaN, and 18 of `mad.sat.f32` to a component, D2), and the
NaN of a `mad` is the NaN of its `fma`, bit for bit, in each of them. The triples have results a product rounded first would not give (560 cases of the
probe), ties of the four modes and beside them, exact results, cancellation to zero and the
sign of the zero in each mode, overflow, subnormal results and the boundary of `.ftz`,
subnormal operands with `.ftz` and without, zeros and infinities of either sign,
`0 * Inf + c`, `Inf - Inf`, quiet and signalling NaNs with payloads, and `.sat` at its
edges: at 0 and 1, above and below, on `-0`, a NaN and an infinity, and with `.ftz` on a
subnormal result. Run by hand, not by the gate: the probe with `-O3`, which compared each
case with the section and with `fma` as with `-O0` (9,525 `ok` lines), and
`mad-float.py --levels`, which compares the bits of the two levels with each other: all
15,694 cases (the 9,167 of `mad`, the 6,490 of `fma` beside them and the 37 `STRICTER`
ones) gave the same bits with `-O0` and `-O3`, the destination and the other components,
NaN results included.

**The forms of `sm_1x`.** The section gives `mad{.ftz}{.sat}.f32` without a rounding
modifier to ".target sm_1x", with a meaning of its own: "`mad.f32` computes the product of
`a` and `b` at double precision, and then the mantissa is truncated to 23 bits, but the
exponent is preserved", except that where `c` is a zero of either sign "`mad.f32` is
identical to the result computed using separate `mul` and `add` instructions". That does
not fix a result for every operand. It leaves two things open: in which rounding `c` is
added to the product "truncated to 23 bits" (the sum's rounding is not named), and what the
sum is where "the exponent is preserved" puts the product outside the range of single
precision. And "When JIT-compiled for SM 2.0 devices, `mad.f32` is implemented as a fused
multiply-add (i.e., `fma.rn.ftz.f32`). In this case, `mad.f32` can produce slightly
different numeric results", which is a second meaning for the same form. So these forms are
refused by name (`unsupported`). A module of such a target has no semantics in the model
anyway (`Config.hasSemantics`: `sm_70` and above), and no device at hand is of `sm_1x`.

What the RTX 5090 does with them, an observation and not a check of the model: `ptxas -O0
-arch=sm_120` assembles a module of `.version 9.2` and `.target sm_10` or `sm_13`, the
instruction becomes `FFMA.FTZ` (`.SAT` with `.sat`), and on the 297 single-precision triples
with each of the four forms, for each of the two targets, and on the example of the section
(`@p mad.f32 d,a,b,c;`) under a guard that holds and one that does not, 2,380 cases, the
device gave `fma.rn.ftz.f32` (with `.sat`), and under the false guard nothing. With the 297
cases of `mad.rn.f64` of `.target sm_13`, which gave what the section says, the probe runs
2,677 cases of these two targets.

On `sm_20` and higher the forms are invalid ("In PTX ISA versions 2.0 and later, a rounding
modifier is required for `mad.f32` for `sm_20` and higher targets"), which `ptxas` enforces
under every version of the range of the project; before PTX 3.2 it did not, as the Errata
say, and the model follows the spec there (`STRICTER`, outside the range). `mad.f64` without
a rounding modifier is invalid from PTX 1.4 on, as the PTX ISA Notes say and `ptxas` does;
before 1.4 it is `mad.rn.f64` ("Legacy `mad.f64` instructions having no rounding modifier
will map to `mad.rn.f64`"), from the text and outside the range in scope (PTX 7.0 to 9.5),
which is not a check of the unit. These rules need the version and the target, which the
decoder is given (`parse`): the four forms of the `sm_1x` line are not PTX for the sweep,
which asks `sm_120` (`units/9.7.3.7.marks`, `SPEC`). This follows the files of `add`, `mul`
and `fma`, whose notes for `sm_1x` concern targets below the floor of the model's semantics
too.

**Versions and targets.** "Introduced in PTX ISA version 1.0", "`mad.f32` supported on all
target architectures", "`mad.f64` requires `sm_13` or higher" (the feature of `.f64`), and
"`.rn`, `.rz`, `.rm`, `.rp` for `mad.f32`, requires `sm_20` or higher" (`roundedFeature`,
from PTX 2.0, the version that has `sm_20`; the section names no other for the
modifiers). So over the range of the project, PTX 7.0 to 9.5, the twenty forms are there
on every target the model runs. `ptxas -O0 -arch=sm_120` was asked, for eight forms
(`mad.f32`, `mad.ftz.f32`, `mad.sat.f32`, `mad.ftz.sat.f32`, `mad.rn.f32`, `mad.rz.ftz.sat.f32`,
`mad.f64`, `mad.rn.f64`), of modules with `.version 7.0`, `7.8`, `8.6` and `9.2` and
`.target sm_10`, `sm_11`, `sm_12`, `sm_13`, `sm_20`, `sm_75`, `sm_90` (7.8 on) and `sm_120`
(9.2): 224 cases. Each is compared with what was recorded and printed beside what the
section says (the probe). Within the range it differs from the section in one place: `.f64`
below `sm_13`, which `ptxas` takes in a module without the option `map_f64_to_f32` and
assembles to a double-precision `DFMA`. The probe also asks 96 cases outside the range,
from the text and not counted among the checks of the unit: `.version 1.3`, `1.4`, `2.0`,
`3.0`, `3.1` and `3.2` with `.target sm_13` and `sm_20` (before 2.3 without
`.address_size`). There `ptxas` takes `mad.f32` without a rounding modifier on `sm_20`
before PTX 3.2 (the Errata), and asks PTX 1.4 for `.ftz`. The `ptxas` at hand assembles for
no target below `sm_75` (`-arch`); that it takes a module which names `.target sm_10` and
assembles it for `sm_120` is what these cases use, as `probet` of
`scripts/probes/instructions.sh` does.

**The opcode** is shared with integer `mad` (9.7.1.4, `Instructions/MadInt.lean`), as `add`
is: a `mad` with a mode or an integer type is that file's (`MadInt.claims`), and one with a
floating-point type and neither is this one's (`claims`), which calls invalid what is not a
form of this section: the half-precision and packed types, for which PTX has no `mad`, and
`.cc` with a floating-point type (`mad.cc`, 9.7.2.5, has integer types). A `mad` with `.cc`
and an integer type is left to `mad.cc`, as before.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, the
`madf-` cases, with an example for each in `Tests/Instructions/MadFloat.lean`) and by the
sweep (`scripts/sweep.py`). The arithmetic is `fma`'s, whose file says how it was checked.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MadFloat

/-- `mad.rnd.t dst, a, b, c`, with `.ftz` and `.sat` if set. -/
structure Form where
  rnd : RoundingMode
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The `fma` with the same rounding mode, flags, type and operands: `fma.rnd{.ftz}{.sat}.t`
for `mad.rnd{.ftz}{.sat}.t`. "`mad.{f32,f64}` is the same as `fma.{f32,f64}`" (9.7.3.7). -/
def Form.toFma (f : Form) : Fma.Form := ⟨f.rnd, f.ftz, f.sat, f.t, f.dst, f.a, f.b, f.c⟩

/-- The types of floating-point `mad`. -/
def types : List DataType := [.f32, .f64]

/-- The instruction is this file's: a `mad` with a floating-point type and no modifier that
makes it integer `mad` (a mode, or an integer type). Integer `mad` (`MadInt.claims`) claims
none of these, and `mad.cc` (9.7.2.5) has integer types. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "mad" && !i.mods.any MadInt.integerMod && i.mods.any IntArith.floatName

/-- The modifiers that are not a rounding mode: `.ftz` and `.sat`, and what is left, the
types and anything that is not a modifier of the instruction. -/
def flags : List String := ["ftz", "sat"]

/-- The place of a modifier in the syntax of the section, `mad.rnd{.ftz}{.sat}.type`: the
rounding modifier, `.ftz`, `.sat`, then the type. -/
def rank (m : String) : Nat :=
  if (Fma.roundings.lookup m).isSome then 0 else if m == "ftz" then 1 else if m == "sat" then 2
  else 3

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- The operands of the form can be read and written with its type, which is one that is
defined. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b &&
    Sem.canRead f.t f.c

/-- Which form an instruction is, if it is one that is defined, under the version and the
target of the module.

The modifiers: at most one rounding modifier, `.ftz` and `.sat` once each and with `.f32`
only, one type, `.f32` or `.f64`, in the order of the syntax (`ptxas` takes other orders
too: `units/9.7.3.7.marks`). Without a rounding modifier, `mad.f32` is a form of `sm_1x`
targets, whose result the text does not fix (`unsupported`; on `sm_20` and higher "a
rounding modifier is required", invalid), and `mad.f64` is `mad.rn.f64` before PTX 1.4
("Legacy `mad.f64` instructions having no rounding modifier will map to `mad.rn.f64`") and
invalid from 1.4 on.

A component of a vector register as destination is defined without a guard and without
`.sat`. Under a guard that does not hold the device writes the first component into the
second, third or fourth (`docs/deviations.md`, D1), and `mad.sat.f32` to a component
without a guard does not clamp (D2): those forms are not defined, as for `fma`. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (Fma.roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  let rest := i.mods.filter fun m => (Fma.roundings.lookup m).isNone && !flags.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid "mad: a modifier twice"
  else if rnds.length > 1 then invalid "mad: more than one rounding modifier"
  else
    match rest, i.operands.mapM atom? with
    | [name], some [dst, a, b, c] =>
      match DataType.ofName? name with
      | none   => invalid "mad: not a type"
      | some t =>
        if !types.contains t then invalid "mad: a type floating-point mad does not have"
        else if t == .f64 && (has "ftz" || has "sat") then
          invalid "mad: .ftz and .sat apply only to .f32"
        else if !inOrder i.mods then
          invalid "mad: the modifiers are not in the order of the syntax: .rnd, .ftz, .sat, the type"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && isValue b && isValue c &&
            Sem.canRead t a && Sem.canRead t b && Sem.canRead t c) then
          invalid "mad: an operand does not fit the type"
        else
          let form (rnd : RoundingMode) : Except DecodeError Form :=
            if i.guarded && !Sem.guardSafe dst then
              unsupported "mad: a guarded write to a component of a vector register"
            else if has "sat" && !Sem.guardSafe dst then
              unsupported "mad.sat: a component of a vector register as destination"
            else .ok ⟨rnd, has "ftz", has "sat", t, dst, a, b, c⟩
          match rnds with
          | [rnd] => form rnd
          | _ =>
            if t == .f32 then
              if cfg.arch.canonNum < 20 && has "ftz" && !decide (⟨1, 4⟩ ≤ cfg.version) then
                -- `ptxas` is narrower than the text here: "Feature '.ftz' requires PTX ISA
                -- .version 1.4 or later".
                invalid "mad.ftz: .ftz from PTX 1.4 on"
              else if cfg.arch.canonNum < 20 then
                unsupported "mad.f32 without a rounding modifier (sm_1x): the text does not fix \
                  the result: the product truncated to 23 bits with its exponent kept, then c \
                  added in a rounding it does not name; JIT-compiled for SM 2.0 devices it is \
                  fma.rn.ftz.f32"
              else invalid "mad.f32: a rounding modifier is required for sm_20 and higher"
            else if decide (⟨1, 4⟩ ≤ cfg.version) then
              invalid "mad.f64: a rounding modifier is required from PTX 1.4 on"
            else form .rn
    | _, some [_, _, _, _] => invalid "mad: one floating-point type, .f32 or .f64, is expected"
    | _, _ => invalid "mad: a destination and three sources are expected, each a register or a value"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- The feature of a single-precision `mad` with a rounding modifier: "`.rn`, `.rz`, `.rm`,
`.rp` for `mad.f32`, requires `sm_20` or higher" (9.7.3.7), from PTX 2.0: the section names
no version for the modifiers, `sm_20` is a target from PTX 2.0 on, and "In PTX ISA versions
2.0 and later, a rounding modifier is required for `mad.f32` for `sm_20` and higher
targets". The modifiers of `mad.f64` require `sm_13`, which its type already does. -/
def roundedFeature : Feature := ⟨"mad.f32 with a rounding modifier"⟩

/-- What the form needs to be available: its type, and with `.f32` the rounding modifier,
which every single-precision form that is defined has. "Introduced in PTX ISA version 1.0";
"`mad.f64` requires `sm_13` or higher", which is the type's feature. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ (if f.t == .f32 then [roundedFeature] else [])

/-- The value of a form for the bits of its three operands: that of the `fma` with the same
modifiers (`Fma.value`), the exact `a * b + c` rounded once; a NaN stands for whichever NaN
the oracle chooses. -/
def value (f : Form) (a b c : BitVec f.t.width) : FVal := Fma.value f.toFma a b c

/-- The program of the form: that of the `fma` with the same modifiers and operands. -/
def exec (f : Form) : Prog Eff Control := Fma.exec f.toFma

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## `mad` is `fma`

"`mad.{f32,f64}` is the same as `fma.{f32,f64}`." The program of a form is the program of
the `fma` with the same rounding mode, `.ftz`, `.sat`, type and operands, so from every state
the two have the same behaviours; and the value is the same function of the operands. -/

/-- The program of `mad.rnd{.ftz}{.sat}.t d, a, b, c` is that of `fma.rnd{.ftz}{.sat}.t d, a, b, c`. -/
theorem exec_eq_fma (f : Form) : exec f = Fma.exec f.toFma := rfl

/-- The value of `mad` for three operands is that of `fma` for the same three. -/
theorem value_eq_fma (f : Form) (a b c : BitVec f.t.width) :
    value f a b c = Fma.value f.toFma a b c := rfl

/-- The same through the arithmetic: the exact `a * b + c` of the decoded operands, rounded
once in the mode of the form, with `.ftz` and `.sat` as `Instructions/Floats.lean` says. -/
theorem value_eq_valueOf (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b c : BitVec f.t.width) :
    value f a b c = Fma.valueOf fmt f.rnd f.ftz f.sat (fmt.decode a) (fmt.decode b) (fmt.decode c) := by
  unfold value Fma.value
  simp only [Form.toFma]
  rw [hf]

/-- A form and its `fma` need the same of their operands. -/
theorem typed_toFma (f : Form) : f.toFma.typed = f.typed := rfl

/-! ## What executing it does

As for `fma` (`Fma.behaves_exec`, `Fma.behaves_exec_nan`, `Fma.not_behaves_exec_nan`), of
which these are the instances. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `mad` does, for a result that is not a NaN.** If the sources read as `x`, `y`,
`z`, the destination can be written, and the value has the encoding `n`, the program has
one behaviour: the destination is set to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y z : BitVec f.t.width}
    {n : Nat} (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hc : Interp.Reads d id f.t f.c s z)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f x y z ≠ .nan)
    (hn : fmt.encode? (value f x y z) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) :=
  Fma.behaves_exec f.toFma hf ha hb hc hw hv hn

/-- **What `mad` does, for a NaN.** The oracle is asked for the bits; if its answer is a NaN
of the type, the program has one behaviour: the destination is set to the answer, the
answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y z bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f x y z = .nan) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) :=
  Fma.behaves_exec_nan f.toFma hf ha hb hc hw hv hask hnan

/-- For a NaN, an answer of the oracle that is not a NaN is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y z bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hv : value f x y z = .nan)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = false) (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out :=
  Fma.not_behaves_exec_nan f.toFma hf ha hb hc hv hask hnan out

end Laws

end MadFloat

end Instructions

end PTX
