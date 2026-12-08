module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.Neg

/-!
# `neg`, floating point (9.7.3.10)

```
neg{.ftz}.f32  d, a;
neg.f64        d, a;
```

"Negate the sign of a and store the result in d": `d = -a`.

| Form | | How it was checked |
|---|---|---|
| `neg.f32`, `neg.ftz.f32` | defined: the value of the operand with its sign changed; with `.ftz` the operand flushed first | against an RTX 5090: each form on the same 53 operands, and the kinds of operand below (`scripts/probes/neg-float.py`), the results recorded in `Tests/Instructions/NegFloatVectors.lean` (90 sources for each form) and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `neg.f64` | defined, the same | the same, on 53 double-precision operands (81 sources) |
| a NaN operand | defined: a NaN the oracle chooses, for both types | the probe prints the device's NaN beside each case, as an observation (below) |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants `0f` (`.f32`), `0d` and decimal | defined | the probe, in each of the three forms; random programs, with constants written `0f` and `0d` only: the fuzzer writes no decimal constant, so that spelling is checked by the probe alone |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, `.x` and `.y` of a `.v2 .f64`, with a number and with a NaN; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, in each form, with a starting value of its own in each component |
| `.ftz` with `.f64`; a rounding modifier, `.sat`, `.approx`, `.full`, `.cc`, `.relu`; `.ftz` twice; two types, or a type of another section beside `.f32` or `.f64` | invalid | `ptxas` rejects each |
| `.ftz` after the type; `.pred` as a modifier; the name of a device function or of the kernel as the source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not (`units/9.7.3.10.marks`). The device reads such a constant in `neg.f64` as its 32 bits extended with zeros (the probe) |
| a special register as the source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here ("Result discard mode is not allowed for instruction 'neg'"), and the model follows it |

**The value.** Nothing is rounded: the negation of a number of the format is a number of the
format, a zero is the zero of the other sign, an infinity the infinity of the other sign.
`valueOf` is `FVal.neg` of the core, of the operand flushed with `.ftz`, and so a function of
the operand with no part in the machine (`valueOf_eq_neg`, `valueOf_ftz`). The laws
`behaves_exec` and `behaves_exec_nan` say what the instruction does with it.
`Tests/Instructions/NegFloat.lean` checks that the encoding of the result is the operand's
with the sign bit changed, on 512 encodings of each format spread over the exponents.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
operand is a zero of its sign, whose negation is the zero of the other sign. So
`neg.ftz.f32` of `0x00000001` is `0x80000000`, and of `0x80000001` it is `0x00000000`; the
device gives both, from a register and from a constant. A result is never subnormal then
(`isTiny_valueOf_ftz`), and the model flushes the input only. Without `.ftz` a subnormal
number keeps its bits, its sign changed.

**A NaN.** Two sentences of the spec are about it, and the model admits what either allows:

* the section: "NaN inputs yield an unspecified NaN. Future implementations may comply with
  the IEEE 754 standard by preserving payload and modifying only the sign bit." So any NaN,
  for both types; the second sentence allows a future device more, not less;
* the group (9.7.3): "NaN payloads are supported for double-precision instructions";
  "Single-precision instructions return an unspecified NaN". For `.f64` the first could be
  read as asking that the payload of the operand is kept; it does not say with which sign
  or whether a signalling NaN stays one, and the section says "unspecified" for both types.

What either allows is any NaN of the format, for both types: the result is a NaN the oracle
chooses (`writeFloat`), also a signalling one, as for every floating-point instruction here
(`Instructions/Floats.lean`). What the device gives, as an observation, with `ptxas -O0`
(`scripts/probes/neg-float.py`, the lines "the device's NaN" and "an observation"):

* `.f32`, with `.ftz` and without, a NaN in a register: always `0x7fffffff`, quiet and
  signalling NaNs of either sign with payloads alike. Seen once by hand, and not checked by
  the gate: in the disassembly of a small module assembled with `ptxas -O0 -arch=sm_120`
  (`cuobjdump -sass`), `neg.f32` is an addition to `-0` (`FADD R, -RZ, -R`), and `neg.f64`
  one in double precision (`DADD`), which would explain these NaNs;
* `.f64`, a NaN in a register: the operand's NaN made quiet, with its payload and its sign;
  the sign is not changed (`0xfff80000000002a5` gives `0xfff80000000002a5`);
* a constant: `ptxas` evaluates the instruction itself. For `neg.f32` and `neg.f64` the
  result is the constant with its sign changed; in single precision a signalling NaN is made
  quiet (`0f7f800001` gives `0xffc00001`), in double precision it stays signalling
  (`0d7ff0000000000001` gives `0xfff0000000000001`). With `.ftz` and a constant the device
  gives `0x7fffffff`;
* with the optimizer on (`neg-float.py -O3`, by hand on 2026-12-08) every case agrees with
  the section as at `-O0`, and the NaNs are others again: `neg.ftz.f32` of a constant is the
  constant with its sign changed, and `neg.f32` under a guard that holds gives the NaN in a
  register with its sign changed (`0x7fc002a5` gives `0xffc002a5`).

So one form has several NaNs, depending on the operand's kind, on `.ftz`, on a guard and on
the optimizer: no rule is built in.

**What the probe ran.** `scripts/probes/neg-float.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, compares the device with the section as read in Python, not with
the model. For each of the three forms: the operands (53 for each type) are both zeros,
the smallest and the largest subnormal number of either sign and two more subnormal
numbers, the smallest normal number of either sign, one, minus one, two, `3/4`, the largest
number of either sign, both infinities, eleven NaNs (quiet and signalling, of either sign,
with payloads), and 24 encodings of pseudo-random bits; in each form further: constants of
these values (`0f` and `0d` for `.f32`, among them a NaN, one that is no single, `2^-150`,
which is the tie between zero and the smallest subnormal single and is rounded to zero, and
the double just above it; `0d` for `.f64`; and three decimal ones), registers of
the bit-size type as source, as destination and as both, components of a `.v2` (and of a
`.v4` with `.f32`) as the source, a guard that holds and one that does not with a register
as destination, the destination as the source, and a component as destination without a
guard, under a guard that holds and under one that does not, with a number and with a NaN.
That is 376 cases and three of `STRICT_CASES`; the device gives what the section says for
every one but those of D1. `scripts/probes/neg-float-vectors.py` writes what the device
gives into `Tests/Instructions/NegFloatVectors.lean` for the cases in which the instruction
is executed and whose form the model defines (261 sources), where the model's result is
checked against every row, a constant read as the model reads it (`Const.toBits?`), and a
NaN of the model asks for a NaN of the device. The example of the section, `neg.ftz.f32
x,f0;`, is among the forms the probe runs.

**What the random programs show.** The generator (`genNegFloat` in `Harness/InstrFuzz.lean`)
has the three forms with registers of the type and of the bit-size type, components of the
vector register (`.f32`), the destination as the source, constants and guards. The harness
answers the oracle as the device does from a register at `-O0`: `0x7fffffff` in single
precision, and in double precision the operand made quiet. After a constant source, whose NaN
`ptxas` chooses (above), the result is replaced at once by a fixed NaN when it is one, so
the random programs do not compare that NaN; a component as destination gets no constant. So
the random programs show that the registers and the memory agree at the end of the program;
a value overwritten in between is not compared.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `neg` under a guard, plain and negated, and a program that
contains such a `neg` ends in the same state in the model and on the device; a program does
not record whether a guard held.

**The operands.** The source and the destination are registers of the type or of the
bit-size type of its size (5.2.1), or components of a vector register of such a type; the
source can also be a constant. A double-precision constant (`0d`, or a decimal number) is
"converted to the appropriate floating-point size" (4.5.2), to the nearest single for
`.f32`; the device gives that for `0d3fb999999999999a` (0.1), for `0d3690000000000000`
(`2^-150`, a tie, rounded to zero: `neg` gives `-0`) and for the double just above it
(rounded to the smallest subnormal single). `ptxas` refuses an integer constant, `WARP_SZ`, a register of an
integer type or of another size, and a whole vector register.

**Versions and targets.** "Introduced in PTX ISA version 1.0." "`neg.f32` supported on all
target architectures. `neg.f64` requires `sm_13` or higher." A form names its type
(`features`), and the type `.f64` needs `sm_13` (`Instructions/Features.lean`), so no
feature row is needed. The note "sm_1x: `neg.f32` flushes subnormal inputs and results to
sign-preserving zero" is about targets below the floor of the model's semantics (`sm_70`),
as for `add`; `neg.f64` "supports subnormal numbers" there as everywhere.

**The other instructions with this opcode.** Integer `neg` (9.7.1.12, `Neg.lean`) claims a
`neg` that names an integer type or no floating-point type (`Neg.claims`). Of the others this
file claims those that name `.f32` or `.f64` (`claims`); `neg.f16.f32` is so this file's, and
not PTX. One that names a half-precision type and neither of these, `neg{.ftz}.f16`,
`neg{.ftz}.f16x2`, `neg.bf16`, `neg.bf16x2` (9.7.4.5), is left to no file and decodes as not
defined yet; so does `neg.f32x2`, which is no form of any section and which `ptxas` refuses
(`negf-f32x2` of `scripts/probes/instructions.sh`, marked `COARSE` there: the decoder says
not defined where `ptxas` says not PTX).

Floating-point `abs` (9.7.3.9) has the same shape and is a unit of its own; nothing is shared
with it here. What both could share later: the form (`ftz`, `t`, `dst`, `a`), `rank` and
`inOrder`, the decoder up to the opcode, and the laws, with `FVal.neg` or `FVal.abs` as the
value.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). Checked
besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example for
each probe in `Tests/Instructions/NegFloat.lean`) and by the sweep (`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace NegFloat

/-- `neg{.ftz}.t dst, a`. -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The types of the section. -/
def types : List DataType := [.f32, .f64]

/-- The instruction is floating-point `neg`: a `neg` that names `.f32` or `.f64` and that
integer `neg` does not claim, so one that names no integer type (`Neg.claims`). A `neg`
that names a half-precision type and neither of these (9.7.4.5) is left to no file, and
decodes as not defined yet. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "neg" && !Neg.claims i && i.mods.any fun m => m == "f32" || m == "f64"

/-- The operands of the form can be read and written with its type, which is one of the
section; `.ftz` is single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (!f.ftz || f.t == .f32) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `neg{.ftz}.f32`: `.ftz`, then the
type. -/
def rank (m : String) : Nat := if m == "ftz" then 0 else 1

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

A component of a vector register as destination is defined without a guard. Under a guard
it is not: where the guard does not hold the device writes the first component into the
others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let ftz := i.mods.contains "ftz"
  let names := i.mods.filter (· != "ftz")
  if (i.mods.filter (· == "ftz")).length > 1 then invalid "neg: .ftz twice"
  else if !inOrder i.mods then
    invalid "neg: the modifiers are not in the order of the syntax: .ftz, then the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "neg: not a type"
      | some t =>
        if !types.contains t then invalid "neg: a type the instruction does not have"
        else if t == .f64 && ftz then invalid "neg: .ftz applies only to .f32"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "neg: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "neg: a guarded write to a component of a vector register"
        else .ok ⟨ftz, t, dst, a⟩
    | _, _ => invalid "neg: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0";
"`neg.f32` supported on all target architectures", "`neg.f64` requires `sm_13` or higher",
which is what the type `.f64` needs. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- What `neg` gives for a value: the value with its sign changed; with `ftz` the input
flushed first. Nothing is rounded. A NaN gives a NaN, which the oracle chooses. -/
def valueOf (fmt : FloatFormat) (ftz : Bool) (a : FVal) : FVal :=
  (if ftz then flush fmt a else a).neg

/-- The value of the form for the bits of its operand; a NaN stands for whichever NaN the
oracle chooses. -/
def value (f : Form) (a : BitVec f.t.width) : FVal :=
  match formatOf f.t with
  | some fmt => valueOf fmt f.ftz (fmt.decode a)
  | none     => .nan

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (writeFloat f.t f.dst (value f a)).bind fun _ =>
    Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## The value

`d = -a`, with nothing rounded: the value of the result is the value of the operand with
its sign changed, a function of the operand alone. -/

/-- **Without `.ftz` the value is the negation of the operand's value**, a zero and an
infinity with the other sign, a NaN a NaN. -/
theorem valueOf_eq_neg (fmt : FloatFormat) (a : FVal) : valueOf fmt false a = a.neg := rfl

/-- With `.ftz` it is the negation of the operand flushed: a number below the smallest
normal number gives the zero of the other sign. -/
theorem valueOf_ftz (fmt : FloatFormat) (a : FVal) : valueOf fmt true a = (flush fmt a).neg :=
  rfl

/-- Negating twice gives the value back. -/
theorem valueOf_valueOf (fmt : FloatFormat) (a : FVal) :
    valueOf fmt false (valueOf fmt false a) = a := FVal.neg_neg a

/-- The result is a NaN exactly when the operand is one. -/
theorem valueOf_isNaN (fmt : FloatFormat) (ftz : Bool) (a : FVal) :
    (valueOf fmt ftz a).isNaN = a.isNaN := by
  have hneg (x : FVal) : x.neg.isNaN = x.isNaN := by cases x <;> rfl
  have hflush : (flush fmt a).isNaN = a.isNaN := by
    unfold flush
    split
    · next h => cases a <;> simp_all [isTiny, FVal.isNaN]
    · rfl
  unfold valueOf
  cases ftz <;> simp [hneg, hflush]

/-- Changing the sign does not make a number tiny, nor a tiny number other than tiny. -/
theorem isTiny_neg (fmt : FloatFormat) (a : FVal) : isTiny fmt a.neg = isTiny fmt a := by
  cases a <;> simp [isTiny, FVal.neg, Rat.abs_neg]

/-- **With `.ftz` the result is never below the smallest normal number**: so the flush of a
result that the section names has nothing to do, and the model flushes the input only. -/
theorem isTiny_valueOf_ftz (fmt : FloatFormat) (a : FVal) :
    isTiny fmt (valueOf fmt true a) = false := by
  rw [valueOf_ftz, isTiny_neg]
  unfold flush
  split
  · rfl
  · next h => simpa using h

/-! ## What executing it does

The destination is set to the encoding of `value`, or for a NaN to the answer of the
oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `neg` does, for a result that is not a NaN.** If the source reads as `x`, the
destination can be written, and the value has the encoding `n`, the program has one
behaviour: the destination is set to `n`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x : BitVec f.t.width}
    {n : Nat} (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hw : Interp.Writes d id f.t f.dst s) (hv : value f x ≠ .nan)
    (hn : fmt.encode? (value f x) = some n) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (BitVec.ofNat _ n) s)) := by
  unfold exec
  rw [ha.behaves_bind, behaves_writeFloat_bind hf hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `neg` does, for a NaN.** The oracle is asked for the bits; if its answer is a NaN
of the type, the destination is set to it, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hv : value f x = .nan) (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hv, behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

end Laws

end NegFloat

end Instructions

end PTX
