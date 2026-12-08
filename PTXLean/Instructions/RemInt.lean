module

public import PTXLean.Instructions.DivRem

/-!
# `rem`, integer (9.7.1.10)

```
rem.type  d, a, b;     .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Divides a by b, store the remainder in d": `d = a % b;`. "The behavior for negative
numbers is machine-dependent and depends on whether divide rounds toward zero or negative
infinity. Division by zero yields an unspecified, machine-specific value."

| Form | | Checked |
|---|---|---|
| `rem.u16`, `rem.u32`, `rem.u64`, `rem.s16`, `rem.s32`, `rem.s64` | defined: the remainder of `a` by `b`, signed numbers for a signed type and unsigned ones for an unsigned type; for a signed type, where the remainder of the quotient rounded toward zero and that of the quotient rounded toward negative infinity differ, one of the two that the oracle chooses; by zero a value of the type the oracle chooses; the smallest signed number by -1 has no defined behaviour | the device: random programs, and the probe for each of the six forms |
| with `.u64` or `.s64`, a component of a vector register as the destination or as a source | invalid: `ptxas` refuses it ("Parsing error near '.y': syntax error", in its `<builtin>`), as for `div`, which is narrower than the text of the spec (`DivRem.wideComponent`) | `ptxas` (`scripts/probes/instructions.sh`) |
| with a 16- or 32-bit type, under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `div`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `rem` with `.u16`, `.u32`, `.s16` and `.s32`: where the guard is false, the second component of a `.v2` register gets the value of the first; the first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| a floating-point type, `rem.f32` and the others | invalid: chapter 9.7 has no floating-point `rem`, and `ptxas` refuses each | `ptxas` (`scripts/probes/instructions.sh`) |

The form, the decoder and the split into the case the text determines, the one it leaves
to the oracle and the one it leaves undefined are in `Instructions/DivRem.lean`, which the
unit of integer `div` (9.7.1.9) wrote for `div` and `rem`, with the program of an operation
whose section leaves the result between two candidates (`DivRem.execEither`), which this
unit added there; the types and the rule for the operands are in
`Instructions/IntArith.lean`. This file gives the two remainders as the two candidates, and
the instruction its opcode.

**The remainder.** "The type of the operation" says whether `a` and `b` are read as signed
or as unsigned numbers, as for the other instructions of the group (5.2.1); the declared
type of their registers does not. The section says `d = a % b`, and of the sign: "The
behavior for negative numbers is machine-dependent and depends on whether divide rounds
toward zero or negative infinity." It is read so: the remainder is `a - q * b` for the
quotient `q` rounded one of the two ways, and the machine says which.

* Rounded toward zero (`truncated`, `Int.tmod`), the remainder has the sign of the
  dividend: this is the `%` of C, in which "the semantics are described" (9.6).
* Rounded toward negative infinity (`floored`, `Int.fmod`), it has the sign of the divisor.

The two are one value where the remainder is zero or the dividend and the divisor do not
have opposite signs; then that value is written, and the oracle is not asked. Where they
differ (a signed type, a dividend and a divisor of opposite signs, and a division that is
not exact), the section leaves the result to the machine, and the model asks the oracle for
a value of the type that is one of the two (`Sem.choose` with that test;
`DivRem.resultEither`, and `twoWays` says where they differ):
`rem.s32` of -7 by 2 is -1 or 1, of 7 by -2 is 1 or -1, while of -7 by -2 it is -1 and of
-6 by 4 it is -2 or 2. Unsigned there is one remainder, `a mod b`. The remainder of two
values of the type is again a value of the type, in either reading.

**The choice is made anew at each execution.** The oracle is asked every time a `rem`
whose two remainders differ is executed, and nothing ties one answer to the next. So the
model has executions that no machine has: in one program, `rem.s32` of -7 by 2 can give -1
once and 1 the next time, while a machine rounds one way, always. The section speaks of a
machine that rounds one of the two ways; the model has no place for that: the instruction
layer has nothing that is fixed for a whole launch to hold "how this machine rounds", and
the core, which would have to hold it, is locked. What this does is admit more executions
than the section permits, not fewer: every execution of a machine that rounds toward zero,
and every execution of one that rounds toward negative infinity, is an execution of the
model. So what is proved of every execution of a program in the model holds on both
machines, which is the safe side. The price is that a statement which needs two such
results to agree, such as that two `rem` of the same operands give the same value, is not
provable in this model, though it holds on either machine. Raised by the reviewer and
decided by the merger.

**What the text does not determine.**

* **The sign**, where the two remainders differ: the oracle chooses one of the two (above).
* **A divisor of zero**: "an unspecified, machine-specific value". The oracle is asked for
  a value of `n` bits, for the type of the instruction, of which the model says nothing
  more (`DivRem.resultEither`). A constant divisor counts with its low `n` bits, so
  `rem.u16 d, a, 65536` divides by zero.
* **The smallest signed number by -1** (`-2^(n-1) % -1`): the quotient `2^(n-1)` is no value
  of the type. "The semantics are described using C" (9.6), and in C `a % b` has no
  defined behaviour where `a / b` cannot be represented; the section makes an exception for
  a divisor of zero only. So the program has no defined behaviour there (`Sem.undefined`,
  `DivRem.overflowReason`, whose reason names `rem`), as for `div`. This is the
  conservative choice of the merger: both remainders, of either rounding, are 0 there, the
  device gives 0, and the note of the section, which speaks only of the rounding, could be
  read to give 0.

  With `.s16` there is more to say. "The semantics of 16-bit instructions in PTX is
  machine-specific" (9.6.1): on a 32-bit data path "16-bit computations are promoted to
  32-bit computations", and there -32768 divided by -1 is 32768, which fits, and the
  remainder is 0 whichever way the quotient is rounded. That is what the device gives
  (`rem.py`: `rem.s16` of `0x8000` by `0xffff`, from registers and from constants, 0).
  The model does not define `rem.s16` of this pair either: it keeps the reading of a 16-bit
  data path, as for the other signed types and as `DivInt.lean` does for `div`. It claims
  nothing about the device there, and a proof that holds of the model does not rest on a
  value the spec leaves to the machine.

What the device gives in all three cases was **observed**, and is not the definition (RTX
5090, CUDA 13.2, `ptxas -O0` and `-O3` alike, `scripts/probes/rem.py`): where the two
remainders differ, the remainder of C, with the sign of the dividend, for every
combination of signs that was run; by zero all ones, `2^n - 1`, for each of the six types
and every dividend that was run, also a negative one with a signed type (so -1 whatever the
sign, and not the dividend); and the smallest signed number by -1 gives 0. Both from
registers and from constants, a constant divisor of zero too (`rem.s32 d, a, 0` and
`rem.u64 d, 3, 0`; `ptxas` assembles them without a word, with the optimizer and without).
The random programs teach these answers to the oracle (`Harness/InstrFuzz.lean`,
`remAnswer`): by zero all ones, and where the two remainders differ the one of C, so that a
program with such a `rem` can be compared with the device; the comparison is of the state
at the end of the program, so a result that a later instruction overwrites is not
compared, and what is shown is that the device gives what was observed, not that the spec
says so. The probe is what observes each result directly. The random programs never take
the remainder of the smallest signed number by -1 (`genRemInt` says how), since a program
without a defined behaviour cannot be compared. The vectors
(`Tests/Instructions/RemIntVectors.lean`) record the cases in which the oracle is not asked
for any value of the type, the ones whose two remainders differ among them, and check that
the device's result is one of the two remainders of the model; that it is the truncated one
is the probe's observation, not what the spec fixes.

**What the probe ran.** `scripts/probes/rem.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the
model: where the section allows two remainders, that the device gives one of them, and that
it is the truncated one, as observed; the two cases the text does not determine with what
was observed. For each of the six forms: every pair of the values 0, 1, 2, 3,
`2^(n/2) - 1`, `2^(n/2)`, `2^(n/2) + 1`, `2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 1`,
`2^n - 2`, `0xaaaa...`, `0x5555...`, and the low `n` bits of `0xdeadbeefcafef00d` and
`0x0123456789abcdef`, from registers (256 pairs of each form, among them a divisor of zero
with each dividend of the list and the smallest signed number by -1); the signs: 7, -7, 6,
-6, 1, -1 by 2, -2, 3, -3, 7, -7, 1, -1; integer constants as either source and as both,
within the type and not: negative ones for an unsigned type, `2^n` and more, `2^63` and
`2^64 - 1` with the 16- and 32-bit types, a divisor of zero, and `WARP_SZ`; registers of the
three integer and bit-size types of the size as the sources and as the destination; a
source, the dividend or the divisor, in a register of the bit-size type that a
floating-point instruction wrote (`ld.global.f32` and `add.f32` with the 32-bit forms,
`ld.global.f64` and `add.f64` with the 64-bit ones, `add.rn.f16` with the 16-bit ones),
whose bits the device takes as the section says (for `shl.b64` it does not, D17); a guard
that holds and one that does not, also with a divisor of zero; with the 16- and 32-bit
types a component of a `.v2` register as destination, first and second, with a guard and
without, and as the sources; the destination as the dividend and as the divisor; one
register as both sources; and the example of the section, `rem.s32 x,x,8;`, with -123, 123
and -128. The device gives what the section allows, or in the two cases it does not
determine what was observed, for every case but the four of D1. With the optimizer on
(`rem.py -O3`) it gives the same. `scripts/probes/rem-vectors.py` writes what the device
gives into `Tests/Instructions/RemIntVectors.lean` (above), a constant read as the model
reads it (`Const.toBits?`). `Tests/Instructions/RemInt.lean` has examples chosen by hand.
Random programs are those of `lake exe instrfuzz`, which has the six forms, registers of
the integer and bit-size types of the sizes, components of the `.v4 .u32` register as the
destination and as the sources (with `.u32` and `.s32`), integer constants as either
source, a divisor of zero as a constant and in a register, with a signed type a divisor of
-1 (with a dividend that is not the smallest number), and with a signed type remainders
whose two readings differ, and guards. These come from random sources of opposite signs,
and from a branch of `genRemInt` for them, entered one time in ten with a signed type: one
of its two arms (a register made negative and odd, by the constant 2) always gives two
different remainders, -1 and 1; the other (the constant 5 by a register made negative and
odd) does unless the register is -1 or -5, where both remainders are 0. Nothing in the
change counts the executed `rem` whose two remainders differ in the gate's run; the manifest
counts the lines of each arm, which a random constant 2 or 5 can match too.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `rem` under a guard, plain and negated, and a program that
contains such a `rem` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to
the appropriate size", 4.5.1): `rem.u16 d, a, 65539` takes the remainder by 3 and
`rem.u32 d, a, -1` by `0xffffffff`; `ptxas` takes them and the device gives these
remainders. A floating-point constant is not a source: none has a value of an integer type
(`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`IntArith.operands`). A source is a register of the type of the
instruction, of the other integer type of its size or of the bit-size type of its size
(5.2.1), a component of a vector register of such a type (16 and 32 bits), or an integer
constant. The destination is such a register. `ptxas` refuses a floating-point register of
the size (`.f16`, `.f32`, `.f64`) and a register of another size. A source in a register of
the bit-size type that a floating-point instruction wrote is its bits (the probe).

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else, and there is
no row for it in the feature table. Asked of `ptxas` for PTX 9.2 and `sm_120` only.

**The modifiers.** One, the type: `rem` without a type is not PTX, nor with two types, and
`.b16`, `.b32`, `.b64`, `.u8`, `.s8`, `.pred` and the packed integer types are no types of
it; `ptxas` refuses each. Neither is a modifier of the other instructions of the group
(`.lo`, `.hi`, `.wide`, `.sat`, `.cc`) or of floating-point instructions (`.rn`, `.rz`,
`.full`, `.approx`, `.ftz`) one of `rem`; `ptxas` refuses each with an integer type.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed"); and with a 64-bit type
no operand is a component of a vector register (the table above). A special register is not
a source, which the spec says itself: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) as a source with a 16- or 32-bit type, and the name of a device function or
of the kernel as a source with a 32-bit type, which the spec gives to `mov` (9.7.10.3);
and a register of type `.f16x2` as a 32-bit source or destination, which 5.2.1 does not make
compatible with an integer type (`DataType.compatible`). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these forms was
not looked at.

**No other instruction has this opcode.** Chapter 9.7 has no floating-point `rem`, so every
`rem` is this file's (`claims`), and is integer `rem` or not PTX: `rem.f32` is not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on, the cases the text does
not determine among them.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace RemInt

open IntArith

/-- `rem.t dst, a, b` -/
abbrev Form := DivRem.Form

/-- Every `rem` is this file's: chapter 9.7 has no floating-point `rem`. -/
def claims (i : LInstr) : Bool := i.opcode == "rem"

def decode (i : LInstr) : Except DecodeError Form := DivRem.decode "rem" i

def features (f : Form) : List Feature := DivRem.features f

/-- The remainder of `x` by `y` with the quotient rounded toward zero, which has the sign
of the dividend (the `%` of C): of the two read as signed numbers for a signed type, and as
unsigned ones otherwise. -/
def truncated (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  if t.elem.isSignedInt then BitVec.ofInt _ (x.toInt.tmod y.toInt)
  else BitVec.ofNat _ (x.toNat % y.toNat)

/-- The remainder of `x` by `y` with the quotient rounded toward negative infinity, which
has the sign of the divisor: of the two read as signed numbers for a signed type, and as
unsigned ones otherwise, where it is `truncated`. -/
def floored (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  if t.elem.isSignedInt then BitVec.ofInt _ (x.toInt.fmod y.toInt)
  else BitVec.ofNat _ (x.toNat % y.toNat)

/-- The two remainders differ: "the behavior for negative numbers is machine-dependent". -/
def twoWays (t : DataType) (x y : BitVec t.width) : Bool :=
  DivRem.differ truncated floored t x y

/-- The program of `rem.t d, a, b`: the shared program of an operation with two candidate
results, the two remainders (`DivRem.execEither`). Where the text determines the result
and the two remainders agree, it is written; where they differ, a value the oracle chooses
among the two; by zero a value of the type the oracle chooses; the smallest signed number
and -1 have no defined behaviour. -/
def exec (f : Form) : Prog Eff Control := DivRem.execEither "rem" truncated floored f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  DivRem.typed_of_decode h

/-- Unsigned there is one remainder. -/
theorem twoWays_unsigned {t : DataType} (h : t.elem.isSignedInt = false) (x y : BitVec t.width) :
    twoWays t x y = false := by
  simp [twoWays, DivRem.differ, truncated, floored, h]

variable {d : Decls} {id : ThreadId} {s : Exec}

/-- **What `rem` does where the text determines it.** If the sources read as `x` and `y`,
`y` is not zero, the two are not the smallest signed number and -1, the two remainders are
one value, and the destination can be written, the program has one behaviour: the
destination is set to the remainder, nothing else changes, and control goes on to the next
instruction. The oracle is not asked. -/
theorem behaves_exec (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : DivRem.determined f.t x y = true) (hone : twoWays f.t x y = false)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (truncated f.t x y) s)) :=
  DivRem.behaves_agree "rem" truncated floored f ha hb hdet hone hw

/-- **Where the two remainders differ**: the oracle is asked for `t.width` bits, and with an
answer `v` that is one of the two remainders the program has one behaviour: the destination
is set to `v`, with that answer used up, nothing else changes, and control goes on to the
next instruction. -/
theorem behaves_exec_twoWays (f : Form) {x y v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : DivRem.determined f.t x y = true) (htwo : twoWays f.t x y = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hv : v = truncated f.t x y ∨ v = floored f.t x y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst v s')) :=
  DivRem.behaves_either "rem" truncated floored f ha hb hdet htwo hask hv hw

/-- **Where the two remainders differ, nothing else is a result**: an answer of the oracle
that is neither remainder is no behaviour, whatever follows. -/
theorem not_behaves_exec_twoWays (f : Form) {x y v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hdet : DivRem.determined f.t x y = true) (htwo : twoWays f.t x y = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hv : ¬ (v = truncated f.t x y ∨ v = floored f.t x y))
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out :=
  DivRem.not_behaves_either "rem" truncated floored f ha hb hdet htwo hask hv out

/-- **What `rem` does by zero.** The oracle is asked for a value of the type, and with its
answer `v` the program has one behaviour: the destination is set to `v`, nothing else
changes, and control goes on to the next instruction. -/
theorem behaves_exec_byZero (f : Form) {x v : BitVec f.t.width} {s' : Exec}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s 0)
    (hask : Interp.ask (.bits f.t.width) s = .ok (v, s'))
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst v s')) :=
  DivRem.behaves_either_byZero "rem" truncated floored f ha hb hask hw

/-- **The smallest signed number by -1 has no defined behaviour.** -/
theorem behaves_exec_overflow (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hov : DivRem.overflows f.t x y = true) :
    Interp.Behaves d id (exec f) s (.error (.undefined (DivRem.overflowReason "rem"))) :=
  DivRem.behaves_either_overflow "rem" truncated floored f ha hb hov

end RemInt

end Instructions

end PTX
