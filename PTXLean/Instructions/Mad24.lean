module

public import PTXLean.Instructions.Mul24
public import PTXLean.Instructions.MadInt

/-!
# `mad24` (9.7.1.7)

```
mad24.mode.type  d, a, b, c;      .mode = { .hi, .lo }
mad24.hi.sat.s32 d, a, b, c;      .type = { .u32, .s32 }
```

"Compute the product of two 24-bit integer values held in 32-bit source registers, and add a
third, 32-bit value to either the high or low 32-bits of the 48-bit result":

```
t = a * b;
d = t<47..16> + c;   // for .hi variant
d = t<31..0> + c;    // for .lo variant
```

"All operands are of the same type and size." `.sat` "limits result of 32-bit signed
addition to MININT..MAXINT (no overflow). Applies only to .s32 type in .hi mode."

| Form | | Checked |
|---|---|---|
| `mad24.hi` and `mad24.lo` with `.u32` and `.s32`, where `a` and `b` hold 24-bit values of the type | defined: the product of `a` and `b` as `mul24` has it (`Mul24.Mode.value`: exact, as 48 bits, two's complement for `.s32`), its bits 47..16 (`.hi`) or 31..0 (`.lo`), plus `c`, modulo `2^32` | the device: random programs, and the probe for each of the four forms |
| `mad24.hi.sat.s32`, where `a` and `b` hold 24-bit values of `.s32` | defined: the bits 47..16 of the product and `c`, each read as a signed 32-bit number, added exactly, and the sum limited to `-2^31 .. 2^31 - 1` (`MadInt.satSum`, the clamp of integer `mad`) | the device: random programs, and the probe with every triple of sixteen edges as `a` and `b` and sixteen values as `c` |
| any of them, where a register `a` or `b` does not hold a 24-bit value of the type | **refused at run time** (`unsupported`): the program stops, naming the first of `a` and `b` that is none (`behaves_exec_wide_a`, `behaves_exec_wide_b`, `wideReason`), as for `mul24`. The section speaks of "24-bit integer values held in 32-bit source registers" and does not say what the instruction makes of a register that holds anything else | the probe prints what the device gives for such sources, as observations |
| the same, with a constant `a` or `b` that is not a 24-bit value of the type (`2^24`, `-1` with `.u32`, `2^23` with `.s32`) | **refused** (`unsupported`) by the decoder, naming the source (`Mul24.constant24`), for the same reason; `ptxas` takes these, so they are PTX | the probe prints what the device gives, as observations |
| `mad24.hi.sat.s32` with a component of a vector register as destination, with a guard or without | **refused** (`unsupported`): the device does not limit the sum there (`docs/deviations.md`, D2, as for `add.sat`, `sub.sat` and `mad.hi.sat.s32`). Seen for the first and the second component of a `.v2 .s32` register and each component of a `.v4 .s32` register, with sums above the range and below it: the high part and `c` are added and cut to 32 bits | the probe records what the device does |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mul24`, `mad` and the other instructions of the group: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `mad24`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the five forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| `.sat` with `.lo` or with `.u32`; a type other than `.u32` and `.s32`; `.wide`; no mode; the type before the mode; `.sat` before the mode | invalid: not in the syntax of the section; `ptxas` agrees | `ptxas` (`scripts/probes/instructions.sh`) |

**A 24-bit value** is what `mul24` calls one (`Mul24.is24`, and `Mul24.lean` says how it is
read): for `.u32` a number 0..2^24-1, whose bits 31..24 are 0; for `.s32` a number
-2^23..2^23-1, whose bits 31..24 are copies of the bit 23. The merger decided this for
`mul24`, and it holds here for `a` and `b`. `c` is "a third, 32-bit value": any 32 bits, a
register or a constant cut to its low 32 bits (4.5.1).

**The sum.** Without `.sat` `c` is added to the part of the product the mode keeps, as bits,
modulo `2^32` (`value_eq_mul24`): `mad24` is `mul24` plus `c`. For `.u32`, of
`0xffffff * 0xffffff = 0xfffffe000001`, `.hi` keeps `0xfffffe00`, and with `c` = `0x200`
the sum wraps to 0. For `.s32` the largest high part is `2^30` (of `-2^23 * -2^23`) and the
smallest is `-2^30 + 2^7` (`0xc0000080`, of `-2^23 * (2^23 - 1)`); `mad24.hi.s32` of
`-2^23`, `-2^23` and `0x7fffffff` is `0xbfffffff`. `mad24.lo` is integer `mad.lo` of the
same type on 24-bit `a` and `b` (`lo_eq_mad_u32`, `lo_eq_mad_s32`), and `mad24.hi` is not
`mad.hi`: of `0x7fffff`, `0x7fffff` and 5 it is `0x3fffff05`, where `mad.hi.s32` gives
`0x4004`.

**`.sat`** limits "the result of 32-bit signed addition", the high part and `c` as signed
numbers: `mad24.hi.sat.s32` of `-2^23`, `-2^23` and `0x7fffffff` is `0x7fffffff`
(`2^30 + 2^31 - 1`, above the range), with `c` = `0x3fffffff` it is `0x7fffffff` exactly and
with `c` = `0x40000000`, one past it, `0x7fffffff` again; of `0x7fffff`, `-2^23` and
`0xbfffff80` it is `0x80000000` exactly, and with `0xbfffff7f` or `0x80000000` the sum
below the range is limited to the same.

**What the device does with `a` or `b` beyond 24 bits** (an observation; the model does not
take it): the reading seen for `mul24`, bits 23..0 of each, sign-extended from the bit 23 for
`.s32`. Every one of the 1,983 cases of the probe executed with such a source gives it, at
`-O0` and at `-O3`.

**What the probe ran.** `scripts/probes/mad24.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, checks the device against the section as read in Python, not against the
model, where `a` and `b` are 24-bit values of the type, and where a guard does not hold; it
prints the cases executed with `a` or `b` beyond 24 bits as observations, with nothing
asserted. For each of the five forms: every pair of the sixteen 24-bit values of `mul24`'s
probe (0, 1, 2, 3, 2^12 - 1, 2^12, 2^12 + 1, 2^23 - 1, 2^23, 2^23 + 1, 2^24 - 1, 2^24 - 2,
`0xaaaaaa`, `0x555555`, `0xcafef0`, `0xabcdef`, as their 24 bits are a value of the type) as
`a` and `b`, with `c` going round sixteen 32-bit values (0, 1, 2, 3, `0x7fffffff`,
`0x80000000`, `0x80000001`, `0x7ffffffe`, `0xffffffff`, `0xfffffffe`, `0x3fffffff`,
`0x40000000`, `0xbfffff80`, `0xbfffff7f`, `0x12345678`, `0xdeadbeef`), and for
`mad24.hi.sat.s32` with every one of the sixteen as `c`; the edges of the sum: the pairs of
24-bit values whose part is the largest and the smallest of all pairs, as a number of the
type (`EXTREMA` in the probe: for `.lo.u32` `257 * 16711935`, whose part is `2^32 - 1`, for
`.lo.s32` `1961 * -5475481` and `256 * -2^23`, whose parts are `2^31 - 1` and `-2^31`), with `c` at both ends of
the range of the type and the `c` that puts the sum at either bound of the range and one
past it, from registers and with constants in every combination of the three positions;
eight values that are not 24-bit values of the type with each of the sixteen as `a` and as
`b`, and every pair of the eight; 64 random triples with 24-bit `a` and `b` and 64 of any 32
bits (a fixed seed); constants as `c` written as `2147483648`, `-2147483648`, `-1`,
`2^32 + 5` and `-2^32 - 1`, `WARP_SZ` in each position, and constants beyond 24 bits as `a`
and `b`; registers of `.u32`, `.s32` and `.b32` as each source and as the destination; a
guard that holds and one that does not; a component of a `.v2` register as destination,
first and second, with a guard and without, and of a `.v4` register; for
`mad24.hi.sat.s32` each component of a `.v2` and a `.v4` register as destination at the
edges of the sum; each component of a `.v2` and of a `.v4` register as `a`, as `b` and as
`c` (the units of `bfe` and `bfi` met faults of the device there, D20 and D26; `mad24` has
none); the destination as each source; one register as `a` and `b`; a source written just
before the instruction by an `add` with a constant, by a `mad24.hi.s32` or a
`mad24.lo.s32` with constants, or by a `mad24.hi.sat.s32` (394 cases, 266 of them with
`.sat`, as D10 found an `add` with a constant folded into an `add.sat`); and the example of
the section. That is 8,512 cases (the probe prints the counts): 6,529 checked, the 6,527
with 24-bit `a` and `b` and 2 with a constant beyond 24 bits under a guard that does not
hold, which keep the destination; the device gives the section's result for every one of
them but the five of D1 and the twenty-four of D2. 1,983 are executed with `a` or `b` beyond
24 bits, and observed. No case with constants differs at `-O0`, also with `c` =
`-2147483648` and with all three constants (D14 found `add.sat.s32` of two constants wrong
there).

**A component as destination without `.sat`** is written as the section says: each of the
four forms into `.x` and `.y` of a `.v2` and `.x` to `.w` of a `.v4` register with the
largest part and `c` at either end of the range of the type, and into `.y`, `.x` and `.v4.w` with other values, without a
guard (60 cases), and into `.x` and `.y` of a `.v2` under a guard that holds (8 cases, which
D1 refuses all the same), the other component kept, at `-O0` and at `-O3`.

**With the optimizer on** (`mad24.py -O3`, which is not the model's toolchain) 38 of the
cases with a preceding instruction differ besides D1 and D2 (`docs/deviations.md`, D10, as
an `add` with a constant before an `add.sat` does): where the assembler
knows the product of `a` and `b` of a `mad24.hi.sat.s32` (both constants, or one of
them the constant 0), and `c` comes from an `add` with a constant, or
from a `mad24.hi.s32` with constants, it does not give the limited sum of the value `c`
has: it adds the constants first and limits one sum. So `add.u32 x, u, 2147483648` with `u` = `0x16cf561e`, then
`mad24.hi.sat.s32 d, -8388608, 8388607, x`, gives `0x56cf569e`, where the section gives
`0x80000000`. The model does not follow the optimizer and does not change for it.

`scripts/probes/mad24-vectors.py` runs the probe's cases at `-O0` only and writes
`Tests/Instructions/Mad24Vectors.lean`, of the cases in which the instruction is executed and
whose form the model defines (not under a guard that does not hold, not D1, no component as
destination of `.sat`): for those with 24-bit `a` and `b` the three sources and the device's
result, which the model's result is checked against (6,091 triples); for those with `a` or
`b` beyond 24 bits `a` and `b` only, without the device's result, and the check that the
model refuses them (998 pairs). What the device gives beyond 24 bits, and everything of
`-O3`, only the probe has, printed when it runs. `Tests/Instructions/Mad24.lean` has
examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has the
five forms, registers of the 32-bit integer and bit-size types, components of the `.v4 .b32`
register (not as destination of `.sat`), 24-bit integer constants as `a` and `b`, integer
constants and the edges of the sum as `c`, the destination as `c`, and guards; a register
`a` or `b` is made a 24-bit value of the type just before the instruction
(`Harness/InstrFuzz.lean`, `genMad24`), so the random programs run no source beyond 24 bits.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `mad24` under a guard, plain and negated, and a program that
contains such a `mad24` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not hold
was compared.

**The operands** (`IntArith.operandsAdding`, with the destination's type the instruction's).
`a`, `b` and `c` are registers of `.u32`, `.s32` or `.b32` (5.2.1), components of a vector
register of such a type, or integer constants, whose low 32 bits are read (4.5.1); the
destination is such a register. The operands are checked before the guard and the
constants, so a form that is not PTX is invalid whatever they are. `ptxas` refuses a
register of another size, a floating-point or predicate register, a floating-point constant,
the bit bucket ("Result discard mode is not allowed for instruction 'mad24.lo'", where this
follows `ptxas`, which is narrower than the text), a special register ("Special register
argument not allowed") and a whole vector register.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all target
architectures": a form names its type as a feature and nothing else, and there is no row for
it in the feature table. Asked of `ptxas` for PTX 9.2 and `sm_120` only.

**The modifiers.** A mode and then a type, or `.hi`, `.sat` and `.s32` in this order, once
each (`MadInt.modifiers`). `ptxas` refuses `mad24.lo.sat.s32` ("Illegal modifier '.sat' for
instruction 'mad24.lo'"), `mad24.hi.sat.u32` ("Modifier '.sat' does not apply to '.u32'
type"), no mode, the type before the mode and `.sat` before the mode ("Not a name of any
known instruction: 'mad24'"), two modes, `.wide` ("Unknown modifier '.wide'"), `.cc`, a
rounding mode, `.ftz`, and the types `.u64`, `.s64`, `.b32`, `.u16` and `.f32` ("Unexpected
instruction types specified for 'mad24.lo'").

**Where this follows the spec, and `ptxas` takes more**: `.sat` after the type
(`mad24.hi.s32.sat`) and `.sat` twice (`mad24.hi.sat.sat.s32`, `mad24.hi.sat.s32.sat`),
which the syntax of the section does not have; the address of a variable with an offset
(`g+4`) and the name of a device function or of the kernel as a source, which the spec gives
to `mov` (9.7.10.3); and a register of type `.f16x2` as a source or the destination, which
5.2.1 does not make compatible with an integer type (`DataType.compatible`). Each is a probe
of `scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these forms was
not looked at.

"`mad24.hi` may be less efficient on machines without hardware support for 24-bit multiply"
says nothing of the result, and the model has nothing of it.

The definition is of a module assembled with `ptxas -O0` (`docs/design.md`, 9.1); what the
optimizer folds into `mad24.hi.sat.s32` is recorded in `docs/deviations.md`, D10.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mad24

open IntArith (operandsAdding)
open Mul24 (Mode is24 constant24)

/-- `mad24.mode.t dst, a, b, c`, or with `sat` `mad24.hi.sat.s32 dst, a, b, c` -/
structure Form where
  mode : Mode
  sat  : Bool
  t    : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with its type: "All operands are of
the same type and size". -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b && Sem.canRead f.t f.c

/-- Why an instruction is not defined where the source `which` (`a` or `b`) does not hold a
24-bit integer value of the type (`Mul24.is24`): a constant, when it is decoded, and a
register, when the program runs. -/
def wideReason (which : String) : String :=
  "mad24: " ++ which ++ " does not hold a 24-bit integer value of the type"

/-- Which form an instruction is: a mode and then a type, or `.hi`, `.sat` and `.s32` in this
order (`MadInt.modifiers`), and four operands; `a` and `b` as for `mul24`, `c` a value of the
type (`IntArith.operandsAdding`, with the destination's type the instruction's). The
operands are checked before the guard and the constants, so that a form that is not PTX is
invalid whatever they are. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    match MadInt.modifiers i.mods with
    | some (m, sat, name) =>
      match Mode.ofName? m, DataType.ofName? name with
      | some mode, some t =>
        if !Mul24.types.contains t then invalid "mad24: a type the instruction does not have"
        else if sat && !(mode == .hi && t == DataType.s32) then
          invalid "mad24: .sat applies only to .s32 in .hi mode"
        else
          (operandsAdding "mad24" t t i.guarded dst [a, b] c).bind fun _ =>
            if sat && !Sem.guardSafe dst then
              unsupported "mad24.hi.sat.s32: a component of a vector register as destination"
            else if !constant24 t a then unsupported (wideReason "a")
            else if !constant24 t b then unsupported (wideReason "b")
            else .ok ⟨mode, sat, t, dst, a, b, c⟩
      | _, _ => invalid "mad24: a mode (.hi or .lo) and then a type (.u32 or .s32) are expected"
    | none => invalid "mad24: a mode and a type, or .hi, .sat and .s32, are expected"
  | _ => invalid "mad24: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The result for three operands: the part of the 48-bit product of `x` and `y` the mode
keeps (`Mul24.Mode.value`), plus `z`, modulo `2^32`; with `.sat` the two added as signed
32-bit numbers and the sum limited to MININT..MAXINT (`MadInt.satSum`). -/
def value (f : Form) (x y z : BitVec f.t.width) : BitVec f.t.width :=
  let p := f.mode.value f.t x y
  if f.sat then MadInt.satSum p z else p + z

/-- The program: `a`, `b` and `c` are read; where `a` and `b` hold 24-bit values of the type,
the part of their product the mode keeps plus `c` is written; where one does not, the model
has no meaning for the instruction, and the program stops naming the first that does not. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  let z ← Sem.read f.t f.c
  if !is24 f.t x then Sem.unsupported (wideReason "a")
  else if !is24 f.t y then Sem.unsupported (wideReason "b")
  else do
    Sem.write f.t f.dst (value f x y z)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `mad24` does.** If the sources read as `x`, `y` and `z`, with `x` and `y` 24-bit
values of the type, and the destination can be written, the program has one behaviour: the
destination is set to the part of the 48-bit product the mode keeps plus `z` (limited, with
`.sat`), nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y z : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z)
    (hx : is24 f.t x = true) (hy : is24 f.t y = true)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f x y z) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.t f.c).bind fun z =>
    if !is24 f.t x then Sem.unsupported (wideReason "a")
    else if !is24 f.t y then Sem.unsupported (wideReason "b")
    else (Sem.write f.t f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hx, hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **`a` not a 24-bit value has no meaning in the model**: if `a` reads as `x`, which is not
a 24-bit value of the type, and `b` and `c` can be read, the program stops as unsupported
naming `a`, and changes nothing. -/
theorem behaves_exec_wide_a {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y z : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hx : is24 f.t x = false) :
    Interp.Behaves d id (exec f) s (.error (.unsupported (wideReason "a"))) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.t f.c).bind fun z =>
    if !is24 f.t x then Sem.unsupported (wideReason "a")
    else if !is24 f.t y then Sem.unsupported (wideReason "b")
    else (Sem.write f.t f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hx, Bool.not_false, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- **`b` not a 24-bit value has no meaning in the model**: if `a` reads as a 24-bit value of
the type, `b` as `y`, which is not one, and `c` can be read, the program stops as unsupported
naming `b`, and changes nothing. -/
theorem behaves_exec_wide_b {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y z : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hx : is24 f.t x = true) (hy : is24 f.t y = false) :
    Interp.Behaves d id (exec f) s (.error (.unsupported (wideReason "b"))) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.t f.c).bind fun z =>
    if !is24 f.t x then Sem.unsupported (wideReason "a")
    else if !is24 f.t y then Sem.unsupported (wideReason "b")
    else (Sem.write f.t f.dst (value f x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind]
  simp only [hx, hy, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- **`mad24` is `mul24` plus `c`**: without `.sat` the result is what `mul24` of the mode and
the type gives for `a` and `b` (`Mul24.Mode.value`), plus `c` modulo `2^32`. With the program
of each (`behaves_exec` here and `Mul24.behaves_exec`) this says: for 24-bit `a` and `b`,
`mad24.lo` writes what `mul24.lo` writes plus `c`, and `mad24.hi` what `mul24.hi` writes plus
`c`. -/
theorem value_eq_mul24 (f : Form) (h : f.sat = false) (x y z : BitVec f.t.width) :
    value f x y z = f.mode.value f.t x y + z := by
  simp [value, h]

/-- **`mad24.lo` is `mad.lo` on 24-bit values**: where `a` and `b` are 24-bit values of the
type, `mad24.lo` gives the result of integer `mad.lo` of the same type (9.7.1.4,
`MadInt.value`), by `Mul24.lo_eq_mul_u32` and `Mul24.lo_eq_mul_s32`. -/
theorem lo_eq_mad_u32 {x y z : BitVec 32} (hx : is24 .u32 x = true) (hy : is24 .u32 y = true) :
    value (Form.mk .lo false .u32 .bucket .bucket .bucket .bucket) x y z =
      MadInt.value (MadInt.Form.mk .lo false .u32 .bucket .bucket .bucket .bucket) x y z := by
  exact congrArg (fun p : BitVec 32 => p + z) (Mul24.lo_eq_mul_u32 hx hy)

theorem lo_eq_mad_s32 {x y z : BitVec 32} (hx : is24 .s32 x = true) (hy : is24 .s32 y = true) :
    value (Form.mk .lo false .s32 .bucket .bucket .bucket .bucket) x y z =
      MadInt.value (MadInt.Form.mk .lo false .s32 .bucket .bucket .bucket .bucket) x y z := by
  exact congrArg (fun p : BitVec 32 => p + z) (Mul24.lo_eq_mul_s32 hx hy)

end Mad24

end Instructions

end PTX
