module

public import PTXLean.Instructions.IntArith

/-!
# `mul24` (9.7.1.6)

```
mul24.mode.type  d, a, b;     .mode = { .hi, .lo }
                              .type = { .u32, .s32 }
```

"Compute the product of two 24-bit integer values held in 32-bit source registers, and
return either the high or low 32-bits of the 48-bit result":

```
t = a * b;
d = t<47..16>;    // for .hi variant
d = t<31..0>;     // for .lo variant
```

"All operands are of the same type and size."

| Form | | Checked |
|---|---|---|
| `mul24.hi` and `mul24.lo` with `.u32` and `.s32`, where both sources hold 24-bit values of the type | defined: the product of the two numbers, exact, as 48 bits (two's complement for `.s32`); `.hi` writes its bits 47..16 and `.lo` its bits 31..0 | the device: random programs, and the probe for each of the four forms |
| the same, where a register source does not hold a 24-bit value of the type | **refused at run time** (`unsupported`): the program stops, naming the first source that is none, `a` or `b` (`behaves_exec_wide_a`, `behaves_exec_wide_b`, `wideReason`). The section speaks of "24-bit integer values held in 32-bit source registers" and does not say what the instruction makes of a register that holds anything else | the probe prints what the device gives for such sources, as observations |
| the same, with a constant source that is not a 24-bit value of the type (`2^24`, `-1` with `.u32`, `2^23` with `.s32`) | **refused** (`unsupported`) by the decoder, naming the source (`constant24`), for the same reason; as `bfe` refuses a constant start or length outside 0..255, but `ptxas` takes these, so they are PTX | the probe prints what the device gives, as observations |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mul` and the other instructions of the group: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `mul24`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the four forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| a type other than `.u32` and `.s32`, `.wide`, no mode, the type before the mode | invalid: not in the syntax of the section; `ptxas` agrees | `ptxas` (`scripts/probes/instructions.sh`) |

**A 24-bit value.** A source is read with the type of the instruction, as 32 bits (a
register, a component of one, or a constant cut to 32 bits, 4.5.1). It holds a 24-bit
integer value of the type (`is24`) where its bits 31..24 are what the value of its bits
23..0 (`low24`) has there as a number of 32 bits: for `.u32` the value is 0..2^24-1 and the
bits 31..24 are 0; for `.s32` it is -2^23..2^23-1 and the bits 31..24 are copies of the bit
23. So `0x00800000` is `2^23` for `.u32` and no 24-bit value for `.s32`; `0xff800000` is
`-2^23` for `.s32` and none for `.u32`; `0x01000000` and `0x80000000` are none for either.

**The product.** Two numbers of 24 bits have a product that fits 48 bits, signed or
unsigned, and `t` is that product exact (`full`). For `.s32`, `t<47..16>` is the bits of the
48-bit two's complement, not the high half of `mul.hi.s32`: `0x7fffff * 0x7fffff =
0x3fffff000001` gives `0x3fffff00` (where `mul.hi.s32` gives `0x3fff`), `-0x800000 *
-0x800000 = 2^46` gives `0x40000000`, `-0x800000 * 0x7fffff`, whose 48 bits are
`0xc00000800000`, gives `0xc0000080`, and `-1 * 1` gives `0xffffffff`. For 24-bit values
`mul24.lo` is `mul.lo` of the same type (`lo_eq_mul_u32`, `lo_eq_mul_s32`): the product of
the two registers modulo 2^32.

**What the device does with a source beyond 24 bits** (an observation; the model does not
take it). With `ptxas -O0` and with `-O3`, the device reads such a source as its bits 23..0,
a 24-bit number, sign-extended from the bit 23 for `.s32`, and computes the product of
those. It takes neither the whole 32-bit value nor, for `.s32`, the low 24 bits as an
unsigned number. So `mul24.lo.s32` of `0x01000000` and 1 gives 0, of `0xff7fffff` and 1
gives `0x7fffff`, and of `0x00800000` and 1 gives `0xff800000`. This was seen first on a
grid of eighteen values (0, 1, 3, `0x7fffff`, `0x800000`, `0xffffff`, `0x123456`,
`0xabcdef`, `0x01000000`, `0xff800000`, `0xff7fffff`, `0x80000000`, `0xffffffff`,
`0x7fffffff`, `0x7f800000`, `0xff000001`, `0x12345678`, `0xfedcba98`), every ordered pair,
for each of the four forms, from two registers, from two constants, and from a register and
a constant either way: 5,184 cases, all of them giving that reading at `-O0` and at `-O3`.
The grid is part of the probe (`GRID`). Of its cases, 904 have two 24-bit values and are
checked; the 4,280 others are observations, and every one gives that reading. Of the whole
probe, 5,928 cases are executed with a source beyond 24 bits, and every one gives that
reading; beside them are 2 cases with a source beyond 24 bits under a guard that does not
hold (`mul24.hi.u32` and `mul24.lo.u32` of the constants -3 and 7), which are not executed,
show nothing of how a source is read, and are checked as the section says (the destination
keeps its value). The text does not give that
reading, and the model does not add a meaning the text does not give: those cases are
refused (above).

**What the probe ran.** `scripts/probes/mul24.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, checks the device against the section as read in Python, not
against the model, where both sources are 24-bit values of the type, and where a guard does not hold, and prints the
cases executed with a source beyond 24 bits as observations, with nothing asserted. For each of the four
forms: every pair of sixteen 24-bit values of the type (0, 1, 2, 3, 2^12 - 1, 2^12,
2^12 + 1, 2^23 - 1, 2^23, 2^23 + 1, 2^24 - 1, 2^24 - 2, `0xaaaaaa`, `0x555555`, `0xcafef0`,
`0xabcdef`, as their 24 bits are a value of the type: for `.s32` those with the bit 23 set
are negative), among them the four products of `.s32` above; each of eight values that are
not 24-bit values of the type (for `.u32` `0x01000000`, `0xff000000`, `0x80000000`,
`0xffffffff`, `0xff7fffff`, `0x7fffffff`, `0x12345678`, `0xdeadbeef`; for `.s32`
`0x00800000`, `0x00ffffff`, `0x01000000`, `0xff7fffff`, `0x80000000`, `0x7fffffff`,
`0x12345678`, `0xdeadbeef`) with each of the sixteen as `a` and as `b`, and every pair of the
eight; 64 random pairs of 24-bit values and 64 random pairs of 32-bit values (a fixed seed);
integer constants as either source and as both, 24-bit values and not (`2^24`, `-2^23 - 1`,
`2^32 - 1`, `2^32 + 5`), and `WARP_SZ`; registers of `.u32`, `.s32` and `.b32` as the
sources and as the destination; a guard that holds and one that does not; a component of a
`.v2` register as destination, first and second, with a guard and without; each component
of a `.v2` and of a `.v4` register as `a` and as `b`, and a component that holds no 24-bit
value; the destination as a source; one register as both sources; and the grid above. That
is 8,412 cases (the probe prints the counts): 2,484 checked, the 2,482 with 24-bit values
and the 2 under a false guard above, of which the device gives the section's result for every
one but the four of D1; and 5,928 executed with a source beyond 24 bits, observed. With the
optimizer on (`mul24.py -O3`) it gives the same, with the same counts.
`scripts/probes/mul24-vectors.py` runs the probe's cases at `-O0` only and writes
`Tests/Instructions/Mul24Vectors.lean`, of the cases in which the instruction is executed and
whose form the model defines (not under a guard that does not hold, not D1): for those with
24-bit values the two sources and the device's result, which the model's result is checked
against (2,126 pairs of sources); for those with a source beyond 24 bits the two sources
only, without the device's result, and the check that the model refuses them (2,818 pairs).
What the device gives beyond 24 bits, and everything of `-O3`, only the probe has, printed
when it runs.
`Tests/Instructions/Mul24.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has the four forms, registers of the 32-bit integer and
bit-size types, components of the `.v4 .b32` register, 24-bit integer constants as either
source, and guards; a register source is made a 24-bit value of the type just before the
instruction (`Harness/InstrFuzz.lean`, `genMul24`), so the random programs run no source
beyond 24 bits.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `mul24` under a guard, plain and negated, and a program that
contains such a `mul24` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**The operands** (`IntArith.operands`). A source is a register of `.u32`, `.s32` or `.b32`
(5.2.1), a component of a vector register of such a type, or an integer constant, whose low
32 bits are read (4.5.1) and must be a 24-bit value of the type (`constant24`; `2^32 + 5` is
5 and is one); the destination is such a register. The operands are checked before the
constants, so a form that is not PTX is invalid whatever its constants. `ptxas` refuses a register of another size, a
floating-point or predicate register, a floating-point constant, the bit bucket ("Result
discard mode is not allowed for instruction 'mul24.lo'", where this follows `ptxas`, which
is narrower than the text), a special register and a whole vector register.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else, and there is
no row for it in the feature table. Asked of `ptxas` for PTX 9.2 and `sm_120` only.

**The modifiers.** A mode and then a type, once each. `ptxas` refuses `mul24.u32` without a
mode and the type before the mode ("Not a name of any known instruction: 'mul24'"), two
modes, `.wide` ("Unknown modifier '.wide'"), `.sat` (which `mad24.hi.s32` has and `mul24`
does not), `.cc`, a rounding mode, `.ftz`, and the types `.u64`, `.s64`, `.b32`, `.b64`,
`.u16`, `.s16`, `.u8`, `.f32` and `.pred` ("Unexpected instruction types specified for
'mul24.lo'").

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as a source, which the
spec gives to `mov` (9.7.10.3); and a register of type `.f16x2` as a source, which 5.2.1
does not make compatible with an integer type (`DataType.compatible`). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these forms was
not looked at.

"`mul24.hi` may be less efficient on machines without hardware support for 24-bit
multiply" says nothing of the result, and the model has nothing of it.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mul24

open IntArith (operands)

/-- `.type = { .u32, .s32 }`. -/
def types : List DataType := [.u32, .s32]

/-- `.mode = { .hi, .lo }`: which 32 bits of the 48-bit product are the result. -/
inductive Mode where
  /-- bits 47..16 -/
  | hi
  /-- bits 31..0 -/
  | lo
deriving DecidableEq, Repr

namespace Mode

/-- The mode a modifier names. -/
def ofName? : String → Option Mode
  | "hi" => some .hi
  | "lo" => some .lo
  | _    => none

end Mode

/-- The 24-bit integer value an operand of type `t` holds: its bits 23..0, read as a signed
number for `.s32` and as an unsigned one for `.u32`. -/
def low24 (t : DataType) (x : BitVec t.width) : Int :=
  if t.elem.isSignedInt then (x.setWidth 24).toInt else ((x.setWidth 24).toNat : Int)

/-- The register holds a 24-bit integer value of the type: the value of its low 24 bits
(`low24`) is the value of the register. For `.u32` the bits 31..24 are 0; for `.s32` they
are copies of the bit 23. -/
def is24 (t : DataType) (x : BitVec t.width) : Bool :=
  BitVec.ofInt t.width (low24 t x) == x

/-- `t = a * b`, the 48-bit result: the product of the two 24-bit values, exact, as 48 bits.
The product of two numbers of 24 bits, signed or unsigned, fits there. -/
def full (t : DataType) (x y : BitVec t.width) : BitVec 48 :=
  BitVec.ofInt 48 (low24 t x * low24 t y)

/-- The part of the 48-bit product the mode keeps: `d = t<47..16>` for `.hi`,
`d = t<31..0>` for `.lo` (with `t.width` 32 for both types). -/
def Mode.value (m : Mode) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  match m with
  | .hi => (full t x y).extractLsb' 16 t.width
  | .lo => (full t x y).extractLsb' 0 t.width

/-- `mul24.mode.t dst, a, b` -/
structure Form where
  mode : Mode
  t    : DataType
  dst  : LAtom
  a    : LAtom
  b    : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- An operand that is no constant, or a constant whose value as the type reads it (its low
32 bits, `Const.toBits?`) is a 24-bit value of the type. `ptxas` takes any integer constant;
for one that is not a 24-bit value the section gives no result, as for a register that holds
none, and the decoder refuses it, as `bfe` refuses a start or a length outside 0..255
(`Bfe.fieldConstant`). A constant with no value of the type is left to `Form.typed`. -/
def constant24 (t : DataType) : LAtom → Bool
  | .imm c =>
    match c.toBits? t with
    | some v => is24 t v
    | none   => true
  | _ => true

/-- Why an instruction is not defined where the source `which` (`a` or `b`) does not hold a
24-bit integer value of the type: a constant, when it is decoded, and a register, when the
program runs. -/
def wideReason (which : String) : String :=
  "mul24: " ++ which ++ " does not hold a 24-bit integer value of the type"

/-- Which form an instruction is: a mode and then a type, and three operands; a constant
source is a 24-bit value of the type. The operands are checked before the constants, so
that a form that is not PTX is invalid whatever its constants. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b] =>
    match i.mods with
    | [m, name] =>
      match Mode.ofName? m, DataType.ofName? name with
      | some mode, some t =>
        if !types.contains t then invalid "mul24: a type the instruction does not have"
        else
          (operands "mul24" t t i.guarded dst [a, b]).bind fun _ =>
            if !constant24 t a then unsupported (wideReason "a")
            else if !constant24 t b then unsupported (wideReason "b")
            else .ok ⟨mode, t, dst, a, b⟩
      | _, _ => invalid "mul24: a mode (.hi or .lo) and then a type (.u32 or .s32) are expected"
    | _ => invalid "mul24: two modifiers, a mode and then a type, are expected"
  | _ => invalid "mul24: three operands, a register and two values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The program: `a` and `b` are read; where both hold 24-bit values of the type, the part of
their product the mode keeps is written; where one does not, the model has no meaning for the
instruction, and the program stops naming the first source that does not. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  if !is24 f.t x then Sem.unsupported (wideReason "a")
  else if !is24 f.t y then Sem.unsupported (wideReason "b")
  else do
    Sem.write f.t f.dst (f.mode.value f.t x y)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `mul24` does.** If the sources read as `x` and `y`, both 24-bit values of the
type, and the destination can be written, the program has one behaviour: the destination is
set to the part of the 48-bit product the mode keeps, nothing else changes, and control goes
on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hx : is24 f.t x = true) (hy : is24 f.t y = true)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (f.mode.value f.t x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    if !is24 f.t x then Sem.unsupported (wideReason "a")
    else if !is24 f.t y then Sem.unsupported (wideReason "b")
    else (Sem.write f.t f.dst (f.mode.value f.t x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind]
  simp only [hx, hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **`a` not a 24-bit value has no meaning in the model**: if `a` reads as `x`, which is not
a 24-bit value of the type, and `b` can be read, the program stops as unsupported naming `a`,
and changes nothing. -/
theorem behaves_exec_wide_a {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hx : is24 f.t x = false) :
    Interp.Behaves d id (exec f) s (.error (.unsupported (wideReason "a"))) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    if !is24 f.t x then Sem.unsupported (wideReason "a")
    else if !is24 f.t y then Sem.unsupported (wideReason "b")
    else (Sem.write f.t f.dst (f.mode.value f.t x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind]
  simp only [hx, Bool.not_false, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- **`b` not a 24-bit value has no meaning in the model**: if `a` reads as a 24-bit value of
the type and `b` as `y`, which is not one, the program stops as unsupported naming `b`, and
changes nothing. -/
theorem behaves_exec_wide_b {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hx : is24 f.t x = true) (hy : is24 f.t y = false) :
    Interp.Behaves d id (exec f) s (.error (.unsupported (wideReason "b"))) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    if !is24 f.t x then Sem.unsupported (wideReason "a")
    else if !is24 f.t y then Sem.unsupported (wideReason "b")
    else (Sem.write f.t f.dst (f.mode.value f.t x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind]
  simp only [hx, hy, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- Bits 31..0 of a product as 48 bits are those of the product as 32 bits. -/
private theorem low_of_48 (p : Int) :
    (BitVec.ofInt 48 p).extractLsb' 0 32 = BitVec.ofInt 32 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

/-- Bits 31..0 of a product as 64 bits are those of the product as 32 bits. -/
private theorem low_of_64 (p : Int) :
    (BitVec.ofInt 64 p).extractLsb' 0 32 = BitVec.ofInt 32 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

/-- The register holds the 24-bit value: as a 32-bit number modulo `2^32`, it is `low24`. -/
private theorem ofInt_low24 {t : DataType} {x : BitVec t.width} (h : is24 t x = true) :
    BitVec.ofInt t.width (low24 t x) = x := by
  simpa [is24] using h

/-- **`mul24.lo` is `mul.lo` on 24-bit values**: where both sources are 24-bit values of the
type, `mul24.lo` of the type gives the result of integer `mul.lo` of the same type
(9.7.1.3, `IntArith.Mode.value`): the product of the two registers modulo `2^32`. -/
theorem lo_eq_mul_u32 {x y : BitVec 32} (hx : is24 .u32 x = true) (hy : is24 .u32 y = true) :
    Mode.lo.value .u32 x y = IntArith.Mode.lo.value .u32 x y := by
  have ex : BitVec.ofInt 32 (low24 .u32 x) = x := ofInt_low24 hx
  have ey : BitVec.ofInt 32 (low24 .u32 y) = y := ofInt_low24 hy
  show (BitVec.ofInt 48 (low24 .u32 x * low24 .u32 y)).extractLsb' 0 32 =
    (BitVec.ofInt 64 (IntArith.product .u32 x y)).extractLsb' 0 32
  rw [low_of_48, low_of_64, BitVec.ofInt_mul]
  change BitVec.ofInt 32 (low24 .u32 x) * BitVec.ofInt 32 (low24 .u32 y) = _
  rw [ex, ey, show IntArith.product .u32 x y = ((x.toNat * y.toNat : Nat) : Int) from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofInt]
  omega

theorem lo_eq_mul_s32 {x y : BitVec 32} (hx : is24 .s32 x = true) (hy : is24 .s32 y = true) :
    Mode.lo.value .s32 x y = IntArith.Mode.lo.value .s32 x y := by
  have ex : BitVec.ofInt 32 (low24 .s32 x) = x := ofInt_low24 hx
  have ey : BitVec.ofInt 32 (low24 .s32 y) = y := ofInt_low24 hy
  show (BitVec.ofInt 48 (low24 .s32 x * low24 .s32 y)).extractLsb' 0 32 =
    (BitVec.ofInt 64 (IntArith.product .s32 x y)).extractLsb' 0 32
  rw [low_of_48, low_of_64, BitVec.ofInt_mul]
  change BitVec.ofInt 32 (low24 .s32 x) * BitVec.ofInt 32 (low24 .s32 y) = _
  rw [ex, ey, show IntArith.product .s32 x y = x.toInt * y.toInt from rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

end Mul24

end Instructions

end PTX
