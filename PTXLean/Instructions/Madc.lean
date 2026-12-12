module

public import PTXLean.Instructions.MadInt

/-!
# `mad.cc` and `madc`: multiply and add with a carry (PTX ISA 9.7.2.5, 9.7.2.6)

```
mad{.hi,.lo}.cc.type     d, a, b, c;     t = a * b;
                                         d = t<63..32> + c;   // for .hi variant
                                         d = t<31..0> + c;    // for .lo variant
                                         carry-out from addition is written to CC.CF
madc{.hi,.lo}{.cc}.type  d, a, b, c;     d = t<..> + c + CC.CF;
                                         if .cc specified, carry-out from addition is written to CC.CF
  .type = { .u32, .s32, .u64, .s64 }
```

`mad.cc` "multiplies two values, extracts either the high or low part of the result, and
adds a third value. Writes the result to the destination register and the carry-out from the
addition into the condition code register." `madc` "multiplies two values, extracts either
the high or low part of the result, and adds a third value along with carry-in. Writes the
result to the destination register and optionally writes the carry-out from the addition
into the condition code register." This file defines `mad.cc` (9.7.2.5) and `madc`
(9.7.2.6). What `madc` shares with `mad.cc` was written with `mad.cc` and is used as it is:
the form, the half of the product, the sum with a carry in (`value`) and the carry out of it
(`carry`), the features and what the program does (`exec`); `madc` adds its decoder
(`claimsMadc`, `parseMadc`, `decodeMadc`, at the end).

## The product, the half, the sum and the carry

The product `t = a * b` is exact: of two signed numbers for `.s32` and `.s64`, and of two
unsigned ones for `.u32` and `.u64`, as for integer `mad` (`IntArith.full`, and `part_eq`:
the half is the one `mad.hi` and `mad.lo` keep). `.hi` keeps its bits `2n-1..n` and `.lo` its
bits `n-1..0`, with `n` the width of the type: the block writes `t<63..32>` and `t<31..0>`,
which are these for 32 bits, and the description says "the high or low part of the result"
for every type. "The addition" is that of the half and `c`: both, and for `madc` the carry
flag, are added as unsigned numbers of `n` bits; `d` is the low `n` bits of the sum and the
carry out is 1 where the sum is `2^n` or more (`value`, `carry`, `value_eq`). So no carry
of the low half goes into the high half for `.hi` (`mad.hi.cc.u32` of `0xffffffff`,
`0xffffffff` and 1 is `0xffffffff` with no carry: the high half `0xfffffffe` plus 1), and the
carry is that of the bits whatever the signedness of the type (`mad.hi.cc.s32` of -1, 1 and 1
is 0 with a carry: the high half of -1 is all ones). `mad.cc` adds no carry in, and does not
read the flag. `madc` adds the flag as the carry in (`d = t<..> + c + CC.CF`), so its sum can
leave the type where the half and `c` alone fit (`madc.lo.cc.u32` of `0xffffffff`, 1 and 0
with the flag 1 is 0 with a carry), and is at most `2^(n+1) - 1`, one carry; with `.cc` the
flag after is the carry out of that sum, and without `.cc` it is the flag before, which
`madc` reads and does not write ("if .cc specified, carry-out from addition is written to
CC.CF").

## The carry flag

As for `add.cc` (`Instructions/Addc.lean`, which says what the model does with the flag
where it has no value, after a call and across other instructions): the flag is the
thread's, `mad.cc` and `madc.cc` write it as the carry of an addition (`FlagKind.carry`), and
`addc` and `madc` read it as one. A `madc` that reads a flag that has no value has no
meaning in the model (`UBReason.noCarry`), and one that reads the flag of `sub.cc` or `subc`
neither (`unsupported`, as for `addc`: `docs/deviations.md`, D15, which was seen with `addc`
and not tried with `madc`). An instruction whose guard fails is not executed, so it neither
reads nor writes the flag.

## `mad.cc` (9.7.2.5): what is defined, and how it was checked

| Form | | Checked |
|---|---|---|
| `mad.hi.cc` and `mad.lo.cc`, each with `.u32`, `.s32`, `.u64`, `.s64` | defined: `d` the half of the product plus `c` in the bits of the type, and the flag the carry out of that sum; the flag before is not read | the device: `scripts/probes/mad-cc.py`, and random programs for the eight forms |
| `mad.cc.type` without a mode | invalid: the block writes the mode in braces, but `ptxas` refuses the form ("Unexpected instruction types specified for 'mad'"), and the semantics gives a result only for `.hi` and for `.lo`; where `ptxas` is narrower than the text the decoder follows it (`SPEC` in `units/9.7.2.5.marks`) | `ptxas` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for every instruction: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). For `mad.cc` the device does what the spec says there, with each form, a guard that holds and one that does not, every component of two vector registers of the width, and the flag 0 and 1 before | the probe |
| the bit bucket `_` as destination | invalid: 9.2 of the spec says that "for some instructions the destination operand is optional" and that `_` "may be used in place of a destination register", and names no instruction; the section gives `mad.cc` a destination register and does not make it optional, and `ptxas` refuses `_` ("Result discard mode is not allowed for instruction 'mad.lo'") | `ptxas` (probe `madcc-bucket`) |
| `.cc` after the type (`mad.lo.u32.cc`), `.cc` twice, a register of type `.f16x2` as an operand, the address of a variable with an offset (`g+4`), the name of a device function or of the kernel as a source | invalid: not in the syntax of the section, nor compatible with an integer type (5.2.1), nor an operand of an arithmetic instruction (6.4.1, 6.4.4); `ptxas` takes each, and the decoder refuses it (`STRICTER`) | `ptxas` (`scripts/probes/instructions.sh`, `scripts/sweep.py`) |
| `.wide`, `.sat`, `.ftz`, a rounding modifier, `.cc` before the mode, two modes, two types, a type other than the four (`.u16`, `.b32`, `.f32`), three or five operands, a floating-point register or constant, a register of another width, a predicate, a special register, a variable, a vector register | invalid; `ptxas` refuses each | `ptxas` |

**What the probe ran.** `scripts/probes/mad-cc.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the model.
For each of the eight forms: every pair of twelve values as `a` and `b` (0, 1, 2,
`2^(n/2) - 1`, `2^(n/2)`, `2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 2`, `2^n - 1` and two
random ones), each with up to four values of `c`: 0, all ones, and those that make the sum of
the half and `c` exactly `2^n` and `2^n - 1`. Where two of them coincide the case is run once,
and where the half is 0 (360 of the 1,152 pairs) the value for `2^n` is 0 again and no value
of `c` reaches the carry, since `c` alone has none. So a half that is all ones (`.lo` of all
ones by 1; `.hi` of -1 by 1 with a signed type) and a `c` that is all ones are among them,
and every half that is not 0 meets the edge of the carry from both sides; every value as `c` for three pairs;
constants as `a`, as `b`, as `c` and as all three (negative, wider than the type,
`WARP_SZ`); registers of the three integer and bit-size types of the width in each place and
in all four; guards that hold and that do not; each source in each component of two vector
registers of the width, written by `mov` and by a vector load; the destination in each
component without a guard and under a true and a false one, the other components read back;
the destination as `a`, as `b` and as `c`; one register as `a` and `b`, and as all four; and
the two examples of the section. Every case runs twice, with the flag set to 0 before it and
to 1, and the flag after it is read by an `addc.u32 %cy, 0, 0` and compared: 4,817 cases, 9,634
runs at each level of optimization, and the device gives what the section says in every run, the carry of `.hi` and `.lo` included.
With the optimizer on (`-O3`) it gives the same. `ptxas` takes the eight forms with PTX 7.0
on `sm_75` and `sm_80` and with later versions and targets up to PTX 9.2 and `sm_121a`.
`scripts/probes/mad-cc-vectors.py` writes what the device gives at `-O0` into
`Tests/Instructions/MadCcVectors.lean` for the cases in which the instruction is executed
and whose form the model defines (4,352 rows of distinct sources); there the model's result
and carry are checked against every row. The cases under a false guard, and those at
`-O3`, are compared with the section by the probe only. `Tests/Instructions/MadCc.lean` has
examples chosen by hand and kernels of one thread.

**Random programs** (`lake exe instrfuzz`) have the eight forms, registers of the integer and
bit-size types of the width, components of the vector register, integer constants as each
source, `c` the destination at times, and guards; each `mad.cc` is followed by an
`addc.u32 r, 0, 0` that copies the flag into a register (compared at the end of the program,
so a copy that a later instruction overwrites is not), one time in three with an integer
`add`, `sub`, `mul` or `mad` between.

**Versions and targets.** "32-bit `mad.cc` introduced in PTX ISA version 3.0", "64-bit
`mad.cc` introduced in PTX ISA version 4.3", "Requires target `sm_20` or higher", and the same
of `madc` ("32-bit `madc` introduced in PTX ISA version 3.0", "64-bit `madc` introduced in PTX
ISA version 4.3", "Requires target `sm_20` or higher"): `feature` from PTX 3.0 and
`wideFeature` from PTX 4.3, both on `sm_20` and higher (from the spec; `ptxas` takes no
target below `sm_75`).

## `madc` (9.7.2.6): what is defined, and how it was checked

| Form | | Checked |
|---|---|---|
| `madc.hi` and `madc.lo`, each with `.u32`, `.s32`, `.u64`, `.s64` | defined: `d` the half of the product plus `c` plus the flag, in the bits of the type (`value` with the flag as the carry in); the flag is read and left as it was | the device: `scripts/probes/madc.py`, and random programs for the eight forms |
| `madc.hi.cc` and `madc.lo.cc`, each with the four types | defined: the same sum, and the flag after the carry out of it, of the half, `c` and the flag before as unsigned numbers of `n` bits (`carry`), also where the flag alone makes it leave the type | as above |
| `madc.type` and `madc.cc.type` without a mode | invalid: the block writes the mode in braces, but `ptxas` refuses the form ("Not a name of any known instruction: 'madc'"), and the semantics gives a result only for `.hi` and for `.lo`; where `ptxas` is narrower than the text the decoder follows it (`SPEC` in `units/9.7.2.6.marks`) | `ptxas` |
| a flag that has no value, or that `sub.cc` or `subc` wrote | no meaning in the model (`UBReason.noCarry`; `unsupported`, D15), as for `addc` above | `Tests/Instructions/MadcForms.lean`, `after sub.cc` (the model only) |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for every instruction (`Sem.guardSafe`; `docs/deviations.md`, D1). On the device, `madc` without `.cc` under a guard that does not hold leaves the value of the first component in the component after it (`.hi` and `.lo`, each type; `.y` of a `.v2` register, `.y`, `.z` and `.w` of a `.v4 .u32` one), which the probe records; `madc.cc` does what the section says in the same cases | the probe (its `DEVIATES`) |
| the bit bucket `_` as destination | invalid: 9.2 of the spec says that "for some instructions the destination operand is optional" and that `_` "may be used in place of a destination register", and names no instruction; the section gives `madc` a destination register and does not make it optional, and `ptxas` refuses `_` ("Result discard mode is not allowed for instruction 'madc.lo'") | `ptxas` (probes `madc-bucket`, `madc-cc-bucket`, `madc-bucket-u64`, `madc-cc-bucket-s64`) |
| `.cc` after the type (`madc.lo.u32.cc`), `.cc` twice, `.sat` (`madc.hi.sat.s32`, also after the type and twice), `.u16` and `.s16` without `.cc` (`madc.lo.u16`), a register of type `.f16x2` as an operand, the address of a variable with an offset (`g+4`), the name of a device function or of the kernel as a source | invalid: not in the syntax of the section, nor compatible with an integer type (5.2.1), nor an operand of an arithmetic instruction (6.4.1, 6.4.4); `ptxas` takes each, and the decoder refuses it (`STRICTER`) | `ptxas` (`scripts/probes/instructions.sh`, `scripts/sweep.py`) |
| `.wide`, `.ftz`, a rounding modifier, `.sat` with `.cc` or with another type than `.s32` or with `.lo`, `.cc` before the mode, two modes, two types, a type other than the four and the 16-bit ones (`.u8`, `.b32`, `.f32`, `.f16x2`), `.u16` and `.s16` with `.cc`, three or five operands, a floating-point register or constant, a register of another width, a predicate, a special register, a variable, a vector register | invalid; `ptxas` refuses each | `ptxas` |

**What the probe ran.** `scripts/probes/madc.py`, on an RTX 5090 with the module assembled by
`ptxas -O0`, compares the device with the section as read in Python, not with the model.
For each of the sixteen forms the grid of `mad.cc` (every pair of twelve values as `a` and
`b`, each with up to four values of `c`: 0, all ones, and those that make the half plus `c`
exactly `2^n` and `2^n - 1`; every value as `c` for three pairs; constants; registers of
the integer and bit-size types; guards; components of two vector registers as each source
and as the destination; the destination as each source), and the two lines of `madc` of the
example of the section, each with `.cc` and without. Every case runs twice, with the flag
set to 0 before it and to 1, by an `add.cc.u32` of its own; the cases with every value as
`c`, and two of the cases under each guard, run again with the flag set by a
`mad.lo.cc.u32`. So with the
flag 0 a half and a `c` that carry, with the flag 1 a half and a `c` whose sum is `2^n - 1`
(only the flag makes it carry), and with the flag 1 a `c` of all ones and a half that is not
0 (both would). The flag after each case is read by an `addc.u32 %cy, 0, 0` and compared:
with `.cc` the carry out, without it the flag before. Then the example of the section as a
whole, its ten instructions (`mul.lo`, `mul.hi`, `mad.lo.cc`, `madc.hi`, `mad.lo.cc`,
`madc.hi.cc`, `addc`, `mad.lo.cc`, `madc.hi`), with words of 32 bits as written and with
words of 64 bits, for fifteen pairs of factors each (edges and random ones), each with the
flag 0 and 1 before: the four words and the flag after are compared with the instructions as
their sections give them, and the four words with the exact product. 10,284 cases of `madc`
and 30 of the example, 20,628 runs at each level of optimization; the device gives what the
section says in every run but the 48 at each level that `DEVIATES` records (the components
above, under D1). With the optimizer on (`-O3`) it gives the same. `ptxas` takes the sixteen
forms with PTX 7.0 on `sm_75` and `sm_80` and with later versions and targets up to PTX 9.2
and `sm_121a`. `scripts/probes/madc-vectors.py` writes what the device gives at `-O0` into
`Tests/Instructions/MadcVectors.lean` for the cases in which `madc` is executed and whose
form the model defines, one row for a case of `madc` and the case of `madc.cc` with the same
mode, type, sources and flag before, which gave the same result (8,682 rows, the flag before
in each); there the model's result and carry are checked against every row. The cases under
a false guard, the example as a whole, and those at `-O3` are compared with the section by
the probe only. `Tests/Instructions/MadcForms.lean` has examples chosen by hand and kernels
of one thread, among them the example of the section with words of 32 and of 64 bits.

**Random programs** (`lake exe instrfuzz`) have the sixteen forms, registers of the integer
and bit-size types of the width, components of the vector register, integer constants as
each source, `c` the destination at times, and guards; each `madc` follows an `add.cc.u32`
(one time in three with all ones as a source) or a `mad.lo.cc.u32` (one time in three of all
ones) that sets the flag, one time in three with an integer `add`, `sub`, `mul` or `mad`
between, and is followed by an `addc.u32 r, 0, 0` that copies the flag after it into a
register (compared at the end of the program, so a copy that a later instruction overwrites
is not).

**The opcode** is shared with integer `mad` (9.7.1.4, `Instructions/MadInt.lean`) and
floating-point `mad` (9.7.3.7, `Instructions/MadFloat.lean`). A `mad` with `.cc` is this
file's (`claims`), unless it has floating-point types and neither a mode nor an integer type,
which is the shape of floating-point `mad`, whose decoder calls `mad.cc.f32` invalid; integer
`mad` claims no `mad` with `.cc`. So every form of the section, and every spelling with `.cc`
of integer `mad` (`mad.hi.sat.cc.s32`, `mad.lo.cc.u16`, `mad.wide.cc.u32`), is decided here.
`madc` has an opcode of its own (`claimsMadc`).

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Madc

open IntArith

/-- `mad.hi.cc.t dst, a, b, c` or `mad.lo.cc.t dst, a, b, c`; and the shape of
`madc{.hi,.lo}{.cc}.t dst, a, b, c` (9.7.2.6), whose decoder is that unit's. -/
structure Form where
  /-- `.hi`: the upper half of the product; otherwise `.lo`, the lower half. -/
  hi       : Bool
  t        : DataType
  /-- The instruction is `madc`: it adds the carry flag. -/
  carryIn  : Bool
  /-- `.cc`: it writes the carry flag. -/
  carryOut : Bool
  dst      : LAtom
  a        : LAtom
  b        : LAtom
  c        : LAtom
deriving DecidableEq, Repr

/-- `.type = { .u32, .s32, .u64, .s64 }`, of `mad.cc` and of `madc`. -/
def types : List DataType := [.u32, .s32, .u64, .s64]

/-- The operands of the form can be read and written with its type: `d` and `c` "the same
size as `a` and `b`", as for integer `mad` with `.hi` and `.lo`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b && Sem.canRead f.t f.c

/-- The instruction is `mad.cc`: a `mad` with `.cc` that has a mode or an integer type, or
names no floating-point type. A `mad` with `.cc` and floating-point types and neither is
floating-point `mad`'s (`MadFloat.claims`), which calls it invalid; integer `mad` claims no
`mad` with `.cc` (`MadInt.claims`). `madc` has an opcode of its own. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "mad" && i.mods.contains "cc" &&
    (i.mods.any MadInt.integerMod || !i.mods.any floatName)

/-- Which form a `mad` with `.cc` is: `.hi` or `.lo`, then `.cc`, then one of the four
types, each once, and four operands: a register and three values of the type. -/
def parse (i : LInstr) : Except DecodeError Form :=
  if (i.mods.filter (· == "cc")).length > 1 then
    -- `ptxas` takes `.cc` twice; the syntax of the section has it once (`STRICTER`).
    invalid "mad.cc: .cc twice"
  else
    match i.mods with
    | ["cc", _] =>
      -- The block writes the mode in braces; `ptxas` refuses a `mad.cc` without one, and the
      -- semantics gives a result only "for .hi variant" and "for .lo variant".
      invalid "mad.cc: .hi or .lo is expected before .cc"
    | [m, "cc", name] =>
      if !(m == "hi" || m == "lo") then invalid "mad.cc: the mode is .hi or .lo"
      else
        match DataType.ofName? name with
        | none   => invalid "mad.cc: not a type"
        | some t =>
          if !types.contains t then invalid "mad.cc: a type the instruction does not have"
          else
            match i.operands.mapM atom? with
            | some [dst, a, b, c] =>
              (operandsAdding "mad.cc" t t i.guarded dst [a, b] c).bind fun _ =>
                .ok ⟨m == "hi", t, false, true, dst, a, b, c⟩
            | _ => invalid "mad.cc: four operands, a register and three values, are expected"
    | _ =>
      -- `.cc` after the type (`mad.lo.u32.cc`), which `ptxas` takes (`STRICTER`), or before
      -- the mode, `.sat`, `.wide`, two modes, two types, which it refuses.
      invalid "mad.cc: .hi or .lo, .cc and a type, in this order, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "32-bit `mad.cc` introduced in PTX ISA version 3.0", "32-bit `madc` introduced in PTX ISA
version 3.0", and both require "target `sm_20` or higher". -/
def feature : Feature := ⟨"mad.cc and madc"⟩

/-- "64-bit `mad.cc` [and `madc`] introduced in PTX ISA version 4.3". -/
def wideFeature : Feature := ⟨"64-bit mad.cc and madc"⟩

def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ [feature] ++ (if f.t.width == 64 then [wideFeature] else [])

/-- The half of the product the form keeps: `t = a * b`, exact (signed numbers for a signed
type), and its bits `2n-1..n` (`.hi`; "`t<63..32>`" for 32 bits) or `n-1..0` (`.lo`), as
for integer `mad` (`IntArith.Mode.value`). -/
def part (f : Form) (x y : BitVec f.t.width) : BitVec f.t.width :=
  if f.hi then (full f.t x y).extractLsb' f.t.width f.t.width
  else (full f.t x y).extractLsb' 0 f.t.width

/-- It is the half integer `mad.hi` and `mad.lo` keep. -/
theorem part_eq (f : Form) (x y : BitVec f.t.width) :
    part f x y = if f.hi then Mode.value .hi f.t x y else Mode.value .lo f.t x y := by
  unfold part Mode.value; cases f.hi <;> rfl

/-- The sum of the half, `c` and the carry in, in the bits of the type. -/
def value (f : Form) (x y z : BitVec f.t.width) (cin : Bool) : BitVec f.t.width :=
  BitVec.ofNat _ ((part f x y).toNat + z.toNat + cin.toNat)

/-- The carry out of that sum: the half, `c` and the carry in as unsigned numbers of the
width of the type, and 1 where their sum does not fit. -/
def carry (f : Form) (x y z : BitVec f.t.width) (cin : Bool) : Bool :=
  decide (2 ^ f.t.width ≤ (part f x y).toNat + z.toNat + cin.toNat)

/-- The sum is the half plus `c` plus the carry in, as bits. -/
theorem value_eq (f : Form) (x y z : BitVec f.t.width) (cin : Bool) :
    value f x y z cin = part f x y + z + BitVec.ofNat _ cin.toNat := by
  unfold value
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]

/-- What the instruction does: the half of the product plus `c`, and the carry flag for
`madc`, is written to the destination, and with `.cc` the carry out of that addition to
the carry flag. -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.t f.c).bind fun z =>
      (if f.carryIn then Sem.carry .carry else Prog.pure false).bind fun cin =>
        (Sem.write f.t f.dst (value f x y z cin)).bind fun _ =>
          if f.carryOut then
            (Sem.setCarry .carry (carry f x y z cin)).bind fun _ => Prog.pure Control.next
          else Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## `madc` (9.7.2.6)

The decoder of `madc`; the rest (the form, the half, the sum and the carry with the flag as
the carry in, the features and `exec`) is that of `mad.cc` above. -/

/-- The instruction is `madc`: the opcode is its own. -/
def claimsMadc (i : LInstr) : Bool := i.opcode == "madc"

/-- Which form a `madc` is: `.hi` or `.lo`, then `.cc` or nothing, then one of the four
types, each once, and four operands: a register and three values of the type. -/
def parseMadc (i : LInstr) : Except DecodeError Form :=
  if (i.mods.filter (· == "cc")).length > 1 then
    -- `ptxas` takes `.cc` twice; the syntax of the section has it once (`STRICTER`).
    invalid "madc: .cc twice"
  else
    let form (m name : String) (cc : Bool) : Except DecodeError Form :=
      if !(m == "hi" || m == "lo") then invalid "madc: the mode is .hi or .lo"
      else
        match DataType.ofName? name with
        | none   => invalid "madc: not a type"
        | some t =>
          -- `ptxas` takes `madc.lo.u16`, `madc.hi.s16` and the like without `.cc`; the
          -- section has the four types only (`STRICTER`).
          if !types.contains t then invalid "madc: a type the instruction does not have"
          else
            match i.operands.mapM atom? with
            | some [dst, a, b, c] =>
              (operandsAdding "madc" t t i.guarded dst [a, b] c).bind fun _ =>
                .ok ⟨m == "hi", t, true, cc, dst, a, b, c⟩
            | _ => invalid "madc: four operands, a register and three values, are expected"
    match i.mods with
    | [_] | ["cc", _] =>
      -- The block writes the mode in braces; `ptxas` refuses a `madc` without one ("Not a
      -- name of any known instruction: 'madc'"), and the semantics gives a result only "for
      -- .hi variant" and "for .lo variant".
      invalid "madc: .hi or .lo is expected before the type"
    | [m, "cc", name] => form m name true
    | [m, name] =>
      if name == "cc" then invalid "madc: a type is expected after .cc" else form m name false
    | _ =>
      -- `.cc` after the type (`madc.lo.u32.cc`), which `ptxas` takes (`STRICTER`); `.sat`
      -- (`madc.hi.sat.s32`, `madc.hi.s32.sat`), which it takes and the section does not have
      -- (`STRICTER`); `.cc` before the mode, `.wide`, two modes, two types, which it refuses.
      invalid "madc: .hi or .lo, then .cc or nothing, then a type, in this order, are expected"

def decodeMadc (i : LInstr) : Except DecodeError Form := (parseMadc i).bind (checked Form.typed)

/-- What the decoder of `madc` accepts is well typed. -/
theorem typed_of_decodeMadc {i : LInstr} {f : Form} (h : decodeMadc i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end Madc

end Instructions

end PTX
