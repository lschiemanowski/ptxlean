module

public import PTXLean.Instructions.IntArith

/-!
# `sad` (9.7.1.8)

```
sad.type  d, a, b, c;      .type = { .u16, .u32, .u64, .s16, .s32, .s64 }
```

"Adds the absolute value of a-b to c and writes the resulting value into d":

```
d = c + ((a<b) ? b-a : a-b);
```

| Form | | Checked |
|---|---|---|
| `sad.u16`, `sad.u32`, `sad.u64` | defined: the block, `a<b` as unsigned numbers; this is the absolute difference of `a` and `b` plus `c`, modulo `2^n` (`toNat_valueW_false`) | the device: random programs, and the probe for each of the three forms |
| `sad.s16`, `sad.s32`, `sad.s64` | defined: the block, `a<b` as signed numbers, the difference and the sum modulo `2^n`; this is the absolute value of the exact difference plus `c`, modulo `2^n` (`toInt_valueW_true`), also where `a-b` does not fit the type (below) | the device: random programs, and the probe for each of the three forms |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `mul`, `mad` and the other instructions of the group: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `sad`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the six types. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |
| another type, a modifier beside the type, no type | invalid: the syntax has one modifier, a type of `.type`; `ptxas` agrees | `ptxas` (`scripts/probes/instructions.sh`) |

The form, its decoder and its program are this file's. The types (`IntArith.types`, the
`.type` of `mul`, `mad`, `sad`, `div` and `rem`) and the rule for the operands
(`IntArith.operandsAdding`, here with the destination and `c` of the type of the instruction)
are those of `Instructions/IntArith.lean`, the file of the group, as they are.

**The block.** `a<b` is compared in the type: as signed numbers for `.s16`, `.s32` and `.s64`,
as unsigned ones for the others. `b-a` and `a-b` are taken modulo `2^n`, `n` the width of the
type, and so is the sum with `c`; a carry out of the type is lost (`valueW`). For an unsigned
type the difference the block takes is exact, and the result is the absolute difference of
the numbers plus `c`, modulo `2^n` (`toNat_valueW_false`): `sad.u16` of 0, `0xffff` and 1 is 0.

**The signed types, where `a-b` does not fit.** The exact difference of two signed numbers of
`n` bits lies between `-(2^n - 1)` and `2^n - 1`, and its absolute value always fits `n`
unsigned bits; the block takes it as `b-a` or `a-b` modulo `2^n`, which is that absolute value
modulo `2^n`. So the result is the absolute value of the exact difference plus `c`, modulo
`2^n`, read as a signed number (`toInt_valueW_true`): of the largest number `2^(n-1) - 1` and the
smallest `-2^(n-1)`, in either order, the absolute difference is `2^n - 1`, and `sad.s32` of
`0x7fffffff`, `0x80000000` and 0 is `0xffffffff` (-1); `sad.u32` of the same bits gives 1.
The Description, "adds the absolute value of a-b to c", says the same, read with `a-b` the
exact difference. Read with `a-b` taken in the type first (cut to `n` bits and read as a signed
number) and then its absolute value as integer `abs` takes it (`AbsInt.value`), it is the
same where `a-b` fits the type (`valueW_true_eq_abs`), and where it does not it can differ: of
the largest and the smallest number that reading gives `c + 1`, where the block gives
`c - 1`. Where the difference is `2^(n-1)` (0 and the smallest number) both give the bits of
the smallest number. The definition is the block, and the device does what the block says
for each signed type at every pair of the edges below, among them every pair of the
smallest and largest numbers and their neighbours.

**What the probe ran.** `scripts/probes/sad.py`, on an RTX 5090 with the module assembled by
`ptxas -O0 -arch=sm_120`, compares the device with the block as read in Python, not with the
model. For each of the six types, with the 13 edge values 0, 1, 2, `2^(n-1) - 2`,
`2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 2`, `2^n - 1`, `0xaaaa...`, `0x5555...` and the low
`n` bits of `0xdeadbeefcafef00d` and `0x0123456789abcdef`: every triple of them as `a`, `b` and
`c` from registers (2,197); 200 random triples from a fixed seed; integer constants within
the type and not as `a`, as `b` and as `c` (0, 1, 2, -1, -2, 7, `2^(n-1) - 1`, `2^(n-1)`,
`-2^(n-1)`, `-2^(n-1) + 1`, `2^n - 1`, and with the 16- and 32-bit types `2^n`, `2^n + 3`,
`2^n + 2^(n-1)`, `-2^n - 1`, `-2^(n-1) - 1`, `2^63` and `2^64 - 1`, with the 64-bit ones
`-2^63 + 1` and `2^63 + 5`), 48 triples of constants, and `WARP_SZ` as each source; registers of
the three integer and bit-size types of the size as each source and as the destination; a
source in a register of the bit-size type that a floating-point instruction wrote
(`add.rn.f16` for 16 bits, `ld.global.f32` and `add.f32` for 32, `ld.global.f64` and `add.f64`
for 64) as `a`, as `b` and as `c`; a guard that holds and one that does not, with registers
and with constants; a component of a `.v2` register of the type as destination, the first and
the second, with a guard that holds, one that does not and none; components as the three
sources; the destination as `a`, as `b` and as `c`, each with a guard that holds, one that
does not and none; one register as both `a` and `b`; and the two examples of the section. That
is 15,278 cases, and the device gives what the section says for every one but the six of D1
(the second component under a guard that does not hold, one for each type). With the
optimizer on (`sad.py -O3`, run by hand: the same modules assembled with `ptxas -O3`) it gives
the same for every case. `scripts/probes/sad-vectors.py` writes what the device gives into
`Tests/Instructions/SadVectors.lean` for the cases in which the instruction is executed and
whose form the model defines: those without a guard, and those under a guard that holds with a
register as destination (15,062 rows of distinct sources). There the model's result is checked
against every row, a constant read as the model reads it (`Const.toBits?`).
`Tests/Instructions/Sad.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has the six types, registers of the integer and bit-size types of
the size, components of its `.v4 .b32` register (so with the 32-bit types only) as destination
and as sources, integer constants as each source, the destination as `c`, `a` as `b`, and
guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `sad` under a guard, plain and negated, and a program that
contains such a `sad` ends in the same state in the model and on the device. A program does
not record whether a guard held, so this does not show that a guard that does not hold was
compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to the
appropriate size", 4.5.1): `sad.u16` with the constant `2^16 + 3` as a source takes 3. The
device gives that (the cases of the probe with the constant 65539). A floating-point constant
is not a source: none has a value of an integer type (`Const.toBits?`), and `ptxas` refuses one
("Arguments mismatch for instruction 'sad'").

**The operands** (`IntArith.operandsAdding`). `a`, `b` and `c` are registers of the type of the
instruction, of the other integer type of its size or of the bit-size type of its size
(5.2.1), components of a vector register of such a type, or integer constants; the
destination is such a register or component. So a 16-bit type reads `.u16`, `.s16` and `.b16`
registers, as the other instructions of the group with 16-bit types do. `ptxas` refuses a
floating-point register of the size, a register of another size, a predicate, the complement
of a predicate and a whole vector register ("Arguments mismatch for instruction 'sad'",
"Vector operand is not allowed for instruction 'sad'").

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all target
architectures": a form names its type as a feature and nothing else, and
`Instructions/Features.lean` has no row for `sad`. The model takes each type with PTX 7.0 on
`sm_80`, 8.0 on `sm_90a` and 9.2 on `sm_120` (`Tests/Instructions/Sad.lean`); `ptxas` was asked
for PTX 9.2 and `sm_120` only.

**The modifiers.** One type, of `.type`. Not PTX, and `ptxas` refuses each: a bit-size type,
`.u8`, `.s8`, a floating-point type, `.pred`, a packed type, `.u128` ("Unexpected instruction
types specified for 'sad'", "Unknown modifier"); no type, or two; `.sat` before the type or
after it, `.cc`, `.ftz`, `.relu` ("Illegal modifier"), `.hi` and `.lo` ("Comparison qualifier
is not allowed for instruction 'sad'"), `.wide` ("Unknown modifier"), a rounding mode, `.v2`.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit bucket
is not a destination ("Result discard mode is not allowed for instruction 'sad'"). A special
register is not a source, which the spec says itself: special registers are "accessed through
mov or cvt instructions" (chapter 10); `ptxas` refuses one too.

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as a source, which the spec
gives to `mov` (9.7.10.3); and a register of type `.f16x2` as a source or the destination,
which 5.2.1 does not make compatible with an integer type (`DataType.compatible`). Each is a
probe of `scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries are
marks of it (`units/9.7.1.8.marks`). What `ptxas` makes of these forms was not looked at.

**The opcode.** Chapter 9.7 has no other instruction named `sad`: this file claims every `sad`.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the cases
of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Sad

open IntArith

/-- `sad.t dst, a, b, c` -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead f.t f.b && Sem.canRead f.t f.c

/-- Which form an instruction is: one modifier, a type of `.type`, and four operands. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    match i.mods with
    | [name] =>
      match DataType.ofName? name with
      | some t =>
        if !types.contains t then invalid "sad: a type the instruction does not have"
        else (operandsAdding "sad" t t i.guarded dst [a, b] c).bind fun _ => .ok ⟨t, dst, a, b, c⟩
      | none => invalid "sad: a type is expected"
    | _ => invalid "sad: one modifier, the type, is expected"
  | _ => invalid "sad: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The semantics block on values of `w` bits, `d = c + ((a<b) ? b-a : a-b)`: `a<b` compared
as signed numbers where `signed`, as unsigned ones otherwise; the difference and the sum
modulo `2^w`. -/
def valueW (signed : Bool) {w : Nat} (x y z : BitVec w) : BitVec w :=
  z + (if (if signed then x.slt y else x.ult y) then y - x else x - y)

/-- The result for three operands of type `t`: the semantics block, `a<b` in the type. -/
def value (t : DataType) (x y z : BitVec t.width) : BitVec t.width :=
  valueW t.elem.isSignedInt x y z

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read f.t f.b
  let z ← Sem.read f.t f.c
  Sem.write f.t f.dst (value f.t x y z)
  pure .next

/-- **The unsigned types.** The block is the absolute difference of `a` and `b`, read as
natural numbers, plus `c`, modulo `2^n`. -/
theorem toNat_valueW_false {w : Nat} (x y z : BitVec w) :
    (valueW false x y z).toNat =
      (z.toNat + (max x.toNat y.toNat - min x.toNat y.toNat)) % 2 ^ w := by
  unfold valueW
  rw [BitVec.toNat_add]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · next h =>
    have h' : x.toNat < y.toNat := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp h)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    congr 2; omega
  · next h =>
    have h' : ¬ x.toNat < y.toNat := fun h' => h (BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr h'))
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    congr 2; omega

/-- **The signed types.** The block is the absolute value of the exact difference of `a` and
`b`, read as signed numbers, plus `c`, modulo `2^n` (read as a signed number: `bmod`). The
exact difference need not fit the type; its absolute value is at most `2^n - 1`, and the
block gives it modulo `2^n` all the same. -/
theorem toInt_valueW_true {w : Nat} (x y z : BitVec w) :
    (valueW true x y z).toInt = (z.toInt + ((x.toInt - y.toInt).natAbs : Int)).bmod (2 ^ w) := by
  unfold valueW
  rw [BitVec.toInt_add]
  simp only [↓reduceIte]
  split
  · next h =>
    have h' := BitVec.slt_iff_toInt_lt.mp h
    rw [BitVec.toInt_sub, Int.add_bmod_bmod]
    congr 2; omega
  · next h =>
    have h' : ¬ x.toInt < y.toInt := fun h' => h (BitVec.slt_iff_toInt_lt.mpr h')
    rw [BitVec.toInt_sub, Int.add_bmod_bmod]
    congr 2; omega

/-- Where `a - b` fits the signed type (`ssubOverflow` is false), the block is `c` plus the
absolute value of the difference taken in the type, as integer `abs` takes it (`AbsInt.value`:
`-v` where `v` is negative). Where it does not fit, the two can differ: see the header. -/
theorem valueW_true_eq_abs {w : Nat} (x y z : BitVec w) (h : x.ssubOverflow y = false) :
    valueW true x y z = z + (if (x - y).msb then -(x - y) else x - y) := by
  have hs := BitVec.toInt_sub_of_not_ssubOverflow (x := x) (y := y) (by simp [h])
  unfold valueW
  simp only [↓reduceIte, BitVec.msb_eq_toInt, hs, BitVec.neg_sub]
  congr 1
  by_cases hl : x.toInt < y.toInt
  · have : x.slt y = true := BitVec.slt_iff_toInt_lt.mpr hl
    simp [this, show x.toInt - y.toInt < 0 by omega]
    rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
  · have : x.slt y = false := by
      cases e : x.slt y
      · rfl
      · exact absurd (BitVec.slt_iff_toInt_lt.mp e) hl
    simp [this, show ¬ x.toInt - y.toInt < 0 by omega]

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `sad` does.** If the sources read as `x`, `y` and `z` and the destination can be
written, the program has one behaviour: the destination is set to `value f.t x y z`,
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y z : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x y z) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read f.t f.b).bind fun y =>
    (Sem.read f.t f.c).bind fun z =>
    (Sem.write f.t f.dst (value f.t x y z)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hc.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Sad

end Instructions

end PTX
