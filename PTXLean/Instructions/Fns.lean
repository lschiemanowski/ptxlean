module

public import PTXLean.Instructions.IntArith

/-!
# `fns` (9.7.1.18)

```
fns.b32 d, mask, base, offset;
```

"Given a 32-bit value mask and an integer value base (between 0 and 31), find the n-th
(given by offset) set bit in mask from the base bit, and store the bit position in d. If
not found, store 0xffffffff in d. Operand mask has a 32-bit type. Operand base has .b32,
.u32 or .s32 type. Operand offset has .s32 type. Destination d has type .b32. Operand base
must be <= 31, otherwise behavior is undefined." The semantics block:

```
d = 0xffffffff;
if (offset == 0) {
    if (mask[base] == 1) {
        d = base;
    }
} else {
    pos = base;
    count = |offset| - 1;
    inc = (offset > 0) ? 1 : -1;

    while ((pos >= 0) && (pos < 32)) {
        if (mask[pos] == 1) {
            if (count == 0) {
              d = pos;
              break;
           } else {
               count = count - 1;
           }
        }
        pos = pos + inc;
    }
}
```

| Form | | Checked |
|---|---|---|
| `fns.b32` with `base` in 0..31 and `offset` not -2147483648 | defined: the semantics block, the walk as it is written (`block`, `walk`), with a closed form proved equal (`block_eq_closed`) | the device: random programs, and the probe: ten masks, every `base` from 0 to 31 and every `offset` from -33 to 33, the edges of `offset`, constants in each combination of positions, the four examples of the section, registers of each type a source takes, components, the destination as `mask` and as `base`, guards |
| `fns.b32` with `base`, read as an unsigned 32-bit number, above 31 | **no defined behaviour** (`Sem.undefined`, `baseReason`): "Operand base must be <= 31, otherwise behavior is undefined" | the probe records what the device gives as an observation: `0xffffffff` for `base` 32, 33, 63, 255, `0x7fffffff`, `0x80000000` and `0xffffffff` in `.u32` and `.s32` registers and for the constants 32, 33 and -1, with each mask and offset tried |
| `fns.b32` with `offset` -2147483648 (and `base` in 0..31) | **refused**: a constant whose value as an `.s32` is -2147483648 (`-2147483648`, and `2147483648` or `0x80000000`, read as their low 32 bits) by the decoder (`unsupported`, `smallestConstant`), as the decoder of `bfi` decides the constant case of D25; a register at run time, where the program stops as `unsupported` (`smallest`, `behaves_exec_smallest`). The device gives 0, for every mask and base, where the block gives `0xffffffff`: `fns.b32 d, 0xaaaaaaaa, 5, -2147483648` gives 0 (`docs/deviations.md`, D35) | the probe: the ten masks with the bases 0, 1, 16, 30 and 31, all in registers, and a constant `offset` written `0x80000000`, `-2147483648` and `2147483648` (whose low 32 bits are the same) with two masks and the base 5, the mask and the base in registers and as constants: 62 cases, 62 give 0. A constant is refused wherever the instruction stands, also under a guard that is false: more than the deviation needs |
| under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for the other integer instructions (`Sem.guardSafe`; `docs/deviations.md`, D1) | the probe records what the device does with the first and the second component of a `.v2 .b32` register |
| `fns` with another type (`.u32`, `.s32`, `.b64`, `.b16`), with none, or with two | invalid: the syntax has `.b32` only; `ptxas` agrees ("Unexpected instruction types specified for 'fns'") | `ptxas` (`scripts/probes/instructions.sh`) |

**`base` and `offset` as numbers.** `offset` is read as an `.s32`, a signed number. `base`
is read as its 32 bits, an unsigned number, whichever of `.b32`, `.u32` and `.s32` its
register has. A negative number in an `.s32` register is so above 31, and "base must be
<= 31" does not hold: no defined behaviour. Two things in the section say that a negative
`base` is not a `base` "<= 31": the description gives `base` as "an integer value base
(between 0 and 31)", and the block treats a `pos` below 0 as outside the mask (`pos >= 0`
ends the walk), so a negative `base` is no bit position of `mask` at all (with
`offset == 0`, `mask[base]` has no bit to read). Read as a signed number and compared with
31 alone it would be `<= 31`, and the walk would give it `0xffffffff` for a nonzero
`offset`; the model gives no value there, which promises less. The device gives
`0xffffffff` for the negative numbers tried, an observation.

**The walk, as the semantics block gives it** (`walk`). `pos` starts at `base`, within
0..31, and moves by one at each pass, so the loop ends within 32 passes; `walk` is the loop
with a number of passes as the measure of its structural recursion (`fuel`), and `block`
runs it with 32. With more passes it gives the same (`walk_fuel`, from `walk_up` and
`walk_down`, which hold for every number of passes from 32 on). `count = |offset| - 1` is a natural number, computed
from the integer `offset` (`Int.natAbs`), so that -2147483648 gives `2^31 - 1` and does not
wrap; the walk then finds no bit and gives `0xffffffff`, which the device does not
(D35, above).

**The closed form** (`closed`). `offset == 0`: `base` where bit `base` of `mask` is set,
and `0xffffffff` otherwise. `offset > 0`: of the positions from `base` up to 31 whose bit
is set, in increasing order (`above`), the `offset`-th, or `0xffffffff` if there are fewer.
`offset < 0`: of the positions from `base` down to 0 whose bit is set, in decreasing order
(`below`), the `|offset|`-th, or `0xffffffff`. So an `offset` beyond 32 in magnitude gives
`0xffffffff`, and `offset` 1 and -1 give `base` where its bit is set. `block_eq_closed`
proves it equal to the block for every `base` in 0..31 and every `offset`. The examples of
the device (`Tests/Instructions/FnsVectors.lean`) evaluate `closed`.

**The operands**, each from the sentence of the section. A constant in any of the three
places is an integer constant (`intConstant`), whose low 32 bits are read (4.5.1): a
floating-point literal is a value of a floating-point type (4.5.2), none of the section's
types for these operands. `ptxas` takes a single-precision literal (`0f...`) as `mask`,
`base` and `offset` (`STRICTER`) and refuses double-precision and decimal ones. `mask` "has
a 32-bit type": a register of any type of 32 bits (`.b32`, `.u32`, `.s32`, `.f32`,
`.f16x2`), a component of a vector register of such a type, or an integer constant; `ptxas`
takes these, and refuses registers of another size and predicates. `base` "has .b32, .u32
or .s32 type": a register or a component of a vector register of one of these three types,
or an integer constant; `ptxas` also takes `.f32` and `.f16x2` registers, which the
section's list does not have (`STRICTER`). `offset` "has .s32 type": an `.s32` register or
a component of an `.s32` vector register, or an integer constant: so `2147483648` and
`0xffffffff` are -2147483648 and -1, as on the device; `ptxas` also takes `.u32`, `.b32`,
`.f32` and `.f16x2` registers (`STRICTER`). `d` "has type
.b32": a `.b32` register or a component of a `.b32` vector register; `ptxas` also takes
`.u32`, `.s32`, `.f32` and `.f16x2` registers (`STRICTER`).

**A constant `base` above 31** is accepted by the decoder, and the program has no defined
behaviour when it runs, as for a register: the case is the run-time one, known early. A
constant `offset` outside the range of `.s32` (the section gives `offset` the type `.s32`)
is read as its low 32 bits (4.5.1, `Const.toBits?`) before anything else: `2147483648` and
`0xffffffff` are -2147483648 and -1, `0x100000001` is 1 and `-2147483649` is 2147483647, as
on the device. Where that value is -2147483648 the decoder refuses the form (D35); a
register holding it is refused when the program runs. The constant is refused wherever the
instruction stands, also under a guard that is false, where the instruction would not run:
more than the deviation needs, and on the safe side.

**What the probe ran.** `scripts/probes/fns.py`, on an RTX 5090, compares the device with
the section as read in Python, line by line from the semantics block, not with the model;
its docstring lists the grid and how a run is made: the gate runs it with `ptxas -O0`, the
model's toolchain, and it was run by hand with `ptxas -O3` too, where the device gave the
same for every case (D35 and the observations of `base` above 31 among them).
`scripts/probes/fns-vectors.py` writes what the device gives into
`Tests/Instructions/FnsVectors.lean` for the cases in which the instruction is executed,
`base` is in 0..31, `offset` is not -2147483648, and the model defines the form; there the
model's result (`closed`, which is `block`) is checked against every row.
`Tests/Instructions/Fns.lean` has examples chosen by hand, the four of the section among
them. Random programs are those of `lake exe instrfuzz`, which has `mask` from registers of
`.u32`, `.s32`, `.b32` and `.f32`, components of the `.v4 .b32` register and constants, `base` from
registers of `.u32`, `.s32` and `.b32` and components, kept in 0..31 by an `and.b32` before
the instruction, or a constant in 0..31, `offset` from `.s32` registers, brought to -32..31
one time in two, or a constant from -40 to 40 or an edge, and guards; the vector register
of the random programs is of `.b32`, so `offset` is never a component there.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `fns` under a guard, plain and negated, and a program that
contains such an `fns` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not hold
was compared.

**Versions and targets.** "Introduced in PTX ISA version 6.0", "fns requires sm_30 or
higher": the form names the feature `fns` (`feature`), which the feature table has as such
(`Instructions/Features.lean`), with its type. `ptxas` was asked for PTX 9.2 and `sm_120`,
and for PTX 5.0 on `sm_30` (refused: "requires PTX ISA .version 6.0"), 6.0 and 7.0 on
`sm_30` (taken) and on `sm_20` (refused: "requires .target sm_30") (`fns-ptx50` and the
others of `scripts/probes/instructions.sh`); the rest is from the text of the spec.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'fns'").
A special register is not a source ("Special register argument not allowed for instruction
'fns'").

**Where this follows the spec, and `ptxas` takes more**: the register types above; the
address of a variable with an offset (`g+4`) as any source, and the name of a device
function or of the kernel as `mask`, `base` or `offset`, which the spec gives to `mov`
(9.7.10.3). Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Fns

/-- `fns.b32 d, mask, base, offset` -/
structure Form where
  dst    : LAtom
  mask   : LAtom
  base   : LAtom
  offset : LAtom
deriving DecidableEq, Repr

/-- The one type of `fns`. -/
def types : List DataType := [.b32]

/-- The register types `base` takes: ".b32, .u32 or .s32". -/
def baseTypes : List DataType := [.b32, .u32, .s32]

/-- A register, or a component of a vector register, is of one of the types `ts`; anything
else passes, for the other checks to decide. -/
def regTypeIn (ts : List DataType) : LAtom → Bool
  | .reg r _ => ts.contains r.type.base
  | _        => true

/-- The operands of the form can be read and written: `mask` and `base` as `.b32`, `offset`
as `.s32`, `d` as `.b32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .b32 f.dst && Sem.canRead .b32 f.mask && Sem.canRead .b32 f.base &&
    Sem.canRead .s32 f.offset

/-- A constant is an integer constant; anything else passes, for the other checks to
decide. A floating-point literal (`0f...`, `0d...`, a decimal with a point) is a value of a
floating-point type (4.5.2), none of the types the section gives `mask`, `base` and
`offset`; `ptxas` takes `0f...` in each of the three places (`STRICTER`) and refuses the
others. -/
def intConstant : LAtom → Bool
  | .imm c => c.int?.isSome
  | _      => true

/-- The operands, checked: `d` a `.b32` register or component; `mask` a register of a 32-bit
type or an integer constant; `base` a register or component of `.b32`, `.u32` or `.s32`, or
an integer constant; `offset` an `.s32` register or component, or an integer constant. -/
def operands (dst mask base offset : LAtom) : Except DecodeError Unit :=
  if !(isRegister dst && Sem.canWrite .b32 dst && regTypeIn [.b32] dst) then
    invalid "fns: the destination is a .b32 register"
  else if !(isValue mask && Sem.canRead .b32 mask && intConstant mask) then
    invalid "fns: mask is a register of a 32-bit type, or an integer constant"
  else if !(isValue base && Sem.canRead .b32 base && regTypeIn baseTypes base &&
      intConstant base) then
    invalid "fns: base is a .b32, .u32 or .s32 register, or an integer constant"
  else if !(isValue offset && Sem.canRead .s32 offset && regTypeIn [.s32] offset &&
      intConstant offset) then
    invalid "fns: offset is an .s32 register, or an integer constant"
  else .ok ()

/-- `offset` is -2147483648, where the device gives 0 and the block `0xffffffff`
(`docs/deviations.md`, D35): `fns.b32 d, 0xaaaaaaaa, 5, -2147483648` gives 0 on the
device. -/
def smallest (offset : BitVec DataType.s32.width) : Bool := offset == 0x80000000

/-- Why a form or a program is refused where `smallest` holds. -/
def smallestReason : String := "fns: offset -2147483648 (docs/deviations.md, D35)"

/-- A constant `offset` whose value as an `.s32`, its low 32 bits (`Const.toBits?`), is
-2147483648: `-2147483648`, and also `2147483648` or `0x80000000`, which do not fit `.s32`
and are read as their low 32 bits first. The decoder refuses it (D35), as the decoder of
`bfi` decides the constant case of D25; a register is refused at run time. -/
def smallestConstant : LAtom → Bool
  | .imm c =>
    match c.toBits? .s32 with
    | some v => smallest v
    | none   => false
  | _ => false

/-- Which form an instruction is: one modifier, `.b32`, and four operands. The operands are
checked before the guard and before D35, so that a form that is not PTX is invalid under a
guard too. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, mask, base, offset] =>
    (LogicShift.typeOf "fns" types i.mods).bind fun _ =>
      (operands dst mask base offset).bind fun _ =>
        if smallestConstant offset then unsupported smallestReason
        else (LogicShift.guardedDst "fns" i.guarded dst).bind fun _ =>
          .ok ⟨dst, mask, base, offset⟩
  | _ => invalid "fns: four operands, a register and three values, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `fns`: "Introduced in PTX ISA version 6.0", "fns requires sm_30 or
higher". -/
def feature : Feature := ⟨"fns"⟩

/-- What the form needs to be available: `.b32`, and `fns`. -/
def features (_ : Form) : List Feature := DataType.b32.feature?.toList ++ [feature]

/-- `0xffffffff`: "If not found, store 0xffffffff in d." -/
def notFound : BitVec 32 := 0xffffffff

/-- **The walk**, the `while` loop of the semantics block as it is written: at `pos`, while
`(pos >= 0) && (pos < 32)`, a set bit with `count == 0` is the result (`d = pos; break;`),
a set bit otherwise takes one from `count`, and `pos` moves by `inc`. Left without a result,
`d` keeps `0xffffffff`. `fuel` is the number of passes the loop may still make. -/
def walk (mask : BitVec 32) (inc : Int) : (fuel : Nat) → (pos : Int) → (count : Nat) → BitVec 32
  | 0, _, _ => notFound
  | fuel + 1, pos, count =>
    if 0 ≤ pos ∧ pos < 32 then
      if mask.getLsbD pos.toNat then
        if count = 0 then BitVec.ofInt 32 pos
        else walk mask inc fuel (pos + inc) (count - 1)
      else walk mask inc fuel (pos + inc) count
    else notFound

/-- **The semantics block**, for `base` in 0..31 and `offset` a signed number: with
`offset == 0` the bit at `base`; else the walk from `pos = base` with
`count = |offset| - 1` and `inc` the sign of `offset`, for 32 passes. -/
def block (mask : BitVec 32) (base : Nat) (offset : Int) : BitVec 32 :=
  if offset = 0 then
    if mask.getLsbD base then BitVec.ofNat 32 base else notFound
  else walk mask (if 0 < offset then 1 else -1) 32 base (offset.natAbs - 1)

/-- The `n`-th element of a list of positions (from 0), or `0xffffffff` if it has fewer. -/
def pick (l : List Nat) (n : Nat) : BitVec 32 :=
  match l[n]? with
  | some p => BitVec.ofNat 32 p
  | none   => notFound

/-- The positions from `base` up to 31 whose bit in `mask` is set, in increasing order. -/
def above (mask : BitVec 32) (base : Nat) : List Nat :=
  (List.range' base (32 - base)).filter (mask.getLsbD ·)

/-- The positions from `base` down to 0 whose bit in `mask` is set, in decreasing order. -/
def below (mask : BitVec 32) (base : Nat) : List Nat :=
  (List.range (base + 1)).reverse.filter (mask.getLsbD ·)

/-- **The closed form**: with `offset == 0`, `base` if its bit is set; with `offset > 0`,
the `offset`-th set bit at or above `base`; with `offset < 0`, the `|offset|`-th set bit at
or below `base`; `0xffffffff` where there is none. -/
def closed (mask : BitVec 32) (base : Nat) (offset : Int) : BitVec 32 :=
  if offset = 0 then
    if mask.getLsbD base then BitVec.ofNat 32 base else notFound
  else if 0 < offset then pick (above mask base) (offset.natAbs - 1)
  else pick (below mask base) (offset.natAbs - 1)

theorem walk_outside (mask : BitVec 32) (inc : Int) (fuel : Nat) {pos : Int}
    (h : ¬ (0 ≤ pos ∧ pos < 32)) (count : Nat) : walk mask inc fuel pos count = notFound := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [walk, h, ↓reduceIte]

/-- Upward, from a position `k` (up to 32) with at least `32 - k` passes: the walk gives
the `count`-th set bit at or above `k`. -/
theorem walk_up (mask : BitVec 32) (fuel k count : Nat) (hk : k ≤ 32) (hf : 32 - k ≤ fuel) :
    walk mask 1 fuel k count = pick (above mask k) count := by
  induction fuel generalizing k count with
  | zero =>
    have : k = 32 := by omega
    subst this
    rfl
  | succ fuel ih =>
    by_cases h32 : k = 32
    · subst h32
      rw [walk_outside mask 1 _ (by omega)]
      rfl
    · have hlt : k < 32 := by omega
      have e : 32 - k = (32 - (k + 1)) + 1 := by omega
      have hin : (0 ≤ (k : Int) ∧ (k : Int) < 32) := by omega
      have hpos : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
      simp only [walk, hin, and_self, ↓reduceIte, Int.toNat_natCast, hpos]
      have hl : above mask k = if mask.getLsbD k then k :: above mask (k + 1)
          else above mask (k + 1) := by
        simp only [above, e, List.range'_succ, List.filter_cons]
      rw [hl]
      by_cases hb : mask.getLsbD k
      · simp only [hb, ↓reduceIte]
        cases count with
        | zero => simp [pick]
        | succ c =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [ih (k + 1) c (by omega) (by omega)]
          simp [pick]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih (k + 1) count (by omega) (by omega)

/-- Downward, from a position `k` in 0..31 with at least `k + 1` passes: the walk gives the
`count`-th set bit at or below `k`. -/
theorem walk_down (mask : BitVec 32) (k : Nat) (hk : k < 32) (fuel count : Nat)
    (hf : k + 1 ≤ fuel) : walk mask (-1) fuel k count = pick (below mask k) count := by
  induction k generalizing fuel count with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hin : (0 ≤ ((0 : Nat) : Int) ∧ ((0 : Nat) : Int) < 32) := by omega
    simp only [walk, hin, and_self, ↓reduceIte, Int.toNat_natCast]
    by_cases hb : mask.getLsbD 0
    · cases count with
      | zero => simp [hb, below, pick]
      | succ c =>
        simp only [hb, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
        rw [walk_outside mask (-1) f (by omega)]
        simp [below, hb, pick]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [walk_outside mask (-1) f (by omega)]
      simp_all [below, pick]
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hin : (0 ≤ ((k + 1 : Nat) : Int) ∧ ((k + 1 : Nat) : Int) < 32) := by omega
    have hpos : ((k + 1 : Nat) : Int) + -1 = ((k : Nat) : Int) := by omega
    simp only [walk, hin, and_self, ↓reduceIte, Int.toNat_natCast, hpos]
    have hl : below mask (k + 1) = if mask.getLsbD (k + 1) then (k + 1) :: below mask k
        else below mask k := by
      simp only [below, List.range_succ (n := k + 1), List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.filter_cons]
    rw [hl]
    by_cases hb : mask.getLsbD (k + 1)
    · simp only [hb, ↓reduceIte]
      cases count with
      | zero => simpa [pick] using BitVec.ofInt_natCast (w := 32) (k + 1)
      | succ c =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih (by omega) f c (by omega)]
        simp [pick]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) f count (by omega)

/-- **The block and the closed form give the same**, for every `base` in 0..31 and every
`offset`. -/
theorem block_eq_closed (mask : BitVec 32) {base : Nat} (h : base < 32) (offset : Int) :
    block mask base offset = closed mask base offset := by
  unfold block closed
  by_cases h0 : offset = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases hp : 0 < offset
    · simp only [hp, ↓reduceIte]
      exact walk_up mask 32 base _ (by omega) (by omega)
    · simp only [hp, ↓reduceIte]
      exact walk_down mask base h 32 _ (by omega)

/-- The block with more than 32 passes gives the same: 32 are enough. -/
theorem walk_fuel (mask : BitVec 32) {base : Nat} (h : base < 32) (offset : Int) {fuel : Nat}
    (hf : 32 ≤ fuel) :
    walk mask (if 0 < offset then 1 else -1) fuel base (offset.natAbs - 1) =
      walk mask (if 0 < offset then 1 else -1) 32 base (offset.natAbs - 1) := by
  by_cases hp : 0 < offset
  · simp only [hp, ↓reduceIte]
    rw [walk_up mask fuel base _ (by omega) (by omega),
      walk_up mask 32 base _ (by omega) (by omega)]
  · simp only [hp, ↓reduceIte]
    rw [walk_down mask base h fuel _ (by omega), walk_down mask base h 32 _ (by omega)]

/-- **The result** for the operands as read: `mask`, `base` as an unsigned number (in
0..31 where this is used) and `offset` as a signed one. -/
def value (mask base : BitVec DataType.b32.width) (offset : BitVec DataType.s32.width) :
    BitVec DataType.b32.width :=
  block mask base.toNat offset.toInt

/-- `base` above 31: "Operand base must be <= 31, otherwise behavior is undefined". -/
def baseReason : UBReason := .violated "fns: base above 31"

/-- The program: the three sources are read; `base` above 31 has no defined behaviour; with
`offset` -2147483648 the model has no meaning for the instruction (D35); otherwise the
result is written to the destination. -/
def exec (f : Form) : Prog Eff Control := do
  let m ← Sem.read .b32 f.mask
  let b ← Sem.read .b32 f.base
  let o ← Sem.read .s32 f.offset
  if 31 < b.toNat then Sem.undefined baseReason
  else if smallest o then Sem.unsupported smallestReason
  else do
    Sem.write .b32 f.dst (value m b o)
    pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `fns` does.** If `mask` reads as `m`, `base` as `b` in 0..31 and `offset` as `o`,
not -2147483648, and the destination can be written, the program has one behaviour: the
destination is set to the result, nothing else changes, and control goes on. -/
theorem behaves_exec {dc : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {m b : BitVec DataType.b32.width} {o : BitVec DataType.s32.width}
    (hm : Interp.Reads dc id .b32 f.mask s m) (hb : Interp.Reads dc id .b32 f.base s b)
    (ho : Interp.Reads dc id .s32 f.offset s o) (hbase : b.toNat ≤ 31)
    (hsm : smallest o = false) (hw : Interp.Writes dc id .b32 f.dst s) :
    Interp.Behaves dc id (exec f) s (.ok (.next, Interp.setDest id .b32 f.dst (value m b o) s)) := by
  show Interp.Behaves dc id ((Sem.read .b32 f.mask).bind fun m => (Sem.read .b32 f.base).bind
    fun b => (Sem.read .s32 f.offset).bind fun o =>
    if 31 < b.toNat then Sem.undefined baseReason
    else if smallest o then Sem.unsupported smallestReason
    else (Sem.write .b32 f.dst (value m b o)).bind fun _ => Prog.pure Control.next) s _
  rw [hm.behaves_bind, hb.behaves_bind, ho.behaves_bind]
  have h31 : ¬ 31 < b.toNat := by omega
  split
  · next h => exact absurd h h31
  simp only [hsm, Bool.false_eq_true, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **`base` above 31 has no defined behaviour**: if it reads so, the program stops with
`baseReason`. -/
theorem behaves_exec_undefined {dc : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {m b : BitVec DataType.b32.width} {o : BitVec DataType.s32.width}
    (hm : Interp.Reads dc id .b32 f.mask s m) (hb : Interp.Reads dc id .b32 f.base s b)
    (ho : Interp.Reads dc id .s32 f.offset s o) (hbase : 31 < b.toNat) :
    Interp.Behaves dc id (exec f) s (.error (.undefined baseReason)) := by
  show Interp.Behaves dc id ((Sem.read .b32 f.mask).bind fun m => (Sem.read .b32 f.base).bind
    fun b => (Sem.read .s32 f.offset).bind fun o =>
    if 31 < b.toNat then Sem.undefined baseReason
    else if smallest o then Sem.unsupported smallestReason
    else (Sem.write .b32 f.dst (value m b o)).bind fun _ => Prog.pure Control.next) s _
  rw [hm.behaves_bind, hb.behaves_bind, ho.behaves_bind]
  split
  · exact ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩
  · next h => exact absurd hbase h

/-- **`offset` -2147483648 has no meaning in the model** (D35): with `base` in 0..31 the
program stops as unsupported, with `smallestReason`, and changes nothing. -/
theorem behaves_exec_smallest {dc : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {m b : BitVec DataType.b32.width} {o : BitVec DataType.s32.width}
    (hm : Interp.Reads dc id .b32 f.mask s m) (hb : Interp.Reads dc id .b32 f.base s b)
    (ho : Interp.Reads dc id .s32 f.offset s o) (hbase : b.toNat ≤ 31)
    (hsm : smallest o = true) :
    Interp.Behaves dc id (exec f) s (.error (.unsupported smallestReason)) := by
  show Interp.Behaves dc id ((Sem.read .b32 f.mask).bind fun m => (Sem.read .b32 f.base).bind
    fun b => (Sem.read .s32 f.offset).bind fun o =>
    if 31 < b.toNat then Sem.undefined baseReason
    else if smallest o then Sem.unsupported smallestReason
    else (Sem.write .b32 f.dst (value m b o)).bind fun _ => Prog.pure Control.next) s _
  rw [hm.behaves_bind, hb.behaves_bind, ho.behaves_bind]
  have h31 : ¬ 31 < b.toNat := by omega
  split
  · next h => exact absurd h h31
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

end Fns

end Instructions

end PTX
