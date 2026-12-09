module

public import PTXLean.Instructions.Clz

/-!
# `bfind` (9.7.1.17)

```
bfind.type           d, a;
bfind.shiftamt.type  d, a;
.type = { .u32, .u64, .s32, .s64 };
```

"Find the bit position of the most significant non-sign bit in a and place the result in
d. Operand a has the instruction type, and destination d has type .u32. For unsigned
integers, bfind returns the bit position of the most significant 1. For signed integers,
bfind returns the bit position of the most significant 0 for negative inputs and the most
significant 1 for non-negative inputs. If .shiftamt is specified, bfind returns the shift
amount needed to left-shift the found bit into the most-significant bit position. bfind
returns 0xffffffff if no non-sign bit is found."

```
msb = (.type==.u32 || .type==.s32) ? 31 : 63;
// negate negative signed inputs
if ( (.type==.s32 || .type==.s64) && (a & (1<<msb)) ) {
    a = ~a;
}
.u32  d = 0xffffffff;
for (.s32 i=msb; i>=0; i--) {
    if (a & (1<<i))  { d = i; break; }
}
if (.shiftamt && d != 0xffffffff)  { d = msb - d; }
```

| Form | | Checked |
|---|---|---|
| `bfind.u32`, `bfind.s32`, `bfind.u64`, `bfind.s64`, and each with `.shiftamt` | defined: the semantics block as it is written, its `d` written to a destination of type `.u32` | the device: random programs, and the probe for each of the eight forms |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `clz` and the other instructions of the group: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `bfind`: where the guard is false, the second component of a `.v2 .u32` register gets the value of the first, with each of the eight forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

So every form of the section is defined, and only the guarded write to a component, which
is not the instruction's, is refused. The form, its decoder, its program and the block are
this file's. The rule for the operands is `IntArith.operands` (`Instructions/IntArith.lean`),
with `.u32` as the type of the destination and the type of the instruction as that of the
source; the type is read by `LogicShift.typeOf`. Neither file is changed, nor `Clz.lean`,
whose count the theorems use.

**The block, as it is written** (`block`). `negate` is the `if` that complements a
negative signed source, with `a & (1<<msb)` as `a &&& twoPow w msb` (`twoPow w i` is
`1#w <<< i` in the library). `loop` is the `for` from `i = msb` down to `i = 0`, its
argument the number of iterations left, so that the recursion is structural and the kernel
evaluates it; `d` starts as `0xffffffff` and is left so where no bit is found. The last line
is the subtraction of the `.u32` `msb - d`. The program computes this (`value`), and the
tests check it against the device. What it comes to is proved: the test `a & (1<<i)` is
the bit `i` (`test_eq`); the loop gives the highest set bit below its start, or leaves `d`
(`loop_found`, `loop_none`); for a source that is not zero that is the position below the
leading zeros that `clz` counts (`loop_width`, with `Clz.count`, `Clz.leading_zeros` and
`Clz.stops_at_one` of `Clz.lean`). So for an unsigned type and `a` not zero `bfind` is
`msb - clz a` (`value_unsigned`) and `bfind.shiftamt` is `clz a`
(`value_shiftamt_unsigned`); the result is `0xffffffff` exactly for zero with an unsigned
type (`value_eq_none_unsigned`), and exactly for zero and `-1` with a signed one
(`value_eq_none_signed`), with `.shiftamt` and without: `msb - d` of a position is never
`0xffffffff`, so "no bit found" stays `0xffffffff` with `.shiftamt` too. The most negative
number of a signed type, complemented, is the largest positive one, so its result is
`msb - 1` (bit 30 for `.s32`). The result is at most 63, or `0xffffffff`, so it is the
`.u32` the destination gets, with nothing cut.

**What the probe ran.** `scripts/probes/bfind.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, compares the device with the section as read in Python, the block
as written, and not with the model. For each of the eight forms, from a register of the type
and as a constant written in hexadecimal: zero, every single bit `2^p`, every single bit
complemented, the edges (`1`, `-1`, the most negative number, the largest positive one, and
with 64 bits `2^40 + 5`, whose highest bit is above bit 31, `2^32` and `2^32 - 1`), the top
two bits in each of the four combinations with the bits below them clear and set to a
pattern, and 16 random values of a fixed seed: 87 distinct values of 32 bits and 153 of 64
bits. Beside them, for each form: negative constants in decimal (`-1`, `-2`, `-5`, the most
negative number and the one above it), and with the 32-bit types constants that are not
values of the type, of which the low 32 bits are taken ("converted to the appropriate
size", 4.5.1: `2^32`, `2^32 + 6`, `2^63 + 2^31`, `-2^32 - 1`, `-2^31 - 1`); as the source,
registers of the other integer and bit-size types of the size; as the destination,
registers of `.s32` and `.b32` beside `.u32`; `a` in each component of a `.v2` register of
the type, and with the 32-bit types of a `.v4` one, the other components holding other
values (the units of `bfe` and `bfi` found operands read wrongly from a component other than
the first, D20 and D26: here every component is read as the section says); the destination
in each component of a `.v2` and of a `.v4 .u32` register, without a guard, the others kept;
a guard that holds and one that does not, with a register, the first and the second
component of a `.v2` register as destination; with the 32-bit types the destination as the
source, with registers of `.u32`, `.s32` and `.b32`, under a guard and without; and the two
examples of the section. That is 2,502 cases (`bfind.u32` 267, `bfind.shiftamt.u32` 266,
`bfind.s32` 266, `bfind.shiftamt.s32` 266, `bfind.u64` 359, `bfind.shiftamt.u64` 359,
`bfind.s64` 359, `bfind.shiftamt.s64` 360, as the probe prints them), and the device gives
what the section says for every one but the sixteen of D1 (the second component of a `.v2`
register under a false guard, two sources for each form). With the optimizer on
(`bfind.py -O3`) it gives the same. `scripts/probes/bfind-vectors.py` writes what the device
gives into `Tests/Instructions/BfindVectors.lean` for the cases in which the instruction is
executed and whose form the model defines (2,006 distinct sources over the eight forms):
there the model's result is checked against every row, a constant read as the model reads
it (`Const.toBits?`). `Tests/Instructions/Bfind.lean` has examples chosen by hand, the
edges, every single bit and its complement, and `clz` beside the unsigned forms. Random
programs are those of `lake exe instrfuzz`, which has the eight forms, registers of the
integer and bit-size types of the size as the source and of `.u32`, `.s32` and `.b32` as
the destination, components of the `.v4 .b32` register as the destination and, with the
32-bit types, as the source, integer constants as the source, with the 32-bit types the
destination as the source, and guards. One time in three a second `bfind` of a 32-bit type
reads the result of the first, so that small numbers and `-1` are sources too.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `bfind` under a guard, plain and negated, and a program that
contains such a `bfind` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits (4.5.1):
`bfind.u32 d, 0x100000000` finds no bit, `bfind.s32 d, -1` finds no non-sign bit, and
`bfind.s32 d, -2147483648` gives 30; `ptxas` takes them and the device gives these. A
constant of more than 64 bits, which `ptxas` takes too (`0x1ffffffffffffffff`), was not run:
what such a literal is is the core's business (`Const.toBits?`). `ptxas` refuses a
floating-point constant, and so does the decoder; the cases of
`scripts/probes/instructions.sh` are `0f...` and `0d...` with `.u32` and with `.u64`,
`0f...` with `.s32`, `0d...` with `.s64`, `1.5` with each of the four types, and with
`.shiftamt` `0f...` with `.u32` and `1.5` with `.s64`.

**The operands** (`IntArith.operands`). The source is a register of an integer or
bit-size type of the size of the type (5.2.1), a component of a vector register of such a
type, or a constant. The destination is a register of a type compatible with `.u32`
(`.u32`, `.s32` or `.b32`), or a component of a vector register of such a type, whatever
the type of the instruction: a 64-bit register is not a destination of `bfind.u64`, and so
no part of a wider destination is left to say anything of. `ptxas` takes these, and beyond
them one more: a register of type `.f16x2` as the source of the 32-bit types (with
`.shiftamt` too, not with the 64-bit types), which the decoder refuses as `invalid` and
`instructions.sh` marks `STRICTER` (below). It refuses a register of another size as either
operand (a wider one as well as a narrower one), a floating-point register, and a
predicate.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
2.0", "requires `sm_20` or higher": a form names its type and the feature `bfind`, which the
table has from PTX 2.0 on `sm_20` and higher. Every version and target of the range of the
project, PTX 7.0 to 9.5, has it, so the row refuses nothing there; it is there because the
section states it, as for `clz`. `scripts/probes/bfind.py` asks `ptxas` the eight forms at
eight pairs of version and target from PTX 7.0 and `sm_75` to PTX 9.2 and `sm_121`, and it
takes each. That the forms are there from PTX 2.0 and on `sm_20` and the targets up to
`sm_75` is from the spec only: this `ptxas` assembles for no target below `sm_75`.

**The modifiers.** `.shiftamt`, if it is there, and then the type, in the order of the
syntax line. `ptxas` refuses the other types `.b32`, `.b64`, `.u16`, `.s16`, `.b16`, `.u8`,
`.s8`, `.b128`, `.f32`, `.f64` and `.pred`, each alone and each with `.shiftamt` (a case of
`instructions.sh` for each of the 22), no type, two types,
`.sat`, `.ftz`, `.cc`, a rounding mode, `.hi`, `.wide`, `.sync`, `.v2` and `.shift`
("Unexpected instruction types specified for 'bfind'", "Illegal modifier"), and so does the
decoder.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction
'bfind'"). A special register is not a source, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `.shiftamt` after the type
(`bfind.u32.shiftamt`) and twice (`bfind.shiftamt.shiftamt.u32`); a register of type
`.f16x2` as the source, which 5.2.1 does not make compatible with an integer type
(`DataType.compatible`); the address of a variable with an offset (`g+4`) and the name of a
device function or of the kernel as the source, which the spec gives to `mov` (9.7.10.3).
Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep
tries are marks of it (`units/9.7.1.17.marks`). What `ptxas` makes of these forms was not
looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Bfind

/-- `.type = { .u32, .u64, .s32, .s64 }`. -/
def types : List DataType := [.u32, .u64, .s32, .s64]

/-- `bfind{.shiftamt}.t dst, a`: the source has the type of the instruction, the destination
is `.u32` whatever the type. -/
structure Form where
  /-- whether `.shiftamt` is there -/
  shiftamt : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The type of the destination: "destination d has type .u32". -/
def dstType : DataType := .u32

/-- The operands of the form can be read and written: the source with the type of the
instruction, the destination with `.u32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite dstType f.dst && Sem.canRead f.t f.a

/-- The modifiers, in the order of the syntax: `bfind.type` and `bfind.shiftamt.type`.
`ptxas` also takes `.shiftamt` after the type and twice; the syntax has it once, before the
type, and so does this. -/
def modsOf : List String → Except DecodeError (Bool × DataType)
  | ["shiftamt", t] => (LogicShift.typeOf "bfind" types [t]).map (true, ·)
  | [t] => (LogicShift.typeOf "bfind" types [t]).map (false, ·)
  | _ => invalid "bfind: the modifiers are .shiftamt, if it is there, and then the type"

/-- Which form an instruction is: `.shiftamt` or not, the type, and two operands, a
destination of type `.u32` and a source of the type (`IntArith.operands`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a] =>
    (modsOf i.mods).bind fun (s, t) =>
      (IntArith.operands "bfind" dstType t i.guarded dst [a]).bind fun _ => .ok ⟨s, t, dst, a⟩
  | _ => invalid "bfind: two operands, a register and a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "`bfind` introduced in PTX ISA version 2.0", "requires `sm_20` or higher". -/
def feature : Feature := ⟨"bfind"⟩

/-- What the form needs to be available: its type, and the instruction. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-! ### The semantics block, as it is written -/

/-- `msb = (.type==.u32 || .type==.s32) ? 31 : 63;` -/
def msb (t : DataType) : Nat := t.width - 1

/-- `if ( (.type==.s32 || .type==.s64) && (a & (1<<msb)) ) { a = ~a; }`. `1<<i` is
`BitVec.twoPow w i`, which the library defines as `1#w <<< i`. -/
def negate (t : DataType) (a : BitVec t.width) : BitVec t.width :=
  if t.elem.isSignedInt && a &&& BitVec.twoPow _ (msb t) != 0#_ then ~~~a else a

/-- `for (.s32 i=msb; i>=0; i--) { if (a & (1<<i)) { d = i; break; } }`, with `n` the
iterations left: the one of `i = n - 1` first, down to `i = 0`, after which the loop ends
with `d` as it was. The recursion is structural on `n`. -/
def loop {w : Nat} (a : BitVec w) (d : BitVec 32) : Nat → BitVec 32
  | 0     => d
  | i + 1 => if a &&& BitVec.twoPow w i != 0#w then BitVec.ofNat 32 i else loop a d i

/-- The whole block: `.u32 d = 0xffffffff;`, the loop from `i = msb`, and
`if (.shiftamt && d != 0xffffffff) { d = msb - d; }`, the subtraction of the `.u32` `d`. -/
def block (t : DataType) (shiftamt : Bool) (a : BitVec t.width) : BitVec 32 :=
  let d := loop (negate t a) 0xffffffff (msb t + 1)
  if shiftamt && d != 0xffffffff then BitVec.ofNat 32 (msb t) - d else d

/-- The result, as the `.u32` the destination is: the block. -/
def value (shiftamt : Bool) (t : DataType) (x : BitVec t.width) : BitVec dstType.width :=
  block t shiftamt x

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  Sem.write dstType f.dst (value f.shiftamt f.t x)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `bfind` does.** If the source reads as `x` and the destination can be written with
`.u32`, the program has one behaviour: the destination is set to the block's `d` for `x`,
nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id dstType f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id dstType f.dst (value f.shiftamt f.t x) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x =>
    (Sem.write dstType f.dst (value f.shiftamt f.t x)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-! ### What the block comes to

The test of the loop, `a & (1<<i)`, is the bit `i` of `a` (`test_eq`). So the loop gives
the highest set bit of `a` below `n` (`loop_found`), and `d` as it was where there is none
(`loop_none`). For a source that is not zero that is the bit below the leading zeros that
`clz` counts (`Clz.count`, `loop_width`); so for an unsigned type `bfind` is `msb - clz a`
and `bfind.shiftamt` is `clz a` (`value_unsigned`, `value_shiftamt_unsigned`). The result is
`0xffffffff` exactly where no bit is found: for zero with an unsigned type
(`value_eq_none_unsigned`), for zero and `-1` with a signed one (`value_eq_none_signed`). -/

theorem test_eq {w : Nat} (a : BitVec w) (i : Nat) :
    (a &&& BitVec.twoPow w i != 0#w) = a.getLsbD i := by
  rw [BitVec.and_twoPow]
  by_cases h : a.getLsbD i
  · have hi : i < w := by
      by_cases hc : i < w
      · exact hc
      · rw [BitVec.getLsbD_of_ge a i (by omega)] at h; cases h
    have : BitVec.twoPow w i ≠ 0#w := by
      intro e
      have := congrArg (·.getLsbD i) e
      simp [hi] at this
    simp [h, this]
  · simp [h]

/-- No bit below `n` is set: the loop leaves `d` as it was. -/
theorem loop_none {w : Nat} (a : BitVec w) (d : BitVec 32) :
    ∀ n, (∀ j, j < n → a.getLsbD j = false) → loop a d n = d
  | 0, _ => rfl
  | n + 1, h => by
    simp only [loop, test_eq, h n (by omega)]
    exact loop_none a d n fun j hj => h j (by omega)

/-- The bit `k` is set and none between it and `n`: the loop gives `k`. -/
theorem loop_found {w : Nat} (a : BitVec w) (d : BitVec 32) (k : Nat) (hk : a.getLsbD k = true) :
    ∀ n, k < n → (∀ j, k < j → j < n → a.getLsbD j = false) → loop a d n = BitVec.ofNat 32 k
  | 0, h, _ => absurd h (by omega)
  | n + 1, h, above => by
    by_cases e : k = n
    · subst e; simp [loop, test_eq, hk]
    · simp only [loop, test_eq, above n (by omega) (by omega)]
      exact loop_found a d k hk n (by omega) fun j h1 h2 => above j h1 (by omega)

/-- For a source that is not zero, the loop over the width gives the position below the
leading zeros: `w - 1 - clz a`. -/
theorem loop_width {w : Nat} (a : BitVec w) (d : BitVec 32) (h : a ≠ 0#w) :
    loop a d w = BitVec.ofNat 32 (w - 1 - Clz.count a) := by
  have hle := Clz.count_le a
  have hne : Clz.count a ≠ w := fun e => h ((Clz.count_eq_width_iff a).1 e)
  apply loop_found a d _ (Clz.stops_at_one a h) w (by omega)
  intro j h1 h2
  have := Clz.leading_zeros a (j - (w - Clz.count a))
  rwa [show w - Clz.count a + (j - (w - Clz.count a)) = j by omega] at this

/-- Zero has no bit set: the loop leaves `d`. -/
theorem loop_zero {w : Nat} (d : BitVec 32) (n : Nat) : loop (0#w) d n = d :=
  loop_none _ d n fun _ _ => BitVec.getLsbD_zero

/-- A position below 64 is not `0xffffffff`. -/
theorem ofNat_ne_none {k : Nat} (h : k < 64) : BitVec.ofNat 32 k ≠ 0xffffffff := by
  intro e
  have := congrArg BitVec.toNat e
  have h2 : (0xffffffff : BitVec 32).toNat = 4294967295 := rfl
  rw [BitVec.toNat_ofNat, h2] at this
  omega

/-- The unsigned types: `negate` leaves the source as it is. -/
theorem negate_unsigned {t : DataType} (h : t.elem.isSignedInt = false) (a : BitVec t.width) :
    negate t a = a := by
  simp [negate, h]

theorem width_pos {t : DataType} (h : t ∈ types) : 0 < t.width ∧ t.width ≤ 64 := by
  simp only [types, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem msb_succ {t : DataType} (h : t ∈ types) : msb t + 1 = t.width := by
  have := width_pos h; unfold msb; omega

/-- `msb - d` of a position `d = msb - c` is `c`. -/
theorem shift_value {w c : Nat} (hw : w ≤ 64) (hc : c ≤ w - 1) :
    BitVec.ofNat 32 (w - 1) - BitVec.ofNat 32 (w - 1 - c) = BitVec.ofNat 32 c := by
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  congr 1; omega

/-- **`bfind` of an unsigned type** and a source that is not zero: `msb - clz a`. -/
theorem value_unsigned {t : DataType} (ht : t ∈ types) (hu : t.elem.isSignedInt = false)
    (x : BitVec t.width) (hx : x ≠ 0#_) :
    value false t x = BitVec.ofNat 32 (msb t - Clz.count x) := by
  simp only [value, block, negate_unsigned hu, msb_succ ht, loop_width x _ hx]
  rfl

/-- **`bfind.shiftamt` of an unsigned type** and a source that is not zero: `clz a`, the
shift that takes the bit found to the most significant position. -/
theorem value_shiftamt_unsigned {t : DataType} (ht : t ∈ types) (hu : t.elem.isSignedInt = false)
    (x : BitVec t.width) (hx : x ≠ 0#_) :
    value true t x = BitVec.ofNat 32 (Clz.count x) := by
  have ⟨h0, h64⟩ := width_pos ht
  have hle := Clz.count_le x
  have hne : Clz.count x ≠ t.width := fun e => hx ((Clz.count_eq_width_iff x).1 e)
  simp only [value, block, negate_unsigned hu, msb_succ ht, loop_width x _ hx]
  have hn := ofNat_ne_none (k := t.width - 1 - Clz.count x) (by omega)
  simp only [Bool.true_and, bne_iff_ne, ne_eq, hn, not_false_eq_true, ite_true, msb]
  exact shift_value h64 (by omega)

/-- What the loop over the width gives is `0xffffffff` exactly for zero. -/
theorem loop_none_iff {w : Nat} (hw : w ≤ 64) (a : BitVec w) :
    loop a 0xffffffff w = 0xffffffff ↔ a = 0#w := by
  constructor
  · intro e
    by_cases h : a = 0#w
    · exact h
    · rw [loop_width a _ h] at e
      exact absurd e (ofNat_ne_none (by omega))
  · rintro rfl; exact loop_zero _ _

/-- The block is `0xffffffff` exactly where the source, negated if it is negative, is zero:
the loop then leaves `d`, and otherwise gives a position, and `msb - d` of a position is
not `0xffffffff` either. -/
theorem block_none_iff {t : DataType} (ht : t ∈ types) (s : Bool) (x : BitVec t.width) :
    block t s x = 0xffffffff ↔ negate t x = 0#_ := by
  have ⟨_, h64⟩ := width_pos ht
  unfold block
  rw [msb_succ ht]
  by_cases hz : negate t x = 0#_
  · rw [hz, loop_zero]; simp
  · have hle := Clz.count_le (negate t x)
    have hne : Clz.count (negate t x) ≠ t.width :=
      fun e => hz ((Clz.count_eq_width_iff _).1 e)
    have hn := ofNat_ne_none (k := t.width - 1 - Clz.count (negate t x)) (by omega)
    rw [loop_width _ _ hz]
    simp only [hz, iff_false]
    cases s
    · simpa using hn
    · simp only [Bool.true_and, bne_iff_ne, ne_eq, hn, not_false_eq_true, ite_true, msb]
      rw [shift_value h64 (by omega)]
      exact ofNat_ne_none (by omega)

/-- **No bit found, unsigned**: `0xffffffff` exactly for zero, with `.shiftamt` and
without. -/
theorem value_eq_none_unsigned {t : DataType} (ht : t ∈ types) (hu : t.elem.isSignedInt = false)
    (s : Bool) (x : BitVec t.width) : value s t x = 0xffffffff ↔ x = 0#_ := by
  show block t s x = (0xffffffff : BitVec 32) ↔ _
  rw [block_none_iff ht, negate_unsigned hu]

/-- **No bit found, signed**: `0xffffffff` exactly for zero and for `-1`, all ones, whose
complement is zero, with `.shiftamt` and without. -/
theorem value_eq_none_signed {t : DataType} (ht : t ∈ types) (hs : t.elem.isSignedInt = true)
    (s : Bool) (x : BitVec t.width) :
    value s t x = 0xffffffff ↔ x = 0#_ ∨ x = BitVec.allOnes _ := by
  have ⟨h0, _⟩ := width_pos ht
  show block t s x = (0xffffffff : BitVec 32) ↔ _
  rw [block_none_iff ht]
  simp only [negate, hs, Bool.true_and, test_eq, msb]
  by_cases hb : x.getLsbD (t.width - 1)
  · simp only [hb, ite_true]
    have hx0 : x ≠ 0#_ := by rintro rfl; simp at hb
    constructor
    · intro e; right
      rw [← BitVec.not_not (b := x), e]; simp
    · rintro (e | e)
      · exact absurd e hx0
      · subst e; simp
  · simp only [hb, Bool.false_eq_true, ite_false]
    constructor
    · exact Or.inl
    · rintro (e | e)
      · exact e
      · subst e; simp [BitVec.getLsbD_allOnes] at hb; omega

end Bfind

end Instructions

end PTX
