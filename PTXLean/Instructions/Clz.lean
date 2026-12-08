module

public import PTXLean.Instructions.IntArith

/-!
# `clz` (9.7.1.16)

# `clz` (9.7.1.16)

```
clz.type  d, a;          .type = { .b32, .b64 };
```

"Count the number of leading zeros in a starting with the most-significant bit and place
the result in 32-bit destination register d. Operand a has the instruction type, and
destination d has type .u32. For .b32 type, the number of leading zeros is between 0 and
32, inclusively. For .b64 type, the number of leading zeros is between 0 and 64,
inclusively."

```
.u32  d = 0;
if (.type == .b32)   { max = 32; mask = 0x80000000; }
else                 { max = 64; mask = 0x8000000000000000; }

while (d < max && (a&mask == 0) ) {
    d++;
    a = a << 1;
}
```

| Form | | Checked |
|---|---|---|
| `clz.b32`, `clz.b64` | defined: the number of zeros above the highest set bit of `a`, 32 or 64 where `a` is zero, written to a destination of type `.u32` | the device: random programs, and the probe for both forms |
| either under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `mul`, `min` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `clz`: where the guard is false, the second component of a `.v2 .u32` register gets the value of the first, with both forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

The form, its decoder, its program and the count are this file's. The rule for the
operands is `IntArith.operands` (`Instructions/IntArith.lean`), with `.u32` as the type of
the destination and the type of the instruction as that of the source; the type is read by
`LogicShift.typeOf`. Neither file is changed.

**The count, read against the block.** The block counts `d` up from 0 while `d < max` and
the highest bit of `a` is clear, shifting `a` left each time: it stops at the highest set
bit of `a`, or at `max`, the width, where `a` has none. That is the number of leading
zeros. The program computes it with `BitVec.clz` of the library of Lean (`count`), which is
defined by structural recursion over the positions from the highest down, with no
well-founded recursion, so that the kernel evaluates it. Four lemmas say that it is the
count the block makes, from the lemmas of the library: it is at most the width
(`count_le`), the width exactly where `a` is zero (`count_eq_width_iff`), the bits from
position `w - count a` up are zero (`leading_zeros`), and where `a` is not zero the bit at
`w - 1 - count a` is set (`stops_at_one`); so the zeros counted are all there are above the
highest set bit. The block is also here as it is written (`block`, the loop with its
condition `d < max` as fuel, structural too), and the tests check that it and `count` give
the same for the highest set bit at every position, with the bits below it clear and set,
for zero, and for every row the device gave (`Tests/Instructions/ClzVectors.lean`). That
the two agree for every value is not proved. The count is at most 64, so it is the `.u32`
the destination gets, with nothing cut.

**What the probe ran.** `scripts/probes/clz.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, the loop of the
block as written, and not with the model. For both forms: from a register of the type, zero
and the highest set bit at every position with the bits below it clear and with them set,
`0xaaaa...`, `0x5555...` and the low `n` bits of `0xdeadbeefcafef00d` and
`0x0123456789abcdef` (68 values of `.b32`, 132 of `.b64`: at bit 0 the bit alone and the bits up to it are
the same value, 1); integer constants within the type
and not (negative ones, `2^32` and more with `.b32`, `2^63` and `2^64 - 1`), `WARP_SZ`, and
the bits of floating-point constants of the size (`0f3F800000`, `0f00000000`, `0f80000000`,
`0f7F800000`, `0f00000001`, and the same five with `0d` for `.b64`), and with `.b64`
decimal constants (`1.5`, `1e3`, `-2.5`, `0.0`); as the source, registers of the integer,
bit-size and floating-point types of the size, loaded from memory, and of `.f16x2` with
`.b32`; as the destination, registers of `.u32`, `.s32` and `.b32`; a source in a register
of the bit-size type or of the floating-point type of the size that a floating-point
instruction wrote (`ld.global.f32` and `add.f32` with `.b32`, `ld.global.f64` and
`add.f64` with `.b64`), and with `.b32` in a `.b32` register and in an `.f16x2` register
that `add.rn.f16x2` wrote (four values each), whose bits the
device counts as the section says, where a count of the number converted to an integer
would differ (for `shl.b64` the assembler converts, D17); a guard that holds and one that
does not; a component of a `.v2` register as destination, first and second, with a guard
and without; a component of a `.v2` register of the bit-size type of the size as the
source; with `.b32` the
destination as the source, with registers of `.u32`, `.s32` and `.b32`, under a guard and
without; and the two examples of the section. That is 406 cases, and the device gives what
the section says for every one but the four of D1. With the optimizer on (`clz.py -O3`) it
gives the same. `scripts/probes/clz-vectors.py` writes what the device gives into
`Tests/Instructions/ClzVectors.lean` for the cases in which the instruction is executed and
whose form the model defines: those without a guard, and those under a guard that holds
with a register as destination. There the model's result, and the block's, is checked
against every row, a constant read as the model reads it (`Const.toBits?`).
`Tests/Instructions/Clz.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has both forms, registers of the integer, bit-size and
floating-point types of the size as the source and of `.u32`, `.s32` and `.b32` as the
destination, components of the `.v4 .u32` register as the destination and, with `.b32`,
as the source, integer constants and the bits of floating-point constants as the source,
with `.b32` the destination as the source, and guards. One time in three a second
`clz.b32` counts the result of the first, so that small numbers are counted too.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `clz` under a guard, plain and negated, and a program that
contains such a `clz` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to
the appropriate size", 4.5.1): `clz.b32 d, 0x100000000` counts 0 and gives 32, and
`clz.b32 d, -1` counts `0xffffffff` and gives 0; `ptxas` takes them and the device gives
these counts. The bits of a floating-point constant of the size are a value of a bit-size
type (`Const.toBits?`): `clz.b32 d, 0f3F800000` gives 2, as on the device. `ptxas` refuses
one of the other size (`0d...` with `.b32`, `0f...` with `.b64`), and so does the decoder.
A decimal floating-point constant is a double (4.5.2), so it is a constant of the size of
`.b64` and not of `.b32`: with `.b64` `ptxas` takes it, the decoder reads its 64 bits, and
`clz.b64 d, 1.5` counts `0x3ff8000000000000` and gives 2, `1e3` gives 1, `-2.5` 0 and
`0.0` 64, as on the device; with `.b32` `ptxas` refuses `1.5` and `1.0`, and so does the
decoder.

**The operands** (`IntArith.operands`). The source is a register of a type compatible with
the type of the instruction (5.2.1: a bit-size type is compatible with every type of its
size, the integer and floating-point ones and `.f16x2` for `.b32`), a component of a vector
register of such a type, or a constant. The destination is a register of a type compatible
with `.u32`, `.u32`, `.s32` or `.b32`, or a component of a vector register of such a type,
whatever the type of the instruction: a 64-bit register is not a destination of `clz.b64`.
`ptxas` takes exactly these and refuses a register of another size, a floating-point
register as the destination (`.f32`, `.f64`, `.f16x2`), a `.f16` register as the source,
and a predicate.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
2.0", "requires `sm_20` or higher": a form names its type and the feature `clz`, which the
table has from PTX 2.0 on `sm_20` and higher. Every version and target of the range of the
project, PTX 7.0 to 9.5, has it, so the row refuses nothing there; it is there because the
section states it, as for `shf` and the forms of `bar` from PTX 2.0. `scripts/probes/clz.py`
asks `ptxas` the two forms at eight pairs of version and target from PTX 7.0 and `sm_75` to
PTX 9.2 and `sm_121`, and it takes each. The grid starts at PTX 7.0 because the range of
the project does; this `ptxas` would also assemble PTX 6.3 to 6.5 for `sm_75` (asked by
hand). That the forms are there from PTX 2.0 and on `sm_20` and the targets up to `sm_75`
is from the spec only: this `ptxas` assembles for no target below `sm_75`.

**The modifiers.** One modifier, the type. `ptxas` refuses `clz.u32`, `clz.s32`,
`clz.u64`, `clz.s64`, `clz.b16` (with a 16- or a 32-bit destination), `clz.b8`,
`clz.b128`, `clz.pred`, `clz.f32`, `clz.f64`, `clz` with no type, the type twice, two
types, `.pred` beside the type, and `.sat`, `.ftz`, a rounding mode, `.cc`, `.wide` and
`.hi` ("Unexpected instruction types specified for 'clz'", "Illegal modifier"), and so does
the decoder.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'clz'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as the source, which the
spec gives to `mov` (9.7.10.3). Each is a probe of `scripts/probes/instructions.sh` marked
`STRICTER`, and those the sweep tries are marks of it (`units/9.7.1.16.marks`). What
`ptxas` makes of these forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Clz

/-- `.type = { .b32, .b64 }`. -/
def types : List DataType := [.b32, .b64]

/-- `clz.t dst, a`: the source has the type of the instruction, the destination is `.u32`
whatever the type. -/
structure Form where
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

/-- Which form an instruction is: one modifier, `.b32` or `.b64`, and two operands, a
destination of type `.u32` and a source of the type (`IntArith.operands`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a] =>
    (LogicShift.typeOf "clz" types i.mods).bind fun t =>
      (IntArith.operands "clz" dstType t i.guarded dst [a]).bind fun _ => .ok ⟨t, dst, a⟩
  | _ => invalid "clz: two operands, a register and a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "`clz` introduced in PTX ISA version 2.0", "requires `sm_20` or higher". -/
def feature : Feature := ⟨"clz"⟩

/-- What the form needs to be available: its type, and the instruction. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- **The semantics block, as it is written**: `d` counts up from 0 while `d < max` and the
bit `mask` of `a` is clear, and `a` is shifted left by one each time. `max` is the width of
the type, and `mask` its highest bit. The fuel is `max - d`, the iterations the loop has
left, so that the recursion is structural; the loop's condition `d < max` is the fuel not
being used up. Not what the program computes: that is `count`, and the tests check that the
two agree on the values the device ran. -/
def loop {w : Nat} : (fuel d : Nat) → BitVec w → Nat
  | 0,        d, _ => d
  | fuel + 1, d, a =>
    if a &&& BitVec.twoPow w (w - 1) == 0 then loop fuel (d + 1) (a <<< 1) else d

/-- The block for a source of width `w`: `d = 0`, `max = w`. -/
def block {w : Nat} (a : BitVec w) : Nat := loop w 0 a

/-- The number of leading zeros of `a`: the zeros above its highest set bit, or the width
where `a` is zero. It is `BitVec.clz`, of the library of Lean, which is defined by
structural recursion over the positions from the highest down, so that the kernel can
evaluate it (`decide +kernel`); the lemmas below are the library's and say that it is the
count the block makes. -/
def count {w : Nat} (a : BitVec w) : Nat := (BitVec.clz a).toNat

/-- The count is at most the width: "between 0 and 32 [64], inclusively". -/
theorem count_le {w : Nat} (a : BitVec w) : count a ≤ w := by
  have := BitVec.clz_le (x := a)
  have h : w < 2 ^ w := Nat.lt_two_pow_self
  simp only [count, BitVec.le_def, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h] at this ⊢
  exact this

/-- It is the width exactly where `a` is zero. -/
theorem count_eq_width_iff {w : Nat} (a : BitVec w) : count a = w ↔ a = 0#w := by
  have h : w < 2 ^ w := Nat.lt_two_pow_self
  rw [← BitVec.clz_eq_iff_eq_zero, count]
  constructor
  · intro e; apply BitVec.eq_of_toNat_eq
    simp only [e, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  · intro e; simp only [e, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The bits from position `w - count a` up are zero: these are the leading zeros. -/
theorem leading_zeros {w : Nat} (a : BitVec w) (j : Nat) : a.getLsbD (w - count a + j) = false :=
  BitVec.getLsbD_false_of_clzAuxRec (x := a) (n := w - 1)
    (fun i hi => BitVec.getLsbD_of_ge a i (by omega)) j

/-- Where `a` is not zero, the bit below them is set: the count stops at the highest set
bit, as the block's loop does. -/
theorem stops_at_one {w : Nat} (a : BitVec w) (h : a ≠ 0#w) :
    a.getLsbD (w - 1 - count a) = true :=
  BitVec.getLsbD_true_of_eq_clzAuxRec_of_ne_zero (x := a) (n := w - 1) h
    (fun i hi => BitVec.getLsbD_of_ge a i (by omega))

/-- The result: the count, as the `.u32` the destination is. It is at most 64, so it is
the count itself. -/
def value (t : DataType) (x : BitVec t.width) : BitVec dstType.width :=
  BitVec.ofNat _ (count x)

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  Sem.write dstType f.dst (value f.t x)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `clz` does.** If the source reads as `x` and the destination can be written with
`.u32`, the program has one behaviour: the destination is set to the number of leading
zeros of `x`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id dstType f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id dstType f.dst (value f.t x) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x =>
    (Sem.write dstType f.dst (value f.t x)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Clz

end Instructions

end PTX
