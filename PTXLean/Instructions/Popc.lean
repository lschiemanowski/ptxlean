module

public import PTXLean.Instructions.IntArith

/-!
# `popc` (9.7.1.15)

```
popc.type  d, a;
.type = { .b32, .b64 };
```

"Count the number of one bits in a and place the resulting population count in 32-bit
destination register d. Operand a has the instruction type and destination d has type
.u32."

```
.u32  d = 0;
while (a != 0) {
   if (a & 0x1)  d++;
   a = a >> 1;
}
```

| Form | | Checked |
|---|---|---|
| `popc.b32`, `popc.b64` | defined: the number of one bits of `a`, a `.u32` value, to a destination of 32 bits | the device: random programs, and the probe for each of the two forms |
| either under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `mul`, `min` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `popc`: where the guard is false, the second component of a `.v2` register gets the value of the first, with both forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

The form, its decoder, its program and the count are this file's. The rule for the
operands is `IntArith.operands` (`Instructions/IntArith.lean`), with a type of its own for
the destination, `.u32`, which it has for `mul.wide`; this unit adds nothing to that file.

**The count and the block.** `value` is the number of one bits of `a` among its `n` bits,
`n` the width of the type, as `BitVec.cpopNatRec` of Lean's library counts them: a
recursion on the number of bits, which the kernel can evaluate, so the tests check it with
`decide +kernel`. The block of the section is a loop that ends when `a` is zero; `block` is
that loop as it is written, given a bound on the number of its passes (`fuel`), at each pass
`a & 0x1` (`a &&& 1`) and `a >> 1`, a logical shift of the bits (`>>>`). After `n` passes `a`
is zero, so with a bound of `n` or more the loop has ended: `block_eq` says that `block`
gives the count of `value` with any bound of `n` or more. So the definition is read against
the block by a theorem, and not only by examples. The count is at most 64 and fits the
destination, so nothing is cut when it is written as a `.u32`.

**What the probe ran.** `scripts/probes/popc.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python (the block run as it
is written), not with the model. For each of the two forms: every single bit, every word
with all bits but one, the words of the `k` low and of the `k` high bits for every `k` (so
every count from 0 to the width, zero and all ones among them), patterns of alternating
bits, nibbles and bytes, `0x8000...0001`, and the low `n` bits of `0xdeadbeefcafef00d` and
`0x0123456789abcdef`, from registers; integer constants within the type and outside it
(negative ones, `2^n` and more for `.b32`, `2^63` and `2^64 - 1`) and `WARP_SZ`; the
floating-point constants `0f3F800000`, `0fFFC00001`, `0f80000000` and `0f7F800000` with
`.b32` and `0d3FF8000000000000`, `0d7FF8000000000001`, `0d8000000000000000`, `1.5`, `0.1`
and `-2.5` with `.b64`, whose bits the device counts; `a` in a register of each type of the
size of the type (`.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`; `.b64`, `.u64`, `.s64` and
`.f64`) with `d` a register of each of `.u32`, `.s32` and `.b32`; `a` in a register that a
floating-point instruction wrote (a `.b32` and an `.f32` register written by `ld.global.f32`
and by `add.f32`, a `.b32` register written by `add.rn.f16x2`, a `.b64` and an `.f64`
register written by `ld.global.f64` and by `add.f64`), at values whose count of bits differs
from the count of the number converted to an integer, which the device counts as bits (for
`shl.b64` it does not, D17); a guard that holds and one that does not; a component of a
`.v2` register of `.u32`, `.s32` and `.b32` as destination, first and second, with a guard
and without; a component as `a`; with `.b32` the destination the same register as `a`, with
a guard and without; and the two examples of the section. That is 569 cases, and the device
gives what the section says for every one but the six of D1. With the optimizer on
(`popc.py -O3`) it gives the same. `scripts/probes/popc-vectors.py` writes what the device
gives into `Tests/Instructions/PopcVectors.lean` for the cases in which the instruction is
executed and whose form the model defines: those without a guard, and those under a guard
that holds with a register as destination. There the model's result is checked against
every row, a constant read as the model reads it (`Const.toBits?`).
`Tests/Instructions/Popc.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has the two forms; `a` a register of each type of the size in
the pool (`.b32`, `.u32`, `.s32`, `.f32`; `.b64`, `.u64`, `.s64`, `.f64`), with `.b32` a
component of the `.v4 .u32` register, or a constant (an integer, or the bits of a
floating-point constant of the size); `d` a `.u32`, `.s32` or `.b32` register or a component
of the `.v4 .u32` register; and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `popc` under a guard, plain and negated, and a program that
contains such a `popc` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction ("converted to the appropriate
size", 4.5.1): an integer constant gives its low `n` bits, so `popc.b32 d, 4294967299`
counts the bits of 3 and `popc.b32 d, -1` 32 of them (cases of the probe:
`popc.b32 const 4294967299`, `popc.b32 const -1`); a floating-point constant of the size of
the type gives its bits, `0f...` with `.b32` and `0d...` or a decimal one with `.b64`
(`Const.toBits?`): `popc.b32 d, 0f3F800000` is 7, and `popc.b64 d, 1.5` is 11. `ptxas`
takes these and the device gives these counts. `ptxas` refuses a decimal constant with
`.b32`, `0d...` with `.b32` and `0f...` with `.b64`, which have no value of the type.

**The operands** (`IntArith.operands`). `a` is a register of a type of the size of the type
of the instruction, which with a bit-size type is every type of its size (5.2.1): `.b32`,
`.u32`, `.s32`, `.f32` and `.f16x2`, or `.b64`, `.u64`, `.s64` and `.f64`; a component of a
vector register of such a type; or a constant that has a value of the type. `d` is a
register of a type compatible with `.u32`: `.u32`, `.s32` or `.b32`, or a component of a
vector register of such a type, with `.b64` as with `.b32` ("destination d has type .u32").
`ptxas` takes all of these, and refuses a 64-bit destination (also with `.b64`), an `.f32`
destination, 16-bit registers, a 32-bit `a` with `.b64` and a 64-bit one with `.b32`, a
predicate, a `.b128` register, and a whole vector register.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
2.0", "popc requires sm_20 or higher": each form names the feature `popc`, which the feature
table has as the section says (`since 2 0 (.atLeast 20)`), as it has the rows of `fma.f32`
and of `addc` with 64 bits. For the versions of the project, from 7.0 on, the version of the
clause always holds; what the row decides there is the target, which must be `sm_20` or
higher. The probe asks `ptxas` both forms under eight pairs of version and target, from PTX
7.0 with `sm_75` (the oldest target it takes) to PTX 9.2 with `sm_121a`, and it takes them
under each; a target below `sm_20` is from the spec only.

**The modifiers.** The type, once: `popc` without a type, with two types or with the type
twice is not PTX, nor is a type other than `.b32` and `.b64`: `.u32`, `.s32`, `.u64`,
`.s64`, `.b16`, `.u16`, `.b8`, `.b128`, `.pred`, `.f32`. Nor is `.sat` or `.cc`. `ptxas`
refuses each of these ("Unexpected instruction types specified for 'popc'", "Illegal
modifier").

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'popc'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10); `ptxas` says "Special register
argument not allowed for instruction 'popc'".

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as `a`, which the spec
gives to `mov` (9.7.10.3). Each is a probe of `scripts/probes/instructions.sh` marked
`STRICTER`, and those the sweep tries are marks of it (`units/9.7.1.15.marks`). What
`ptxas` makes of these forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Popc

/-- The types of `popc`: `.type = { .b32, .b64 }`. -/
def types : List DataType := [.b32, .b64]

/-- The type of the destination, whatever the type of the instruction: "destination d has
type .u32". -/
def dstType : DataType := .u32

/-- `popc.t dst, a` -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written: `a` with its type, the destination
with `.u32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite dstType f.dst && Sem.canRead f.t f.a

/-- Which form an instruction is: one modifier, `.b32` or `.b64`, and two operands. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a] =>
    (LogicShift.typeOf "popc" types i.mods).bind fun t =>
      (IntArith.operands "popc" dstType t i.guarded dst [a]).bind fun _ => .ok ⟨t, dst, a⟩
  | _ => invalid "popc: two operands, a register and a value, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 2.0", "popc requires sm_20 or higher". -/
def feature : Feature := ⟨"popc"⟩

/-- What the form needs to be available: its type, and `popc`. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- **The count**: the number of one bits of `x` among its `w` bits ("count the number of
one bits in a"), by `BitVec.cpopNatRec` of Lean's library. -/
def count {w : Nat} (x : BitVec w) : Nat := x.cpopNatRec w 0

/-- The result for an operand of type `t`: its count, as a `.u32`. -/
def value (t : DataType) (x : BitVec t.width) : BitVec dstType.width :=
  BitVec.ofNat _ (count x)

/-- **The block of the section**, as it is written, with a bound on the number of passes of
its loop: `d` is the count so far and `a` what is left of the operand. While `a != 0`: if
`a & 0x1`, `d++`; and `a = a >> 1`, a logical shift. With no passes left it gives `d`. -/
def block {w : Nat} : (fuel : Nat) → (a : BitVec w) → (d : Nat) → Nat
  | 0, _, d => d
  | fuel + 1, a, d =>
    if a != 0#w then block fuel (a >>> 1) (if (a &&& 1#w) != 0#w then d + 1 else d) else d

/-- `a & 0x1` is not zero where the lowest bit of `a` is set. -/
theorem and_one_ne_zero {w : Nat} (a : BitVec w) :
    ((a &&& 1#w) != 0#w) = a.getLsbD 0 := by
  cases w with
  | zero => simp [BitVec.of_length_zero]
  | succ w =>
    cases h : a.getLsbD 0
    · simp only [bne_eq_false_iff_eq]
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_one, BitVec.getElem_zero]
      by_cases hi0 : i = 0
      · subst hi0; simp [BitVec.getLsbD_eq_getElem] at h; simp [h]
      · simp [hi0]
    · simp only [bne_iff_ne, ne_eq]
      intro h0
      have h1 : (a &&& 1#(w + 1)).getLsbD 0 = false := by rw [h0]; simp
      rw [BitVec.getLsbD_and, h] at h1
      simp at h1

/-- One pass of the block counts the lowest bit and goes on with the rest. -/
theorem cpopNatRec_succ_shift {w : Nat} (a : BitVec w) (n : Nat) :
    a.cpopNatRec (n + 1) 0 = (a.getLsbD 0).toNat + (a >>> 1).cpopNatRec n 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : a.cpopNatRec (n + 1 + 1) 0 = a.cpopNatRec (n + 1) 0 + (a.getLsbD (n + 1)).toNat := by
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, Nat.zero_add]
    have e2 : (a >>> 1).cpopNatRec (n + 1) 0
        = (a >>> 1).cpopNatRec n 0 + ((a >>> 1).getLsbD n).toNat := by
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, Nat.zero_add]
    have e3 : (a >>> 1).getLsbD n = a.getLsbD (n + 1) := by
      simp [BitVec.getLsbD_ushiftRight, Nat.add_comm]
    rw [e1, e2, ih, e3]
    omega

/-- The block with a bound of `fuel` passes counts the one bits of `a` below `fuel`, and
adds them to `d`. -/
theorem block_eq_cpopNatRec {w : Nat} (fuel : Nat) (a : BitVec w) (d : Nat) :
    block fuel a d = d + a.cpopNatRec fuel 0 := by
  induction fuel generalizing a d with
  | zero => simp [block]
  | succ fuel ih =>
    by_cases h : a = 0#w
    · subst h; simp [block]
    · rw [block, ite_eq_left_of_eq_true _ _ (by simp [h]), ih, cpopNatRec_succ_shift, and_one_ne_zero]
      cases a.getLsbD 0 <;> (simp; try omega)

/-- **The definition is the block.** With a bound of `n` passes or more, `n` the width of
the type, the block of the section, started with `d = 0`, gives the count of `value`: the
loop has ended by then. -/
theorem block_eq {w : Nat} (fuel : Nat) (h : w ≤ fuel) (a : BitVec w) :
    block fuel a 0 = count a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [block_eq_cpopNatRec, Nat.zero_add, count, BitVec.cpopNatRec_of_le k w (Nat.le_refl w)]

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  Sem.write dstType f.dst (value f.t x)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `popc` does.** If `a` reads as `x` and the destination can be written with
`.u32`, the program has one behaviour: the destination is set to the number of one bits of
`x`, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id dstType f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id dstType f.dst (value f.t x) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x =>
    (Sem.write dstType f.dst (value f.t x)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Popc

end Instructions

end PTX
