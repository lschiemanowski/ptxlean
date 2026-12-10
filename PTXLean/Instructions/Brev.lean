module

public import PTXLean.Instructions.IntArith

/-!
# `brev` (9.7.1.19)

```
brev.type  d, a;
.type = { .b32, .b64 };
```

"Perform bitwise reversal of input."

```
msb = (.type==.b32) ? 31 : 63;
for (i=0; i<=msb; i++) {
    d[i] = a[msb-i];
}
```

| Form | | Checked |
|---|---|---|
| `brev.b32`, `brev.b64` | defined: `a` with its bits in the reverse order, to a destination of the type | the device: random programs, and the probe for each of the two forms, at `-O0` and `-O3` |
| either under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `popc`, `clz`, `bfe` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `brev`: where the guard is false, `.y` of a `.v2` register and `.y`, `.z` and `.w` of a `.v4` register get the value of `.x`, with both types (`.v2` only for `.b64`). The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with each component |

Nothing else is refused: every form of the section is defined but the one of D1. The form
is `LogicShift.Unary` (`Instructions/LogicShift.lean`), an instruction whose destination
and source have its type, and its rule for the operands is `LogicShift.operands`, which is
`IntArith.operands` with the destination of the type of the sources
(`IntArith.operands_same`); this unit adds nothing to either file.

**The block and the result.** `block` is the semantics block as it is written: the loop
over `i` from `0` to `msb`, which is `List.range w` with `w` the width of the type, each
pass setting `d[i]` (`put`) to `a[msb-i]`, starting from what the destination held. `value`
is `BitVec.reverse` of Lean's library, a recursion on the width that the kernel evaluates,
so the tests check it with `decide +kernel`. `block_eq` says that the block gives
`BitVec.reverse` of the operand whatever the destination held: the definition is read
against the block by a theorem, and not only by examples. `getLsbD_value` says the same bit
by bit, `value_value` that reversing twice gives the operand back, and `block_block` the
same of the block.

**What the probe ran.** `scripts/probes/brev.py` compares the device (an RTX 5090, CUDA
13.2) with the section as read in Python (the loop of the block run as it is written), not
with the model, with the module assembled once by `ptxas -O0` and once by `ptxas -O3`. For
each of the two types, the grid: all zeros, all ones, each single bit, each pair of
adjacent bits, fourteen patterns that are not palindromes, and 32 random operands (108
distinct values with `.b32`, 173 with `.b64`), each from a `.b{w}` register and each as an
integer constant; integer constants that are negative, and with `.b32` ones of `2^32` and
more; `WARP_SZ`; the floating-point constants `0f3F800000`, `0f80000000` and `0fFFC00001`
with `.b32`, and `0d3FF0000000000000`, `0d8000000000000000`, `1.5`, `-2.5` and `0.1` with
`.b64`; every pair of a destination and a source register of the types of the size
(`.b32`, `.u32`, `.s32`, `.f32`, `.f16x2`; `.b64`, `.u64`, `.s64`, `.f64`); `a` in a
register that a floating-point instruction wrote (`ld.global.f32`, `add.f32`,
`add.rn.f16x2`; `ld.global.f64`, `add.f64`), whose bits the device reverses (no D17); a guard
that holds and one that does not, with a register and a constant as `a`; the destination
the same register as `a`, with and without a guard; `a` in each component of a `.v2` and of
a `.v4` register of `.u32`, `.b32` and `.f32` with `.b32`, and of a `.v2` register of
`.u64`, `.b64` and `.f64` with `.b64` (a `.v4` of 64 bits is not a register), each
component holding a value of its own, written component by component and by one vector load
(the units of `bfe` and `bfi` met a wrong read of a later component, D20 and D26; `brev` has
none); the destination in each of those components, without a guard, and for `.u32` and
`.u64` with a guard that holds and one that does not, the other components read back; and
the destination one component and `a` another of the same register. That is 782 cases (358
with `.b32`, 424 with `.b64`), and with each option of the assembler the device gives what
the section says for every one but the five of D1. The probe also asks `ptxas` the two forms
under eight pairs of a version and a target. `scripts/probes/brev-vectors.py` writes what the
device gives with `-O0` into `Tests/Instructions/BrevVectors.lean` for the cases in which
the instruction is executed and whose form the model defines (600 distinct sources, 238
with `.b32` and 362 with `.b64`): there the model's result is checked against every row, a
constant read as the model reads it (`Const.toBits?`). `Tests/Instructions/Brev.lean` has
examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has the
two forms; the destination and `a` a register of each type of the size in the pool, with
`.b32` a component of the `.v4 .b32` register, `a` a constant at times (an integer, or the
bits of a floating-point constant of the size), with `.b32` at times the destination, a
second `brev` at times whose source is the destination of the first, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `brev` under a guard, plain and negated, and a program that
contains such a `brev` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction ("converted to the appropriate
size", 4.5.1): an integer constant gives its low `w` bits, so `brev.b32 d, 4294967299`
reverses the bits of 3; a floating-point constant of the size of the type gives its bits,
`0f...` with `.b32` and `0d...` or a decimal one with `.b64` (`Const.toBits?`). `ptxas`
refuses a decimal constant with `.b32`, `0d...` with `.b32` and `0f...` with `.b64`, which
have no value of the type.

**The operands** (`LogicShift.operands`). `d` and `a` are registers of a type of the size of
the type of the instruction, which with a bit-size type is every type of its size (5.2.1):
`.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`, or `.b64`, `.u64`, `.s64` and `.f64`; or a
component of a vector register of such a type; `a` may also be a constant that has a value
of the type. A register wider than the type is not an operand: the relaxed rule of 9.4.1 is
for `ld`, `st` and `cvt` only, and `ptxas` refuses a 64-bit `d` or `a` with `.b32`
("Arguments mismatch"), so no wider destination has a part the instruction leaves. `ptxas`
refuses a narrower register too, 16-bit and `.b128` ones, a predicate, and a whole vector
register.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
2.0", "brev requires sm_20 or higher": each form names the feature `brev`, which the feature
table has as the section says (`since 2 0 (.atLeast 20)`), as it has `popc` and `clz`. For
the versions of the project, from 7.0 on, the version always holds; what the row decides is
the target, which must be `sm_20` or higher. The probe asks `ptxas` both forms under eight
pairs of version and target, from PTX 7.0 with `sm_75` (the oldest target it takes) to PTX
9.2 with `sm_121a`, and it takes them under each; a target below `sm_75` is from the spec
only.

**The modifiers.** The type, once: `brev` without a type, with two types or with the type
twice is not PTX, nor is a type other than `.b32` and `.b64`: `.u32`, `.s32`, `.u64`, `.s64`,
`.b16`, `.u16`, `.b8`, `.b128`, `.pred`, `.f32`. `ptxas` refuses each of these ("Unexpected
instruction types specified for 'brev'"), so none is `STRICTER`. Nor is `.sat` or `.cc`
("Illegal modifier").

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'brev'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10); `ptxas` says "Special register
argument not allowed for instruction 'brev'".

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as `a`, which the spec
gives to `mov` (9.7.10.3). Each is a probe of `scripts/probes/instructions.sh` marked
`STRICTER`, and those the sweep tries are marks of it (`units/9.7.1.19.marks`). What
`ptxas` makes of these forms was not looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Brev

/-- `brev.t dst, a`: a destination and a source of the type of the instruction. -/
abbrev Form := LogicShift.Unary

/-- The types of `brev`: `.type = { .b32, .b64 }`. -/
def types : List DataType := [.b32, .b64]

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := LogicShift.Unary.typed f

/-- Which form an instruction is: one modifier, `.b32` or `.b64`, and two operands, a
destination and a source of the type (`LogicShift.operands`, which is
`IntArith.operands` with the destination of the type of the source). -/
def decode (i : LInstr) : Except DecodeError Form := LogicShift.Unary.decode "brev" types i

/-- "Introduced in PTX ISA version 2.0", "brev requires sm_20 or higher". -/
def feature : Feature := ⟨"brev"⟩

/-- What the form needs to be available: its type, and `brev`. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- `d[i] = b`: the bits of `d`, with the bit `i` set to `b`. -/
def put {w : Nat} (d : BitVec w) (i : Nat) (b : Bool) : BitVec w :=
  if b then d ||| (1#w <<< i) else d &&& ~~~(1#w <<< i)

/-- **The block of the section**, as it is written, for an operand of `w` bits and the
value `d` the destination held before:

```
msb = (.type==.b32) ? 31 : 63;
for (i=0; i<=msb; i++) {
    d[i] = a[msb-i];
}
```

`msb` is `w - 1`, and the loop runs `i` from `0` to `msb`, which is `List.range w`. -/
def block {w : Nat} (a d : BitVec w) : BitVec w :=
  (List.range w).foldl (fun d i => put d i (a.getLsbD (w - 1 - i))) d

/-- **The result** for an operand of type `t`: its bits in the reverse order, by
`BitVec.reverse` of Lean's library, a recursion on the width that the kernel evaluates.
`block_eq` says that it is the block. -/
def value (t : DataType) (x : BitVec t.width) : BitVec t.width := x.reverse

/-- Setting the bit `i` (below the width) changes the bit `i` and no other. -/
theorem getLsbD_put {w : Nat} (d : BitVec w) {i : Nat} (hi : i < w) (b : Bool) (j : Nat) :
    (put d i b).getLsbD j = if j = i then b else d.getLsbD j := by
  unfold put
  by_cases hj : j = i
  · subst hj
    cases b <;> simp [hi]
  · cases b <;> simp only [hj, ite_false, Bool.false_eq_true, ite_true,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
    · cases h : d.getLsbD j
      · simp
      · have := BitVec.lt_of_getLsbD h
        simp [this]; omega
    · simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]; omega

/-- After the passes `0` to `n - 1` of the loop, the bits below `n` are those of the
operand in the reverse order, and the others are those `d` had. -/
theorem getLsbD_foldl {w : Nat} (a d : BitVec w) (n : Nat) (hn : n ≤ w) (j : Nat) :
    ((List.range n).foldl (fun d i => put d i (a.getLsbD (w - 1 - i))) d).getLsbD j
      = if j < n then a.getLsbD (w - 1 - j) else d.getLsbD j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      getLsbD_put _ (by omega), ih (by omega)]
    by_cases h : j = n
    · subst h; simp
    · by_cases h' : j < n
      · simp [h, h', show j < n + 1 by omega]
      · simp [h, h', show ¬ j < n + 1 by omega]

/-- **The definition is the block.** Whatever the destination held before, the block of
the section gives the operand with its bits in the reverse order. -/
theorem block_eq {w : Nat} (a d : BitVec w) : block a d = a.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [block, getLsbD_foldl a d w (Nat.le_refl w), BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD]
  simp [hj]

/-- Bit `i` of the result is bit `msb - i` of the operand, as the block says. -/
theorem getLsbD_value (t : DataType) (x : BitVec t.width) {i : Nat} (hi : i < t.width) :
    (value t x).getLsbD i = x.getLsbD (t.width - 1 - i) := by
  rw [value, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [hi]

/-- **Reversing twice gives the operand back.** -/
theorem value_value (t : DataType) (x : BitVec t.width) : value t (value t x) = x :=
  BitVec.reverse_reverse_eq

/-- The block twice gives the operand back, whatever the destinations held. -/
theorem block_block {w : Nat} (a d d' : BitVec w) : block (block a d) d' = a := by
  rw [block_eq, block_eq, BitVec.reverse_reverse_eq]

def exec (f : Form) : Prog Eff Control := LogicShift.Unary.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  LogicShift.Unary.typed_of_decode h

/-- **What `brev` does.** If the source reads as `x` and the destination can be written, the
program has one behaviour: the destination is set to `x` with its bits in the reverse
order, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x) s)) :=
  LogicShift.Unary.behaves_exec value f ha hw

end Brev

end Instructions

end PTX
