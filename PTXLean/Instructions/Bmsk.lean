module

public import PTXLean.Instructions.IntArith

/-!
# `bmsk` (9.7.1.23)

```
bmsk.mode.b32  d, a, b;      .mode = { .clamp, .wrap }
```

"Generates a 32-bit mask starting from the bit position specified in operand a, and of the
width specified in operand b. The generated bitmask is stored in the destination operand d.
The resulting bitmask is 0 in the following cases: When the value of a is 32 or higher and
.mode is .clamp. When either the specified value of b or the wrapped value of b (when .mode
is specified as .wrap) is 0." The semantics block:

```
a1    = a & 0x1f;
mask0 = (~0) << a1;
b1    = b & 0x1f;
sum   = a1 + b1;
mask1 = (~0) << sum;

sum-overflow          = sum >= 32 ? true : false;
bit-position-overflow = false;
bit-width-overflow    = false;

if (.mode == .clamp) {
    if (a >= 32) {
        bit-position-overflow = true;
        mask0 = 0;
    }
    if (b >= 32) {
        bit-width-overflow = true;
    }
}

if (sum-overflow || bit-position-overflow || bit-width-overflow) {
    mask1 = 0;
} else if (b1 == 0) {
    mask1 = ~0;
}
d = mask0 & ~mask1;
```

"The bitmask width specified by operand b is limited to range 0..32 in .clamp mode and to
range 0..31 in .wrap mode." "Introduced in PTX ISA version 7.6", "`bmsk` requires `sm_70`
or higher".

| Form | | Checked |
|---|---|---|
| `bmsk.clamp.b32` | defined: the semantics block, line by line (`block`), with `d` a register or a component of a vector register, and `a` and `b` registers, components or integer constants | the device: random programs, and the probe: every pair `(a, b)` in 0..40 with registers and constants in each position, every pair of 26 edge values of 32 bits, negative numbers in `.s32` registers and as constants, constants with bits above the low 32, random pairs, registers of `.b32`, `.u32` and `.s32`, registers a floating-point instruction wrote, every component of `.v2` and `.v4` registers as `a` and `b`, guards, the destination as each source |
| `bmsk.wrap.b32` | defined: the same | the same |
| either, under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for the other integer and logic instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1) | the probe: where the guard does not hold the second component of a `.v2` register gets the value of the first, ten cases, both modes; the first component keeps its value |
| `bmsk` without a mode, with two modes or one twice, without the type, with another type (`.u32`, `.s32`, `.b64`, `.b16`, `.f32`, `.pred`) or the type twice, with another modifier (`.sat`, `.l`) | invalid: not the syntax; `ptxas` agrees ("Clamp modifier required for instruction 'bmsk'", "Multiple clamp modifiers specified", "Unexpected instruction types specified for 'bmsk'") | `ptxas` (`scripts/probes/instructions.sh`) |
| the type before the mode (`bmsk.b32.clamp`, `bmsk.b32.wrap`) | invalid: the syntax has the mode first; `ptxas` takes it (`STRICTER`) | `ptxas` |

**The definition is the semantics block** (`block`), on values of 32 bits, step by step:
`a1` and `b1` are the low five bits of `a` and `b`, `mask0` all ones shifted left by `a1`,
`mask1` all ones shifted left by `a1 + b1` (0 where that is 32 or more; the block sets
`mask1` to 0 then in any case, so what C makes of such a shift does not matter), the three
flags, and `d = mask0 & ~mask1`.

**The closed form** (`closed`, `block_eq_closed`): the mask has the bits from `a & 0x1f`
on, as many as `width` says, those of them below bit 32. With `.clamp` the width is none
where `a` is 32 or more, and else `b` up to 32; with `.wrap` it is `b & 0x1f`. The examples
of the device (`Tests/Instructions/BmskVectors.lean`) evaluate `closed`.

**The sentences of the section, against the block.** None contradicts it.

* "Generates a 32-bit mask starting from the bit position specified in operand a, and of
  the width specified in operand b": the block agrees where `a` and `b` are within the
  word, `a + b ≤ 32`. Where `a1 + b1` is 32 or more (sum-overflow), in either mode, the
  block cuts the mask at bit 31, which "a 32-bit mask" allows: `bmsk.clamp.b32 d, 28, 8`
  is `0xf0000000`. With `.wrap` a position of 32 or more is `a & 0x1f`: `bmsk.wrap.b32 d,
  33, 2` is `0x6`; the text says nothing of such a position with `.wrap`.
* "The resulting bitmask is 0 [...] When the value of a is 32 or higher and .mode is
  .clamp": so does the block (`block_clamp_of_le`), whatever `b` is.
* "When either the specified value of b or the wrapped value of b (when .mode is specified
  as .wrap) is 0": so does the block, `b` = 0 in either mode and with any `a`
  (`block_of_zero`), and with `.wrap` a `b` whose low five bits are 0 (`block_wrap_of_mod`).
  With `.clamp` a `b` of 32, 64 or any multiple of 32 has `b1 = 0`, but it is not wrapped
  there and is not 0: the block sets bit-width-overflow, and the mask runs from `a` to bit
  31 (`bmsk.clamp.b32 d, 4, 32` is `0xfffffff0`). The text agrees, as it names the wrapped
  value with `.wrap` only.
* These are the only cases with a mask of 0 (`block_eq_zero`): the list of the
  description is complete.
* "The bitmask width specified by operand b is limited to range 0..32 in .clamp mode and to
  range 0..31 in .wrap mode": with `.clamp` a `b` of 32 or more acts as 32 (bit-width-
  overflow, then the mask is cut at bit 31), and with `.wrap` `b` is `b & 0x1f`
  (`width_le`).

**How `a >= 32` and `b >= 32` are read.** As the bits of the operand read as an unsigned
number: a `.s32` register holding -1 has the bits `0xffffffff`, which is 32 or higher; so
has the constant `-1`. The instruction type is `.b32`, a bit-size type, whose values have
no sign (5.2.1); a `.s32` register is a source of it by the rule of 5.2.1 and gives its 32
bits; the block treats the same `a` as bits (`a & 0x1f`) in the line before it compares
it, and a number of bits without a sign is unsigned, as the amount of `shf`, which its
section calls "the unsigned 32-bit value" and limits with `.clamp` the same way (9.7.9.7).
The section of `bmsk` does not say it in words. The device agrees: of the cases
of the probe, 1,172 give another mask where `a` and `b` are read as signed numbers (a
negative `a` with `.clamp` would not be 32 or higher; a negative `b` would not set
bit-width-overflow), and the device gives the unsigned one in each.

**Operands.** `d` is a register or a component of a vector register; `a` and `b` are that
or an integer constant, of which the low 32 bits are read ("converted to the appropriate
size", 4.5.1): `-1` is `0xffffffff`, `4294967301` is 5, `WARP_SZ` is 32. A register is of
`.b32`, `.u32` or `.s32`, or a component of a vector register of one of these, which is what
`opType` (`.u32`) can read and write; its bits are those of `.b32`.

**Where this follows `ptxas`, which is narrower than the text of the section**: by 5.2.1 a
`.b32` operand could be a floating-point register of 32 bits (`.f32`, `.f16x2`), and `a`
and `b` a floating-point constant of the size (`0f3F800000`); `ptxas` refuses such a
register as `d`, `a` or `b`, also a component of a `.f32` vector register as `a`, and such
a constant as `a` or `b` ("Arguments mismatch for instruction 'bmsk'"), and so does the
decoder. A constant is no destination by the spec itself (6.3: the destination is a
register), whatever kind it is; `ptxas` was asked with an integer one ("Result register
required for instruction 'bmsk'"). The bit bucket is not a destination ("Result discard
mode is not allowed for instruction 'bmsk'"), and a special register is not a source
("Special register argument not allowed for instruction 'bmsk'"; the spec says itself that
special registers are "accessed through mov or cvt instructions", chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the type before the mode
(`bmsk.b32.clamp`), and the address of a variable with an offset (`g+4`) as `a` or `b`,
which the spec gives to `mov` (9.7.10.3). Each is a probe of `scripts/probes/instructions.sh`
marked `STRICTER`; what `ptxas` makes of these forms was not looked at.

**What the probe ran.** `scripts/probes/bmsk.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the semantics block as written in Python, not with
the model; its docstring lists the grid. It has 20,946 cases, 10,476 of `.clamp` and
10,470 of `.wrap`, and the device gives what the block says for every one but the ten of
D1. Every component of `.v2` and `.v4` registers of `.b32`, `.u32` and `.s32` as `a` and as
`b` is read as the section says (no case like D20 of `bfe` or D26 of `bfi`). The gate runs
the probe at `-O0` only. With the optimizer on, run by hand on 2026-12-10 as
`scripts/gpu.sh python3 scripts/probes/bmsk.py -O3`, the device gave the same for all
20,946 cases (20,948 lines `ok`, the cases and the two count lines).
`scripts/probes/bmsk-vectors.py` writes what the device gives into
`Tests/Instructions/BmskVectors.lean` for the cases in which the instruction is executed
and whose form the model defines (19,836 rows of distinct sources, 9,921 of `.clamp` and
9,915 of `.wrap`), and there the model's result (`closed`, which is `block`) is checked
against every row. `Tests/Instructions/Bmsk.lean` has examples chosen by hand, the example
of the section among them (`bmsk.wrap.b32 rd, 1, 2` is `0x00000006`, also a case of the
probe). Random programs are those of `lake exe instrfuzz`, which has both modes, registers
of `.u32`, `.s32` and `.b32` and components of the fuzzer's one vector register, of type
`.v4 .b32`, as `d`, `a` and `b`; components of `.u32` and `.s32` vector registers are in the
probe only,
constants as `a` and `b` (edges of the mask, and integers of up to 63 bits, negated at times), a
register source masked to below 64 one time in two, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `bmsk` under a guard, plain and negated, and a program that
contains such a `bmsk` ends in the same state in the model and on the device. A program does
not record whether a guard held, so this does not show that a guard that does not hold was
compared.

**Versions and targets.** Every form names the feature `bmsk` (`feature`), which the
feature table has from PTX 7.6 on `sm_70` and higher (`Instructions/Features.lean`), with
its type. `ptxas` refuses `bmsk` with PTX 7.5 ("Feature 'bmsk' requires PTX ISA .version
7.6 or later") and takes it with 7.6 on `sm_75`; `scripts/probes/gating.py` has both modes
under eighteen versions and nine targets. The `ptxas` at hand has no target below `sm_75`:
`sm_70` is from the text of the spec only.

The definition holds for a module assembled with `ptxas -O0`, which is what the model is of
(`docs/design.md`, 9.1); on the cases of the probe the optimizer changed nothing.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Bmsk

/-- `.mode = { .clamp, .wrap }`. -/
inductive Mode where
  | clamp
  | wrap
deriving DecidableEq, Repr

/-- The mode a modifier names. -/
def Mode.ofName? : String → Option Mode
  | "clamp" => some .clamp
  | "wrap"  => some .wrap
  | _       => none

/-- `bmsk.mode.b32 d, a, b` -/
structure Form where
  mode : Mode
  dst  : LAtom
  a    : LAtom
  b    : LAtom
deriving DecidableEq, Repr

/-- The type the operands are checked, read and written with. The instruction type is
`.b32`, and `a >= 32` and `b >= 32` of the semantics block compare its bits as an unsigned
number; `ptxas` takes as operands the registers of `.b32`, `.u32` and `.s32` (and
components of vector registers of those types) and integer constants, and refuses
floating-point registers and constants. `.u32` is the type whose operands are those, and
whose reading is unsigned; its bits are those of `.b32`. -/
def opType : DataType := .u32

/-- The operands of the form can be read and written. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite opType f.dst && Sem.canRead opType f.a && Sem.canRead opType f.b

/-- Which form an instruction is: the mode and the type `.b32`, in this order, and three
operands. The operands are checked before the guard, so that a form that is not PTX is
invalid under a guard too. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands.mapM atom? with
  | [mode, ty], some [dst, a, b] =>
    match Mode.ofName? mode with
    | none => invalid "bmsk: the mode is .clamp or .wrap, before the type"
    | some m =>
      if ty != "b32" then invalid "bmsk: the type is .b32"
      else (IntArith.operands "bmsk" opType opType i.guarded dst [a, b]).bind fun _ =>
        .ok ⟨m, dst, a, b⟩
  | _, _ => invalid "bmsk: a mode, the type .b32 and three operands are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `bmsk`: "Introduced in PTX ISA version 7.6", "`bmsk` requires `sm_70` or
higher". -/
def feature : Feature := ⟨"bmsk"⟩

/-- What the form needs to be available: its type, and `bmsk`. -/
def features (_ : Form) : List Feature := DataType.b32.feature?.toList ++ [feature]

/-- **The semantics block**, line by line, on values of 32 bits. `a >= 32` and `b >= 32`
read the bits of `a` and `b` as an unsigned number. `(~0) << sum` with `sum` of 32 or more
is 0 here; the block sets `mask1` to 0 then in any case. -/
def block (m : Mode) (a b : BitVec 32) : BitVec 32 := Id.run do
  let a1 := a &&& 0x1f
  let mut mask0 : BitVec 32 := ~~~(0 : BitVec 32) <<< a1
  let b1 := b &&& 0x1f
  let sum := a1 + b1
  let mut mask1 : BitVec 32 := ~~~(0 : BitVec 32) <<< sum
  let sumOverflow := decide (32 ≤ sum.toNat)
  let mut positionOverflow := false
  let mut widthOverflow := false
  if m = .clamp then
    if 32 ≤ a.toNat then
      positionOverflow := true
      mask0 := 0
    if 32 ≤ b.toNat then
      widthOverflow := true
  if sumOverflow || positionOverflow || widthOverflow then
    mask1 := 0
  else if b1 = 0 then
    mask1 := ~~~0
  return mask0 &&& ~~~mask1

/-- The bits from `p` to `p + n - 1`, those of them below 32. -/
def ones (p n : Nat) : BitVec 32 := BitVec.ofNat 32 ((2 ^ n - 1) <<< p)

/-- Where the mask starts: `a & 0x1f`. -/
def start (a : BitVec 32) : Nat := a.toNat % 32

/-- How many bits the mask has from its start on, before it is cut at bit 31: with
`.clamp` none if `a` is 32 or more, else `b` up to 32; with `.wrap` `b & 0x1f`. -/
def width : Mode → BitVec 32 → BitVec 32 → Nat
  | .clamp, a, b => if 32 ≤ a.toNat then 0 else min b.toNat 32
  | .wrap,  _, b => b.toNat % 32

/-- **The closed form**: the bits from `start a` on, `width m a b` of them, cut at bit 31. -/
def closed (m : Mode) (a b : BitVec 32) : BitVec 32 := ones (start a) (width m a b)

theorem getLsbD_ones (p n j : Nat) :
    (ones p n).getLsbD j = (decide (j < 32) && decide (p ≤ j) && decide (j < p + n)) := by
  simp only [ones, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h1 : j < 32 <;> by_cases h2 : p ≤ j <;> by_cases h3 : j < p + n <;>
    simp [h1, h2, h3] <;> omega

theorem getElem_ones (p n j : Nat) (h : j < 32) :
    (ones p n)[j] = (decide (p ≤ j) && decide (j < p + n)) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_ones]; simp [h]

theorem toNat_and_1f (x : BitVec 32) : (x &&& 0x1f).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

/-- **The semantics block and the closed form give the same.** -/
theorem block_eq_closed (m : Mode) (a b : BitVec 32) : block m a b = closed m a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ea : a &&& 0x1f = BitVec.ofNat 32 (a.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_and_1f, BitVec.toNat_ofNat]; omega
  have eb : b &&& 0x1f = BitVec.ofNat 32 (b.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_and_1f, BitVec.toNat_ofNat]; omega
  have hb0 : (BitVec.ofNat 32 (b.toNat % 32) = 0#32) = (b.toNat % 32 = 0) := by
    apply propext; rw [BitVec.toNat_eq]; simp; omega
  have hones : ∀ i (h : i < 32), (4294967295#32)[i] = true := by
    intro i h
    have := (by decide : ∀ k : Fin 32, (4294967295#32).getLsbD k.val = true) ⟨i, h⟩
    rwa [BitVec.getLsbD_eq_getElem h] at this
  have m1 : a.toNat % 32 % 4294967296 = a.toNat % 32 := by omega
  have m2 : (a.toNat % 32 + b.toNat % 32) % 4294967296 = a.toNat % 32 + b.toNat % 32 := by omega
  have hjx : j < a.toNat % 32 + 32 := by omega
  have ha32 : ¬32 ≤ a.toNat % 32 := by omega
  simp only [block, ea, eb]
  cases m <;>
  by_cases hA : 32 ≤ a.toNat <;> by_cases hB : 32 ≤ b.toNat <;>
  by_cases hS : 32 ≤ a.toNat % 32 + b.toNat % 32 <;> by_cases hZ : b.toNat % 32 = 0 <;>
  simp [closed, width, start, getElem_ones, hb0,
    hj, hA, hB, hS, hZ, hones, m1, m2, hjx, ha32, Id.run_pure] <;>
  first
    | omega
    | (by_cases h1 : a.toNat % 32 ≤ j <;> by_cases h2 : j < a.toNat % 32 <;>
        by_cases h3 : j < a.toNat % 32 + b.toNat % 32 <;>
        by_cases h4 : j < a.toNat % 32 + min b.toNat 32 <;> simp [h1, h2, h3, h4] <;> omega)

/-! The sentences of the description and the note, against the block. -/

/-- "The resulting bitmask is 0 [...] When the value of a is 32 or higher and .mode is
.clamp." -/
theorem block_clamp_of_le (a b : BitVec 32) (h : 32 ≤ a.toNat) : block .clamp a b = 0 := by
  rw [block_eq_closed]
  simp [closed, width, h, ones]

/-- "[...] When either the specified value of b or the wrapped value of b (when .mode is
specified as .wrap) is 0": `b` is 0, in either mode. -/
theorem block_of_zero (m : Mode) (a : BitVec 32) : block m a 0 = 0 := by
  rw [block_eq_closed]
  cases m <;> simp [closed, width, ones]

/-- The wrapped value of `b`, `b & 0x1f`, is 0, with `.wrap`. -/
theorem block_wrap_of_mod (a b : BitVec 32) (h : b.toNat % 32 = 0) : block .wrap a b = 0 := by
  rw [block_eq_closed]
  simp [closed, width, h, ones]

/-- The mask is 0 in those cases only: where it is 0, `a` is 32 or more with `.clamp`, or `b`
is 0, or with `.wrap` its low five bits are. -/
theorem block_eq_zero (m : Mode) (a b : BitVec 32) (h : block m a b = 0) :
    (m = .clamp ∧ 32 ≤ a.toNat) ∨ b = 0 ∨ (m = .wrap ∧ b.toNat % 32 = 0) := by
  rw [block_eq_closed] at h
  have hb : b.toNat = 0 → b = 0 := fun e => BitVec.eq_of_toNat_eq (by simp [e])
  have key : width m a b = 0 := by
    have h' := congrArg (fun x => x.getLsbD (start a)) h
    simp only [closed, getLsbD_ones, start] at h'
    have : a.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
    simp [this] at h'
    omega
  cases m <;> simp only [width] at key
  · by_cases hA : 32 ≤ a.toNat
    · exact .inl ⟨rfl, hA⟩
    · simp [hA] at key; exact .inr (.inl (hb (by omega)))
  · exact .inr (.inr ⟨rfl, key⟩)

/-- "The bitmask width specified by operand b is limited to range 0..32 in .clamp mode and
to range 0..31 in .wrap mode." -/
theorem width_le (m : Mode) (a b : BitVec 32) :
    width m a b ≤ (match m with | .clamp => 32 | .wrap => 31) := by
  cases m <;> simp only [width]
  · split <;> omega
  · omega

/-- The mask for the operands as the form reads them: `block`, at the type of the operands. -/
def value (m : Mode) (x y : BitVec opType.width) : BitVec opType.width := block m x y

/-- The program: `a` and `b` are read, and the mask is written to the destination. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read opType f.a
  let y ← Sem.read opType f.b
  Sem.write opType f.dst (value f.mode x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `bmsk` does.** If `a` reads as `x` and `b` as `y`, and the destination can be
written, the program has one behaviour: the destination is set to the mask of the
semantics block, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {dc : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec opType.width}
    (ha : Interp.Reads dc id opType f.a s x) (hb : Interp.Reads dc id opType f.b s y)
    (hw : Interp.Writes dc id opType f.dst s) :
    Interp.Behaves dc id (exec f) s
      (.ok (.next, Interp.setDest id opType f.dst (value f.mode x y) s)) := by
  show Interp.Behaves dc id ((Sem.read opType f.a).bind fun x => (Sem.read opType f.b).bind
    fun y => (Sem.write opType f.dst (value f.mode x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

end Bmsk

end Instructions

end PTX
