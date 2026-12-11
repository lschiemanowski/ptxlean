module

public import PTXLean.Instructions.Common

/-!
# `szext` (9.7.1.22)

```
szext.mode.type  d, a, b;      .mode = { .clamp, .wrap };  .type = { .u32, .s32 }
```

"Sign-extends or zero-extends an N-bit value from operand a where N is specified in operand
b." "For the .s32 instruction type, the value in a is treated as an N-bit signed value and
the most significant bit of this N-bit value is replicated up to bit 31. For the .u32
instruction type, the value in a is treated as an N-bit unsigned number and is
zero-extended to 32 bits. Operand b is an unsigned 32-bit value. If the value of N is 0,
then the result of szext is 0. If the value of N is 32 or higher, then the result of szext
depends upon the value of the .mode qualifier": with `.clamp` "the result is the same as the
source operand a", with `.wrap` it "is computed using the wrapped value of N". The
semantics block:

```
b1        = b & 0x1f;
too_large = (b >= 32 && .mode == .clamp) ? true : false;
mask      = too_large ? 0 : (~0) << b1;
sign_pos  = (b1 - 1) & 0x1f;
if (b1 == 0 || too_large || .type != .s32) { sign_bit = false; }
else { sign_bit = (a >> sign_pos) & 1; }
d = (a & ~mask) | (sign_bit ? mask : 0);
```

"Introduced in PTX ISA version 7.6", "`szext` requires `sm_70` or higher".

| Form | | Checked |
|---|---|---|
| `szext.clamp.u32` | defined: the semantics block (`value`), with `d` a register or a component of a vector register, and `a` and `b` registers, components or integer constants | the device: random programs, and the probe: 13 values of `a` with every `b` from 0 to 70 and 16 edges of `b` above, registers and constants in each position; walking bits; negative numbers in `.s32` registers and as constants; constants with bits above the low 32; random pairs; registers of `.b32`, `.u32` and `.s32`; registers a floating-point instruction wrote; every component of `.v2` and `.v4` registers as `a` and `b`; guards; the destination as each source |
| `szext.clamp.s32` | defined: the same | the same |
| `szext.wrap.u32` | defined: the same | the same |
| `szext.wrap.s32` | defined: the same | the same |
| any of them, under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for the other integer instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1) | the probe: where the guard does not hold the second component of a `.v2` register gets the value of the first, twenty cases, every form; the first component keeps its value |
| `szext` without a mode, with two modes or one twice, without the type, with another type (`.u64`, `.u16`, `.s64`, `.s16`, `.b32`, `.f32`, `.pred`), two types or one twice, with another modifier (`.sat`, `.l`) | invalid: not the syntax; `ptxas` agrees ("Multiple clamp modifiers specified", "Unexpected instruction types specified for 'szext'", "Unknown modifier") | `ptxas` (`scripts/probes/instructions.sh`) |
| the type before the mode (`szext.u32.clamp`, `szext.s32.wrap`) | invalid: the syntax has the mode first; `ptxas` takes it (`STRICTER`) | `ptxas` |

**The definition is the semantics block** (`value`), on values of 32 bits: `b1` is
`b mod 32`, `too_large` is `b >= 32` with `.clamp`, `mask` all ones shifted left by `b1`
(0 where `too_large`), the sign bit is bit `(b1 - 1) & 0x1f` of `a` for `.s32` where `b1`
is not 0 and not `too_large`, and false otherwise; `d = (a & ~mask) | (sign_bit ? mask : 0)`.

**The sentences of the section, against the block.** None contradicts it.

* "If the value of N is 0, then the result of szext is 0": `value_zero`, in both modes and
  for both types.
* "If .mode is .clamp, then the result is the same as the source operand a" where N is 32
  or higher: `value_clamp`.
* "If .mode is .wrap, then the result is computed using the wrapped value of N": the result
  with `b` is the result with `b mod 32` (`value_wrap`). So with `.wrap` an N that is a
  multiple of 32 gives 0, as an N of 0 does: `szext.wrap.s32 d, a, 32` is 0.
* "For the .u32 instruction type, the value in a is treated as an N-bit unsigned number and
  is zero-extended to 32 bits": for N from 1 to 31, the result is the low N bits of `a`,
  zero-extended (`value_unsigned`; for N = 0 too).
* "For the .s32 instruction type, the value in a is treated as an N-bit signed value and the
  most significant bit of this N-bit value is replicated up to bit 31": for N from 1 to 31,
  the result is the low N bits of `a`, sign-extended (`value_signed`).

**How `b >= 32` is read.** As the 32 bits of the operand read as an unsigned number:
"Operand b is an unsigned 32-bit value", so a `.s32` register holding -1, or the constant
`-1`, is `0xffffffff`, which is 32 or higher. The operand is read with the type `.u32`. The
device agrees: of the cases of the probe, 1,172 give another result where `b` is read as a
signed number (a negative `b` with `.clamp` would not be too large), and the device gives the
unsigned one in each.

**Operands.** `d` and `a` are read and written with the instruction type, `b` with `.u32`
("an unsigned 32-bit value"): a register of `.b32`, `.u32` or `.s32`, or a component of a
vector register of one of these, which is what `Sem.canRead` and `Sem.canWrite` say of
`.u32` and `.s32` (5.2.1); `a` and `b` may also be an integer constant, of which the low 32
bits are read ("converted to the appropriate size", 4.5.1): `-1` is `0xffffffff`,
`4294967301` is 5, `WARP_SZ` is 32. A floating-point register or constant is refused, by the
rule of 5.2.1 and by `ptxas` ("Arguments mismatch for instruction 'szext'"). A constant is no
destination (6.3: the destination is a register; "Result register required for instruction
'szext'"). A special register is not a source: the spec says that special registers are
"accessed through mov or cvt instructions" (chapter 10), and `ptxas` agrees.

**Where this follows `ptxas`, which is narrower than the text of the spec**: the bit bucket
is not a destination.

**Where this follows the spec, and `ptxas` takes more** (each a probe of
`scripts/probes/instructions.sh` marked `STRICTER`; what `ptxas` makes of these forms was not
looked at): the type before the mode (`szext.u32.clamp`); the address of a variable with an
offset (`g+4`) as `a` or `b`, which the spec gives to `mov` (9.7.10.3); an `.f16x2` register
as `d` or `a`, which 5.2.1 does not give an integer type of 32 bits (`ptxas` refuses it as
`b`, and refuses `.f32`); and the name of a device function or of the kernel as `a` (not as
`b`), where the spec has a function name in `call` and in `mov` only (6.4.4).

**What the probe ran.** `scripts/probes/szext.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the semantics block as written in Python, not with
the model; its docstring lists the grid. It has 32,480 cases, 8,120 for each of the four
forms, and the device gives what the block says for every one but the twenty of D1. Every
component of `.v2` and `.v4` registers of `.b32`, `.u32` and `.s32` as `a` and as `b` is read
as the section says (no case like D20 of `bfe` or D26 of `bfi`). The gate runs the probe at
`-O0` only. With the optimizer on, run by hand on 2026-12-11 as
`scripts/gpu.sh python3 scripts/probes/szext.py -O3`, the device gave the same for all 32,480
cases. `scripts/probes/szext-vectors.py` writes what the device gives into
`Tests/Instructions/SzextVectors.lean` for the cases in which the instruction is executed and
whose form the model defines (30,368 rows of distinct sources, 7,592 for each form), and
there `value` is checked against every row. `Tests/Instructions/Szext.lean` has examples
chosen by hand, the example of the section among them (`szext.wrap.u32 rd, 0xffffffff, 0`
is 0). Random programs are those of `lake exe instrfuzz`, which has both modes and both
types, registers of `.u32`, `.s32` and `.b32` and components of the fuzzer's one vector
register, of type `.v4 .b32`, as `d`, `a` and `b`, constants as `a` (integers of up to 63
bits, negated at times) and `b` (near 0, 32 and beyond), a register `b` masked to below 64
one time in two, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `szext` under a guard, plain and negated, and a program that
contains such a `szext` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not hold
was compared.

**Versions and targets.** Every form names the feature `szext` (`feature`), which the feature
table has from PTX 7.6 on `sm_70` and higher (`Instructions/Features.lean`), with its type.
`scripts/probes/gating.py` has `szext.clamp.u32` under eighteen versions and nine targets.
The `ptxas` at hand has no target below `sm_75`: `sm_70` is from the text of the spec only.

The definition holds for a module assembled with `ptxas -O0`, which is what the model is of
(`docs/design.md`, 9.1); on the cases of the probe the optimizer changed nothing.
-/
@[expose] public section

namespace PTX

namespace Instructions

namespace Szext

/-- `szext.mode.t dst, a, b`; `clamp` is the mode `.clamp`, otherwise `.wrap`. -/
structure Form where
  clamp : Bool
  t     : DataType
  dst   : LAtom
  a     : LAtom
  b     : LAtom
deriving DecidableEq, Repr

def types : List DataType := [.u32, .s32]

/-- The operands of the form can be read and written: `a` and the destination with its
type, `b` as an unsigned number of 32 bits. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.t f.dst && Sem.canRead f.t f.a && Sem.canRead .u32 f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands.mapM atom? with
  | [mode, name], some [dst, a, b] =>
    if !(mode == "clamp" || mode == "wrap") then invalid "szext: the mode is .clamp or .wrap"
    else
      match DataType.ofName? name with
      | none   => invalid "szext: not a type"
      | some t =>
        if !types.contains t then invalid "szext: the type is .u32 or .s32"
        else if !(isRegister dst && isValue a && isValue b && Sem.canWrite t dst &&
            Sem.canRead t a && Sem.canRead .u32 b) then
          invalid "szext: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "szext: a guarded write to a component of a vector register"
        else .ok ⟨mode == "clamp", t, dst, a, b⟩
  | _, _ => invalid "szext: a mode, a type and three operands, each a register or a value, \
              are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 7.6", "requires `sm_70` or higher". -/
def feature : Feature := ⟨"szext"⟩

def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- **The result**, as the spec gives it: the low `b mod 32` bits of `a`, with the bits
above them filled with the top one of those for a signed type and with zeros otherwise;
with `.clamp` and `b` of 32 or more, `a` itself. -/
def value (clamp signed : Bool) (a b : BitVec 32) : BitVec 32 :=
  let b1 := b.toNat % 32
  let tooLarge := decide (32 ≤ b.toNat) && clamp
  let mask : BitVec 32 := if tooLarge then 0 else (~~~0 : BitVec 32) <<< b1
  let signBit := !(b1 == 0 || tooLarge || !signed) && a.getLsbD ((b1 + 31) % 32)
  (a &&& ~~~mask) ||| (if signBit then mask else 0)

/-- The result for the operands as the form reads them. -/
def valueOf (f : Form) (x : BitVec f.t.width) (y : BitVec DataType.u32.width) :
    BitVec f.t.width :=
  (value f.clamp f.t.elem.isSignedInt (x.setWidth 32) (y.setWidth 32)).setWidth _

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.t f.a
  let y ← Sem.read .u32 f.b
  Sem.write f.t f.dst (valueOf f x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `szext` does.** If the sources read as `x` and `y` and the destination can be
written, the program has one behaviour: the destination is set to `valueOf f x y`, nothing
else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    {y : BitVec DataType.u32.width} (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id .u32 f.b s y) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (valueOf f x y) s)) := by
  show Interp.Behaves d id ((Sem.read f.t f.a).bind fun x => (Sem.read .u32 f.b).bind fun y =>
    (Sem.write f.t f.dst (valueOf f x y)).bind fun _ => Prog.pure Control.next) s _
  rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- With no bits, the result is 0. -/
theorem value_zero (clamp signed : Bool) (a : BitVec 32) : value clamp signed a 0 = 0 := by
  simp [value]

/-- With `.clamp` and 32 bits or more, the result is the source. -/
theorem value_clamp (signed : Bool) (a b : BitVec 32) (h : 32 ≤ b.toNat) :
    value true signed a b = a := by
  simp only [value, h, decide_true, Bool.and_self, ↓reduceIte, Bool.true_or, Bool.or_true,
    Bool.not_true, Bool.false_and, Bool.false_eq_true]
  have e : (~~~(0 : BitVec 32)) = BitVec.allOnes 32 := by decide
  rw [e, BitVec.and_allOnes]
  exact BitVec.or_zero

/-- With `.wrap`, the result "is computed using the wrapped value of N": that with `b mod 32`. -/
theorem value_wrap (signed : Bool) (a b : BitVec 32) :
    value false signed a b = value false signed a (BitVec.ofNat 32 (b.toNat % 32)) := by
  have : (BitVec.ofNat 32 (b.toNat % 32)).toNat = b.toNat % 32 := by
    simp; omega
  simp only [value, this, Nat.mod_mod, Bool.and_false]

theorem not_zero_eq : (~~~(0 : BitVec 32)) = BitVec.allOnes 32 := by decide

theorem getLsbD_zero32 (j : Nat) : (0 : BitVec 32).getLsbD j = false := BitVec.getLsbD_zero

/-- The bits of `mask` where it is not 0: from bit `n` on. -/
theorem getLsbD_mask (n j : Nat) :
    (BitVec.allOnes 32 <<< n).getLsbD j = (decide (j < 32) && decide (n ≤ j)) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h1 : j < 32 <;> by_cases h2 : n ≤ j <;> simp [h1, h2] <;> omega

/-- "For the .u32 instruction type, the value in a is treated as an N-bit unsigned number and
is zero-extended to 32 bits": for N below 32, the low N bits of `a`, zero-extended. -/
theorem value_unsigned (clamp : Bool) (a b : BitVec 32) (h : b.toNat < 32) :
    value clamp false a b = (a.setWidth b.toNat).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hn : ¬ 32 ≤ b.toNat := by omega
  have hm : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt h
  simp only [value, hn, hm, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.or_true, Bool.not_true, Bool.false_and, not_zero_eq]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_mask, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases h2 : b.toNat ≤ j
  · have : ¬ j < b.toNat := by omega
    simp [h2, this]
  · have : j < b.toNat := by omega
    simp [h2, this]

/-- "For the .s32 instruction type, the value in a is treated as an N-bit signed value and the
most significant bit of this N-bit value is replicated up to bit 31": for N from 1 to 31, the
low N bits of `a`, sign-extended. -/
theorem value_signed (clamp : Bool) (a b : BitVec 32) (h0 : 0 < b.toNat) (h : b.toNat < 32) :
    value clamp true a b = (a.setWidth b.toNat).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hn : ¬ 32 ≤ b.toNat := by omega
  have hm : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt h
  have hs : (b.toNat + 31) % 32 = b.toNat - 1 := by omega
  have hz : (b.toNat == 0) = false := by simp; omega
  simp only [value, hn, hm, hs, hz, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, Bool.or_false, Bool.not_false, Bool.true_and, not_zero_eq]
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_setWidth, hj, h0,
    decide_true, Bool.true_and]
  by_cases h2 : j < b.toNat
  · have : ¬ b.toNat ≤ j := by omega
    cases a.getLsbD (b.toNat - 1) <;>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_mask, hj, h2,
        this, getLsbD_zero32, decide_true, decide_false, ↓reduceIte, Bool.true_and,
        Bool.not_false, Bool.and_true, Bool.or_false, Bool.false_eq_true]
  · have : b.toNat ≤ j := by omega
    cases a.getLsbD (b.toNat - 1) <;>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_mask, hj, h2,
        this, getLsbD_zero32, decide_true, ↓reduceIte, Bool.true_and,
        Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true]

end Szext

end Instructions

end PTX
