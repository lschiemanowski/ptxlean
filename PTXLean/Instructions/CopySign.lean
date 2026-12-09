module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.LogicShift
public import PTXLean.Instructions.MinMaxFloat

/-!
# `copysign` (9.7.3.2)

```
copysign.type  d, a, b;

.type = { .f32, .f64 };
```

"Copy sign bit of a into value of b, and return the result as d."

| Form | | How it was checked |
|---|---|---|
| `copysign.f32`, `copysign.f64` | defined: the sign bit of `a` and every other bit of `b` (`bits`), for every operand, NaNs among them; the oracle is never asked | against an RTX 5090, `ptxas -O0`: `scripts/probes/copysign.py`, 1,351 cases of `.f32` and 1,265 of `.f64`, among them every pair of 29 operands of each type as `a` and `b` (zeros, subnormal and normal numbers, the largest numbers, infinities, 13 quiet and signalling NaNs of either sign with payloads) and 64 pairs of random bits; the results of the 2,346 pairs of sources the model defines are recorded in `Tests/Instructions/CopySignVectors.lean` and checked there by the kernel, bit for bit; in random programs (`lake exe instrfuzz`) |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants `0f`, `0d` (`.f32`), `0d` (`.f64`) and decimal | defined | the probe, for each form: each kind of source as `a` and as `b`, both sources constants, registers a `mov` of a constant wrote, the same register as both sources; random programs: registers, components (`.f32`) and `0f`/`0d` constants. A decimal constant is in the probe alone: the fuzzer writes floating-point constants as `0f` and `0d` |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2` (both types), `.z` and `.w` of a `.v4 .f32`, with NaN sources too; random programs (`.f32`) |
| a guard, with a register as destination; the destination that is `a` or `b` | defined (the guard is the core's) | the probe, a guard that holds and one that does not, the destination `a` and `b` under each and without; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it for both forms, each component starting with a value of its own |
| a modifier (`.ftz`, a rounding modifier, `.sat`, `.approx`, `.abs`, `.pred`); no type, two types, a type twice; another type (`.f16`, `.bf16`, `.f16x2`, `.f32x2`, `.b32`, `.s32`) | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`) |
| the name of a device function or of the kernel as a source; a single-precision constant (`0f`) for `.f64`, as `a` or as `b` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not (`units/9.7.3.2.marks`). The device reads such a constant in `copysign.f64` as its 32 bits extended with zeros (the probe, `STRICT_CASES`) |
| a special register, a predicate, an integer constant, a variable, an address as a source; a whole vector register | invalid | the spec does not have them as operands of the section; `ptxas` rejects each |
| the bit bucket as destination | invalid | the spec: "For some instructions the destination operand is optional. A bit bucket operand denoted with an underscore (_) may be used in place of a destination register" (9.2), and the syntax of 9.7.3.2 has `d` as a destination that is not optional; `ptxas` agrees ("Result discard mode is not allowed for instruction 'copysign'") |

**Which source gives the sign.** "Copy sign bit of a into value of b": the sign from `a`,
the first source, and the rest from `b`, the second, the reverse of the C function
`copysign(x, y)`, which takes the sign from its second argument. The device does what the
text says: `copysign.f32 d, a, b` with `-1` in `a` and `2` in `b` gives `-2`, and with `2` in
`a` and `-1` in `b` gives `1` (and so for `.f64`); of the
905 pairs of registers of each type in the probe (every pair of its 29 operands and 64 pairs
of random bits), 876 of each type give another result read the other way round (the 29 pairs
of an operand with itself cannot), and every one agrees with the text. Seen once by
hand, and not checked by the gate: in the disassembly of a small module assembled with
`ptxas -O0 -arch=sm_120` (`cuobjdump -sass`), `copysign.f32` is one logical operation,
`LOP3.LUT d, b, 0x80000000, a, 0xb8`, which is `(a & 0x80000000) | (b & 0x7fffffff)`.

**The value.** The section speaks of bits: a sign bit, and the value of `b`. It has no rule
for a NaN, no `.ftz` and no table of special operands. So the result is a function of the
bits of the sources, `bits`: the sign bit of `a`, also of a NaN `a`, and every other bit of
`b`, also of a NaN `b`, quiet or signalling, with its payload; a subnormal `b` stays as it is.
Nothing is rounded and the oracle is not asked (`behaves_exec`). The laws, proved for every
width: bit `i` of the result is that of `a` for the sign bit and that of `b` for every other
(`getLsbD_bits`, `msb_bits`, `getLsbD_bits_of_lt`); `copysign` with `a = b` is the identity
(`bits_self`); the result does not depend on the other bits of `a` (`bits_congr_left`) or on
the sign of `b` (`bits_congr_right`, `bits_xor_signBit`, `bits_bits`). As a value, for a
format whose encodings have the width of the type, the result stands for the value of `b`
with the sign of `a` (`decode_bits`, `decode_f32`, `decode_f64`, with `MinMaxFloat.withSign`):
a statement about the error of a kernel can use that `copysign` has none.

The group's sentences on NaNs (9.7.3: "Single-precision instructions return an unspecified
NaN"; "NaN payloads are supported for double-precision instructions") are about the results of
arithmetic; the section names the bits it copies, and the device copies them: every NaN case of
the probe in which the instruction is executed, 551 of `.f32` and 517 of `.f64` with a NaN `a`,
557 and 525 with a NaN `b`, gives exactly these bits, also at `-O3` and with constants, which the assembler evaluates itself.

**What the random programs show.** The generator (`genCopySign` in `Harness/InstrFuzz.lean`)
has both forms with registers of the type and of the bit-size type, components of the vector
register (`.f32`), the same register as both sources, the destination as `a`, constants and
guards. The harness answers nothing: the model asks the oracle nothing, and no result is
replaced after the instruction, so a NaN it writes is compared too. The random programs show
that the registers and the memory agree at the end of the program; a value overwritten in
between is not compared.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `copysign` under a guard, plain and negated, and a program
that contains such a `copysign` ends in the same state in the model and on the device; a
program does not record whether a guard held.

**The operands.** The destination and the sources are registers of the type or of the
bit-size type of its size (5.2.1), or components of a vector register of such a type; a
source can also be a constant. A double-precision constant (`0d`, or a decimal number) is
"converted to the appropriate floating-point size" (4.5.2), to the nearest single for
`.f32`, a NaN made quiet with the upper bits of its payload; the device gives that (the
probe: `0dbfb999999999999a`, `0d3690000000000000`, `0dfff8000000000123` among others, as `a`
and as `b`). The form is the two-source form of the logic group (`LogicShift.Binary`, with its
decoder and its program), whose rules for operands `ptxas` has for `copysign` too.

**Versions and targets.** "Introduced in PTX ISA version 2.0"; "Requires `sm_20` or higher":
each form names the feature `copysign`, which the feature table has as the section says
(`since 2 0 (.atLeast 20)`), and its type. The probe asks `ptxas` both forms under eight pairs
of version and target, from PTX 6.3 with `sm_75` (the oldest target it takes) to PTX 9.2 with
`sm_120a`, and it takes them under each, as the model does (`Tests/Instructions/CopySign.lean`);
a version below 6.3 or a target below `sm_75` is from the spec only.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the cases
of the probe the device gives the same with `-O3` (`copysign.py -O3`, by hand on 2026-12-09),
NaNs and constants included.

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/CopySign.lean`) and by the sweep (`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace CopySign

/-- `copysign.t dst, a, b`: two sources and a destination of the type of the instruction. -/
abbrev Form := LogicShift.Binary

/-- The types of `copysign`: `.type = { .f32, .f64 }`. -/
def types : List DataType := [.f32, .f64]

/-- Every `copysign` is this file's: chapter 9.7 has no other. -/
def claims (i : LInstr) : Bool := i.opcode == "copysign"

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := LogicShift.Binary.typed f

/-- One modifier, the type, which is `.f32` or `.f64`; a destination that is a register of
the size of the type, and two sources that are such registers or constants with a value of
the type; under a guard a component of a vector register is not a destination that is
defined (D1). -/
def decode (i : LInstr) : Except DecodeError Form := LogicShift.Binary.decode "copysign" types i

/-- The feature of `copysign`: "Introduced in PTX ISA version 2.0", "Requires `sm_20` or
higher" (`Instructions/Features.lean`). -/
def feature : Feature := ⟨"copysign"⟩

/-- What the form needs to be available: its type, and `copysign`. -/
def features (f : Form) : List Feature := f.t.feature?.toList ++ [feature]

/-- The sign bit of an encoding of width `w`: the highest bit. -/
def signBit (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w - 1))

/-- The section on the bits of the sources: the sign bit of `a`, and every other bit of `b`. -/
def bits {w : Nat} (a b : BitVec w) : BitVec w := (a &&& signBit w) ||| (b &&& ~~~signBit w)

/-- The result for the bits of `a` and `b`, read with the type of the instruction. -/
def value (t : DataType) (a b : BitVec t.width) : BitVec t.width := bits a b

def exec (f : Form) : Prog Eff Control := LogicShift.Binary.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  LogicShift.Binary.typed_of_decode h

/-! ## The laws of the bits -/

section Bits

variable {w : Nat}

theorem getLsbD_signBit (i : Nat) :
    (signBit w).getLsbD i = (decide (i < w) && decide (i = w - 1)) := by
  unfold signBit
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : i = w - 1
  · subst h; simp
  · have h' : ¬ w - 1 = i := fun e => h e.symm
    simp [h, h']

/-- **Bit `i` of the result** is bit `i` of `a` for the sign bit, the highest, and bit `i`
of `b` for every other. -/
theorem getLsbD_bits (a b : BitVec w) (i : Nat) :
    (bits a b).getLsbD i = if i = w - 1 then a.getLsbD i else b.getLsbD i := by
  unfold bits
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_signBit]
  by_cases hi : i < w
  · split
    · next he => simp only [decide_eq_true hi, decide_eq_true he, Bool.and_true,
        Bool.not_true, Bool.and_false, Bool.or_false]
    · next he => simp only [decide_eq_true hi, decide_eq_false he, Bool.and_true,
        Bool.not_false, Bool.and_false, Bool.false_or]
  · have ha : a.getLsbD i = false := BitVec.getLsbD_of_ge a i (by omega)
    have hb : b.getLsbD i = false := BitVec.getLsbD_of_ge b i (by omega)
    split <;> simp [ha, hb]

/-- The sign bit of the result is that of `a`. -/
theorem msb_bits (a b : BitVec w) : (bits a b).msb = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, getLsbD_bits]
  simp

/-- Every other bit of the result is that of `b`. -/
theorem getLsbD_bits_of_lt (a b : BitVec w) {i : Nat} (hi : i < w - 1) :
    (bits a b).getLsbD i = b.getLsbD i := by
  rw [getLsbD_bits]
  split
  · omega
  · rfl

/-- **`copysign` with `a = b` is the identity.** -/
theorem bits_self (a : BitVec w) : bits a a = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bits]
  split <;> rfl

/-- **The result does not depend on the other bits of `a`**: two first sources with the same
sign bit give the same result. -/
theorem bits_congr_left {a a' : BitVec w} (b : BitVec w) (h : a.msb = a'.msb) :
    bits a b = bits a' b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bits, getLsbD_bits]
  split
  · next he =>
    subst he
    rw [← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last, h]
  · rfl

/-- **The result does not depend on the sign of `b`**: two second sources that agree but for
the sign bit give the same result. -/
theorem bits_congr_right (a : BitVec w) {b b' : BitVec w}
    (h : ∀ i, i < w - 1 → b.getLsbD i = b'.getLsbD i) : bits a b = bits a b' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bits, getLsbD_bits]
  split
  · rfl
  · exact h i (by omega)

/-- In particular, changing the sign bit of `b` changes nothing. -/
theorem bits_xor_signBit (a b : BitVec w) : bits a (b ^^^ signBit w) = bits a b := by
  refine bits_congr_right a fun i hi => ?_
  rw [BitVec.getLsbD_xor, getLsbD_signBit, decide_eq_false (show ¬ i = w - 1 by omega),
    Bool.and_false, Bool.xor_false]

/-- The sign of `b` is the sign of `b` again: `copysign(b, b)` with the sign of `b` is `b`,
and a second `copysign` replaces the sign the first gave. -/
theorem bits_bits (a c b : BitVec w) : bits a (bits c b) = bits a b :=
  bits_congr_right a fun _ hi => getLsbD_bits_of_lt c b hi

end Bits

/-! ## The value of the result

For a binary format of IEEE 754 of the type's width, the bits of the result stand for the
value of `b` with the sign of `a`: `MinMaxFloat.withSign`, which leaves a NaN a NaN, and
gives a zero, an infinity and a number the sign named. -/

section Value

theorem pow2_nonneg (e : Int) : 0 ≤ pow2 e := by
  unfold pow2
  split
  · exact Rat.natCast_nonneg
  · rw [Rat.mkRat_eq_div, Rat.div_def]
    refine Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr ?_))
    exact Rat.natCast_pos.mpr (Nat.two_pow_pos _)

theorem fieldValue_nonneg (fmt : FloatFormat) (E M : Nat) : 0 ≤ fmt.fieldValue E M := by
  unfold FloatFormat.fieldValue
  exact Rat.mul_nonneg Rat.natCast_nonneg (pow2_nonneg _)

/-- The value of the fields with another sign is the value with that sign. -/
theorem withSign_decodeFields (fmt : FloatFormat) (neg neg' : Bool) (E M : Nat) :
    MinMaxFloat.withSign neg' (fmt.decodeFields neg E M) = fmt.decodeFields neg' E M := by
  have h0 := fieldValue_nonneg fmt E M
  unfold FloatFormat.decodeFields
  simp only
  split <;> (try split) <;> (try split) <;>
    cases neg <;> cases neg' <;> simp_all [MinMaxFloat.withSign, Rat.abs_neg, Rat.abs_of_nonneg h0]

/-- The low `k` bits of the result are those of `b`, for `k` below the width. -/
theorem toNat_bits_mod {w : Nat} (a b : BitVec w) {k : Nat} (hk : k ≤ w - 1) :
    (bits a b).toNat % 2 ^ k = b.toNat % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, BitVec.testBit_toNat,
    BitVec.testBit_toNat]
  by_cases hi : i < k
  · rw [getLsbD_bits_of_lt a b (by omega)]
  · simp [hi]

/-- **What the result stands for.** For a format whose encodings have the width of the
type: the value of `b` with the sign of `a`. -/
theorem decode_bits {w : Nat} (fmt : FloatFormat)
    (hw : w = fmt.expBits + fmt.manBits + 1) (a b : BitVec w) :
    fmt.decode (bits a b) = MinMaxFloat.withSign (fmt.signField a.toNat) (fmt.decode b) := by
  show fmt.decodeNat _ = MinMaxFloat.withSign _ (fmt.decodeNat _)
  unfold FloatFormat.decodeNat
  rw [withSign_decodeFields]
  have hlow := toNat_bits_mod a b (k := fmt.expBits + fmt.manBits) (by omega)
  have hs : fmt.signField (bits a b).toNat = fmt.signField a.toNat := by
    unfold FloatFormat.signField
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, getLsbD_bits]
    split
    · rfl
    · omega
  have he : fmt.expField (bits a b).toNat = fmt.expField b.toNat := by
    unfold FloatFormat.expField
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
      Nat.add_comm fmt.manBits, hlow]
  have hm : fmt.manField (bits a b).toNat = fmt.manField b.toNat := by
    unfold FloatFormat.manField
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_left fmt.manBits fmt.expBits)),
      hlow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_left fmt.manBits fmt.expBits))]
  rw [hs, he, hm]

/-- Single precision is such a format. -/
theorem decode_f32 (a b : BitVec 32) :
    FloatFormat.binary32.decode (bits a b) =
      MinMaxFloat.withSign (FloatFormat.binary32.signField a.toNat) (FloatFormat.binary32.decode b) :=
  decode_bits (w := 32) FloatFormat.binary32 rfl a b

/-- So is double precision. -/
theorem decode_f64 (a b : BitVec 64) :
    FloatFormat.binary64.decode (bits a b) =
      MinMaxFloat.withSign (FloatFormat.binary64.signField a.toNat) (FloatFormat.binary64.decode b) :=
  decode_bits (w := 64) FloatFormat.binary64 rfl a b

end Value

/-! ## What executing it does -/

/-- **What `copysign` does.** If the sources read as `x` and `y` and the destination can be
written, the program has one behaviour: the destination is set to the sign bit of `x` with
the other bits of `y`, nothing else changes, and control goes on to the next instruction. The
oracle is not asked, for a NaN neither. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (bits x y) s)) :=
  LogicShift.Binary.behaves_exec value f ha hb hw

end CopySign

end Instructions

end PTX
