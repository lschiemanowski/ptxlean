module

public import PTXLean.Instructions.Floats
public import PTXLean.Instructions.AbsInt

/-!
# `abs`, floating point (9.7.3.9)

```
abs{.ftz}.f32  d, a;
abs.f64        d, a;
```

"Take the absolute value of a and store the result in d": `d = |a|`.

| Form | | How it was checked |
|---|---|---|
| `abs.f32`, `abs.ftz.f32` | defined: for a number, a zero or an infinity the operand with its sign cleared, with `.ftz` `+0` for a subnormal operand; for a NaN some NaN, the oracle's choice | against an RTX 5090: each form on the same 52 operands (`scripts/probes/abs-float.py`, 423 cases in all), the results recorded in `Tests/Instructions/AbsFloatVectors.lean` (213 rows for the three forms) and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `abs.f64` of a number, a zero or an infinity | defined: the operand with its sign cleared | the same, on 52 double-precision operands |
| `abs.f64` of a positive quiet NaN | defined: the operand unchanged, as the section says ("passed through unchanged"); the oracle is not asked (`behaves_exec_quiet`) | the probe: 25 cases, four NaNs with different payloads, from loaded registers, constants, registers a `mov` of a constant wrote, `.b64` registers, components and under a guard that holds: each comes out unchanged, at `-O0` and at `-O3`; recorded in the vectors |
| `abs.f64` of a negative NaN, quiet or signalling, or of a positive signalling NaN | **no meaning in the model**: the program stops as `unsupported` (`nanReason`, `refused`). The section says the NaN "is passed through unchanged"; the device makes a signalling NaN quiet, and where the assembler knows the operand it clears the sign (`docs/deviations.md`, D21). The decoder accepts the form; the check is at run time, on the operand's bits | the probe: 23 cases with such NaNs, with payloads, from the same kinds of source, of which 18 differ from the section at `-O0` and 18 at `-O3` |
| sources: registers of the type or of the bit-size type of its size, components of a vector register, constants `0f`, `0d` and decimal | defined | the probe, for each form: each kind of source, components without a guard and under one that holds and one that does not; random programs: registers, components (`.f32`, without and with a guard) and `0f`/`0d` constants. A decimal constant is in the probe alone: the fuzzer writes floating-point constants as `0f` and `0d` |
| a component of a vector register as destination, without a guard | defined | the probe: `.x` and `.y` of a `.v2`, `.z` and `.w` of a `.v4 .f32`, a NaN operand too; random programs (`.f32`) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, also with the source as destination; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the three forms, each component starting with a value of its own |
| `.ftz` with `.f64`; `.ftz` twice; a rounding modifier, `.sat`, `.relu`, `.approx`, `.cc`; another type, two types | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`) |
| the type before `.ftz` (`abs.f32.ftz`) | invalid (`STRICTER`) | `ptxas` accepts it; the syntax of the section has `.ftz` first, and the order of the syntax is followed (`units/9.7.3.9.marks`) |
| `.pred` as a modifier; the name of a device function or of the kernel as the source; a single-precision constant (`0f`) for `.f64` | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section, 4.5.2 and 6.4.4 do not. The device reads such a constant in `abs.f64` as its 32 bits extended with zeros (the probe) |
| a special register as the source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

**The value.** Nothing is rounded: the absolute value of a number of the format is a number
of the format. So the result is a function of the bits of the operand, `value`: for a
number, a zero or an infinity the operand with its sign bit cleared (`clearSign`), whose
value is `|a|`, `FVal.abs` of the core (`decode_value`, for both formats: `decode_f32`,
`decode_f64`). A statement about the error of a kernel can use that `abs` has none.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero" (Notes, `sm_20+`):
a subnormal operand, of either sign, is the zero of its sign, and the absolute value of that
zero is `+0`. So `abs.ftz.f32` of `0x80000001` is `0x00000000`, and so is it of
`0x00000001`; the device gives that (the probe: both from a loaded register, as a constant
`0f80000001`, `0f00000001`, and from a register a `mov` of the constant wrote; and
`0x80000003` and the largest subnormal numbers from these sources and from components). A result is subnormal only for a subnormal operand, which is flushed before, so
there is nothing to flush in a result. Without `.ftz` "subnormal numbers are supported": the
absolute value of a subnormal number is a subnormal number.

**A NaN.** The section treats the two types apart. "For `abs.f32`, NaN input yields
unspecified NaN": the result is some NaN, the oracle's choice (`writeFloat`). On the RTX 5090,
with `ptxas -O0`, it is `0x7fffffff` for a NaN in a register and for `abs.ftz.f32` of a NaN
constant; `abs.f32` of a NaN constant, which the assembler evaluates itself, gives the
operand's NaN made quiet with its sign cleared (`0f7f800001` gives `0x7fc00001`,
`0dfff8000000000123` gives `0x7fc00000`). The NaN depends on the form and on what the
assembler knows. "For `abs.f64`, NaN input is passed through unchanged":
that is a result the text fixes, the bits of the operand, sign too, and the oracle is not
asked; `value` has it. The device does otherwise (`docs/deviations.md`, D21): from a
register, assembled with `ptxas -O0`, a quiet NaN comes out unchanged, but a signalling NaN
comes out quiet (`0xfff0000000000001` gives `0xfff8000000000001`); with a constant, at `-O0`,
and with a register a `mov` of a constant wrote, at `-O3`, the sign is cleared and a
signalling NaN is not made quiet (`0dfff8000000000123` gives `0x7ff8000000000123`), which is
what the next sentence of the section has for "future implementations". A positive quiet NaN
is left alone by both: neither setting the quiet bit nor clearing the sign changes it, and on
every path the probe ran it comes out unchanged. So the bits of `abs.f64` of a NaN that is
negative or signalling depend on its kind and on what the assembler knows, and are not the
operand's on every path; the model gives exactly those no meaning: the program stops as
`unsupported` (`refused`, `behaves_exec_refused`), as `bfe.u64` does for D18. A negative
quiet NaN loaded from memory comes out unchanged at `-O0`, but is refused with the others: in
a program the assembler may know the register's value, and then it clears the sign. A
positive quiet NaN is written as it is, and the oracle is not asked (`value_of_nan_f64`,
`behaves_exec_quiet`).

**What the random programs show.** The harness of the fuzzer answers the oracle as the device
does (`Harness/InstrFuzz.lean`): for `abs.f32` with `0x7fffffff`. A NaN in a register
destination is replaced at once by a fixed NaN, and a component as destination gets no
constant as the source, so the NaN the assembler computes from a constant is not compared.
An `abs.f64` gets no NaN: the generator replaces a NaN in its source register by a number
just before, and gives it no NaN constant; a positive quiet NaN, which the model passes
through, is replaced too, and is checked by the probe alone. So the random programs show that
`abs.f64` agrees for numbers, zeros and infinities, and that the registers and the memory agree at the end of
the program; a value overwritten in between is not compared.

**Versions and targets.** "Introduced in PTX ISA version 1.0"; "`abs.f32` supported on all
target architectures. `abs.f64` requires `sm_13` or higher", which is what the type `.f64`
needs (`DataType.feature?`). So a form names its type as a feature and nothing else, and
`Instructions/Features.lean` has no row for `abs`. Single precision on `sm_1x` "flushes
subnormal inputs and results to sign-preserving zero": that is a target below the floor of
the model's semantics (`sm_70`), as for `add`.

**The other instructions with this opcode.** Integer `abs` (9.7.1.11, `Instructions/AbsInt.lean`)
claims every `abs` that names an integer type or no floating-point type. This file claims the
others that name `.f32`, `.f64` or `.f32x2` (`claims`), among them one that names a
half-precision type beside `.f32`, such as `abs.f16.f32`, and `abs.f32x2`, which are not PTX
(`ptxas`: "Unexpected instruction types"). `abs.f16`, `abs.f16x2`, `abs.bf16` and
`abs.bf16x2`, with or without `.ftz`, are half-precision `abs` (9.7.4.6), which no file
defines yet: the instruction set says of them "not defined yet".

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the cases
of the probe the device gives the same with `-O3` (`abs-float.py -O3`, by hand), but for NaNs:
24 cases of `abs.f32` of a NaN give another NaN than at `-O0` (the operand's made quiet with
its sign cleared, for constants under `.ftz`, registers a `mov` of a constant wrote and, under
a guard that holds, positive quiet NaNs; under a guard that holds `0xff800001` gives
`0x7f800001`, its sign cleared and not made quiet), which a model of some NaN allows; and
`abs.f64` of a negative NaN that a `mov` of a constant wrote has its sign cleared (refused in
the model), and of a positive signalling one is not made quiet (refused too).

Checked besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an
example for each probe in `Tests/Instructions/AbsFloat.lean`) and by the sweep
(`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AbsFloat

/-- `abs{.ftz}.t dst, a` -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

def types : List DataType := [.f32, .f64]

/-- The instruction is floating-point `abs`: an `abs` that integer `abs` does not claim
(`AbsInt.claims`: it names a floating-point type and no integer type) and that names `.f32`,
`.f64` or `.f32x2`; the last is no type of `abs` in any section, and is not PTX here. One
that names only half-precision types is half-precision `abs` (9.7.4.6). -/
def claims (i : LInstr) : Bool :=
  i.opcode == "abs" && !AbsInt.claims i && i.mods.any (["f32", "f64", "f32x2"].contains ·)

/-- The operands of the form can be read and written with its type, which is one that is
defined; `.ftz` is single precision. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && (!f.ftz || f.t == .f32) && Sem.canWrite f.t f.dst && Sem.canRead f.t f.a

/-- The place of a modifier in the syntax of the section, `abs{.ftz}.f32`: `.ftz`, then the
type. -/
def rank (m : String) : Nat := if m == "ftz" then 0 else 1

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

A component of a vector register as destination is defined without a guard. Under a guard
it is not: where the guard does not hold the device writes the first component into the
others (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let ftz := i.mods.contains "ftz"
  let names := i.mods.filter (· != "ftz")
  if (i.mods.filter (· == "ftz")).length > 1 then invalid "abs: .ftz twice"
  else if !inOrder i.mods then invalid "abs: the modifiers are not in the order of the syntax: .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "abs: not a type"
      | some t =>
        if !types.contains t then invalid "abs: a type the instruction does not have"
        else if t == .f64 && ftz then invalid "abs: .ftz applies only to .f32"
        else if !(isRegister dst && Sem.canWrite t dst && isValue a && Sem.canRead t a) then
          invalid "abs: an operand does not fit the type"
        else if i.guarded && !Sem.guardSafe dst then
          unsupported "abs: a guarded write to a component of a vector register"
        else .ok ⟨ftz, t, dst, a⟩
    | _, _ => invalid "abs: one type, a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0";
"`abs.f32` supported on all target architectures. `abs.f64` requires `sm_13` or higher",
which is what `.f64` needs. -/
def features (f : Form) : List Feature := f.t.feature?.toList

/-- The bits of an encoding of type `t` with the sign bit, the highest, cleared. -/
def clearSign (t : DataType) (x : BitVec t.width) : BitVec t.width :=
  x &&& BitVec.ofNat _ (2 ^ (t.width - 1) - 1)

/-- The result the section gives for the bits `x` of the operand, where it fixes one: for a
number, a zero or an infinity the operand with its sign cleared, with `.ftz` `+0` for a
subnormal operand; for a NaN of `.f64` the operand unchanged ("passed through unchanged").
`none` for a NaN of `.f32`, "unspecified NaN": the oracle chooses. -/
def value (f : Form) (x : BitVec f.t.width) : Option (BitVec f.t.width) :=
  match formatOf f.t with
  | none     => none
  | some fmt =>
    let v := fmt.decode x
    if v.isNaN then (if f.t == .f64 then some x else none)
    else if f.ftz && isTiny fmt v then some 0
    else some (clearSign f.t x)

/-- Where the model gives the instruction no meaning: `abs.f64` of a NaN that is negative
(its sign bit, the highest, is set) or signalling (its quiet bit, bit 51, the highest of the
mantissa, is clear), whose bits the device changes (`docs/deviations.md`, D21). A positive
quiet NaN the device passes through unchanged, as the section says: it is not refused. -/
def refused (f : Form) (x : BitVec f.t.width) : Bool :=
  f.t == .f64 && isNaNBits f.t x && (x.msb || !x.getLsbD 51)

/-- Why a program stops where `refused` holds. -/
def nanReason : String :=
  "abs.f64 of a negative or signalling NaN: the device makes a signalling NaN quiet, and clears the sign where the assembler knows the operand (docs/deviations.md, D21)"

/-- Write the result for the bits of the operand: what the section fixes, or a NaN the
oracle chooses. -/
def result (f : Form) (x : BitVec f.t.width) : Prog Eff Unit :=
  match value f x with
  | some b => Sem.write f.t f.dst b
  | none   => writeFloat f.t f.dst .nan

/-- The program: the source is read, and the result written; `abs.f64` of a NaN has no
meaning in the model (D21). -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun x =>
    if refused f x then Sem.unsupported nanReason
    else (result f x).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## The value of the result

The bits with the sign cleared stand for the absolute value of what the operand stands for,
in a binary format of IEEE 754; so `value` is `|a|`, with the input flushed under `.ftz`. -/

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

/-- The value of the fields with the sign cleared is the absolute value of their value. -/
theorem decodeFields_abs (fmt : FloatFormat) (hs : fmt.specials = .ieee) (neg : Bool)
    (E M : Nat) : (fmt.decodeFields neg E M).abs = fmt.decodeFields false E M := by
  have h0 := fieldValue_nonneg fmt E M
  unfold FloatFormat.decodeFields
  rw [hs]
  simp only
  split
  · split <;> rfl
  · split
    · rfl
    · cases neg <;> simp [FVal.abs, Rat.abs_neg, Rat.abs_of_nonneg h0]

/-- An encoding with its sign bit cleared (its low `expBits + manBits` bits) stands for the
absolute value of what the encoding stands for. -/
theorem decodeNat_mod (fmt : FloatFormat) (hs : fmt.specials = .ieee) (c : Nat) :
    fmt.decodeNat (c % 2 ^ (fmt.expBits + fmt.manBits)) = (fmt.decodeNat c).abs := by
  unfold FloatFormat.decodeNat
  rw [decodeFields_abs _ hs]
  have hsg : fmt.signField (c % 2 ^ (fmt.expBits + fmt.manBits)) = false := by
    unfold FloatFormat.signField
    rw [Nat.testBit_mod_two_pow]; simp
  have he : fmt.expField (c % 2 ^ (fmt.expBits + fmt.manBits)) = fmt.expField c := by
    unfold FloatFormat.expField
    rw [Nat.pow_add, Nat.mul_comm, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hm : fmt.manField (c % 2 ^ (fmt.expBits + fmt.manBits)) = fmt.manField c := by
    unfold FloatFormat.manField
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_left _ _))
  rw [hsg, he, hm]

/-- The encoding 0 stands for `+0`. -/
theorem decodeNat_zero (fmt : FloatFormat) (hs : fmt.specials = .ieee)
    (hsub : fmt.subnormals = true) (he : 0 < fmt.expBits) :
    fmt.decodeNat 0 = .zero false := by
  have htop : (0 == 2 ^ fmt.expBits - 1) = false := by
    have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp he)
    simp only [beq_eq_false_iff_ne]; omega
  simp [FloatFormat.decodeNat, FloatFormat.decodeFields, FloatFormat.signField,
    FloatFormat.expField, FloatFormat.manField, FloatFormat.fieldSig, hs, hsub, htop]

/-- **What `abs` gives, as a value.** For a type whose format is a binary format of IEEE 754
of the type's width, and an operand that is not a NaN: the result stands for the absolute
value of the operand, flushed first under `.ftz`. -/
theorem decode_value (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (hs : fmt.specials = .ieee) (hsub : fmt.subnormals = true) (he : 0 < fmt.expBits)
    (hw : f.t.width = fmt.expBits + fmt.manBits + 1) {x b : BitVec f.t.width}
    (hx : (fmt.decode x).isNaN = false) (hb : value f x = some b) :
    fmt.decode b = (if f.ftz then flush fmt (fmt.decode x) else fmt.decode x).abs := by
  unfold value at hb
  rw [hf] at hb
  simp only [hx, Bool.false_eq_true, ↓reduceIte] at hb
  by_cases ht : (f.ftz && isTiny fmt (fmt.decode x)) = true
  · simp only [ht, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    rw [Bool.and_eq_true] at ht
    simp only [ht.1, ↓reduceIte, flush, ht.2]
    have h0 : (0 : BitVec f.t.width).toNat = 0 := by simp
    show fmt.decodeNat (0 : BitVec _).toNat = _
    rw [h0, decodeNat_zero fmt hs hsub he]
    rfl
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    have hflush : (if f.ftz then flush fmt (fmt.decode x) else fmt.decode x) = fmt.decode x := by
      cases hz : f.ftz
      · rfl
      · simp only [hz, Bool.true_and] at ht
        simp [flush, ht]
    rw [hflush]
    show fmt.decodeNat (clearSign f.t x).toNat = (fmt.decodeNat x.toNat).abs
    have key : ∀ w n : Nat, w = fmt.expBits + fmt.manBits + 1 →
        (n &&& (2 ^ (w - 1) - 1) % 2 ^ w) = n % 2 ^ (fmt.expBits + fmt.manBits) := by
      intro w n h
      subst h
      have := Nat.two_pow_pos (fmt.expBits + fmt.manBits)
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega),
        Nat.and_two_pow_sub_one_eq_mod]
    have hc : (clearSign f.t x).toNat = x.toNat % 2 ^ (fmt.expBits + fmt.manBits) := by
      unfold clearSign
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      exact key _ _ hw
    rw [hc, decodeNat_mod fmt hs]

/-- Single precision is such a type. -/
theorem decode_f32 (f : Form) (ht : f.t = .f32) {x b : BitVec f.t.width}
    (hx : (FloatFormat.binary32.decode x).isNaN = false) (hb : value f x = some b) :
    FloatFormat.binary32.decode b =
      (if f.ftz then flush .binary32 (FloatFormat.binary32.decode x)
       else FloatFormat.binary32.decode x).abs :=
  decode_value f (by rw [ht]; rfl) rfl rfl (by decide) (by rw [ht]; rfl) hx hb

/-- So is double precision. -/
theorem decode_f64 (f : Form) (ht : f.t = .f64) {x b : BitVec f.t.width}
    (hx : (FloatFormat.binary64.decode x).isNaN = false) (hb : value f x = some b) :
    FloatFormat.binary64.decode b =
      (if f.ftz then flush .binary64 (FloatFormat.binary64.decode x)
       else FloatFormat.binary64.decode x).abs :=
  decode_value f (by rw [ht]; rfl) rfl rfl (by decide) (by rw [ht]; rfl) hx hb

end Value

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `abs` does, where the section fixes the result.** If the source reads as `x`,
the model gives the instruction a meaning there (not `abs.f64` of a NaN), the section's
result is `b`, and the destination can be written, the program has one behaviour: the
destination is set to `b`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x b : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hr : refused f x = false) (hv : value f x = some b)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst b s)) := by
  unfold exec
  rw [ha.behaves_bind]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  unfold result
  rw [hv]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `abs.f32` does for a NaN.** The oracle is asked for the bits; if its answer is a
NaN of the type, the destination is set to it, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hr : refused f x = false) (hv : value f x = none)
    (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hnan : isNaNBits f.t bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  unfold result
  rw [hv]
  simp only
  rw [behaves_writeFloat_nan_bind hf hask hnan hw]
  exact Interp.behaves_pure _ _

/-- **`abs.f64` of a negative or signalling NaN has no meaning in the model** (D21): if the
source reads as such a NaN of `.f64`, the program stops as unsupported, with `nanReason`, and
changes nothing. -/
theorem behaves_exec_refused {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hr : refused f x = true) :
    Interp.Behaves d id (exec f) s (.error (.unsupported nanReason)) := by
  unfold exec
  rw [ha.behaves_bind]
  simp only [hr, ↓reduceIte]
  exact ⟨Interp.admitted_unsupported _ _, Interp.run_fail _ _⟩

/-- The section's result for a NaN of `.f64` is the operand unchanged. -/
theorem value_of_nan_f64 (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (ht : (f.t == .f64) = true) {x : BitVec f.t.width} (hnan : isNaNBits f.t x = true) :
    value f x = some x := by
  unfold isNaNBits at hnan
  rw [hf] at hnan
  have h : (fmt.decode x).isNaN = true := hnan
  unfold value
  rw [hf]
  simp [h, ht]

/-- **What `abs.f64` does for a positive quiet NaN**: it is passed through unchanged, as the
section says, and the oracle is not asked. If the source reads as a NaN `x` of `.f64` whose
sign bit is clear and whose quiet bit is set, and the destination can be written, the
program has one behaviour: the destination is set to `x`, and control goes on. -/
theorem behaves_exec_quiet {s : Exec} (f : Form) {fmt : FloatFormat}
    (hf : formatOf f.t = some fmt) (ht : (f.t == .f64) = true) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hnan : isNaNBits f.t x = true)
    (hpos : x.msb = false) (hq : x.getLsbD 51 = true) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst x s)) :=
  behaves_exec f ha (by simp [refused, hpos, hq]) (value_of_nan_f64 f hf ht hnan) hw

/-- Single precision is never refused. -/
theorem refused_f32 (f : Form) (ht : f.t = .f32) (x : BitVec f.t.width) : refused f x = false := by
  have : DataType.f32 ≠ DataType.f64 := by decide
  simp [refused, ht, this]

end Laws

end AbsFloat

end Instructions

end PTX
