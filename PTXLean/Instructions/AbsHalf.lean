module

public import PTXLean.Instructions.AbsFloat
public import PTXLean.Instructions.Half

/-!
# `abs`, half precision (9.7.4.6)

```
abs{.ftz}.f16    d, a;
abs{.ftz}.f16x2  d, a;
abs.bf16         d, a;
abs.bf16x2       d, a;
```

"Take absolute value of `a` and store the result in `d`." For `.f16x2` and `.bf16x2`, "forms
input vector by extracting half word values from the source operand. Absolute values of
half-word operands are then computed in parallel".

| Form | | How it was checked |
|---|---|---|
| `abs.f16`, `abs.ftz.f16` | defined: for a number, a zero or an infinity the operand with its sign cleared, with `.ftz` `+0` for a subnormal operand of either sign; for a NaN some NaN, the oracle's choice | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on every one of the 65,536 operands (`scripts/probes/abs-half.py`, a loop on the device), the results recorded in `Tests/Instructions/AbsHalfVectors.lean` and every one checked there by the kernel; the 720 cases of the probe for operands and destinations (645 as the section says; the other 75 are D1, a component as destination under a guard that does not hold, where the device gives what `docs/deviations.md` records); random programs (`lake exe instrfuzz`) |
| `abs.f16x2`, `abs.ftz.f16x2` | defined: the same, element by element | the same: every one of the 65,536 values of element 0 beside a negative subnormal number in element 1 (`0x8001`), every one of element 1 beside a negative signalling NaN in element 0 (`0xfc05`), and a grid of 21 kinds of element in element 0 against the same 21 in element 1 (both zeros, the smallest and the largest subnormal number, the smallest normal and the largest number, each of either sign, one and minus one, both infinities, quiet and signalling NaNs of either sign with payloads); 131,472 distinct operands of each form with those of the cases, recorded and checked by the kernel |
| `abs.bf16`, `abs.bf16x2` (PTX 7.0, `sm_80`) | defined: the same, in the format with 8 exponent bits, without `.ftz` | the same, `0xff85` the NaN beside element 1 |
| sources and destinations: registers of the types the section lists (`.f16` and `.b16` for `.f16`; `.f16x2` and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the six forms: each register type as the source and as the destination, components `.x` and `.y` of a `.v2` and `.z` and `.w` of a `.v4` register of each of those types as the source (without a guard, under one that holds and one that does not) and as the destination without a guard; random programs (the registers of the fuzzer's pool that the type takes, and components of its vector register for the packed types, as the source and as the destination) |
| a guard, with a register as destination, also the source | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the six forms and each register type |
| `.ftz` with `.bf16` or `.bf16x2`; `.ftz` twice; a rounding modifier, `.sat`, `.relu`, `.cc`; two types; a constant as the source (a hexadecimal, a `0f` and a decimal one, for each of the four types: twelve cases); a register or a component of another type; the bit bucket as destination; a special register as the source | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `absh-`; `absh-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as the source and as the destination: `ptxas` takes exactly what the section lists) |
| the type before `.ftz` (`abs.f16.ftz`); `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section has `.ftz` before the type and no other modifier, and its operands are registers (`units/9.7.4.6.marks`) |

**The operand types.** This section's list is not that of `add`, `sub` and `mul`: "For `.f16`
instruction type, operands `d` and `a` have `.f16` or `.b16` type. For `.f16x2` instruction
type, operands `d` and `a` have `.f16x2` or `.b32` type. For `.bf16` instruction type, operands
`d` and `a` have `.b16` type. For `.bf16x2` instruction type, operands `d` and `a` have `.b32`
type" (9.7.4.6), where 9.7.4.1 has "For `.f16x2` instruction type, operands `d`, `a` and `b`
have `.b32` type". So here a register declared `.f16x2`, or a component of a `.v2` or `.v4
.f16x2` one, is an operand of `abs.f16x2` and `abs.ftz.f16x2`, which in `add` is invalid
(`STRICTER`). The list is `Half.operandTypesAbs`, beside the group's `operandTypes`, and
`Half.registersFitIn` checks the operands against it. `ptxas` takes exactly this list; the
matrix of declared types against the four types is in `scripts/probes/instructions.sh` and
in the tests, every cell of it.

**One element** is the absolute value of `Instructions/AbsFloat.lean` in the format of the
element, binary16 for `.f16` and `.f16x2` and the format with 8 exponent bits for `.bf16` and
`.bf16x2` (`elem`): nothing is rounded, the absolute value of a number of the format is a
number of the format, and its encoding is the element with the sign bit cleared
(`decode_elem`, `decode_elem_f16`, `decode_elem_bf16`: it stands for `|a|`, flushed first
under `.ftz`). The model computes it on the bits, so that the kernel can check the 591,024
results of the device in the tests.

**A packed type** has two elements, element 0 in the low 16 bits (`a[0:15]` in the spec).
An element does not depend on the other one (`results`); with no NaN among them the results
are written side by side (`written`).

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
element of either sign is the zero of its sign, and the absolute value of that zero is `+0`.
No result is subnormal but that of a subnormal input, which is flushed before. So
`abs.ftz.f16` of `0x8001`, of `0x0001`, of `0x83ff` and of `0x03ff`, the smallest and the
largest subnormal number of either sign, is `0x0000`; of `0x8400` and of `0x0400`, the
smallest normal number of either sign, it is `0x0400`, and of `0x8401` it is `0x0401`.
Without `.ftz` "subnormal numbers are supported": `abs.f16` of `0x83ff` is `0x03ff`. The
device gives each of these (the sweeps have every operand).

**A NaN.** "NaN inputs yield an unspecified NaN. Future implementations may comply with the
IEEE 754 standard by preserving payload and modifying only the sign bit": an element that
is a NaN is some NaN, the oracle's choice, asked once for the instruction; in its answer
every other element is its result (`fits`, the rule of `fitsValues` of
`Instructions/Floats.lean` on bits). As the spec fixes no NaN, nothing the device gives for
a NaN can differ from the spec as long as it is a NaN. What it gives, on an RTX 5090 with
`ptxas -O0` and with `-O3`: `0x7fff`, in both formats and in each element, whatever the
other element is, for every NaN input, quiet and signalling, of either sign, with any
payload: 210,724 NaN elements in the sweeps and the cases, each counted by its kind in the
output of the probe. It does not preserve the payload: a NaN other than `0x7fff` and
`0xffff` comes out as `0x7fff`, its payload lost.

**A component of a vector register as destination** is defined without a guard. Under a
guard it is refused (D1), as everywhere. There is no `.sat` in this section, so D2, which
is about `.sat` with a component as destination, does not arise.

**What the random programs show.** The harness answers the oracle as the device does: in an
element that is a NaN `0x7fff`, in the other its result. Nothing is replaced: the comparison
is bit for bit, a NaN of the device included.

**Versions and targets.** "Introduced in PTX ISA version 6.5. `abs.bf16` and `abs.bf16x2`
introduced in PTX ISA 7.0"; "Requires `sm_53` or higher. `abs.bf16` and `abs.bf16x2` requires
architecture `sm_80` or higher". The `.f16` forms name the feature `ptxas` names
"abs.f16 or abs.f16x2" (`f16Feature`, PTX 6.5, `sm_53`), the `.bf16` forms one each
(`bf16Feature`, `bf16x2Feature`, PTX 7.0, `sm_80`); `ptxas` agrees on 18 versions and 9
targets (`scripts/probes/gating.py`, the cases `abs-f16`, `abs-f16x2`, `abs-bf16`,
`abs-bf16x2`). `sm_53` itself is below what this `ptxas` takes, and is from the spec only.

**The other instructions with this opcode.** Integer `abs` (9.7.1.11) claims every `abs`
that names an integer type or no floating-point type, floating-point `abs` (9.7.3.9) those
of the others that name `.f32`, `.f64` or `.f32x2`; this file claims the rest (`claims`),
which name a floating-point type and none of those, and among them decides those of its
section.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1); the probe
gives the same with `-O3` on all its sweeps and cases (by hand).

What the half-precision instructions share is in `Instructions/Half.lean`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AbsHalf

/-- `abs{.ftz}.t dst, a`. -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- The instruction is half-precision `abs`: an `abs` that neither integer `abs`
(`AbsInt.claims`: it names an integer type or no floating-point type) nor floating-point
`abs` (`AbsFloat.claims`: it names `.f32`, `.f64` or `.f32x2`) claims. So it names a
floating-point type, and no integer type and none of those three. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "abs" && !AbsInt.claims i && !AbsFloat.claims i

/-- The operands of the form can be read and written with its type, which is one of the
four, and `.ftz` goes with it. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && f.ftz) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a

/-- The syntax `abs{.ftz}.type`. -/
def groups : List (List String) := [["ftz"]]

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

The operands are registers of the types this section lists (`Half.operandTypesAbs`: for
`.f16x2` an `.f16x2` register too), or components of vector registers of those types. A
component as destination is defined without a guard; under a guard it is not: where the
guard does not hold the device writes the first component into the others
(`docs/deviations.md`, D1). There is no `.sat`, so D2 does not arise. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let ftz := i.mods.contains "ftz"
  let names := i.mods.filter (· != "ftz")
  if (i.mods.filter (· == "ftz")).length > 1 then invalid "abs: .ftz twice"
  else if !Half.inOrder groups i.mods then
    invalid "abs: the modifiers are not in the order of the syntax: .ftz, the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "abs: not a type"
      | some t =>
        if !Half.types.contains t then invalid "abs: a type the instruction does not have"
        else if Half.brain t && ftz then invalid "abs: .ftz does not go with .bf16 and .bf16x2"
        else if !Half.registersFitIn Half.operandTypesAbs t dst [a] then
          invalid "abs: an operand does not fit the type"
        else
          match Half.componentRefusal "abs" i.guarded false dst with
          | some why => unsupported why
          | none     => .ok ⟨ftz, t, dst, a⟩
    | _, _ => invalid "abs: one type, a destination and a source, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `abs.f16` and `abs.f16x2` (PTX 6.5, `sm_53`), as `ptxas` calls it. -/
def f16Feature : Feature := ⟨"abs.f16 or abs.f16x2"⟩

/-- The feature of `abs.bf16` (PTX 7.0, `sm_80`). -/
def bf16Feature : Feature := ⟨"abs.bf16"⟩

/-- The feature of `abs.bf16x2` (PTX 7.0, `sm_80`). -/
def bf16x2Feature : Feature := ⟨"abs.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
"Introduced in PTX ISA version 6.5. `abs.bf16` and `abs.bf16x2` introduced in PTX ISA 7.0";
"Requires `sm_53` or higher. `abs.bf16` and `abs.bf16x2` requires architecture `sm_80` or
higher". -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [f16Feature])

/-! ## The value of an element -/

/-- The bits of an encoding of width `w` with the sign bit, the highest, cleared. -/
def clearSign {w : Nat} (x : BitVec w) : BitVec w :=
  x &&& BitVec.ofNat w (2 ^ (w - 1) - 1)

/-- The result the section gives for the bits `x` of one element, in the format `fmt`: for
a number, a zero or an infinity the element with its sign cleared, with `.ftz` `+0` for a
subnormal one; `none` for a NaN, "NaN inputs yield an unspecified NaN": the oracle
chooses. -/
def elem (fmt : FloatFormat) (ftz : Bool) {w : Nat} (x : BitVec w) : Option (BitVec w) :=
  let v := fmt.decode x
  if v.isNaN then none
  else if ftz && isTiny fmt v then some 0
  else some (clearSign x)

/-- The results of the elements of the operand, element 0 first. -/
def results (fmt : FloatFormat) (f : Form) (a : BitVec f.t.width) :
    List (Option (BitVec f.t.elem.width)) :=
  (List.range f.t.count).map fun i => elem fmt f.ftz (f.t.lane a i)

/-- The value with the results of the elements side by side, element `i` at bit
`i * t.stride`, where none is a NaN. (Computed as a sum and not by `DataType.pack`, which
goes bit by bit: the tests check some 600,000 results with the kernel.) -/
def written (t : DataType) (rs : List (Option (BitVec t.elem.width))) : BitVec t.width :=
  BitVec.ofNat _ ((List.range t.count).foldl
    (fun acc i => acc + ((rs.getD i none).getD 0).toNat * 2 ^ (i * t.stride)) 0)

/-- The bits are an answer the oracle may give where an element is a NaN: an element whose
result is fixed is that result, an element whose result is a NaN is a NaN of the format,
and the padding between elements is zero. This is the rule of `fitsValues`
(`Instructions/Floats.lean`) on the bits of the results. A type whose elements are as wide
as their stride, as the four of this section, has no padding (`Bits.pack_lane`), and the
test of it, which goes bit by bit, is not made then. -/
def fits (t : DataType) (fmt : FloatFormat) (rs : List (Option (BitVec t.elem.width)))
    (bits : BitVec t.width) : Bool :=
  ((List.range t.count).all fun i =>
    match rs.getD i none with
    | some b => t.lane bits i == b
    | none   => fmt.isNaNCode (t.lane bits i).toNat) &&
    (t.stride == t.elem.width || decide (t.Padded bits))

/-- The bits `b` are a result the model allows for the operand `a`: with no NaN among the
elements the results side by side, and otherwise an answer of the oracle that fits them. -/
def allows (f : Form) (a b : BitVec f.t.width) : Bool :=
  match formatOf f.t with
  | some fmt =>
    let rs := results fmt f a
    if rs.all (·.isSome) then b == written f.t rs else fits f.t fmt rs b
  | none => false

/-- Write the result for the bits of the operand: the results of the elements, or where one
is a NaN, a value the oracle chooses that fits them (one answer for the instruction). -/
def result (f : Form) (a : BitVec f.t.width) : Prog Eff Unit :=
  match formatOf f.t with
  | some fmt =>
    if (results fmt f a).all (·.isSome) then Sem.write f.t f.dst (written f.t (results fmt f a))
    else
      (Sem.choose (.bits f.t.width) fun bits => fits f.t fmt (results fmt f a) bits = true).bind
        fun bits => Sem.write f.t f.dst bits
  | none => Sem.unsupported "abs: a type that is not a floating-point format"

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (result f a).bind fun _ => Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## The value of the result

The bits with the sign cleared stand for the absolute value of what the element stands for,
in a binary format of IEEE 754 (`AbsFloat.decodeNat_mod`); so `elem` is `|a|`, with the
input flushed under `.ftz`. -/

section Value

/-- **What `abs` gives for one element, as a value.** For a binary format of IEEE 754 of the
element's width, and an element that is not a NaN: the result stands for the absolute value
of the element, flushed first under `.ftz`. -/
theorem decode_elem {fmt : FloatFormat} (hs : fmt.specials = .ieee)
    (hsub : fmt.subnormals = true) (he : 0 < fmt.expBits) {w : Nat}
    (hw : w = fmt.expBits + fmt.manBits + 1) (ftz : Bool) {x b : BitVec w}
    (hx : (fmt.decode x).isNaN = false) (hb : elem fmt ftz x = some b) :
    fmt.decode b = (if ftz then flush fmt (fmt.decode x) else fmt.decode x).abs := by
  unfold elem at hb
  simp only [hx, Bool.false_eq_true, ↓reduceIte] at hb
  by_cases ht : (ftz && isTiny fmt (fmt.decode x)) = true
  · simp only [ht, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    rw [Bool.and_eq_true] at ht
    simp only [ht.1, ↓reduceIte, flush, ht.2]
    have h0 : (0 : BitVec w).toNat = 0 := by simp
    show fmt.decodeNat (0 : BitVec _).toNat = _
    rw [h0, AbsFloat.decodeNat_zero fmt hs hsub he]
    rfl
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    have hflush : (if ftz then flush fmt (fmt.decode x) else fmt.decode x) = fmt.decode x := by
      cases hz : ftz
      · rfl
      · simp only [hz, Bool.true_and] at ht
        simp [flush, ht]
    rw [hflush]
    show fmt.decodeNat (clearSign x).toNat = (fmt.decodeNat x.toNat).abs
    have key : ∀ w n : Nat, w = fmt.expBits + fmt.manBits + 1 →
        (n &&& (2 ^ (w - 1) - 1) % 2 ^ w) = n % 2 ^ (fmt.expBits + fmt.manBits) := by
      intro w n h
      subst h
      have := Nat.two_pow_pos (fmt.expBits + fmt.manBits)
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega),
        Nat.and_two_pow_sub_one_eq_mod]
    have hc : (clearSign x).toNat = x.toNat % 2 ^ (fmt.expBits + fmt.manBits) := by
      unfold clearSign
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      exact key _ _ hw
    rw [hc, AbsFloat.decodeNat_mod fmt hs]

/-- An element has no result exactly where it is a NaN. -/
theorem elem_eq_none (fmt : FloatFormat) (ftz : Bool) {w : Nat} (x : BitVec w) :
    elem fmt ftz x = none ↔ (fmt.decode x).isNaN = true := by
  unfold elem
  by_cases h : (fmt.decode x).isNaN = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false]
    split <;> simp

/-- Binary16, the format of `.f16` and `.f16x2`, is such a format. -/
theorem decode_elem_f16 (ftz : Bool) {x b : BitVec 16}
    (hx : (FloatFormat.binary16.decode x).isNaN = false)
    (hb : elem .binary16 ftz x = some b) :
    FloatFormat.binary16.decode b =
      (if ftz then flush .binary16 (FloatFormat.binary16.decode x)
       else FloatFormat.binary16.decode x).abs :=
  decode_elem rfl rfl (by decide) rfl ftz hx hb

/-- So is the format with 8 exponent bits of `.bf16` and `.bf16x2`. -/
theorem decode_elem_bf16 (ftz : Bool) {x b : BitVec 16}
    (hx : (FloatFormat.decode { expBits := 8, manBits := 7 } x).isNaN = false)
    (hb : elem { expBits := 8, manBits := 7 } ftz x = some b) :
    FloatFormat.decode { expBits := 8, manBits := 7 } b =
      (if ftz then flush { expBits := 8, manBits := 7 }
          (FloatFormat.decode { expBits := 8, manBits := 7 } x)
       else FloatFormat.decode { expBits := 8, manBits := 7 } x).abs :=
  decode_elem rfl rfl (by decide) rfl ftz hx hb

end Value

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `abs` does where no element is a NaN.** If the source reads as `x`, every element
has a result, and the destination can be written, the program has one behaviour: the
destination is set to the results side by side, nothing else changes, and control goes
on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x : BitVec f.t.width}
    (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hv : (results fmt f x).all (·.isSome) = true) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (written f.t (results fmt f x)) s)) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  simp only [hf, hv, ↓reduceIte]
  rw [hw.behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `abs` does where an element is a NaN.** The oracle is asked for the bits; if its
answer fits the results, the destination is set to it, the answer is used up, and control
goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hv : (results fmt f x).all (·.isSome) = false)
    (hw : Interp.Writes d id f.t f.dst s)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fits f.t fmt (results fmt f x) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold result
  simp only [hf, hv, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [Interp.behaves_choose_bind hask hfit]
  rw [(hw.of_ask hask).behaves_bind]
  exact Interp.behaves_pure _ _

end Laws

end AbsHalf

end Instructions

end PTX
