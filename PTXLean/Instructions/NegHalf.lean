module

public import PTXLean.Instructions.NegFloat
public import PTXLean.Instructions.Half

/-!
# `neg`, half precision (9.7.4.5)

```
neg{.ftz}.f16    d, a;
neg{.ftz}.f16x2  d, a;
neg.bf16         d, a;
neg.bf16x2       d, a;
```

"Negate the sign of `a` and store the result in `d`." "For `.f16x2` and `.bf16x2`
instruction type, forms input vector by extracting half word values from the source operand.
Half-word operands are then negated in parallel to produce `.f16x2` or `.bf16x2` result in
destination."

| Form | | How it was checked |
|---|---|---|
| `neg.f16`, `neg.ftz.f16`, `neg.bf16` | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on every one of the 65,536 operands (`scripts/probes/neg-half.py`, "every operand"), the results recorded in `Tests/Instructions/NegHalfTable.lean` and checked there by the evaluator (`NegHalfGpu.lean`); each form on the 20 operands of `values` in the probe and the kinds of operand below, recorded in `Tests/Instructions/NegHalfVectors.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `neg.f16x2`, `neg.ftz.f16x2`, `neg.bf16x2` | defined | the same: in the run of every operand each of the 65,536 values in element 0 with `0x7fc1` (a NaN in both formats) in element 1, each in element 1 with `0x0001` (the smallest subnormal number in both formats) in element 0, and 24 values in element 0 against the same 24 in element 1 (131,648 operands); in the probe the 20 values in element 0 against six in element 1 and the reverse |
| sources and destinations: registers of the types the section gives (`.f16` and `.b16` for `.f16`; `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the six forms: each register type as the source and as the destination, `.x` and `.y` of a `.v2` and `.z` and `.w` of a `.v4` register of each element type as the source and as the destination; random programs (`.b16` and `.b32` registers, components of a `.v4 .b32` register for the packed types) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, with a register as the source, with the source as destination, and with a component as the source (`.y` of a `.v2`, `.w` of a `.v4`, of each element type); random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for each form and each element type, under a guard that holds and one that does not |
| `.ftz` with `.bf16` or `.bf16x2`; a rounding modifier, `.sat`, `.relu`, `.approx`, `.cc`; `.ftz` twice; two types; a constant as the source; a register or a component of a vector register of another type | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`, the cases `negh-`; `negh-m-` are the whole matrix of a register declared `.f16`, `.b16`, `.u16`, `.s16`, `.b32`, `.f16x2`, `.u32`, `.f32`, `.b64`, and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32`, against the four types, as the source and as the destination: 120 cases). Of constants it rejects a hexadecimal, a `0f`, a `0d`, a decimal and an integer one for `.f16`, and some of them for each other type |
| an `.f16x2` register as an operand of `.f16x2`, or a component of a `.v2` or `.v4 .f16x2` register | invalid (`STRICTER`) | `ptxas` takes it; the section says the operands of `.f16x2` "have `.b32` type" (`Half.registersFit` with the list of this section, which is that of `Half.operandTypes`). The probe records what the device gives (`neg-half.py`, `strict`): what the section gives, and D1's value under a guard that does not hold |
| `.ftz` after the type; `.pred` as a modifier; the name of a device function or of the kernel as the source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not (`units/9.7.4.5.marks`) |
| a special register as the source; the bit bucket as destination | invalid | `ptxas` rejects them |

**One element** is the negation of `Instructions/NegFloat.lean` in the format of the
element, binary16 for `.f16` and `.f16x2` and the 16-bit format with 8 exponent bits for
`.bf16` and `.bf16x2`: the value of the element with its sign changed, with `.ftz` the
element flushed first (`NegFloat.valueOf`). Nothing is rounded: the negation of a number of
the format is a number of the format, a zero is the zero of the other sign, an infinity the
infinity of the other sign. A packed type has two elements, element 0 in the low 16 bits
(`a[0:15]`); the instruction takes its operand apart, negates element by element
(`Half.lanes1`) and writes the results as one value (`values`, `writeFloats`). An element
does not depend on the other one.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero": a subnormal
element is the zero of its sign, whose negation is the zero of the other sign. So
`neg.ftz.f16` of `0x0001`, the smallest positive subnormal number, is `0x8000` (`-0`), of
`0x8001` it is `0x0000`, of `0x03ff` (the largest subnormal number) `0x8000`, of `0x83ff`
`0x0000`; of `0x0400`, the smallest normal number, it is `0x8400`, and of `0x8400` it is
`0x0400`. The negation of an element that is not subnormal is not subnormal, so no result is
flushed (`isTiny_values_ftz`), and the model flushes the input only. Without `.ftz` a
subnormal element keeps its bits, its sign changed (`neg.f16` of `0x0001` is `0x8001`). The
device gives each of these (the run of every operand has them all), and `.ftz` in an element
next to a NaN in the other (`0x7fc10001` and the like).

**A NaN** in an element is asked of the oracle, once for the instruction: its answer is the
whole value, in which that element is some NaN and the other one, if it is not a NaN, is the
encoding of its negation (`fitsValues`). The section: "NaN inputs yield an unspecified NaN.
Future implementations may comply with the IEEE 754 standard by preserving payload and
modifying only the sign bit"; the second sentence allows a future device more, not less. On
an RTX 5090 the NaN is `0x7fff`, in both formats, in each element, whatever the operand's
NaN (quiet or signalling, either sign, any payload) and whatever the other element: in every
one of the 210,804 NaN elements of the probe, and at `-O3` as at `-O0` (by hand). The
device gives `0x7fff` for a NaN of either sign (`0xfe00` gives `0x7fff` as `0x7e00` does): it
does not flip the sign bit of a NaN.

**The operands** are registers of the types the section lists, or components of vector
registers of those types (`Half.registersFit`): "For `.f16` instruction type, operands `d`
and `a` have `.f16` or `.b16` type. For `.f16x2` instruction type, operands `d` and `a` have
`.b32` type. For `.bf16` instruction type, operands `d` and `a` have `.b16` type. For
`.bf16x2` instruction type, operands `d` and `a` have `.b32` type." That is the list of
9.7.4.1, so the group's `operandTypes` serves. There is no `.bf16` or `.bf16x2` register type.

**A component of a vector register as destination** is defined without a guard; under a
guard it is refused (D1). There is no `.sat` in this section, so D2 does not arise
(`Half.componentRefusal` with `satRefused` false).

**Versions and targets.** "Introduced in PTX ISA version 6.0", "Requires `sm_53` or higher":
the `.f16` and `.f16x2` forms name the feature `neg.f16` (PTX 6.0, `sm_53`), which is later
than the group's half-precision arithmetic (`halfFeature`, PTX 4.2). "`neg.bf16` and
`neg.bf16x2` introduced in PTX ISA 7.0", "requires architecture `sm_80` or higher": those
forms name the feature `neg.bf16` (PTX 7.0, `sm_80`). Run by hand on 2026-12-10, not by the
gate: `ptxas` of CUDA 13.2 on a module of PTX 7.0 rejects `neg.bf16` for `sm_75` ("Feature
'.bf16' requires .target sm_80 or higher") and `neg.bf16x2` ("Feature '.bf16x2' requires
.target sm_80 or higher"), and takes both for `sm_80`. It knows no target below `sm_75`, so
the rest is from the spec only; the model's rows are checked in
`Tests/Instructions/NegHalf.lean` (`negOn`).

**The other instructions with this opcode.** Integer `neg` (9.7.1.12) claims a `neg` that
names an integer type or no floating-point type (`Neg.claims`); floating-point `neg`
(9.7.3.10) one that names `.f32` or `.f64` and no integer type (`NegFloat.claims`). This
file claims one of the rest that names one of the four half-precision types (`claims`); so
`neg.f16.f16x2` is this file's and invalid. `neg.f32x2`, which is no form of any section and
which `ptxas` refuses, stays left to no file (`negf-f32x2`, `COARSE`).

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). Checked
besides: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example for
each probe in `Tests/Instructions/NegHalf.lean`) and by the sweep (`scripts/sweep.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace NegHalf

/-- `neg{.ftz}.t dst, a`. -/
structure Form where
  ftz : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
deriving DecidableEq, Repr

/-- A `neg` is one of this file's: integer `neg` and floating-point `neg` do not claim it
(`Neg.claims`, `NegFloat.claims`), so it names a floating-point type, no integer type and
neither `.f32` nor `.f64`; and it names one of the four half-precision types. A `neg` that
names another floating-point type only, such as `neg.f32x2`, which is no form of any
section, is left to no file. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "neg" && !Neg.claims i && !NegFloat.claims i &&
    i.mods.any Half.typeNames.contains

/-- The operands of the form can be read and written with its type, which is one of the
four, and `.ftz` goes with it. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && f.ftz) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a

/-- The syntax `neg{.ftz}.type`. -/
def ftzType : List (List String) := [["ftz"]]

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined.

A component of a vector register as destination is defined without a guard. Under a guard
it is not: where the guard does not hold the device writes the first component into the
others (`docs/deviations.md`, D1). There is no `.sat`, so D2 does not arise. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let ftz := i.mods.contains "ftz"
  let names := i.mods.filter (· != "ftz")
  if (i.mods.filter (· == "ftz")).length > 1 then invalid "neg: .ftz twice"
  else if !Half.inOrder ftzType i.mods then
    invalid "neg: the modifiers are not in the order of the syntax: .ftz, then the type"
  else
    match names, i.operands.mapM atom? with
    | [name], some [dst, a] =>
      match DataType.ofName? name with
      | none   => invalid "neg: not a type"
      | some t =>
        if !Half.types.contains t then invalid "neg: a type the instruction does not have"
        else if Half.brain t && ftz then invalid "neg: .ftz does not go with .bf16 and .bf16x2"
        else if !Half.registersFit t dst [a] then
          invalid "neg: an operand does not fit the type"
        else
          match Half.componentRefusal "neg" i.guarded false dst with
          | some why => unsupported why
          | none     => .ok ⟨ftz, t, dst, a⟩
    | _, _ => invalid "neg: one type, a destination and a source, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `neg.f16` and `neg.f16x2`: "Introduced in PTX ISA version 6.0",
"Requires `sm_53` or higher". -/
def feature : Feature := ⟨"neg.f16"⟩

/-- The feature of `neg.bf16` and `neg.bf16x2`: "introduced in PTX ISA 7.0", "requires
architecture `sm_80` or higher". -/
def bf16Feature : Feature := ⟨"neg.bf16"⟩

/-- What the form needs to be available: its type, and the instruction with that type. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++ [if Half.brain f.t then bf16Feature else feature]

/-- The values of a form for the bits of its operand, one for each element, element 0
first: the value of the element with its sign changed, with `ftz` the element flushed first
(`NegFloat.valueOf`). Nothing is rounded. A NaN stands for whichever NaN the oracle
chooses. -/
def values (f : Form) (a : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt => Half.lanes1 f.t fmt (fun _ => NegFloat.valueOf fmt f.ftz) a
  | none => []

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (writeFloats f.t f.dst (values f a)).bind fun _ =>
    Prog.pure Control.next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- A form has a value for each element of its type. -/
theorem length_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a : BitVec f.t.width) : (values f a).length = f.t.count := by
  simp only [values, hf]; exact Half.length_lanes1 _ _ _ _

/-- The value of element `i`: the negation of the element, flushed first with `.ftz`. -/
theorem getElem?_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    (values f a)[i]? = some (NegFloat.valueOf fmt f.ftz (fmt.decode (f.t.lane a i))) := by
  simp [values, hf, Half.lanes1, hi]

/-- **With `.ftz` no element of the result is below the smallest normal number**: a
subnormal element is a zero of its sign before it is negated, so the flush of a result
that the section names has nothing to do (`NegFloat.isTiny_valueOf_ftz`). -/
theorem isTiny_values_ftz (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (hz : f.ftz = true) (a : BitVec f.t.width) : ∀ v ∈ values f a, isTiny fmt v = false := by
  intro v hv
  simp only [values, hf, Half.lanes1, List.mem_map, List.mem_range] at hv
  obtain ⟨i, _, rfl⟩ := hv
  rw [hz]
  exact NegFloat.isTiny_valueOf_ftz fmt _

/-! ## What executing it does

The values are `values f x` for the bits of the operand. If none of them is a NaN they are
written as their encodings side by side (`packed`); that they have encodings is a hypothesis
here. If one is a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `neg` does, for results none of which is a NaN.** If the source reads as `x`,
the destination can be written, and the values have the encodings `ns`, the program has one
behaviour: the destination is set to the encodings side by side, nothing else changes, and
control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x : BitVec f.t.width}
    {ns : List Nat} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (values f x).any (·.isNaN) = false)
    (hn : (values f x).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, behaves_writeFloats_bind hf (length_values f hf x) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `neg` does, with a NaN among the results.** The oracle is asked for the bits; if
in its answer every element is a result for its value, the program has one behaviour: the
destination is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (values f x).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, behaves_writeFloats_nan_bind hf (length_values f hf x) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hv : (values f x).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind]
  exact not_behaves_writeFloats_nan_bind hf (length_values f hf x) hv hask hfit _ out

end Laws

end NegHalf

end Instructions

end PTX
