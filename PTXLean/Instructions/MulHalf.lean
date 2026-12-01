module

public import PTXLean.Instructions.Mul

/-!
# `mul`, half precision (9.7.4.3)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `mul{.rn}{.ftz}{.sat}.f16`, `mul{.rn}{.ftz}{.sat}.f16x2`, `mul{.rn}.bf16` and `mul{.rn}.bf16x2`, with `.rn` or without; sources are registers or components of a vector register | a component of a vector register as destination |

"Performs multiplication and writes the resulting value into a destination register. For
`.f16x2` and `.bf16x2` instruction type, forms input vectors by half word values from
source operands. Half-word operands are then multiplied in parallel to produce `.f16x2`
or `.bf16x2` result in destination."

**One element** is the multiplication of `Instructions/Mul.lean` in the format of the
element: the exact product of the two values, rounded once to nearest, with `.ftz` the
inputs and the result flushed and with `.sat` the result clamped to `[0, 1]`
(`Mul.valueOf`). A packed type has two elements, element 0 in the low 16 bits, each
computed on its own; the results are written as one value, and a NaN in an element is one
question to the oracle for the whole value (`writeFloats`,
`Instructions/AddHalf.lean`).

**Without `.rn`**, and without `.sat`, the instruction leaves its exact products with the
destination register, one for each element, under the mark of its type and of `.ftz`
(`kept`). A half-precision `add` without `.rn`, of the same type and with `.ftz` or
without as this instruction, uses them where the assembler chose to fuse, each element
with its own product (`Instructions/AddHalf.lean`, `fusedSum`). That is what `ptxas` does
with its optimizer on, for the four types (`scripts/probes/fusion-packed.py`): both
elements are fused or none; `.sat` on the multiplication, `.rn` on either instruction, or
`.ftz` on one of the two only prevents it; the fused sum uses the exact product also where
a `mul.ftz` on its own gives zero. Without the optimizer nothing is fused.

**Registers, version and target** are as for half-precision `add`: `.f16` or `.b16`
registers for `.f16`, `.b32` or `.f16x2` registers for `.f16x2`, `.b16` for `.bf16` and
`.b32` for `.bf16x2`; the `.f16` forms need half-precision arithmetic (`halfFeature`,
`sm_53`), and "`mul{.rnd}.bf16` and `mul{.rnd}.bf16x2` introduced in PTX ISA version 7.8"
require "`sm_90` or higher" and name the features `mul.bf16` and `mul.bf16x2`.

Follows `ptxas` where it is narrower than the text of the spec: a special register is not
a source, the bit bucket is not a destination, and a constant is not a source. Stricter
than `ptxas`, which accepts `.sat` twice. A modifier that is no rounding mode, `.ftz`,
`.sat` or the type is invalid: `.hi`, `.lo` and `.wide` are for the integer types, and
the instruction has no `.cc`.

A component of a vector register as destination is not defined, as for the other
arithmetic instructions (`docs/deviations.md`, D1 and D2): it was not compared with the
device.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/MulHalf.lean`); the values of the four types, with
`.ftz` and `.sat`, against an RTX 5090 with the module assembled by `ptxas -O0`
(`Tests/Instructions/MulHalfGpu.lean`); kernels with a `mul` and an `add` under each
choice of the assembler, with the results that device gave with the optimizer off and on
(`Tests/Instructions/MulHalf.lean`); the program on random programs
(`lake exe instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MulHalf

/-- `mul.t dst, a, b`, with `.ftz` and `.sat` if set. `rounded` says that the instruction
names its rounding mode, which is `.rn`; without it the mode is to nearest too, and a
later addition may be fused with the multiplication. -/
structure Form where
  rounded : Bool
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The types of half-precision `mul`. -/
def types : List DataType := [.f16, .f16x2, .bf16, .bf16x2]

def typeNames : List String := ["f16", "f16x2", "bf16", "bf16x2"]

/-- The types of the 16-bit format with 8 exponent bits. They have no `.ftz` and no
`.sat`, and are from PTX 7.8. -/
def brain (t : DataType) : Bool := t == .bf16 || t == .bf16x2

/-- A `mul` is one of this file's: it names one type, and that is a half-precision one,
whatever its other modifiers are. -/
def claims (i : LInstr) : Bool :=
  match Mul.typeMods i with
  | [name] => typeNames.contains name
  | _      => false

/-- The operands of the form can be read and written with its type, which is one of the
four, and `.ftz` and `.sat` go with it. -/
def Form.typed (f : Form) : Bool :=
  types.contains f.t && !(brain f.t && (f.ftz || f.sat)) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let rnds := i.mods.filterMap (Mul.roundings.lookup ·)
  let has (m : String) : Bool := i.mods.contains m
  if Mul.flags.any fun m => (i.mods.filter (· == m)).length > 1 then
    invalid "mul: a modifier twice"
  else if rnds.length > 1 then invalid "mul: more than one rounding modifier"
  else if !(Mul.strayMods i).isEmpty then
    invalid "mul: a modifier that does not go with a half-precision type"
  else if rnds.any (· != .rn) then invalid "mul: .rn is the only rounding mode in half precision"
  else
    match Mul.typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "mul: not a type"
      | some t =>
        if !types.contains t then invalid "mul: a type the instruction does not have"
        else if brain t && (has "ftz" || has "sat") then
          invalid "mul: .ftz and .sat do not go with .bf16 and .bf16x2"
        else if !([dst, a, b].all isRegister && Sem.canWrite t dst && Sem.canRead t a &&
            Sem.canRead t b) then
          invalid "mul: an operand does not fit the type"
        else if !Sem.guardSafe dst then
          unsupported "mul: a component of a vector register as destination"
        else .ok ⟨!rnds.isEmpty, has "ftz", has "sat", t, dst, a, b⟩
    | _, _ => invalid "mul: one type and three operands, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `mul.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"mul.bf16"⟩

/-- The feature of `mul.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"mul.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
For `.f16` and `.f16x2` that is half-precision arithmetic (`halfFeature`, `sm_53`); for
the `.bf16` types the form has a feature of its own. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [halfFeature])

/-- The values of a form for the bits of its two operands, one for each element, element
0 first: the product of the two elements, rounded to nearest; with `ftz` the inputs and
the result flushed, with `sat` the result clamped. A NaN stands for whichever NaN the
oracle chooses. -/
def values (f : Form) (a b : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).map fun i =>
      Mul.valueOf fmt .rn f.ftz f.sat (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))
  | none => []

/-- The exact products of the elements, element 0 first; with `ftz` the inputs flushed. -/
def products (f : Form) (a b : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).map fun i =>
      Mul.exactOf fmt f.ftz (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))
  | none => []

/-- What the destination holds besides its bits after the instruction: the exact products
of the elements, under the mark of the type and of `.ftz`, if the instruction has no
`.rn` and no `.sat`; nothing otherwise. -/
def kept (f : Form) (a b : BitVec f.t.width) : Option Exact :=
  if !f.rounded && !f.sat && (formatOf f.t).isSome then
    some ⟨products f a b, fusionTag f.t f.ftz⟩
  else none

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (writeFloats f.t f.dst (values f a b)).bind fun _ =>
      (Sem.keep f.dst (kept f a b)).bind fun _ => Prog.pure Control.next

/-- A form has a value for each element of its type. -/
theorem length_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) : (values f a b).length = f.t.count := by
  simp [values, hf]

/-- And an exact product for each element. -/
theorem length_products (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) : (products f a b).length = f.t.count := by
  simp [products, hf]

/-- The value of element `i`. -/
theorem getElem?_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    (values f a b)[i]? =
      some (Mul.valueOf fmt .rn f.ftz f.sat (fmt.decode (f.t.lane a i))
        (fmt.decode (f.t.lane b i))) := by
  simp [values, hf, hi]

/-- The exact product of element `i`. -/
theorem getElem?_products (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    (products f a b)[i]? =
      some (Mul.exactOf fmt f.ftz (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))) := by
  simp [products, hf, hi]

/-- The value of an element is its exact product, rounded once; with `ftz` flushed, with
`sat` clamped. So what an addition is fused with is what this instruction rounded. -/
theorem valueOf_eq_round (fmt : FloatFormat) (ftz sat : Bool) (a b : FVal) :
    Mul.valueOf fmt .rn ftz sat a b =
      (let r := roundFtz fmt .rn ftz (Mul.exactOf fmt ftz a b); if sat then saturate r else r) :=
  rfl

/-- A form with `.rn` leaves nothing with its destination. -/
theorem kept_of_rounded (f : Form) (a b : BitVec f.t.width) (h : f.rounded = true) :
    kept f a b = none := by
  simp [kept, h]

/-- Nor does a form with `.sat`. -/
theorem kept_of_sat (f : Form) (a b : BitVec f.t.width) (h : f.sat = true) :
    kept f a b = none := by
  simp [kept, h]

/-- A form without `.rn` and without `.sat` leaves its exact products, which an addition
of the same type, with `.ftz` or without as this instruction, finds element by element. -/
theorem usable_kept (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (hr : f.rounded = false) (hs : f.sat = false) (a b : BitVec f.t.width) {i : Nat}
    (hi : i < f.t.count) :
    usable (fusionTag f.t f.ftz) (kept f a b) i =
      some (Mul.exactOf fmt f.ftz (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))) := by
  have hk : kept f a b = some ⟨products f a b, fusionTag f.t f.ftz⟩ := by
    simp [kept, hr, hs, hf]
  rw [hk]
  simp only [usable, Option.filter, beq_self_eq_true, ↓reduceIte, Option.bind_some,
    Exact.lane?]
  exact getElem?_products f hf a b hi

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The values are `values f x y` for the bits of the two operands. If none of them is a NaN
they are written as their encodings side by side; that they have encodings is a
hypothesis here. If one is a NaN the bits are the answer of the oracle. After the write
the destination holds `kept f x y`: the exact products, for a form without `.rn` and
without `.sat`. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `mul` does, for results none of which is a NaN.** If the sources read as `x`
and `y`, the destination can be written, and the values have the encodings `ns`, the
program has one behaviour: the destination is set to the encodings side by side and holds
`kept f x y`, nothing else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ns : List Nat} (hf : formatOf f.t = some fmt) (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (values f x y).any (·.isNaN) = false)
    (hn : (values f x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.keepIn id f.dst (kept f x y)
        (Interp.setDest id f.t f.dst (packed f.t ns) s))) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind,
    behaves_writeFloats_bind hf (length_values f hf x y) hv hn hw, (hw.keeps _).behaves_bind]
  exact Interp.behaves_pure _ _

/-- **What `mul` does, with a NaN among the results.** The oracle is asked for the bits;
if in its answer every element is a result for its value, the destination is set to the
answer and holds `kept f x y`, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : (values f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y) bits = true) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.keepIn id f.dst (kept f x y)
        (Interp.setDest id f.t f.dst bits s'))) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind,
    behaves_writeFloats_nan_bind hf (length_values f hf x y) hv hask hfit hw,
    ((hw.of_ask hask).keeps _).behaves_bind]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hv : (values f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  exact not_behaves_writeFloats_nan_bind hf (length_values f hf x y) hv hask hfit _ out

end Laws

end MulHalf

end Instructions

end PTX
