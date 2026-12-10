module

public import PTXLean.Instructions.AddFloat
public import PTXLean.Instructions.Half

/-!
# `add`, half precision (9.7.4.1)

```
add{.rnd}{.ftz}{.sat}.f16   d, a, b;
add{.rnd}{.ftz}{.sat}.f16x2 d, a, b;
add{.rnd}.bf16   d, a, b;
add{.rnd}.bf16x2 d, a, b;

.rnd = { .rn };
```

| Form | | How it was checked |
|---|---|---|
| `add{.rn}{.ftz}{.sat}.f16`: the eight forms (`Form`) | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on every one of the 2^32 pairs of operands, against a reference in C (`scripts/probes/add-half-exhaustive.c`, run by hand); each form on the same 273 pairs and more for operands and destinations (`scripts/probes/add-half.py`), the results recorded in `Tests/Instructions/AddHalfVectors.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `add{.rn}{.ftz}{.sat}.f16x2`: eight forms | defined | the same: in the exhaustive run every pair in element 0 and in element 1, each beside another pair in the other element; in the probe the 273 pairs in each element, the two elements with different pairs, and a grid of ten kinds of result in element 0 against the ten in element 1 (a NaN from a quiet, a signalling, a negative NaN operand and from infinities of opposite signs; an exact, a rounded, an overflowing, a subnormal, a zero sum, a sum above 1) |
| `add{.rn}.bf16`, `add{.rn}.bf16x2`: four forms (PTX 7.8, `sm_90`) | defined | the same, on 273 pairs of the format with 8 exponent bits |
| sources: registers of the types the section gives (`.f16` and `.b16` for `.f16`; `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for six forms of `.f16` and of `.f16x2` (`add.rn`, `add.ftz`, `add.sat`, `add.rn.sat`, `add.ftz.sat`, `add.rn.ftz.sat`) and two of `.bf16` and of `.bf16x2` (with `.rn` and without): each register type as each source and as the destination, components of `.v2` and `.v4` registers of each element type as sources; random programs (`.b16` and `.b32` registers, components of a `.v4 .b32` register as sources of the packed types) |
| a component of a vector register as destination, without a guard, and for `.f16` and `.f16x2` without `.sat` | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4` register, of each element type, for the eight of those sixteen forms that have no `.sat`; random programs (the packed types) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not; random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for the four types and each element type |
| `add.sat.f16` and `add.sat.f16x2` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2, as for `add.sat.f32`) | the probe records it, with `.rn`, `.ftz`, both and neither, for `.f16` and `.f16x2`, with `.x` and `.y` of a `.v2` register and `.w` of a `.v4` register |
| `.ftz` or `.sat` with `.bf16` or `.bf16x2`; a rounding modifier other than `.rn`; `.rn` or `.ftz` twice; `.cc`; `.satfinite`; a constant as a source; a register of another type (`.u16`, `.s16`, `.f32`, `.b32`, `.f16x2` for `.f16`; `.f16`, `.u16`, `.b32`, `.f16x2` for `.bf16`; `.u32`, `.f32`, `.b64`, `.b16`, `.f16` for `.f16x2`; `.f16x2`, `.u32`, `.b64`, `.f16` for `.bf16x2`), or a component of a vector register of another type | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`; the cases `addh-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as the second source and as the destination); of constants it rejects a `0f`, a `0d`, a decimal, an integer and a hexadecimal one for each of the four types (twenty cases) |
| an `.f16x2` register as an operand of `.f16x2`, or a component of a `.v2` or `.v4 .f16x2` register | invalid (`STRICTER`) | `ptxas` takes it; the section says the operands of `.f16x2` "have `.b32` type" (review round 1, finding 1; the pilot accepted it). The probe records what the device gives (`add-half.py`, `strict`): as with a `.b32` register, the section's sum where the instruction has no `.sat` or the destination is not a component, D1's value of `v.x` in another component under a guard that does not hold, and D2's unclamped sum with `.sat`, a component as destination and no guard. There is no `.bf16` or `.bf16x2` register type |
| the modifiers in another order than the syntax's, `.rnd`, `.ftz`, `.sat`, the type | invalid (`STRICTER`) | `ptxas` accepts every order that was tried (`units/9.7.4.1.marks`); the model follows the syntax of the section, as the single-precision `add` does |
| `.sat` twice; `.pred` as a modifier; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not (`units/9.7.4.1.marks`) |
| a special register as a source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

"Performs addition and writes the resulting value into a destination register. For
`.f16x2` and `.bf16x2` instruction type, forms input vectors by half word values from source
operands. Half-word operands are then added in parallel to produce `.f16x2` or `.bf16x2`
result in destination."

**One element** is the addition of `Instructions/AddFloat.lean` in the format of the
element, binary16 for `.f16` and `.f16x2` and the 16-bit format with 8 exponent bits for
`.bf16` and `.bf16x2`: the exact sum of the two values, rounded once to nearest, a tie to
even, with `.ftz` the inputs and the result flushed and with `.sat` the result clamped to
`[0, 1]` (`AddFloat.valueOf`).

**A packed type** has two elements, element 0 in the low 16 bits (`a[0:15]` in the spec).
The instruction takes its operands apart, adds element by element (`Half.lanes`), and
writes the results as one value (`values`, `writeFloats`). An element does not depend on
the other one. The scalar types go the same way, with one element.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero"; a result is
flushed if it is below the smallest normal number after rounding with an unbounded exponent
(`roundFtz`, as for single precision). For `add` the two readings are one: a sum of two
numbers of the format is a multiple of the smallest subnormal number, so below the smallest
normal number it is exact, and no sum rounds up to the smallest normal number from below.
On the device, at the boundary (the probe): `0x0400 + 0x8001` is the largest subnormal
number, `0x03ff`, and with `.ftz` `0x0400`, the subnormal operand being a zero;
`0x0800 + 0x8401` is `0x03ff` too, and with `.ftz` `+0`, the result being flushed (`-0` in
the other sign); `0x03ff + 0x0001` is the smallest normal number, `0x0400`, and with `.ftz`
`+0`, both operands being flushed. The exhaustive run has every pair.

**`.sat`** "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN,
`-0` and every negative result are `+0`, a result above 1 is 1; with `.ftz` the result is
flushed first (`saturate`). There is no NaN with `.sat`, and nothing is asked.

**A NaN** in an element is asked of the oracle, once for the instruction: its answer is
the whole value, in which that element is some NaN and the other one, if it is not a NaN,
is the encoding of its sum (`fitsValues`). "Half-precision instructions return an
unspecified NaN" (9.7.4). On an RTX 5090 the NaN is `0x7fff`, in both formats and in each
element, whatever the other element is: so in every one of the 1,564 NaN elements of the
probe, the grid of the packed types among them, and in every NaN element of the
exhaustive run (`add-half-exhaustive.c` counts them).

**Without `.rn`** the instruction "may be optimized aggressively by the code optimizer.
In particular, `mul`/`add` sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions", as the single-precision one: the assembler has a choice
at the instruction, and where it chose to fuse and the operand holds the exact products a
multiplication of the same type left there, each element rounds its product plus the
other operand (`fused`, `fusedSum`). The choice is one for both elements, which is what
`ptxas` does (`scripts/probes/fusion-packed.py`). The launch lists the choices the
assembler may make at the instruction; where it lists several, the oracle says which
each time the instruction runs (`behaves_exec_asked`), as for the single-precision `add`.
The products are those of a half-precision `mul` without `.rn`
(`Instructions/MulHalf.lean`); an operand that holds the product of a `mul.f32`, or of a
`mul` of the other half-precision format, is not fused: the mark of a product names its
type (`fusionTag`). With `.rn` nothing is fused.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1), and then
nothing is fused: the assembler's choice is 0 everywhere (`fused_zero`).
`scripts/probes/fusion-packed.py` runs 24 programs at `-O0` and at `-O3`, 23 of them with a
fused and an unfused result that differ (in `f16x2-tiny` the products are exact, so both
choices give the same): at `-O0` none is fused; at `-O3`, which is not the model's,
`ptxas` fuses a `mul` and an `add` without `.rn` of the same type, in both elements, for
the four types, and not with `.rn` on either, with `.sat` on the `mul`, or with `.ftz` on
one of the two only (an observation; the model takes from it only that the choice is one
for the instruction). The probe `add-half.py` gives the same at `-O3` as at `-O0` on all of
its cases.

**Versions and targets.** "Introduced in PTX ISA version 4.2" and "Requires `sm_53` or
higher": that is more than the type `.f16` needs, which a register can have on any target,
so the `.f16` and `.f16x2` forms name a feature for it, the one `ptxas` has for
half-precision arithmetic (`halfFeature`, PTX 4.2, `sm_53`). "`add{.rnd}.bf16` and
`add{.rnd}.bf16x2` introduced in PTX ISA version 7.8" and require "`sm_90` or higher";
those forms name the features `add.bf16` and `add.bf16x2`, as `ptxas` calls them (PTX 7.8,
`sm_90`). `ptxas` agrees on 18 versions and 9 targets (`scripts/probes/gating.py`: PTX 6.3
to 9.2; `sm_75`, `sm_80`, `sm_90`, `sm_90a`, `sm_100`, `sm_100f`, `sm_120`, `sm_120f`,
`sm_120a`; the cases `add-f16`, `add-f16x2`, `add-bf16`, `add-bf16x2`): the `.bf16` forms
are rejected before PTX 7.8 and on `sm_80`, the `.f16` forms are taken on each. `sm_53`
itself, and PTX 4.2, are below what this `ptxas` takes with the targets it has: the
assembler cases `addh-f16-target` and `addh-f16-target-53` ask it on a module of PTX 7.0
for `sm_52` and `sm_53`, which it checks without assembling.

The forms of 9.7.4.1 have one half-precision type; the instruction set sends an `add` here
when it names one of the four (`claims`). Mixed-precision `add` (9.7.5.1,
`Instructions/AddMixed.lean`) names two types.

What the half-precision instructions share is in `Instructions/Half.lean`: the types, the
order of the modifiers, the operands, the refusals of a component as destination, the
values element by element.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AddHalf

/-- `add.t dst, a, b`, with `.ftz` and `.sat` if set. `rounded` says that the instruction
names its rounding mode, which is `.rn`; without it the mode is to nearest too, and the
assembler may fuse the addition with a multiplication. -/
structure Form where
  rounded : Bool
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- An `add` is one of this file's: it names one type, and that is a half-precision
one. -/
def claims (i : LInstr) : Bool :=
  match AddFloat.typeMods i with
  | [name] => Half.typeNames.contains name
  | _      => false

/-- The operands of the form can be read and written with its type, which is one of the
four, and `.ftz` and `.sat` go with it. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && (f.ftz || f.sat)) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined.

The modifiers are those of `{.rnd}{.ftz}{.sat}` in that order, each once (`Half.modifiers`).
A component of a vector register as destination is defined without a guard, and for the
`.f16` types without `.sat`: under a guard that does not hold the device writes the first
component into the second, third or fourth (`docs/deviations.md`, D1), and `add.sat.f16`
and `add.sat.f16x2` to a component without a guard do not clamp (D2). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  if has "cc" then invalid "add: .cc does not go with a floating-point type"
  else if has "satfinite" then invalid "add: .satfinite goes with the alternate formats only"
  else
    (Half.modifiers "add" i.mods).bind fun rounded =>
    match AddFloat.typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "add: not a type"
      | some t =>
        if !Half.types.contains t then invalid "add: a type the instruction does not have"
        else if Half.brain t && (has "ftz" || has "sat") then
          invalid "add: .ftz and .sat do not go with .bf16 and .bf16x2"
        else if !Half.registersFit t dst [a, b] then
          invalid "add: an operand does not fit the type"
        else
          match Half.componentRefusal "add" i.guarded (has "sat") dst with
          | some why => unsupported why
          | none     => .ok ⟨rounded, has "ftz", has "sat", t, dst, a, b⟩
    | _, _ => invalid "add: one type and three operands, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `add.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"add.bf16"⟩

/-- The feature of `add.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"add.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
For `.f16` and `.f16x2` that is half-precision arithmetic (`halfFeature`, `sm_53`); for
the `.bf16` types the form has a feature of its own. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [halfFeature])

/-- The values of a form for the bits of its two operands, one for each element, element
0 first: the sum of the two elements, rounded to nearest; with `ftz` the inputs and the
result flushed, with `sat` the result clamped. A NaN stands for whichever NaN the oracle
chooses. -/
def values (f : Form) (a b : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt => Half.lanes f.t fmt (fun _ => AddFloat.valueOf fmt .rn f.ftz f.sat) a b
  | none => []

/-- The values of a form without `.rn`, for the bits of its operands, what they hold
besides their bits, and the assembler's choice: for each element the sum `fusedSum`
gives, rounded to nearest; with `ftz` the result flushed, with `sat` clamped. -/
def fused (f : Form) (choice : Nat) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    List FVal :=
  match formatOf f.t with
  | some fmt =>
    Half.lanes f.t fmt (fun i x y =>
      let r := roundFtz fmt .rn f.ftz (fusedSum fmt f.ftz (fusionTag f.t f.ftz) choice ea eb i x y)
      if f.sat then saturate r else r) a b
  | none => []

/-- Write the results for two operands. A form with `.rn` writes its values. One without
asks what its operands hold and what the assembler chose, and writes the values that
gives. -/
def result (f : Form) (a b : BitVec f.t.width) : Prog Eff Unit :=
  if f.rounded then writeFloats f.t f.dst (values f a b)
  else
    (Sem.exactAt f.a).bind fun ea => (Sem.exactAt f.b).bind fun eb =>
      Sem.choice.bind fun k => writeFloats f.t f.dst (fused f k ea eb a b)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (result f a b).bind fun _ => Prog.pure Control.next

/-- Where the assembler chose no fusion, a form without `.rn` has the values of the
addition rounded to nearest. -/
theorem fused_zero (f : Form) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    fused f 0 ea eb a b = values f a b := by
  unfold fused values
  split
  · exact Half.lanes_congr _ _ _ _ fun i x y => by
      simp only [fusedSum_plain, AddFloat.valueOf]; rfl
  · rfl

/-- A form has a value for each element of its type. -/
theorem length_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) : (values f a b).length = f.t.count := by
  simp only [values, hf]; exact Half.length_lanes _ _ _ _ _

/-- So has a form without `.rn`, under every choice. -/
theorem length_fused (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (k : Nat) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    (fused f k ea eb a b).length = f.t.count := by
  simp only [fused, hf]; exact Half.length_lanes _ _ _ _ _

/-- The value of element `i`. -/
theorem getElem?_values (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    (values f a b)[i]? =
      some (AddFloat.valueOf fmt .rn f.ftz f.sat (fmt.decode (f.t.lane a i))
        (fmt.decode (f.t.lane b i))) := by
  simp only [values, hf]; exact Half.getElem?_lanes _ _ _ _ _ hi

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The values are `values f x y` for the bits of the two operands. If none of them is a NaN
they are written as their encodings side by side (`packed`); that they have encodings is
a hypothesis here. If one is a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `add.rn` does, for results none of which is a NaN.** If the sources read as `x`
and `y`, the destination can be written, and the values have the encodings `ns`, the
program has one behaviour: the destination is set to the encodings side by side, nothing
else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ns : List Nat} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x)
    (hb : Interp.Reads d id f.t f.b s y) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (values f x y).any (·.isNaN) = false)
    (hn : (values f x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloats_bind hf (length_values f hf x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add.rn` does, with a NaN among the results.** The oracle is asked for the
bits; if in its answer every element is a result for its value, the program has one
behaviour: the destination is set to the answer, the answer is used up, and control goes
on. -/
theorem behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : (values f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  rw [behaves_writeFloats_nan_bind hf (length_values f hf x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hr : f.rounded = true) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hv : (values f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values f x y) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, ↓reduceIte]
  exact not_behaves_writeFloats_nan_bind hf (length_values f hf x y) hv hask hfit _ out

/-- **What `add` without `.rn` does, for results none of which is a NaN.** If the sources
read as `x` and `y` and hold `ea` and `eb` besides their bits, the assembler's choice at
the instruction is `k`, the destination can be written, and the values `fused` gives have
the encodings `ns`, the program has one behaviour: the destination is set to the encodings
side by side, nothing else changes, and control goes on. -/
theorem behaves_exec_fused {s : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ea eb : Option Exact} {k : Nat} {ns : List Nat} (hr : f.rounded = false)
    (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = false)
    (hn : (fused f k ea eb x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloats_bind hf (length_fused f hf k ea eb x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What `add` without `.rn` does, with a NaN among the results.** The oracle is asked
for the bits; if in its answer every element is a result for its value, the destination
is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_fused_nan {s s' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} {ea eb : Option Exact} {k : Nat} (hr : f.rounded = false)
    (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hk : Interp.Chooses d id s k) (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (fused f k ea eb x y) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hk.behaves_bind,
    behaves_writeFloats_nan_bind hf (length_fused f hf k ea eb x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-! ### Where the assembler has several choices

As for the single-precision `add`: the oracle says which of the choices the launch lists
the assembler made, each time the instruction runs, one choice for both elements. That
answer comes before the one for a NaN. -/

/-- **What `add` without `.rn` does where the launch lists several choices, for results
none of which is a NaN.** If the next answer of the oracle is the place `i` in the list,
the choice `k` is the one at that place: the destination is set to the encodings of the
values `fused` gives for `k`, the answer is used up, and control goes on. -/
theorem behaves_exec_asked {s s' : Exec} (f : Form) {fmt : FloatFormat} {x y : BitVec f.t.width}
    {ea eb : Option Exact} {cs : List Nat} {i : (Code.below cs.length).type} {k : Nat}
    {ns : List Nat} (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = false)
    (hn : (fused f k ea eb x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s')) := by
  subst hk
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloats_bind hf (length_fused f hf _ ea eb x y) hv hn (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

/-- **The same with a NaN among the results.** The oracle is asked twice: for the choice,
and then for the bits; if in the second answer every element is a result for its value,
the destination is set to it. -/
theorem behaves_exec_asked_nan {s s' s'' : Exec} (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} {ea eb : Option Exact} {cs : List Nat}
    {i : (Code.below cs.length).type} {k : Nat}
    (hr : f.rounded = false) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hea : Interp.Holds d id f.a s ea) (heb : Interp.Holds d id f.b s eb)
    (hc : Interp.Allows d id s cs) (h2 : 2 ≤ cs.length)
    (hask : Interp.ask (.below cs.length) s = .ok (i, s'))
    (hk : k = cs.getD ((Code.below cs.length).toNat i) 0)
    (hw : Interp.Writes d id f.t f.dst s)
    (hv : (fused f k ea eb x y).any (·.isNaN) = true)
    (hask' : Interp.ask (.bits f.t.width) s' = .ok (bits, s''))
    (hfit : fitsValues f.t fmt (fused f k ea eb x y) bits = true) :
    Interp.Behaves d id (exec f) s (.ok (.next, Interp.setDest id f.t f.dst bits s'')) := by
  subst hk
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  unfold result
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
  rw [hea.behaves_bind, heb.behaves_bind, hc.behaves_choice_bind h2 hask,
    behaves_writeFloats_nan_bind hf (length_fused f hf _ ea eb x y) hv hask' hfit
      (hw.of_ask hask)]
  exact Interp.behaves_pure _ _

end Laws

/-! ## The scalar types

A scalar type has one element, which is the whole value: what is written is the encoding
of the one result, and what is read is the operand. -/

/-- One encoding, written as a value of 16 bits, is that encoding. -/
theorem packed_f16 (n : Nat) : packed DataType.f16 [n] = BitVec.ofNat 16 n := by
  show Bits.pack 16 16 (fun i => BitVec.ofNat 16 ([n].getD i 0)) = BitVec.ofNat 16 n
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_pack]
  simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, hj]

theorem packed_bf16 (n : Nat) : packed DataType.bf16 [n] = BitVec.ofNat 16 n := by
  show Bits.pack 16 16 (fun i => BitVec.ofNat 16 ([n].getD i 0)) = BitVec.ofNat 16 n
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_pack]
  simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, hj]

/-- The one element of a 16-bit value is the value. -/
theorem lane_f16 (v : BitVec DataType.f16.width) : DataType.f16.lane v 0 = v := by
  show Bits.lane 16 16 (v : BitVec 16) 0 = v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_lane]
  simp [hj]
  rfl

theorem lane_bf16 (v : BitVec DataType.bf16.width) : DataType.bf16.lane v 0 = v := by
  show Bits.lane 16 16 (v : BitVec 16) 0 = v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Bits.getLsbD_lane]
  simp [hj]
  rfl

end AddHalf

end Instructions

end PTX
