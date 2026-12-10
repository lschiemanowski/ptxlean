module

public import PTXLean.Instructions.SubFloat
public import PTXLean.Instructions.Half

/-!
# `sub`, half precision (9.7.4.2)

```
sub{.rnd}{.ftz}{.sat}.f16   d, a, b;
sub{.rnd}{.ftz}{.sat}.f16x2 d, a, b;
sub{.rnd}.bf16   d, a, b;
sub{.rnd}.bf16x2 d, a, b;

.rnd = { .rn };
```

| Form | | How it was checked |
|---|---|---|
| `sub{.rn}{.ftz}{.sat}.f16`: the eight forms (`Form`) | defined | against an RTX 5090, with the module assembled by `ptxas -O0`: each form on every one of the 2^32 pairs of operands, against a reference in C (`scripts/probes/sub-half-exhaustive.c`, run by hand); each form on 274 pairs and more for operands and destinations (`scripts/probes/sub-half.py`), the results recorded in `Tests/Instructions/SubHalfVectors.lean` and checked there by the kernel; in random programs (`lake exe instrfuzz`) |
| `sub{.rn}{.ftz}{.sat}.f16x2`: eight forms | defined | the same: in the exhaustive run every pair in element 0 and in element 1, each beside another pair in the other element; in the probe the 274 pairs in each element, the two elements with different pairs, and a grid of ten kinds of result in element 0 against the ten in element 1 (a NaN from a quiet, a signalling, a negative NaN operand and from an infinity minus itself; an exact, a rounded, an overflowing, a subnormal, a zero difference, one above 1) |
| `sub{.rn}.bf16`, `sub{.rn}.bf16x2`: four forms (PTX 7.8, `sm_90`) | defined | the same, on 274 pairs of the format with 8 exponent bits |
| sources: registers of the types the section gives (`.f16` and `.b16` for `.f16`; `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), components of vector registers of those types | defined | the probe, for each of the twenty forms: each register type as each source and as the destination, components of `.v2` and `.v4` registers of each element type as sources; random programs (`.b16` and `.b32` registers, components of a `.v4 .b32` register as sources of the packed types) |
| one register as both sources, `x - x` | defined | the probe, for each of the twenty forms: a number, `-0`, both infinities, a NaN, a subnormal number; random programs |
| a component of a vector register as destination, without a guard, and for `.f16` and `.f16x2` without `.sat` | defined | the probe: `.x` and `.y` of a `.v2` register, `.z` and `.w` of a `.v4` register, of each element type, for each of the twelve forms that have no `.sat`; random programs (the packed types) |
| a guard, with a register as destination | defined (the guard is the core's) | the probe, a guard that holds and one that does not, for each of the twenty forms (the cases with a guard that holds are recorded in `SubHalfVectors.lean`; those with one that does not, where nothing runs, the probe compares with the section only); random programs |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the second, third or fourth (`docs/deviations.md`, D1); the first keeps its value and is refused with the others | the probe records it, for each of the twenty forms and each element type |
| `sub.sat.f16` and `sub.sat.f16x2` with a component of a vector register as destination, without a guard | **refused** (`unsupported`): the device does not clamp there, not even a NaN (D2, as for `add.sat.f16`) | the probe records it, for each of the eight forms with `.sat` (`.rn`, `.ftz`, both and neither, for `.f16` and `.f16x2`), with `.x` and `.y` of a `.v2` register and `.w` of a `.v4` register of each element type, on ten pairs of operands, and `.z` of a `.v4` on one |
| `.ftz` or `.sat` with `.bf16` or `.bf16x2`; a rounding modifier other than `.rn`; `.rn` or `.ftz` twice; `.cc`; `.satfinite`; a second type that is not a form of mixed-precision `sub` (`sub.f16.s32`, `sub.f16.f16`, `sub.f16x2.u32`, `sub.s16.f16`, `sub.f32.f16x2`); a constant as a source; a register of another type, or a component of a vector register of another type | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`; for `.ftz` and `.sat` with the `.bf16` types the cases `subh-bf16-ftz`, `subh-bf16-sat`, `subh-bf16x2-ftz` and `subh-bf16x2-sat`; the cases `subh-m-*` are the whole matrix of a declared `.f16`, `.b16`, `.u16`, `.b32`, `.f16x2`, `.b64` register and of a component of a `.v2` register of `.f16`, `.b16`, `.b32`, `.f16x2`, `.b64`, `.u32` against the four types, as the second source and as the destination); of constants it rejects a `0f`, a `0d`, a decimal, an integer and a hexadecimal one for each of the four types (twenty cases) |
| the types of a form of mixed-precision `sub` (9.7.5.2: `.f32.f16`, `.f32.bf16`, and from PTX 9.4 `.f32x2.f16x2.f32x2`, `.f32x2.bf16x2.f32x2`, `.f16x2.f32x2.f32x2`, `.bf16x2.f32x2.f32x2`), with any modifiers and operands | not this file's: not defined yet, for the unit of 9.7.5.2 (`claims`, `mixedTypes`) | examples in `Tests/Instructions/SubHalf.lean` (`subh-mixed-packed-*`, `subh-mixed-shape-operands`); this `ptxas` (PTX 9.2) rejects the packed ones, which are of PTX 9.4 |
| an `.f16x2` register as an operand of `.f16x2`, or a component of a `.v2` or `.v4 .f16x2` register | invalid (`STRICTER`) | `ptxas` takes it; the section says the operands of `.f16x2` "have `.b32` type", as 9.7.4.1 does. The probe records what the device gives (`sub-half.py`, `strict`, 280 cases): as with a `.b32` register, the section's difference where the instruction has no `.sat` or the destination is not a component, D1's value of `v.x` in another component under a guard that does not hold, and D2's unclamped difference with `.sat`, a component as destination and no guard. There is no `.bf16` or `.bf16x2` register type |
| the modifiers in another order than the syntax's, `.rnd`, `.ftz`, `.sat`, the type | invalid (`STRICTER`) | `ptxas` accepts every order that was tried (`units/9.7.4.2.marks`); the model follows the syntax of the section, as half-precision `add` does |
| `.sat` twice; `.pred` as a modifier; the name of a device function or of the kernel as a source | invalid (`STRICTER`) | `ptxas` accepts them; the syntax of the section and 6.4.4 do not (`units/9.7.4.2.marks`) |
| a special register as a source | invalid | the spec says it: special registers are read by `mov` or `cvt`; `ptxas` rejects it |
| the bit bucket as destination | invalid | `ptxas` is narrower than the text here, and the model follows it |

"Performs subtraction and writes the resulting value into a destination register. For
`.f16x2` and `.bf16x2` instruction type, forms input vectors by half word values from source
operands. Half-word operands are then subtracted in parallel to produce `.f16x2` or
`.bf16x2` result in destination."

**What the section says that 9.7.4.1 does not.** Sentence by sentence the section is that
of half-precision `add` (9.7.4.1, `Instructions/AddHalf.lean`) with "subtract" for "add"
and `-` for `+`: the same syntax with the same modifiers (`.rn` the only rounding modifier,
`.ftz` and `.sat` for the `.f16` types only); the same list of operand types ("For `.f16`
instruction type, operands `d`, `a` and `b` have `.f16` or `.b16` type. For `.f16x2`
instruction type, operands `d`, `a` and `b` have `.b32` type. For `.bf16` instruction type,
operands `d`, `a`, `b` have `.b16` type. For `.bf16x2` instruction type, operands `d`, `a`,
`b` have `.b32` type"), so `Half.registersFit` decides as for `add`, with nothing added to
`Instructions/Half.lean`; the same versions and targets (PTX 4.2 and `sm_53`; the `.bf16`
forms PTX 7.8 and `sm_90`); the same sentence on fusion, with "`mul`/`sub` sequences" for
"`mul`/`add` sequences". The examples differ (one more comment line). Nothing else.

**One element** is the subtraction of `Instructions/SubFloat.lean` in the format of the
element, binary16 for `.f16` and `.f16x2` and the 16-bit format with 8 exponent bits for
`.bf16` and `.bf16x2`: the exact difference of the two values, rounded once to nearest, a
tie to even, with `.ftz` the inputs and the result flushed and with `.sat` the result
clamped to `[0, 1]` (`SubFloat.valueOf` with `.rn`). So `x - x` is `+0`, `(+0) - (-0)` is
`+0` and `(-0) - (+0)` is `-0`, and an infinity minus an infinity of the same sign is a NaN.

**A packed type** has two elements, element 0 in the low 16 bits (`a[0:15]` in the spec).
The instruction takes its operands apart, subtracts element by element (`Half.lanes`), and
writes the results as one value (`values`, `writeFloats`). An element does not depend on
the other one. The scalar types go the same way, with one element.

**`.ftz`** "flushes subnormal inputs and results to sign-preserving zero"; a result is
flushed if it is below the smallest normal number after rounding with an unbounded exponent
(`roundFtz`, as for single precision). A difference of two numbers of the format is a
multiple of the smallest subnormal number, so below the smallest normal number it is exact,
and the two readings are one, as for `add`. On the device, at the
boundary (the probe, and `Tests/Instructions/SubHalf.lean`): `0x0400 - 0x0001` is the
largest subnormal number, `0x03ff`, and with `.ftz` `0x0400`, the subnormal operand being a
zero; `0x0800 - 0x0401` is `0x03ff` too, and with `.ftz` `+0`, the result being flushed
(`-0` in the other sign); `0x03ff - 0x8001` is the smallest normal number, `0x0400`, and
with `.ftz` `+0`, both operands being flushed. The exhaustive run has every pair.

**`.sat`** "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN,
`-0` and every negative result are `+0`, a result above 1 is 1; with `.ftz` the result is
flushed first (`saturate`). There is no NaN with `.sat`, and nothing is asked.

**A NaN** in an element is asked of the oracle, once for the instruction: its answer is
the whole value, in which that element is some NaN and the other one, if it is not a NaN,
is the encoding of its difference (`fitsValues`). "Half-precision instructions return an
unspecified NaN" (9.7.4). On an RTX 5090 the NaN is `0x7fff`, in both formats and in each
element, whatever the other element is: so in every one of the 1,620 NaN elements of the
probe, the grid of the packed types among them, and in every NaN element of the exhaustive
run (`sub-half-exhaustive.c` counts them).

**Without `.rn`** the instruction "may be optimized aggressively by the code optimizer.
In particular, `mul`/`sub` sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions", as the single-precision one: the assembler has a choice
at the instruction, and where it chose to fuse on a side and that operand holds the exact
products a half-precision `mul` without `.rn` left there, each element rounds the product
minus the other operand (`a * b - c`), or the other operand minus the product
(`c - a * b`), once (`fused`, `fusedDiff`, as `SubFloat.fused` does for single precision).
The choice is one for both elements, as for half-precision `add`. The launch lists the
choices the assembler may make at the instruction; where it lists several, the oracle says
which each time the instruction runs (`behaves_exec_asked`). The products are those of a
half-precision `mul` without `.rn` (`Instructions/MulHalf.lean`, its pilot, unchanged here);
an operand that holds the product of a `mul.f32`, or of a `mul` of the other half-precision
format, is not fused: the mark of a product names its type (`fusionTag`). With `.rn` nothing
is fused.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1), and then
nothing is fused: the assembler's choice is 0 everywhere (`fused_zero`). `scripts/probes/sub-half-fusion.py` runs 24 programs at `-O0` and at `-O3`, 22 of them with a
fused and an unfused result that differ (in `f16x2-tiny` the products are exact, and in
`f16x2-right-sub-sat` the fused result is negative and `.sat` makes it `+0`, as the unfused
one is): at `-O0` none is fused; at `-O3`, which is not the model's, `ptxas` fuses a `mul`
and a later `sub` without `.rn` of the same type, with the product on the left and on the
right, in both elements, for the four types, also with `.sat` on the `sub`, and not with
`.rn` on either, with `.sat` on the `mul`, or with `.ftz` on one of the two only (an
observation; the model takes from it that the choice is one for the instruction, on either
side). The examples of `Tests/Instructions/SubHalf.lean` give the device's results of these
programs under the model's choices. The probe `sub-half.py` gives the same at `-O3` as at
`-O0` on all of its cases.

**Versions and targets.** "Introduced in PTX ISA version 4.2" and "Requires `sm_53` or
higher": the `.f16` and `.f16x2` forms name the feature of half-precision arithmetic
(`halfFeature`, PTX 4.2, `sm_53`), as those of `add` do. "`sub{.rnd}.bf16` and
`sub{.rnd}.bf16x2` introduced in PTX ISA version 7.8" and require "`sm_90` or higher";
those forms name the features `sub.bf16` and `sub.bf16x2`, as `ptxas` calls them ("Feature
'sub.bf16' requires .target sm_90 or higher"; PTX 7.8, `sm_90`). `ptxas` agrees on 18 versions and 9 targets (`scripts/probes/gating.py`: PTX 6.3 to 9.2;
`sm_75`, `sm_80`, `sm_90`, `sm_90a`, `sm_100`, `sm_100f`, `sm_120`, `sm_120f`, `sm_120a`;
the cases `sub-f16`, `sub-f16x2`, `sub-bf16`, `sub-bf16x2`): the `.bf16` forms are rejected
before PTX 7.8 and on `sm_80`, the `.f16` forms are taken on each. `sm_53` itself, and PTX
4.2, are below what this `ptxas` takes with the targets it has: the assembler cases
`subh-f16-target` and `subh-f16-target-53` ask it on a module of PTX 7.0 for `sm_52` and
`sm_53`, which it checks without assembling.

The forms of 9.7.4.2 have one half-precision type; the instruction set sends a `sub` here
when it names one of the four (`claims`). Single-precision `sub` (9.7.3.4,
`Instructions/SubFloat.lean`) has `.f32`, `.f64` and `.f32x2`; mixed-precision `sub`
(9.7.5.2: `sub.f32.f16`, `sub.f32.bf16`, and from PTX 9.4 `sub.f32x2.f16x2.f32x2` and the
others of `mixedTypes`) names two or three types, is not this file's (`claims`), and is not
defined yet.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace SubHalf

/-- `sub.t dst, a, b`, with `.ftz` and `.sat` if set. `rounded` says that the instruction
names its rounding mode, which is `.rn`; without it the mode is to nearest too, and the
assembler may fuse the subtraction with a multiplication. -/
structure Form where
  rounded : Bool
  ftz : Bool
  sat : Bool
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The floating-point types of the forms of mixed-precision `sub` (9.7.5.2), in the order of
its syntax: `sub{.rnd}{.sat}.f32.atype` with `.atype` `.f16` or `.bf16`;
`sub{.rnd}.f32x2.atype2.f32x2` with `.atype2` `.f16x2` or `.bf16x2`;
`sub.rz.ftz.f16x2.f32x2.f32x2`; `sub.rz.bf16x2.f32x2.f32x2`. No file defines them yet. -/
def mixedTypes : List (List String) :=
  [["f32", "f16"], ["f32", "bf16"], ["f32x2", "f16x2", "f32x2"], ["f32x2", "bf16x2", "f32x2"],
   ["f16x2", "f32x2", "f32x2"], ["bf16x2", "f32x2", "f32x2"]]

/-- A `sub` is one of this file's: it names a half-precision type, and its floating-point
types are not those of a form of mixed-precision `sub` (`mixedTypes`), which stay "not
defined yet" for the unit of 9.7.5.2, whatever their other modifiers and operands. So
`sub.rn.pred.f16`, `sub.f16.s32`, `sub.f16.f16` and `sub.f32.f16x2` are this file's, and not
PTX for it (one type is expected), as `ptxas` has them ("Unexpected instruction types" for
the last three); integer `sub` (`Instructions/Sub.lean`) claims no `sub` with a
floating-point type, so without this they would be "not defined yet" (review round 1,
finding 1: the first version claimed the packed forms of 9.7.5.2). -/
def claims (i : LInstr) : Bool :=
  let fs := (AddFloat.typeMods i).filter (Sub.floats.contains ·)
  fs.any (Half.typeNames.contains ·) && !mixedTypes.contains fs

/-- The operands of the form can be read and written with its type, which is one of the
four, and `.ftz` and `.sat` go with it. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && (f.ftz || f.sat)) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined.

The modifiers are those of `{.rnd}{.ftz}{.sat}` in that order, each once (`Half.modifiers`).
The operands are registers of the types the section lists, or components of vector
registers of those types (`Half.registersFit`). A component of a vector register as
destination is defined without a guard, and for the `.f16` types without `.sat`: under a
guard that does not hold the device writes the first component into the second, third or
fourth (`docs/deviations.md`, D1), and `sub.sat.f16` and `sub.sat.f16x2` to a component
without a guard do not clamp (D2). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  if has "cc" then invalid "sub: .cc does not go with a floating-point type"
  else if has "satfinite" then invalid "sub: .satfinite goes with the alternate formats only"
  else
    (Half.modifiers "sub" i.mods).bind fun rounded =>
    match AddFloat.typeMods i, i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid "sub: not a type"
      | some t =>
        if !Half.types.contains t then invalid "sub: a type the instruction does not have"
        else if Half.brain t && (has "ftz" || has "sat") then
          invalid "sub: .ftz and .sat do not go with .bf16 and .bf16x2"
        else if !Half.registersFit t dst [a, b] then
          invalid "sub: an operand does not fit the type"
        else
          match Half.componentRefusal "sub" i.guarded (has "sat") dst with
          | some why => unsupported why
          | none     => .ok ⟨rounded, has "ftz", has "sat", t, dst, a, b⟩
    | _ :: _ :: _, _ => invalid "sub: one type is expected"
    | _, _ => invalid "sub: one type and three operands, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `sub.bf16` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"sub.bf16"⟩

/-- The feature of `sub.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"sub.bf16x2"⟩

/-- What the form needs to be available: its type, and the instruction with that type.
For `.f16` and `.f16x2` that is half-precision arithmetic (`halfFeature`, `sm_53`); for
the `.bf16` types the form has a feature of its own. -/
def features (f : Form) : List Feature :=
  f.t.feature?.toList ++
    (if f.t == .bf16 then [bf16Feature] else if f.t == .bf16x2 then [bf16x2Feature]
     else [halfFeature])

/-- The values of a form for the bits of its two operands, one for each element, element
0 first: the difference of the two elements, rounded to nearest; with `ftz` the inputs and
the result flushed, with `sat` the result clamped. A NaN stands for whichever NaN the
oracle chooses. -/
def values (f : Form) (a b : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt => Half.lanes f.t fmt (fun _ => SubFloat.valueOf fmt .rn f.ftz f.sat) a b
  | none => []

/-- The values of a form without `.rn`, for the bits of its operands, what they hold
besides their bits, and the assembler's choice: for each element the difference
`fusedDiff` gives, rounded to nearest; with `ftz` the result flushed, with `sat` clamped. -/
def fused (f : Form) (choice : Nat) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    List FVal :=
  match formatOf f.t with
  | some fmt =>
    Half.lanes f.t fmt (fun i x y =>
      let r := roundFtz fmt .rn f.ftz (fusedDiff fmt f.ftz (fusionTag f.t f.ftz) choice ea eb i x y)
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
subtraction rounded to nearest. -/
theorem fused_zero (f : Form) (ea eb : Option Exact) (a b : BitVec f.t.width) :
    fused f 0 ea eb a b = values f a b := by
  unfold fused values
  split
  · exact Half.lanes_congr _ _ _ _ fun i x y => by
      simp only [fusedDiff_plain, SubFloat.valueOf]; rfl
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
      some (SubFloat.valueOf fmt .rn f.ftz f.sat (fmt.decode (f.t.lane a i))
        (fmt.decode (f.t.lane b i))) := by
  simp only [values, hf]; exact Half.getElem?_lanes _ _ _ _ _ hi

/-- Without `.ftz` and `.sat` the value of an element is the core's rounded difference. -/
theorem getElem?_values_plain (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (hz : f.ftz = false) (hs : f.sat = false) (a b : BitVec f.t.width) {i : Nat}
    (hi : i < f.t.count) :
    (values f a b)[i]? =
      some (fmt.sub .rn (fmt.decode (f.t.lane a i)) (fmt.decode (f.t.lane b i))) := by
  rw [getElem?_values f hf a b hi, hz, hs, SubFloat.valueOf_plain]

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What executing it does

The values are `values f x y` for the bits of the two operands. If none of them is a NaN
they are written as their encodings side by side (`packed`); that they have encodings is
a hypothesis here. If one is a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `sub.rn` does, for results none of which is a NaN.** If the sources read as `x`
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

/-- **What `sub.rn` does, with a NaN among the results.** The oracle is asked for the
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

/-- **What `sub` without `.rn` does, for results none of which is a NaN.** If the sources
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

/-- **What `sub` without `.rn` does, with a NaN among the results.** The oracle is asked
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

As for half-precision `add`: the oracle says which of the choices the launch lists the
assembler made, each time the instruction runs, one choice for both elements. That answer
comes before the one for a NaN. -/

/-- **What `sub` without `.rn` does where the launch lists several choices, for results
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

end SubHalf

end Instructions

end PTX
