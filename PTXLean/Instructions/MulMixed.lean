module

public import PTXLean.Instructions.Mul
public import PTXLean.Instructions.Mixed

/-!
# `mul`, mixed precision (9.7.5.4)

```
mul.ftz.rz.dtype1.atype1.ctype1 d, a, c;
mul.rz.dtype2.atype1.ctype1 d, a, c;
mul.dtype3.atype2.ctype2 d, a, c;
mul.dtype4.atype3.ctype3 d, a, c;

.dtype1 = { .f16x2 }
.dtype2 = { .bf16x2 }
.atype1 = .ctype1 = { .f32x2 }
.dtype3 = .atype2 = { .bf16x2 }
.ctype2 = { .f16x2 }
.dtype4 = .atype3 = { .f16x2 }
.ctype3 = { .bf16x2 }
```

Every form is from PTX 9.4 and for `sm_107f`. The `ptxas` of CUDA 13.2 takes `.version 9.2`
at most and does not know any of them, and the RTX 5090 is `sm_120`, of another family: the
unit is from the spec only. No form is run on the device, and the fuzzer has no generator.

| Form | | How it was checked |
|---|---|---|
| `mul.rz.bf16x2.f32x2.f32x2` (`Form`) | defined | from the spec only |
| `mul.ftz.rz.f16x2.f32x2.f32x2` | **refused** (`unsupported`): the section does not say what `.ftz` does here (below) | from the spec only |
| `mul.bf16x2.bf16x2.f16x2` and `mul.f16x2.f16x2.bf16x2` | **refused** (`unsupported`): the section gives no rounding for the conversion of `c` to the type of `d`, nor for the product (below) | from the spec only |
| `a` and `c` of `.f32x2`: a `.b64` register or a component of a vector register of `.b64`; `d` of `.bf16x2`: a `.b32` register or a component; `.f16x2` also an `.f16x2` register (5.2.3) | defined, for the form that is defined | from the spec only |
| a guard, with a register as destination; a component of a vector register as destination without a guard | defined (the guard is the core's) | from the spec only |
| a component of a vector register as destination under a guard | **refused** (`unsupported`), as for every instruction (`docs/deviations.md`, D1) | the deviation is recorded of other instructions |
| a constant as an operand, the bit bucket as destination, a special register | invalid | the operands of the forms on packed types of the group are registers (`AddMixed.lean`); no `ptxas` to ask |
| a rounding modifier other than `.rz`, or none, with a conversion down; a rounding modifier with a conversion of `c`; `.ftz` with another form than the first; the first form without `.ftz`; `.sat`, `.satfinite`, `.cc` or another modifier; a modifier twice; other lists of types; more than three types | invalid | the syntax of the section |
| the modifiers in another order than `.ftz`, `.rz`, the types (the order of the first syntax line and of the example, `mul.ftz.rz.f16x2.f32x2.f32x2`; mixed-precision `add` has `.rz.ftz`) | invalid | the syntax of the section |

**The value.** "Converts input operands, while performing multiplication, `a` and `c` to
dtype", and for `.f32x2` sources "`d[0:15] = convert(a[0:31] * c[0:31]); // Apply rz for
output`". Element `i` of an operand is its bits `32 i` to `32 i + 31` for `.f32x2` and
`16 i` to `16 i + 15` for `.bf16x2`, element 0 in the low bits (`DataType.lane`). The model
takes the exact product of the two singles and rounds it once toward zero to `.bf16`
(`Mul.valueOf`; 5.2.3: 8 bits of exponent and 7 of fraction). Every `.bf16` number is a
single, so rounding toward zero to single precision first gives the same: the place of the
rounding does not matter for this form. The product follows floating-point `mul` (9.7.3.5)
at the edges: the sign of a zero product is the exclusive or of the signs, an infinity
times a zero is a NaN, a product beyond the range of `.bf16` is the largest finite number
of its sign (toward zero), a subnormal result is kept ("By default, subnormal numbers are
supported"). There is no `.sat`: "Mixed precision `add`, `sub`, `fma` support saturation"
(9.7.5), and the syntax of `mul` has none. A NaN element is any NaN, which the oracle
chooses, once for the instruction (`writeFloats`).

**`mul.ftz.rz.f16x2.f32x2.f32x2`** is refused by name, as `add.rz.ftz.f16x2.f32x2.f32x2`
is (`AddMixed.lean`). The section has `.ftz` in the syntax and in its example and says
nothing of it: its notes say only "By default, subnormal numbers are supported." Elsewhere
`.ftz` flushes subnormal inputs and results of single precision (9.7.3; for `cvt`, "applies
only to single precision (`.f32`) inputs and results", 9.7.10.24), or of half precision as
well (9.7.4). Here the inputs are single and the result is half precision, and the
readings differ for a product below `2^-14`: flushed to zero by the second, kept by the
first. The section does not choose, and no device of the family `sm_107f` is at hand.

**`mul.bf16x2.bf16x2.f16x2` and `mul.f16x2.f16x2.bf16x2`** are refused by name. Their
semantics is "`d[0:15] = a[0:15] * convert(c[0:15])`": `c` is converted to the type of `d`
and `a`, and the two are multiplied. Neither step is exact. A number of `.f16` has 11
significant bits and one of `.bf16` 8, so `convert` to `.bf16` rounds most numbers; a
number of `.bf16` can be beyond the range of `.f16` (above `65504`, or below `2^-24`), so
`convert` to `.f16` rounds or overflows; and the product of two 16-bit numbers is rounded
to 16 bits. The section names a rounding for neither: these forms have no rounding modifier
in the syntax, the notes list `.rz` only and give no default (mixed-precision `add` says
"the default value of rounding modifier is `.rn`", this section does not), and the comment
"Apply rz for output" stands at the conversion down from `.f32x2` only. Whether the product
is of `convert(c)` or of `c` itself rounded once ("while performing multiplication") is not
said either. The model invents no rounding, and no device of the family is at hand to show
one.

**The registers.** "The register variable to be used for holding a particular operand
depends upon the combination of the instruction types. Refer Fundamental Types and
Alternate Floating-Point Data Formats" (9.7.5): data of `.bf16x2` is held in a `.b32`
register and data of `.f32x2` in a `.b64` one (5.2.3), `.f16x2` in an `.f16x2` or a `.b32`
register. The example of the section declares `.reg .f32x2 ra, rc`; `.f32x2` is not a
fundamental type (Table 8), the types a register can be declared with, and the core takes
no such declaration.

**Which `mul` is this file's** (`claims`): one that names three types or more, unless every
one of them is an alternate format (9.7.6.3, `mul{.rnd}{.satfinite}.dtype.atype.ctype` on
`.e5m2x4` and the like, an instruction of its own that is not defined yet). Integer `mul`
claims before it the ones with a mode or an integer type (`MulInt.claims`); floating-point
and half-precision `mul` claim one or two types only (`Mul.claims`, `MulHalf.claims`).

**Versions and targets** (`Mixed.packedSince`): "Introduced in PTX ISA version 9.4",
"Supported on following family-specific architectures: `sm_107f` or higher in the same
family" (`feature`).

Checked besides: the decoder by the sweep (`scripts/sweep.py`), whose verdicts from `ptxas`
are all "not known" here, and by the hand-written cases of `scripts/probes/instructions.sh`
(each with an example in `Tests/Instructions/MulMixed.lean`); the values the tests assert
(seven pairs of `.f32x2` operands: exact and cut products, a product just below 1, overflow,
signed zeros, a subnormal result and one below the smallest, infinities, infinity times
zero) against the semantics of the section computed in Python with exact fractions, without
the model (`scripts/probes/mul-mixed-reference.py`, run by hand; no device).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MulMixed

/-- `mul.rz.bf16x2.f32x2.f32x2 dst, a, c`: two singles in `a` and in `c`, two `.bf16`
numbers in `dst`, each the product rounded toward zero. -/
structure Form where
  dst : LAtom
  a   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- The instruction is this file's: a `mul` that names three types or more, not all of them
alternate formats. -/
def claims (i : LInstr) : Bool :=
  let ts := Mul.typeMods i
  i.opcode == "mul" && ts.length ≥ 3 && !ts.all altTypes.contains

/-- The operands of the form can be read and written with its types. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .bf16x2 f.dst && Sem.canRead .f32x2 f.a && Sem.canRead .f32x2 f.c

/-- The place of a modifier in the syntax of the section, `mul.ftz.rz.dtype.atype.ctype`:
`.ftz`, the rounding modifier, then the types. -/
def rank (m : String) : Nat :=
  if m == "ftz" then 0 else if (Mixed.roundings.lookup m).isSome then 1 else 2

/-- The modifiers are in the order of the syntax. -/
def inOrder (mods : List String) : Bool :=
  (mods.zip mods.tail).all fun (a, b) => rank a ≤ rank b

/-- What the section's forms ask of their modifiers besides their types: each once, one
rounding modifier at most, none but `.ftz` and a rounding modifier, and the order of the
syntax. Gives the rounding modifiers there are. -/
def modifiers (i : LInstr) : Except DecodeError (List RoundingMode) :=
  let rnds := i.mods.filterMap (Mixed.roundings.lookup ·)
  let others := i.mods.filter fun m =>
    (Mixed.roundings.lookup m).isNone && m != "ftz" && (DataType.ofName? m).isNone
  if i.mods.any fun m => (i.mods.filter (· == m)).length > 1 &&
      (Mixed.flags.contains m || (Mixed.roundings.lookup m).isSome) then
    invalid "mul: a modifier twice"
  else if rnds.length > 1 then invalid "mul: more than one rounding modifier"
  else if i.mods.contains "sat" then invalid "mul: mixed-precision mul has no .sat"
  else if i.mods.contains "satfinite" then
    invalid "mul: .satfinite goes with the alternate formats only"
  else if i.mods.contains "cc" then invalid "mul: .cc does not go with a floating-point type"
  else if !others.isEmpty then
    invalid s!"mul: .{others.headD ""} is not a modifier of mixed-precision mul"
  else if !inOrder i.mods then
    invalid "mul: the modifiers are not in the order of the syntax: .ftz, .rz, the types"
  else .ok rnds

/-- Which form an instruction is, if it is one that is defined. The types are those of one
of the four syntax lines, with the modifiers that line has: `.ftz` and `.rz` with
`.f16x2` from `.f32x2`, `.rz` with `.bf16x2` from `.f32x2`, none with a conversion of `c`.
Of these only `mul.rz.bf16x2.f32x2.f32x2` is defined; the others are refused by name. As
for every instruction, a component of a vector register as destination is defined without
a guard only (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  let has (m : String) : Bool := i.mods.contains m
  (modifiers i).bind fun rnds =>
    match Mul.typeMods i, i.operands.mapM atom? with
    | [d, x, y], some [dst, a, c] =>
      match DataType.ofName? d, DataType.ofName? x, DataType.ofName? y with
      | some td, some ta, some tc =>
        let down := Mixed.narrowPacked.contains td && ta == .f32x2 && tc == .f32x2
        let convert := (td == .bf16x2 && ta == .bf16x2 && tc == .f16x2) ||
          (td == .f16x2 && ta == .f16x2 && tc == .bf16x2)
        if !(down || convert) then invalid "mul: three types that do not go together"
        else if down && rnds != [.rz] then
          invalid "mul: the conversion down from .f32x2 is rounded toward zero, .rz"
        else if convert && !rnds.isEmpty then
          invalid "mul: no rounding modifier goes with a conversion of c to the type of d"
        else if has "ftz" && !(down && td == .f16x2) then
          invalid "mul: .ftz goes with the conversion down to .f16x2 only"
        else if down && td == .f16x2 && !has "ftz" then
          invalid "mul: the conversion down to .f16x2 has .ftz"
        else if !([dst, a, c].all isRegister && Sem.canWrite td dst && Sem.canRead ta a &&
            Sem.canRead tc c) then
          invalid "mul: an operand does not fit the types"
        else if down && td == .f16x2 then
          unsupported "mul.ftz.rz.f16x2.f32x2.f32x2: the section does not say what .ftz \
            flushes, the single-precision inputs or also the half-precision results"
        else if convert then
          unsupported s!"mul.{d}.{x}.{y}: the section gives no rounding for the conversion \
            of c to the type of d, nor for the product"
        else
          match Mixed.componentRefusal "mul" i.guarded false dst with
          | some why => unsupported why
          | none => .ok ⟨dst, a, c⟩
      | _, _, _ => invalid "mul: three types that do not go together"
    | [_, _, _], _ => invalid "mul: three types and three operands, each a register, are expected"
    | _, _ => invalid "mul: mixed-precision mul names exactly three types"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of the section's forms (PTX 9.4, `sm_107f`); `ptxas` does not know them and
gives no name. -/
def feature : Feature := ⟨"mul with .f16x2/.bf16x2/.f32x2 types"⟩

/-- What the form needs to be available: its types, and the instruction with them. -/
def features (_ : Form) : List Feature :=
  DataType.bf16x2.feature?.toList ++ DataType.f32x2.feature?.toList ++ [feature]

/-- What the instruction gives for two singles: the exact product, rounded once toward zero
to `.bf16`. -/
def valueOf (x y : FVal) : FVal :=
  match formatOf .bf16x2 with
  | some fmt => Mul.valueOf fmt .rz false false x y
  | none     => .nan

/-- The values of the form for the bits of its operands, element 0 first. A NaN stands for
whichever NaN the oracle chooses. -/
def values (a c : BitVec DataType.f32x2.width) : List FVal :=
  Mixed.lanes .f32x2 .f32x2 2 (fun _ x y => valueOf x y) a c

def exec (f : Form) : Prog Eff Control :=
  (Sem.read .f32x2 f.a).bind fun a => (Sem.read .f32x2 f.c).bind fun c =>
    (writeFloats .bf16x2 f.dst (values a c)).bind fun _ => Prog.pure Control.next

/-- The form has a value for each element. -/
theorem length_values (a c : BitVec DataType.f32x2.width) : (values a c).length = 2 :=
  Mixed.length_lanes _ _ _ _ _ _

/-- The value of element `i` is the product of the elements `i` of the two sources,
rounded toward zero to `.bf16`. -/
theorem getElem?_values (a c : BitVec DataType.f32x2.width) {i : Nat} (hi : i < 2) :
    (values a c)[i]? =
      some (valueOf (Mixed.element .f32x2 a i) (Mixed.element .f32x2 c i)) :=
  Mixed.getElem?_lanes _ _ _ _ _ _ hi

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end MulMixed

end Instructions

end PTX
