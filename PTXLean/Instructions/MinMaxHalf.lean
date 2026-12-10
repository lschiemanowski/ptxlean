module

public import PTXLean.Instructions.MinMaxFloat
public import PTXLean.Instructions.Half

/-!
# What half-precision `min` and `max` share (9.7.4.7, 9.7.4.8)

```
min{.ftz}{.NaN}{.xorsign.abs}.f16    d, a, b;      max{.ftz}{.NaN}{.xorsign.abs}.f16    d, a, b;
min{.ftz}{.NaN}{.xorsign.abs}.f16x2  d, a, b;      max{.ftz}{.NaN}{.xorsign.abs}.f16x2  d, a, b;
min{.NaN}{.xorsign.abs}.bf16         d, a, b;      max{.NaN}{.xorsign.abs}.bf16         d, a, b;
min{.NaN}{.xorsign.abs}.bf16x2       d, a, b;      max{.NaN}{.xorsign.abs}.bf16x2       d, a, b;
```

Written by the unit of half-precision `min` (9.7.4.7) for it and for `max` (9.7.4.8), whose
section has the same syntax with the opcode changed, the same list of operand types, the
same notes of versions and targets, and a semantics block that differs in the comparison:
`(a < b) ? a : b` for `min`, `(a > b) ? a : b` for `max`, both with "If values of both
inputs are 0.0, then +0.0 > -0.0"; and in one line of the packed block of `max`, which sets
the sign of `.xorsign` `if (.xorsign && !isNaN(fA[i]))` where every other block of the two has
`!isNaN(d)`, read in `MaxHalf.lean` as the scalar block and the text say, which is also what
the device does. So everything of the two is here once, with the
direction as a parameter (`MinMax.Dir`, as in `MinMaxFloat.lean`); the file of each names
its direction and says what was checked of it. The unit of `max` reads its section against
this file and says where it differs.

* `Form`: `.ftz`, `.NaN`, `.xorsign.abs` (one flag: the two go together), the type, the
  destination and the two sources.
* `claims`: a `min` or `max` that names a half-precision type. Its line in the table of the
  decoder stands after those of integer and single-precision `min` and `max`, which claim
  every one that names an integer type, `.f32` or `.f64`, or no floating-point type.
* `parse` and `decode`: the modifiers of the syntax, each once, in its order
  (`groups`); `.ftz` not with `.bf16` and `.bf16x2`; `.xorsign` and `.abs` together; the
  operands registers, or components of vector registers, of the types the section lists
  (`Half.operandTypesAbs`, the list of 9.7.4.6, which is this section's too); a component
  as destination under a guard refused (D1).
* `values`: the semantics block for each element, which is that of the single-precision
  instruction with two sources (`MinMaxFloat.valueOf`) in the format of the element.
* `exec`: the results written together (`writeFloats`): a NaN in an element is the oracle's
  choice.
* `features`: `f16Feature`, `bf16Feature`, `bf16x2Feature` (PTX 7.0, `sm_80`), and the
  features of `.NaN` and `.xorsign.abs` of the single-precision instruction
  (`MinMaxFloat.nanFeature`, `xorsignFeature`: PTX 7.0 and `sm_80`, PTX 7.2 and `sm_86`, the
  same in both sections).
* the laws of the program (`behaves_exec`, `behaves_exec_nan`, `not_behaves_exec_nan`), and
  when an element is a NaN (`values_isNaN`).

**One element.** The semantics block of 9.7.4.7 for `.f16` is, line by line, that of
9.7.3.11 with two sources: with `.xorsign` the exclusive or of the sign bits of `a` and `b`,
taken before `.abs`; with `.abs` both made non-negative; of two NaNs a NaN; with `.NaN` a NaN
if either is one; of a NaN and a number the number; of two numbers the lesser (the greater
for `max`), `-0` less than `+0`; with `.xorsign` a result that is not a NaN gets that sign.
`.ftz` "flushes subnormal inputs and results to sign-preserving zero", as for `.f32`, and
the result is a flushed source. So an element is `MinMaxFloat.valueOf dir fmt` with no
third source, in binary16 for `.f16` and `.f16x2` and in the format with 8 exponent bits for
`.bf16` and `.bf16x2`; the packed types take element `i` of each source
(`fA[i] = a[16i:16i+15]`) and give element `i`. Nothing is rounded: a result that is not a
NaN is a source, flushed, made non-negative or given a sign, and has an encoding.

**A NaN.** With `.NaN` "the result is canonical NaN if either of the inputs is NaN"; the
spec gives no encoding of a canonical NaN in either 16-bit format (it names one in double
precision only, for `rcp.approx.ftz.f64` and `rsqrt.approx.ftz.f64`), and "Half-precision
instructions return an unspecified NaN" (9.7.4). Where both are NaNs the block says "NaN",
with `.NaN` or without. So a NaN element, with `.NaN` or without, is any NaN of the format,
the oracle's choice (`writeFloats`), as for the single-precision instruction and for every
NaN of the group. What the device gives is an observation, in the header of the file of
each instruction.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MinMaxHalf

open MinMax (Dir)

/-- `op{.ftz}{.NaN}{.xorsign.abs}.t dst, a, b`; `xorsign` stands for `.xorsign.abs`. -/
structure Form where
  ftz     : Bool
  nan     : Bool
  xorsign : Bool
  t       : DataType
  dst     : LAtom
  a       : LAtom
  b       : LAtom
deriving DecidableEq, Repr

/-- The modifiers of the instruction that are not its type. -/
def flags : List String := ["ftz", "NaN", "xorsign", "abs"]

/-- The syntax `{.ftz}{.NaN}{.xorsign.abs}.type`, as groups for `Half.inOrder`: `.xorsign`
before `.abs`. -/
def groups : List (List String) := [["ftz"], ["NaN"], ["xorsign"], ["abs"]]

/-- The instruction is half-precision `min` or `max` of direction `dir`: it has the opcode
and names a half-precision type. (The lines of integer and single-precision `min` and `max`
stand before, and claim those that also name an integer type, `.f32` or `.f64`.) -/
def claims (dir : Dir) (i : LInstr) : Bool :=
  i.opcode == dir.opcode && i.mods.any Half.typeNames.contains

/-- The operands of the form can be read and written with its type, which is one of the
four; `.ftz` does not go with `.bf16` and `.bf16x2`. -/
def Form.typed (f : Form) : Bool :=
  Half.types.contains f.t && !(Half.brain f.t && f.ftz) && Sem.canWrite f.t f.dst &&
    Sem.canRead f.t f.a && Sem.canRead f.t f.b

/-- Which form an instruction is, if it is one that is defined: each modifier once, in the
order of the syntax; one type of the four; `.ftz` with `.f16` and `.f16x2` only; `.xorsign`
and `.abs` together or neither ("Modifiers .abs and .xorsign must be specified together");
three operands, each a register or a component of a vector register declared with a type
the section lists. Under a guard, a component of a vector register as destination is not
defined (`docs/deviations.md`, D1). -/
def parse (dir : Dir) (i : LInstr) : Except DecodeError Form :=
  let op := dir.opcode
  let has (m : String) : Bool := i.mods.contains m
  if flags.any fun m => (i.mods.filter (· == m)).length > 1 then invalid (op ++ ": a modifier twice")
  else if !Half.inOrder groups i.mods then
    invalid (op ++ ": the modifiers are not in the order of the syntax: .ftz, .NaN, .xorsign, .abs, the type")
  else
    match i.mods.filter (!flags.contains ·), i.operands.mapM atom? with
    | [name], some [dst, a, b] =>
      match DataType.ofName? name with
      | none   => invalid (op ++ ": not a type")
      | some t =>
        if !Half.types.contains t then invalid (op ++ ": a type the instruction does not have")
        else if Half.brain t && has "ftz" then
          invalid (op ++ ": .ftz does not go with .bf16 and .bf16x2")
        else if has "xorsign" != has "abs" then
          invalid (op ++ ": .xorsign and .abs go together")
        else if !Half.registersFitIn Half.operandTypesAbs t dst [a, b] then
          invalid (op ++ ": an operand does not fit the type")
        else
          match Half.componentRefusal op i.guarded false dst with
          | some why => unsupported why
          | none     => .ok ⟨has "ftz", has "NaN", has "xorsign", t, dst, a, b⟩
    | _, _ => invalid (op ++ ": one type and three operands, each a register, are expected")

def decode (dir : Dir) (i : LInstr) : Except DecodeError Form := (parse dir i).bind (checked Form.typed)

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {dir : Dir} {i : LInstr} {f : Form} (h : decode dir i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## Versions and targets

"Introduced in PTX ISA version 7.0", "Requires `sm_80` or higher"; "`min.xorsign`
introduced in PTX ISA version 7.2", "`min.xorsign.abs` support requires `sm_86` or higher";
and the same of `max`. `ptxas` names the feature of the `.f16` types "`min.f16 or
min.f16x2`" and gates the `.bf16` types by their names. -/

/-- The feature of the `.f16` and `.f16x2` forms: `min.f16 or min.f16x2`. -/
def f16Feature (dir : Dir) : Feature := ⟨s!"{dir.opcode}.f16 or {dir.opcode}.f16x2"⟩

/-- The feature of the `.bf16` forms: `min.bf16`. -/
def bf16Feature (dir : Dir) : Feature := ⟨dir.opcode ++ ".bf16"⟩

/-- The feature of the `.bf16x2` forms: `min.bf16x2`. -/
def bf16x2Feature (dir : Dir) : Feature := ⟨dir.opcode ++ ".bf16x2"⟩

/-- What the form needs to be available: its type, the instruction with that type, and the
features of `.NaN` and `.xorsign.abs` where it has them. -/
def features (dir : Dir) (f : Form) : List Feature :=
  f.t.feature?.toList ++
    [if f.t == .bf16 then bf16Feature dir else if f.t == .bf16x2 then bf16x2Feature dir
     else f16Feature dir] ++
    (if f.nan then [MinMaxFloat.nanFeature dir] else []) ++
    (if f.xorsign then [MinMaxFloat.xorsignFeature dir] else [])

/-! ## The value -/

/-- The values of a form for the bits of its two sources, one for each element, element 0
first: the semantics block of the single-precision instruction with two sources, on the
encodings of the elements. A NaN stands for whichever NaN the oracle chooses. -/
def values (dir : Dir) (f : Form) (a b : BitVec f.t.width) : List FVal :=
  match formatOf f.t with
  | some fmt =>
    (List.range f.t.count).map fun i =>
      MinMaxFloat.valueOf dir fmt f.ftz f.nan f.xorsign f.xorsign (f.t.lane a i).toNat
        (f.t.lane b i).toNat none
  | none => []

def exec (dir : Dir) (f : Form) : Prog Eff Control :=
  (Sem.read f.t f.a).bind fun a => (Sem.read f.t f.b).bind fun b =>
    (writeFloats f.t f.dst (values dir f a b)).bind fun _ => Prog.pure Control.next

/-- A form has a value for each element of its type. -/
theorem length_values (dir : Dir) (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) : (values dir f a b).length = f.t.count := by
  simp [values, hf]

/-- The value of element `i`. -/
theorem getElem?_values (dir : Dir) (f : Form) {fmt : FloatFormat}
    (hf : formatOf f.t = some fmt) (a b : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    (values dir f a b)[i]? =
      some (MinMaxFloat.valueOf dir fmt f.ftz f.nan f.xorsign f.xorsign (f.t.lane a i).toNat
        (f.t.lane b i).toNat none) := by
  simp [values, hf, hi]

/-- **When an element is a NaN.** With `.NaN`, where either source is a NaN in it; without,
where both are. -/
theorem values_isNaN (dir : Dir) (f : Form) {fmt : FloatFormat} (hf : formatOf f.t = some fmt)
    (a b : BitVec f.t.width) {i : Nat} (hi : i < f.t.count) :
    ((values dir f a b)[i]?).map FVal.isNaN =
      some (let n (x : Nat) : Bool := (fmt.decodeNat x).isNaN
            if f.nan then n (f.t.lane a i).toNat || n (f.t.lane b i).toNat
            else n (f.t.lane a i).toNat && n (f.t.lane b i).toNat) := by
  rw [getElem?_values dir f hf a b hi, Option.map_some, MinMaxFloat.valueOf_isNaN]
  cases f.nan <;> simp

/-! ## What executing it does

The values are `values dir f x y` for the bits of the two sources. If none of them is a NaN
they are written as their encodings side by side (`packed`); that they have encodings is a
hypothesis here (they have: each is a source, flushed, or with its sign changed). If one is
a NaN the bits are the answer of the oracle. -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What the instruction does, for results none of which is a NaN.** If the sources read
as `x` and `y`, the destination can be written, and the values have the encodings `ns`, the
program has one behaviour: the destination is set to the encodings side by side, nothing
else changes, and control goes on. -/
theorem behaves_exec {s : Exec} (dir : Dir) (f : Form) {fmt : FloatFormat}
    {x y : BitVec f.t.width} {ns : List Nat} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : (values dir f x y).any (·.isNaN) = false)
    (hn : (values dir f x y).mapM fmt.encode? = some ns) :
    Interp.Behaves d id (exec dir f) s
      (.ok (.next, Interp.setDest id f.t f.dst (packed f.t ns) s)) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  rw [behaves_writeFloats_bind hf (length_values dir f hf x y) hv hn hw]
  exact Interp.behaves_pure _ _

/-- **What the instruction does, with a NaN among the results**, with `.NaN` or without. The
oracle is asked for the bits; if in its answer every element is a result for its value, the
destination is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_exec_nan {s s' : Exec} (dir : Dir) (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) (hv : (values dir f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values dir f x y) bits = true) :
    Interp.Behaves d id (exec dir f) s (.ok (.next, Interp.setDest id f.t f.dst bits s')) := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  rw [behaves_writeFloats_nan_bind hf (length_values dir f hf x y) hv hask hfit hw]
  exact Interp.behaves_pure _ _

/-- With a NaN among the results, an answer of the oracle in which an element is not a
result for its value is no behaviour. -/
theorem not_behaves_exec_nan {s s' : Exec} (dir : Dir) (f : Form) {fmt : FloatFormat}
    {x y bits : BitVec f.t.width} (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hv : (values dir f x y).any (·.isNaN) = true)
    (hask : Interp.ask (.bits f.t.width) s = .ok (bits, s'))
    (hfit : fitsValues f.t fmt (values dir f x y) bits = false)
    (out : Except Failure (Control × Exec)) :
    ¬ Interp.Behaves d id (exec dir f) s out := by
  unfold exec
  rw [ha.behaves_bind, hb.behaves_bind]
  exact not_behaves_writeFloats_nan_bind hf (length_values dir f hf x y) hv hask hfit _ out

end Laws

end MinMaxHalf

end Instructions

end PTX
