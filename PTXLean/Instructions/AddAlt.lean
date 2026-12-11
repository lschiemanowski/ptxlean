module

public import PTXLean.Instructions.Alt

/-!
# `add` on the alternate formats (9.7.6.1)

```
add{.rnd}{.satfinite}.cdtype.atype  d, a, c;

.cdtype = { .e5m2x4, .e4m3x4 };
.atype  = { .e5m2x4, .e4m3x4, .e3m2x4, .e2m3x4, .e2m1x4, .e2m1p4x4, .ue8m0x4 };
.rnd    = { .rn };
```

| Form | | How it was checked |
|---|---|---|
| `add{.rn}{.satfinite}.cdtype.atype`: the 56 forms, with each of the two types of `d` and `c` and each of the seven of `a`, with `.rn` or without, with `.satfinite` or without (`Form`; PTX 9.4, `sm_100a`, `sm_103a`) | defined | from the spec only. The `ptxas` of CUDA 13.2 knows `.version 9.2` at most ("Unsupported .version 9.4; current version is '9.2'") and under 9.2 rejects every form, for `sm_100a` and `sm_120a` alike ("Unexpected instruction types specified for 'add'", and for `.satfinite` "Illegal modifier '.satfinite' for instruction 'add'"), run by hand on 2026-12-11; the test device is an RTX 5090, `sm_120`, which is not a target of the section. The values are checked against the text in `Tests/Instructions/AddAlt.lean` |
| `d`, `c`: a `.b32` register or a component of a vector register of `.b32`; `a`: the same, or of `.b16` for `.e2m1x4` | defined | from the spec only |
| a guard, with a register as destination | defined (the guard is the core's) | from the spec only |
| a component of a vector register as destination under a guard | **refused** (`unsupported`): where the guard does not hold the device writes the first component into the others (`docs/deviations.md`, D1); the first is refused with the others | the deviation is that of other instructions; this one was not run |
| `.satfinite` after the two types, `add.rn.e5m2x4.e4m3x4.satfinite`: the spelling of the example of the section | defined, as `add.rn.satfinite.e5m2x4.e4m3x4` | the syntax line puts `.satfinite` before the types and the example of the section after them; both are the spec's, so both places are taken (`Alt.inOrder`) |
| a rounding modifier other than `.rn`; `.rn` or `.satfinite` twice; any other modifier (`.sat`, `.ftz`, `.cc`, ...); a type of `d` other than `.e5m2x4` and `.e4m3x4`, a type of `a` not in the list, other than two types; the modifiers in another order (`.satfinite` before `.rn`, `.rn` after a type, `.satfinite` between the types) | invalid | from the syntax |
| a register of another type (`.b16` where `.b32` is asked and the other way round, `.u32`, `.f32`, ...), a constant, the bit bucket, a special register | invalid | from the operand types of the section and of the core (`Sem.canRead`, `Sem.canWrite`; `Instructions/Alt.lean`) |

**The value** (`Instructions/Alt.lean`). "First forms input vectors by extracting four values
of the specified type from packed source operands. These extracted input vectors are then
added in parallel with an infinite precision. The resulting values are then rounded to the
destination type using the rounding mode specified by `.rnd`." Element `i` of `d` is the
exact sum of element `i` of `a`, in the format of `.atype`, and of element `i` of `c`, in
that of `.cdtype` (`d[i] = iA[i] + iC[i]`), rounded to nearest with ties to even in the
format of `.cdtype` (`Alt.round`): with `.satfinite` a result beyond the format is its
largest number of that sign (MAX_NORM, 57344 for `.e5m2` and 448 for `.e4m3`); without it,
it is a NaN for `.e4m3` and the infinity of its sign for `.e5m2`. The exact sum is IEEE 754's:
an infinity plus a number is the infinity, two infinities of opposite signs are a NaN, a NaN
gives a NaN; a sum that is exactly zero is `+0` but for two zeros of the sign minus. A NaN
in an element is any NaN of the format, which the oracle chooses, for each element that is
one, in one answer for the instruction (`writeFloats`); the other elements are fixed. The
section gives no NaN encoding, and the model adds none.

**Without a rounding modifier** the instruction "defaults to round-to-nearest-even and may
be optimized aggressively by the code optimizer. In particular, mul/add sequences with no
rounding modifiers may be optimized to use fused-multiply-add instructions on the target
device." The model is that of `Instructions/AddFloat.lean`: at the instruction the
assembler has a choice; where it chose to fuse on a side and that operand holds the exact
products a multiplication of the group with the same `.cdtype` left there (`Alt.mark`), each
element is the exact product plus the other operand, rounded once as above (`fused`).
Otherwise it is the sum rounded (`fused_zero`). `a` is such an operand only where its type is
`.cdtype`. No instruction of the set leaves such a product yet: `mul` on these formats
(9.7.6.3) is a later unit's.

**Versions and targets** (`Alt.since`): "`add` with `.e5m2x4`, `.e4m3x4`, `.e3m2x4`, `.e2m3x4`,
`.e2m1x4`, `.e2m1p4x4`, `.ue8m0x4` as instruction types introduced in PTX ISA version 9.4",
"supported on the following architectures: `sm_100a`, `sm_103a`" (`feature`). `ptxas` does
not know the feature, so its name is the model's.

Checked besides: the decoder by the sweep (`scripts/sweep.py`), where `ptxas` rejects every
form (`units/9.7.6.1.marks`, `NEWER`), and by the hand-written cases of
`scripts/probes/instructions.sh` (the cases `adda-*` and `addalt-*`), all rejected by `ptxas`
for the same reason; nothing of the section is run on the device.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AddAlt

/-- `add.cd.ta dst, a, c`, with `.rn` if `rounded` and with `.satfinite` if `sat`: `cd` is the
type of `dst` and `c`, `ta` that of `a`. -/
structure Form where
  cd  : DataType
  ta  : DataType
  rounded : Bool
  sat : Bool
  dst : LAtom
  a   : LAtom
  c   : LAtom
deriving DecidableEq, Repr

/-- An `add` is one of `Form` if it names a type of the alternate formats. -/
def claims (i : LInstr) : Bool := Alt.namesAlt i

/-- The operands of the form can be read and written with its types. -/
def Form.typed (f : Form) : Bool :=
  Alt.results.contains f.cd && Alt.sources.contains f.ta && Sem.canWrite f.cd f.dst &&
    Sem.canRead f.ta f.a && Sem.canRead f.cd f.c

/-- Which form an instruction is, if it is one that is defined. A component of a vector
register as destination is defined without a guard only (`docs/deviations.md`, D1). -/
def parse (i : LInstr) : Except DecodeError Form :=
  (Alt.modifiers "add" i).bind fun (rounded, sat) =>
    match Alt.typeMods i, i.operands.mapM atom? with
    | [cd, ta], some [dst, a, c] =>
      match DataType.ofName? cd, DataType.ofName? ta with
      | some tcd, some tta =>
        if !(Alt.results.contains tcd && Alt.sources.contains tta) then
          invalid "add: two types that do not go together"
        else if !([dst, a, c].all isRegister && Sem.canWrite tcd dst && Sem.canRead tta a &&
            Sem.canRead tcd c) then
          invalid "add: an operand does not fit the types"
        else
          match Alt.componentRefusal "add" i.guarded dst with
          | some why => unsupported why
          | none => .ok ⟨tcd, tta, rounded, sat, dst, a, c⟩
      | _, _ => invalid "add: two types that do not go together"
    | _, _ => invalid "add: two types and three operands, each a register, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of the instruction (PTX 9.4, `sm_100a`, `sm_103a`). `ptxas` does not know
it; the name is the model's. -/
def feature : Feature := ⟨"add with alternate floating-point types"⟩

/-- What the form needs to be available: its two types, and the instruction with them. -/
def features (f : Form) : List Feature :=
  f.cd.feature?.toList ++ f.ta.feature?.toList ++ [feature]

/-- The values of a form with `.rn`, for the bits of its operands, element 0 first: the
exact sum of the two elements, rounded to the type of `d`. A NaN stands for whichever NaN
the oracle chooses. -/
def values (f : Form) (a : BitVec f.ta.width) (c : BitVec f.cd.width) : List FVal :=
  Alt.lanes f.ta f.cd (fun _ x y => Alt.round f.cd f.sat (x.add y)) a c

/-- The values of a form without a rounding modifier, for the bits of its operands, what
they hold besides their bits, and the assembler's choice: in each element the sum `fusedSum`
gives with the mark of the type of `d`, rounded as with `.rn`. `a` gives a product only
where its type is that of `d`. The choice is one for the four elements. -/
def fused (f : Form) (choice : Nat) (ea ec : Option Exact) (a : BitVec f.ta.width)
    (c : BitVec f.cd.width) : List FVal :=
  Alt.lanes f.ta f.cd (fun i x y =>
    Alt.round f.cd f.sat
      (fusedSum .binary32 false (Alt.mark f.cd) choice (if f.ta == f.cd then ea else none)
        ec i x y)) a c

/-- Write the results for two operands. A form with `.rn` writes its values; one without
asks what the operands hold and what the assembler chose. -/
def result (f : Form) (a : BitVec f.ta.width) (c : BitVec f.cd.width) : Prog Eff Unit :=
  if f.rounded then writeFloats f.cd f.dst (values f a c)
  else
    (Sem.exactAt f.a).bind fun ea => (Sem.exactAt f.c).bind fun ec => Sem.choice.bind fun k =>
      writeFloats f.cd f.dst (fused f k ea ec a c)

def exec (f : Form) : Prog Eff Control :=
  (Sem.read f.ta f.a).bind fun a => (Sem.read f.cd f.c).bind fun c =>
    (result f a c).bind fun _ => Prog.pure Control.next

/-- A form has a value for each of the four elements. -/
theorem length_values (f : Form) (a : BitVec f.ta.width) (c : BitVec f.cd.width) :
    (values f a c).length = 4 :=
  Alt.length_lanes _ _ _ _ _

/-- Where the assembler chose no fusion, a form without a rounding modifier has the values
of the form with `.rn`. -/
theorem fused_zero (f : Form) (ea ec : Option Exact) (a : BitVec f.ta.width)
    (c : BitVec f.cd.width) : fused f 0 ea ec a c = values f a c := by
  unfold fused values
  simp only [fusedSum_plain, Bool.false_eq_true, ↓reduceIte]

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end AddAlt

end Instructions

end PTX
