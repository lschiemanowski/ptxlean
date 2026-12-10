module

public import PTXLean.Instructions.Common

/-!
# `cvt.pack` (9.7.10.25)

```
cvt.pack.sat.convertType.abType  d, a, b;
    .convertType  = { .u16, .s16 }
    .abType       = { .s32 }

cvt.pack.sat.convertType.abType.cType  d, a, b, c;
    .convertType  = { .u2, .s2, .u4, .s4, .u8, .s8 }
    .abType       = { .s32 }
    .cType        = { .b32 }
```

"Convert two 32-bit integers a and b into specified type and pack the results into d.
Destination d is an unsigned 32-bit integer. Source operands a and b are integers of type
.abType and the source operand c is an integer of type .cType. The inputs a and b are
converted to values of type specified by .convertType with saturation and the results after
conversion are packed into lower bits of d. If operand c is specified then remaining bits of
d are copied from lower bits of c." The semantics block:

```
ta = a < MIN(convertType) ? MIN(convertType) : a;
ta = a > MAX(convertType) ? MAX(convertType) : a;
tb = b < MIN(convertType) ? MIN(convertType) : b;
tb = b > MAX(convertType) ? MAX(convertType) : b;

size = sizeInBits(convertType);
td = tb ;
for (i = size; i <= 2 * size - 1; i++) {
    td[i] = ta[i - size];
}

if (isU16(convertType) || isS16(convertType)) {
    d = td;
} else {
    for (i = 0; i < 2 * size; i++) {
        d[i] = td[i];
    }
    for (i = 2 * size; i <= 31; i++) {
        d[i] = c[i - 2 * size];
    }
}
```

| Form | | Checked |
|---|---|---|
| `cvt.pack.sat.u16.s32`, `cvt.pack.sat.s16.s32` | defined (`value`) | the device: `scripts/probes/cvt-pack.py`, 9,721 operands each; random programs; recorded results in `Tests/Instructions/CvtPackVectors.lean` |
| `cvt.pack.sat.{u8,s8}.s32.b32` | defined | the same |
| `cvt.pack.sat.{u4,s4,u2,s2}.s32.b32` (the sub-byte types) | defined | the same |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`): a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1) | the probe records what the device does |
| other modifiers, another order, other types, another number of operands | invalid (`parse`); `ptxas` agrees | `ptxas` (`scripts/probes/instructions.sh`) |

**The clamp.** The semantics block limits each source in two lines, and the second starts
again from the source (`ta = a > MAX(convertType) ? MAX(convertType) : a;`), so that, read
as it is written, a source below `MIN` is not limited. The Description says "converted ...
with saturation", and the note on `.sat` that it "limits the converted values to
MIN(convertType)..MAX(convertedType)". The device limits both ways, on every one of the
77,768 cases of the probe, where the literal reading differs in 3,074 to 6,569 cases of each
form. The model takes the Description (`clamp`: `min(MAX, max(MIN, a))`); the contradiction
is recorded in `docs/deviations.md` ("Where the spec contradicts itself").

**The packing.** `size` is the width of `.convertType` (16, 8, 4 or 2). Bits `0` to
`size - 1` of `d` are those of `tb`, bits `size` to `2 * size - 1` those of `ta`, and with
a type of fewer than 16 bits the bits from `2 * size` to 31 are bits `0` to `31 - 2 * size`
of `c` (`value`). With `.u16` and `.s16` `2 * size` is 32 and nothing of `c` is there; the
form has no `c`, and `value` is given 0 for it (`value_of_16`: `c` is not read).

**The types of the operands.** "Destination d is an unsigned 32-bit integer", `a` and `b`
are of `.abType` (`.s32`) and `c` of `.cType` (`.b32`). `cvt` is one of the instructions
that take registers wider than their type (9.4.1, "ld, st, and cvt instructions permit
source and destination data operands to be wider than the instruction-type size"): the
model reads and writes with `Fit.wide`. A source is chopped to its low 32 bits; the result,
of type `.u32`, is zero-extended into a wider destination. On the device: `d` in a `.u64`,
`.s64`, `.b64` and `.b128` register is zero-extended (also with a signed `.convertType`),
and `a`, `b` and `c` in a `.u64` register are read as their low 32 bits. `d` is a register
of a 32-bit integer or bit-size type or a wider one, or a component of a vector register;
`a` and `b` the same, or an integer constant; `c` a register of any 32-bit or wider
fundamental type (`.f32` among them, by the bits it holds: `.b32` is compatible with it,
5.2.1) or an integer constant. A constant of more than 32 bits is cut to its low 32
(`Const.toBits?`), as `ptxas` and the device do.

**The modifiers.** `.pack`, `.sat`, `.convertType`, `.abType` and, with a type of fewer
than 16 bits, `.cType`, in the order of the syntax, each once. `.sat` is in both lines of
the syntax and is required; `ptxas` agrees (".sat modifier required for instruction
'cvt.pack'"). A rounding modifier or `.ftz` is not of the section; `ptxas` agrees.

**What the probe ran.** `scripts/probes/cvt-pack.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, compares the device with the section as read in Python, line by
line from the semantics block with the clamp of the Description, not with the model: the
eight forms on each pair of 61 values at the edges of the types as `a` and `b` (with eight
values of `c` in turn) and on 6,000 random triples, and 25 cases of operands (wider
registers, constants of 32 bits and more, components, `.u32` and `.f32` as `c`, guards).
`scripts/probes/cvt-pack-vectors.py` writes the results of the edge pairs into
`Tests/Instructions/CvtPackVectors.lean`, and there the model (`value`) is checked against
every row. Random programs are those of `lake exe instrfuzz` (`genCvtPack`): every form,
registers of 32 and 64 bits, components, constants, guards.

**A guard that does not hold** is compared with the spec by the probe, with a register as
destination, and not with the model; the random programs have `cvt.pack` under guards,
plain and negated, and do not record whether a guard held.

**Versions and targets.** "Introduced in PTX ISA version 6.5", "Requires `sm_72` or
higher", "Sub byte types (.u4/.s4 and .u2/.s2) requires `sm_75` or higher": every form
names `feature`, the sub-byte forms also `subByteFeature` (`Instructions/Features.lean`).
`ptxas` was asked for the versions 6.3 to 9.2 on its targets (`scripts/probes/gating.py`),
which are all `sm_75` or higher; `sm_72` is from the text of the spec only.

**Where this follows `ptxas`, which is narrower than the text of the section**: a special
register is not a source ("Special register argument not allowed for instruction
'cvt.pack'"), and the bit bucket is not a destination.

**Where this follows the spec, and `ptxas` takes more**: a `.f16x2` register as
destination, which is not compatible with `.u32` (5.2.1, and 9.4.1 widens only the
integer and bit-size registers for an integer type); `ptxas` takes it. A probe of
`scripts/probes/instructions.sh` marked `STRICTER`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace CvtPack

/-- `cvt.pack.sat.t.s32{.b32} dst, a, b{, c}` -/
structure Form where
  t   : DataType
  dst : LAtom
  a   : LAtom
  b   : LAtom
  c   : Option LAtom
deriving DecidableEq, Repr

/-- `.convertType` of the first line: three operands. -/
def halfTypes : List DataType := [.u16, .s16]

/-- `.convertType` of the second line: four operands, `.cType` named. -/
def narrowTypes : List DataType := [.u2, .s2, .u4, .s4, .u8, .s8]

/-- The sub-byte types, which "requires `sm_75` or higher". -/
def subByteTypes : List DataType := [.u2, .s2, .u4, .s4]

/-- "Destination d is an unsigned 32-bit integer." -/
def dType : DataType := .u32

/-- `.abType = { .s32 }` -/
def abType : DataType := .s32

/-- `.cType = { .b32 }` -/
def cType : DataType := .b32

/-- The operands of the form can be read and written, registers being as wide as their type
or wider (9.4.1). -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite dType f.dst .wide && Sem.canRead abType f.a .wide &&
    Sem.canRead abType f.b .wide && f.c.all (Sem.canRead cType · .wide)

/-- The line claims every `cvt` with `.pack`. -/
def claims (i : LInstr) : Bool := i.opcode == "cvt" && i.mods.contains "pack"

/-- A source: a register, a component of one, or an integer constant, of the type, or a
register wider than it. Not a special register (`ptxas`: "Special register argument not
allowed for instruction 'cvt.pack'"). -/
def source (t : DataType) (x : LAtom) : Bool := isValue x && Sem.canRead t x .wide

/-- Which form an instruction is. The modifiers are those of one line of the syntax, in its
order; the operands are checked before the guard. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods with
  | "pack" :: "sat" :: ct :: rest =>
    match DataType.ofName? ct with
    | none => invalid "cvt.pack: .convertType is not a type"
    | some t =>
      let half := halfTypes.contains t
      if !(half || narrowTypes.contains t) then
        invalid "cvt.pack: a .convertType the instruction does not have"
      else if rest != (if half then ["s32"] else ["s32", "b32"]) then
        invalid "cvt.pack: .abType is .s32, and .cType is .b32 with the types of fewer than 16 bits only"
      else
        let n := if half then 3 else 4
        match i.operands.mapM atom? with
        | some ops =>
          if ops.length != n then
            invalid (if half then "cvt.pack: three operands with .u16 and .s16"
                     else "cvt.pack: four operands with the types of fewer than 16 bits")
          else
            match ops with
            | dst :: a :: b :: cs =>
              if !(isRegister dst && Sem.canWrite dType dst .wide) then
                invalid "cvt.pack: the destination is a register of a 32-bit integer type or wider"
              else if !(source abType a && source abType b) then
                invalid "cvt.pack: a and b are .s32 registers or integer constants"
              else if !(cs.all (source cType)) then
                invalid "cvt.pack: c is a .b32 register or an integer constant"
              else if i.guarded && !Sem.guardSafe dst then
                unsupported "cvt.pack: a guarded write to a component of a vector register"
              else .ok ⟨t, dst, a, b, cs.head?⟩
            | _ => invalid "cvt.pack: too few operands"
        | none => invalid "cvt.pack: the operands are registers and values"
  | "pack" :: "sat" :: _ => invalid "cvt.pack: .convertType and .abType are expected"
  | "pack" :: _ => invalid "cvt.pack: .sat is required, after .pack"
  | _ => invalid "cvt.pack: the modifiers are not in the order of the syntax, .pack first"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "Introduced in PTX ISA version 6.5", "Requires `sm_72` or higher". -/
def feature : Feature := ⟨"cvt.pack"⟩

/-- "Sub byte types (.u4/.s4 and .u2/.s2) requires `sm_75` or higher." -/
def subByteFeature : Feature := ⟨"cvt.pack with .u4, .s4, .u2, .s2"⟩

/-- What the form needs to be available: `cvt.pack`, and with a sub-byte type that too. -/
def features (f : Form) : List Feature :=
  feature :: (if subByteTypes.contains f.t then [subByteFeature] else [])

/-- `MIN(convertType)` and `MAX(convertType)`. -/
def lo (t : DataType) : Int := if t.elem.isSignedInt then -(2 ^ (t.width - 1)) else 0
def hi (t : DataType) : Int :=
  if t.elem.isSignedInt then 2 ^ (t.width - 1) - 1 else 2 ^ t.width - 1

/-- **The clamp**, with saturation as the Description and the note on `.sat` say (the
semantics block, read literally, loses its first line; `docs/deviations.md`). -/
def clamp (t : DataType) (x : BitVec 32) : Int := max (lo t) (min (hi t) x.toInt)

/-- **The result** for `a` = `x`, `b` = `y` and `c` = `z`: `tb` in bits `0` to `size - 1`,
`ta` in bits `size` to `2 * size - 1`, and `c` from bit `2 * size` on (nothing of it with a
16-bit type). -/
def value (t : DataType) (x y z : BitVec 32) : BitVec 32 :=
  let size := t.width
  (z <<< (2 * size)) |||
    ((BitVec.ofInt size (clamp t x)).setWidth 32 <<< size) |||
    (BitVec.ofInt size (clamp t y)).setWidth 32

/-- With `.u16` and `.s16`, `c` is not read: `d = td`. -/
theorem value_of_16 (t : DataType) (h : t.width = 16) (x y z : BitVec 32) :
    value t x y z = value t x y 0 := by
  have hz : ∀ w : BitVec 32, w <<< (2 * t.width) = 0 := by
    intro w; rw [h]; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp
  simp only [value, hz]

/-- The program: `a`, `b` and, where the form has it, `c` are read, and the result is
written to the destination. -/
def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read abType f.a .wide
  let y ← Sem.read abType f.b .wide
  let z ← match f.c with
    | some c => Sem.read cType c .wide
    | none   => pure 0
  Sem.write dType f.dst (value f.t x y z) .wide
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end CvtPack

end Instructions

end PTX
