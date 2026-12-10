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
| any of them with a destination of more than 32 bits (a `.u64`, `.s64`, `.b64` or `.b128` register, or a component of a vector of 64-bit elements) | **refused** (`unsupported`): the device writes the low 32 bits and keeps the rest of the register where its old value is live, where 9.4.1 zero-extends the result: after `@!%p bra skip; cvt.pack.sat.s8.s32.b32 %sd, 106, %r, %br; skip:` with `%p` true, the upper half of `%sd` is its old `0x9bdbb699` (`docs/deviations.md`, D37). A component of a `.v2 .u64` register behaves the same. Where the old value is dead, the assembler gives a zero there, so a probe without the branch does not see it; with `ptxas -O3` the bits above 32 vary from run to run. Every destination register of more than 32 bits is refused: whether the old value is live is nothing the model knows | the probe: destinations of 64 and 128 bits and components of a `.v2 .u64` register with the old value live, the same without the branch, and the random programs that found it |
| any of them with a `.b128` register as `a`, or as `b` of the forms with `c` | **refused** (`unsupported`): the device reads the operands shifted, the 32-bit words of the `.b128` register taking the places of the operands after it: `cvt.pack.sat.s8.s32.b32 d, %q, %a, %c` with `%q` all ones, `%a` = -300 and `%c` = `0xdeadbeef` gives `0xfed4ffff`, where the section gives `0xbeefff80` (`docs/deviations.md`, D38). As `b` of `.u16` and `.s16`, where no operand follows it, and as `c`, a `.b128` register is read as its low 32 bits, as the section says, and these are defined | the probe: `.b128` as `a` and `b` of both lines and as `c` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`): a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1) | the probe records what the device does |
| other modifiers, another order, other types, another number of operands | invalid (`parse`); `ptxas` agrees, but for `.sat` after `.convertType` or twice and a further `.pred` after `.pack`, which it takes (`STRICTER`, below) | `ptxas` (`scripts/probes/instructions.sh`) |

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
model reads and writes with `Fit.wide`, a source chopped to its low 32 bits. On the device a
64-bit register as `a`, `b` or `c`, and a `.b128` one as `c`, is read as its low 32 bits, as
9.4.1 says, and a `.b128` one as `b` of `.u16` and `.s16`; a `.b128` one as `a`, or as `b` of
the forms with `c`, is not (D38, refused), and a destination of more than
32 bits is not extended (D37, refused). So `d` is a register of a 32-bit integer or bit-size type or a component of a
vector register of one; `a` and `b` a register of an integer or bit-size type of 32 or 64
bits, a component, or an integer constant; `c` a register of any fundamental type of 32 bits
or more (`.f32` and `.f64` among them, by the bits they hold: `.b32` is compatible with them,
5.2.1, 9.4.1), a component, or an integer constant. A constant of more than 32 bits is cut
to its low 32 (`Const.toBits?`), as `ptxas` and the device do.

**The modifiers.** `.pack`, `.sat`, `.convertType`, `.abType` and, with a type of fewer
than 16 bits, `.cType`, in the order of the syntax, each once. `.sat` is in both lines of
the syntax and is required; `ptxas` agrees (".sat modifier required for instruction
'cvt.pack'"). A rounding modifier or `.ftz` is not of the section; `ptxas` agrees.

**What the probe ran.** `scripts/probes/cvt-pack.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, compares the device with the section as read in Python, line by
line from the semantics block with the clamp of the Description, not with the model: the
eight forms on each pair of 61 values at the edges of the types as `a` and `b` (with eight
values of `c` in turn) and on 6,000 random triples, and 40 cases of operands (wider
registers, constants of 32 bits and more, components, `.u32` and `.f32` as `c`, guards), the
two deviations (destinations of 64 and 128 bits whose old value is live, and `.b128`
registers as `a` or `b`) and their controls; `--optimized` runs the same with `ptxas -O3`,
where D37 gives bits above 32 that vary from run to run and D38 the same as at `-O0`.
`scripts/probes/cvt-pack-vectors.py` writes the results of the edge pairs into
`Tests/Instructions/CvtPackVectors.lean`, and there the model (`value`) is checked against
every row. Random programs are those of `lake exe instrfuzz` (`genCvtPack`): every form,
destinations of 32 bits and components, sources of 32 and 64 bits (`.b128` as `c`, and as `b` of `.u16` and `.s16`, D38), constants,
guards.

**A guard that does not hold** is compared with the spec by the probe, with a register as
destination, and not with the model; the random programs have `cvt.pack` under guards,
plain and negated, and do not record whether a guard held.

**Versions and targets.** "Introduced in PTX ISA version 6.5", "Requires `sm_72` or
higher", "Sub byte types (.u4/.s4 and .u2/.s2) requires `sm_75` or higher": every form
names `feature`, the sub-byte forms also `subByteFeature` (`Instructions/Features.lean`).
`ptxas` was asked for the versions of the grid of `scripts/probes/gating.py` (6.3, 6.4, 7.0
and later) on its targets, which are all `sm_75` or higher: it refuses `cvt.pack` under
6.4 and takes it under 7.0. That 6.5 is the version is from the text of the spec and the
model's examples (`Tests/Instructions/CvtPack.lean`); `sm_72` is from the text only.

**Where this follows `ptxas`, which is narrower than the text of the section**: a special
register is not a source ("Special register argument not allowed for instruction
'cvt.pack'"), and the bit bucket is not a destination.

**Where this follows the spec, and `ptxas` takes more**: `.sat` after `.convertType` or
twice (the order of the syntax, each modifier once); a further modifier `.pred` after
`.pack`; a `.f16x2` register as destination or
as `a` or `b`, which is not compatible with `.u32` or `.s32` (5.2.1, and 9.4.1 widens only
the integer and bit-size registers for an integer type); the name of a device function or of
the kernel, or a variable with an offset (`g+4`), as `a`, `b` or `c`, which the spec gives to
`mov` (9.7.10.3). Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`, and
those the sweep reaches a line of `units/9.7.10.25.marks`.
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

/-- The register of an operand is wider than 32 bits. -/
def wide (x : LAtom) : Bool :=
  match x with
  | .reg r _ => decide (32 < r.type.base.width)
  | _        => false

/-- The register of an operand has 128 bits. -/
def is128 (x : LAtom) : Bool :=
  match x with
  | .reg r _ => r.type.base.width == 128
  | _        => false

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
              else if wide dst then
                unsupported "cvt.pack: a destination of more than 32 bits, which the device does not zero-extend where its old value is live (docs/deviations.md, D37)"
              else if is128 a || (is128 b && !cs.isEmpty) then
                unsupported "cvt.pack: a .b128 register as a, or as b with c, with which the device reads the operands shifted (docs/deviations.md, D38)"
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
