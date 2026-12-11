module

public import PTXLean.Instructions.SetpHalf

/-!
# `set`, half precision (9.7.8.1)

```
set.CmpOp{.ftz}.f16.stype            d, a, b;
set.CmpOp.BoolOp{.ftz}.f16.stype     d, a, b, {!}c;
set.CmpOp.bf16.stype                 d, a, b;
set.CmpOp.BoolOp.bf16.stype          d, a, b, {!}c;
set.CmpOp{.ftz}.dtype.f16            d, a, b;          .dtype = { .u16, .s16, .u32, .s32 }
set.CmpOp.BoolOp{.ftz}.dtype.f16     d, a, b, {!}c;
set.CmpOp.dtype.bf16                 d, a, b;          .dtype = { .u16, .s16, .u32, .s32 }
set.CmpOp.BoolOp.dtype.bf16          d, a, b, {!}c;
set.CmpOp{.ftz}.dtype.f16x2          d, a, b;          .dtype = { .f16x2, .u32, .s32 }
set.CmpOp.BoolOp{.ftz}.dtype.f16x2   d, a, b, {!}c;
set.CmpOp.dtype.bf16x2               d, a, b;          .dtype = { .bf16x2, .u32, .s32 }
set.CmpOp.BoolOp.dtype.bf16x2        d, a, b, {!}c;

.CmpOp  = { eq, ne, lt, le, gt, ge, equ, neu, ltu, leu, gtu, geu, num, nan };
.BoolOp = { and, or, xor };
.stype  = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f16, .f32, .f64 };
```

"Compares two numeric values and optionally combines the result with another predicate value
by applying a Boolean operator." Where the result is true, "0xffffffff is written for
destination types .u32/.s32. 0xffff is written for destination types .u16/.s16. 1.0 in target
precision floating point format is written for destination type .f16, .bf16"; where it is
false, 0 (`0.0`). "If the source type is .f16x2 or .bf16x2 then result of individual operations
are packed in the 32-bit destination operand": `t[i] = (fA[i] CmpOp fB[i])`, `fA[0] = a[0:15]`,
`fA[1] = a[16:31]`, and `d[i]` is `0xffff` (`.u32`, `.s32`) or 1.0 (`.f16x2`, `.bf16x2`) where
`BoolOp(t[i], c)` holds. The Semantics of the section tests `stype == .bf16x2` and
`stype == .bf16` where the Description, and the line of `.f16` beside each, say the destination
type: read as written, `set.lt.u32.bf16x2` would write 1.0 in a half where `lt` holds, and
`set.lt.bf16.f32` all ones. This follows the Description, and so does the device (the probe:
`0xffff` in each half for `.u32.bf16x2`, `0x3f80` for `.bf16.f32`, `0xffffffff` for
`.u32.bf16`).

| Form | | Checked |
|---|---|---|
| `.f16` and `.bf16` destinations with the twelve source types (`.b16`, `.b32`, `.b64` with `eq`, `ne`; the unsigned and signed types with `eq` to `ge`; `.f16`, `.f32`, `.f64` with the fourteen comparisons), `.ftz` with `.f16` and `.f32` sources and the destination `.f16` | defined: 1.0 in the destination's format (`0x3c00`, `0x3f80`) where the comparison holds, 0 where not; the comparison of `setp` for the source type (`Setp.holds`), that of half-precision `setp` for `.f16` (`SetpHalf.holds`) | the device: the probe with every pair of the edges of the source type for each of these forms; random programs |
| `.u16`, `.s16`, `.u32`, `.s32` with `.f16` (with `.ftz` and without) and with `.bf16` | defined: `0xffff` (16 bits) or `0xffffffff` where it holds, 0 where not | the same, nineteen edges of the format, every pair |
| `.f16x2`, `.u32`, `.s32` with `.f16x2` (with `.ftz` and without); `.bf16x2`, `.u32`, `.s32` with `.bf16x2` | defined: the two elements compared as half-precision `setp` compares them, `0x3c00`, `0x3f80` or `0xffff` in the half of each where it holds | the same, each pair of the nineteen edges in element 0 and in element 1 |
| the forms of these three lines | 38 pairs of a destination type and a source type, 490 forms without a Boolean operator (`Tests/Instructions/SetHalf.lean` counts them from the decoder) | |
| any of these with `.and`, `.or`, `.xor` and a third source `c` or `!c`, or a constant (not with a `.bf16` type) | defined: `BoolOp(t[i], c)` decides each element | the device: the probe with each operator, comparisons that hold and that do not, `c` true and false, complemented, twelve constants; each operator with `.ftz` and without, with `.f16`, `.f16x2` and `.f32` sources and a subnormal operand that `.ftz` makes zero; random programs |
| the destination a register of a type compatible with the destination type (5.2.1: `.f16` or `.b16` for `.f16`; `.b16` for `.bf16`; `.u16`, `.s16`, `.b16` for `.u16` and `.s16`; `.u32`, `.s32`, `.b32` for `.u32` and `.s32`; `.f16x2` or `.b32` for `.f16x2`; `.b32` for `.bf16x2`), or a component of a vector register of one; the sources registers compatible with the source type, components, and for a source type that is not half precision constants of it, as for `set` (9.7.7.1) | defined | the probe: each of these destination register types, components `.x` and `.y` of a `.v2` register as destination (the other component read after the case), every register type each source type takes (`.f16`, `.b16` for `.f16`; `.b16` for `.bf16`; `.b32`, `.f16x2` for `.f16x2`; `.b32` for `.bf16x2`; for each other source type every type of 5.2.1: the bit-size type of a size every type of that size, `.f16x2` among those of 32 bits, an integer type the integer and bit-size types of its size, `.f32` and `.f64` themselves and the bit-size type), components of `.v2` registers as sources, one register as both sources, the register of a source as destination, constants (`0f`, `0d`, decimal, integer) as sources, also two; random programs (registers of the fuzzer's pool, which has no `.f16` or `.f16x2` register, components of the `.v4 .b32` register, constants) |
| a guard with the destination types `.u16`, `.s16`, `.f16x2`, `.bf16x2`, and `.u32` or `.s32` with a packed source type | defined (the core skips an instruction whose guard does not hold) | the probe: a guard that holds and one that does not, also negated, over seven values before, with and without `.xor`; random programs |
| a guard with the destination type `.f16` or `.bf16`, or `.u32` or `.s32` with `.f16` or `.bf16` | **refused** (`unsupported`): where the guard does not hold, the device changes the destination, as with `set` of 9.7.7.1 (`docs/deviations.md`, D27) | the probe: the integer destinations get the sign extension of their low 16 bits; the `.f16` and `.bf16` ones a number made from bits outside the register (260 to 292 cases changed) |
| a component of a vector register as destination under a guard | **refused** (`unsupported`, D1) | `scripts/probes/instructions.sh` |
| `.bf16` with `.f32` sources, a double-precision constant (`0d`, or a decimal number) as a source | **refused** (`unsupported`): the device compares the low 32 bits of the double and not the single it stands for (`docs/deviations.md`, D40); the destination `.f16`, `.f64` sources and `0f` constants are as the section says (`constantsAgree`) | the probe: `0d` and decimal constants as `a` and as `b`, beside a register and beside a `0f` constant, with values that tell the readings apart; the deviating words recorded |
| a constant third source that is not zero and whose low 32 bits are zero (`0x100000000`) | **refused** (`unsupported`): the spec reads it as true (4.5.3), the device as false (D4) | the probe records sixty such cases |
| a comparison other than `eq` and `ne` with a bit-size source type, or than `eq` to `ge` with an integer one; `.ftz` with another source type than `.f16`, `.f16x2` and `.f32`; a constant third source with a `.bf16` type; a constant as a source of a half-precision type | invalid: `ptxas` is narrower than the text here ("Mismatch between instruction type and comparison qualifier", "Illegal modifier '.ftz'", "Arguments mismatch"), and the model follows it. The `.CmpOp` of the section has the fourteen comparisons with every `.stype`, and `{.ftz}` stands with every `.stype` of `set.CmpOp.f16.stype` | `ptxas` (`scripts/probes/instructions.sh`) |
| `lo`, `ls`, `hi`, `hs` with an unsigned source type; `set.CmpOp.bf16.bf16`; an `.f16x2` register as destination of `.u32` or `.s32`, or as a source of `.u32` or `.s32`; the modifiers in another order than the syntax's; `.pred` as a modifier; a variable with an offset, a device function or the kernel as a source; a single-precision constant where `.f64` is expected | invalid (`STRICTER`): not in the syntax of the section, or not compatible (5.2.1) | `ptxas` takes each (`units/9.7.8.1.marks`, `scripts/probes/instructions.sh`) |
| any other pair of types (`.f32.f16`, `.f16.bf16`, `.b16.f16`, `.u16.f16x2`, `.f16.f16x2`, ...), `.ftz` with a `.bf16` type or twice, a rounding modifier, two Boolean operators, an operator without `c` or `c` without one, the bit bucket, a register of another type or size, a special register, a vector as an operand | invalid | `ptxas` rejects each (`scripts/probes/instructions.sh`) |

**The comparisons.** "The ordered comparisons are eq, ne, lt, le, gt, ge. If either operand is
NaN, the result is False", the unordered ones are then true, `num` false and `nan` true. For a
half-precision source type an element is compared in its format with half-precision `setp`
(9.7.8.2, `SetpHalf.holds`, `.ftz` flushing a subnormal input to a zero of its sign), for
another source type with `setp` (9.7.7.2, `Setp.holds`): signed or unsigned by the source
type, `.ftz` for `.f32` (`holdsAt_half`, `holdsAt_other`). Which comparison goes with a source
type that is not floating point the section does not say; `ptxas` takes those `setp` has for
it, and of them those of the `.CmpOp` of this section (`cmps`): `lo`, `ls`, `hi`, `hs`, which
`ptxas` takes with an unsigned type, are not in it.

**The third source** is read as for `setp` (`Setp.isThird`, `Setp.thirdAgrees`): a predicate
register, its complement, or a constant, "zero is False, non-zero is True" (4.5.3), defined
where the device reads it so (D4).

**What the probe ran.** `scripts/probes/set-half.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the model:
38,210 cases, each running the instruction once for every destination type its source type
has (or for the one of a case with another destination), each destination holding
`0x5a5a5a5a` cut to its width before: the grid of the edges (nineteen for `.f16` and `.bf16`,
in each element of the packed types; nine for `.f32` and `.f64`: both zeros, one, minus one,
the smallest subnormal and the largest finite number, an infinity, a quiet and a signalling
NaN; eight for an integer type) for every comparison, source type and `.ftz`; the Boolean
operators, also with `.ftz`; the guards; the operand shapes of the table; the eight examples
of the section.
Every case is as the section says but those of D4 (sixty), D27 and D40; with the optimizer on
(`set-half.py -O3`, run on 2026-12-11 with exit status 0) the same. `scripts/probes/set-half-vectors.py` writes what the device gives
into `Tests/Instructions/SetHalfVectors.lean` for the cases in which the instruction is
executed, leaving out every destination type whose form the decoder refuses (a guard with a
form of D27, a double-precision constant with `.bf16.f32`, D4), also where the device happens
to agree (37,064 rows), and `value` is checked against it there. The cases under a guard that does not hold are compared with the spec by the probe
only.

**Random programs** are those of `lake exe instrfuzz`, whose generator `genSetHalf` has the
four half-precision source types two times in three and otherwise `.f32`, `.f64`, `.u32`,
`.s16`, `.b16`, every destination type of the source type, every comparison of it, `.ftz`,
the Boolean operators with a register, its complement or a constant, constants as sources of
the types that are not half precision, components of the `.v4 .b32` register, and guards where
they are defined. A program does not record whether a guard held.

**Versions and targets.** "Introduced in PTX ISA version 4.2", "Requires `sm_53` or higher":
the half-precision arithmetic and comparison (`halfFeature`). "`set.{u16, u32, s16, s32}.f16`
and `set.{u32, s32}.f16x2` are introduced in PTX ISA version 6.5" (`intFeature`, named as
`ptxas` names it). The `.bf16` forms, "introduced in PTX ISA version 7.8" and requiring
"`sm_90` or higher", name the feature `set.bf16` or, with `.bf16x2`, `set.bf16x2`, as `ptxas`
does. Feature rows in `Instructions/Features.lean`; `scripts/probes/gating.py` (`set-half-*`)
compares them with `ptxas` on its grid.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace SetHalf

open Setp (Cmp BoolOp)

/-- The source types with the destination type `.f16` or `.bf16` (`.stype`): those of `set`
(9.7.7.1) and `.f16`. -/
def stypes : List DataType := CompareSelect.types ++ [.f16]

/-- The destination types with `.f16` or `.bf16` as source type. -/
def intDtypes : List DataType := [.u16, .s16, .u32, .s32]

/-- The pairs of a destination type and a source type the syntax has:
`set.CmpOp.f16.stype`, `set.CmpOp.bf16.stype`, `set.CmpOp.dtype.f16` and
`set.CmpOp.dtype.bf16` with `.dtype = { .u16, .s16, .u32, .s32 }`,
`set.CmpOp.dtype.f16x2` with `.dtype = { .f16x2, .u32, .s32 }`, `set.CmpOp.dtype.bf16x2`
with `.dtype = { .bf16x2, .u32, .s32 }`. -/
def shape (dt st : DataType) : Bool :=
  ((dt == .f16 || dt == .bf16) && stypes.contains st) ||
  (intDtypes.contains dt && (st == .f16 || st == .bf16)) ||
  ((dt == .f16x2 || dt == .u32 || dt == .s32) && st == .f16x2) ||
  ((dt == .bf16x2 || dt == .u32 || dt == .s32) && st == .bf16x2)

/-- The destination types the syntax gives a source type. -/
def dtypesOf (st : DataType) : List DataType :=
  [DataType.f16, .bf16, .u16, .s16, .u32, .s32, .f16x2, .bf16x2].filter (shape · st)

/-- `.ftz` goes with the source types `.f16`, `.f16x2` and `.f32`, and not with a `.bf16`
type: the syntax has `{.ftz}` on the lines of `.f16` and `.f16x2` only, and `ptxas`
refuses it with the other source types of `set.CmpOp.f16.stype` ("Illegal modifier"). -/
def ftzFits (dt st : DataType) : Bool :=
  [DataType.f16, .f16x2, .f32].contains st && !Half.brain dt

/-- The comparisons of the section (`.CmpOp`), those for floating point; with a source type
that is not floating point those of them that `setp` has for it (`Setp.cmpsOf`). -/
def cmps (st : DataType) : List Cmp :=
  (Setp.cmpsOf st).filter fun c => (Setp.cmpsOf .f32).contains c

/-- `set.cmp{.op}{.ftz}.dt.st d, a, b{, c}`. -/
structure Form where
  cmp  : Cmp
  ftz  : Bool
  dt   : DataType
  st   : DataType
  d    : LAtom
  a    : LAtom
  b    : LAtom
  comb : Option (BoolOp × LAtom)
deriving DecidableEq, Repr

/-- A `set` is one of this file's: it names a half-precision type among its modifiers. -/
def claims (i : LInstr) : Bool :=
  i.opcode == "set" && i.mods.any (Half.typeNames.contains ·)

/-- The pair of types is one of the syntax, the comparison goes with the source type, and
the operands can be read and written. -/
def Form.typed (f : Form) : Bool :=
  shape f.dt f.st && (cmps f.st).contains f.cmp && (!f.ftz || ftzFits f.dt f.st) &&
    isRegister f.d && Sem.canWrite f.dt f.d && Sem.canRead f.st f.a && Sem.canRead f.st f.b &&
    f.comb.all fun (_, c) => Sem.canRead .pred c

/-- A guard is defined: the destination is not `.f16` or `.bf16`, and not `.u32` or `.s32`
with a 16-bit source type. Where the guard does not hold the device changes the
destination in those forms, as with `set` of 9.7.7.1 (`docs/deviations.md`, D27). -/
def guardAgrees (dt st : DataType) : Bool :=
  !(dt == .f16 || dt == .bf16) && !((dt == .u32 || dt == .s32) && st.width == 16)

/-- A double-precision constant (written `0d...` or as a decimal number). -/
def isDouble : LAtom → Bool
  | .imm (.f64 _) => true
  | _             => false

/-- The sources are read as the spec says by the device: with the destination type `.bf16`
and the source type `.f32`, no double-precision constant is a source. There the device
compares the low 32 bits of the double and not the single it stands for:
`set.eq.bf16.f32 d, 0d3ff8000000000000, r` with `r` 1.5 writes 0, as does `1.5` in place of
the `0d` constant, and so does `0f3fc00000` in place of `r`. With `.f16`, with `.f64` sources
and with `0f` constants it is as the spec says (`scripts/probes/set-half.py`;
`docs/deviations.md`, D40). -/
def constantsAgree (dt st : DataType) (a b : LAtom) : Bool :=
  !(dt == .bf16 && st == .f32 && (isDouble a || isDouble b))

/-- A source: for a half-precision source type a register or a component of one (`ptxas`
takes no constant there); otherwise also a constant of the source type, as for `set`. -/
def source (st : DataType) (a : LAtom) : Bool :=
  (if Half.types.contains st then isRegister a else isValue a) && Sem.canRead st a

/-- The operands, checked: `d` a register or a component of one of a type compatible with
the destination type (5.2.1), `a` and `b` sources (`source`); then what is not defined. -/
def operands (guarded : Bool) (cmp : Cmp) (ftz : Bool) (dt st : DataType) (d a b : LAtom)
    (comb : Option (BoolOp × LAtom)) : Except DecodeError Form :=
  if !(isRegister d && Sem.canWrite dt d) then
    invalid "set: the destination is a register of the destination type"
  else if !(source st a && source st b) then
    invalid "set: a source does not fit the source type"
  else if guarded && !Sem.guardSafe d then
    unsupported "set: a guarded write to a component of a vector register"
  else if guarded && !guardAgrees dt st then
    unsupported "set: a guard with the destination type .f16 or .bf16, or .u32 or .s32 with \
      a 16-bit source type (D27)"
  else if !constantsAgree dt st a b then
    unsupported "set.bf16.f32: a double-precision constant as a source (D40)"
  else if !(comb.all fun (_, c) => Setp.thirdAgrees c) then
    unsupported "set: a constant third source of more than 32 bits"
  else .ok ⟨cmp, ftz, dt, st, d, a, b, comb⟩

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let cmpsHere := i.mods.filterMap (Setp.cmpNames.lookup ·)
  let bools := i.mods.filterMap (Setp.boolNames.lookup ·)
  let ftzs := i.mods.filter (· == "ftz")
  let rest := i.mods.filter fun m =>
    (Setp.cmpNames.lookup m).isNone && (Setp.boolNames.lookup m).isNone && m != "ftz"
  let ftz := !ftzs.isEmpty
  if rest.any (Setp.rounding.contains ·) then invalid "set: a rounding modifier"
  else if ftzs.length > 1 then invalid "set: .ftz twice"
  else
    match cmpsHere, rest with
    | [cmp], [dn, sn] =>
      if bools.length > 1 then invalid "set: two Boolean operators"
      else if !Setp.inOrder i.mods then
        invalid "set: the modifiers are not in the order of the syntax: CmpOp, BoolOp, .ftz, \
          .dtype, .stype"
      else
        match DataType.ofName? dn, DataType.ofName? sn with
        | some dt, some st =>
          if !shape dt st then invalid "set: a pair of types half-precision set does not have"
          else if ftz && !ftzFits dt st then invalid "set: .ftz does not go with these types"
          else if !(cmps st).contains cmp then
            invalid "set: a comparison that does not go with the source type"
          else
            match bools, i.operands.mapM atom? with
            | [], some [d, a, b] => operands i.guarded cmp ftz dt st d a b none
            | [op], some [d, a, b, c] =>
              if !(Setp.isThird c && Sem.canRead .pred c) then
                invalid "set: the third source is not a predicate"
              else if (Half.brain dt || Half.brain st) && isConstant c then
                -- `ptxas` takes no constant here ("Arguments mismatch").
                invalid "set: a constant third source with a .bf16 type"
              else operands i.guarded cmp ftz dt st d a b (some (op, c))
            | [], some [_, _, _, _] => invalid "set: a third source needs a Boolean operator"
            | _, _ => invalid "set: a destination and two sources are expected, and a third \
                        source with a Boolean operator"
        | _, _ => invalid "set: not a type"
    | [], _ => invalid "set: a comparison is required"
    | [_], _ => invalid "set: two types, the destination type and the source type, are expected"
    | _, _ => invalid "set: more than one comparison"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- The feature of `set` with a `.bf16` type and not `.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16Feature : Feature := ⟨"set.bf16"⟩

/-- The feature of `set` with `.bf16x2` (PTX 7.8, `sm_90`). -/
def bf16x2Feature : Feature := ⟨"set.bf16x2"⟩

/-- The feature of `set.{u16, u32, s16, s32}.f16` and `set.{u32, s32}.f16x2` (PTX 6.5), as
`ptxas` names it. -/
def intFeature : Feature := ⟨"half precision floating point set instruction with integer result"⟩

/-- What the form needs to be available: its two types, and the instruction with them. -/
def features (f : Form) : List Feature :=
  f.st.feature?.toList ++ (if f.dt == f.st then [] else f.dt.feature?.toList) ++
    (if f.st == .bf16x2 then [bf16x2Feature]
     else if f.dt == .bf16 || f.st == .bf16 then [bf16Feature]
     else halfFeature :: (if f.dt.elem.isFloat then [] else [intFeature]))

/-! ## What the instruction computes -/

/-- Whether the comparison holds of element `i` of the sources: for a half-precision source
type the comparison of `SetpHalf` (`SetpHalf.holds`, shared with 9.7.8.2), for another that
of `setp` (`Setp.holds`), which has one element. -/
def holdsAt (c : Cmp) (ftz : Bool) (st : DataType) (x y : BitVec st.width) (i : Nat) : Bool :=
  if Half.types.contains st then SetpHalf.holds c ftz st x y i else Setp.holds c ftz st x y

/-- `BoolOp(t[i], c)`, or `t[i]` without a Boolean operator: the result of element `i`. -/
def result (f : Form) (x y : BitVec f.st.width) (c : Bool) (i : Nat) : Bool :=
  match f.comb with
  | none         => holdsAt f.cmp f.ftz f.st x y i
  | some (op, _) => op.apply (holdsAt f.cmp f.ftz f.st x y i) c

/-- The bits written for true in an element of `w` bits of the destination type `dt`: 1.0
in `.f16` (`0x3c00`) for `.f16` and `.f16x2`, 1.0 in `.bf16` (`0x3f80`) for `.bf16` and
`.bf16x2`, all ones for an integer type ("0xffffffff is written for destination types
`.u32`/`.s32`. 0xffff is written for destination types `.u16`/`.s16`", and `0xffff` in each
half of a packed result). False is 0 in each. -/
def trueBits (dt : DataType) (w : Nat) : Nat :=
  if dt == .f16 || dt == .f16x2 then 0x3c00
  else if dt == .bf16 || dt == .bf16x2 then 0x3f80
  else 2 ^ w - 1

/-- The value written: for a packed source type the two results side by side, element 0 in
bits 0 to 15; otherwise the one result in the whole destination. -/
def value (f : Form) (x y : BitVec f.st.width) (c : Bool) : BitVec f.dt.width :=
  let bit (i w : Nat) : Nat := if result f x y c i then trueBits f.dt w else 0
  if f.st.count == 2 then BitVec.ofNat _ (bit 0 16 + bit 1 16 * 0x10000)
  else BitVec.ofNat _ (bit 0 f.dt.width)

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.st f.a
  let y ← Sem.read f.st f.b
  let c ← match f.comb with
    | none        => pure false
    | some (_, a) => do
      let v ← Sem.read .pred a
      pure (v != 0)
  Sem.write f.dt f.d (value f x y c)
  pure .next

/-! ## Beside `setp` -/

/-- For a half-precision source type the comparison of an element is that of half-precision
`setp` with the same comparison, `.ftz`, type and sources. -/
theorem holdsAt_half {st : DataType} (h : Half.types.contains st = true) (c : Cmp) (ftz : Bool)
    (x y : BitVec st.width) (i : Nat) : holdsAt c ftz st x y i = SetpHalf.holds c ftz st x y i := by
  unfold holdsAt; rw [h]; rfl

/-- For another source type it is that of `setp` (9.7.7.2), as for `set` of 9.7.7.1. -/
theorem holdsAt_other {st : DataType} (h : Half.types.contains st = false) (c : Cmp)
    (ftz : Bool) (x y : BitVec st.width) (i : Nat) : holdsAt c ftz st x y i = Setp.holds c ftz st x y := by
  unfold holdsAt; rw [h]; rfl

end SetHalf

end Instructions

end PTX
