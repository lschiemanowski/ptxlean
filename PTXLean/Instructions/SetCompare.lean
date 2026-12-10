module

public import PTXLean.Instructions.Setp

/-!
# `set` (9.7.7.1)

```
set.CmpOp{.ftz}.dtype.stype         d, a, b;
set.CmpOp.BoolOp{.ftz}.dtype.stype  d, a, b, {!}c;

.CmpOp  = { eq, ne, lt, le, gt, ge, lo, ls, hi, hs, equ, neu, ltu, leu, gtu, geu, num, nan };
.BoolOp = { and, or, xor };
.dtype  = { .u32, .s32, .f32 };
.stype  = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64 };

set.CmpOp.type                      d, a, b;

.CmpOp = { eq, ne, lt, le, gt, ge, lo, ls, hi, hs };
.type  = { .u8x4, .s8x4, .u16x2, .s16x2 };
```

"Compares two numeric values and optionally combines the result with another predicate
value by applying a Boolean operator. If this result is True, 1.0f is written for
floating-point destination types, and 0xffffffff is written for integer destination types.
Otherwise, 0x00000000 is written": `t = (a CmpOp b) ? 1 : 0`, `d = BoolOp(t, c) ? 1.0f :
0x00000000` for `.f32` and `? 0xffffffff : 0x00000000` for `.u32` and `.s32`. For the packed
types each half word or quarter word of `a` is compared with that of `b`, and gets
`0xffff` or `0xff` where the comparison holds and 0 where it does not.

The file is `SetCompare.lean`: `Instructions/Set.lean` is the table of the instruction set.

| Form | | Checked |
|---|---|---|
| `.b16`, `.b32`, `.b64` sources with `eq`, `ne`; `.u16`, `.u32`, `.u64` with `eq`, `ne`, `lt`, `le`, `gt`, `ge`, `lo`, `ls`, `hi`, `hs`; `.s16`, `.s32`, `.s64` with `eq`, `ne`, `lt`, `le`, `gt`, `ge`; `.f32` (with `.ftz` and without) and `.f64` with the fourteen floating-point comparisons; each with the destination types `.u32`, `.s32` and `.f32` | defined: the comparison of `setp` (`Setp.holds`), and `0xffffffff` (`.u32`, `.s32`) or `0x3f800000`, 1.0 (`.f32`) where it holds, 0 where it does not | the device: random programs, and the probe with every pair of the edges of the source type, for each of the ninety-six forms and each destination type |
| any of these with `.and`, `.or`, `.xor` and a third source `c` or `!c` | defined: `BoolOp(t, c)` decides the value | the device: random programs, and the probe with every pair of three edges, each operator, `c` true and false and the complement of either, for each of the ninety-six forms and each destination type; constants as `c` |
| any of them, against `setp` | `set` writes all ones or 1.0 exactly where `setp` with the same comparison, `.ftz`, type and sources gives its first destination true (`result_eq_setp`, `value_eq_true_iff_setp`) | proved; and on the device in every case of the probe, `setp` run beside `set` |
| a constant third source that is not zero and whose low 32 bits are zero (`0x100000000`) | **refused** (`unsupported`): the spec reads it as true (4.5.3), the device as false, as with `setp` (`docs/deviations.md`, D4) | the probe records fifteen such cases |
| a guard with the destination type `.f32`, or with a source type of 16 bits | **refused** (`unsupported`): where the guard does not hold, the device changes the destination (`docs/deviations.md`, D27) | the probe: every source type with every destination type under four guards, with and without a Boolean operator, over seven values before |
| a component of a vector register as destination under a guard | **refused** (`unsupported`, D1) | the probe records what the device gives |
| `.u16x2`, `.s16x2` with `eq`, `ne`, `lt`, `le`, `gt`, `ge`, and `lo`, `ls`, `hi`, `hs` with `.u16x2`; the same with `.u8x4`, `.s8x4` | defined, **from the spec only** (PTX 9.4, `sm_107f`, which the `ptxas` at hand does not know): each element compared as the element type says, `0xffff` or `0xff` where it holds | examples of the comparisons; the feature table; `scripts/probes/gating.py` shows that `ptxas` refuses `set.ge.s16x2` on each of the eighteen versions (PTX 6.3 to 9.2) and nine targets (`sm_75` to `sm_120a`) of its grid |
| half-precision `set` (9.7.8.1): a destination type `.f16`, `.bf16`, `.f16x2` or `.bf16x2`, `.u16` or `.s16` with `.f16` or `.bf16`, or a source type `.f16`, `.bf16`, `.f16x2` or `.bf16x2` | **not defined** (`unsupported`): section 9.7.8.1, a unit of its own. Its forms are told apart from what is not PTX: the pairs of types of its syntax, its comparisons, `.ftz` not with `.bf16` and `.bf16x2`, registers of the types as operands | `ptxas` |

**The comparisons** are those of `setp` (`Instructions/Setp.lean`): which comparison goes
with which source type (`Setp.cmpsOf`, by the Integer Notes and the Floating Point Notes,
which are the same text in 9.7.7.1 and 9.7.7.2), what each says (`Setp.holds`: signed or
unsigned by the source type, IEEE 754 comparisons of the values with an ordered comparison
false and an unordered one true with a NaN, `num` and `nan`), `.ftz` with `.f32` sources
only ("set.ftz.dtype.f32 flushes subnormal inputs to sign-preserving zero"; "Modifier .ftz
applies only to .f32 comparisons"), and the Boolean operators. The source types are those
of the group (`CompareSelect.types`). `ptxas` refuses what the Notes rule out ("Mismatch
between instruction type and comparison qualifier", "Illegal modifier '.ftz'"), and so does
the decoder.

**The destination** is a register or a component of a vector register of a type compatible
with the destination type (5.2.1): `.u32`, `.s32` or `.b32` for `.u32` and `.s32`, `.f32` or
`.b32` for `.f32`. So it is exactly 32 bits wide, and there is nothing beyond the result in
it: a register wider than the destination type (`.u64`, `.b64`, `.f64`) is not a
destination, as with every instruction of the ordinary rule (and the group's rule,
`CompareSelect`), and `ptxas` refuses it too ("Arguments mismatch"), as it refuses a
narrower one, a predicate and the bit bucket. The section does not give the bit bucket as a
destination. A component of a vector register is a destination without a guard, and the
device writes it as the section says (the probe: `.x` and `.y` of a `.v2 .u32` register
with `.u32` and `.s32`, and of a `.v2 .f32` register with `.f32`, four comparisons each, the
other component read after the case).

**The sources** `a` and `b` are registers of a type compatible with the source type,
components of a vector register, or constants of the source type: an integer for an integer
or bit-size type, its low bits (4.5.1), and a floating-point constant for `.f32` and
`.f64` (`Const.toBits?`). The third source `c` is a predicate register, its complement
(`!c`, "{!}c"), or a constant, which "is interpreted as a predicate" (4.5.3), only with a
Boolean operator; `ptxas` refuses a third source without one ("Boolean operation is
required") and a Boolean operator without one.

**The modifiers** stand in the order of the syntax: the comparison, the Boolean operator,
`.ftz`, the destination type, the source type (`Setp.inOrder`; the first type is the
destination type).

**The packed types** are defined from the text of the spec only: "set with .u8x4, .s8x4,
.u16x2, .s16x2 introduced in PTX ISA version 9.4", "supported on following family-specific
architectures: sm_107f or higher in the same family", and the `ptxas` at hand takes
`.version 9.2` at most ("Unexpected instruction types specified for 'set'"). The syntax
gives them the comparison and the type, and no `.ftz`, Boolean operator or third source.
"All operands must be of type .b32": `d`, `a` and `b` are `.b32` registers or components of
a vector register of `.b32` (the packed type takes no other register type), and `a` and `b`
may also be constants, which have the type `.b32` as integers do (4.5): a constant is read
as its 32-bit value and compared lane by lane (`set.lt.u16x2 d, 0, 1` gives `0x0000ffff`:
`0 < 1` in the low half word, `0 < 0` in the high one; `packedSource`, `readPacked`). This is
from the text only, like the whole packed form: `ptxas` refuses a constant with the packed
types of `add`, `min` and `max` (`scripts/probes/instructions.sh`: `addp-constant`,
`minint-packed-constant`), and an assembler that knows the packed `set` may refuse it too. The ten comparisons of the second syntax block go with `.u16x2` and `.u8x4`; with
`.s16x2` and `.s8x4` the six of `eq` to `ge`, because the Integer Notes give `lo`, `ls`,
`hi`, `hs` "for unsigned values" (`Setp.cmpsOf` of the element type). Under a guard a
component is refused as destination (D1); what the device does with a guarded packed `set`
is not known, as nothing of the packed types can be run here.

**Where this follows the spec, and `ptxas` takes more** (`STRICTER`, each a probe of
`scripts/probes/instructions.sh`, and those the sweep tries marks of it in
`units/9.7.7.1.marks`): the modifiers in another order (`set.and.lt.u32.u32`,
`set.u32.lt.u32`, `set.ftz.lt.u32.f32`, `set.lt.ftz.and.u32.f32`, `set.lt.u32.f32.ftz`,
`set.lt.u32.and.u32`); `.pred` among the modifiers; the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as `a` or `b`; a
single-precision constant where `.f64` is expected; an `.f16x2` register as the
destination with `.s32` or as a source with `.u32`, which 5.2.1 does not make compatible;
and `lo` with half-precision `set`, whose comparisons are those for floating point. What the
device does with these was not looked at.

**Where this follows `ptxas`, which is narrower than the text of the section**: nowhere this
unit found. A special register is not a source, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10).

**What the probe ran.** `scripts/probes/set.py`, on an RTX 5090 with the module assembled by
`ptxas -O0`, compares the device with the section as read in Python, not with the model;
each destination holds `0x5a5a5a5a` before the case, so that a write shows. It runs `setp`
with the same comparison, Boolean operator, `.ftz`, type and sources beside every case,
and asks that `set` wrote all ones or 1.0 exactly where `setp` gave true. It has 31,025
cases: the grid of the edges, every pair of the edges of the source type (eight for an
integer type of `n` bits, 0, 1, 2, `2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 2` and
`2^n - 1`; nineteen for `.f32` and `.f64`: both zeros, 1, -1, 2, the smallest and the
largest subnormal number of either sign, the smallest normal number of either sign, the
largest finite number of either sign, both infinities, a quiet NaN of either sign and a
signalling NaN of either sign) for each of the ninety-six forms, 18,618 cases, each with
the three destination types; the grid of the Boolean operators, every pair of three edges
(0, `2^(n-1)`, `2^n - 1`; 1, minus infinity and a quiet NaN) with each operator and `c` a
predicate register that is false or true and the complement of one that is false or true,
for each of the ninety-six forms, 10,368 cases, each with the three destination types;
twelve constants as `c` with each operator; the destinations: a `.b32` register, a
component, the register of `a` or of `b`; every source type with every destination type
under a guard that holds, one that does not, and both negated, with and without `.xor`,
over seven values before; integer and floating-point constants as `a` and `b` (`0f`, `0d`
and decimal), registers of the other types of the size and components of a `.v2` register
as sources; and the two examples of `set` of the section. The device gives what the section
says in every case but those of D4 (fifteen), D1 (four) and D27 (the cases under a guard
that does not hold with the destination type `.f32` or a 16-bit source type, which the
probe checks against the rule of D27, and eight with a component); with the optimizer on
(`set.py -O3`) it gives the same. `scripts/probes/set-vectors.py` writes what the device
gives into `Tests/Instructions/SetVectors.lean` for the cases without a guard whose three
destinations are the scalar registers, whose form the model defines: 29,279 rows, each a
pair of sources, a third source, the three words and the result of `setp`, against which
`result`, `value` and `Setp.results` are checked. The other cases (another destination, a
guard) are compared with the spec by the probe only. `Tests/Instructions/SetCompare.lean`
has examples chosen by hand, and one for each case of `set` in
`scripts/probes/instructions.sh`.

**Random programs** are those of `lake exe instrfuzz`, whose generator `genSet` has every
source type with every comparison that goes with it, the three destination types,
registers of the types each takes, components of the `.v4 .b32` register as destination
and as source, constants as sources (integers, and `0f` and `0d` constants for `.f32` and
`.f64`), `.ftz`, each Boolean operator with a predicate register, its complement or a
constant, and guards. Not generated, because not defined: a guard with a component as
destination, with the destination type `.f32` or with a 16-bit source type; the constants
of D4; the packed types. A program does not record whether a guard held, so these programs
do not show that a guard that does not hold was compared; the probe compares it with the
spec.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "set with .f64 source
type requires sm_13 or higher": a form names its two types as features, and `.f64` is a type
from PTX 1.0 on `sm_13` and later (`Instructions/Features.lean`). The packed types have a
row each, PTX 9.4 on `sm_107f` and the higher targets of its family. Asked of `ptxas` for
PTX 9.2 and `sm_120` only.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace SetCompare

open Setp (Cmp BoolOp)

/-- The destination types (`.dtype`). -/
def dtypes : List DataType := [.u32, .s32, .f32]

/-- The source types (`.stype`): those of the group (`CompareSelect.types`). -/
def types : List DataType := CompareSelect.types

/-- The packed types of the third form (`set.CmpOp.type`). -/
def packedTypes : List DataType := [.u16x2, .s16x2, .u8x4, .s8x4]

/-- The names of the packed types. -/
def packedNames : List String := ["u16x2", "s16x2", "u8x4", "s8x4"]

/-- The source types of half-precision `set` (9.7.8.1) with a destination type `.f16` or
`.bf16`. -/
def halfStypes : List String :=
  ["b16", "b32", "b64", "u16", "u32", "u64", "s16", "s32", "s64", "f16", "f32", "f64"]

/-- The half-precision types (9.7.8.1). -/
def halfNames : List String := ["f16", "bf16", "f16x2", "bf16x2"]

/-- A pair of a destination type and a source type of half-precision `set` (9.7.8.1):
`.f16` or `.bf16` with a type of `halfStypes`; `.u16`, `.s16`, `.u32` or `.s32` with `.f16`
or `.bf16`; `.f16x2`, `.u32` or `.s32` with `.f16x2`; `.bf16x2`, `.u32` or `.s32` with
`.bf16x2`. -/
def halfShape (dn sn : String) : Bool :=
  ((dn == "f16" || dn == "bf16") && halfStypes.contains sn) ||
  (["u16", "s16", "u32", "s32"].contains dn && (sn == "f16" || sn == "bf16")) ||
  (["f16x2", "u32", "s32"].contains dn && sn == "f16x2") ||
  (["bf16x2", "u32", "s32"].contains dn && sn == "bf16x2")

/-- The comparisons of half-precision `set`: those for floating point. -/
def halfCmps : List Cmp :=
  [.eq, .ne, .lt, .le, .gt, .ge, .equ, .neu, .ltu, .leu, .gtu, .geu, .num, .nan]

/-- `set.cmp{.op}{.ftz}.dt.st d, a, b{, c}`: the comparison `cmp` of `a` and `b` of the
source type `st`, combined with the third source `c` by the Boolean operator `op` if there
is one, written to `d` as a value of the destination type `dt`. -/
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

/-- The operands of the form can be read and written, and the comparison goes with the
source type. -/
def Form.typed (f : Form) : Bool :=
  (Setp.cmpsOf f.st).contains f.cmp && Sem.canWrite f.dt f.d &&
  Sem.canRead f.st f.a && Sem.canRead f.st f.b && f.comb.all fun (_, c) => Sem.canRead .pred c

/-- A source of a packed form: a `.b32` register or a component of one, which the packed
type takes (`Sem.canRead`), or a constant that has a value of `.b32` (4.5), read as that
32-bit value. -/
def packedSource (t : DataType) : LAtom → Bool
  | .imm c => (c.toBits? .b32).isSome
  | a      => isRegister a && Sem.canRead t a

/-- The value of a source of a packed form: a register as the packed type reads it, a
constant as its 32-bit value. -/
def readPacked (t : DataType) (a : LAtom) : Prog Eff (BitVec t.width) :=
  match a with
  | .imm _ => (Sem.read .b32 a).bind fun v => .pure (v.setWidth t.width)
  | _      => Sem.read t a

/-- `set.cmp.t d, a, b` of a packed type `t`: each half word or quarter word of `a` compared
with that of `b`. -/
structure Packed where
  cmp : Cmp
  t   : DataType
  d   : LAtom
  a   : LAtom
  b   : LAtom
deriving DecidableEq, Repr

/-- The operands of the form can be read and written with its type, and the comparison goes
with the type of its elements. -/
def Packed.typed (f : Packed) : Bool :=
  (Setp.cmpsOf f.t).contains f.cmp &&
  Sem.canWrite f.t f.d && packedSource f.t f.a && packedSource f.t f.b

/-- A `set` of a packed type: one of its modifiers names one. -/
def claimsPacked (i : LInstr) : Bool := i.opcode == "set" && i.mods.any (packedNames.contains ·)

/-- The constant as third source is read as the spec says by the device (D4, which holds
for `set` as for `setp`): zero, or with a bit among its low 32. -/
def thirdAgrees : LAtom → Bool := Setp.thirdAgrees

/-- Half-precision `set` (9.7.8.1), a unit of its own: told apart from what is not PTX by
the pair of types, the comparison, `.ftz` (not with `.bf16` or `.bf16x2`), registers of the
types as operands, and a third source with a Boolean operator; and then not defined. -/
def half (cmp : Cmp) (ftz : Bool) (dn sn : String) (dt st : DataType) (bools : List BoolOp)
    (ops : Option (List LAtom)) : Except DecodeError Form :=
  if !halfShape dn sn then invalid "set: a pair of types half-precision set does not have"
  else if ftz && (dn == "bf16" || dn == "bf16x2" || sn == "bf16" || sn == "bf16x2") then
    invalid "set: .ftz does not apply to .bf16 and .bf16x2"
  else if !halfCmps.contains cmp then invalid "set: a comparison that does not go with the type"
  else
    let fits (d a b : LAtom) : Bool :=
      isRegister d && Sem.canWrite dt d && isRegister a && isRegister b &&
        Sem.canRead st a && Sem.canRead st b
    match bools, ops with
    | [], some [d, a, b] =>
      if fits d a b then unsupported "set: the half-precision forms (9.7.8.1)"
      else invalid "set: an operand does not fit the half-precision types"
    | [_], some [d, a, b, c] =>
      if fits d a b && Setp.isThird c && Sem.canRead .pred c then
        unsupported "set: the half-precision forms (9.7.8.1)"
      else invalid "set: an operand does not fit the half-precision types"
    | _, _ => invalid "set: a destination and two sources are expected, and a third source \
                with a Boolean operator"

/-- A guard is defined: the destination type is `.u32` or `.s32` and the source type has 32
or 64 bits. With CUDA 13.2 on an RTX 5090 a `set` whose guard does not hold changes its
destination where the destination type is `.f32` (to the single nearest to the integer it
held) or the source type has 16 bits (to the sign extension of its low 16 bits): the
assembler converts the destination after the guarded write, without the guard
(`scripts/probes/set.py`; `docs/deviations.md`, D27). -/
def guardAgrees (dt st : DataType) : Bool := dt != .f32 && st.width != 16

/-- The operands of the form, checked: `d` a register or a component of one, of a type
compatible with `dt` (5.2.1), not the bit bucket; `a` and `b` registers, components or
constants of the source type; then what is not defined. -/
def operands (guarded : Bool) (cmp : Cmp) (ftz : Bool) (dt st : DataType) (d a b : LAtom)
    (comb : Option (BoolOp × LAtom)) : Except DecodeError Form :=
  if !(isRegister d && Sem.canWrite dt d) then
    invalid "set: the destination is a register of the destination type"
  else if !(isValue a && isValue b && Sem.canRead st a && Sem.canRead st b) then
    invalid "set: a source does not fit the source type"
  else if guarded && !Sem.guardSafe d then
    unsupported "set: a guarded write to a component of a vector register"
  else if guarded && !guardAgrees dt st then
    unsupported "set: a guard with the destination type .f32 or a 16-bit source type"
  else if !(comb.all fun (_, c) => thirdAgrees c) then
    unsupported "set: a constant third source of more than 32 bits"
  else .ok ⟨cmp, ftz, dt, st, d, a, b, comb⟩

/-- Which form an instruction is, if it is one that is defined. Everything that makes an
instruction invalid is tested before anything that makes it not defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let cmps := i.mods.filterMap (Setp.cmpNames.lookup ·)
  let bools := i.mods.filterMap (Setp.boolNames.lookup ·)
  let ftzs := i.mods.filter (· == "ftz")
  let rest := i.mods.filter fun m =>
    (Setp.cmpNames.lookup m).isNone && (Setp.boolNames.lookup m).isNone && m != "ftz"
  let ftz := !ftzs.isEmpty
  if rest.any (Setp.rounding.contains ·) then invalid "set: a rounding modifier"
  else if ftzs.length > 1 then invalid "set: .ftz twice"
  else
    match cmps, rest with
    | [cmp], [dn, sn] =>
      if bools.length > 1 then invalid "set: two Boolean operators"
      else if !Setp.inOrder i.mods then
        invalid "set: the modifiers are not in the order of the syntax: CmpOp, BoolOp, .ftz, \
          .dtype, .stype"
      else
        match DataType.ofName? dn, DataType.ofName? sn with
        | some dt, some st =>
          if halfNames.contains dn || halfNames.contains sn then
            half cmp ftz dn sn dt st bools (i.operands.mapM atom?)
          else if !dtypes.contains dt then invalid "set: a destination type the instruction does not have"
          else if !types.contains st then invalid "set: a source type the instruction does not have"
          else if ftz && st != .f32 then invalid "set: .ftz does not apply to this type"
          else if !(Setp.cmpsOf st).contains cmp then
            invalid "set: a comparison that does not go with the type"
          else
            match bools, i.operands.mapM atom? with
            | [], some [d, a, b] => operands i.guarded cmp ftz dt st d a b none
            | [op], some [d, a, b, c] =>
              if Setp.isThird c && Sem.canRead .pred c then
                operands i.guarded cmp ftz dt st d a b (some (op, c))
              else invalid "set: the third source is not a predicate"
            | [], some [_, _, _, _] => invalid "set: a third source needs a Boolean operator"
            | _, _ => invalid "set: a destination and two sources are expected, and a third \
                        source with a Boolean operator"
        | _, _ => invalid "set: not a type"
    | [], _ => invalid "set: a comparison is required"
    | [_], _ => invalid "set: two types, the destination type and the source type, are expected"
    | _, _ => invalid "set: more than one comparison"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- Which packed form an instruction is: `set.CmpOp.type` with nothing else among its
modifiers, three operands, each a `.b32` register or a component of one, or as a source a
constant of `.b32` (`packedSource`); then a guarded component is not defined (D1). -/
def parsePacked (i : LInstr) : Except DecodeError Packed :=
  match i.mods with
  | [cn, tn] =>
    match Setp.cmpNames.lookup cn, DataType.ofName? tn with
    | some cmp, some t =>
      if !packedTypes.contains t then invalid "set: a packed type goes with one comparison only"
      else if !(Setp.cmpsOf t).contains cmp then
        invalid "set: a comparison that does not go with the packed type"
      else
        match i.operands.mapM atom? with
        | some [d, a, b] =>
          if !(isRegister d && Sem.canWrite t d) then
            invalid "set: the destination of a packed type is a .b32 register"
          else if !(packedSource t a && packedSource t b) then
            invalid "set: a source of a packed type is a .b32 register or a constant"
          else (LogicShift.guardedDst "set" i.guarded d).bind fun _ => .ok ⟨cmp, t, d, a, b⟩
        | _ => invalid "set: a packed type has a destination and two sources"
    | _, _ => invalid "set: a packed type goes with one comparison, before it"
  | _ => invalid "set: a packed type goes with one comparison and no other modifier"

def decodePacked (i : LInstr) : Except DecodeError Packed :=
  (parsePacked i).bind (checked Packed.typed)

/-- What the form needs to be available: its two types. -/
def features (f : Form) : List Feature :=
  f.st.feature?.toList ++ (if f.dt == f.st then [] else f.dt.feature?.toList)

/-- The feature of a packed type: `set.u16x2`, `set.s16x2`, `set.u8x4`, `set.s8x4` (PTX 9.4,
`sm_107f` and higher in its family). -/
def packedFeature (t : DataType) : Feature := ⟨"set." ++ (t.name?.getD "")⟩

/-- What a packed form needs to be available. -/
def packedFeatures (f : Packed) : List Feature := [packedFeature f.t]

/-! ## What the instruction computes -/

/-- "If this result is True, 1.0f is written for floating-point destination types, and
0xffffffff is written for integer destination types. Otherwise, 0x00000000 is written." -/
def value (dt : DataType) (r : Bool) : BitVec dt.width :=
  if r then (if dt.elem.isFloat then BitVec.ofNat _ 0x3f800000 else BitVec.allOnes _) else 0

/-- `BoolOp(t, c)` for the comparison `t` of the sources and the third source `c`, or `t`
without a Boolean operator (where `c` is not read). -/
def result (f : Form) (x y : BitVec f.st.width) (c : Bool) : Bool :=
  match f.comb with
  | none         => Setp.holds f.cmp f.ftz f.st x y
  | some (op, _) => op.apply (Setp.holds f.cmp f.ftz f.st x y) c

def exec (f : Form) : Prog Eff Control := do
  let x ← Sem.read f.st f.a
  let y ← Sem.read f.st f.b
  let c ← match f.comb with
    | none        => pure false
    | some (_, a) => do
      let v ← Sem.read .pred a
      pure (v != 0)
  Sem.write f.dt f.d (value f.dt (result f x y c))
  pure .next

/-- The comparison of one element of each source: signed or unsigned as the element type
is. -/
def lanes (cmp : Cmp) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  t.pack fun k =>
    let a := t.lane x k
    let b := t.lane y k
    let h := if t.elem.isSignedInt then cmp.onInt a.toInt b.toInt else cmp.onInt a.toNat b.toNat
    if h then BitVec.allOnes _ else 0

def execPacked (f : Packed) : Prog Eff Control := do
  let x ← readPacked f.t f.a
  let y ← readPacked f.t f.b
  Sem.write f.t f.d (lanes f.cmp f.t x y)
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

theorem typed_of_decodePacked {i : LInstr} {f : Packed} (h : decodePacked i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## `set` and `setp` -/

/-- The `setp` with the same comparison, `.ftz`, type, sources and Boolean operator, whose
first destination is the bit bucket and which has no second. -/
def Form.toSetp (f : Form) : Setp.Form := ⟨f.cmp, f.ftz, f.st, .bucket, none, f.a, f.b, f.comb⟩

/-- **`set` and `setp` agree.** The result `set` writes is decided by what `setp` with the
same comparison, `.ftz`, type, sources and third source gives its first destination. -/
theorem result_eq_setp (f : Form) (x y : BitVec f.st.width) (c : Bool) :
    result f x y c = (Setp.results f.toSetp x y c).1 := by
  obtain ⟨cmp, ftz, dt, st, d, a, b, comb⟩ := f
  cases comb <;> rfl

/-- The two values `set` writes differ, for each destination type. -/
theorem value_eq_true_iff {dt : DataType} (h : dtypes.contains dt = true) (r : Bool) :
    value dt r = value dt true ↔ r = true := by
  simp only [dtypes, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with rfl | rfl | rfl <;> cases r <;> decide

/-- **`set` writes all ones (`.u32`, `.s32`) or 1.0 (`.f32`) exactly where `setp` with the
same comparison, type, sources and third source gives its first destination true**, and
0 where it gives false. -/
theorem value_eq_true_iff_setp (f : Form) (h : dtypes.contains f.dt = true)
    (x y : BitVec f.st.width) (c : Bool) :
    value f.dt (result f x y c) = value f.dt true ↔ (Setp.results f.toSetp x y c).1 = true := by
  rw [value_eq_true_iff h, result_eq_setp]

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- The third source of the form, if it has one, reads as a predicate that is `c`; without
one `c` is false, which is not read. -/
def CombReads (d : Decls) (id : ThreadId) (f : Form) (s : Exec) (c : Bool) : Prop :=
  match f.comb with
  | none        => c = false
  | some (_, a) => ∃ v, Interp.Reads d id .pred a s v ∧ (v != 0) = c

/-- **What `set` does.** If the sources read as `x` and `y`, the third source (if there is
one) as `c`, and the destination can be written, the program has one behaviour: the
destination is set to `value f.dt (result f x y c)`, nothing else changes, and control
goes on. -/
theorem behaves_exec {s : Exec} (f : Form) {x y : BitVec f.st.width} {c : Bool}
    (ha : Interp.Reads d id f.st f.a s x) (hb : Interp.Reads d id f.st f.b s y)
    (hc : CombReads d id f s c) (hw : Interp.Writes d id f.dt f.d s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.dt f.d (value f.dt (result f x y c)) s)) := by
  obtain ⟨cmp, ftz, dt, st, dst, a, b, comb⟩ := f
  replace ha : Interp.Reads d id st a s x := ha
  replace hb : Interp.Reads d id st b s y := hb
  replace hw : Interp.Writes d id dt dst s := hw
  cases comb with
  | none =>
    cases hc
    show Interp.Behaves d id ((Sem.read st a).bind fun x => (Sem.read st b).bind fun y =>
      (Sem.write dt dst (value dt (Setp.holds cmp ftz st x y))).bind fun _ =>
        Prog.pure Control.next) s _
    rw [ha.behaves_bind, hb.behaves_bind, hw.behaves_bind]
    exact Interp.behaves_pure _ _
  | some oc =>
    obtain ⟨op, ca⟩ := oc
    obtain ⟨v, hv, rfl⟩ := hc
    show Interp.Behaves d id ((Sem.read st a).bind fun x => (Sem.read st b).bind fun y =>
      (Sem.read .pred ca).bind fun v =>
        (Sem.write dt dst (value dt (op.apply (Setp.holds cmp ftz st x y) (v != 0)))).bind
          fun _ => Prog.pure Control.next) s _
    rw [ha.behaves_bind, hb.behaves_bind, hv.behaves_bind, hw.behaves_bind]
    exact Interp.behaves_pure _ _

end Laws

end SetCompare

end Instructions

end PTX
