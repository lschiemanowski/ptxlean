module

public import PTXLean.Instructions.CompareSelect

/-!
# `selp` (9.7.7.3)

```
selp.type d, a, b, c;
.type = { .b16, .b32, .b64, .u16, .u32, .u64, .s16, .s32, .s64, .f32, .f64 }
```

"Select between source operands, based on the value of the predicate source operand."
"Conditional selection. If c is True, a is stored in d, b otherwise. Operands d, a, and b
must be of the same type. Operand c is a predicate": `d = (c == 1) ? a : b`.

| Form | | Checked |
|---|---|---|
| `selp.b16`, `selp.b32`, `selp.b64`, `selp.u16`, `selp.u32`, `selp.u64`, `selp.s16`, `selp.s32`, `selp.s64` | defined: the bits of `a` where `c` is true, those of `b` where it is false | the device: random programs, and the probe |
| `selp.f32`, `selp.f64` | defined: the same, bit for bit; a NaN keeps its payload and its sign, a zero its sign, a subnormal number its value | the device: random programs, and the probe |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, the logic and the shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `selp`: where the guard is false, the second component of a `.v2` register gets the value of the first, for every type and whether `c` is true or false. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register, for the eleven types |

The form, its decoder and its program are those of a selection of the group
(`CompareSelect.Select`, which this unit added), with `c` read as `.pred`; this file gives
the types and the value. Nothing else of the section is refused: the device did what the
section says in every other case the probe ran.

**What the result is.** "If c is True, a is stored in d, b otherwise": nothing is computed
from `a` or `b`, so the result has the bits of the source chosen, whatever the type. With
`.f32` and `.f64` that is so for every encoding: the probe ran quiet and signalling NaNs
with payloads, each of either sign, both zeros, the smallest and the largest subnormal
number, both infinities, the smallest normal and the largest number, from registers and
as constants, and the device moved each bit for bit.

**The operands** (`CompareSelect.Select.make`). "Operands d, a, and b must be of the same
type": by the rule of 5.2.1, a register of any fundamental type of the size with a
bit-size type, of an integer type of the size or the bit-size one with an integer type,
and of the type or the bit-size one of its size with `.f32` and `.f64`; a component of a
vector register of such a type; and as `a` or `b` a constant that has a value of the type
(`Const.toBits?`). Read literally, 5.2.1 would also make `.f16x2` compatible with `.f32`
(both floating point, both 32 bits); there the core follows `ptxas`, which refuses an
`.f16x2` register as `d`, `a` or `b` of `selp.f32` (`DataType.compatible`; the probes
`selp-f32-half-pair-source` and `selp-f32-half-pair-destination` of
`scripts/probes/instructions.sh`). What the probe ran: with each type every type of register it takes, as
`d`, `a` and `b`, of one type and mixed, and components of a `.v2` register as `a` and as
`b`.

**Constants as `a` and `b`.** An integer constant "is converted to the appropriate size
based on the data or instruction type at its use" (4.5.1): its low bits, with the
integer and bit-size types. A floating-point constant goes with `.f32` and `.f64`, and
with the bit-size type of its size as its bits: `0f...` with `.f32` and `.b32`; `0d...`
and a decimal one with `.f64` and `.b64`, and with `.f32` rounded to the nearest single, a
NaN with the upper bits of its payload (4.5.2). An integer constant is no operand of
`.f32` or `.f64`, nor a floating-point one of an integer type (`ptxas`: "Arguments
mismatch"). What the probe ran: every value of its list as a constant, as `a` and as `b`
and both; with each integer and bit-size type negative constants and ones with bits above
the type (`0x12345`, `70000`, `-40000` with the 16-bit types; `0x100000005`, `2^32`,
`-2^31 - 1` with the 32-bit ones; `2^63`, `2^64 - 1` and more with every width), and
`WARP_SZ`; with `.f32` five `0d` constants (`0.1`, `1.0`, `-2.5`, a quiet NaN with a
payload and a signalling one) and the decimal constants `1.5`, `0.1` and `-2.5`; with `.f64`
the same decimal ones; `0f` constants with `.b32`, `0d` and decimal ones with `.b64`.
The device gave the section's result for each: unlike `shl.b16` (`docs/deviations.md`,
D16), `selp` takes the low bits of a constant outside its type.

**`c`.** "Operand c is a predicate": a predicate register, or a constant, which "integer
constants are interpreted as predicates: zero is False, non-zero is True" (4.5.3). The
probe ran with each type `0`, `1`, `2`, `0x80000000`, `0xffffffff`, `0x100000000`,
`0x100000001`, `0x8000000000000000`, `-1`, `-0x100000000` and `WARP_SZ` as `c`, and the
device read each as the section says, also those whose low 32 bits are zero (the third
source of `setp` it does not read that way: `docs/deviations.md`, D4). A floating-point
constant and a register of another type are not `c` (`ptxas`: "Arguments mismatch").

**A register that an instruction of another kind wrote.** With `shl.b64` the assembler
converts an amount that a floating-point instruction wrote (`docs/deviations.md`, D17). The
probe looked for that with `selp`: a source of each integer and bit-size type in a `.b16`,
`.b32` or `.b64` register written by `add.f16`, `add.f32`, `add.f64` of a negative zero, or
loaded by `ld.global.f32` and `ld.global.f64`, the bits of `3.0`, `1.0`, `-1.0`, `40.0` and
`5`; and a source of `.f32` and `.f64` in a `.b32` or `.b64` register written by `add.u32`,
`add.u64` of zero or loaded by `ld.global.u32` and `ld.global.u64`, among them NaNs and a
negative zero. As `a` and as `b`, the device gave the bits each time.

**Versions and targets.** "Introduced in PTX ISA version 1.0"; "`selp.f64` requires `sm_13`
or higher", which is the feature of the type `.f64` (`Instructions/Features.lean`): a form
names its type as a feature and nothing else. Asked of `ptxas` for PTX 9.2 and `sm_120`
only.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'selp'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the complement of a predicate
register (`!p`) as `c`, because the syntax of the section has no `{!}` before `c`, which
the spec writes where a complement is an operand (`{!}c` of `setp`, 9.7.7.2); an `.f16x2`
register with a 32-bit integer type, which is not compatible with it (5.2.1); a single
constant (`0f...`) where `.f64` is expected, which `ptxas` zero-extends; and the address of
a variable with an offset (`g+4`), the name of a device function or of the kernel as `a`
or `b`, which the spec gives to `mov` (9.7.10.3). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`. What `ptxas` makes of these forms was
not looked at.

The probe is `scripts/probes/selp.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the model.
`scripts/probes/selp-vectors.py` writes what the device gives into
`Tests/Instructions/SelpVectors.lean` for the cases of the probe in which the instruction
is executed and whose form the model defines: those without a guard, and those under a
guard that holds with a register as destination. There the model's result is checked
against every row, a constant read as the model reads it (`Const.toBits?`). It leaves out
the cases under a guard that does not hold, which the probe compares with the spec only
(the destination keeps its value), and every case with a component as destination under a
guard, which is refused. `Tests/Instructions/Selp.lean` has examples chosen by hand.
Random programs are those of `lake exe instrfuzz`, which has the eleven types, registers of
the types each takes, components of the `.v4 .u32` register as destination and as source,
constants as `a`, `b` and `c` (with `.b32` and `.b64` at times the bits of a floating-point
constant), a predicate register as `c`, and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `selp` under a guard, plain and negated, and a program that
contains such a `selp` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on (`selp.py -O3`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Selp

/-- `selp.t dst, a, b, c`, with `ct` = `.pred`. -/
abbrev Form := CompareSelect.Select

/-- The types of `selp`. -/
def types : List DataType := CompareSelect.types

/-- The operands of the form can be read and written: `d`, `a` and `b` with its type, `c`
with `ct`. -/
def Form.typed (f : Form) : Bool := CompareSelect.Select.typed f

/-- Which form an instruction is: its type is one of `types`, and it has four operands, of
which `c` is a predicate register or a constant (`CompareSelect.Select.make`). -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands.mapM atom? with
  | some [dst, a, b, c] =>
    (LogicShift.typeOf "selp" types i.mods).bind fun t =>
      CompareSelect.Select.make "selp" t .pred i.guarded dst a b c
        "c is a predicate register or a constant"
  | _ => invalid "selp: four operands, a register, two values and a predicate, are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0";
"`selp.f64` requires `sm_13` or higher", which is the feature of `.f64`. -/
def features (f : Form) : List Feature := CompareSelect.Select.features f

/-- The result for the sources `x` and `y` and the predicate `v`: "d = (c == 1) ? a : b",
where a predicate is true if it is not zero. -/
def value (t ct : DataType) (x y : BitVec t.width) (v : BitVec ct.width) : BitVec t.width :=
  if v != 0 then x else y

def exec (f : Form) : Prog Eff Control := CompareSelect.Select.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `selp` does.** If the sources read as `x` and `y`, `c` as `v`, and the
destination can be written, the program has one behaviour: the destination is set to `x`
if `v` is not zero and to `y` if it is, nothing else changes, and control goes on to the
next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form)
    {x y : BitVec f.t.width} {v : BitVec f.ct.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.ct f.c s v) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (if v != 0 then x else y) s)) :=
  CompareSelect.Select.behaves_exec value f ha hb hc hw

end Selp

end Instructions

end PTX
