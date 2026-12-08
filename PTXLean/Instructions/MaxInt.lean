module

public import PTXLean.Instructions.MinMax

/-!
# `max`, integer (9.7.1.14)

```
max.type1         d, a, b;      .type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }
max{.relu}.type2  d, a, b;      .type2 = { .s16x2, .s32, .s8x4 }
```

"Store the maximum of a and b in d": `d = (a > b) ? a : b`, "signed and unsigned differ";
for `.u16x2` and `.s16x2` the two half words, and for `.u8x4` and `.s8x4` the four quarter
words, of `a` and `b` are "processed in parallel", `d[i] = (iA[i] > iB[i]) ? iA[i] : iB[i]`.
"max.relu.{s8x4, s16x2, s32} clamps the result to 0 if negative."

| Form | | Checked |
|---|---|---|
| `max.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64` | defined: the larger of `a` and `b`, as signed numbers for a signed type and unsigned ones for an unsigned type | the device: random programs, and the probe for each of the six forms |
| `max.relu.s32` | defined: the larger of the two signed numbers, and 0 where that is negative | the device: random programs, and the probe |
| `max.u16x2`, `max.s16x2`, `max.relu.s16x2` | defined: each of the two half words the larger of the two, and with `.relu` 0 where that is negative | the device: random programs, and the probe for each of the three forms |
| `max.u8x4`, `max.s8x4`, `max.relu.s8x4` | defined: each of the four quarter words the same | the device, with the target `sm_120f`: the probe for each of the three forms |
| `.relu` after the type: `max.s32.relu`, `max.s16x2.relu`, `max.s8x4.relu` | **not PTX** (`invalid`): the syntax of the section has `max{.relu}.type2` and its example `max.relu.s16x2 t,t,u;`, `.relu` before the type and nowhere after it. `ptxas` takes them: `STRICTER` | `ptxas`: `scripts/probes/instructions.sh`, `maxint-s32-relu` and the two beside it, and `maxint-guard-relu-after` |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `min`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `max`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the thirteen forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

Everything but the header is in `Instructions/MinMax.lean`, which the unit of `min` wrote
for `min` and `max` together: the types, the form, its decoder and its program, with the
direction of the comparison as a parameter. This file names the direction,
`MinMax.Dir.max`, whose comparison is `MinMax.Dir.first .max`: the first source is the
result where the second is less than it, `(iA[i] > iB[i]) ? iA[i] : iB[i]`. What `ptxas`
and the device do was seen for `max` by its own cases (`scripts/probes/instructions.sh`,
section `max`, and `scripts/probes/max.py`), and not taken over from `min`.

**The comparison.** "Signed and unsigned differ": the type says whether `a` and `b` are
signed, and not the declared type of their registers. So `max.s32` of `0xffffffff` and 5
is 5, and `max.u32` of the same bits is `0xffffffff`. For a packed type each element is
compared alone, signed for `.s16x2` and `.s8x4`: `max.s8x4` of `0x0000807f` and
`0x00007f80` is `0x00007f7f`, and `max.u8x4` of the same is `0x00008080`. Where the two are
equal the result is either, which is the same bits.

**`.relu`** "clamps the result to 0 if negative": the maximum, and 0 where it is a negative
number of the type, element by element for `.s16x2` and `.s8x4`. For `max` the maximum is
negative only where both are: so `.relu` gives the larger of `a`, `b` and 0. The result is
never negative, and the clamp is to 0 and nothing else. The device does this: of the 730
cases of the probe in which a `.relu` form is executed, the clamp acts in 391 (an element of
two negative numbers), and the device gives 0 there and the maximum elsewhere. The Notes
call it a "saturation modifier"; it limits the result from below only. The syntax gives it
with `.type2`, which has only signed types, and `ptxas` refuses it with the others
("Illegal modifier '.relu' for instruction 'max' with type '.u32'").

**`.relu` after the type** is `min`'s and not `max`'s. The example of 9.7.1.13 writes
`min.s16x2.relu u,v,w;`, and so the decoder of `min` takes `.relu` after the type; the
syntax of 9.7.1.14 and its example have it before the type only, and each section is
followed for itself (a decision of the merger). `MinMax.Dir.reluAfter` is false for `max`:
`max.s32.relu` is not PTX for the decoder, also under a guard, though `ptxas` takes it
(`STRICTER`, `units/9.7.1.14.marks`). The device was not asked what it does with it.

**What the probe ran.** `scripts/probes/max.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the
model. It imports the kernel, the run and the helpers of `scripts/probes/min.py` and has
cases of its own. For each of the thirteen forms (the ten types, and `.relu` with its
three): for a scalar type every pair of the values 0, 1, 2, `2^(n-1) - 2`, `2^(n-1) - 1`,
`2^(n-1)`, `2^(n-1) + 1`, `2^n - 1`, `2^n - 2`, `0xaaaa...`, `0x5555...`, and the low `n`
bits of `0xdeadbeefcafef00d` and `0x0123456789abcdef`, from registers, which meet where the
signed and the unsigned comparison differ; for a packed type every pair of the element
values 0, 1, `2^(w-1) - 1`, `2^(w-1)`, `2^(w-1) + 1`, `2^w - 1`, `2^w - 2` and `0x55` or
`0x5555` in every element, the other elements of the words other values of the list; for a
scalar type integer constants as either source and as both, within the type and not:
negative ones for an unsigned type, `2^n` and more, `2^63` and `2^64 - 1` with the 16- and
32-bit types, and `WARP_SZ`; for a scalar type registers of the three integer and bit-size
types of the size as the sources and as the destination; a source in a register of the
bit-size type that a floating-point instruction wrote (`ld.global.f32` and `add.f32` with
the 32-bit forms, `ld.global.f64` and `add.f64` with the 64-bit ones, `add.rn.f16` with
the 16-bit ones, and `add.rn.f16x2` as well with `.u16x2` and `.s16x2`), each against the
smallest number of the type, or of each element, and against that plus 3 in each element.
The section gives the larger in each element: the bits of the source, except in an element
of the source below that of the other operand, where it gives that element (3 for an
unsigned type, the smallest number plus 3, `0x83` or `0x8003`, for a signed one), and with
`.relu` 0 in an element where the source is negative. Of these 246 cases 194 give the bits
of the source, and in each of them a value converted from the floating-point number (3 for
the bits `0x40400000` of 3.0) would give another result; each of the thirteen forms has
such cases, which the probe checks. The other 52 do not tell the bits from a converted
value: in 28 `.relu` clamps an element to 0, in 24 an element of the other operand is the
larger. The device gives the bits. A guard that holds and one that does not;
a component of a `.v2` register as destination, first and second, with a guard and
without, and as the sources; the destination as a source; one register as both sources;
and the four examples of the section, `max.u32 d,a,b;`, `max.s32 q,q,0;`,
`max.relu.s16x2 t,t,u;` and `max.u8x4 p, q, r;`. For every form the cases have results by
the section that the minimum would not give and that the comparison of the other
signedness would not give (the probe checks this before it runs). That is 3,261 cases, and
the device gives what the section says for every one but the thirteen of D1. With the
optimizer on (`max.py -O3`) it gives the same. `scripts/probes/max-vectors.py` writes what
the device gives into `Tests/Instructions/MaxIntVectors.lean` for the cases in which the
instruction is executed and whose form the model defines: those without a guard, and those
under a guard that holds with a register as destination. There the model's result is
checked against every row, a constant read as the model reads it (`Const.toBits?`).
`Tests/Instructions/MaxInt.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has the six scalar types, `.u16x2` and `.s16x2`, and `.relu`
with `.s32` and `.s16x2`, before the type; registers of the integer and bit-size types of
the size, components of the `.v4 .u32` register with `.u32` and `.s32`, integer constants
as either source with a scalar type, and guards. The packed types of four quarter words
need a target the fuzzer's module does not have.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `max` under a guard, plain and negated, and a program that
contains such a `max` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to
the appropriate size", 4.5.1): `max.u16 d, a, 70000` compares with 4464, `max.u32 d, a, -1`
with `0xffffffff`, and `max.s16 d, a, 65535` with -1; `ptxas` takes them and the device
gives these maxima (cases of the probe: `max.u16 0xf00d, const 70000`,
`max.u32 0xcafef00d, const -1`, `max.s16 0xf00d, const 65535`). The example of the section
`max.s32 q,q,0;` is a case of the probe twice, with `q` negative and positive. A
floating-point constant is not a source: none has a value of an integer type
(`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`LogicShift.operands`, through `LogicShift.Binary.parse`). With a scalar
type a source is a register of the type of the instruction, of the other integer type of
its size or of the bit-size type of its size (5.2.1), a component of a vector register of
such a type, or an integer constant, and the destination is such a register. With a
packed type, "operands d, a and b have type .b32": a register of type `.b32` or a
component of a vector register of that type, and no constant. `ptxas` refuses a
floating-point register of the size (`.f16`, `.f32`, `.f64`), a register of another size,
and with a packed type a `.u32` or `.s32` register and a constant ("Arguments mismatch for
instruction 'max'"): a packed type does nothing with a constant, because it has none.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
1.0", "supported on all target architectures", except: "max.u16x2, max{.relu}.s16x2 and
max.relu.s32 introduced in PTX ISA version 8.0" and "require sm_90 or higher";
"max.u8x4, max{.relu}.s8x4 introduced in PTX ISA version 9.2" and "supported on following
family-specific architectures: sm_107f or higher in the same family, sm_120f or higher in
the same family". A form names its type; a packed type names the feature `max.u16x2`,
`max.s16x2`, `max.u8x4` or `max.s8x4`, and `.relu` names `max.relu`, which is there from
PTX 8.0 on `sm_90` and higher, so that `max.relu.s8x4` needs both and is there where
`max.s8x4` is. The probe asks `ptxas` the eight forms under sixteen pairs of version and
target, from PTX 7.8 to 9.2 and from `sm_75` to `sm_121f`, and it agrees with the section
for each (it names the feature `max.relu` for `max.relu.s8x4` too). `sm_107f` it does not
know, so that clause is from the spec only.

**The modifiers.** A type, once, and `.relu` before it, once. `.relu` with a type of
`.type1` is not PTX, nor is a type without `.relu` that is not in either list: `.b16`,
`.b32`, `.b64`, `.u8`, `.s8`, `.pred`, `.u128`, `.b16x2`; nor two types, or no type; nor
`.sat`, `.ftz`, a rounding mode, `.cc`, `.NaN` or `.xorsign.abs` with an integer type.
`ptxas` refuses each of these ("Unexpected instruction types specified for 'max'",
"Illegal modifier").

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'max'"),
and an operand of a packed type is a register and not a constant. A special register is not
a source, which the spec says itself: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `.relu` after the type; `.relu`
twice; `.pred` as a modifier; the address of a variable with an offset (`g+4`) and the name
of a device function or of the kernel as a source, which the spec gives to `mov`
(9.7.10.3); and a register of type `.f16x2` as an operand of a 32-bit integer type or of a
packed type, which 5.2.1 does not make compatible with an integer type
(`DataType.compatible`) and the section does not make a `.b32`. Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries are marks of
it (`units/9.7.1.14.marks`). What `ptxas` makes of these forms was not looked at.

**The other instructions with this opcode.** A `max` that names a floating-point type and
no integer type, `.f32`, `.f64`, `.f16`, `.f16x2`, `.bf16` or `.bf16x2`, is floating-point
`max` (9.7.3.12) or half-precision `max` (9.7.4.8), which no file defines yet: this file
does not claim it (`MinMax.claims`), and until those are defined the instruction set says
of it what it says of an opcode no file defines, "not defined yet" (examples in
`Tests/Instructions/MaxInt.lean`). It says so also of such a form that is not PTX, as
`max.relu.f32`: which of those forms are PTX is for the units of those sections to say. A
`max` that names an integer type beside a floating-point one, such as `max.u32.f32`, is
this file's, and not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MaxInt

/-- `max{.relu}.t dst, a, b` -/
abbrev Form := MinMax.Form

/-- The instruction is integer `max`: a `max` that names an integer type, or no
floating-point type. -/
def claims (i : LInstr) : Bool := MinMax.claims .max i

def decode (i : LInstr) : Except DecodeError Form := MinMax.decode .max i

/-- What the form needs to be available: its type, for a packed type `max.u16x2`,
`max.s16x2`, `max.u8x4` or `max.s8x4`, and with `.relu` `max.relu`. -/
def features (f : Form) : List Feature := MinMax.features .max f

/-- The result for two operands: the larger, element by element, and with `.relu` 0 where
it is negative. -/
def value (relu : Bool) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  MinMax.value .max relu t x y

def exec (f : Form) : Prog Eff Control := MinMax.exec .max f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  MinMax.typed_of_decode h

end MaxInt

end Instructions

end PTX
