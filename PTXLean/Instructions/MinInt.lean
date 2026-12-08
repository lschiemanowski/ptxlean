module

public import PTXLean.Instructions.MinMax

/-!
# `min`, integer (9.7.1.13)

```
min.type1         d, a, b;      .type1 = { .u16, .u32, .u64, .u16x2, .u8x4, .s16, .s64 }
min{.relu}.type2  d, a, b;      .type2 = { .s16x2, .s32, .s8x4 }
```

"Store the minimum of a and b in d": `d = (a < b) ? a : b`, "signed and unsigned differ";
for `.u16x2` and `.s16x2` the two half words, and for `.u8x4` and `.s8x4` the four quarter
words, of `a` and `b` are "processed in parallel", `d[i] = (iA[i] < iB[i]) ? iA[i] : iB[i]`.
"min.relu.{s8x4, s16x2, s32} clamps the result to 0 if negative."

| Form | | Checked |
|---|---|---|
| `min.u16`, `.u32`, `.u64`, `.s16`, `.s32`, `.s64` | defined: the smaller of `a` and `b`, as signed numbers for a signed type and unsigned ones for an unsigned type | the device: random programs, and the probe for each of the six forms |
| `min.relu.s32` | defined: the smaller of the two signed numbers, and 0 where that is negative | the device: random programs, and the probe |
| `min.u16x2`, `min.s16x2`, `min.relu.s16x2` | defined: each of the two half words the smaller of the two, and with `.relu` 0 where that is negative | the device: random programs, and the probe for each of the three forms |
| `min.u8x4`, `min.s8x4`, `min.relu.s8x4` | defined: each of the four quarter words the same | the device, with the target `sm_120f`: the probe for each of the three forms |
| `.relu` after the type: `min.s32.relu`, `min.s16x2.relu`, `min.s8x4.relu` | defined, as `.relu` before the type: the example of the section writes `min.s16x2.relu u,v,w;`, and `ptxas` takes it | the device: the probe, for the three types |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `mul` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `min`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the thirteen forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

Everything but the header is in `Instructions/MinMax.lean`, which this unit wrote for `min`
and `max` together: the types, the form, its decoder and its program, with the direction
of the comparison as a parameter. This file names the direction, `MinMax.Dir.min`.

**The comparison.** "Signed and unsigned differ": the type says whether `a` and `b` are
signed, and not the declared type of their registers. So `min.s32` of `0xffffffff` and 5
is `0xffffffff` (-1), and `min.u32` of the same bits is 5. For a packed type each element is
compared alone, signed for `.s16x2` and `.s8x4`: `min.s8x4` of `0x0000807f` and
`0x00007f80` is `0x00008080`, and `min.u8x4` of the same is `0x00007f7f`. Where the two are
equal the result is either, which is the same bits.

**`.relu`** "clamps the result to 0 if negative": the minimum, and 0 where it is a negative
number of the type, element by element for `.s16x2` and `.s8x4`. The Notes call it a
"saturation modifier"; it limits the result from below only. The syntax gives it with
`.type2`, which has only signed types, and `ptxas` refuses it with the others ("Illegal
modifier '.relu' for instruction 'min' with type '.u32'").

**What the probe ran.** `scripts/probes/min.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the
model. For each of the thirteen forms (the ten types, and `.relu` with its three): for a
scalar type every pair of the values 0, 1, 2, `2^(n-1) - 2`, `2^(n-1) - 1`, `2^(n-1)`,
`2^(n-1) + 1`, `2^n - 1`, `2^n - 2`, `0xaaaa...`, `0x5555...`, and the low `n` bits of
`0xdeadbeefcafef00d` and `0x0123456789abcdef`, from registers, which meet where the signed
and the unsigned comparison differ; for a packed type every pair of the element values
0, 1, `2^(w-1) - 1`, `2^(w-1)`, `2^(w-1) + 1`, `2^w - 1`, `2^w - 2` and `0x55` or `0x5555`
in every element, the other elements of the words other values of the list; for a scalar
type integer constants as either source and as both, within the type and not: negative
ones for an unsigned type, `2^n` and more, `2^63` and `2^64 - 1` with the 16- and 32-bit
types, and `WARP_SZ`; for a scalar type registers of the three integer and bit-size types
of the size as the sources and as the destination; a source in a register of the bit-size
type that a floating-point instruction wrote (`ld.global.f32` and `add.f32` with the
32-bit forms, `ld.global.f64` and `add.f64` with the 64-bit ones, `add.rn.f16` with the
16-bit ones, and `add.rn.f16x2` as well with `.u16x2` and `.s16x2`), each against
`2^(n-1) + 3` and against the largest number of the type, or of each element; against the
second the section gives the bits of the first source (with `.relu` 0 where they are
negative), so that a value converted from the floating-point number would show. The
device compares the bits as the section says (for `shl.b64` it
does not, D17); a guard that holds and one
that does not; a component of a `.v2` register as destination, first and second, with a
guard and without, and as the sources; the destination as a source; one register as both
sources; `.relu` after the type; and the four examples of the section. That is 3,265
cases, and the device gives what the section says for every one but the thirteen of D1.
With the optimizer on (`min.py -O3`) it gives the same. `scripts/probes/min-vectors.py`
writes what the device gives into `Tests/Instructions/MinIntVectors.lean` for the cases in
which the instruction is executed and whose form the model defines: those without a guard,
and those under a guard that holds with a register as destination. There the model's
result is checked against every row, a constant read as the model reads it
(`Const.toBits?`). `Tests/Instructions/MinInt.lean` has examples chosen by hand. Random
programs are those of `lake exe instrfuzz`, which has the six scalar types, `.u16x2` and
`.s16x2`, and `.relu` with `.s32` and `.s16x2`, before the type and after it; registers of
the integer and bit-size types of the size, components of the `.v4 .u32` register with
`.u32` and `.s32`, integer constants as either source with a scalar type, and guards. The
packed types of four quarter words need a target the fuzzer's module does not have.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `min` under a guard, plain and negated, and a program that
contains such a `min` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to
the appropriate size", 4.5.1): `min.u16 d, a, 70000` compares with 4464, `min.u32 d, a, -1`
with `0xffffffff`, and `min.s16 d, a, 65535` with -1; `ptxas` takes them and the device
gives these minima (cases of the probe: `min.u16 0xf00d, const 70000`,
`min.u32 0xcafef00d, const -1`, `min.s16 0xf00d, const 65535`). A floating-point constant is not a source: none has a value of an
integer type (`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`LogicShift.operands`, through `LogicShift.Binary.parse`). With a scalar
type a source is a register of the type of the instruction, of the other integer type of
its size or of the bit-size type of its size (5.2.1), a component of a vector register of
such a type, or an integer constant, and the destination is such a register. With a
packed type, "operands d, a and b have type .b32": a register of type `.b32` or a
component of a vector register of that type, and no constant. `ptxas` refuses a
floating-point register of the size (`.f16`, `.f32`, `.f64`), a register of another size,
and with a packed type a `.u32` or `.s32` register and a constant ("Arguments mismatch for
instruction 'min'").

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
1.0", "supported on all target architectures", except: "min.u16x2, min{.relu}.s16x2 and
min.relu.s32 introduced in PTX ISA version 8.0" and "require sm_90 or higher";
"min.u8x4, min{.relu}.s8x4 introduced in PTX ISA version 9.2" and "supported on following
family-specific architectures: sm_107f or higher in the same family, sm_120f or higher in
the same family". A form names its type; a packed type names the feature `min.u16x2`,
`min.s16x2`, `min.u8x4` or `min.s8x4`, and `.relu` names `min.relu`, which is there from
PTX 8.0 on `sm_90` and higher, so that `min.relu.s8x4` needs both and is there where
`min.s8x4` is. The probe asks `ptxas` the eight forms under sixteen pairs of version and
target, from PTX 7.8 to 9.2 and from `sm_75` to `sm_121f`, and it agrees with the section
for each (it names the feature `min.relu` for `min.relu.s8x4` too). `sm_107f` it does not
know, so that clause is from the spec only.

**The modifiers.** A type, once, and `.relu` before it or after it, once. `.relu` with a
type of `.type1` is not PTX, nor is a type without `.relu` that is not in either list:
`.b16`, `.b32`, `.b64`, `.u8`, `.s8`, `.pred`, `.u128`, `.b16x2`; nor two types, or no type;
nor `.sat`, `.ftz`, a rounding mode, `.cc`, `.NaN` or `.xorsign.abs` with an integer type.
`ptxas` refuses each of these ("Unexpected instruction types specified for 'min'",
"Illegal modifier").

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'min'"),
and an operand of a packed type is a register and not a constant. A special register is not
a source, which the spec says itself: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `.relu` twice; the address of a
variable with an offset (`g+4`) and the name of a device function or of the kernel as a
source, which the spec gives to `mov` (9.7.10.3); and a register of type `.f16x2` as an
operand of a 32-bit integer type or of a packed type, which 5.2.1 does not make compatible
with an integer type (`DataType.compatible`) and the section does not make a `.b32`. Each
is a probe of `scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries
are marks of it (`units/9.7.1.13.marks`). What `ptxas` makes of these forms was not looked
at.

**The other instructions with this opcode.** A `min` that names a floating-point type and
no integer type, `.f32`, `.f64`, `.f16`, `.f16x2`, `.bf16` or `.bf16x2`, is floating-point
`min` (9.7.3.11) or half-precision `min` (9.7.4.7), which no file defines yet: this file
does not claim it (`MinMax.claims`), and until those are defined the instruction set says
of it what it says of an opcode no file defines, "not defined yet". It says so also of such
a form that is not PTX, as `min.relu.f32`: which of those forms are PTX is for the units of
those sections to say. A `min` that names an integer type beside a floating-point one, such
as `min.u32.f32`, is this file's, and not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace MinInt

/-- `min{.relu}.t dst, a, b` -/
abbrev Form := MinMax.Form

/-- The instruction is integer `min`: a `min` that names an integer type, or no
floating-point type. -/
def claims (i : LInstr) : Bool := MinMax.claims .min i

def decode (i : LInstr) : Except DecodeError Form := MinMax.decode .min i

/-- What the form needs to be available: its type, for a packed type `min.u16x2`,
`min.s16x2`, `min.u8x4` or `min.s8x4`, and with `.relu` `min.relu`. -/
def features (f : Form) : List Feature := MinMax.features .min f

/-- The result for two operands: the smaller, element by element, and with `.relu` 0 where
it is negative. -/
def value (relu : Bool) (t : DataType) (x y : BitVec t.width) : BitVec t.width :=
  MinMax.value .min relu t x y

def exec (f : Form) : Prog Eff Control := MinMax.exec .min f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  MinMax.typed_of_decode h

end MinInt

end Instructions

end PTX
