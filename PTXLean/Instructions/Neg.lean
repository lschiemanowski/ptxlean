module

public import PTXLean.Instructions.IntArith

/-!
# `neg`, integer (9.7.1.12)

```
neg.type  d, a;      .type = { .s8x4, .s16, .s32, .s64 }
```

"Negate the sign of a and store the result in d": `d = -a`; for `.s8x4` the four quarter
words of `a` "are then negated in parallel", `d[i] = -iA[i]`. "Only for signed integers."

| Form | | Checked |
|---|---|---|
| `neg.s16`, `neg.s32`, `neg.s64` | defined: the negation, cut to the type; of the smallest number of the type that is the smallest number | the device: random programs, and the probe for each of the three forms |
| `neg.s8x4` | defined: each of the four quarter words negated alone, cut to 8 bits, with no borrow from one into the next; `-128` gives `-128` | the device, with the target `sm_120f`: the probe |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `mul`, `min` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `neg`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the four forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

The form, its decoder and its program are those of an instruction with one source of its
type (`LogicShift.Unary`, which `not` and `cnot` use); this file gives the types, which
instruction with the opcode `neg` it is (`claims`), the feature of `.s8x4`, and the value.

**The smallest number.** `-a` of the smallest number of a signed type, `-2^(n-1)`, is
`2^(n-1)`, which is no number of the type. The section says nothing of it: no "undefined",
no saturation, and `neg` has no `.sat`. This file reads `d = -a` of the semantics block as
the C of the semantics blocks of integer `add`, `sub` and `mul` is read in their files: the
result of a ring operation (addition, subtraction, multiplication, negation) is its low `n`
bits where it does not fit the type. So the value of `neg` is that of `sub` with zero as the
first source (`Sub.value` of zero and `a`, which `Tests/Instructions/Neg.lean` compares for
256 values of each type): for a scalar type the instruction `sub.t d, 0, a`, and for `.s8x4`
`sub.s8x4 d, z, a` with `z` a `.b32` register that holds zero, since packed `sub` takes no
constant. And `neg` of the smallest number is the smallest number: `neg.s32` of
`0x80000000` is `0x80000000`, and for `.s8x4` an element `0x80` gives `0x80`, the other
elements alone. That is a reading of the text, decided for the group by the merger of the
units (division is read otherwise: its unit makes the pair with no quotient of the type
undefined); C itself leaves a signed overflow undefined. The device gives these bits at
`-O0` and with the optimizer on (the probe, below): from a register for every type and every
element, and from a constant for the scalar types (`.s8x4` takes no constant).

**What the probe ran.** `scripts/probes/neg.py`, on an RTX 5090 with the module assembled by
`ptxas -O0`, compares the device with the section as read in Python, not with the model.
For each of the four forms: for a scalar type the values 0, 1, 2, `2^(n-1) - 2`,
`2^(n-1) - 1`, `2^(n-1)` (the smallest number), `2^(n-1) + 1`, `2^n - 1`, `2^n - 2`,
`0xaaaa...`, `0x5555...`, and the low `n` bits of `0xdeadbeefcafef00d` and
`0x0123456789abcdef`, from registers; for `.s8x4` each of the element values 0, 1, 2, `0x7e`,
`0x7f`, `0x80`, `0x81`, `0xff`, `0xfe` and `0x55` in each element, the other elements other
values of the list, and words whose elements are all `0x80`, all `0x00` or all `0x01`, so
that a borrow from one element into the next would show; for a scalar type integer
constants within the type and not: the smallest number, written as a negative number and as
its bits, `2^n` and more, `2^63` and `2^64 - 1` with the 16- and 32-bit types, negative ones
below the smallest number, and `WARP_SZ`; for a scalar type registers of the three integer
and bit-size types of the size as the source and as the destination; a source in a register of the bit-size
type that a floating-point instruction wrote (`ld.global.f32` and `add.f32` with the 32-bit
forms, `.s8x4` among them, `ld.global.f64` and `add.f64` with `.s64`, `add.rn.f16` with
`.s16`, and `add.rn.f16x2` with `.s8x4`), whose bits the section negates, so that a value
converted from the floating-point number would show (for `shl.b64` the device converts,
D17); a guard that holds and one that does not; a component of a `.v2` register as
destination, first and second, with a guard and without, and as the source; the destination
as the source; and the two examples of the section. That is 332 cases, and the device gives
what the section says for every one but the four of D1. With the optimizer on (`neg.py -O3`) it gives the same.
`scripts/probes/neg-vectors.py` writes what the device gives into
`Tests/Instructions/NegVectors.lean` for the cases in which the instruction is executed and
whose form the model defines: those without a guard, and those under a guard that holds with
a register as destination. There the model's result is checked against every row, a
constant read as the model reads it (`Const.toBits?`). `Tests/Instructions/Neg.lean` has
examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has the
three scalar types, registers of the integer and bit-size types of the size, components of
the `.v4 .u32` register with `.s32`, integer constants, the destination as the source, and
guards. `.s8x4` needs a target the fuzzer's module does not have.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `neg` under a guard, plain and negated, and a program that
contains such a `neg` ends in the same state in the model and on the device. A program does
not record whether a guard held, so this does not show that a guard that does not hold was
compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to the
appropriate size", 4.5.1), and then negated: `neg.s16 d, 70000` is `-4464`, `0xee90`, and
`neg.s32 d, -2147483648` is `0x80000000`; `ptxas` takes them and the device gives these
values (cases of the probe: `neg.s16 const 70000`, `neg.s32 const -2147483648`). A
floating-point constant is not a source: none has a value of an integer type
(`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`LogicShift.operands`, through `LogicShift.Unary.parse`). With a scalar
type the source is a register of the type of the instruction, of the other integer type of
its size or of the bit-size type of its size (5.2.1), a component of a vector register of
such a type, or an integer constant, and the destination is such a register. With `.s8x4`,
"operands d and a have type .b32": a register of type `.b32` or a component of a vector
register of that type, and no constant. `ptxas` refuses a floating-point register of the
size (`.f16`, `.f32`, `.f64`), a register of another size, and with `.s8x4` a `.u32` or
`.s32` register, a component of a `.u32` vector register and a constant ("Arguments mismatch
for instruction 'neg'"). So the header of `IntArith.lean` foresaw it: a packed type is read
from a `.b32` register only.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
1.0", "supported on all target architectures", except: "neg.s8x4 introduced in PTX ISA
version 9.2", and "neg.s8x4 is supported on following family-specific architectures: sm_107f
or higher in the same family, sm_120f or higher in the same family". A form names its type;
`.s8x4` names the feature `neg.s8x4` as well. The probe asks `ptxas` the four forms under
sixteen pairs of version and target, from PTX 7.8 to 9.2 and from `sm_75` to `sm_121f`, and
it agrees with the section for each. `sm_107f` it does not know, so that clause is from the
spec only.

**The modifiers.** A type, once, and nothing else. `.u16`, `.u32`, `.u64` ("Instruction
'neg' applies only to signed numeric types"), `.b16`, `.b32`, `.b64`, `.s8`, `.u8`,
`.u8x4`, `.pred`, `.b128`, two types, no type, `.sat`, `.ftz` with an integer type, a
rounding mode, `.cc`, `.relu`, `.abs` and a vector modifier are not PTX, and `ptxas` refuses
each of these.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'neg'"),
and an operand of `.s8x4` is a register and not a constant. A special register is not a
source, which the spec says itself: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `neg.s16x2` and `neg.u16x2`, which
the syntax of the section does not have (and `neg.u16x2` is not "for signed integers"); `.pred`
as a modifier, once or twice, before the type or after it; the address of a variable with an
offset (`g+4`) and the name of a device function or of the kernel as the source, which the
spec gives to `mov` (9.7.10.3), with `.s8x4` only the names; and a register of type
`.f16x2` as an operand of `.s32` or `.s8x4`, which 5.2.1 does not make compatible with an
integer type (`DataType.compatible`) and the section does not make a `.b32`. Each is a probe
of `scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries are marks of
it (`units/9.7.1.12.marks`). What `ptxas` makes of these forms was not looked at.

**The other instructions with this opcode.** A `neg` that names a floating-point type and no
integer type, `.f32`, `.f64`, `.f16`, `.f16x2`, `.bf16` or `.bf16x2`, is floating-point `neg`
(9.7.3.10) or half-precision `neg` (9.7.4.5), which no file defines yet: this file does not
claim it (`claims`), and until those are defined the instruction set says of it what it says
of an opcode no file defines, "not defined yet". It says so also of such a form that is not
PTX: which of those forms are PTX is for the units of those sections to say. A `neg` that
names an integer type beside a floating-point one, such as `neg.s32.f32`, is this file's, and
not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Neg

/-- `neg.t dst, a` -/
abbrev Form := LogicShift.Unary

/-- `.type = { .s8x4, .s16, .s32, .s64 }`. -/
def types : List DataType := [.s8x4, .s16, .s32, .s64]

/-- A modifier that names an integer type, scalar or packed. -/
def intName (m : String) : Bool :=
  match DataType.ofName? m with
  | some t => t.elem.isInt
  | none   => false

/-- The instruction is integer `neg`: a `neg` that names an integer type, or no
floating-point type. One that names a floating-point type and no integer type is left to
floating-point and half-precision `neg` (9.7.3.10, 9.7.4.5). -/
def claims (i : LInstr) : Bool :=
  i.opcode == "neg" && (i.mods.any intName || !i.mods.any IntArith.floatName)

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := LogicShift.Unary.typed f

def decode (i : LInstr) : Except DecodeError Form := LogicShift.Unary.decode "neg" types i

/-- The feature of `neg.s8x4`: "introduced in PTX ISA version 9.2", and "supported on
following family-specific architectures: sm_107f or higher in the same family, sm_120f or
higher in the same family". -/
def packedFeature : Feature := ⟨"neg.s8x4"⟩

/-- What the form needs to be available: its type, and for `.s8x4` the feature
`neg.s8x4`. The rest is "introduced in PTX ISA version 1.0", "supported on all target
architectures". -/
def features (f : Form) : List Feature :=
  LogicShift.Unary.features f ++ (if f.t == .s8x4 then [packedFeature] else [])

/-- The result for an operand of type `t`: `d = -a`, cut to the type, and for `.s8x4` each
quarter word negated alone, `d[i] = -iA[i]`, with no borrow from one into the next. The
negation of the smallest number of the type, or of an element, is that number: the low bits
of `2^(n-1)`. -/
def value (t : DataType) (x : BitVec t.width) : BitVec t.width :=
  if t.isScalar then -x else t.pack fun k => -(t.lane x k)

def exec (f : Form) : Prog Eff Control := LogicShift.Unary.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  LogicShift.Unary.typed_of_decode h

/-- **What `neg` does.** If the source reads as `x` and the destination can be written, the
program has one behaviour: the destination is set to `value f.t x`, nothing else changes,
and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x) s)) :=
  LogicShift.Unary.behaves_exec value f ha hw

end Neg

end Instructions

end PTX
