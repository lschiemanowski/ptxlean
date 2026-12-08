module

public import PTXLean.Instructions.IntArith

/-!
# `abs`, integer (9.7.1.11)

```
abs.type  d, a;      .type = { .s16, .s32, .s64 }
```

"Take the absolute value of a and store it in d": `d = |a|`. "Only for signed integers."

| Form | | Checked |
|---|---|---|
| `abs.s16`, `abs.s32`, `abs.s64` | defined: `a` where it is not negative, and `-a` where it is; of the smallest number of the type, the smallest number (below) | the device: random programs, and the probe for each of the three forms |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `mul`, `mad`, `min` and the logic and shift instructions: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `abs`: where the guard is false, the second component of a `.v2` register gets the value of the first, with each of the three forms. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register |

The form, its decoder and its program are those of an instruction of the group "Logic and
shift" with one source (`LogicShift.Unary`, `op.type d, a`), which the header of
`IntArith.lean` names as the shape of `abs`; this file gives the types and the value.

**The smallest number of the type.** `|a|` of `-2^(n-1)`, the smallest number of a type
of `n` bits, is `2^(n-1)`, which is no value of the type. The section says nothing of it.
Read here: `abs` is the choice between `a` and `-a`, and where the exact result does not
fit the type, the result is its low `n` bits, as the files of integer `add`, `sub` and
`mul` read the C of their semantics blocks for a result that does not fit. So `abs` of the
smallest number is the smallest number: `abs.s32` of `0x80000000` is `0x80000000`. This is
a decision of the merger for the group (addition, subtraction, multiplication, negation,
and `abs`), and a reading of the text: in C, `abs` of the smallest `int` is undefined, and
a reviewer may hold that the section, whose semantics is written as `d = |a|`, leaves it
undefined as well. The device gives the smallest number for each of the three types: from
a register, from a constant (`-2^(n-1)`, and `2^(n-1)`, whose low bits are the same), with
the destination the source, under a guard that holds, to a component of a vector
register, from a register a floating-point instruction wrote (the bits of `-0.0`), with
`ptxas -O0` and with the optimizer on (`abs.py -O3`). The probe reads results back and
does not see the machine code. That was looked at once by hand, and nothing in this
change repeats it: for each type a module with one `abs` of the constant `-2^(n-1)` and one
of a register loaded from memory, assembled with `ptxas -O0 -arch=sm_120` and with `-O3`,
and disassembled with `cuobjdump -sass`. With both, `ptxas` computed the result of the
constant itself and the module stored it; the register went through the instruction
`IABS` for `.s16` (sign-extended to 32 bits, the low 16 bits kept) and `.s32`, and for
`.s64` through a negation and a selection on the sign.

**What the probe ran.** `scripts/probes/abs.py`, on an RTX 5090 with the module assembled
by `ptxas -O0`, compares the device with the section as read in Python, not with the
model. For each of the three forms: from registers, the values 0, 1, 2, `2^(n-1) - 2`,
`2^(n-1) - 1`, `2^(n-1)`, `2^(n-1) + 1`, `2^n - 1`, `2^n - 2`, `0xaaaa...`, `0x5555...`,
and the low `n` bits of `0xdeadbeefcafef00d` and `0x0123456789abcdef`; integer constants
within the type and not: 0, 1, 2, -1, -2, 7, -7, `2^(n-1) - 1`, `-2^(n-1) + 1`,
`-2^(n-1)`, `2^(n-1)`, `2^n - 1`, and with the 16- and 32-bit types `2^n`, `2^n + 3`,
`2^n + 2^(n-1)`, `-2^n - 1`, `-2^(n-1) - 1`, `2^63` and `2^64 - 1`, with `.s64` `2^63 + 5`
and `2^64 - 1`, with `.s16` 70000 and -70000, and `WARP_SZ`; registers of the three integer and
bit-size types of the size (`.s`, `.u`, `.b`) as the source and as the destination; a
source in a register of the bit-size type that a floating-point instruction wrote
(`add.rn.f16` with `.s16`, `ld.global.f32` and `add.f32` with `.s32`, `ld.global.f64` and
`add.f64` with `.s64`), whose bits the section takes as they are where they are a positive
number and negates where they are a negative one, so that a value converted from the
floating-point number would show; the device compares the bits as the section says (for
`shl.b64` it does not, D17); a guard that holds and one that does not; a component of a
`.v2` register of each of the three types of the size (`.s`, `.u`, `.b`) as destination,
the first and the second, with a guard that holds, one that does not and none, and as the
source; the destination as the source; and the example of the section. That is 309
cases, and the device gives what the section says for
every one but the twelve of D1. With the optimizer on (`abs.py -O3`) it gives the same.
`scripts/probes/abs-vectors.py` writes what the device gives into
`Tests/Instructions/AbsIntVectors.lean` for the cases in which the instruction is executed
and whose form the model defines: those without a guard, and those under a guard that
holds with a register as destination. There the model's result is checked against every
row, a constant read as the model reads it (`Const.toBits?`).
`Tests/Instructions/AbsInt.lean` has examples chosen by hand. Random programs are those of
`lake exe instrfuzz`, which has the three types; registers of the integer and bit-size
types of the size, components of the `.v4 .u32` register with `.s32`, integer constants,
the smallest number of the type among them, as the source; the destination as the source;
and guards.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `abs` under a guard, plain and negated, and a program that
contains such an `abs` ends in the same state in the model and on the device. A program
does not record whether a guard held, so this does not show that a guard that does not
hold was compared.

**A constant** is read with the type of the instruction, its low `n` bits ("converted to
the appropriate size", 4.5.1): `abs.s16 d, 70000` takes the absolute value of 4464, and
`abs.s16 d, 65535` of -1; `ptxas` takes them and the device gives 4464 and 1 (cases of the
probe: `abs.s16 const 70000`, `abs.s16 const 65535`). A floating-point constant is not a
source: none has a value of an integer type (`Const.toBits?`), and `ptxas` refuses one.

**The operands** (`LogicShift.operands`, through `LogicShift.Unary.parse`). The source is
a register of the type of the instruction, of the unsigned type of its size or of the
bit-size type of its size (5.2.1), a component of a vector register of such a type, or an
integer constant, and the destination is such a register. `ptxas` refuses a
floating-point register of the size (`.f16`, `.f32`, `.f64`), a register of another size,
a whole vector register, and the address of a variable without an offset ("Arguments
mismatch for instruction 'abs'", "Vector operand is not allowed", "must be register").

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else, and
`Instructions/Features.lean` has no row for `abs`. Asked of `ptxas` for PTX 9.2 and
`sm_120` only.

**The modifiers.** One type, `.s16`, `.s32` or `.s64`. Not PTX: an unsigned type
(`ptxas`: "Instruction 'abs' applies only to signed numeric types"), a bit-size type,
`.s8`, `.pred`, `.s16x2` and `.s8x4` ("Unexpected instruction types specified for 'abs'"),
`.s128` ("Unknown modifier"); no type, or two; `.sat`, `.ftz`, `.relu`, `.cc`, a rounding
mode or `.v2` with an integer type ("Illegal modifier", "Illegal rounding modifier",
"Vector qualifier is not allowed").

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'abs'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `.pred` as a second modifier,
before the type or after it (`abs.pred.s32`, `abs.s32.pred`), which the syntax of the
section does not have; the complement of a predicate is refused by `ptxas` too; the
address of a variable with an offset (`g+4`) and the name of a device function or of the
kernel as the source, which the spec gives to `mov` (9.7.10.3); and a register of type
`.f16x2` as the source or the destination of `abs.s32`, which 5.2.1 does not make
compatible with an integer type (`DataType.compatible`). Each is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`, and those the sweep tries are marks of
it (`units/9.7.1.11.marks`). What `ptxas` makes of these forms was not looked at.

**The other instructions with this opcode.** An `abs` that names a floating-point type and
no integer type, `.f32`, `.f64`, `.f16`, `.f16x2`, `.bf16` or `.bf16x2`, is floating-point
`abs` (9.7.3.9) or half-precision `abs` (9.7.4.6), which no file defines yet: this file
does not claim it (`claims`), and until those are defined the instruction set says of it
what it says of an opcode no file defines, "not defined yet". It says so also of such a
form that is not PTX, as `abs.sat.f32`: which of those forms are PTX is for the units of
those sections to say. An `abs` that names an integer type beside a floating-point one,
such as `abs.s32.f32`, is this file's, and not PTX.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace AbsInt

/-- `abs.t dst, a` -/
abbrev Form := LogicShift.Unary

/-- The types of `abs`: `.s16`, `.s32`, `.s64`, "only for signed integers". -/
def types : List DataType := [.s16, .s32, .s64]

/-- A modifier that names an integer type. -/
def intName (m : String) : Bool :=
  match DataType.ofName? m with
  | some t => t.elem.isInt
  | none   => false

/-- The instruction is integer `abs`: an `abs` that names an integer type, or no
floating-point type. One that names a floating-point type and no integer type is
floating-point `abs` (9.7.3.9) or half-precision `abs` (9.7.4.6). -/
def claims (i : LInstr) : Bool :=
  i.opcode == "abs" && (i.mods.any intName || !i.mods.any IntArith.floatName)

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := LogicShift.Unary.typed f

def decode (i : LInstr) : Except DecodeError Form := LogicShift.Unary.decode "abs" types i

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := LogicShift.Unary.features f

/-- The result for an operand: "d = |a|", `a` read as a signed number. That is `a` where
it is not negative and `-a` where it is; of the smallest number of the type, whose
absolute value is no number of the type, the low bits of `-a`, which are the bits of `a`
(the header says why). -/
def value (_t : DataType) (x : BitVec _t.width) : BitVec _t.width :=
  if x.msb then -x else x

def exec (f : Form) : Prog Eff Control := LogicShift.Unary.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  LogicShift.Unary.typed_of_decode h

/-- **What `abs` does.** If the source reads as `x` and the destination can be written,
the program has one behaviour: the destination is set to `value f.t x`, nothing else
changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (value f.t x) s)) :=
  LogicShift.Unary.behaves_exec value f ha hw

end AbsInt

end Instructions

end PTX
