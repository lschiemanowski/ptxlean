module

public import PTXLean.Instructions.LogicShift

/-!
# `cnot` (9.7.9.5)

```
cnot.type d, a;      .type = { .b16, .b32, .b64 }
```

"Compute the logical negation using C/C++ semantics": `d = (a==0) ? 1 : 0`. "The size of
the operands must match, but not necessarily the type."

| Form | | Checked |
|---|---|---|
| `cnot.b16`, `cnot.b32`, `cnot.b64` | defined: 1 in the width of the type where every bit of the source is clear, and 0 otherwise | the device: random programs, and the probe |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub`, `and`, `or`, `xor` and `not`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `cnot`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register, for the three types |

There is no `cnot.pred`: the section does not have it, and `ptxas` says "Unexpected
instruction types specified for 'cnot'".

The form, its decoder and its program are those of an instruction of the group with one
source (`LogicShift.Unary`), with the types `LogicShift.bitTypes`; this file gives the
value.

**`a==0`** is read on the bits of the source in the width of the type, which is what an
operand of a bit-size type is ("the size of the operands must match, but not necessarily
the type"): a register of a floating-point type whose bits are those of a negative zero is
not zero, and the result is 0. The probe ran that for `.f16`, `.f32`, `.f64` registers,
for an `.f16x2` register with the sign bit of its upper half set, and for the constants
`0f80000000`, `0d8000000000000000` and `-0.0` with `.b64`. The result is written in the
whole destination: the probe reads every bit of it back, and it held something else
before.

The probe is `scripts/probes/cnot.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the
model. `scripts/probes/cnot-vectors.py` writes what the device gives into
`Tests/Instructions/CnotVectors.lean` for the cases of the probe in which the instruction
is executed and whose form the model defines: those without a guard, and those under a
guard that holds with a register as destination. There the model's result is checked
against every row, a constant read as the model reads it (`Const.toBits?`). It leaves out
the cases under a guard that does not hold, although the model defines them where the
destination is a register (nothing is written): for those the probe compares the device
with the spec only, the destination keeps its value. And it leaves out every case with a
component as destination under a guard, which is refused. `Tests/Instructions/Cnot.lean`
has examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has
the three types, registers, components of the `.v4 .u32` register and constants as the
source, and guards; one time in three a second `cnot` reads the destination of the first,
so that a source that is zero is there.

**A guard that does not hold** is compared with the spec by the probe, and not with the
model. The random programs have `cnot` under a guard, plain and negated, on a predicate
whose value the program computes, and a program that contains such a `cnot` ends in the
same state in the model and on the device. A program does not record whether a guard
held, so this does not show that a guard that does not hold was compared: the number of
guarded lines the gate counts says that guarded `cnot` was run, and nothing of which way
its guards went. The kernel stepped in `Tests/Instructions/Cnot.lean` has one `cnot` under
a guard that does not hold; it was not run on the device.

**The operands** (`LogicShift.operands`). A register of any fundamental type of the size of
the instruction type is an operand, which is the ordinary rule for a bit-size type
(5.2.1); a predicate is not. What the probe ran: with `.b16` registers of the types `.b16`,
`.u16`, `.s16` and `.f16`; with `.b32` of `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`;
with `.b64` of `.b64`, `.u64`, `.s64` and `.f64`; as destination and as source, of one
type and mixed.

**Constants.** An integer constant "is converted to the appropriate size based on the data
or instruction type at its use" (4.5.1): its low bits, so a constant whose low bits are
zero gives 1 (`cnot.b16 d, 65536`; the probe has several). A floating-point constant is an
operand where its size is that of the type: `0f...` with `.b32`, `0d...` and a decimal one
with `.b64`, as their bits.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else. Asked of
`ptxas` for PTX 9.2 and `sm_120` only.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction
'cnot'"). A special register is not a source, which the spec says itself: special
registers are "accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`), the name of a device function or the name of the kernel as the source,
which the spec gives to `mov` (9.7.10.3); `ptxas` takes the name of the kernel even with
`.b16`. Each is a probe of `scripts/probes/instructions.sh` marked `STRICTER`. What
`ptxas` makes of these forms was not looked at. `ptxas` does not take the complement of a
predicate (`!p`) as the source of `cnot` ("Arguments mismatch"), nor a predicate.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on (`cnot.py -O3`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Cnot

/-- `cnot.t dst, a` -/
abbrev Form := LogicShift.Unary

/-- The types of `cnot`: `.b16`, `.b32`, `.b64`. -/
def types : List DataType := LogicShift.bitTypes

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := LogicShift.Unary.typed f

def decode (i : LInstr) : Except DecodeError Form := LogicShift.Unary.decode "cnot" types i

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := LogicShift.Unary.features f

/-- The result for an operand: "d = (a==0) ? 1 : 0", in the width of the type. -/
def value (t : DataType) (x : BitVec t.width) : BitVec t.width :=
  if x = 0 then 1 else 0

def exec (f : Form) : Prog Eff Control := LogicShift.Unary.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  LogicShift.Unary.typed_of_decode h

/-- **What `cnot` does.** If the source reads as `x` and the destination can be written,
the program has one behaviour: the destination is set to 1 if `x` is zero and to 0
otherwise, nothing else changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (if x = 0 then 1 else 0) s)) :=
  LogicShift.Unary.behaves_exec value f ha hw

end Cnot

end Instructions

end PTX
