module

public import PTXLean.Instructions.LogicShift

/-!
# `xor` (9.7.9.3)

```
xor.type d, a, b;      .type = { .pred, .b16, .b32, .b64 }
```

"Compute the bit-wise exclusive-or operation for the bits in a and b": `d = a ^ b`. "The
size of the operands must match, but not necessarily the type. Allowed types include
predicate registers."

| Form | | Checked |
|---|---|---|
| `xor.b16`, `xor.b32`, `xor.b64` | defined: the bits that are set in exactly one of the sources | the device: random programs, and the probe |
| `xor.pred` | defined: true where the sources differ | the device: random programs, and the probe |
| any of them under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for `mov`, `add`, `sub` and `and`: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1). Seen for `xor`: where the guard is false, the second component of a `.v2` register gets the value of the first. The first component keeps its value, as the spec says, and is refused with the others | the probe records what the device does with the first and the second component of a `.v2` register, for the three bit-size types (a predicate has no vector); a `.v4` register was not run |

The form, its decoder and its program are those of `Instructions/LogicShift.lean`
(`LogicShift.Binary`), which this file uses as it is, with the operation of `xor`. What
that file says of `ptxas` and of the device was observed there for `and`; everything said
below was observed again for `xor`, by the probes named here.

The probe is `scripts/probes/xor.py`, run on an RTX 5090 with the module assembled by
`ptxas -O0`. It compares the device with the section as read in Python, not with the
model. `scripts/probes/xor-vectors.py` writes what the device gives into
`Tests/Instructions/XorVectors.lean` for the cases of the probe in which the instruction
is executed and whose form the model defines: those without a guard, and those under a
guard that holds with a register as destination. There the model's result is checked
against every row, a constant read as the model reads it (`Const.toBits?`). It leaves out
the cases under a guard that does not hold, although the model defines them where the
destination is a register (nothing is written): for those the probe compares the device
with the spec only, the destination keeps its value. And it leaves out every case with a
component as destination under a guard, which is refused. `Tests/Instructions/Xor.lean`
has examples chosen by hand. Random programs are those of `lake exe instrfuzz`, which has
the four types, the registers its programs declare, components of the `.v4 .u32` register
and constants as sources, and guards. The registers of a random program are of the types
`.b16`, `.u16` and `.s16`; `.b32`, `.u32`, `.s32` and `.f32`; `.b64`, `.u64`, `.s64` and
`.f64`; and `.pred`. None is `.f16` or `.f16x2`: those two were run by the probe only.

**A guard that does not hold** is compared between the model and the device by the random
programs only: they have `xor` under a guard, plain and negated, on a predicate whose
value the program computes, and the model and the device must agree on every register at
the end. A program does not record whether a guard held, so this says that guarded `xor`
agrees, and not how many of the guards were false. The kernel stepped in
`Tests/Instructions/Xor.lean` has one `xor` under a guard that does not hold; it was not
run on the device.

**The operands** (`LogicShift.operands`). "The size of the operands must match, but not
necessarily the type": a register of any fundamental type of the size of the instruction
type is an operand, which is the ordinary rule for a bit-size type (5.2.1), and with
`.pred` a predicate register. What the probe ran: with `.b16` registers of the types
`.b16`, `.u16`, `.s16` and `.f16`; with `.b32` of `.b32`, `.u32`, `.s32`, `.f32` and
`.f16x2`; with `.b64` of `.b64`, `.u64`, `.s64` and `.f64`; as destination and as source,
of one type and mixed. In the cases the probe records as D1, it also asks that the other
component of the vector register, which the instruction does not name, keeps its value. One register can be the destination and both sources
(`xor.b32 x, x, x`): the result is zero, on the device for the three bit-size types and
for `.pred`.

**Constants.** An integer constant "is converted to the appropriate size based on the data
or instruction type at its use" (4.5.1): its low bits. For a predicate, "integer constants
are allowed and are interpreted as in C, i.e., zero values are False and non-zero values
are True" (4.5). The device reads the sources of `xor.pred` that way, in either place and
in both, for the twelve constants of the probe, among them ones whose low 32 bits are zero
(the third source of `setp` it does not read that way: `docs/deviations.md`, D4). A
floating-point constant is an operand where its size is that of the type: `0f3F800000`
with `.b32`, `0d3FF8000000000000` and `1.5` with `.b64`, as their bits ("type checking
rules remain the same for integer, floating-point, and bit-size types", 4.5). The probe
has each of these kinds as either source and as both.

**Versions and targets.** "Introduced in PTX ISA version 1.0", and "supported on all
target architectures": a form names its type as a feature and nothing else. Asked of
`ptxas` for PTX 9.2 and `sm_120` only.

**Where this follows `ptxas`, which is narrower than the text of the section**: the bit
bucket is not a destination ("Result discard mode is not allowed for instruction 'xor'").
A special register is not a source, which the spec says itself: special registers are
"accessed through mov or cvt instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: `!p`, the complement of a
predicate register, as a source of `xor.pred`: the syntax of the section has no `{!}`
before a source, which the spec writes where a complement is an operand (`{!}c` of `setp`,
9.7.7.2; `{!}a` of `vote`, 9.7.15.9). And the address of a variable with an offset
(`g+4`), the name of a device function or the name of the kernel as a source, which the
spec gives to `mov` (9.7.10.3). Each is a probe of `scripts/probes/instructions.sh` marked
`STRICTER`, and a line of `units/9.7.9.3.marks`. What `ptxas` makes of these forms was not
looked at.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1). On the
cases of the probe the device gave the same with the optimizer on (`xor.py -O3`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Xor

/-- `xor.t dst, a, b` -/
abbrev Form := LogicShift.Binary

/-- The types of `xor`: `.pred`, `.b16`, `.b32`, `.b64`. -/
def types : List DataType := LogicShift.logicTypes

/-- The operands of the form can be read and written with its type. -/
def Form.typed (f : Form) : Bool := LogicShift.Binary.typed f

def decode (i : LInstr) : Except DecodeError Form := LogicShift.Binary.decode "xor" types i

/-- What the form needs to be available: its type. "Introduced in PTX ISA version 1.0",
"supported on all target architectures". -/
def features (f : Form) : List Feature := LogicShift.Binary.features f

/-- The result for two operands: "d = a ^ b". For a predicate, which is one bit, that is
true where the two differ. -/
def value (t : DataType) (x y : BitVec t.width) : BitVec t.width := x ^^^ y

def exec (f : Form) : Prog Eff Control := LogicShift.Binary.exec value f

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  LogicShift.Binary.typed_of_decode h

/-- **What `xor` does.** If the sources read as `x` and `y` and the destination can be
written, the program has one behaviour: the destination is set to `x ^^^ y`, nothing else
changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x y : BitVec f.t.width}
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) :
    Interp.Behaves d id (exec f) s
      (.ok (.next, Interp.setDest id f.t f.dst (x ^^^ y) s)) :=
  LogicShift.Binary.behaves_exec value f ha hb hw

end Xor

end Instructions

end PTX
