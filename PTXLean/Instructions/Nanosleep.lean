module

public import PTXLean.Instructions.Common

/-!
# `nanosleep` (9.7.21.2)

```
nanosleep.u32 t;
```

"Suspends the thread for a sleep duration approximately close to the delay t, specified in
nanoseconds. t may be a register or an immediate value. The sleep duration is approximated,
but guaranteed to be in the interval [0, 2*t]. The maximum sleep duration is 1 millisecond.
The implementation may reduce the sleep duration for individual threads within a warp such
that all sleeping threads in the warp wake up together."

| Form | | Checked |
|---|---|---|
| `nanosleep.u32 t`, `t` a register of `.u32`, `.s32` or `.b32`, a component of a vector register of such a type, or an integer constant | defined: `t` is read, nothing is written, and control goes on to the next instruction | the device: random programs, and the probe for each kind of operand, with and without a guard |

Nothing of the section is refused.

**What the model has of it.** The model has no time: an instruction is one step of a
thread under a schedule, and how long a thread waits before its next step is not in it. So
the sleep, its length and the interval `[0, 2*t]` it lies in, the longest sleep of one
millisecond, and the threads of a warp that wake up together, are nothing a program can
see in the registers or in memory (`docs/coverage.md`), and the program of the form is the
read of `t` and `.next` (`exec`, `behaves_exec`). A schedule in which the thread takes its
next step later is a schedule the model has already.

**The value of `t`.** The section gives the sleep for every `t`: in `[0, 2*t]`, and at
most one millisecond. It calls no value of `t` invalid or undefined, and says of one above
a millisecond (`1000000`) only that the sleep is no longer than that. So every value of a
`.u32` is a defined `t`, and the form does the same with each. `t` is read all the same
(`Sem.read`), as the operand of every instruction is: a register that was never written
has no value, and the read of it is undefined behaviour in the core (`Interp.undefined`,
`.unwritten`), here as anywhere; the tests run such a kernel.

**The operand** (`operand`). "`t` may be a register or an immediate value", of the type
`.u32`: a register of a type compatible with `.u32` by 5.2.1 (`.u32`, `.s32`, `.b32`), a
component of a vector register of such a type, or a constant that has a value of `.u32`
(`Sem.canRead`). An integer constant is "converted to the appropriate size" (4.5.1), its
low 32 bits: `ptxas` takes `-1`, `4294967296` and `0xffffffffffffffff`, and `WARP_SZ` and
constant expressions such as `(1+2)`. `ptxas` refuses a register of another size or of a
floating-point type (`.f32`, `.f16x2`), a predicate and its complement, a whole vector
register, the bit bucket, a floating-point constant (`0f3F800000`, `1.5`), and the name of
a variable, a device function or the kernel, and so does the decoder.

**The modifiers.** One, the type, and it is `.u32`: `ptxas` refuses `nanosleep` with no
type, with `.s32`, `.b32` or `.u64`, the type twice, and other modifiers (`.sync`), and so
does the decoder.

**A guard** is the core's: under one that does not hold, the instruction does nothing in
the model, as on the device. There is no destination, so the rule for a guarded write to a
component of a vector register (`docs/deviations.md`, D1) has nothing to apply to: a
component as the source of a guarded `nanosleep` is defined, and was run.

**Where this follows `ptxas`, which is narrower than the text of the section**: a special
register is not an operand ("Special register argument not allowed for instruction
'nanosleep'"), which the spec says too: special registers are "accessed through mov or cvt
instructions" (chapter 10).

**Where this follows the spec, and `ptxas` takes more**: the address of a variable with an
offset (`g+4`), which the spec gives to `mov` (6.4.1, 9.7.10.3). It is a probe of
`scripts/probes/instructions.sh` marked `STRICTER`, and a mark of the sweep
(`units/9.7.21.2.marks`). What `ptxas` makes of it was not looked at.

**Versions and targets** (`Instructions/Features.lean`). "`nanosleep` introduced in PTX ISA
6.3", "requires `sm_70` or higher": the form names the feature `nanosleep`, which the table
has from PTX 6.3 on `sm_70` and higher. `scripts/probes/nanosleep.py` asks `ptxas` the form
with a register and with a constant at nine pairs of version and target from PTX 7.0 and
`sm_70` to PTX 9.2 and `sm_121`, and it takes each, and with PTX 7.0 and `sm_60`, `sm_61`
and `sm_62`, and it refuses each; the probe checks that the message is "Instruction
'nanosleep' requires .target sm_70 or higher". That the form is not there before PTX 6.3 is
from the spec only: the range of the project starts at 7.0. This `ptxas` takes the form also
under PTX 6.2 with `sm_70`, which the table does not follow: that was asked by hand on
2026-12-11 (exit status 0), is in no probe, and is not in the saved logs of the gate.

**What the probe ran.** `scripts/probes/nanosleep.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`, one thread: `nanosleep.u32` with `t` in a register of `.u32`,
`.s32` and `.b32` and in the second component of a `.v2 .u32` register, each loaded from
memory, and as a constant, with `t` 0, 1, 42, 1000, 1000000 (the longest sleep), 1000001
and `0xffffffff`; constants beyond `.u32` (`-1`, `2^32`, `2^63 - 1`, `2^64 - 1`), `WARP_SZ`,
`(1+2)`, `0b101`, `017` and `1U`; under each of a guard that holds (`@%p`, `@!%q`) and one
that does not (`@%q`, `@!%p`), with a register of each of the three types, the component
and a constant; and the three examples of the section: 86 cases. What is compared is what
the kernel stores after each case, nine words: two registers loaded or computed before the
instruction, one computed after it from them, the operand register or the component (and
the other component of the vector register), a word of global memory written before and
loaded back after, the two predicates and the register they were set from. Each is what the
section gives, what was there before. The whole buffer the kernel leaves, the inputs and the
bytes between them and the results among it, is compared byte for byte with that of the
same kernel without the `nanosleep` lines, and the inputs with what was given. A register
the kernel does not store is not compared. No time is measured, and nothing is claimed of
the sleep. The gate runs the probe with `-O0`; with the optimizer on (`nanosleep.py -O3`)
it was run by hand on 2026-12-11, exit status 0, every line ok, which is not in the saved
logs of the gate. Random programs are those of `lake exe instrfuzz`, which has the form
with a register of `.u32`, `.s32` and `.b32`, a component of the fuzzer's `.v4 .b32` vector
register and an integer constant as the operand, and guards; a program with it ends in the
same state in the model and on the device, compared on every register and every byte of the
memory of the program.

The model is of a module assembled without the optimizer (`docs/design.md`, 9.1).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Nanosleep

/-- The type of the instruction, and of `t`: `.u32`. -/
def type : DataType := .u32

/-- `nanosleep.u32 t`: the delay `t`, in nanoseconds. -/
structure Form where
  t : LAtom
deriving DecidableEq, Repr

/-- The operand can be read with the type of the instruction. -/
def Form.typed (f : Form) : Bool := Sem.canRead type f.t

/-- The operand: "`t` may be a register or an immediate value", of type `.u32`. A register
or a component of one of a type compatible with `.u32`, or a constant with a value of
`.u32`; not a special register (`ptxas`, and chapter 10). -/
def operand (t : LAtom) : Except DecodeError Unit :=
  if isValue t && Sem.canRead type t then .ok ()
  else invalid "nanosleep: the delay is a register of 32 bits of an integer or bit-size type, or an integer constant"

/-- Which form an instruction is: the one modifier `.u32`, and one operand. -/
def parse (i : LInstr) : Except DecodeError Form :=
  if i.mods != ["u32"] then invalid "nanosleep: the type is .u32, and there is no other modifier"
  else match i.operands.mapM atom? with
    | some [t] => (operand t).bind fun _ => .ok ⟨t⟩
    | _ => invalid "nanosleep: one operand, the delay, is expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- "`nanosleep` introduced in PTX ISA 6.3", "requires `sm_70` or higher". -/
def feature : Feature := ⟨"nanosleep"⟩

/-- What the form needs to be available: its type, and the instruction. -/
def features (_ : Form) : List Feature := type.feature?.toList ++ [feature]

/-- The delay is read, and nothing is written: the model has no time, and the sleep is
nothing a program can see. Control goes on to the next instruction. -/
def exec (f : Form) : Prog Eff Control := do
  let _ ← Sem.read type f.t
  pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `nanosleep` does.** If the delay reads as some value, the program has one
behaviour: nothing changes, and control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} {s : Exec} (f : Form) {x : BitVec type.width}
    (ht : Interp.Reads d id type f.t s x) :
    Interp.Behaves d id (exec f) s (.ok (.next, s)) := by
  show Interp.Behaves d id ((Sem.read type f.t).bind fun _ => Prog.pure Control.next) s _
  rw [ht.behaves_bind]
  exact Interp.behaves_pure _ _

end Nanosleep

end Instructions

end PTX
