module

public import PTXLean.Instructions.Common

/-!
# `trap` (9.7.21.4)

```
trap;
```

"Perform trap operation." "Abort execution and generate an interrupt to the host CPU."
No modifier and no operand; the examples of the section have it plain and under a guard
(`@p trap;`).

| Form | | Checked |
|---|---|---|
| `trap` | defined: the launch ends with the step that executes it, as a failure of a kind of its own (`Failure.aborted`); no state is left | the device: the probe |
| `trap` under a guard that holds | the same | the device: the probe |
| `trap` under a guard that does not hold | nothing: the core skips the instruction | the device: the probe; and the random programs |

Nothing is refused: the section has one form.

**What it means.** "Abort execution": the launch ends, for every thread of it, at the
step at which one thread executes `trap`. It is neither undefined behaviour nor something
the model has no semantics for, but a failure of its own kind (`Failure.aborted`), which
the spec defines. "Generate an interrupt to the host CPU": the host is told that the
launch failed. Nothing of the state is left to speak of: what the launch stored before
cannot be read by the host. So a run that executes `trap` stops as
`.failed .aborted`, whatever the threads did before and whatever the others would have
done after; the model does not say which other threads had run how far.

**What the device does.** The probe is `scripts/probes/trap.py`, run on an RTX 5090
(CUDA 13.2, `ptxas -O0`, `sm_120`). It compares the device with what was observed and
recorded. Where a launch fails, the probe sees the error the host is given and nothing
else: the runner stops at the failed `cuCtxSynchronize`, before the buffer is read back,
so nothing shows what any thread stored before the launch stopped. The kernels, with the
threads of a launch on the device and in the model (`Tests/Instructions/Trap.lean`, under
the same names):

| Kernel | Device | Model | What the device shows |
|---|---|---|---|
| `trap`: the thread executes it | 1 thread | 1 thread | `cuCtxSynchronize` returns error 719, "unspecified launch failure"; the buffer is not read |
| `trap, for one thread`: the guard holds for thread 1 only | 32 threads | 2 threads | the same error; the buffer is not read |
| `trap, for no thread`: the guard holds for no thread | 1 thread | 1 thread | the launch ends; the store of 7 is there |
| `trap, for no thread of 32`: the guard holds for no thread | 32 threads | 2 threads | the launch ends; the store of 7 is there |
| `trap after a store`: the thread stores and then executes `trap` | 1 thread | 1 thread | the same error; the buffer is not read |

In the model each kernel is stepped under a schedule written by hand, and a launch stops
with `.failed .aborted` when a thread reaches the `trap`, whatever the others have done:
the section says nothing of the other threads.

After each launch that fails, the probe launches a kernel that stores and checks what it
stored, so it shows that the GPU is usable after the `trap`. Each launch is a process of
its own (`ptxrun`) with a context of its own; a launch failure leaves that context
unusable, and the process ends with it, which frees it.

**The random programs** (`lake exe instrfuzz`) have `trap` under a guard that does not
hold, plain and negated: the guard's predicate is set just before by a comparison of a
register with itself. A program that contains such a `trap` ends in the same state in
the model and on the device. They cannot have a `trap` that is executed: the launch then
fails and there is no state to compare.

It is of PTX 1.0 and "supported on all target architectures", so it names no feature.

The decoder is checked against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Trap.lean`).

This file held `exit` (9.7.14.7) too, as a pilot; it is in `Exit.lean` now, unchanged.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Trap

/-- A decoded instruction. -/
inductive Form where
  | trap
deriving DecidableEq, Repr

/-- The instruction is this one. -/
def claims (i : LInstr) : Bool := i.opcode == "trap"

def decode (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands with
  | [], [] => .ok .trap
  | _, _   => invalid "trap: no modifier and no operand are expected"

/-- The form needs nothing to be available. -/
def features (_ : Form) : List Feature := []

def exec : Form → Prog Eff Control
  | .trap => Sem.abort

/-- There is no operand to read or write. -/
def Form.typed (_ : Form) : Bool := true

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `trap` does**: the program stops, as aborted, from any state. -/
theorem behaves_trap (s : Exec) : Interp.Behaves d id (exec .trap) s (.error .aborted) :=
  ⟨Interp.admitted_fail _ _, Interp.run_fail _ _⟩

end Laws

end Trap

end Instructions

end PTX
