module

public import PTXLean.Instructions.Common

/-!
# `exit` (9.7.14.7)

```
exit;
```

"Terminate a thread." "Ends execution of a thread." No modifier and no operand; the
examples of the section have it plain and under a guard (`@p exit;`).

| Form | | Checked |
|---|---|---|
| `exit` | defined: the thread that executes it ends (`Control.exit`, which the kernel turns into `Thread.halt`); the others go on | the device: the probe |
| `exit` under a guard that holds | the same | the device: the probe |
| `exit` under a guard that does not hold | nothing: the core skips the instruction | the device: the probe; and the random programs |

Nothing is refused: the section has one form. Anything else after the opcode (a modifier
such as `.uni`, an operand) is invalid, as `ptxas` says.

**What it means.** The program of `exit` says only that the thread ends; the kernel ends
it (`Step.control`): its frames, its local memory and its copies are dropped
(`Thread.halt`), and it takes no further step. Nothing else changes: what the thread
stored before stays, the other threads go on, and when every thread has ended the launch
ends as any other, with no failure (in contrast to `trap`, 9.7.21.4, which ends the launch
as `Failure.aborted`). In a called function `exit` ends the thread and not the call: all
its frames are dropped at once (`control_exit`), where `ret` drops one and goes back to the
caller. At the top of the kernel, with one frame, `ret` and `exit` do the same
(`control_ret_top`).

"Barriers exclusively waiting on arrivals from exited threads are always released" is the
kernel's rule for a barrier, not this instruction's: a barrier without a count is complete
when every thread of the CTA that has not exited has arrived (`Step.participants`,
`Step.barrierOpen`), so an exit can complete it. How the barrier instructions read that is
theirs (`Bar.lean`, 9.7.15.1, which is `part`): `barrier.sync` is complete for the threads
that are left; for an aligned barrier, such as `bar.sync`, that a thread exited without
coming to, the model of `bar` says undefined behaviour (`Step.missing`).

**What the device does.** The probe is `scripts/probes/exit.py`, run on an RTX 5090
(CUDA 13.2, `sm_120`), each kernel assembled by `ptxas -O0` and again by `ptxas -O3`, with
the same outcome both times. The host is told that every launch succeeded
(`cuCtxSynchronize` returns success), and the buffer shows which threads stored. The
kernels, with the threads of a launch on the device and in the model
(`Tests/Instructions/Exit.lean`, under the same names):

| Kernel | Device | Model | What the device shows |
|---|---|---|---|
| `exit`: the thread exits before its store | 1 thread | 1 thread | nothing is stored |
| `exit between two stores` | 1 thread | 1 thread | the store before is there, the one after is not |
| `exit, for one thread of 32`: thread 1 exits | 32 threads | 2 threads | every thread but 1 stores |
| `exit, for every thread of 32` | 32 threads | 2 threads | nothing is stored |
| `exit, for some threads`: every thread stores, threads 0 to 7 exit (thread 0 of 2 in the model), every thread stores again | 32 threads | 2 threads | every first store, and the second of threads 8 to 31 |
| `exit, for no thread`: the guard holds for no thread | 32 threads | 2 threads | every thread stores |
| `exit in a called function`: thread 1 calls a function that executes `exit` | 32 threads | 2 threads | every thread but 1 stores after the call |
| `ret in a called function`: the same with `ret` | 32 threads | 2 threads | every thread stores after the call |
| `exit and barrier.sync`: every thread but 0 exits | 32 threads | 2 threads | thread 0 gets past `barrier.sync 0` and stores |
| `exit and bar.sync`: thread 1 and the second warp exit | 64 threads | 2 threads | the threads that are left get past `bar.sync 0` and store; the model has no result here (undefined behaviour, the model of `bar`), so this kernel shows the device and is not a comparison |

In the model each kernel is stepped under a schedule written by hand.

**The random programs** (`lake exe instrfuzz`) have `exit` under a guard that does not
hold, plain and negated: the guard's predicate is set just before by a comparison of a
register with itself. A program that contains such an `exit` ends in the same state in the
model and on the device. They cannot have an `exit` that is executed: the thread that runs
the program would not come to the end where the device stores its registers.

It is of PTX 1.0 and "supported on all target architectures", so it names no feature.

The decoder is checked against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Exit.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Exit

/-- A decoded instruction. -/
inductive Form where
  | exit
deriving DecidableEq, Repr

/-- The instruction is this one. -/
def claims (i : LInstr) : Bool := i.opcode == "exit"

def decode (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands with
  | [], [] => .ok .exit
  | _, _   => invalid "exit: no modifier and no operand are expected"

/-- The form needs nothing to be available. -/
def features (_ : Form) : List Feature := []

def exec : Form → Prog Eff Control
  | .exit => .pure .exit

/-- There is no operand to read or write. -/
def Form.typed (_ : Form) : Bool := true

/-! ## What executing it does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `exit` does**: nothing to the state, and the thread ends. -/
theorem behaves_exit (s : Exec) : Interp.Behaves d id (exec .exit) s (.ok (.exit, s)) :=
  Interp.behaves_pure _ _

variable {F : Type} (m : LModule F) (w : Windows) (t : Thread) (o : List Nat)

/-- **What the kernel makes of it**: the thread ends, with all its frames, also in a
called function; the call does not return. -/
theorem control_exit : Step.control m w t .exit o = .ok (t.halt, o) := rfl

/-- The thread that executed `exit` is done. -/
theorem done_halt : t.halt.done = true := rfl

/-- **At the top of the kernel `ret` is `exit`**: with one frame, a return ends the thread
as `exit` does. -/
theorem control_ret_top {fr : Frame} (h : t.frames = [fr]) :
    Step.control m w t .ret o = Step.control m w t .exit o := by
  simp [Step.control, Step.ret, h]; rfl

end Laws

end Exit

end Instructions

end PTX
