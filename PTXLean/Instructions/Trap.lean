module

public import PTXLean.Instructions.Common

/-!
# `trap` (9.7.21.4) and `exit` (9.7.14.7)

**Status: pilots.** Two instructions without a modifier or an operand, in one file
because each is one line.

* **`trap`**: "Abort execution and generate an interrupt to the host CPU." The launch
  ends with the step that executes it, as a failure of a kind of its own
  (`Failure.aborted`): it is neither undefined behaviour nor something the model has no
  semantics for. No state is left. On an RTX 5090 a launch in which one thread of 32
  executes `trap` fails as a whole (the host gets "unspecified launch failure"), also
  after the thread has stored to global memory; with a guard that fails for every
  thread it ends like any other (`scripts/probes/trap.py`).
* **`exit`**: "Ends execution of a thread." The thread is done; the others go on.
  "Barriers exclusively waiting on arrivals from exited threads are always released",
  which is the kernel's rule for a barrier (`Step.barrierOpen`).

Both are of PTX 1.0 and "supported on all target architectures", so they name no feature.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Trap.lean`); kernels on an RTX 5090
(`scripts/probes/trap.py`), the same in the model.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Trap

/-- A decoded instruction. -/
inductive Form where
  | trap
  | exit
deriving DecidableEq, Repr

/-- The instruction is one of these. -/
def claims (i : LInstr) : Bool := i.opcode == "trap" || i.opcode == "exit"

def decode (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands with
  | [], [] => .ok (if i.opcode == "trap" then .trap else .exit)
  | _, _   => invalid "trap, exit: no modifier and no operand are expected"

/-- The forms need nothing to be available. -/
def features (_ : Form) : List Feature := []

def exec : Form → Prog Eff Control
  | .trap => Sem.abort
  | .exit => .pure .exit

/-- There is no operand to read or write. -/
def Form.typed (_ : Form) : Bool := true

/-! ## What executing them does -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- **What `exit` does**: nothing to the state, and the thread ends. -/
theorem behaves_exit (s : Exec) : Interp.Behaves d id (exec .exit) s (.ok (.exit, s)) :=
  Interp.behaves_pure _ _

end Laws

end Trap

end Instructions

end PTX
