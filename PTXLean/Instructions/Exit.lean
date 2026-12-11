module

public import PTXLean.Instructions.Common

/-!
# `exit` (9.7.14.7)

**Status: pilot.** It was written together with `trap` (9.7.21.4) in `Trap.lean`, and
was moved here unchanged by the unit of `trap`, so that each instruction has a file of its
own. Its unit decides whether every form of the section is defined or refused by name.

"Ends execution of a thread." The thread is done; the others go on. "Barriers
exclusively waiting on arrivals from exited threads are always released", which is the
kernel's rule for a barrier (`Step.barrierOpen`).

It is of PTX 1.0 and "supported on all target architectures", so it names no feature.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Exit.lean`); kernels on an RTX 5090
(`scripts/probes/trap.py`, which runs the kernels of `trap` and of `exit`), the same in
the model.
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

end Laws

end Exit

end Instructions

end PTX
