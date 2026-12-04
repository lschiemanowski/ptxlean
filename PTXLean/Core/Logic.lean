module

public import PTXLean.Core.Logic.Operand
public import PTXLean.Core.Logic.Oracle
public import PTXLean.Core.Logic.Memory
public import PTXLean.Core.Logic.Step
public import PTXLean.Core.Logic.Call
public import PTXLean.Core.Logic.Exact
public import PTXLean.Core.Logic.After
public import PTXLean.Core.Logic.Launch
public import PTXLean.Core.Logic.Group
public import PTXLean.Core.Logic.Shared
public import PTXLean.Core.Logic.Barrier
public import PTXLean.Core.Logic.Complete
public import PTXLean.Core.Logic.Orderly

/-!
# Logic: what is derived

Theorems for stating and proving what a program does, so that a proof about an instruction
does not unfold the interpreter. Everything here is proved from the kernel, so it adds
nothing to what must be trusted (`docs/design.md`, 9.2).

* `Logic/Operand.lean`: reading an operand and writing a destination.
* `Logic/Oracle.lean`: a question to the oracle.
* `Logic/Memory.lean`: loading and storing.
* `Logic/Step.lean`: from a law about the program of an instruction to a law about a step.
* `Logic/Call.lean`: the steps of a call and of a return from one.
* `Logic/Exact.lean`: the exact value a register holds besides its bits, and the
  assembler's choice at an instruction (multiply-add fusion).
* `Logic/After.lean`: what is still known after a step, about the thread that took it and
  about everything else.
* `Logic/Launch.lean`: memory in a launch: the start, loads from and stores to global
  memory, and the parameters of a kernel.
* `Logic/Group.lean`: a step of a group: how its threads are found to meet, their parts as
  steps of threads, its one outcome, and that it is the same step whichever member names
  it.
* `Logic/Shared.lean`: loads from and stores to the shared memory of a CTA.
* `Logic/Barrier.lean`: the two steps of a thread at a barrier, and a barrier with a
  thread count that stays complete for the same threads.
* `Logic/Complete.lean`: an invariant of the machine by which a barrier that is complete
  has a thread whose step completes it.
* `Logic/Orderly.lean`: the condition on the programs of an instruction set from which
  the condition of that invariant on its steps follows, and the tactic that shows it of a
  program.
-/
