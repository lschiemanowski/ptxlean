module

public import PTXLean.Core.Logic.Operand
public import PTXLean.Core.Logic.Oracle
public import PTXLean.Core.Logic.Memory
public import PTXLean.Core.Logic.Step
public import PTXLean.Core.Logic.Call
public import PTXLean.Core.Logic.Exact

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
-/
