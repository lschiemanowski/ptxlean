module

public import PTXLean.Core.Effect.Basic
public import PTXLean.Core.Effect.Operand
public import PTXLean.Core.Effect.Lemmas

/-!
# Effects

What an instruction can ask of the machine, and the programs instruction meanings are
built from.

* `Effect/Basic.lean`: the closed list of effects, failure, oracle codes, control results.
* `Effect/Operand.lean`: reading a source operand and writing a destination.
* `Effect/Lemmas.lean`: the laws clients reason with.
-/
