module

public import PTXLean.Core.Machine.Launch
public import PTXLean.Core.Machine.Special
public import PTXLean.Core.Machine.Basic
public import PTXLean.Core.Machine.Lemmas

/-!
# The machine

The state of one launch (`docs/design.md`, 7.1): the launch record and which launches can
happen (`Machine/Launch.lean`), the values of the special registers
(`Machine/Special.lean`), and the state itself with how it starts (`Machine/Basic.lean`).
The laws are in `Machine/Lemmas.lean`.
-/
