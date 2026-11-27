module

public import PTXLean.Core.Interp.Basic
public import PTXLean.Core.Interp.Lemmas

/-!
# The interpreter

What each effect does to a machine (`docs/design.md`, 8.4).

* `Interp/Basic.lean`: the state a program runs against, the handler, the oracle, the
  run of a program and its record.
* `Interp/Lemmas.lean`: what each effect does, what no program can do, and the laws of
  the record.
-/
