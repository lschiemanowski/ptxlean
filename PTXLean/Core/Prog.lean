module

public import PTXLean.Core.Prog.Basic
public import PTXLean.Core.Prog.Lemmas

/-!
# Effect programs

The mechanism instruction meanings are written in: programs over a set of effects, and
the generic ways to read one. Nothing here knows about PTX.

* `Prog/Basic.lean`: programs, the monad, the readings `run` and `log`.
* `Prog/Lemmas.lean`: the laws clients reason with.
-/
