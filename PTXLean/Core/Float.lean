module

public import PTXLean.Core.Float.Format
public import PTXLean.Core.Float.Value
public import PTXLean.Core.Float.Encode
public import PTXLean.Core.Float.Round
public import PTXLean.Core.Float.Lemmas

/-!
# Floating point

A generic library of binary floating-point formats, independent of PTX.

* `Float/Format.lean`: `FloatFormat`, the description of an encoding.
* `Float/Value.lean`: `FVal`, what an encoding stands for, and the exact operations.
* `Float/Encode.lean`: `decode` and `encode?`.
* `Float/Round.lean`: rounding modes, `round`, and the rounded operations.
* `Float/Lemmas.lean`: the laws proved so far.

Every operation is the exact operation on rationals followed by one rounding step.
-/
