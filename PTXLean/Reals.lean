module

public import PTXLean.Core
public import PTXLean.Instructions
public import PTXLean.Reals.Round
public import PTXLean.Reals.Encode
public import PTXLean.Reals.Floats
public import PTXLean.Reals.Fma
public import PTXLean.Reals.Mma

/-!
# PTXLean.Reals

The real-number view of the semantics: the value of a float as a real, error-bound lemmas,
and the concrete admissibility predicates. This is the only library that imports Mathlib.
See `docs/design.md`.

* `Reals/Round.lean`: how far rounding moves a value, for every format and rounding mode.
* `Reals/Encode.lean`: a rounded result has an encoding, and decoding it gives the value back.
* `Reals/Floats.lean`: what `.ftz` and `.sat` do to a number.
* `Reals/Fma.lean`: how far the value of `fma` is from `a * b + c`.
* `Reals/Mma.lean`: how far an element of a floating-point `mma.sync` is from its row of A
  times its column of B plus C, under the bound the launch lists for the device.
-/
