module

public import Kernels.Syntax
public import Kernels.Dot.Basic
public import Kernels.Dot.Contract
public import Kernels.Dot.Example
public import Kernels.Dot.Proof

/-!
# Kernels

Kernels with theorems about them, each in a directory of its own. They are written against
the core and the instructions and import nothing else; what is proved about them over the
reals is in `Kernels/Reals`, which may import `PTXLean.Reals` and Mathlib.

* `Kernels/Dot`: the dot product of two single-precision arrays, by one thread. The
  kernel, what it is compared with, the statement (`Dot.Correct`) and its proof
  (`Dot.correct`).
-/
