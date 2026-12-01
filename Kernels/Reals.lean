module

public import Kernels.Reals.Dot

/-!
# Kernels, over the reals

What is proved about the kernels of `Kernels/` with real numbers: how far what a kernel
computes is from the mathematical formula it stands for. These files may import
`PTXLean.Reals` and Mathlib; the kernels and the theorems about their bits do not.

* `Kernels/Reals/Dot.lean`: the dot product by one thread, against the exact dot product.
-/
