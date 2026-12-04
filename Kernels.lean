module

public import Kernels.Syntax
public import Kernels.Dot.Basic
public import Kernels.Dot.Contract
public import Kernels.Dot.Example
public import Kernels.Dot.Proof
public import Kernels.Dot.Trust
public import Kernels.Counter.Basic
public import Kernels.Counter.Example
public import Kernels.Counter.Proof
public import Kernels.Exchange.Basic
public import Kernels.Exchange.Example
public import Kernels.Exchange.Proof
public import Kernels.Exchange.Trust

/-!
# Kernels

Kernels with theorems about them, each in a directory of its own. They are written against
the core and the instructions and import nothing else; what is proved about them over the
reals is in `Kernels/Reals`, which may import `PTXLean.Reals` and Mathlib.

* `Kernels/Dot`: the dot product of two single-precision arrays, by one thread. The
  kernel, what it is compared with, the statement (`Dot.Correct`) and its proof
  (`Dot.correct`); and what it gives in the form of `Trust` (`Dot.runs`).
* `Kernels/Counter`: one word of global memory that every thread of a launch adds to with
  `atom.add`, after loading its address and computing its number. The kernel, and that no
  addition is lost under any schedule, from the launch on (`Counter.counts`).
* `Kernels/Exchange`: a row of threads, each of which writes a word, waits at `bar.sync`,
  and reads the word its neighbour wrote. The kernel, and that under any schedule no
  behaviour fails, every thread has read what its neighbour wrote when the launch has
  ended, and every behaviour can be continued to the end (`Exchange.exchanges`); and what
  it gives in the form of `Trust` (`Exchange.runs`).
-/
