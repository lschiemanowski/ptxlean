module

public import Kernels.Counter.Basic

/-!
# A counter that every thread of a launch adds to: a launch to run

One launch of the kernel of the kind `counts` speaks of (`Kernels/Counter/Proof.lean`),
with the number of CTAs and of threads, the memory and the argument left open, and the run
of it in the model under a schedule. It is what the examples in
`Tests/Kernels/Counter.lean` evaluate.

The layout is one of many: the theorem is about every layout, grid and block, and the
examples can only try some.
-/

@[expose] public section

namespace PTX.Kernels.Counter.Example

/-- Where the windows are. Global memory is anywhere else. -/
def windows : Windows where
  const  := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared := ⟨0x30000, 0x10000⟩
  param  := ⟨0x40000, 0x1000⟩

/-- `ctas` CTAs in a row, each a row of `threads` threads; the parameter at the start of
the parameter window. -/
def launch (ctas threads : Nat) : Launch :=
  { entry := 0, grid := ⟨ctas, 1, 1⟩, block := ⟨threads, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none]], funcs := [0x80000000] },
    params := [some ⟨0, 8⟩] }

/-- The start: this global memory, and the address of the word as the argument. -/
def start (ctas threads : Nat) (global : Mem) (w : BitVec 64) : Start :=
  { args := [arg 8 w], global, shared := List.replicate ctas [],
    frames := List.replicate ctas (List.replicate threads [none]) }

/-- Global memory with one allocation that holds these words from `base` on. -/
def memory (base : Nat) (ws : List (BitVec 32)) : Option Mem :=
  Mem.allocAll {} [{ base, bytes := (ws.flatMap (Mem.toBytes 4)).toArray, writable := true }]

/-- The machine at the start of the launch. -/
def machine? (ctas threads : Nat) (global : Mem) (w : BitVec 64) : Option Machine :=
  Machine.init linked (launch ctas threads) (start ctas threads global w)

/-- The run of a schedule. -/
def run (ctas threads : Nat) (ids : List ThreadId) (global : Mem) (w : BitVec 64) :
    Option (Except Stop Exec) :=
  (machine? ctas threads global w).map fun M =>
    Run.exec Instructions.semantics linked ids ⟨M, []⟩

/-- Whether the run ended with every thread returned, and the word at `w` then. -/
def outcome (ctas threads : Nat) (ids : List ThreadId) (global : Mem) (w : BitVec 64) :
    Option (Bool × Option (BitVec 32)) :=
  ((run ctas threads ids global w).bind (·.toOption)).map fun s =>
    (s.machine.done, (s.machine.global.load w.toNat 4).toOption)

end PTX.Kernels.Counter.Example
