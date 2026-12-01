module

public import Kernels.Dot.Contract

/-!
# The dot product, one thread: a launch to run

One launch of the kernel of the kind `Correct` speaks of, with the memory and the
arguments left open, and the run of it in the model. It is what the examples in
`Tests/Kernels/Dot.lean` evaluate and what `lake exe dotcheck` compares with the device.

The layout is one of many: the theorem is about every layout, and the examples can only
try some.
-/

@[expose] public section

namespace PTX.Kernels.Dot.Example

/-- Where the windows are. Global memory is anywhere else. -/
def windows : Windows where
  const  := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared := ⟨0x30000, 0x10000⟩
  param  := ⟨0x40000, 0x1000⟩

/-- One thread; the four parameters one after the other in the parameter window. -/
def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none, none, none, none]],
                funcs := [0x80000000] },
    params := [some ⟨0, 8⟩, some ⟨8, 8⟩, some ⟨16, 8⟩, some ⟨24, 4⟩] }

/-- The start: this global memory, and the arguments. -/
def start (global : Mem) (x y out : BitVec 64) (n : BitVec 32) : Start :=
  { args := [arg 8 x, arg 8 y, arg 8 out, arg 4 n], global, shared := [[]],
    frames := [[[none, none, none, none]]] }

/-- An allocation that holds these words from `base` on. -/
def region (base : Nat) (ws : List (BitVec 32)) (writable : Bool := true) : Region :=
  { base, bytes := (ws.flatMap (Mem.toBytes 4)).toArray, writable }

/-- Global memory with these allocations. -/
def memory (rs : List Region) : Option Mem := Mem.allocAll {} rs

def me : ThreadId := ⟨0, 0⟩

/-- The machine at the start of the launch. -/
def machine? (global : Mem) (x y out : BitVec 64) (n : BitVec 32) : Option Machine :=
  Machine.init linked launch (start global x y out n)

/-- The run of `k` steps of the thread. -/
def run (k : Nat) (oracle : List Nat) (global : Mem) (x y out : BitVec 64) (n : BitVec 32) :
    Option (Except Stop Exec) :=
  (machine? global x y out n).map fun M =>
    Run.exec Instructions.semantics linked (List.replicate k me) ⟨M, oracle⟩

/-- The state after the steps a launch with `n` elements takes. -/
def final? (oracle : List Nat) (global : Mem) (x y out : BitVec 64) (n : BitVec 32) :
    Option Exec :=
  (run (steps n.toNat) oracle global x y out n).bind (·.toOption)

end PTX.Kernels.Dot.Example
