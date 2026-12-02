module

public import Kernels.Exchange.Basic

/-!
# Threads that read what their neighbours wrote before a barrier: a launch to run

One launch of the kernel of the kind `exchanges` speaks of (`Kernels/Exchange/Proof.lean`),
with the number of threads, the memory and the argument left open, and the run of it in
the model under a schedule. It is what the examples in `Tests/Kernels/Exchange.lean`
evaluate.

The layout is one of many: the theorem is about every layout, and the examples can only
try some.
-/

@[expose] public section

namespace PTX.Kernels.Exchange.Example

/-- Where the windows are. Global memory is anywhere else. -/
def windows : Windows where
  const  := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared := ⟨0x30000, 0x10000⟩
  param  := ⟨0x40000, 0x1000⟩

/-- One CTA, a row of `threads` threads; the parameter at the start of the parameter
window. -/
def launch (threads : Nat) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none]], funcs := [0x80000000] },
    params := [some ⟨0, 8⟩] }

/-- The start: this global memory, and the address of the buffer as the argument. -/
def start (threads : Nat) (global : Mem) (buf : BitVec 64) : Start :=
  { args := [arg 8 buf], global, shared := [[]], frames := [List.replicate threads [none]] }

/-- Global memory with one allocation that holds these words from `base` on. -/
def memory (base : Nat) (ws : List (BitVec 32)) : Option Mem :=
  Mem.allocAll {} [{ base, bytes := (ws.flatMap (Mem.toBytes 4)).toArray, writable := true }]

/-- The machine at the start of the launch. -/
def machine? (threads : Nat) (global : Mem) (buf : BitVec 64) : Option Machine :=
  Machine.init linked (launch threads) (start threads global buf)

/-- The run of a schedule. -/
def run (threads : Nat) (ids : List ThreadId) (global : Mem) (buf : BitVec 64) :
    Option (Except Stop Exec) :=
  (machine? threads global buf).map fun M =>
    Run.exec Instructions.semantics linked ids ⟨M, []⟩

/-- Whether the run ended with every thread returned, and the first `k` words of the
buffer then. -/
def outcome (threads : Nat) (ids : List ThreadId) (global : Mem) (buf : BitVec 64) (k : Nat) :
    Option (Bool × List (Option (BitVec 32))) :=
  ((run threads ids global buf).bind (·.toOption)).map fun s =>
    (s.machine.done, (List.range k).map fun i => (s.machine.global.load (word buf i) 4).toOption)

end PTX.Kernels.Exchange.Example
