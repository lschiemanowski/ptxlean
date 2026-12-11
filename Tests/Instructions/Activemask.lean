module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `activemask`

What the decoder of `PTXLean/Instructions/Activemask.lean` says, with an example for each
probe of `scripts/probes/instructions.sh` under the same name; and the kernels of
`scripts/probes/activemask.py`, under the same names, with the masks an RTX 5090 gave as
the answers of the oracle.
-/

namespace PTX.Tests.Instructions.Activemask

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- activemask
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%br")])
    = .accepted := by decide +kernel
-- activemask-u32-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%r")])
    = .accepted := by decide +kernel
-- activemask-s32-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%s")])
    = .accepted := by decide +kernel
-- activemask-f32-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%f")])
    = .accepted := by decide +kernel
-- activemask-f16x2-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%hx")])
    = .accepted := by decide +kernel
-- activemask-f16-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- activemask-b16-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%bh")])
    = .invalid := by decide +kernel
-- activemask-u64-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- activemask-b64-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- activemask-u16-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%h")])
    = .invalid := by decide +kernel
-- activemask-predicate
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%p")])
    = .invalid := by decide +kernel
-- activemask-u32
example : verdict (ins "activemask" ["u32"] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- activemask-b64
example : verdict (ins "activemask" ["b64"] [.atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- activemask-no-type
example : verdict (ins "activemask" [] [.atom (.ident "%br")])
    = .invalid := by decide +kernel
-- activemask-bucket
example : verdict (ins "activemask" ["b32"] [.atom (.bucket)])
    = .invalid := by decide +kernel
-- activemask-component
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%vb" (some 0))])
    = .accepted := by decide +kernel
-- activemask-component-v4
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%v" (some 3))])
    = .accepted := by decide +kernel
-- activemask-component-f32
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%vf" (some 1))])
    = .accepted := by decide +kernel
-- activemask-vector
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%vb")])
    = .invalid := by decide +kernel
-- activemask-constant
example : verdict (ins "activemask" ["b32"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- activemask-two
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%br"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- activemask-none
example : verdict (ins "activemask" ["b32"] [])
    = .invalid := by decide +kernel
-- activemask-guard
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%br")] (gd "%p"))
    = .accepted := by decide +kernel
-- activemask-guard-not
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%br")] (gd "%p" true))
    = .accepted := by decide +kernel
-- activemask-guard-component: DEVICE: D1. A guarded write to a component of a vector register is refused for every instruction (`Sem.guardSafe`); not run with activemask.
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%vb" (some 0))] (gd "%p"))
    = .undefined := by decide +kernel
-- activemask-sync
example : verdict (ins "activemask" ["sync", "b32"] [.atom (.ident "%br")])
    = .invalid := by decide +kernel
-- activemask-type-twice
example : verdict (ins "activemask" ["b32", "b32"] [.atom (.ident "%br")])
    = .invalid := by decide +kernel
-- activemask-special-register
example : verdict (ins "activemask" ["b32"] [.atom (.ident "%tid")])
    = .invalid := by decide +kernel

/-! ### Kernels

Every kernel begins with

```
0  mov.u32 %t, %tid.x
1  mov.b32 %m, 0xdead
2  mov.u32 %l, %laneid
3  setp.lt.u32 %lo, %l, 16        // the lanes 0 to 15
```

and ends with `ret`. The device's kernels store `%m` to a buffer; here the register is
read, in a state before the threads return, and the loop of `one way, later` goes round
three times and not 100000. Which threads are active together is not in the model: the mask is an answer of the
oracle, and the kernel holds it to the bit of the thread itself and to the threads of the
warp that have not exited (`Interp.activeOk`). An answer that does not fit is none the
device gives, and there is no run with it (`Stop.noAnswer`). -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%t", reg b32 "%m", reg u32 "%l", reg u32 "%i", reg pred "%lo", reg pred "%go"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "mov" ["b32"] [r "%m", n 0xdead],
   ins "mov" ["u32"] [r "%l", r "%laneid"], ins "setp" ["lt", "u32"] [r "%lo", r "%l", n 16]]

def layout : Layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] }

def world (body : List Stmt) (threads : Nat) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m =>
      (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
        { shared := [[]], frames := [List.replicate threads []] }).map (m, ·)

def am (g : Option Guard := none) : Stmt := ins "activemask" ["b32"] [r "%m"] g

/-- The run of a kernel under a schedule, with the answers of the oracle: why it stopped,
or `%m` of the threads `ts` (nothing for a thread that has exited). -/
def run (body : List Stmt) (threads : Nat) (schedule : List Nat) (oracle : List Nat)
    (ts : List Nat) : Option (Stop ⊕ List (Option Nat)) :=
  (world body threads).map fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, oracle⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr (ts.map fun t => (s.machine.thread? ⟨0, t⟩).bind fun th =>
        (th.readReg ⟨1, ⟨b32, 1⟩⟩).map BitVec.toNat)

/-- Each thread of a list takes `k` steps, one thread after the other. -/
def each (k : Nat) (ts : List Nat) : List Nat := ts.flatMap (List.replicate k)

-- `all`: one warp, and every thread gets the mask of all.
example : run [am] 32 (each 5 (List.range 32)) (List.replicate 32 0xffffffff) [0, 15, 31]
    = some (.inr [some 0xffffffff, some 0xffffffff, some 0xffffffff]) := by decide +kernel
-- `part of a warp`: twenty threads.
example : run [am] 20 (each 5 (List.range 20)) (List.replicate 20 0xfffff) [0, 19]
    = some (.inr [some 0xfffff, some 0xfffff]) := by decide +kernel
-- A mask with the bit of a lane that has no thread is none the device gives.
example : run [am] 20 (each 5 [0]) [0xffffffff] [0] = some (.inl .noAnswer) := by decide +kernel
-- Nor is one without the bit of the thread itself: thread 1 is not in the mask 1.
example : run [am] 32 (each 5 [1]) [1] [1] = some (.inl .noAnswer) := by decide +kernel
-- `two warps`, `a warp and a part`: the mask is of the warp of the thread. Thread 32 is
-- lane 0 of the second warp, which has eight threads in a CTA of forty.
example : run [am] 40 (each 5 [0, 32, 39]) [0xffffffff, 0xff, 0xff] [0, 32, 39]
    = some (.inr [some 0xffffffff, some 0xff, some 0xff]) := by decide +kernel
example : run [am] 40 (each 5 [32]) [0xffffffff] [32] = some (.inl .noAnswer) := by
  decide +kernel
-- `two warps`: 64 threads, each gets the mask of its own warp, all of it.
example : run [am] 64 (each 5 [0, 32, 63]) (List.replicate 3 0xffffffff) [0, 32, 63]
    = some (.inr (List.replicate 3 (some 0xffffffff))) := by decide +kernel

-- `exited`: the lanes 16 to 31 exit first, and the others get the mask of the lanes 0 to
-- 15. The mask of all is no answer then.
def exited : List Stmt := [ins "exit" [] [] (gd "%lo" true), am]

example : run exited 32 (each 5 (List.range' 16 16) ++ each 6 (List.range 16))
      (List.replicate 16 0xffff) [0, 15, 16]
    = some (.inr [some 0xffff, some 0xffff, none]) := by decide +kernel
example : run exited 32 (each 5 (List.range' 16 16) ++ each 6 [0]) [0xffffffff] [0]
    = some (.inl .noAnswer) := by decide +kernel
-- Under a schedule in which thread 0 comes to the instruction before the others have
-- exited, the mask of all is an answer: the model does not know that they are about to.
example : run exited 32 (each 6 [0]) [0xffffffff] [0] = some (.inr [some 0xffffffff]) := by
  decide +kernel
-- `exited, 48 threads`: the lanes 16 to 31 of the first warp exit first; thread 0 and the
-- threads of the second warp (lanes 0 to 15, none of which exits) got `0xffff` on the device.
example : run exited 48 (each 5 (List.range' 16 16) ++ each 6 [0, 32, 47])
      [0xffff, 0xffff, 0xffff] [0, 32, 47, 16]
    = some (.inr [some 0xffff, some 0xffff, some 0xffff, none]) := by decide +kernel
example : run exited 48 (each 6 [32]) [0x1ffff] [32] = some (.inl .noAnswer) := by
  decide +kernel

-- `guard`: the lanes 0 to 15 execute the instruction and get the mask of those lanes; the
-- others do not execute it.
example : run [am (gd "%lo")] 32 (each 5 (List.range 32)) (List.replicate 16 0xffff)
      [0, 15, 16, 31]
    = some (.inr [some 0xffff, some 0xffff, some 0xdead, some 0xdead]) := by decide +kernel

/-- The lanes 0 to 15 go to one `activemask`, the others to another. -/
def twoWays : List Stmt :=
  [ins "bra" [] [r "a"] (gd "%lo"), am, ins "bra" [] [r "out"], L "a", am, L "out"]

-- `two ways`: each half gets the mask of its half.
example : run twoWays 32 (each 6 (List.range 16) ++ each 6 (List.range' 16 16))
      (List.replicate 16 0xffff ++ List.replicate 16 0xffff0000) [0, 15, 16, 31]
    = some (.inr [some 0xffff, some 0xffff, some 0xffff0000, some 0xffff0000]) := by
  decide +kernel

/-- The lanes 0 to 15 go round a loop three times first; all come to one `activemask`. -/
def later : List Stmt :=
  [ins "mov" ["u32"] [r "%i", n 0], ins "bra" [] [r "b"] (gd "%lo" true), L "loop",
   ins "add" ["u32"] [r "%i", r "%i", n 1], ins "setp" ["lt", "u32"] [r "%go", r "%i", n 3],
   ins "bra" [] [r "loop"] (gd "%go"), L "b", am]

-- `one way, later`: on the device every thread gets the mask of all: the warp comes
-- together at the instruction.
example : run later 32 (each 7 (List.range' 16 16) ++ each 16 (List.range 16))
      (List.replicate 32 0xffffffff) [0, 15, 16, 31]
    = some (.inr (List.replicate 4 (some 0xffffffff))) := by decide +kernel

-- The same kernels in a CTA of 48 threads, a full warp and one of the lanes 0 to 15: the
-- second warp has no thread in the lanes 16 to 31. Thread 32 got `0xffff` on the device in
-- each; a mask with a bit of a lane that has no thread is none the device gives.
example : run twoWays 48 (each 6 [0, 32]) [0xffff, 0xffff] [0, 32]
    = some (.inr [some 0xffff, some 0xffff]) := by decide +kernel
example : run later 48 (each 16 [32]) [0xffff] [32] = some (.inr [some 0xffff]) := by
  decide +kernel
example : run later 48 (each 16 [32]) [0x1ffff] [32] = some (.inl .noAnswer) := by
  decide +kernel
example : run [am (gd "%lo")] 48 (each 5 [32, 47]) [0xffff, 0xffff] [32, 47]
    = some (.inr [some 0xffff, some 0xffff]) := by decide +kernel

-- What the model does not say. The mask of the thread alone is an answer wherever the
-- thread executes the instruction: that the others are active with it is the device's
-- to say. And under the guard, the mask of all is an answer too: a thread whose guard
-- fails is "predicated-off" and contributes 0 on the device, which the model does not
-- see of the other threads.
example : run [am] 32 (each 5 [3]) [8] [3] = some (.inr [some 8]) := by decide +kernel
example : run [am (gd "%lo")] 32 (each 5 [0]) [0xffffffff] [0]
    = some (.inr [some 0xffffffff]) := by decide +kernel

end PTX.Tests.Instructions.Activemask
