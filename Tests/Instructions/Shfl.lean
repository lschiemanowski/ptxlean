module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `shfl.sync`, and for steps of a group

What the decoder of `PTXLean/Instructions/Shfl.lean` says, with one example for each probe
on `shfl` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); the source lane of every lane,
with what an RTX 5090 gave; and kernels on a warp, and on two threads, in which the
threads the mask names take a step together (`Step.step`), with the results of that
device (`scripts/probes/shfl.py`).
-/

namespace PTX.Tests.Instructions.Shfl

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- shfl-up
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-pair
example : verdict (ins "shfl" ["sync", "down", "b32"] [.alt (.ident "%br") (.ident "%p"), r "%br", r "%r", r "%r2", r "%br"])
    = .accepted := by decide +kernel
-- shfl-registers
example : verdict (ins "shfl" ["sync", "bfly", "b32"] [r "%r", r "%s", n 1, n 0x1f, r "%r2"])
    = .accepted := by decide +kernel
-- shfl-float-registers
example : verdict (ins "shfl" ["sync", "idx", "b32"] [r "%f", r "%f", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- shfl-constant-source
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", n 7, n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-wide-source
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%bd", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-wide-destination
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%bd", r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-narrow-source
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%h", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-wide-b
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", r "%bd", n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-narrow-b
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", r "%h", n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-float-c
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, r "%f", n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-float-mask
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0, r "%f"])
    = .invalid := by decide +kernel
-- shfl-wide-mask
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0, r "%bd"])
    = .invalid := by decide +kernel
-- shfl-pred-mask
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0, r "%p"])
    = .invalid := by decide +kernel
-- shfl-bucket
example : verdict (ins "shfl" ["sync", "up", "b32"] [.atom .bucket, r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-bucket-pair
example : verdict (ins "shfl" ["sync", "up", "b32"] [.alt .bucket (.ident "%p"), r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-pair-bucket
example : verdict (ins "shfl" ["sync", "up", "b32"] [.alt (.ident "%br") .bucket, r "%br", n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-pair-not-pred
example : verdict (ins "shfl" ["sync", "up", "b32"] [.alt (.ident "%br") (.ident "%r"), r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-component-source
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", sel "%vb" 1, n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-component-destination: PART: a write to a component was not compared with the device for
--   this instruction
example : verdict (ins "shfl" ["sync", "up", "b32"] [sel "%vb" 0, r "%br", n 1, n 0, n 0xffffffff])
    = .undefined := by decide +kernel
-- shfl-packed-register
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%hx", n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-four-operands
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0])
    = .invalid := by decide +kernel
-- shfl-type
example : verdict (ins "shfl" ["sync", "up", "u32"] [r "%r", r "%r", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-type-wide
example : verdict (ins "shfl" ["sync", "up", "b64"] [r "%bd", r "%bd", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-no-mode
example : verdict (ins "shfl" ["sync", "b32"] [r "%br", r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-two-modes
example : verdict (ins "shfl" ["sync", "up", "down", "b32"] [r "%br", r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-modifier-order: modifiers come in any order
example : verdict (ins "shfl" ["up", "sync", "b32"] [r "%br", r "%br", n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-mode-last
example : verdict (ins "shfl" ["sync", "b32", "up"] [r "%br", r "%br", n 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-no-sync: GATED: the deprecated `shfl`, with four operands, is decoded; it is PTX
--   below `sm_70` only, from PTX 6.4 (`Instructions/Features.lean`). This ptxas rejects it for
--   its targets: "without '.sync' is not supported on .target sm_70 and higher from PTX ISA
--   version 6.4"
example : verdict (ins "shfl" ["up", "b32"] [r "%br", r "%br", n 1, n 0])
    = .accepted := by decide +kernel
-- With PTX 6.3, the one version at hand that has the form, `ptxas` takes the mode and the
-- type in either order, and a component of a vector register as destination.
example : (verdict (ins "shfl" ["b32", "up"] [r "%br", r "%br", n 1, n 0]),
    verdict (ins "shfl" ["up", "b32"] [sel "%vb" 0, r "%br", n 1, n 0]),
    verdict (ins "shfl" ["up", "b32", "b32"] [r "%br", r "%br", n 1, n 0]),
    verdict (ins "shfl" ["up", "down", "b32"] [r "%br", r "%br", n 1, n 0]))
    = (.accepted, .accepted, .invalid, .invalid) := by decide +kernel
-- shfl-no-sync-mask
example : verdict (ins "shfl" ["up", "b32"] [r "%br", r "%br", n 1, n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-guard
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0, n 0xffffffff] (gd "%p"))
    = .accepted := by decide +kernel
-- shfl-special-mask
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", n 1, n 0, r "%laneid"])
    = .invalid := by decide +kernel
-- shfl-special-b
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", r "%laneid", n 0, n 0xffffffff])
    = .invalid := by decide +kernel
-- shfl-negative
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", neg 1, n 0, n 0xffffffff])
    = .accepted := by decide +kernel
-- shfl-decimal
example : verdict (ins "shfl" ["sync", "up", "b32"] [r "%br", r "%br", dec 1.0, n 0, n 0xffffffff])
    = .invalid := by decide +kernel

/-! ### The source lane

For eight settings of the mode, `b` and `c`: the source lane of each of the 32 lanes, and
whether it was in range. The values are those of the device, where every thread had
`a = 0x100 + lane` and stored what it got and its predicate (`scripts/probes/shfl.py`,
`modes`). -/

open PTX.Instructions.Shfl in
/-- The settings of the probe. -/
def settings : List (Mode × Nat × Nat) :=
  [(.up, 1, 0), (.down, 1, 0x1f), (.bfly, 1, 0x1f), (.idx, 5, 0x1f), (.down, 1, 0x1c03),
   (.up, 3, 0x1c00), (.idx, 37, 0x1807), (.down, 33, 0x1f)]

open PTX.Instructions.Shfl in
/-- For each setting: the source lane of every lane, then whether it was in range. -/
def table : List (List Nat) :=
  settings.flatMap fun (mode, b, c) =>
    [(List.range 32).map fun lane => (source mode lane b c).1,
     (List.range 32).map fun lane => (source mode lane b c).2.toNat]

example : table =
  [
   [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 31],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
   [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 2, 3, 3, 5, 6, 7, 7, 9, 10, 11, 11, 13, 14, 15, 15, 17, 18, 19, 19, 21, 22, 23, 23, 25, 26, 27, 27, 29, 30, 31, 31],
   [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0],
   [0, 1, 2, 0, 4, 5, 6, 4, 8, 9, 10, 8, 12, 13, 14, 12, 16, 17, 18, 16, 20, 21, 22, 20, 24, 25, 26, 24, 28, 29, 30, 28],
   [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
   [5, 5, 5, 5, 5, 5, 5, 5, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 21, 21, 21, 21, 21, 21, 29, 29, 29, 29, 29, 29, 29, 29],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 31],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
  ] := by decide +kernel

/-! ### Kernels

The registers are `%t`, `%a`, `%d`, `%b` and `%x` (`.u32`) and `%p`, `%q` and `%even`
(`.pred`). Every thread begins with three instructions:

```
0  mov.u32 %t, %tid.x
1  add.u32 %a, %t, 0x100
2  setp.eq.u32 %even, %t, 0        // lane 0
```

A schedule is given as the threads that step, by their number. -/

def launch (threads : Nat) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def regs : List Stmt :=
  [reg u32 "%t", reg u32 "%a", reg u32 "%d", reg u32 "%b", reg u32 "%x", reg pred "%p",
   reg pred "%q", reg pred "%even"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "add" ["u32"] [r "%a", r "%t", n 0x100],
   ins "setp" ["eq", "u32"] [r "%even", r "%t", n 0]]

abbrev IForm := PTX.Instructions.Form

/-- The linked kernel and the state after a schedule, with these answers of the oracle. -/
def after (threads : Nat) (body : List Stmt) (ids : List Nat) (answers : List Nat := []) :
    Option (LModule IForm × Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m (launch threads)
      { shared := [[]], frames := [List.replicate threads []] }).map (m, ·)).map fun (m, M) =>
    (m, Run.exec PTX.Instructions.semantics m (ids.map fun t => ⟨0, t⟩) ⟨M, answers⟩)

/-- Every thread has taken its first `k` steps. -/
def each (threads k : Nat) : List Nat := (List.range threads).flatMap (List.replicate k)

/-- Register `k` (`.u32`) of every thread. -/
def column (k threads : Nat) (s : Exec) : List (Option Nat) :=
  (List.range threads).map fun t =>
    (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

/-- The predicate register `k` of thread `t`. -/
def predOf (k t : Nat) (s : Exec) : Option Nat :=
  (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨k, ⟨pred, 1⟩⟩).map BitVec.toNat

/-- Something about the state after a schedule; nothing if it stopped. -/
def see {β : Type} (threads : Nat) (body : List Stmt) (ids : List Nat) (g : Exec → β)
    (answers : List Nat := []) : Option β :=
  (after threads body ids answers).bind fun (_, r) => r.toOption.map g

/-- Why the run stopped, if it did. -/
def stop (threads : Nat) (body : List Stmt) (ids : List Nat) (answers : List Nat := []) :
    Option Stop :=
  (after threads body ids answers).bind fun (_, r) =>
    match r with
    | .error e => some e
    | .ok _    => none

/-- Whether thread `t` can step, and whom its step advances, after a schedule. -/
def can (threads : Nat) (body : List Stmt) (ids : List Nat) (t : Nat) : Option (Bool × List Nat) :=
  (after threads body ids).bind fun (m, r) =>
    r.toOption.map fun s =>
      (Step.ready PTX.Instructions.semantics m ⟨0, t⟩ s,
       (Step.movers PTX.Instructions.semantics m ⟨0, t⟩ s).map (·.thread))

def shfl (mode : String) (dst : Operand) (a : String) (b c mask : Nat) (g : Option Guard := none) :
    Stmt :=
  ins "shfl" ["sync", mode, "b32"] [dst, r a, n b, n c, n mask] g

/-! #### A whole warp -/

/-- `shfl.sync.bfly.b32 %d, %a, 1, 31, 0xffffffff`: every lane gets the `a` of its
neighbour. -/
def swap : List Stmt := [shfl "bfly" (r "%d") "%a" 1 31 0xffffffff]

-- One step, named by thread 0, advances all 32 threads. Each has the `a` of its
-- neighbour, as on the device (`modes`, the third setting; `two-sites`).
example : see 32 swap (each 32 3 ++ [0]) (column 2 32)
    = some ((List.range 32).map fun i => some (0x100 + (i ^^^ 1))) := by decide +kernel
example : can 32 swap (each 32 3) 0 = some (true, List.range 32) := by decide +kernel
-- Whichever of them the schedule names, the state afterwards is the same.
example : (see 32 swap (each 32 3 ++ [0]) id == see 32 swap (each 32 3 ++ [31]) id
    && see 32 swap (each 32 3 ++ [0]) id == see 32 swap (each 32 3 ++ [17]) id) = true := by
  decide +kernel
-- While one of them has not arrived, none can step, and none is advanced. Thread 31 is
-- one instruction behind here.
example : (can 32 swap (each 31 3 ++ [31, 31]) 0, can 32 swap (each 31 3 ++ [31, 31]) 30)
    = (some (false, [0]), some (false, [30])) := by decide +kernel
-- The thread that is behind can step, alone.
example : can 32 swap (each 31 3 ++ [31, 31]) 31 = some (true, [31]) := by decide +kernel
-- As executed, a step of a thread that waits stops; it is not a behaviour of the launch
-- (`Run.behaves_cons`: a thread of a behaviour can step when its turn comes).
example : stop 32 swap (each 31 3 ++ [31, 31, 0])
    = some (.failed (.unsupported "a thread that waits for the others its instruction names")) := by
  decide +kernel

/-- The destination is the source, twice in a row: an exchange, and then a shift up by one.
Every `a` is read before any is written. -/
def alias : List Stmt :=
  [shfl "bfly" (r "%a") "%a" 1 31 0xffffffff, shfl "up" (r "%a") "%a" 1 0 0xffffffff]

-- As on the device (`alias`): `101 101 100 103 102 105 104 ...`.
example : see 32 alias (each 32 3 ++ [5, 9]) (column 1 32)
    = some ((List.range 32).map fun i => some (0x100 + (if i = 0 then 1 else (i - 1) ^^^ 1))) := by
  decide +kernel

/-! #### Two threads -/

/-- Two `shfl.sync` in two branches: lane 0 executes the first, lane 1 the second.

```
3  @!%even bra odd
4  shfl.sync.bfly.b32 %d, %a, 1, 31, 3
5  bra done
odd:
6  shfl.sync.bfly.b32 %d, %a, 1, 31, 3
done:
``` -/
def twoSites : List Stmt :=
  [ins "bra" [] [r "odd"] (gd "%even" true), shfl "bfly" (r "%d") "%a" 1 31 3,
   ins "bra" [] [r "done"], L "odd", shfl "bfly" (r "%d") "%a" 1 31 3, L "done"]

-- They meet, and exchange: threads meet by the mode and the mask, not by the position of
-- the instruction. As on the device (`two-sites`).
example : see 2 twoSites (each 2 4 ++ [0]) (column 2 2) = some [some 0x101, some 0x100] := by
  decide +kernel
example : can 2 twoSites (each 2 4) 1 = some (true, [0, 1]) := by decide +kernel

/-- Two instructions in a row, the first under a guard that holds for lane 0 only, the
second under one that holds for lane 1 only.

```
3  add.u32 %b, %t, 0x200
4  @%even  shfl.sync.bfly.b32 %d, %a, 1, 31, 3
5  @!%even shfl.sync.bfly.b32 %d, %b, 1, 31, 3
``` -/
def twoGuards : List Stmt :=
  [ins "add" ["u32"] [r "%b", r "%t", n 0x200], shfl "bfly" (r "%d") "%a" 1 31 3 (gd "%even"),
   shfl "bfly" (r "%d") "%b" 1 31 3 (gd "%even" true)]

-- Both are at the first instruction. Lane 1, whose guard fails, has not executed it: lane
-- 0 waits. Lane 1 can step alone, and skips.
example : (can 2 twoGuards (each 2 4) 0, can 2 twoGuards (each 2 4) 1)
    = (some (false, [0]), some (true, [1])) := by decide +kernel
-- Then lane 1 is at the second instruction, with a guard that holds, and they meet: lane 0
-- gets the `b` of lane 1, and lane 1 the `a` of lane 0. As on the device (`two-guards`):
-- 201 and 100.
example : see 2 twoGuards (each 2 4 ++ [1, 0]) (column 2 2) = some [some 0x201, some 0x100] := by
  decide +kernel
-- Named by lane 1, it is the same step.
example : (see 2 twoGuards (each 2 4 ++ [1, 0]) id == see 2 twoGuards (each 2 4 ++ [1, 1]) id)
    = true := by decide +kernel
-- Lane 0 then skips the second instruction, alone, and nothing changes but its position.
example : see 2 twoGuards (each 2 4 ++ [1, 0, 0]) (column 2 2) = some [some 0x201, some 0x100] := by
  decide +kernel

/-- Lane 0 shuffles with both lanes named; lane 1 skips the instruction and returns.

```
3  @%even shfl.sync.bfly.b32 %d|%q, %a, 1, 31, 3
4  ret
``` -/
def leaves : List Stmt := [shfl "bfly" (.alt (.ident "%d") (.ident "%q")) "%a" 1 31 3 (gd "%even")]

-- Lane 1 has skipped it and has not exited: lane 0 waits (on the device: `guard-wait`).
example : can 2 leaves (each 2 3 ++ [1]) 0 = some (false, [0]) := by decide +kernel
-- Lane 1 has exited: lane 0 steps alone. Its source lane is in range and brings nothing,
-- so it gets bits the oracle chooses, and the predicate is true. (The device gives 0.)
example : can 2 leaves (each 2 3 ++ [1, 1]) 0 = some (true, [0]) := by decide +kernel
example : see 2 leaves (each 2 3 ++ [1, 1, 0]) (fun s => (column 2 2 s, predOf 6 0 s, s.oracle))
    [0xabc, 7] = some ([some 0xabc, none], some 1, [7]) := by decide +kernel
-- Without an answer there is no step.
example : stop 2 leaves (each 2 3 ++ [1, 1, 0]) = some .noAnswer := by decide +kernel

/-- Lane 0 names itself only.

```
3  shfl.sync.bfly.b32 %d|%q, %a, 1, 31, 1
4  shfl.sync.up.b32   %x|%p, %a, 1, 0, 1
``` -/
def alone : List Stmt :=
  [shfl "bfly" (.alt (.ident "%d") (.ident "%q")) "%a" 1 31 1,
   shfl "up" (.alt (.ident "%x") (.ident "%p")) "%a" 1 0 1]

-- Lane 1 is in range and not named: bits of the oracle, and the predicate is true (on the
-- device, `not-in-mask`: 0, and true).
example : see 2 alone (each 2 3 ++ [0]) (fun s => (column 2 2 s, predOf 6 0 s, s.oracle)) [0x55, 7]
    = some ([some 0x55, none], some 1, [7]) := by decide +kernel
-- `.up` by one from lane 0 is out of range: its own `a`, the predicate false, and the
-- oracle is not asked.
example : see 2 alone (each 2 3 ++ [0, 0]) (fun s => (column 4 2 s, predOf 5 0 s, s.oracle)) [0x55, 7]
    = some ([some 0x100, none], some 0, [7]) := by decide +kernel
-- Lane 1 executes the same instruction, with a mask that does not name it: undefined.
example : stop 2 alone (each 2 3 ++ [1])
    = some (.failed (.undefined (.violated
        "a thread that is not among the lanes its collective instruction names"))) := by
  decide +kernel

/-- Two threads that name each other with different modes.

```
3  @%even  shfl.sync.up.b32   %d, %a, 1, 0, 3
4  @!%even shfl.sync.down.b32 %d, %a, 1, 31, 3
``` -/
def apart : List Stmt :=
  [shfl "up" (r "%d") "%a" 1 0 3 (gd "%even"), shfl "down" (r "%d") "%a" 1 31 3 (gd "%even" true)]

-- They never meet: each waits for the other, and no step is left.
example : (can 2 apart (each 2 3 ++ [1]) 0, can 2 apart (each 2 3 ++ [1]) 1)
    = (some (false, [0]), some (false, [1])) := by decide +kernel

/-- As `apart`, but the second instruction reads `%x`, which was never written.

```
3  @%even  shfl.sync.up.b32   %d, %a, 1, 0, 3
4  @!%even shfl.sync.down.b32 %d, %x, 1, 31, 3
``` -/
def apartUnwritten : List Stmt :=
  [shfl "up" (r "%d") "%a" 1 0 3 (gd "%even"), shfl "down" (r "%d") "%x" 1 31 3 (gd "%even" true)]

-- Lane 0 still waits. Whether two threads meet is decided from their terms, before the
-- data of either is read: that lane 1 cannot read its `%x` is not lane 0's failure, and a
-- step of lane 0 does not report it. (Found in a review: it did.)
example : can 2 apartUnwritten (each 2 3 ++ [1]) 0 = some (false, [0]) := by decide +kernel
example : stop 2 apartUnwritten (each 2 3 ++ [1, 0])
    = some (.failed (.unsupported "a thread that waits for the others its instruction names")) := by
  decide +kernel

/-- Two threads that do meet, and whose source was never written. -/
def unwritten : List Stmt := [shfl "bfly" (r "%d") "%x" 1 31 3]

-- Here the threads meet, and the offer of a thread that takes part cannot be read: the
-- step of the group is undefined, whichever of them names it.
example : (stop 2 unwritten (each 2 3 ++ [0]), stop 2 unwritten (each 2 3 ++ [1]))
    = (some (.failed (.undefined (.unwritten ⟨4, ⟨u32, 1⟩⟩))),
       some (.failed (.undefined (.unwritten ⟨4, ⟨u32, 1⟩⟩)))) := by decide +kernel

/-- Three threads, all named. Only lane 0 writes `%x`, the source.

```
3  @%even mov.u32 %x, 7
4  shfl.sync.bfly.b32 %d, %x, 1, 31, 7
``` -/
def groupOfThree : List Stmt :=
  [ins "mov" ["u32"] [r "%x", n 7] (gd "%even"), shfl "bfly" (r "%d") "%x" 1 31 7]

-- Lanes 0 and 1 are at the instruction, and lane 2 is not yet. Lane 0 waits: that all have
-- arrived is settled before the offer of any is read, so the `%x` of lane 1, which was
-- never written, is not looked at. (Found in a review: lane 0 could step, and failed on it.)
example : can 3 groupOfThree (each 2 4) 0 = some (false, [0]) := by decide +kernel
example : stop 3 groupOfThree (each 2 4 ++ [0])
    = some (.failed (.unsupported "a thread that waits for the others its instruction names")) := by
  decide +kernel
-- When lane 2 has arrived, they meet, and then the offer of lane 1 cannot be read.
example : stop 3 groupOfThree (each 3 4 ++ [0])
    = some (.failed (.undefined (.unwritten ⟨4, ⟨u32, 1⟩⟩))) := by decide +kernel

/-- Both lanes take lane 2, which has no thread: each gets bits of the oracle. -/
def bothAsk : List Stmt := [shfl "idx" (r "%d") "%a" 2 31 3]

-- The answers are used in the order of the lanes, whichever thread names the step.
example : see 2 bothAsk (each 2 3 ++ [0]) (fun s => (column 2 2 s, s.oracle)) [42, 43, 99]
    = some ([some 42, some 43], [99]) := by decide +kernel
example : see 2 bothAsk (each 2 3 ++ [1]) (fun s => (column 2 2 s, s.oracle)) [42, 43, 99]
    = some ([some 42, some 43], [99]) := by decide +kernel

/-! ### The oracle is asked by an accept only

The terms and the offer of a thread are read without being executed, so they cannot ask
the oracle: an answer there would be used up by nobody and held to nothing. An
instruction set whose offer asks has no step. (Found in a review: such an offer was
answered, and `Run.Behaves` did not hold the answer to what was asked.) -/

/-- An instruction set in which every form is collective and its offer asks the oracle
for a bit that is 1. -/
def asking : Semantics IForm :=
  { exec := fun _ => .pure .next,
    collective := fun _ => some {
      meets := .pure ⟨[], 1⟩,
      offer := (Sem.choose (.bits 1) fun v => v.toNat = 1).bind fun v => .pure [v.toNat],
      accept := fun _ _ _ => .pure .next } }

example : ((after 1 swap []).bind fun (m, r) => r.toOption.bind fun s =>
      match Step.step asking m ⟨0, 0⟩ { s with oracle := [0] } with
      | .error e => some e
      | .ok _    => none)
    = some (.failed (.unsupported
        "a collective instruction that asks the oracle before its threads have met")) := by
  decide +kernel

/-! ### A thread that waits takes no step -/

/-- The kernel `twoGuards` with both threads at the first instruction: lane 0 waits. -/
def waiting : LModule IForm × Exec :=
  ((after 2 twoGuards (each 2 4)).bind fun (m, r) => r.toOption.map (m, ·)).get (by decide +kernel)

/-- It has no outcome as a step, and so no failure (`Step.Takes` says that the thread can
step). As executed the step stops, which is not a behaviour. (Found in a review: the step
relation had the stop as a failure.) -/
theorem waiting_takes_nothing (out : Except Failure Exec) :
    ¬ Step.Takes PTX.Instructions.semantics waiting.1 ⟨0, 0⟩ waiting.2 out :=
  Step.not_takes_of_not_ready (by decide +kernel) out

/-- So no schedule that names it there is a behaviour. -/
theorem waiting_no_behaviour (out : Except Failure Exec) :
    ¬ Run.Behaves PTX.Instructions.semantics waiting.1 [⟨0, 0⟩] waiting.2 out := fun h =>
  waiting_takes_nothing out (Run.behaves_singleton.mp h).2

/-! ### A module with a collective instruction, and one without -/

-- `Step.plain` says whether a module has none: its steps are then steps of one thread.
example : ((after 2 swap []).map fun (m, _) => Step.plain PTX.Instructions.semantics m,
    (after 2 [] []).map fun (m, _) => Step.plain PTX.Instructions.semantics m)
    = (some false, some true) := by decide +kernel

end PTX.Tests.Instructions.Shfl
