module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `bar.sync` and `barrier.sync`

What the decoder of `PTXLean/Instructions/Bar.lean` says, with one example for each probe
on `bar` and `barrier` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and kernels of one CTA under
schedules, with what an RTX 5090 does for kernels of their kind (`scripts/probes/bar.py`).
-/

namespace PTX.Tests.Instructions.Bar

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- bar-sync
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- bar-sync-count
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .accepted := by decide +kernel
-- bar-sync-register
example : verdict (ins "bar" ["sync"] [.atom (.ident "%r")])
    = .accepted := by decide +kernel
-- bar-sync-registers
example : verdict (ins "bar" ["sync"] [.atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- bar-sync-constant-register
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 3)), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- bar-cta-sync
example : verdict (ins "bar" ["cta", "sync"] [.atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- bar-sync-cta
example : verdict (ins "bar" ["sync", "cta"] [.atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- barrier-sync
example : verdict (ins "barrier" ["sync"] [.atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- barrier-sync-aligned
example : verdict (ins "barrier" ["sync", "aligned"] [.atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- barrier-cta-sync-aligned
example : verdict (ins "barrier" ["cta", "sync", "aligned"] [.atom (.imm (.int 0)), .atom (.imm (.int 64))])
    = .accepted := by decide +kernel
-- barrier-aligned-sync: STRICTER: the syntax of the spec has `.sync{.aligned}`, in this order (9.7.15.1)
example : verdict (ins "barrier" ["aligned", "sync"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- barrier-sync-register
example : verdict (ins "barrier" ["sync"] [.atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- bar-sync-aligned
example : verdict (ins "bar" ["sync", "aligned"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-sync-16
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- bar-sync-15
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 15))])
    = .accepted := by decide +kernel
-- bar-sync-count-33
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 0)), .atom (.imm (.int 33))])
    = .invalid := by decide +kernel
-- bar-sync-count-0
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 0)), .atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- bar-sync-three
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 0)), .atom (.imm (.int 32)), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- bar-sync-none
example : verdict (ins "bar" ["sync"] [])
    = .invalid := by decide +kernel
-- bar-none
example : verdict (ins "bar" [] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- barrier-none
example : verdict (ins "barrier" [] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-sync-u64-register
example : verdict (ins "bar" ["sync"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- bar-sync-s32-register
example : verdict (ins "bar" ["sync"] [.atom (.ident "%s")])
    = .accepted := by decide +kernel
-- bar-sync-b32-register
example : verdict (ins "bar" ["sync"] [.atom (.ident "%br")])
    = .accepted := by decide +kernel
-- bar-sync-float-register
example : verdict (ins "bar" ["sync"] [.atom (.ident "%f")])
    = .invalid := by decide +kernel
-- bar-sync-u16-register
example : verdict (ins "bar" ["sync"] [.atom (.ident "%h")])
    = .invalid := by decide +kernel
-- bar-sync-pred
example : verdict (ins "bar" ["sync"] [.atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-sync-negative
example : verdict (ins "bar" ["sync"] [.atom (.imm (.un .neg (.int 1)))])
    = .invalid := by decide +kernel
-- bar-sync-float-constant
example : verdict (ins "bar" ["sync"] [.atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- bar-sync-component
example : verdict (ins "bar" ["sync"] [.atom (.ident "%v" (some 0))])
    = .accepted := by decide +kernel
-- bar-sync-special
example : verdict (ins "bar" ["sync"] [.atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- bar-sync-bucket
example : verdict (ins "bar" ["sync"] [.atom (.bucket)])
    = .invalid := by decide +kernel
-- bar-sync-guard: PART: an aligned barrier under a guard is not defined yet
example : verdict (ins "bar" ["sync"] [.atom (.imm (.int 0))] (gd "%p"))
    = .undefined := by decide +kernel
-- barrier-sync-guard
example : verdict (ins "barrier" ["sync"] [.atom (.imm (.int 0))] (gd "%p"))
    = .accepted := by decide +kernel
-- barrier-sync-aligned-guard: PART: an aligned barrier under a guard is not defined yet
example : verdict (ins "barrier" ["sync", "aligned"] [.atom (.imm (.int 0))] (gd "%p"))
    = .undefined := by decide +kernel
-- bar-sync-twice: STRICTER: the syntax of the spec has `.sync` once
example : verdict (ins "bar" ["sync", "sync"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-sync-type
example : verdict (ins "bar" ["sync", "u32"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-cta-twice
example : verdict (ins "bar" ["cta", "cta", "sync"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-arrive
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .accepted := by decide +kernel
-- bar-arrive-no-count
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-arrive-zero
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-arrive-31
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 31))])
    = .invalid := by decide +kernel
-- bar-arrive-registers
example : verdict (ins "bar" ["arrive"] [.atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- bar-arrive-16
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 16)), .atom (.imm (.int 32))])
    = .invalid := by decide +kernel
-- bar-cta-arrive
example : verdict (ins "bar" ["cta", "arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .accepted := by decide +kernel
-- barrier-arrive
example : verdict (ins "barrier" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .accepted := by decide +kernel
-- barrier-arrive-aligned
example : verdict (ins "barrier" ["arrive", "aligned"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .accepted := by decide +kernel
-- barrier-cta-arrive-aligned
example : verdict (ins "barrier" ["cta", "arrive", "aligned"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .accepted := by decide +kernel
-- bar-arrive-aligned
example : verdict (ins "bar" ["arrive", "aligned"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .invalid := by decide +kernel
-- bar-arrive-guard: PART: an aligned barrier under a guard
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))] (gd "%p"))
    = .undefined := by decide +kernel
-- barrier-arrive-guard
example : verdict (ins "barrier" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))] (gd "%p"))
    = .accepted := by decide +kernel
-- bar-arrive-three
example : verdict (ins "bar" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32)), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- bar-red-popc
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-not
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.not "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-count
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.imm (.int 32)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-registers
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r2"), .atom (.ident "%r2"), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-u64-register
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%d"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-s32-register
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%s"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-b32-register
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%br"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-u16-register
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%h"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-f32-register
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%f"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-component: PART: a component of a vector register as destination
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%v" (some 0)), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .undefined := by decide +kernel
-- bar-red-popc-bucket
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.bucket), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-u32-source
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- bar-red-popc-constant-source
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- bar-red-popc-no-source
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- bar-red-popc-16
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 16)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-31
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.imm (.int 31)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-zero
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-pred
example : verdict (ins "bar" ["red", "popc", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-s32
example : verdict (ins "bar" ["red", "popc", "s32"] [.atom (.ident "%s"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-popc-no-type
example : verdict (ins "bar" ["red", "popc"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-type-first: STRICTER: the syntax of the spec has `.red.popc.u32`, in this order
example : verdict (ins "bar" ["red", "u32", "popc"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-cta-red-popc
example : verdict (ins "bar" ["cta", "red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-cta-popc
example : verdict (ins "bar" ["red", "cta", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-and
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-or
example : verdict (ins "bar" ["red", "or", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-and-not
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.not "%p")])
    = .accepted := by decide +kernel
-- bar-red-and-count
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.imm (.int 32)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-and-same
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.ident "%p"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-and-u32-register
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-and-bucket
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.bucket), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-and-u32
example : verdict (ins "bar" ["red", "and", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-xor
example : verdict (ins "bar" ["red", "xor", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-and-no-type
example : verdict (ins "bar" ["red", "and"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-no-op
example : verdict (ins "bar" ["red", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-and-five
example : verdict (ins "bar" ["red", "and", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p"), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- barrier-red-popc
example : verdict (ins "barrier" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- barrier-red-popc-aligned
example : verdict (ins "barrier" ["red", "popc", "aligned", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- barrier-red-aligned-popc: STRICTER: the syntax of the spec has `.red.popc{.aligned}.u32`, in this order
example : verdict (ins "barrier" ["red", "aligned", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- barrier-red-popc-u32-aligned: STRICTER: the syntax of the spec has `.red.popc{.aligned}.u32`, in this order
example : verdict (ins "barrier" ["red", "popc", "u32", "aligned"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- barrier-cta-red-popc-aligned
example : verdict (ins "barrier" ["cta", "red", "popc", "aligned", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- barrier-red-and
example : verdict (ins "barrier" ["red", "and", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- barrier-red-or-aligned
example : verdict (ins "barrier" ["red", "or", "aligned", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-red-popc-aligned
example : verdict (ins "bar" ["red", "popc", "aligned", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-red-guard: PART: an aligned barrier under a guard
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p2")] (gd "%p"))
    = .undefined := by decide +kernel
-- barrier-red-guard
example : verdict (ins "barrier" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p2")] (gd "%p"))
    = .accepted := by decide +kernel
-- barrier-red-aligned-guard: PART: an aligned barrier under a guard
example : verdict (ins "barrier" ["red", "popc", "aligned", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p2")] (gd "%p"))
    = .undefined := by decide +kernel
-- bar-red-not-u32
example : verdict (ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.not "%r2")])
    = .unlinked := by decide +kernel
-- bar-sync-red
example : verdict (ins "bar" ["sync", "red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-arrive-red
example : verdict (ins "bar" ["arrive", "red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- barrier-red-or
example : verdict (ins "barrier" ["red", "or", "pred"] [.atom (.ident "%p2"), .atom (.imm (.int 0)), .atom (.imm (.int 32)), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- bar-sync-arrive
example : verdict (ins "bar" ["sync", "arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .invalid := by decide +kernel
-- bar-warp-sync: PART: `bar.warp.sync` (9.7.15.2) is not defined yet
example : verdict (ins "bar" ["warp", "sync"] [.atom (.imm (.int 4294967295))])
    = .undefined := by decide +kernel
-- barrier-cluster-sync
example : verdict (ins "barrier" ["cluster", "sync"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive (more in `Tests/Instructions/Cluster.lean`)
example : verdict (ins "barrier" ["cluster", "arrive"] [])
    = .accepted := by decide +kernel

/-! ### The instruction is a feature

"`bar.sync` without a thread count introduced in PTX ISA version 1.0"; "register operands,
thread count [...] introduced in PTX ISA version 2.0" and they "require `sm_20` or
higher"; "`barrier` instruction introduced in PTX ISA version 6.0" and it "requires `sm_30`
or higher"; "`.cta` qualifier introduced in PTX ISA version 7.8". -/

def featuresOf (opcode : String) (mods : List String) (ops : List Operand) :
    Option (List Feature) :=
  ((link PTX.Instructions.decoder (modOf [kernel [reg u32 "%r", reg u32 "%r2",
      ins opcode mods ops, ret]])).toOption.bind fun m =>
    (m.funcs[0]?.bind (·.body)).bind (·[0]?)).map fun st => PTX.Instructions.features st.form

example : (featuresOf "bar" ["sync"] [n 0], featuresOf "bar" ["sync"] [n 0, n 32],
    featuresOf "bar" ["sync"] [r "%r"], featuresOf "barrier" ["cta", "sync", "aligned"] [n 0])
    = (some [PTX.Instructions.Bar.feature],
       some [PTX.Instructions.Bar.feature, PTX.Instructions.Bar.countFeature],
       some [PTX.Instructions.Bar.feature, PTX.Instructions.Bar.countFeature],
       some [PTX.Instructions.Bar.feature, PTX.Instructions.Bar.barrierFeature,
             PTX.Instructions.Bar.ctaFeature]) := by decide +kernel

/-! ### Kernels

The module has `.global .u32 w[4]` at `0x100000`, whose first word is 7, and a kernel with
the registers `%t`, `%v`, `%old`, `%a` and `%b` (`.u32`, registers 0 to 4) and `%p` and
`%q` (`.pred`). The launch has one CTA of as many threads as an example says, in a row.
Every kernel begins with

```
0  mov.u32 %t, %tid.x
1  setp.ge.u32 %p, %t, 32          // the thread is of the second warp
2  setp.ge.u32 %q, %t, 16          // the thread is not among the first sixteen
3  mov.u32 %v, 5
```

A schedule names the threads by their number. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%t", reg u32 "%v", reg u32 "%old", reg u32 "%a", reg u32 "%b", reg pred "%p",
   reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "setp" ["ge", "u32"] [r "%p", r "%t", n 32],
   ins "setp" ["ge", "u32"] [r "%q", r "%t", n 16], ins "mov" ["u32"] [r "%v", n 5]]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 16⟩], funcVars := [[]], funcs := [0x80000000] }

def world (body : List Stmt) (threads : Nat) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var { var .global u32 "w" [some 4] with init := [.open, val (.int 7), .close] },
     kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- The run of the kernel under a schedule: the state, or why it stopped. -/
def after (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (LModule IForm × Except Stop Exec) :=
  (world body threads).map fun (m, M) =>
    (m, Run.exec PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, []⟩)

def see {β : Type} (body : List Stmt) (threads : Nat) (schedule : List Nat) (g : Exec → β) :
    Option β :=
  (after body threads schedule).bind fun (_, x) => x.toOption.map g

def stop (body : List Stmt) (threads : Nat) (schedule : List Nat) : Option Stop :=
  (after body threads schedule).bind fun (_, x) => match x with | .error e => some e | .ok _ => none

/-- Whether each of the threads `ts` can step, and how many threads its step advances,
after a schedule. -/
def can (body : List Stmt) (threads : Nat) (schedule ts : List Nat) : Option (List (Bool × Nat)) :=
  (after body threads schedule).bind fun (m, x) =>
    x.toOption.map fun s => ts.map fun t =>
      (Step.ready PTX.Instructions.semantics m ⟨0, t⟩ s,
       (Step.movers PTX.Instructions.semantics m ⟨0, t⟩ s).length)

/-- Where the threads `ts` are: the position and the phase, or nothing for one that has
exited. -/
def places (ts : List Nat) (s : Exec) : List (Option (Nat × Nat)) :=
  ts.map fun t => ((s.machine.thread? ⟨0, t⟩).bind (·.top?)).map fun fr => (fr.pc, fr.phase)

/-- Register `%old` of the threads `ts`. -/
def olds (ts : List Nat) (s : Exec) : List (Option Nat) :=
  ts.map fun t => (s.machine.thread? ⟨0, t⟩).bind fun th =>
    (th.readReg ⟨2, ⟨u32, 1⟩⟩).map BitVec.toNat

/-- Each thread of a list takes `k` steps, one thread after the other. -/
def each (k : Nat) (ts : List Nat) : List Nat := ts.flatMap (List.replicate k)

def warp0 : List Nat := List.range 32
def warp1 : List Nat := List.range' 32 32
def both : List Nat := List.range 64

def sync (ops : List Operand := [n 0]) (opcode : String := "bar") (mods : List String := ["sync"])
    (g : Option Guard := none) : Stmt := ins opcode mods ops g

/-- The second warp stores 5 to `w`; all wait at barrier 0; all load `w`.

```
4  @%p st.global.u32 [w], %v
5  bar.sync 0
6  ld.global.u32 %old, [w]
```
-/
def exchange : List Stmt :=
  [ins "st" ["global", "u32"] [.brackets [.atom (.ident "w")], r "%v"] (gd "%p"), sync,
   ins "ld" ["global", "u32"] [r "%old", .brackets [.atom (.ident "w")]]]

/-! #### Waiting, and the step that completes the barrier -/

-- `exchange`: the first warp comes to the barrier while the second has not begun. Its
-- threads have arrived and are parked: at the instruction, in phase 1. None can step.
example : (see exchange 64 (each 6 warp0) (places [0, 31, 32]),
    can exchange 64 (each 6 warp0) [0, 31, 32])
    = (some [some (5, 1), some (5, 1), some (0, 0)],
       some [(false, 1), (false, 1), (true, 1)]) := by decide +kernel
-- A schedule that names one of them has no step for it.
example : stop exchange 64 (each 6 warp0 ++ [0])
    = some (.failed (.unsupported "a thread that waits at a barrier that is not complete")) := by
  decide +kernel
-- While one thread of the second warp is still on its way, the barrier is not complete.
example : can exchange 64 (each 6 warp0 ++ each 6 (List.range' 32 31)) [0, 40, 63]
    = some [(false, 1), (false, 1), (true, 1)] := by decide +kernel
-- With the last arrival it is. The step of any thread that waits there moves all 64 on,
-- and the barrier is as before: no thread has an arrival left.
example : (can exchange 64 (each 6 both) [0, 63],
    see exchange 64 (each 6 both ++ [40]) (places [0, 31, 32, 63]),
    see exchange 64 (each 6 both ++ [40]) fun s =>
      both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty))
    = (some [(true, 64), (true, 64)],
       some [some (6, 0), some (6, 0), some (6, 0), some (6, 0)], some true) := by decide +kernel
-- Every thread then loads what the second warp stored, and the launch ends.
example : (see exchange 64 (each 6 both ++ [0] ++ each 1 both) (olds [0, 31, 32, 63]),
    see exchange 64 (each 6 both ++ [0] ++ each 2 both) (·.machine.done))
    = (some [some 5, some 5, some 5, some 5], some true) := by decide +kernel
-- `no barrier`: without it the first warp, running first, loads what `w` held before.
example : see [ins "st" ["global", "u32"] [.brackets [.atom (.ident "w")], r "%v"] (gd "%p"),
      ins "ld" ["global", "u32"] [r "%old", .brackets [.atom (.ident "w")]]] 64
      (each 6 warp0 ++ each 6 warp1) (olds [0, 31, 32, 63])
    = some [some 7, some 7, some 5, some 5] := by decide +kernel

/-! #### The barrier again, and other barriers -/

-- `two rounds`: the same barrier twice in a row.
example : see [sync, sync] 64 (each 5 both ++ [3] ++ each 1 both ++ [60]) (places [0, 63])
    = some [some (6, 0), some (6, 0)] := by decide +kernel
-- Barrier 15, `barrier.sync`, `.cta` and `.aligned`, and the barrier and the count from
-- registers (`register`).
example : (can [sync [n 15]] 64 (each 5 both) [0],
    can [sync [n 3] "barrier" ["cta", "sync", "aligned"]] 64 (each 5 both) [0],
    can [ins "mov" ["u32"] [r "%a", n 3], ins "mov" ["u32"] [r "%b", n 64],
      sync [r "%a", r "%b"]] 64 (each 7 both) [0])
    = (some [(true, 64)], some [(true, 64)], some [(true, 64)]) := by decide +kernel
-- Threads at two barriers do not wait for each other's barrier: the first warp at
-- barrier 1 with a count of 32, the second at barrier 2.
example : can [ins "bra" [] [r "other"] (gd "%p"), sync [n 1, n 32], ins "bra" [] [r "done"],
      L "other", sync [n 2, n 32], L "done"] 64 (each 6 both) [0, 32]
    = some [(true, 32), (true, 32)] := by decide +kernel

/-! #### A thread count: the warps that arrived first

With a count the barrier completes for as many warps as the count says, those that
arrived first, and a warp has arrived when its last thread has. -/

-- (Found in a review.) Thread 32 arrives first and then the whole first warp. The count
-- of 32 is reached by the first warp: the barrier completes for its 32 threads. Thread 32
-- cannot name the step, is not moved by it, and goes on waiting for its own warp.
example : (can [sync [n 0, n 32]] 64 (each 5 [32] ++ each 5 warp0) [0, 32],
    see [sync [n 0, n 32]] 64 (each 5 [32] ++ each 5 warp0 ++ [7]) (places [0, 31, 32]))
    = (some [(true, 32), (false, 1)], some [some (5, 0), some (5, 0), some (4, 1)]) := by
  decide +kernel
-- When the rest of its warp has arrived too, the barrier completes for the second warp.
example : (can [sync [n 0, n 32]] 64 (each 5 [32] ++ each 5 warp0 ++ [7]) [32],
    can [sync [n 0, n 32]] 64 (each 5 [32] ++ each 5 warp0 ++ [7] ++ each 5 (List.range' 33 31)) [32])
    = (some [(false, 1)], some [(true, 32)]) := by decide +kernel
-- Both warps have arrived before a step completes the barrier: it completes for the
-- warp that arrived first, here the second, and then for the other.
example : (can [sync [n 0, n 32]] 64 (each 5 warp1 ++ each 5 warp0) [0, 32],
    can [sync [n 0, n 32]] 64 (each 5 warp1 ++ each 5 warp0 ++ [40]) [0, 32])
    = (some [(false, 1), (true, 32)], some [(true, 32), (true, 1)]) := by decide +kernel
-- A count of 64 is both warps, together.
example : can [sync [n 0, n 64]] 64 (each 5 warp1 ++ each 5 warp0) [0, 32]
    = some [(true, 64), (true, 64)] := by decide +kernel

/-! #### Threads that have exited

For `barrier.sync` without `.aligned`, a thread that has exited is not waited for, as on
the device. For the aligned `bar.sync` such a thread did not execute the instruction the
others execute: the step that would complete the barrier is undefined. -/

/-- The second warp returns at once; the first waits at a barrier.

```
4  @!%p bra stay
5  ret
6  barrier.sync ...          (stay)
```
-/
def leaves (ops : List Operand) (opcode : String := "barrier") : List Stmt :=
  [ins "bra" [] [r "stay"] (gd "%p" true), ret, L "stay", sync ops opcode]

-- `exited before`: the second warp has exited when the first comes to the barrier.
example : can (leaves [n 0]) 64 (each 6 warp1 ++ each 6 warp0) [0]
    = some [(true, 32)] := by decide +kernel
-- `exits late`: the first warp waits while the second is on its way to its `ret`, and
-- the barrier is complete when the last of them has exited, with no arrival then.
example : (can (leaves [n 0]) 64 (each 6 warp0 ++ each 5 warp1) [0],
    can (leaves [n 0]) 64 (each 6 warp0 ++ each 6 (List.range' 32 31) ++ each 5 [63]) [0],
    can (leaves [n 0]) 64 (each 6 warp0 ++ each 6 warp1) [0],
    see (leaves [n 0]) 64 (each 6 warp0 ++ each 6 warp1 ++ [0] ++ each 1 warp0) (·.machine.done))
    = (some [(false, 1)], some [(false, 1)], some [(true, 32)], some true) := by decide +kernel
-- The same with `bar.sync`, which is aligned: undefined, whether the others exited before
-- or while the first warp waited. (Found in a review: it was let through.)
example : (stop (leaves [n 0] "bar") 64 (each 6 warp1 ++ each 6 warp0 ++ [0]),
    stop (leaves [n 0] "bar") 64 (each 6 warp0 ++ each 6 warp1 ++ [0]))
    = (some (.failed (.undefined (.violated
        "an aligned barrier that a thread exited without coming to"))),
       some (.failed (.undefined (.violated
        "an aligned barrier that a thread exited without coming to")))) := by decide +kernel
-- `count 32`: one warp is a count of 32, whatever the second warp does; with one thread
-- of the warp missing it is not complete. The second warp is not asked for, so this is
-- so for `bar.sync` too.
example : (can (leaves [n 0, n 32]) 64 (each 6 warp0) [0],
    can (leaves [n 0, n 32]) 64 (each 6 (List.range 31)) [0],
    see (leaves [n 0, n 32] "bar") 64 (each 6 warp1 ++ each 6 warp0 ++ [0]) (places [0]))
    = (some [(true, 32)], some [(false, 1)], some [some (7, 0)]) := by decide +kernel
-- `count 64, one warp`: a count of 64 is not reached by one warp, also when the other
-- has exited. No thread can step: on the device the kernel does not end.
example : can (leaves [n 0, n 64]) 64 (each 6 warp1 ++ each 6 warp0) [0, 31]
    = some [(false, 1), (false, 1)] := by decide +kernel

/-- Sixteen threads of a warp wait at a barrier with a count of 32, and the other sixteen
return. -/
def half (opcode : String) : List Stmt :=
  [ins "bra" [] [r "stay"] (gd "%q" true), ret, L "stay", sync [n 0, n 32] opcode]

-- `half warps`: with a count, a warp of which a thread has exited has no meaning here, in
-- either form. (On the device the sixteen that are left are the warp.) A thread that
-- waits there can be named, and its step says so.
example : (can (half "barrier") 32 (each 6 (List.range 16) ++ each 6 (List.range' 16 16)) [0],
    stop (half "barrier") 32 (each 6 (List.range 16) ++ each 6 (List.range' 16 16) ++ [0]),
    stop (half "bar") 32 (each 6 (List.range 16) ++ each 6 (List.range' 16 16) ++ [0]))
    = (some [(true, 1)],
       some (.failed (.unsupported
        "a barrier with a thread count, in a warp of which a thread has exited")),
       some (.failed (.unsupported
        "a barrier with a thread count, in a warp of which a thread has exited"))) := by
  decide +kernel

/-- Thread 0 returns without coming to the barrier; the others wait at it with a count
of 64.

```
4  setp.eq.u32 %q, %t, 0
5  @%q bra out
6  barrier.sync 0, 64
7  ret                        (out)
```
-/
def oneLeaves : List Stmt :=
  [ins "setp" ["eq", "u32"] [r "%q", r "%t", n 0], ins "bra" [] [r "out"] (gd "%q"),
   sync [n 0, n 64] "barrier", L "out"]

-- (Found in a review.) Three warps. Thirty-one threads of the first arrive, then the
-- second and the third: the count of 64 is reached by those two. Then thread 0 exits.
-- That makes no warp count, so the barrier is still complete for the second and the
-- third, and for no thread of the first; before, the first warp took the place of the
-- third. A thread of the first warp has no meaning from then on.
example : (can oneLeaves 96 (each 7 (List.range' 1 31) ++ each 7 (List.range' 32 64) ++
      List.replicate 7 0) [32, 64, 1],
    stop oneLeaves 96 (each 7 (List.range' 1 31) ++ each 7 (List.range' 32 64) ++
      List.replicate 7 0 ++ [1]))
    = (some [(true, 64), (true, 64), (true, 1)],
       some (.failed (.unsupported
        "a barrier with a thread count, in a warp of which a thread has exited"))) := by
  decide +kernel
-- `partial warp`: 48 threads and no count.
example : can [sync [n 5]] 48 (each 5 (List.range 48)) [47] = some [(true, 48)] := by
  decide +kernel

/-! #### Under a guard, and at two instructions -/

-- A thread whose guard fails does not arrive. Here the guard of a `barrier.sync` fails
-- for the second warp, whose threads go on; the first warp waits for them until they have
-- exited. (An aligned barrier under a guard is not defined: `bar-sync-guard` above.)
example : (see [sync [n 0] "barrier" ["sync"] (gd "%p" true)] 64 (each 5 both) (places [0, 32]),
    can [sync [n 0] "barrier" ["sync"] (gd "%p" true)] 64 (each 5 both) [0],
    can [sync [n 0] "barrier" ["sync"] (gd "%p" true)] 64 (each 5 both ++ each 1 warp1) [0])
    = (some [some (4, 1), some (5, 0)], some [(false, 1)], some [(true, 32)]) := by
  decide +kernel

/-- Thread 0 goes to one barrier instruction and the others to another, both on
barrier 0.

```
4  setp.eq.u32 %q, %t, 0
5  @%q bra other
6  <first> 0
7  bra done
8  <second> 0                 (other)
```
-/
def twoSites (first second : String) : List Stmt :=
  [ins "setp" ["eq", "u32"] [r "%q", r "%t", n 0], ins "bra" [] [r "other"] (gd "%q"),
   sync [n 0] first, ins "bra" [] [r "done"], L "other", sync [n 0] second, L "done"]

-- Arrivals at one barrier, one of them aligned, are at one instruction. For two threads
-- of a warp it is undefined otherwise, whichever of them arrives first and whichever of
-- the two instructions is the aligned one. (Found in a review: it depended on the order.)
-- Two unaligned instructions may differ.
example : [stop (twoSites "bar" "bar") 32 (each 7 [0] ++ each 7 [1]),
    stop (twoSites "bar" "barrier") 32 (each 7 [0] ++ each 7 [1]),
    stop (twoSites "bar" "barrier") 32 (each 7 [1] ++ each 7 [0]),
    stop (twoSites "barrier" "bar") 32 (each 7 [0] ++ each 7 [1])]
    = List.replicate 4 (some (.failed (.undefined (.violated
        "threads of a warp that execute different barrier instructions, one of them aligned")))) := by
  decide +kernel
example : can (twoSites "barrier" "barrier") 32 (each 7 (List.range 32)) [0, 1]
    = some [(true, 32), (true, 32)] := by decide +kernel

/-- The two warps go to different barrier instructions on barrier 0. -/
def twoWarps (opcode : String) : List Stmt :=
  [ins "bra" [] [r "other"] (gd "%p"), sync [n 0] opcode, ins "bra" [] [r "done"],
   L "other", sync [n 0] opcode, L "done"]

-- Two warps at different aligned instructions: no meaning here. (Found in a review: all
-- 64 were let go.) The spec says that all threads of the CTA execute the same aligned
-- instruction, and shows warps at `bar.arrive` and at `bar.sync` on one barrier. With
-- `barrier.sync` the two warps meet.
example : (stop (twoWarps "bar") 64 (each 6 [0] ++ each 6 [32]),
    can (twoWarps "barrier") 64 (each 6 both) [0, 32])
    = (some (.failed (.unsupported
        "threads of two warps at different barrier instructions, one of them aligned")),
       some [(true, 64), (true, 64)]) := by decide +kernel

/-! #### What the model does not find

An aligned instruction is one all threads execute alike: "in conditionally executed code,
an aligned `barrier{.cta}` instruction should only be used if it is known that all threads
in CTA evaluate the condition identically, otherwise behavior is undefined". The model
finds that where threads arrive at different instructions, and where a thread has exited.
It does not find threads that come to the same instruction by different ways. That the
threads of a kernel come to each aligned barrier alike is for a theorem about the kernel
to prove (`docs/design.md`, 9.1). -/

/-- A loop of two rounds, counted in `%a`. Thread `t` executes the barrier in round `t`
and branches around it in the other.

```
4   mov.u32 %a, 0
5   setp.eq.u32 %q, %a, %t         (loop)
6   @!%q bra skip
7   bar.sync 0
8   add.u32 %a, %a, 1              (skip)
9   setp.lt.u32 %q, %a, 2
10  @%q bra loop
```
-/
def rounds : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0], L "loop", ins "setp" ["eq", "u32"] [r "%q", r "%a", r "%t"],
   ins "bra" [] [r "skip"] (gd "%q" true), sync, L "skip",
   ins "add" ["u32"] [r "%a", r "%a", n 1], ins "setp" ["lt", "u32"] [r "%q", r "%a", n 2],
   ins "bra" [] [r "loop"] (gd "%q")]

-- (Found in a review.) Two threads. Thread 0 comes to the barrier in its first round and
-- thread 1 in its second: they do not evaluate the condition identically, and by the spec
-- the behaviour is undefined. Here they are at the same instruction, and the barrier
-- completes for both.
example : can rounds 2 (each 8 [0] ++ each 13 [1]) [0, 1]
    = some [(true, 2), (true, 2)] := by decide +kernel

/-! #### What the trace shows

The properties of a trace that a theorem about a kernel has to establish
(`PTXLean/Core/Trace/Basic.lean`; `docs/design.md`, 9.1), on the kernels above. -/

/-- The trace of the kernel under a schedule. -/
def traceOf (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (List Trace.Event) :=
  (world body threads).map fun (m, M) =>
    Trace.ofRun PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, []⟩

/-- Whether the trace is synchronized, and whether it is uniform. -/
def shows (body : List Stmt) (threads : Nat) (schedule : List Nat) : Option (Bool × Bool) :=
  (traceOf body threads schedule).map fun tr =>
    (Trace.synchronized tr, Trace.uniform ((List.range threads).map fun t => ⟨0, t⟩) tr)

-- `rounds`: the two threads come to the barrier by different ways, and the trace is not
-- uniform, although the step completes the barrier for both.
example : shows rounds 2 (each 8 [0] ++ each 13 [1] ++ [0]) = some (true, false) := by
  decide +kernel
-- `count 32` with `bar.sync`: the barrier completes for the first warp, and the second
-- has returned without coming to it. An aligned instruction is one all threads of the CTA
-- execute: the trace is not uniform. (Found in a review: the first check looked at the
-- threads the barrier completes for only.) With the unaligned `barrier.sync` nothing is
-- asked.
example : (shows (leaves [n 0, n 32] "bar") 64 (each 6 warp1 ++ each 6 warp0 ++ [0]),
    shows (leaves [n 0, n 32]) 64 (each 6 warp1 ++ each 6 warp0 ++ [0]))
    = (some (true, false), some (true, true)) := by decide +kernel
-- `exchange`: the threads come to the barrier alike. But the 32 threads of the second
-- warp store to one word, and no two of these stores are ordered: the trace is not
-- synchronized.
example : shows exchange 64 (each 6 both ++ [40] ++ each 2 both) = some (false, true) := by
  decide +kernel
-- `two rounds` of the barrier alone, with nothing in memory: synchronized and uniform.
example : shows [sync, sync] 64 (each 5 both ++ [3] ++ each 1 both ++ [60] ++ each 1 both)
    = some (true, true) := by decide +kernel

/-- `arrives alone`: the first warp comes to `bar.arrive 0, 64`, in a branch the second
does not take.

```
4  @!%p bra stay
5  ret
stay:
6  bar.arrive 0, 64
```
-/
def arrivesAlone (opcode : String := "bar") : List Stmt :=
  [ins "bra" [] [r "stay"] (gd "%p" true), ret, L "stay", ins opcode ["arrive"] [n 0, n 64]]

-- The threads of the first warp do not wait for the second: they go on when their warp
-- has met, and return. The barrier is for 64 threads and never completes, and the launch
-- ends. An arrival by an aligned instruction is compared when it happens: the second warp
-- did not go the way of the first, and the trace is not uniform. (Until 2026-12-04 the
-- ways were compared when a barrier completes only, and this trace, which has no
-- completion, was uniform.) With the unaligned `barrier.arrive` nothing is asked.
example : (see arrivesAlone 64 (each 6 warp1 ++ each 6 warp0 ++ each 2 warp0) (·.machine.done),
    (traceOf arrivesAlone 64 (each 6 warp1 ++ each 6 warp0 ++ each 2 warp0)).map fun tr =>
      tr.any fun e => match e with | .barrier .. => true | _ => false,
    shows arrivesAlone 64 (each 6 warp1 ++ each 6 warp0 ++ each 2 warp0),
    shows (arrivesAlone "barrier") 64 (each 6 warp1 ++ each 6 warp0 ++ each 2 warp0))
    = (some true, some false, some (true, false), some (true, true)) := by decide +kernel
-- The same on traces written by hand, of two threads. Thread 0 arrives by an aligned
-- instruction and returns; thread 1 goes another way and returns: not uniform. With an
-- unaligned arrival nothing is asked. A thread that has not taken a step yet is on the
-- way; one that has exited without a step is not.
example : (Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩]
      [.at ⟨0, 0⟩ 0 5, .arrive ⟨0, 0⟩ 0 true, .at ⟨0, 0⟩ 0 6, .exit ⟨0, 0⟩, .at ⟨0, 1⟩ 0 4,
       .at ⟨0, 1⟩ 0 7, .exit ⟨0, 1⟩],
    Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩]
      [.at ⟨0, 0⟩ 0 5, .arrive ⟨0, 0⟩ 0 false, .at ⟨0, 0⟩ 0 6, .exit ⟨0, 0⟩, .at ⟨0, 1⟩ 0 4,
       .at ⟨0, 1⟩ 0 7, .exit ⟨0, 1⟩],
    Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩]
      [.at ⟨0, 0⟩ 0 5, .arrive ⟨0, 0⟩ 0 true, .at ⟨0, 0⟩ 0 6, .exit ⟨0, 0⟩],
    Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩]
      [.at ⟨0, 0⟩ 0 5, .arrive ⟨0, 0⟩ 0 true, .at ⟨0, 0⟩ 0 6, .exit ⟨0, 0⟩, .exit ⟨0, 1⟩])
    = (false, true, true, false) := by decide +kernel

/-! #### What has no meaning -/

-- A barrier number from a register that is not 0 to 15; a count that is not a multiple of
-- the warp size; a count of 0; and two counts at one barrier.
example : (stop [ins "mov" ["u32"] [r "%a", n 16], sync [r "%a"]] 32 (each 6 [0]),
    stop [ins "mov" ["u32"] [r "%b", n 48], sync [n 0, r "%b"]] 32 (each 6 [0]),
    stop [sync [n 0, n 0]] 32 (each 5 [0]),
    stop [ins "bra" [] [r "other"] (gd "%q"), sync [n 0, n 32] "barrier", ins "bra" [] [r "done"],
      L "other", sync [n 0, n 64] "barrier", L "done"] 32 (each 6 [0] ++ each 6 [16]))
    = (some (.failed (.undefined (.violated "a barrier that is not one of the sixteen of the CTA"))),
       some (.failed (.undefined (.violated
        "a thread count of a barrier that is not a multiple of the warp size"))),
       some (.failed (.unsupported "a barrier with a thread count of 0")),
       some (.failed (.unsupported "arrivals at one barrier with different thread counts"))) := by
  decide +kernel

/-! ### `bar.red`

The kernels of `scripts/probes/bar.py` whose names begin with `red`. `%q` is true for the
threads from 16 on, `%p` for those of the second warp. -/

/-- `bar.red.op.type dst, 0{, count}, c`, or the same with `barrier`. -/
def red (op type dst : String) (c : Operand) (count : Option Nat := none)
    (opcode : String := "bar") (g : Option Guard := none) : Stmt :=
  ins opcode ["red", op, type] ([r dst, n 0] ++ (count.map n).toList ++ [c]) g

/-- Register `%p` of the threads `ts`. -/
def preds (ts : List Nat) (s : Exec) : List (Option Nat) :=
  ts.map fun t => (s.machine.thread? ⟨0, t⟩).bind fun th =>
    (th.readReg ⟨5, ⟨pred, 1⟩⟩).map BitVec.toNat

def notQ : Operand := .atom (.not "%q")


-- `red popc`: the threads arrive and are parked, as at `bar.sync`; the step of any of
-- them completes the barrier for all 64, and each has the number of threads whose
-- predicate is true in its register: the 48 from thread 16 on.
example : (see [red "popc" "u32" "%old" (r "%q")] 64 (each 5 both) (places [0, 63]),
    can [red "popc" "u32" "%old" (r "%q")] 64 (each 5 both) [0, 63])
    = (some [some (4, 1), some (4, 1)], some [(true, 64), (true, 64)]) := by decide +kernel
example : see [red "popc" "u32" "%old" (r "%q")] 64 (each 5 both ++ [7])
      (fun s => (places [0, 63] s, olds [0, 31, 63] s))
    = some ([some (5, 0), some (5, 0)], [some 48, some 48, some 48]) := by decide +kernel
-- `red popc, complement`: the other 16.
example : see [red "popc" "u32" "%old" notQ] 64 (each 5 both ++ [7]) (olds [0, 31, 63])
    = some [some 16, some 16, some 16] := by decide +kernel
-- `red popc, constant`: an integer constant as the predicate, true for every thread
-- (4.5.3).
example : see [red "popc" "u32" "%old" (n 1)] 64 (each 5 both ++ [7]) (olds [0, 63])
    = some [some 64, some 64] := by decide +kernel
-- `red and`, `red or`: not all have a true predicate, and some have.
example : (see [red "and" "pred" "%p" (r "%q")] 64 (each 5 both ++ [7]) (preds [0, 63]),
    see [red "or" "pred" "%p" (r "%q")] 64 (each 5 both ++ [7]) (preds [0, 63]))
    = (some [some 0, some 0], some [some 1, some 1]) := by decide +kernel
-- Before the barrier completes the destination is as it was.
example : see [red "and" "pred" "%p" (r "%q")] 64 (each 5 warp0) (preds [0, 63])
    = some [some 0, none] := by decide +kernel
-- `red, count 32`: each warp has its own reduction, the first when it has arrived.
example : (see [red "popc" "u32" "%old" (r "%q") (some 32)] 64 (each 5 warp0 ++ [0])
      (olds [0, 31, 32]),
    see [red "popc" "u32" "%old" (r "%q") (some 32)] 64 (each 5 both ++ [0, 32])
      (olds [0, 31, 32, 63]))
    = (some [some 16, some 16, none], some [some 16, some 16, some 32, some 32]) := by
  decide +kernel
-- `red, exited`: the second warp exits, and the first reduces among its own threads,
-- with `barrier.red`. With `bar.red`, which every thread of the CTA is to execute, the
-- exit has no meaning.
example : (see [ins "exit" [] [] (gd "%p"), red "popc" "u32" "%old" (r "%q") none "barrier"] 64
      (each 5 warp1 ++ each 6 warp0 ++ [0]) (olds [0, 31]),
    stop [ins "exit" [] [] (gd "%p"), red "popc" "u32" "%old" (r "%q")] 64
      (each 5 warp1 ++ each 6 warp0 ++ [0]))
    = (some [some 16, some 16],
       some (.failed (.undefined (.violated
         "an aligned barrier that a thread exited without coming to")))) := by decide +kernel

/-- The first warp at `barrier.red` and the second at another barrier instruction. -/
def twoKinds (first other : Stmt) : List Stmt :=
  [ins "bra" [] [r "other"] (gd "%p"), first, ins "bra" [] [r "done"], L "other", other, L "done"]


-- `red and sync`, `two reductions`, `red and arrive`: undefined behaviour, where the
-- device reports an illegal instruction.
example : [stop (twoKinds (red "popc" "u32" "%old" (r "%q") none "barrier") (sync [n 0] "barrier")) 64
      (each 6 both ++ [0]),
    stop (twoKinds (red "or" "pred" "%q" (r "%q") none "barrier")
      (red "and" "pred" "%q" (r "%q") none "barrier")) 64 (each 6 both ++ [0]),
    stop (twoKinds (red "popc" "u32" "%old" (r "%q") (some 64) "barrier")
      (ins "barrier" ["arrive"] [n 0, n 64])) 64 (each 6 both ++ [0])]
    = List.replicate 3 (some (.failed (.undefined (.violated
        "barrier instructions of different kinds at one barrier, one of them a reduction")))) := by
  decide +kernel

/-! ### `bar.arrive`

`arrive` of the probe, with `barrier.arrive` and `barrier.sync`, the forms that are not
aligned: the threads of the second warp store 5 to `w`, arrive at barrier 0, meet there
and go on; the threads of the first wait there and load `w`. With `late` the store comes after the
arrival.

```
4   @!%p bra wait
5   st.global.u32 [w], %v          // with `late`: 5 and 6 the other way round
6   barrier.arrive 0, 64
7   ret
wait:
8   barrier.sync 0, 64
9   ld.global.u32 %old, [w]
```
-/
def arrives (late : Bool) : List Stmt :=
  let store := ins "st" ["global", "u32"] [.brackets [.atom (.ident "w")], r "%v"]
  let arrive := ins "barrier" ["arrive"] [n 0, n 64]
  [ins "bra" [] [r "wait"] (gd "%p" true)] ++ (if late then [arrive, store] else [store, arrive]) ++
    [ret, L "wait", sync [n 0, n 64] "barrier",
     ins "ld" ["global", "u32"] [r "%old", .brackets [.atom (.ident "w")]]]

-- The first warp waits while the second has not arrived. The threads of the second
-- arrive and stay at their instruction too. When all have arrived the barrier is
-- complete, and the step of any thread that is parked at it completes it for all 64: of
-- one that waits for the other warp, or of one that does not.
example : (can (arrives false) 64 (each 6 warp0) [0, 32],
    can (arrives false) 64 (each 6 warp0 ++ each 7 warp1) [0, 32],
    see (arrives false) 64 (each 6 warp0 ++ each 7 warp1) (places [0, 32]))
    = (some [(false, 1), (true, 1)], some [(true, 64), (true, 64)],
       some [some (8, 1), some (6, 1)]) := by decide +kernel
-- With the completion every thread is at its next instruction, and no thread has an
-- arrival left.
example : see (arrives false) 64 (each 6 warp0 ++ each 7 warp1 ++ [0]) (fun s =>
      (places [0, 32] s, both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (9, 0), some (7, 0)], true) := by decide +kernel
-- The first warp loads what the second stored, and the launch ends.
example : (see (arrives false) 64 (each 6 warp0 ++ each 7 warp1 ++ [0] ++ each 1 warp0)
      (olds [0, 31]),
    see (arrives false) 64 (each 6 warp0 ++ each 7 warp1 ++ [0] ++ each 2 warp0 ++ each 1 warp1)
      (·.machine.done))
    = (some [some 5, some 5], some true) := by decide +kernel
-- The second warp first: its threads arrive, meet, and go on, each by a step of its
-- own, while the first warp has not come. Their arrivals stay: the barrier is complete
-- when the first warp has arrived, and its step completes it.
example : (see (arrives false) 64 (each 7 warp1 ++ each 1 warp1 ++ each 6 warp0) (places [0, 32]),
    can (arrives false) 64 (each 7 warp1 ++ each 1 warp1 ++ each 6 warp0) [0, 32],
    see (arrives false) 64 (each 7 warp1 ++ each 1 warp1 ++ each 6 warp0 ++ [0] ++ each 1 warp0)
      (olds [0, 31]))
    = (some [some (8, 1), some (7, 0)], some [(true, 64), (true, 1)],
       some [some 5, some 5]) := by decide +kernel
-- With the store after the arrival the barrier can complete before it: the first warp
-- loads what `w` held before.
example : see (arrives true) 64 (each 6 warp1 ++ each 6 warp0 ++ [0] ++ each 1 warp0) (olds [0, 31])
    = some [some 7, some 7] := by decide +kernel

/-- `barrier.arrive 0, count` -/
def arr (count : Nat := 32) : Stmt := ins "barrier" ["arrive"] [n 0, n count]

/-- `arrive meets its warp` of the probe, for one warp: thread 0 stores 5 to `w`; all
arrive at barrier 0 with `barrier.arrive 0, 32`; all load `w`.

```
4  setp.eq.u32 %q, %t, 0
5  @%q st.global.u32 [w], %v
6  barrier.arrive 0, 32
7  ld.global.u32 %old, [w]
```
-/
def meetsWarp : List Stmt :=
  [ins "setp" ["eq", "u32"] [r "%q", r "%t", n 0],
   ins "st" ["global", "u32"] [.brackets [.atom (.ident "w")], r "%v"] (gd "%q"), arr,
   ins "ld" ["global", "u32"] [r "%old", .brackets [.atom (.ident "w")]]]

/-- The threads 1 to 31. -/
def others : List Nat := List.range' 1 31

-- A thread at `bar.arrive` waits for the threads of its own warp: 31 threads have
-- arrived and are parked, and none can step while thread 0 has not come.
example : (see meetsWarp 32 (each 7 others) (places [0, 1, 31]),
    can meetsWarp 32 (each 7 others) [0, 1, 31], stop meetsWarp 32 (each 7 others ++ [1]))
    = (some [some (0, 0), some (6, 1), some (6, 1)], some [(true, 1), (false, 1), (false, 1)],
       some (.failed (.unsupported "a thread that waits at a barrier that is not complete"))) := by
  decide +kernel
-- When thread 0 has stored and arrived, the warp has met. The barrier is complete for
-- its 32 threads and none of them waits for another warp: the step of any of them
-- completes it for all, and every thread loads what thread 0 stored, as on the device.
example : can meetsWarp 32 (each 7 others ++ each 7 [0]) [0, 1, 31]
    = some [(true, 32), (true, 32), (true, 32)] := by decide +kernel
example : see meetsWarp 32 (each 7 others ++ each 7 [0] ++ [5]) (fun s =>
      (places [0, 1, 31] s, warp0.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (7, 0), some (7, 0), some (7, 0)], true) := by decide +kernel
example : see meetsWarp 32 (each 7 others ++ each 7 [0] ++ [5] ++ each 1 warp0) (olds [0, 1, 31])
    = some [some 5, some 5, some 5] := by decide +kernel
-- `arrive twice`: the barrier completes with no thread waiting at it and is as before,
-- so the warp can come to it again.
example : see [arr, arr] 32 (each 5 warp0 ++ [3] ++ each 1 warp0) (places [0, 31])
    = some [some (5, 1), some (5, 1)] := by decide +kernel
example : see [arr, arr] 32 (each 5 warp0 ++ [3] ++ each 1 warp0 ++ [9]) (fun s =>
      (places [0, 31] s, warp0.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (6, 0), some (6, 0)], true) := by decide +kernel
/-- The first warp waits at `barrier.sync 0, 32`; the second comes to
`barrier.arrive 0, 32` twice. (Found in a review.)

```
4  @!%p bra wait
5  barrier.arrive 0, 32
6  barrier.arrive 0, 32
7  ret
wait:
8  barrier.sync 0, 32
```
-/
def syncThenArrive : List Stmt :=
  [ins "bra" [] [r "wait"] (gd "%p" true), arr, arr, ret, L "wait", sync [n 0, n 32] "barrier"]

-- With a count of one warp the barrier is complete for the first warp, which waits,
-- while the second has arrived too. A thread of the second warp that takes its step
-- completes the barrier for the first warp. It does not go on: the barrier is complete
-- again, for its own warp, and it stays at it.
example : (can syncThenArrive 64 (each 6 warp0 ++ each 6 warp1) [0, 32],
    see syncThenArrive 64 (each 6 warp0 ++ each 6 warp1 ++ [32]) (places [0, 31, 32, 33]))
    = (some [(true, 32), (true, 33)],
       some [some (9, 0), some (9, 0), some (5, 1), some (5, 1)]) := by decide +kernel
-- The next step of that thread, or of another of its warp, completes the barrier for
-- the second warp, and no arrival is left. So the second warp can come to the barrier
-- again, and it completes again.
example : can syncThenArrive 64 (each 6 warp0 ++ each 6 warp1 ++ [32]) [32, 33]
    = some [(true, 32), (true, 32)] := by decide +kernel
example : see syncThenArrive 64 (each 6 warp0 ++ each 6 warp1 ++ [32, 32]) (fun s =>
      (places [0, 32, 33, 63] s, both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (9, 0), some (6, 0), some (6, 0), some (6, 0)], true) := by decide +kernel
example : see syncThenArrive 64 (each 6 warp0 ++ each 6 warp1 ++ [32, 33]) (fun s =>
      (places [0, 32, 33, 63] s, both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (9, 0), some (6, 0), some (6, 0), some (6, 0)], true) := by decide +kernel
example : see syncThenArrive 64 (each 6 warp0 ++ each 6 warp1 ++ [32, 32] ++ each 1 warp1 ++ [40])
      (fun s => (places [32, 63] s,
        both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (7, 0), some (7, 0)], true) := by decide +kernel
-- The same when a thread of the first warp takes its step first.
example : see syncThenArrive 64 (each 6 warp0 ++ each 6 warp1 ++ [0, 33]) (fun s =>
      (places [0, 32, 33, 63] s, both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (9, 0), some (6, 0), some (6, 0), some (6, 0)], true) := by decide +kernel
-- `sync, and a lane arrives twice`: 33 threads, so that the second warp is one thread.
-- (Found in a second review: a thread that completed the barrier for the first warp and
-- went on left the barrier complete for its own warp with no thread at it.) Thread 32
-- completes the barrier for the first warp and stays; its next step completes it for
-- itself; then it arrives again, completes again, and the launch ends.
example : see syncThenArrive 33 (each 6 warp0 ++ each 6 [32] ++ [32]) (fun s =>
      (places [0, 32] s, (s.machine.thread? ⟨0, 32⟩).map (·.arrivals.length)))
    = some ([some (9, 0), some (5, 1)], some 1) := by decide +kernel
example : see syncThenArrive 33 (each 6 warp0 ++ each 6 [32] ++ [32, 32]) (fun s =>
      (places [0, 32] s, (s.machine.thread? ⟨0, 32⟩).map (·.arrivals.length)))
    = some ([some (9, 0), some (6, 0)], some 0) := by decide +kernel
example : see syncThenArrive 33 (each 6 warp0 ++ each 6 [32] ++ [32, 32, 32, 32]) (fun s =>
      (places [0, 32] s, (s.machine.thread? ⟨0, 32⟩).map (·.arrivals.length)))
    = some ([some (9, 0), some (7, 0)], some 0) := by decide +kernel
example : see syncThenArrive 33 (each 6 warp0 ++ each 6 [32] ++ [32, 32, 32, 32, 32] ++ each 1 warp0)
      (·.machine.done) = some true := by decide +kernel
-- A warp of which a thread has exited is not one that arrives at a barrier with a thread
-- count here: the step of a thread of it that has arrived says so.
example : stop [ins "exit" [] [] (gd "%q"), arr] 32
      (each 5 (List.range' 16 16) ++ each 6 (List.range 16) ++ [0])
    = some (.failed (.unsupported
        "a barrier with a thread count, in a warp of which a thread has exited")) := by
  decide +kernel
-- `arrive and return` of the probe: the second warp stores, arrives, goes on and returns
-- before the first has come to the barrier. An arrival stays when its thread exits
-- ("marks warps' arrival at barrier"), so the barrier is complete when the first warp has
-- arrived, for all 64 threads, and the step of a thread of the first warp completes it.
-- The threads of the first warp read what the second stored, no arrival is left, and the
-- launch ends. (Before, a thread that returned took its arrival along, and the first
-- warp waited for ever.)
/-- The second warp arrives, goes on and returns; then the first comes to the barrier. -/
def returned : List Nat := each 7 warp1 ++ each 2 warp1 ++ each 6 warp0

example : see (arrives false) 64 (each 7 warp1 ++ each 2 warp1) (fun s =>
      (places [0, 32, 63] s, (s.machine.thread? ⟨0, 32⟩).map (·.arrivals.length)))
    = some ([some (0, 0), none, none], some 1) := by decide +kernel
example : can (arrives false) 64 returned [0, 31] = some [(true, 64), (true, 64)] := by
  decide +kernel
example : see (arrives false) 64 (returned ++ [0]) (fun s =>
      (places [0, 31, 32] s, both.all fun t => (s.machine.thread? ⟨0, t⟩).all (·.arrivals.isEmpty)))
    = some ([some (9, 0), some (9, 0), none], true) := by decide +kernel
example : (see (arrives false) 64 (returned ++ [0] ++ each 1 warp0) (olds [0, 31]),
    see (arrives false) 64 (returned ++ [0] ++ each 2 warp0) (·.machine.done))
    = (some [some 5, some 5], some true) := by decide +kernel
-- In the trace the barrier completes for all 64 threads, those that have returned among
-- them, and the 32 of the first warp waited there: so what a thread of the second warp
-- did before its arrival is before what the first warp does afterwards.
example : (traceOf (arrives false) 64 (returned ++ [0])).map (fun tr => tr.filterMap fun
      | .barrier _ _ ids _ waiters => some (ids.length, waiters.length)
      | _                          => none)
    = some [(64, 32)] := by decide +kernel
-- A thread that went on from the arrival and returned while another of its warp still
-- stands there: the other goes on too.
example : (can (arrives false) 64 (each 7 warp1 ++ [32, 32]) [33, 63],
    see (arrives false) 64 (each 7 warp1 ++ [32, 32, 33]) (places [32, 33]))
    = (some [(true, 1), (true, 1)], some [none, some (7, 0)]) := by decide +kernel
-- A thread whose warp comes to a barrier of two warps again before the other warp has
-- come has no meaning here.
example : stop [ins "bar" ["arrive"] [n 0, n 64], ins "bar" ["arrive"] [n 0, n 64]] 64
      (each 5 warp0 ++ each 2 [0])
    = some (.failed (.unsupported
         "a thread that arrives at a barrier again before the barrier has completed")) := by
  decide +kernel

/-! #### A barrier that is complete has a thread whose step completes it

`Step.Sound.ready` (`Core/Logic/Complete.lean`) proves it for an orderly instruction set.
Here it is checked on the runs above, in every state from the first to the last: the
runs of the reviews, in which a barrier was once left complete with no thread at it, and
runs in which threads exit. -/

/-- Barrier 0 or 1 of the CTA is complete, and no thread is parked and can step with a
step that completes it. (The kernels here use barrier 0.) -/
def orphaned (m : LModule IForm) (s : Exec) : Bool :=
  (List.range 2).any fun a =>
    match Step.participants s.machine 0 a with
    | none    => false
    | some ps =>
      !(List.range s.machine.launch.block.count).any fun t =>
        Step.parked PTX.Instructions.semantics m s.machine ⟨0, t⟩ &&
          Step.ready PTX.Instructions.semantics m ⟨0, t⟩ s &&
          (Step.completes? s.machine ⟨0, t⟩ == some (a, ps) ||
            Step.passes? s.machine ⟨0, t⟩ == some (a, some ps))

/-- Along a run: whether some state has such a barrier, in how many states barrier 0 is
complete, and whether the run stopped before the end of the schedule. -/
def along (m : LModule IForm) : List Nat → Exec → Bool × Nat × Bool
  | [], s      =>
    (orphaned m s, if (Step.participants s.machine 0 0).isSome then 1 else 0, false)
  | t :: ts, s =>
    let rest : Bool × Nat × Bool :=
      match Step.step PTX.Instructions.semantics m ⟨0, t⟩ s with
      | .ok s'   => along m ts s'
      | .error _ => (false, 0, true)
    (orphaned m s || rest.1,
      (if (Step.participants s.machine 0 0).isSome then 1 else 0) + rest.2.1, rest.2.2)

def orphans (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (Bool × Nat × Bool) :=
  (world body threads).map fun (m, M) => along m schedule ⟨M, []⟩

-- The barrier is complete in some states of each run, and in none without such a thread;
-- and no run stops.
example : orphans syncThenArrive 33
      (each 6 warp0 ++ each 6 [32] ++ [32, 32, 32, 32, 32] ++ each 1 warp0)
    = some (false, 9, false) := by decide +kernel
example : orphans syncThenArrive 64
      (each 6 warp0 ++ each 6 warp1 ++ [32, 32] ++ each 1 warp1 ++ [40])
    = some (false, 195, false) := by decide +kernel
example : orphans [arr, arr] 32 (each 5 warp0 ++ [3] ++ each 1 warp0 ++ [9])
    = some (false, 2, false) := by decide +kernel
example : orphans (arrives false) 64 (returned ++ [0] ++ each 2 warp0)
    = some (false, 1, false) := by decide +kernel
example : orphans (leaves [n 0]) 64 (each 6 warp0 ++ each 6 warp1 ++ [0] ++ each 1 warp0)
    = some (false, 1, false) := by decide +kernel

/-! #### What an arrival orders

Traces written by hand, of three threads of one CTA and a word of global memory. What a
thread did before it arrived is before what a thread that waited does after the barrier
has completed. A thread that arrived without waiting has gone on: what it does after its
arrival is not before anything by the barrier, and it is not after anything by it. -/

open Trace in
/-- A store or a load of thread `j` of the word. -/
def acc (j : Nat) (write : Bool) : Trace.Event :=
  .op ⟨⟨0, j⟩, write, .global, 64, 4, none, none, none, .generic, 0, false⟩

open Trace in
/-- Threads 0 and 1 arrive at barrier 0, thread 0 to wait, and the barrier completes. -/
def done01 : List Trace.Event := [.barrier 0 0 [⟨0, 0⟩, ⟨0, 1⟩] false [⟨0, 0⟩]]

-- Thread 1 stores and arrives; thread 0 waits, and loads after the barrier.
example : Trace.synchronized ([acc 1 true, .arrive ⟨0, 1⟩ 0 false, .arrive ⟨0, 0⟩ 0 false] ++ done01 ++
    [acc 0 false]) = true := by decide +kernel
-- The store after the arrival is not ordered with that load.
example : Trace.synchronized ([.arrive ⟨0, 1⟩ 0 false, acc 1 true, .arrive ⟨0, 0⟩ 0 false] ++ done01 ++
    [acc 0 false]) = false := by decide +kernel
-- Nor is a store of thread 0 before the barrier with a load of thread 1 after it: thread
-- 1 did not wait.
example : Trace.synchronized ([acc 0 true, .arrive ⟨0, 0⟩ 0 false, .arrive ⟨0, 1⟩ 0 false] ++ done01 ++
    [acc 1 false]) = false := by decide +kernel
-- A barrier that completes for other threads orders nothing of thread 2.
example : Trace.synchronized ([acc 2 true, .arrive ⟨0, 1⟩ 0 false, .arrive ⟨0, 0⟩ 0 false] ++ done01 ++
    [acc 0 false]) = false := by decide +kernel

-- Threads that come to an aligned barrier alike are compared as far as their arrivals:
-- thread 0 arrives without waiting and has taken a step more when thread 1 arrives and
-- the barrier completes. The trace is uniform. It is not if thread 1 came another way.
example : (Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩]
      [.at ⟨0, 0⟩ 0 5, .arrive ⟨0, 0⟩ 0 true, .at ⟨0, 0⟩ 0 6, .at ⟨0, 1⟩ 0 5, .arrive ⟨0, 1⟩ 0 true,
       .barrier 0 0 [⟨0, 0⟩, ⟨0, 1⟩] true []],
    Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩]
      [.at ⟨0, 0⟩ 0 5, .arrive ⟨0, 0⟩ 0 true, .at ⟨0, 0⟩ 0 6, .at ⟨0, 1⟩ 0 4, .at ⟨0, 1⟩ 0 5,
       .arrive ⟨0, 1⟩ 0 true, .barrier 0 0 [⟨0, 0⟩, ⟨0, 1⟩] true []])
    = (true, false) := by decide +kernel

end PTX.Tests.Instructions.Bar
