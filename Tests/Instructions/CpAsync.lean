module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cp.async` and its groups

What the decoder of `PTXLean/Instructions/CpAsync.lean` says, with an example for each
probe on `cp` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); kernels of one thread with what
an RTX 5090 gave for them (`scripts/probes/cp.py`); and what the trace of a run shows of a
copy that is loaded before a wait has seen it complete.
-/

namespace PTX.Tests.Instructions.CpAsync

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- cp-async-ca-4
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .accepted := by decide +kernel
-- cp-async-ca-8
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.sum "s" (.int 8))], .brackets [.atom (.sum "g" (.int 8))], .atom (.imm (.int 8))])
    = .accepted := by decide +kernel
-- cp-async-ca-16
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- cp-async-cg-16
example : verdict (ins "cp" ["async", "cg", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- cp-async-cg-8
example : verdict (ins "cp" ["async", "cg", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 8))])
    = .invalid := by decide +kernel
-- cp-async-size-2
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 2))])
    = .invalid := by decide +kernel
-- cp-async-size-32
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 32))])
    = .invalid := by decide +kernel
-- cp-async-size-register
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cp-async-cta
example : verdict (ins "cp" ["async", "ca", "shared::cta", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .accepted := by decide +kernel
-- cp-async-cluster
example : verdict (ins "cp" ["async", "ca", "shared::cluster", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-registers
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "%d")], .brackets [.atom (.sum "%d" (.int 8))], .atom (.imm (.int 8))])
    = .accepted := by decide +kernel
-- cp-async-source-register
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "%d")], .atom (.imm (.int 4))])
    = .accepted := by decide +kernel
-- cp-async-no-cache
example : verdict (ins "cp" ["async", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-cv
example : verdict (ins "cp" ["async", "cv", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-global-to-global
example : verdict (ins "cp" ["async", "ca", "global", "global"] [.brackets [.atom (.ident "g")], .brackets [.atom (.sum "g" (.int 8))], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-shared-to-shared
example : verdict (ins "cp" ["async", "ca", "shared", "shared"] [.brackets [.atom (.ident "s")], .brackets [.atom (.sum "s" (.int 8))], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-shared-source
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.sum "s" (.int 8))], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-global-destination
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "g")], .brackets [.atom (.sum "g" (.int 8))], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-local-destination
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "l")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-const-source
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "c")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-no-size
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- cp-async-source-size: PART: a source size
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 8)), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- cp-async-source-size-constant: PART: a source size
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 8)), .atom (.imm (.int 3))])
    = .undefined := by decide +kernel
-- cp-async-ignore-source: PART: a predicate that the source is ignored
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 8)), .atom (.ident "%p")])
    = .undefined := by decide +kernel
-- cp-async-cache-policy: PART: a cache hint and a cache policy
example : verdict (ins "cp" ["async", "ca", "shared", "global", "L2::cache_hint"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4)), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- cp-async-prefetch: PART: a cache hint
example : verdict (ins "cp" ["async", "cg", "shared", "global", "L2::128B"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16))])
    = .undefined := by decide +kernel
-- cp-async-prefetch-twice
example : verdict (ins "cp" ["async", "cg", "shared", "global", "L2::128B", "L2::128B"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- cp-async-five-operands
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4)), .atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- cp-async-register-destination-operand
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.atom (.ident "%d"), .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-guard
example : verdict (ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))] (gd "%p"))
    = .accepted := by decide +kernel
-- cp-async-type
example : verdict (ins "cp" ["async", "ca", "shared", "global", "u32"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-commit
example : verdict (ins "cp" ["async", "commit_group"] [])
    = .accepted := by decide +kernel
-- cp-async-commit-operand
example : verdict (ins "cp" ["async", "commit_group"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- cp-async-wait-group
example : verdict (ins "cp" ["async", "wait_group"] [.atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- cp-async-wait-group-2
example : verdict (ins "cp" ["async", "wait_group"] [.atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- cp-async-wait-group-register
example : verdict (ins "cp" ["async", "wait_group"] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- cp-async-wait-group-no-operand
example : verdict (ins "cp" ["async", "wait_group"] [])
    = .invalid := by decide +kernel
-- cp-async-wait-group-negative: STRICTER: the number of groups is not negative
example : verdict (ins "cp" ["async", "wait_group"] [.atom (.imm (.un .neg (.int 1)))])
    = .invalid := by decide +kernel
-- cp-async-wait-all
example : verdict (ins "cp" ["async", "wait_all"] [])
    = .accepted := by decide +kernel
-- cp-async-wait-all-operand
example : verdict (ins "cp" ["async", "wait_all"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- cp-async-alone
example : verdict (ins "cp" ["async"] [])
    = .invalid := by decide +kernel
-- cp-no-async
example : verdict (ins "cp" ["ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))])
    = .invalid := by decide +kernel
-- cp-async-bulk: PART: a bulk copy to `.shared::cluster` (more under cp.async.bulk below)
example : verdict (ins "cp" ["async", "bulk", "shared::cluster", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 16))]])
    = .undefined := by decide +kernel
/-! ### `cp.async.bulk` -/

-- cp-bulk
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .accepted := by decide +kernel
-- cp-bulk-size-register
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.ident "%r"), .brackets [.atom (.sum "s" (.int 48))]])
    = .accepted := by decide +kernel
-- cp-bulk-size-b32
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.ident "%br"), .brackets [.atom (.sum "s" (.int 48))]])
    = .accepted := by decide +kernel
-- cp-bulk-size-u64
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.ident "%d"), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-size-8
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 8)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-size-max
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 1048560)), .brackets [.atom (.sum "s" (.int 48))]])
    = .accepted := by decide +kernel
-- cp-bulk-size-over
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 1048576)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-size-negative
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.un .neg (.int 16))), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-size-0
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 0)), .brackets [.atom (.sum "s" (.int 48))]])
    = .accepted := by decide +kernel
-- cp-bulk-registers
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "%d")], .brackets [.atom (.sum "%d" (.int 16))], .atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- cp-bulk-offsets
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.sum "s" (.int 16))], .brackets [.atom (.sum "g" (.int 32))], .atom (.imm (.int 32)), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- cp-bulk-guard
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]] (gd "%p"))
    = .accepted := by decide +kernel
-- cp-bulk-no-mbarrier
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- cp-bulk-no-size
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-five-operands
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- cp-bulk-destination-global
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "g")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-source-shared
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "s")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-mbarrier-global
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- cp-bulk-no-completion
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-shared
example : verdict (ins "cp" ["async", "bulk", "shared", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-cluster: PART: a bulk copy to `.shared::cluster`
example : verdict (ins "cp" ["async", "bulk", "shared::cluster", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "%d")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- cp-bulk-cluster-variable: PART: a bulk copy to `.shared::cluster`
example : verdict (ins "cp" ["async", "bulk", "shared::cluster", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .undefined := by decide +kernel
-- cp-bulk-to-global: PART: the bulk async-groups
example : verdict (ins "cp" ["async", "bulk", "global", "shared::cta", "bulk_group"] [.brackets [.atom (.ident "g")], .brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .undefined := by decide +kernel
-- cp-bulk-to-global-mbarrier
example : verdict (ins "cp" ["async", "bulk", "global", "shared::cta", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "g")], .brackets [.atom (.ident "s")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .invalid := by decide +kernel
-- cp-bulk-group-to-shared
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "bulk_group"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- cp-bulk-cache-hint: PART: a cache hint
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes", "L2::cache_hint"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))], .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- cp-bulk-ignore-oob: PART: `.ignore_oob`
example : verdict (ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes", "ignore_oob"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .atom (.imm (.int 1)), .atom (.imm (.int 2)), .brackets [.atom (.sum "s" (.int 48))]])
    = .undefined := by decide +kernel
-- cp-bulk-weak: PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "cp" ["async", "bulk", "weak", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]])
    = .undefined := by decide +kernel
-- cp-bulk-commit-group: PART: the bulk async-groups
example : verdict (ins "cp" ["async", "bulk", "commit_group"] [])
    = .undefined := by decide +kernel
-- cp-bulk-wait-group: PART: the bulk async-groups
example : verdict (ins "cp" ["async", "bulk", "wait_group"] [.atom (.imm (.int 0))])
    = .undefined := by decide +kernel
-- cp-reduce-bulk: PART: `cp.reduce.async.bulk`
example : verdict (ins "cp" ["reduce", "async", "bulk", "shared::cluster", "shared::cta", "mbarrier::complete_tx::bytes", "add", "u32"] [.brackets [.atom (.ident "%d")], .brackets [.atom (.ident "s")], .atom (.imm (.int 16)), .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel

/-! ### The instruction is a feature -/

example : (PTX.Instructions.CpAsync.features .commit,
    PTX.Instructions.CpAsync.features (.copy 4 (.var ⟨.module, 1, .shared⟩ 0)
      (.var ⟨.module, 0, .global⟩ 0) [PTX.Instructions.CpAsync.ctaFeature]))
    = ([⟨"cp.async"⟩], [⟨"cp.async"⟩, ⟨"cp.async with .shared::cta"⟩]) := by decide +kernel

/-! ### The groups of a thread -/

-- Three copies; the first two become a group, then the third; a wait for all but the most
-- recent group sees the first two complete, and a wait for all sees the third.
example :
    let c0 : Copies := {}
    let c1 := ((c0.initiate 0 8).initiate 8 8).commit
    let c2 := (c1.initiate 16 4).commit
    (c2.groups, c2.seen 1, (c2.await 1).groups, (c2.await 1).seen 0, c2.seen 2)
    = ([[1, 0], [2]], [1, 0], [[2]], [2], []) := by decide +kernel
-- A copy to bytes that a copy of the group being made writes clashes; one to other bytes,
-- or after a commit, does not.
example :
    let c := ({} : Copies).initiate 8 8
    (c.clashes 8 8, c.clashes 12 4, c.clashes 4 8, c.clashes 16 8, c.clashes 0 8,
      c.commit.clashes 8 8)
    = (true, true, true, false, false, false) := by decide +kernel

/-! ### Kernels

One thread, as in `scripts/probes/cp.py`, under the same names. The module has a `.global`
array `g` of 64 bytes that holds 1 to 64 and a `.shared` array `s` of 64 bytes that holds
0x55 in every byte. The registers are `%t` and `%v` (`.u32`) and `%p`, `%f` and `%z`
(`.pred`). Every kernel begins with

```
0  mov.u32 %t, %tid.x
1  setp.eq.u32 %p, %t, %t         // true
2  setp.ne.u32 %f, %t, %t         // false
3  setp.eq.u32 %z, %t, 0          // this is thread 0
```
-/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%t", reg u32 "%v", reg pred "%p", reg pred "%f", reg pred "%z"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "setp" ["eq", "u32"] [r "%p", r "%t", r "%t"],
   ins "setp" ["ne", "u32"] [r "%f", r "%t", r "%t"],
   ins "setp" ["eq", "u32"] [r "%z", r "%t", n 0]]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 64⟩, some ⟨0, 64⟩], funcVars := [[]],
    funcs := [0x80000000] }

/-- The module, and the machine at the start of a launch of one CTA of `threads`
threads. -/
def world (body : List Stmt) (threads : Nat) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var { var .global b8 "g" [some 64] with
        init := [.open] ++ (List.range 64).map (fun i => val (.int (i + 1))) ++ [.close] },
     .var (var .shared b8 "s" [some 64]),
     kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {},
        shared := [[⟨0, (List.replicate 64 (0x55 : BitVec 8)).toArray, true⟩]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- An address: a variable, with an offset. -/
def at_ (name : String) (off : Nat := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

/-- `cp.async.ca.shared.global [s+d], [g+a], size` -/
def cp (d a size : Nat) (g : Option Guard := none) (cache : String := "ca")
    (space : String := "shared") : Stmt :=
  ins "cp" ["async", cache, space, "global"] [at_ "s" d, at_ "g" a, n size] g

def commit : Stmt := ins "cp" ["async", "commit_group"] []
def waitGroup (k : Nat) : Stmt := ins "cp" ["async", "wait_group"] [n k]
def waitAll : Stmt := ins "cp" ["async", "wait_all"] []

/-- The instructions among statements. -/
def instructions (body : List Stmt) : Nat :=
  (body.filter fun st => match st with | .instr _ => true | _ => false).length

/-- The run of the kernel by one thread, as far as its `ret`: the state, or why it
stopped. -/
def run (body : List Stmt) : Option (Except Stop Exec) :=
  (world body 1).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m
      (List.replicate (prologue.length + instructions body + 1) ⟨0, 0⟩) ⟨M, []⟩

/-- The first 32 bytes of `s` at the end, as four words of 64 bits. -/
def words (body : List Stmt) : Option (List (Option Nat)) :=
  (run body).bind fun x => x.toOption.map fun s =>
    (List.range 4).map fun i =>
      (s.machine.shared? 0).bind fun mem => ((mem.load (8 * i) 8).toOption).map BitVec.toNat

def stop (body : List Stmt) : Option Stop :=
  (run body).bind fun x => match x with | .error e => some e | .ok _ => none

def fill : Nat := 0x5555555555555555

-- `ca 16`, `cg 16`
example : (words [cp 0 0 16, waitAll], words [cp 0 0 16 none "cg", waitAll])
    = (some [some 0x807060504030201, some 0x100f0e0d0c0b0a09, some fill, some fill],
       some [some 0x807060504030201, some 0x100f0e0d0c0b0a09, some fill, some fill]) := by
  decide +kernel
-- `ca 8`, `ca 4`, `shared::cta`
example : (words [cp 8 8 8, waitAll], words [cp 4 12 4, waitAll],
    words [cp 0 0 8 none "ca" "shared::cta", waitAll])
    = (some [some fill, some 0x100f0e0d0c0b0a09, some fill, some fill],
       some [some 0x100f0e0d55555555, some fill, some fill, some fill],
       some [some 0x807060504030201, some fill, some fill, some fill]) := by decide +kernel
-- `commit, wait 0`, `two groups, wait 0`, `wait all twice`
example : (words [cp 0 0 8, commit, waitGroup 0],
    words [cp 0 0 8, commit, cp 8 8 8, commit, waitGroup 0],
    words [cp 0 0 8, waitAll, cp 16 16 8, waitAll])
    = (some [some 0x807060504030201, some fill, some fill, some fill],
       some [some 0x807060504030201, some 0x100f0e0d0c0b0a09, some fill, some fill],
       some [some 0x807060504030201, some fill, some 0x1817161514131211, some fill]) := by
  decide +kernel
-- `nothing to wait for`, `guard false`
example : (words [waitGroup 0, waitAll, commit], words [cp 0 0 8 (gd "%f"), waitAll])
    = (some [some fill, some fill, some fill, some fill],
       some [some fill, some fill, some fill, some fill]) := by decide +kernel
-- `destination misaligned`, `source misaligned`: the access faults.
example : (stop [cp 2 0 4, waitAll], stop [cp 0 2 4, waitAll])
    = (some (.failed (.undefined (.fault .shared (.misaligned 2 4)))),
       some (.failed (.undefined (.fault .global (.misaligned 0x100002 4))))) := by
  decide +kernel
-- `same destination twice`: two copies of one group to the same bytes are undefined
-- behaviour; in two groups they are not, and the second is what is left.
example : (stop [cp 0 0 8, cp 0 8 8, waitAll], stop [cp 0 0 8, cp 4 8 4, waitAll],
    words [cp 0 0 8, commit, cp 0 8 8, waitAll])
    = (some (.failed (.undefined
        (.violated "two asynchronous copies of one group to the same location"))),
       some (.failed (.undefined
        (.violated "two asynchronous copies of one group to the same location"))),
       some [some 0x100f0e0d0c0b0a09, some fill, some fill, some fill]) := by decide +kernel
-- `no wait`, `two groups, wait 1`, `not committed, wait 0`: the step performs the copy
-- when it is initiated, so the bytes are there without a wait, as on the device. A
-- theorem may not use that: the traces below are not synchronized.
example : (words [cp 0 0 8], words [cp 0 0 8, commit, cp 8 8 8, commit, waitGroup 1],
    words [cp 0 0 8, waitGroup 0])
    = (some [some 0x807060504030201, some fill, some fill, some fill],
       some [some 0x807060504030201, some 0x100f0e0d0c0b0a09, some fill, some fill],
       some [some 0x807060504030201, some fill, some fill, some fill]) := by decide +kernel

/-! ### What the trace shows

The copy is an agent of its own in the trace (`PTXLean/Core/Trace/Basic.lean`): its load
and its store are after what the thread did before it initiated the copy, and before what
the thread does after a wait that saw the copy complete, and ordered with nothing else. So
a trace in which the destination is loaded, or the source stored to, before such a wait is
not synchronized. -/

/-- The trace of a schedule of the kernel with `threads` threads. -/
def traceOf (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (List Trace.Event) :=
  (world body threads).map fun (m, M) =>
    Trace.ofRun PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, []⟩

/-- Whether the trace of one thread that runs the kernel to its end is synchronized. -/
def ordered (body : List Stmt) : Option Bool :=
  (traceOf body 1 (List.replicate (prologue.length + instructions body + 1) 0)).map
    Trace.synchronized

def ldS (off : Nat := 0) (g : Option Guard := none) : Stmt :=
  ins "ld" ["shared", "u32"] [r "%v", at_ "s" off] g
def stG : Stmt := ins "st" ["global", "u32"] [at_ "g", r "%t"]

-- The events of a copy, a wait and a load: the copy is initiated and is number 0; its
-- load of four bytes of global memory and its store of four bytes of the shared memory
-- of the CTA are its own; the wait sees it complete; then the thread loads.
example : (traceOf [cp 0 0 4, waitAll, ldS] 1 (List.replicate 8 0)).map (·.drop 4)
    = some [.at ⟨0, 0⟩ 0 4, .initiate ⟨0, 0⟩ 0,
        .op ⟨⟨0, 0⟩, false, .global, 0x100000, 4, none, some 0, none, .generic, 0, false⟩,
        .op ⟨⟨0, 0⟩, true, .shared 0, 0, 4, none, some 0, none, .generic, 0, false⟩,
        .at ⟨0, 0⟩ 0 5, .observe ⟨0, 0⟩ [0],
        .at ⟨0, 0⟩ 0 6, .op ⟨⟨0, 0⟩, false, .shared 0, 0, 4, none, none, none, .generic, 0, false⟩,
        .at ⟨0, 0⟩ 0 7, .exit ⟨0, 0⟩] := by decide +kernel
-- A load of the destination after the wait: synchronized. Before it, or with no wait:
-- not. Bytes of `s` the copy does not write can be loaded at any time.
example : (ordered [cp 0 0 4, waitAll, ldS], ordered [cp 0 0 4, ldS, waitAll],
    ordered [cp 0 0 4, ldS], ordered [cp 0 0 4, ldS 4, waitAll])
    = (some true, some false, some false, some true) := by decide +kernel
-- A store to the source after the wait: synchronized. Before it: not.
example : (ordered [cp 0 0 4, waitAll, stG], ordered [cp 0 0 4, stG, waitAll])
    = (some true, some false) := by decide +kernel
-- A wait sees only the groups it waits for. Two groups and a wait for all but the most
-- recent: the copy of the first can be loaded, that of the second cannot. A copy that is
-- in no group is in none a wait sees.
example : (ordered [cp 0 0 4, commit, cp 8 8 4, commit, waitGroup 1, ldS],
    ordered [cp 0 0 4, commit, cp 8 8 4, commit, waitGroup 1, ldS 8],
    ordered [cp 0 0 4, waitGroup 0, ldS], ordered [cp 0 0 4, commit, waitGroup 0, ldS])
    = (some true, some false, some false, some true) := by decide +kernel

-- (Asked for in a review.) Two copies to the same bytes, in two groups: "there is no
-- ordering between two `cp.async` operations that are not synchronized with
-- `cp.async.wait_all` or `cp.async.wait_group`" (9.7.10.28.3.3). With one wait after
-- both they are not ordered; with the first waited for before the second is initiated
-- they are.
example : (ordered [cp 0 0 8, commit, cp 0 8 8, waitAll],
    ordered [cp 0 0 8, waitAll, cp 0 8 8, waitAll])
    = (some false, some true) := by decide +kernel

/-- Two threads. Thread 0 copies four bytes to `s` and makes a group of the copy; with
`waits` it waits for the group. Both come to a barrier. Then thread 1 loads the bytes.

```
4  @%z cp.async.ca.shared.global [s], [g], 4
5  @%z cp.async.commit_group
   @%z cp.async.wait_group 0          (with `waits`)
   bar.sync 0
   @!%z ld.shared.u32 %v, [s]
```
-/
def handOver (waits : Bool) : List Stmt :=
  [cp 0 0 4 (gd "%z"), ins "cp" ["async", "commit_group"] [] (gd "%z")] ++
    (if waits then [ins "cp" ["async", "wait_group"] [n 0] (gd "%z")] else []) ++
    [ins "bar" ["sync"] [n 0], ldS 0 (gd "%z" true)]

/-- Whether the trace of the two threads, each run to the barrier, the barrier, and each
run to its end, is synchronized and uniform. -/
def shows (waits : Bool) : Option (Bool × Bool) :=
  let k := prologue.length + instructions (handOver waits) - 1
  (traceOf (handOver waits) 2
    (List.replicate k 0 ++ List.replicate k 1 ++ [0] ++ [0, 0, 1, 1])).map fun tr =>
      (Trace.synchronized tr, Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩] tr)

-- (Asked for in a review.) A barrier carries the order of a copy to another thread only
-- when the thread that initiated the copy has seen it complete. Without the wait the load
-- of thread 1 is not ordered with the store of the copy, though the barrier is between
-- them; with it, it is.
example : (shows false, shows true) = (some (false, true), some (true, true)) := by
  decide +kernel

end PTX.Tests.Instructions.CpAsync
