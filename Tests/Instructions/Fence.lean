module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `membar` and `fence`

What the decoder of `PTXLean/Instructions/Fence.lean` says, with an example for each probe
on `membar` and `fence` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what each form is about; and
what a fence orders in a trace, on traces written by hand: one example for each rule of
`Trace.step` that has to do with the two proxies. Kernels with a fence, with what an RTX
5090 gave for them, are in `Tests/Instructions/Mbarrier.lean`, beside the copies they are
about.
-/

namespace PTX.Tests.Instructions.Fence

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- membar-cta
example : verdict (ins "membar" ["cta"] [])
    = .accepted := by decide +kernel
-- membar-gl
example : verdict (ins "membar" ["gl"] [])
    = .accepted := by decide +kernel
-- membar-sys
example : verdict (ins "membar" ["sys"] [])
    = .accepted := by decide +kernel
-- membar-cluster
example : verdict (ins "membar" ["cluster"] [])
    = .invalid := by decide +kernel
-- membar-gpu
example : verdict (ins "membar" ["gpu"] [])
    = .invalid := by decide +kernel
-- membar-no-level
example : verdict (ins "membar" [] [])
    = .invalid := by decide +kernel
-- membar-sc
example : verdict (ins "membar" ["sc", "cta"] [])
    = .invalid := by decide +kernel
-- membar-two-levels
example : verdict (ins "membar" ["cta", "cta"] [])
    = .invalid := by decide +kernel
-- membar-operand
example : verdict (ins "membar" ["cta"] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- membar-guard
example : verdict (ins "membar" ["gl"] [] (gd "%p"))
    = .accepted := by decide +kernel
-- membar-proxy-alias
example : verdict (ins "membar" ["proxy", "alias"] [])
    = .accepted := by decide +kernel
-- membar-proxy-async
example : verdict (ins "membar" ["proxy", "async"] [])
    = .invalid := by decide +kernel
-- membar-proxy-async-global
example : verdict (ins "membar" ["proxy", "async", "global"] [])
    = .invalid := by decide +kernel
-- membar-proxy
example : verdict (ins "membar" ["proxy"] [])
    = .invalid := by decide +kernel
-- membar-proxy-alias-scope
example : verdict (ins "membar" ["proxy", "alias", "cta"] [])
    = .invalid := by decide +kernel
-- fence-cta
example : verdict (ins "fence" ["cta"] [])
    = .accepted := by decide +kernel
-- fence-cluster
example : verdict (ins "fence" ["cluster"] [])
    = .accepted := by decide +kernel
-- fence-gpu
example : verdict (ins "fence" ["gpu"] [])
    = .accepted := by decide +kernel
-- fence-sys
example : verdict (ins "fence" ["sys"] [])
    = .accepted := by decide +kernel
-- fence-gl
example : verdict (ins "fence" ["gl"] [])
    = .invalid := by decide +kernel
-- fence-no-scope
example : verdict (ins "fence" [] [])
    = .invalid := by decide +kernel
-- fence-sc-no-scope
example : verdict (ins "fence" ["sc"] [])
    = .invalid := by decide +kernel
-- fence-sc-cta
example : verdict (ins "fence" ["sc", "cta"] [])
    = .accepted := by decide +kernel
-- fence-sc-cluster
example : verdict (ins "fence" ["sc", "cluster"] [])
    = .accepted := by decide +kernel
-- fence-sc-gpu
example : verdict (ins "fence" ["sc", "gpu"] [])
    = .accepted := by decide +kernel
-- fence-sc-sys
example : verdict (ins "fence" ["sc", "sys"] [])
    = .accepted := by decide +kernel
-- fence-acq-rel-cta
example : verdict (ins "fence" ["acq_rel", "cta"] [])
    = .accepted := by decide +kernel
-- fence-acq-rel-cluster
example : verdict (ins "fence" ["acq_rel", "cluster"] [])
    = .accepted := by decide +kernel
-- fence-acq-rel-gpu
example : verdict (ins "fence" ["acq_rel", "gpu"] [])
    = .accepted := by decide +kernel
-- fence-acq-rel-sys
example : verdict (ins "fence" ["acq_rel", "sys"] [])
    = .accepted := by decide +kernel
-- fence-acquire-cta
example : verdict (ins "fence" ["acquire", "cta"] [])
    = .accepted := by decide +kernel
-- fence-acquire-cluster
example : verdict (ins "fence" ["acquire", "cluster"] [])
    = .accepted := by decide +kernel
-- fence-acquire-gpu
example : verdict (ins "fence" ["acquire", "gpu"] [])
    = .accepted := by decide +kernel
-- fence-acquire-sys
example : verdict (ins "fence" ["acquire", "sys"] [])
    = .accepted := by decide +kernel
-- fence-release-cta
example : verdict (ins "fence" ["release", "cta"] [])
    = .accepted := by decide +kernel
-- fence-release-cluster
example : verdict (ins "fence" ["release", "cluster"] [])
    = .accepted := by decide +kernel
-- fence-release-gpu
example : verdict (ins "fence" ["release", "gpu"] [])
    = .accepted := by decide +kernel
-- fence-release-sys
example : verdict (ins "fence" ["release", "sys"] [])
    = .accepted := by decide +kernel
-- fence-relaxed
example : verdict (ins "fence" ["relaxed", "cta"] [])
    = .invalid := by decide +kernel
-- fence-scope-first: STRICTER: the syntax of the spec has the semantics before the scope
example : verdict (ins "fence" ["cta", "sc"] [])
    = .invalid := by decide +kernel
-- fence-two-scopes
example : verdict (ins "fence" ["sc", "cta", "cta"] [])
    = .invalid := by decide +kernel
-- fence-two-sems
example : verdict (ins "fence" ["sc", "acq_rel", "cta"] [])
    = .invalid := by decide +kernel
-- fence-operand
example : verdict (ins "fence" ["sc", "cta"] [.atom (.ident "%r")])
    = .invalid := by decide +kernel
-- fence-guard
example : verdict (ins "fence" ["sc", "cta"] [] (gd "%p"))
    = .accepted := by decide +kernel
-- fence-proxy-alias
example : verdict (ins "fence" ["proxy", "alias"] [])
    = .accepted := by decide +kernel
-- fence-proxy-async
example : verdict (ins "fence" ["proxy", "async"] [])
    = .accepted := by decide +kernel
-- fence-proxy-async-global
example : verdict (ins "fence" ["proxy", "async", "global"] [])
    = .accepted := by decide +kernel
-- fence-proxy-async-cta
example : verdict (ins "fence" ["proxy", "async", "shared::cta"] [])
    = .accepted := by decide +kernel
-- fence-proxy-async-cluster
example : verdict (ins "fence" ["proxy", "async", "shared::cluster"] [])
    = .accepted := by decide +kernel
-- fence-proxy-async-shared
example : verdict (ins "fence" ["proxy", "async", "shared"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-local
example : verdict (ins "fence" ["proxy", "async", "local"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-const
example : verdict (ins "fence" ["proxy", "async", "const"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-guard
example : verdict (ins "fence" ["proxy", "async"] [] (gd "%p"))
    = .accepted := by decide +kernel
-- fence-proxy
example : verdict (ins "fence" ["proxy"] [])
    = .invalid := by decide +kernel
-- fence-proxy-generic
example : verdict (ins "fence" ["proxy", "generic"] [])
    = .invalid := by decide +kernel
-- fence-proxy-tensormap
example : verdict (ins "fence" ["proxy", "tensormap"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-scope
example : verdict (ins "fence" ["proxy", "async", "cta"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-sem
example : verdict (ins "fence" ["proxy", "async", "sc", "cta"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-twice
example : verdict (ins "fence" ["proxy", "async", "global", "global"] [])
    = .invalid := by decide +kernel
-- fence-proxy-async-release
example : verdict (ins "fence" ["proxy", "async", "release", "sys"] [])
    = .invalid := by decide +kernel
-- fence-proxy-alias-sc
example : verdict (ins "fence" ["proxy", "alias", "sc", "cta"] [])
    = .invalid := by decide +kernel
-- fence-proxy-alias-scope
example : verdict (ins "fence" ["proxy", "alias", "cta"] [])
    = .invalid := by decide +kernel
-- fence-proxy-alias-release: PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "fence" ["proxy", "alias", "release", "sys"] [])
    = .undefined := by decide +kernel
-- fence-proxy-alias-acquire: PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "fence" ["proxy", "alias", "acquire", "sys"] [])
    = .undefined := by decide +kernel
-- fence-mbarrier-init: PART: a fence that is restricted to `mbarrier.init`
example : verdict (ins "fence" ["mbarrier_init", "release", "cluster"] [])
    = .undefined := by decide +kernel
-- fence-mbarrier-init-cta
example : verdict (ins "fence" ["mbarrier_init", "release", "cta"] [])
    = .invalid := by decide +kernel
-- fence-mbarrier-init-acquire
example : verdict (ins "fence" ["mbarrier_init", "acquire", "cluster"] [])
    = .invalid := by decide +kernel
-- fence-mbarrier-init-no-sem
example : verdict (ins "fence" ["mbarrier_init", "cluster"] [])
    = .invalid := by decide +kernel
-- fence-sync-restrict-acquire: PART: a fence with `.sync_restrict`
example : verdict (ins "fence" ["acquire", "sync_restrict::shared::cluster", "cluster"] [])
    = .undefined := by decide +kernel
-- fence-sync-restrict-release: PART: a fence with `.sync_restrict`
example : verdict (ins "fence" ["release", "sync_restrict::shared::cta", "cluster"] [])
    = .undefined := by decide +kernel
-- fence-sync-restrict-release-cluster
example : verdict (ins "fence" ["release", "sync_restrict::shared::cluster", "cluster"] [])
    = .invalid := by decide +kernel
-- fence-sync-restrict-acquire-cta
example : verdict (ins "fence" ["acquire", "sync_restrict::shared::cta", "cluster"] [])
    = .invalid := by decide +kernel
-- fence-sync-restrict-scope
example : verdict (ins "fence" ["release", "sync_restrict::shared::cta", "cta"] [])
    = .invalid := by decide +kernel
-- fence-sync-restrict-first: STRICTER: the syntax of the spec has `.sync_restrict` after the semantics
example : verdict (ins "fence" ["sync_restrict::shared::cta", "release", "cluster"] [])
    = .invalid := by decide +kernel
-- fence-tensormap-release: PART: the tensormap proxy
example : verdict (ins "fence" ["proxy", "tensormap::generic", "release", "gpu"] [])
    = .undefined := by decide +kernel
-- fence-tensormap-release-cta: PART: the tensormap proxy
example : verdict (ins "fence" ["proxy", "tensormap::generic", "release", "cta"] [])
    = .undefined := by decide +kernel
-- fence-tensormap-release-no-scope
example : verdict (ins "fence" ["proxy", "tensormap::generic", "release"] [])
    = .invalid := by decide +kernel
-- fence-tensormap-acquire: PART: the tensormap proxy
example : verdict (ins "fence" ["proxy", "tensormap::generic", "acquire", "gpu"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 128))])
    = .undefined := by decide +kernel
-- fence-tensormap-acquire-var: PART: the tensormap proxy
example : verdict (ins "fence" ["proxy", "tensormap::generic", "acquire", "gpu"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))])
    = .undefined := by decide +kernel
-- fence-tensormap-acquire-64
example : verdict (ins "fence" ["proxy", "tensormap::generic", "acquire", "gpu"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 64))])
    = .invalid := by decide +kernel
-- fence-tensormap-acquire-register
example : verdict (ins "fence" ["proxy", "tensormap::generic", "acquire", "gpu"] [.brackets [.atom (.ident "%d")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- fence-tensormap-acquire-no-operand
example : verdict (ins "fence" ["proxy", "tensormap::generic", "acquire", "gpu"] [])
    = .invalid := by decide +kernel
-- fence-tensormap-release-operand
example : verdict (ins "fence" ["proxy", "tensormap::generic", "release", "gpu"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 128))])
    = .invalid := by decide +kernel
-- fence-tensormap-sc
example : verdict (ins "fence" ["proxy", "tensormap::generic", "sc", "gpu"] [])
    = .invalid := by decide +kernel
-- fence-tensormap-reversed
example : verdict (ins "fence" ["proxy", "generic::tensormap", "release", "gpu"] [])
    = .invalid := by decide +kernel
-- fence-async-generic-acquire: PART: a proxy fence in one direction, with `.sync_restrict`
example : verdict (ins "fence" ["proxy", "async::generic", "acquire", "sync_restrict::shared::cluster", "cluster"] [])
    = .undefined := by decide +kernel
-- fence-async-generic-release: PART: a proxy fence in one direction, with `.sync_restrict`
example : verdict (ins "fence" ["proxy", "async::generic", "release", "sync_restrict::shared::cta", "cluster"] [])
    = .undefined := by decide +kernel
-- fence-async-generic-plain
example : verdict (ins "fence" ["proxy", "async::generic", "release", "cluster"] [])
    = .invalid := by decide +kernel
-- fence-async-generic-read: PART: in the spec from PTX 9.4; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "fence" ["proxy", "async::generic", "release", "sync_restrict::shared::cluster::read", "cluster"] [])
    = .undefined := by decide +kernel
-- fence-fabric: PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "fence" ["proxy", "generic::fabric", "alias", "release", "sys"] [])
    = .undefined := by decide +kernel
-- fence-alias-read: PART: in the spec from PTX 9.5; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "fence" ["alias", "sync_restrict::read", "release", "sys"] [])
    = .undefined := by decide +kernel

/-! ### What a form is about

`membar` is `fence.sc`, and its level `.gl` the scope `.gpu`; a `fence` without semantics
is `fence.acq_rel`; `.shared::cta` and `.shared::cluster` are both the shared memory. -/

/-- What the instruction with these modifiers is about, and the features it names. -/
def about (opcode : String) (mods : List String) : Option (PTX.Fence × List String) :=
  (PTX.Instructions.Fence.decode { opcode, mods }).toOption.map fun f =>
    (f.what, f.needs.map (·.name))

example : about "membar" ["cta"] = some (.memory .sc .cta, ["membar"]) := by decide +kernel
example : about "membar" ["gl"] = some (.memory .sc .gpu, ["membar"]) := by decide +kernel
example : about "membar" ["sys"] = some (.memory .sc .sys, ["membar.sys"]) := by decide +kernel
example : about "membar" ["proxy", "alias"] = some (.alias, ["membar.proxy"]) := by
  decide +kernel
example : about "fence" ["gpu"] = some (.memory .acqRel .gpu, ["fence"]) := by decide +kernel
example : about "fence" ["sc", "sys"] = some (.memory .sc .sys, ["fence"]) := by decide +kernel
example : about "fence" ["acq_rel", "cluster"]
    = some (.memory .acqRel .cluster, ["fence", "fence with the scope .cluster"]) := by
  decide +kernel
example : about "fence" ["release", "cluster"]
    = some (.memory .release .cluster,
        ["fence", "fence with .acquire or .release", "fence with the scope .cluster"]) := by
  decide +kernel
example : about "fence" ["acquire", "cta"]
    = some (.memory .acquire .cta, ["fence", "fence with .acquire or .release"]) := by
  decide +kernel
example : about "fence" ["proxy", "alias"] = some (.alias, ["fence.proxy"]) := by decide +kernel
example : about "fence" ["proxy", "async"] = some (.async none, ["fence.proxy.async"]) := by
  decide +kernel
example : about "fence" ["proxy", "async", "global"]
    = some (.async (some .global), ["fence.proxy.async"]) := by decide +kernel
example : about "fence" ["proxy", "async", "shared::cta"]
    = some (.async (some .shared), ["fence.proxy.async"]) := by decide +kernel
example : about "fence" ["proxy", "async", "shared::cluster"]
    = some (.asyncCluster, ["fence.proxy.async"]) := by decide +kernel

/-! ### What a fence orders

Traces written by hand, of threads of one CTA. `buf` is 16 bytes of its shared memory. A
thread loads or stores the first word with an instruction of its own (the generic proxy);
a bulk copy stores all of it (the asynchronous proxy). -/

open Trace

def t (j : Nat) : ThreadId := ⟨0, j⟩

/-- Thread `j` loads the first word of `buf`. -/
def rd (j : Nat) : Event := .op ⟨t j, false, .shared 0, 32, 8, none, none, none, .generic, 0, false⟩
/-- Thread `j` stores the first word of `buf`. -/
def wr (j : Nat) : Event := .op ⟨t j, true, .shared 0, 32, 8, none, none, none, .generic, 0, false⟩
/-- Copy `k` of thread `j` stores `buf`. -/
def fill (j k : Nat) : Event := .op ⟨t j, true, .shared 0, 32, 16, none, some k, none, .async, 0, false⟩
/-- Thread `j` stores a word of global memory, and copy `k` of thread `j` loads it. -/
def gwr (j : Nat) : Event := .op ⟨t j, true, .global, 64, 8, none, none, none, .generic, 0, false⟩
def grd (j k : Nat) : Event := .op ⟨t j, false, .global, 64, 16, none, some k, none, .async, 0, false⟩
/-- Thread `j` executes `fence.proxy.async`. -/
def fence (j : Nat) (space : Option StateSpace := none) : Event := .fence (t j) (.async space) 0
/-- A barrier completes for threads 0 and 1. -/
def meet : List Event :=
  [.arrive (t 0) 0 false, .arrive (t 1) 0 false, .barrier 0 0 [t 0, t 1] false [t 0, t 1]]
/-- Phase `n` of an `mbarrier` object of the CTA; `other` for a second object. -/
def ph (n : Nat) (other : Bool := false) : Phase := ⟨0, if other then 8 else 0, 0, n⟩

-- A thread reads the buffer and fills it again: the load is before the copy only with
-- the fence between them.
example : synchronized [rd 0, fence 0, .issue (t 0) 0, fill 0 0] = true := by decide +kernel
example : synchronized [rd 0, .issue (t 0) 0, fill 0 0] = false := by decide +kernel
-- A fence before the load orders nothing of it.
example : synchronized [fence 0, rd 0, .issue (t 0) 0, fill 0 0] = false := by decide +kernel
-- The same for a store to the buffer before the copy.
example : synchronized [wr 0, fence 0, .issue (t 0) 0, fill 0 0] = true := by decide +kernel
example : synchronized [wr 0, .issue (t 0) 0, fill 0 0] = false := by decide +kernel

-- The fence has to cover the memory: without a state space it covers all, with
-- `.shared` the shared memory of the CTA of the thread, with `.global` global memory.
example : synchronized [rd 0, fence 0 (some .shared), .issue (t 0) 0, fill 0 0] = true := by
  decide +kernel
example : synchronized [rd 0, fence 0 (some .global), .issue (t 0) 0, fill 0 0] = false := by
  decide +kernel
example : synchronized [gwr 0, fence 0 (some .global), .issue (t 0) 0, grd 0 0] = true := by
  decide +kernel
example : synchronized [gwr 0, fence 0 (some .shared), .issue (t 0) 0, grd 0 0] = false := by
  decide +kernel
example : synchronized [gwr 0, .issue (t 0) 0, grd 0 0] = false := by decide +kernel
-- No other fence does it: not one for aliases, and not a memory fence.
example : synchronized [rd 0, .fence (t 0) .alias 0, .issue (t 0) 0, fill 0 0] = false := by
  decide +kernel
example : synchronized [rd 0, .fence (t 0) (.memory .sc .sys) 0, .issue (t 0) 0, fill 0 0]
    = false := by decide +kernel

-- Thread 1 reads, and thread 0 fills. Thread 1 executes the fence and the two meet at a
-- barrier; or they meet and thread 0 executes it. Both are a fence on the way from the
-- load to the copy.
example : synchronized ([rd 1, fence 1] ++ meet ++ [.issue (t 0) 0, fill 0 0]) = true := by
  decide +kernel
example : synchronized ([rd 1] ++ meet ++ [fence 0, .issue (t 0) 0, fill 0 0]) = true := by
  decide +kernel
-- A fence of thread 0 before they meet is not after the load, and a barrier alone is no
-- fence; nor is a fence of thread 1 that thread 0 is not after.
example : synchronized ([rd 1, fence 0] ++ meet ++ [.issue (t 0) 0, fill 0 0]) = false := by
  decide +kernel
example : synchronized ([rd 1] ++ meet ++ [.issue (t 0) 0, fill 0 0]) = false := by decide +kernel
example : synchronized [rd 1, fence 1, .issue (t 0) 0, fill 0 0] = false := by decide +kernel
-- The way can go through a phase of an `mbarrier`: thread 1 arrives with release
-- semantics after its fence, and thread 0 is answered yes for that phase.
example : synchronized [rd 1, fence 1, .release (t 1) (ph 0 true) false, .acquire (t 0) (ph 0 true),
    .issue (t 0) 0, fill 0 0] = true := by decide +kernel
example : synchronized [rd 1, .release (t 1) (ph 0 true) false, .acquire (t 0) (ph 0 true),
    .issue (t 0) 0, fill 0 0] = false := by decide +kernel

-- In the other direction no fence is asked for: the completion of a copy is one. Copy 0
-- of thread 0 fills the buffer, its completion lands in phase 0, and a thread that is
-- answered yes for that phase reads.
example : synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0), .acquire (t 1) (ph 0),
    rd 1] = true := by decide +kernel
example : synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0), rd 1] = false := by
  decide +kernel

-- **The completion of a copy carries that copy only.** Thread 0 fills the buffer twice,
-- having seen the first copy complete; the two copies are ordered. Thread 1 waits for the
-- second only: it is after the second copy, and not after the first by that. It is when
-- it has waited for the first too.
example : synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0), .acquire (t 0) (ph 0),
    .issue (t 0) 1, fill 0 1] = true := by decide +kernel
example : synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0), .acquire (t 0) (ph 0),
    .issue (t 0) 1, fill 0 1, .deliver (t 0) 1 (ph 1), .acquire (t 1) (ph 1), rd 1] = false := by
  decide +kernel
example : synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0), .acquire (t 0) (ph 0),
    .acquire (t 1) (ph 0), .issue (t 0) 1, fill 0 1, .deliver (t 0) 1 (ph 1),
    .acquire (t 1) (ph 1), rd 1] = true := by decide +kernel
-- Nor does it carry what its thread did before, with a fence or without: thread 0
-- stores a word, executes the fence and starts a copy of something else; thread 2, which
-- is answered yes for the phase of that copy, loads the word.
example : synchronized [gwr 0, fence 0, .issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0),
    .acquire (t 2) (ph 0), .op ⟨t 2, false, .global, 64, 8, none, none, none, .generic, 0, false⟩] = false := by
  decide +kernel

-- **A copy that completed in an earlier phase** (9.7.15.16.19, third point). The
-- completion of copy 0 of thread 0 lands in phase 0. Thread 0 arrives at the object with
-- release semantics in phase 1, and thread 1, which is answered yes for phase 1 and has
-- not waited for phase 0, reads: it is after the copy.
example : synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0),
    .release (t 0) (ph 1) false, .acquire (t 1) (ph 1), rd 1] = true := by decide +kernel
-- It is not if the arrival is that of `mbarrier.arrive_drop`; if it is at another object;
-- if another thread arrives and not the one that started the copy; or if the completion
-- is delivered after the arrival, in a later phase: the copy may be in flight then.
example : (synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0),
      .release (t 0) (ph 1) true, .acquire (t 1) (ph 1), rd 1],
    synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0),
      .release (t 0) (ph 1 true) false, .acquire (t 1) (ph 1 true), rd 1],
    synchronized [.issue (t 0) 0, fill 0 0, .deliver (t 0) 0 (ph 0),
      .release (t 2) (ph 1) false, .acquire (t 1) (ph 1), rd 1],
    synchronized [.issue (t 0) 0, fill 0 0, .release (t 0) (ph 1) false,
      .deliver (t 0) 0 (ph 2), .acquire (t 1) (ph 1), rd 1])
    = (false, false, false, false) := by decide +kernel
-- Delivered after the arrival in the same phase, the delivery orders it, as before.
example : synchronized [.issue (t 0) 0, fill 0 0, .release (t 0) (ph 1) false,
    .deliver (t 0) 0 (ph 1), .acquire (t 1) (ph 1), rd 1] = true := by decide +kernel
-- A copy of `cp.async` is in the generic proxy, and the rule is not for it: the arrival
-- the system performs for it was delivered in phase 0, and the later arrival of its
-- thread does not put it before phase 1.
example : synchronized [.initiate (t 0) 0,
    .op ⟨t 0, true, .shared 0, 32, 16, none, some 0, none, .generic, 0, false⟩, .deliver (t 0) 0 (ph 0),
    .release (t 0) (ph 1) false, .acquire (t 1) (ph 1), rd 1] = false := by decide +kernel

/-! ### Which operations are strong

A load or a store that names a synchronization is a strong operation, as an atomic
operation is. Two operations that are strong, each with a scope that includes the thread
of the other, through the same proxy and on the same bytes, are morally strong relative
to each other, and no data race (8.7.1); they are not ordered by that. -/

/-- A store of thread `j` of CTA `c` to a word of global memory, with what it names. -/
def gst (c j : Nat) (sync : Option Sync) (size : Nat := 4) (proxy : Proxy := .generic)
    (cluster : Nat := 0) : Event :=
  .op ⟨⟨c, j⟩, true, .global, 64, size, none, none, sync, proxy, cluster, false⟩
/-- A load of thread `j` of CTA `c` of that word. -/
def gld (c j : Nat) (sync : Option Sync) (cluster : Nat := 0) : Event :=
  .op ⟨⟨c, j⟩, false, .global, 64, 4, none, none, sync, .generic, cluster, false⟩

-- Two weak accesses of two threads race. With `.relaxed.gpu` on both they do not, and
-- they are not synchronized.
example : (raceFree [gst 0 0 none, gld 0 1 none], raceFree [gst 0 0 (some {}), gld 0 1 (some {})],
    synchronized [gst 0 0 (some {}), gld 0 1 (some {})]) = (false, true, false) := by
  decide +kernel
-- One strong and one weak access race.
example : raceFree [gst 0 0 (some {}), gld 0 1 none] = false := by decide +kernel
-- A scope that does not include the other thread: `.cta`, and the threads are of two
-- CTAs. Within one CTA it does.
example : (raceFree [gst 0 0 (some { scope := .cta }), gld 1 0 (some { scope := .cta })],
    raceFree [gst 0 0 (some { scope := .cta }), gld 0 1 (some { scope := .cta })],
    raceFree [gst 0 0 (some { scope := .sys }), gld 1 0 (some { order := .acquire, scope := .gpu })])
    = (false, true, true) := by decide +kernel
-- They have to overlap completely, and to be of one proxy.
example : (raceFree [gst 0 0 (some {}) 8, gld 0 1 (some {})],
    raceFree [gst 0 0 (some {}) 4 .async, gld 0 1 (some {})]) = (false, false) := by
  decide +kernel
-- A strong load beside an atomic operation on the word: the store of the atomic
-- operation says what the operation names (`Access.atomic`).
example : raceFree [.op ⟨⟨0, 0⟩, true, .global, 64, 4, some {}, none, none, .generic, 0, false⟩,
    gld 0 1 (some { order := .acquire })] = true := by decide +kernel

-- The scope `.cluster` includes the threads of the cluster: two CTAs of one cluster, and
-- two CTAs of two clusters.
example : (raceFree [gst 0 0 (some { scope := .cluster }), gld 1 0 (some { scope := .cluster })],
    raceFree [gst 0 0 (some { scope := .cluster }),
      gld 2 0 (some { scope := .cluster }) (cluster := 1)]) = (true, false) := by decide +kernel

/-! ### A proxy fence for the shared memory of the cluster

`fence.proxy.async.shared::cluster` covers the shared memory of every CTA of the cluster
of the thread; with `.shared::cta` only that of its own CTA. Thread 0 of CTA 0 loads a
word of the shared memory of CTA 1, and a copy of it stores there. -/

def rdPeer : Event := .op ⟨t 0, false, .shared 1, 32, 8, none, none, none, .generic, 0, false⟩
def fillPeer : Event := .op ⟨t 0, true, .shared 1, 32, 16, none, some 0, none, .async, 0, false⟩

example : synchronized [rdPeer, .fence (t 0) .asyncCluster 0, .issue (t 0) 0, fillPeer] = true := by
  decide +kernel
example : synchronized [rdPeer, fence 0 (some .shared), .issue (t 0) 0, fillPeer] = false := by
  decide +kernel
-- Its own shared memory is of the cluster too; global memory is not.
example : synchronized [rd 0, .fence (t 0) .asyncCluster 0, .issue (t 0) 0, fill 0 0] = true := by
  decide +kernel
example : synchronized [gwr 0, .fence (t 0) .asyncCluster 0, .issue (t 0) 0, grd 0 0] = false := by
  decide +kernel

/-! ### The Fence-SC order

"A `fence.sc` operation X synchronizes with a `fence.sc` operation Y if X precedes Y in
the Fence-SC order", which relates every two that are morally strong. `d` is a word of
global memory that threads store and load without a synchronization. -/

/-- A store or a load of thread `j` of CTA `c` to the word `d`, weak. -/
def dst (c j : Nat) : Event := .op ⟨⟨c, j⟩, true, .global, 256, 4, none, none, none, .generic, 0, false⟩
def dld (c j : Nat) (cluster : Nat := 0) : Event :=
  .op ⟨⟨c, j⟩, false, .global, 256, 4, none, none, none, .generic, cluster, false⟩
/-- `fence.sc` of thread `j` of CTA `c`, with a scope. -/
def sc (c j : Nat) (scope : MemScope := .gpu) (cluster : Nat := 0) : Event :=
  .fence ⟨c, j⟩ (.memory .sc scope) cluster

-- A store, a fence; a fence of another thread, a load.
example : synchronized [dst 0 0, sc 0 0, sc 0 1, dld 0 1] = true := by decide +kernel
-- Not without one of the two fences, and not with the fences the other way round.
example : (synchronized [dst 0 0, sc 0 1, dld 0 1], synchronized [dst 0 0, sc 0 0, dld 0 1],
    synchronized [sc 0 1, dst 0 0, sc 0 0, dld 0 1]) = (false, false, false) := by decide +kernel
-- Each fence has to have a scope that includes the thread of the other.
example : (synchronized [dst 0 0, sc 0 0 .cta, sc 1 0 .gpu, dld 1 0],
    synchronized [dst 0 0, sc 0 0 .cluster, sc 1 0 .cluster, dld 1 0],
    synchronized [dst 0 0, sc 0 0 .cluster, sc 2 0 .cluster 1, dld 2 0 1])
    = (false, true, false) := by decide +kernel
-- The order is transitive, through a fence of a third thread.
example : synchronized [dst 0 0, sc 0 0 .cta, sc 0 1 .gpu, sc 1 0 .gpu, dld 1 0] = true := by
  decide +kernel
-- A fence that is not `fence.sc` is not in the order.
example : synchronized [dst 0 0, .fence ⟨0, 0⟩ (.memory .acqRel .gpu) 0,
    .fence ⟨0, 1⟩ (.memory .acqRel .gpu) 0, dld 0 1] = false := by decide +kernel

/-! ### Release and acquire patterns (8.8)

`f` and `g` are words of global memory that threads store and load with a
synchronization; `d` is as before. A release pattern on `f` of one thread and an acquire
pattern on `f` of another that observes it order what the first did before with what the
second does after. The operations on `f` themselves are morally strong and not ordered,
so the traces are race free and not synchronized.

The patterns are about instructions: what a release pattern carries is what came "before
the first instruction in that pattern", and an acquire pattern is for what comes "after
the last instruction". So the traces here say where a thread begins an instruction
(`steps`: each operation and each fence is one). -/

/-- Each operation and each fence is an instruction of its own. -/
def steps (es : List Event) : List Event :=
  es.flatMap fun e =>
    match e with
    | .op o        => [.at o.id 0 0, e]
    | .fence j _ _ => [.at j 0 0, e]
    | _            => [e]

/-- A store and a load of thread `j` of CTA `c` to four bytes at `a` of global memory
(`f` by default), with what they name. -/
def fst (c j : Nat) (sync : Option Sync) (a : Nat := 128) : Event :=
  .op ⟨⟨c, j⟩, true, .global, a, 4, none, none, sync, .generic, 0, false⟩
def fld (c j : Nat) (sync : Option Sync) (a : Nat := 128) : Event :=
  .op ⟨⟨c, j⟩, false, .global, a, 4, none, none, sync, .generic, 0, false⟩
def rel : Option Sync := some { order := .release }
def acq : Option Sync := some { order := .acquire }
def rlx : Option Sync := some {}
/-- A memory fence of thread `j` of CTA `c`. -/
def mf (c j : Nat) (order : FenceOrder) (scope : MemScope := .gpu) : Event :=
  .fence ⟨c, j⟩ (.memory order scope) 0

-- `st.release` and `ld.acquire`: the store to `d` before the one is before the load of
-- `d` after the other.
example : (raceFree (steps [dst 0 0, fst 0 0 rel, fld 0 1 acq, dld 0 1]),
    synchronized (steps [dst 0 0, fst 0 0 rel, fld 0 1 acq, dld 0 1])) = (true, false) := by
  decide +kernel
-- Not with `.relaxed` on either side, not with a weak load, and not where the load of `f`
-- comes before the store.
example : [raceFree (steps [dst 0 0, fst 0 0 rlx, fld 0 1 acq, dld 0 1]),
    raceFree (steps [dst 0 0, fst 0 0 rel, fld 0 1 rlx, dld 0 1]),
    raceFree (steps [dst 0 0, fst 0 0 rel, fld 0 1 none, dld 0 1]),
    raceFree (steps [dst 0 0, fld 0 1 acq, fst 0 0 rel, dld 0 1])]
    = [false, false, false, false] := by decide +kernel
-- What the thread stores to `d` after its release is not carried.
example : raceFree (steps [fst 0 0 rel, dst 0 0, fld 0 1 acq, dld 0 1]) = false := by
  decide +kernel
-- A release fence and a strong store; a strong load and an acquire fence.
example : raceFree (steps
    [dst 0 0, mf 0 0 .release, fst 0 0 rlx, fld 0 1 rlx, mf 0 1 .acquire, dld 0 1])
    = true := by decide +kernel
example : [raceFree (steps [dst 0 0, fst 0 0 rlx, fld 0 1 rlx, mf 0 1 .acquire, dld 0 1]),
    raceFree (steps [dst 0 0, mf 0 0 .release, fst 0 0 rlx, fld 0 1 rlx, dld 0 1]),
    raceFree (steps
      [dst 0 0, mf 0 0 .acquire, fst 0 0 rlx, fld 0 1 rlx, mf 0 1 .release, dld 0 1])]
    = [false, false, false] := by decide +kernel
-- `fence.acq_rel` is both.
example : raceFree (steps
    [dst 0 0, mf 0 0 .acqRel, fst 0 0 rlx, fld 0 1 rlx, mf 0 1 .acqRel, dld 0 1])
    = true := by decide +kernel
-- The fence comes before the store, and after the load.
example : [raceFree (steps
      [dst 0 0, fst 0 0 rlx, mf 0 0 .release, fld 0 1 rlx, mf 0 1 .acquire, dld 0 1]),
    raceFree (steps
      [dst 0 0, mf 0 0 .release, fst 0 0 rlx, mf 0 1 .acquire, fld 0 1 rlx, dld 0 1])]
    = [false, false] := by decide +kernel
-- The fence can be far before the store, and of two release fences each begins a
-- pattern: one with the scope `.gpu` and then one with `.cta`, and a thread of another
-- CTA acquires (found in a review: only the last fence was taken).
example : raceFree (steps
    [dst 0 0, mf 0 0 .release .gpu, mf 0 0 .release .cta, fst 0 0 rlx, fld 1 0 acq, dld 1 0])
    = true := by decide +kernel
-- The load has to observe the store of the pattern: a store of a third thread between
-- them takes it away.
example : raceFree (steps [dst 0 0, fst 0 0 rel, fst 0 2 rlx, fld 0 1 acq, dld 0 1]) = false := by
  decide +kernel
-- A release operation and then a strong store of the same thread to the word are one
-- pattern, also with a store of another thread between the two.
example : (raceFree (steps [dst 0 0, fst 0 0 rel, fst 0 0 rlx, fld 0 1 acq, dld 0 1]),
    raceFree (steps [dst 0 0, fst 0 0 rel, fst 0 2 rlx, fst 0 0 rlx, fld 0 1 acq, dld 0 1]))
    = (true, true) := by decide +kernel
-- That pattern carries what came before its first instruction, and the release store is
-- that instruction: it is not before what the other thread does to the word later (found
-- in a review).
example : raceFree (steps [fst 0 0 rel, fst 0 0 rlx, fld 0 1 acq, fst 0 1 none]) = false := by
  decide +kernel
-- A strong load that observed the store, and then an acquire operation on the word,
-- whatever that one reads.
example : raceFree (steps
    [dst 0 0, fst 0 0 rel, fld 0 1 rlx, fst 0 1 rlx, fld 0 1 acq, dld 0 1])
    = true := by decide +kernel
-- The first operation of the one pattern and the last of the other have to be morally
-- strong: a release fence with the scope `.cta`, and a thread of another CTA.
example : (raceFree (steps [dst 0 0, mf 0 0 .release .cta, fst 0 0 rlx, fld 1 0 acq, dld 1 0]),
    raceFree (steps [dst 0 0, mf 0 0 .release .cta, fst 0 0 rlx, fld 0 1 acq, dld 0 1]))
    = (false, true) := by decide +kernel

/-- An atomic operation of thread `j` of CTA `c` on `f`: one instruction, a load and a
store, with what it names. -/
def atomF (c j : Nat) (order : MemOrder) : List Event :=
  [.at ⟨c, j⟩ 0 0,
   .op ⟨⟨c, j⟩, false, .global, 128, 4, some { order }, none, none, .generic, 0, false⟩,
   .op ⟨⟨c, j⟩, true, .global, 128, 4, some { order }, none, none, .generic, 0, false⟩]

-- Through a thread between: thread 1 acquires and releases with one atomic operation
-- (`atom.acq_rel`), and thread 2 acquires from it.
example : raceFree (steps [dst 0 0, fst 0 0 rel] ++ atomF 0 1 .acqRel ++
    steps [fld 0 2 acq, dld 0 2]) = true := by decide +kernel
example : raceFree (steps [dst 0 0, fst 0 0 rlx] ++ atomF 0 1 .acqRel ++
    steps [fld 0 2 acq, dld 0 2]) = false := by decide +kernel
-- An acquire is for what comes after its instruction: the store of an `atom.acquire` is
-- not after what its load acquired (found in a review). Thread 0 loads `d` without a
-- synchronization and then releases on `f` with an atomic operation; thread 1 acquires
-- with an atomic operation on `f` and stores `d` in its next instruction: ordered. Where
-- the weak load of thread 0 is of `f` itself, the store of the acquiring atomic
-- operation is beside it.
example : (raceFree (steps [dld 0 0] ++ atomF 0 0 .release ++ atomF 0 1 .acquire ++
      steps [dst 0 1]),
    raceFree (steps [fld 0 0 none] ++ atomF 0 0 .release ++ atomF 0 1 .acquire))
    = (true, false) := by decide +kernel
-- What is not here: a strong store that another thread reads is before what that thread
-- does to the same word afterwards (8.9.5), without any pattern. So a release store is
-- not ordered with a weak store of the thread that acquired from it.
example : raceFree (steps [fst 0 0 rel, fld 0 1 acq, fst 0 1 none]) = false := by decide +kernel
-- The same for a release: the elements of a vector store are one instruction, in no
-- order, and one of them is not before the release of the other (found in a review).
-- Thread 0 stores two words with `.release` in one instruction; thread 1 acquires from
-- the second and loads the first.
example : raceFree ([.at ⟨0, 0⟩ 0 0, fst 0 0 rel 128, fst 0 0 rel 132] ++
    steps [fld 0 1 acq 132, fld 0 1 none 128]) = false := by decide +kernel
-- Across two words, through `fence.acq_rel`: thread 1 completes an acquire pattern on
-- `f` with the fence and begins a release pattern on `g` with it.
example : (raceFree (steps [dst 0 0, fst 0 0 rel, fld 0 1 rlx, mf 0 1 .acqRel,
      fst 0 1 rlx 192, fld 0 2 acq 192, dld 0 2]),
    raceFree (steps [dst 0 0, fst 0 0 rel, fld 0 1 rlx, mf 0 1 .release,
      fst 0 1 rlx 192, fld 0 2 acq 192, dld 0 2])) = (true, false) := by decide +kernel

/-! ### A vector access is an operation for each element (8.2.4)

So an element can be morally strong relative to a scalar operation on it. -/

example : (Trace.pieces 64 16 (some 4), Trace.pieces 64 16 none, Trace.pieces 64 8 (some 8))
    = ([(64, 4), (68, 4), (72, 4), (76, 4)], [(64, 16)], [(64, 8)]) := by decide +kernel

/-- A strong store of thread `j` of CTA 0 to `n` bytes at `a` of global memory. -/
def sst (j a n : Nat) : Event := .op ⟨⟨0, j⟩, true, .global, a, n, none, none, rlx, .generic, 0, false⟩
def sld (j a n : Nat) : Event := .op ⟨⟨0, j⟩, false, .global, a, n, none, none, rlx, .generic, 0, false⟩

-- A strong load of two elements of four bytes, as two operations, beside strong stores to
-- the elements: no race. As one operation of eight bytes it would be one: the operations
-- do not overlap completely.
example : (raceFree [sst 0 64 4, sst 0 68 4, sld 1 64 4, sld 1 68 4],
    raceFree [sst 0 64 4, sst 0 68 4, sld 1 64 8]) = (true, false) := by decide +kernel

/-! ### Rules found missing in the review of the whole core (2026-12-04) -/

-- **A meeting that orders memory** (`bar.warp.sync`, 9.7.15.2: "threads within warp that
-- wish to communicate via memory can store to memory, execute `bar.warp.sync`, and then
-- safely read values stored by other threads in warp"). Thread 0 stores, the two meet,
-- thread 1 loads. A meeting at any other collective instruction orders nothing.
example : (synchronized [wr 0, .group [t 0, t 1] false true, rd 1],
    synchronized [wr 0, .group [t 0, t 1] false false, rd 1],
    synchronized [wr 0, .group [t 1, t 2] false true, rd 1])
    = (true, false, false) := by decide +kernel

/-- A strong relaxed read of the word at 128 by thread `j` of CTA `c`, as an atomic
operation makes it; with `red` it is the read of an atomic reduction. -/
def aread (c j : Nat) (red : Bool) : Event :=
  .op ⟨⟨c, j⟩, false, .global, 128, 4, some {}, none, none, .generic, 0, red⟩

-- **The read of a reduction completes no acquire pattern** (8.11.1; 8.8 gives
-- `red.add [M], 1; fence.acquire;` as what is none). Thread 0 stores to `d` and makes a
-- release store to `f`; thread 1 reads `f` with a strong read, executes an acquire fence
-- and loads `d`. With the read of an atomic operation that is an acquire pattern; with the
-- read of a reduction it is not.
example : (raceFree (steps [dst 0 0, fst 0 0 rel, aread 0 1 false, mf 0 1 .acquire, dld 0 1]),
    raceFree (steps [dst 0 0, fst 0 0 rel, aread 0 1 true, mf 0 1 .acquire, dld 0 1]))
    = (true, false) := by decide +kernel

/-- The initialization of an `mbarrier` object at offset 0 by thread `j`, and a use of the
object by thread `j`: a store to its eight bytes, and a load of them. -/
def minit (j : Nat) : Event := .op ⟨t j, true, .shared 0, 0, 8, none, none, none, .generic, 0, false⟩
def muse (j : Nat) : Event := .op ⟨t j, false, .shared 0, 0, 8, none, none, none, .generic, 0, false⟩

-- **A use of an `mbarrier` object is after its initialization**: the object "must be
-- initialized prior to use" (9.7.15.16.4). Without something that orders memory between
-- the two threads the trace is not synchronized; with a barrier it is. Two uses need no
-- order between them.
example : (synchronized [minit 0, muse 1], synchronized ([minit 0] ++ meet ++ [muse 1]),
    synchronized ([minit 0] ++ meet ++ [muse 1, muse 0, muse 1]))
    = (false, true, true) := by decide +kernel

/-- Copy `k` of thread 0 of CTA 1 stores `buf` of CTA 0. -/
def fillFrom1 (k : Nat) : Event :=
  .op ⟨⟨1, 0⟩, true, .shared 0, 32, 16, none, some k, none, .async, 0, false⟩

-- **Two operations of the asynchronous proxy are ordered if they are by one thread
-- block** (8.9.5: "using the same proxy, and by the same thread block"). A bulk copy of
-- a thread of CTA 1 fills the buffer; thread 0 of CTA 0 sees it complete and starts a
-- copy of its own to the same bytes. The second is not after the first by that. With
-- both copies of CTA 0 it is.
example : (synchronized [.issue ⟨1, 0⟩ 0, fillFrom1 0, .deliver ⟨1, 0⟩ 0 (ph 0),
      .acquire (t 0) (ph 0), .issue (t 0) 1, fill 0 1],
    synchronized [.issue (t 1) 0, fill 1 0, .deliver (t 1) 0 (ph 0),
      .acquire (t 0) (ph 0), .issue (t 0) 1, fill 0 1])
    = (false, true) := by decide +kernel

end PTX.Tests.Instructions.Fence
