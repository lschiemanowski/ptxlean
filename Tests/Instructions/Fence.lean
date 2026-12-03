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
    = some (.async (some .shared), ["fence.proxy.async"]) := by decide +kernel

/-! ### What a fence orders

Traces written by hand, of threads of one CTA. `buf` is 16 bytes of its shared memory. A
thread loads or stores the first word with an instruction of its own (the generic proxy);
a bulk copy stores all of it (the asynchronous proxy). -/

open Trace

def t (j : Nat) : ThreadId := ⟨0, j⟩

/-- Thread `j` loads the first word of `buf`. -/
def rd (j : Nat) : Event := .op ⟨t j, false, .shared 0, 32, 8, none, none, none, .generic⟩
/-- Thread `j` stores the first word of `buf`. -/
def wr (j : Nat) : Event := .op ⟨t j, true, .shared 0, 32, 8, none, none, none, .generic⟩
/-- Copy `k` of thread `j` stores `buf`. -/
def fill (j k : Nat) : Event := .op ⟨t j, true, .shared 0, 32, 16, none, some k, none, .async⟩
/-- Thread `j` stores a word of global memory, and copy `k` of thread `j` loads it. -/
def gwr (j : Nat) : Event := .op ⟨t j, true, .global, 64, 8, none, none, none, .generic⟩
def grd (j k : Nat) : Event := .op ⟨t j, false, .global, 64, 16, none, some k, none, .async⟩
/-- Thread `j` executes `fence.proxy.async`. -/
def fence (j : Nat) (space : Option StateSpace := none) : Event := .fence (t j) (.async space)
/-- A barrier completes for threads 0 and 1. -/
def meet : List Event :=
  [.arrive (t 0) 0, .arrive (t 1) 0, .barrier 0 0 [t 0, t 1] false [t 0, t 1]]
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
example : synchronized [rd 0, .fence (t 0) .alias, .issue (t 0) 0, fill 0 0] = false := by
  decide +kernel
example : synchronized [rd 0, .fence (t 0) (.memory .sc .sys), .issue (t 0) 0, fill 0 0]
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
example : synchronized [rd 1, fence 1, .release (t 1) (ph 0 true), .acquire (t 0) (ph 0 true),
    .issue (t 0) 0, fill 0 0] = true := by decide +kernel
example : synchronized [rd 1, .release (t 1) (ph 0 true), .acquire (t 0) (ph 0 true),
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
    .acquire (t 2) (ph 0), .op ⟨t 2, false, .global, 64, 8, none, none, none, .generic⟩] = false := by
  decide +kernel

/-! ### Which operations are strong

A load or a store that names a synchronization is a strong operation, as an atomic
operation is. Two operations that are strong, each with a scope that includes the thread
of the other, through the same proxy and on the same bytes, are morally strong relative
to each other, and no data race (8.7.1); they are not ordered by that. -/

/-- A store of thread `j` of CTA `c` to a word of global memory, with what it names. -/
def gst (c j : Nat) (sync : Option Sync) (size : Nat := 4) (proxy : Proxy := .generic) : Event :=
  .op ⟨⟨c, j⟩, true, .global, 64, size, none, none, sync, proxy⟩
/-- A load of thread `j` of CTA `c` of that word. -/
def gld (c j : Nat) (sync : Option Sync) : Event :=
  .op ⟨⟨c, j⟩, false, .global, 64, 4, none, none, sync, .generic⟩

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
example : raceFree [.op ⟨⟨0, 0⟩, true, .global, 64, 4, some {}, none, none, .generic⟩,
    gld 0 1 (some { order := .acquire })] = true := by decide +kernel

end PTX.Tests.Instructions.Fence
