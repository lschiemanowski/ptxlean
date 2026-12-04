module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `mbarrier`

What the decoder of `PTXLean/Instructions/Mbarrier.lean` says, with an example for each
probe on `mbarrier` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the operations do to the
object (`PTXLean/Core/Memory/Mbarrier.lean`); kernels with what an RTX 5090 gave for them
(`scripts/probes/mbarrier.py`); what has no meaning; and two threads that hand a value
over twice, under several schedules, with what the trace of each run shows; and copies
that an object tracks, with a buffer that is read and filled again, which needs
`fence.proxy.async`.
-/

namespace PTX.Tests.Instructions.Mbarrier

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- mbar-init
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-cta
example : verdict (ins "mbarrier" ["init", "shared::cta", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-generic
example : verdict (ins "mbarrier" ["init", "b64"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-generic-var
example : verdict (ins "mbarrier" ["init", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-generic-global
example : verdict (ins "mbarrier" ["init", "b64"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-generic-local
example : verdict (ins "mbarrier" ["init", "b64"] [.brackets [.atom (.ident "l")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-arrive-generic-global
example : verdict (ins "mbarrier" ["arrive", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- mbar-init-count-register
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-init-count-u64
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mbar-init-count-b32
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- mbar-init-count-s32
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- mbar-init-count-u16
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- mbar-init-offset
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.sum "s" (.int 8))], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-register
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-register-offset
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.sum "%d" (.int 8))], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-init-register-u32: PART: an address in a register of 32 bits
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "%r")], .atom (.imm (.int 1))])
    = .undefined := by decide +kernel
-- mbar-init-zero
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- mbar-init-max
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1048575))])
    = .accepted := by decide +kernel
-- mbar-init-over
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1048576))])
    = .invalid := by decide +kernel
-- mbar-init-negative
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.un .neg (.int 1)))])
    = .invalid := by decide +kernel
-- mbar-init-no-type
example : verdict (ins "mbarrier" ["init", "shared"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-b32
example : verdict (ins "mbarrier" ["init", "shared", "b32"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-u64
example : verdict (ins "mbarrier" ["init", "shared", "u64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-global
example : verdict (ins "mbarrier" ["init", "global", "b64"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-global-var
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-cluster
example : verdict (ins "mbarrier" ["init", "shared::cluster", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-layout: PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "mbarrier" ["init", "layout::v0", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .undefined := by decide +kernel
-- mbar-init-guard
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))] (gd "%p"))
    = .accepted := by decide +kernel
-- mbar-init-no-count
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-init-type-first: STRICTER: the syntax of the spec has the state space before the type
example : verdict (ins "mbarrier" ["init", "b64", "shared"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-no-brackets
example : verdict (ins "mbarrier" ["init", "shared", "b64"] [.atom (.ident "s"), .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-init-sem
example : verdict (ins "mbarrier" ["init", "release", "cta", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-inval
example : verdict (ins "mbarrier" ["inval", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-inval-cta
example : verdict (ins "mbarrier" ["inval", "shared::cta", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-inval-generic
example : verdict (ins "mbarrier" ["inval", "b64"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- mbar-inval-count
example : verdict (ins "mbarrier" ["inval", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-inval-cluster
example : verdict (ins "mbarrier" ["inval", "shared::cluster", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-arrive-cta
example : verdict (ins "mbarrier" ["arrive", "shared::cta", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-arrive-generic
example : verdict (ins "mbarrier" ["arrive", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- mbar-arrive-u64
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%d"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-arrive-f64
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%fd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-b32
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%br"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-b128
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%q"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-component: PART: a component of a vector register as destination (D1, D2)
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%vd" (some 0)), .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- mbar-arrive-sink
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.bucket), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-arrive-no-state
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-count
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- mbar-arrive-count-register
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-arrive-count-u64
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mbar-arrive-count-zero
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- mbar-arrive-count-over
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 1048576))])
    = .accepted := by decide +kernel
-- mbar-arrive-nocomplete
example : verdict (ins "mbarrier" ["arrive", "noComplete", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-arrive-nocomplete-no-count
example : verdict (ins "mbarrier" ["arrive", "noComplete", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-nocomplete-register
example : verdict (ins "mbarrier" ["arrive", "noComplete", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-arrive-nocomplete-release
example : verdict (ins "mbarrier" ["arrive", "noComplete", "release", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-arrive-nocomplete-relaxed
example : verdict (ins "mbarrier" ["arrive", "noComplete", "relaxed", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- mbar-arrive-release-cta
example : verdict (ins "mbarrier" ["arrive", "release", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-arrive-release-cluster: PART: the scope `.cluster`
example : verdict (ins "mbarrier" ["arrive", "release", "cluster", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- mbar-arrive-relaxed-cta
example : verdict (ins "mbarrier" ["arrive", "relaxed", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-arrive-release-gpu
example : verdict (ins "mbarrier" ["arrive", "release", "gpu", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-release-alone
example : verdict (ins "mbarrier" ["arrive", "release", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-cta-alone
example : verdict (ins "mbarrier" ["arrive", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-acquire
example : verdict (ins "mbarrier" ["arrive", "acquire", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-expect
example : verdict (ins "mbarrier" ["arrive", "expect_tx", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-arrive-expect-register
example : verdict (ins "mbarrier" ["arrive", "expect_tx", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-arrive-expect-no-count
example : verdict (ins "mbarrier" ["arrive", "expect_tx", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-arrive-expect-two
example : verdict (ins "mbarrier" ["arrive", "expect_tx", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 16)), .atom (.imm (.int 2))])
    = .invalid := by decide +kernel
-- mbar-arrive-expect-nocomplete
example : verdict (ins "mbarrier" ["arrive", "expect_tx", "noComplete", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- mbar-arrive-cluster-sink: PART: an object in the shared memory of another CTA of the cluster
example : verdict (ins "mbarrier" ["arrive", "shared::cluster", "b64"] [.atom (.bucket), .brackets [.atom (.ident "%d")]])
    = .undefined := by decide +kernel
-- mbar-arrive-cluster-state
example : verdict (ins "mbarrier" ["arrive", "shared::cluster", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- mbar-arrive-guard
example : verdict (ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]] (gd "%p"))
    = .accepted := by decide +kernel
-- mbar-arrive-space-first: STRICTER: the syntax of the spec has the synchronization before the state space
example : verdict (ins "mbarrier" ["arrive", "shared", "release", "cta", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-drop
example : verdict (ins "mbarrier" ["arrive_drop", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-drop-sink
example : verdict (ins "mbarrier" ["arrive_drop", "shared", "b64"] [.atom (.bucket), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-drop-count
example : verdict (ins "mbarrier" ["arrive_drop", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- mbar-drop-nocomplete
example : verdict (ins "mbarrier" ["arrive_drop", "noComplete", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-drop-expect
example : verdict (ins "mbarrier" ["arrive_drop", "expect_tx", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-drop-release
example : verdict (ins "mbarrier" ["arrive_drop", "release", "cta", "shared", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-test
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-test-cta
example : verdict (ins "mbarrier" ["test_wait", "shared::cta", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-test-generic
example : verdict (ins "mbarrier" ["test_wait", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "%d")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-test-state-u64
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- mbar-test-state-b32
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- mbar-test-state-constant
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.imm (.int 5))])
    = .accepted := by decide +kernel
-- mbar-test-not-pred
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-test-sink
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.bucket), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-test-no-state
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-test-hint
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mbar-test-parity
example : verdict (ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-test-parity-constant
example : verdict (ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- mbar-test-parity-two
example : verdict (ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.imm (.int 2))])
    = .invalid := by decide +kernel
-- mbar-test-parity-b32
example : verdict (ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- mbar-test-parity-u64
example : verdict (ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mbar-test-acquire-cta
example : verdict (ins "mbarrier" ["test_wait", "acquire", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-test-acquire-cluster: PART: the scope `.cluster`
example : verdict (ins "mbarrier" ["test_wait", "acquire", "cluster", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .undefined := by decide +kernel
-- mbar-test-relaxed-cta
example : verdict (ins "mbarrier" ["test_wait", "relaxed", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-test-release
example : verdict (ins "mbarrier" ["test_wait", "release", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-test-acquire-alone
example : verdict (ins "mbarrier" ["test_wait", "acquire", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-test-parity-acquire
example : verdict (ins "mbarrier" ["test_wait", "parity", "acquire", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-test-acquire-parity
example : verdict (ins "mbarrier" ["test_wait", "acquire", "cta", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mbar-test-cluster
example : verdict (ins "mbarrier" ["test_wait", "shared::cluster", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "%d")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-test-phase-type: PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "mbarrier" ["test_wait", "phase_type::primary", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .undefined := by decide +kernel
-- mbar-test-guard
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p2"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")] (gd "%p"))
    = .accepted := by decide +kernel
-- mbar-test-guard-same
example : verdict (ins "mbarrier" ["test_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")] (gd "%p"))
    = .accepted := by decide +kernel
-- mbar-try
example : verdict (ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-try-hint
example : verdict (ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-try-hint-constant
example : verdict (ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd"), .atom (.imm (.int 1000))])
    = .accepted := by decide +kernel
-- mbar-try-hint-u64
example : verdict (ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- mbar-try-two-hints
example : verdict (ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- mbar-try-parity
example : verdict (ins "mbarrier" ["try_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-try-parity-hint
example : verdict (ins "mbarrier" ["try_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- mbar-try-acquire-cta
example : verdict (ins "mbarrier" ["try_wait", "acquire", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-try-relaxed-cluster: PART: the scope `.cluster`
example : verdict (ins "mbarrier" ["try_wait", "relaxed", "cluster", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .undefined := by decide +kernel
-- mbar-pending
example : verdict (ins "mbarrier" ["pending_count", "b64"] [.atom (.ident "%r"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-pending-u64-state
example : verdict (ins "mbarrier" ["pending_count", "b64"] [.atom (.ident "%r"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- mbar-pending-u64-count
example : verdict (ins "mbarrier" ["pending_count", "b64"] [.atom (.ident "%d"), .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-pending-b32-count
example : verdict (ins "mbarrier" ["pending_count", "b64"] [.atom (.ident "%br"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- mbar-pending-constant
example : verdict (ins "mbarrier" ["pending_count", "b64"] [.atom (.ident "%r"), .atom (.imm (.int 5))])
    = .accepted := by decide +kernel
-- mbar-pending-shared
example : verdict (ins "mbarrier" ["pending_count", "shared", "b64"] [.atom (.ident "%r"), .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-pending-layout: PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "mbarrier" ["pending_count", "layout::v0", "b64"] [.atom (.ident "%r"), .atom (.ident "%bd")])
    = .undefined := by decide +kernel
-- mbar-pending-sink
example : verdict (ins "mbarrier" ["pending_count", "b64"] [.atom (.bucket), .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-expect
example : verdict (ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-expect-register
example : verdict (ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-expect-generic
example : verdict (ins "mbarrier" ["expect_tx", "b64"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-expect-relaxed-cta
example : verdict (ins "mbarrier" ["expect_tx", "relaxed", "cta", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-expect-relaxed-cluster: PART: the scope `.cluster`
example : verdict (ins "mbarrier" ["expect_tx", "relaxed", "cluster", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .undefined := by decide +kernel
-- mbar-expect-release
example : verdict (ins "mbarrier" ["expect_tx", "release", "cta", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .invalid := by decide +kernel
-- mbar-expect-cluster: PART: an object in the shared memory of another CTA of the cluster
example : verdict (ins "mbarrier" ["expect_tx", "shared::cluster", "b64"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 16))])
    = .undefined := by decide +kernel
-- mbar-expect-no-count
example : verdict (ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-expect-zero
example : verdict (ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- mbar-expect-over
example : verdict (ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1048576))])
    = .accepted := by decide +kernel
-- mbar-complete
example : verdict (ins "mbarrier" ["complete_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-complete-register
example : verdict (ins "mbarrier" ["complete_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- mbar-complete-generic
example : verdict (ins "mbarrier" ["complete_tx", "b64"] [.brackets [.atom (.ident "%d")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-complete-relaxed-cta
example : verdict (ins "mbarrier" ["complete_tx", "relaxed", "cta", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))])
    = .accepted := by decide +kernel
-- mbar-check-layout: PART: in the spec from PTX 9.3; the ptxas of CUDA 13.2 does not know it
example : verdict (ins "mbarrier" ["check_layout", "layout::v0", "shared::cta", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- mbar-no-operation
example : verdict (ins "mbarrier" ["shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- mbar-unknown
example : verdict (ins "mbarrier" ["wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- mbar-cp-arrive
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- mbar-cp-arrive-noinc
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "noinc", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-cta
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared::cta", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-noinc-cta
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "noinc", "shared::cta", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-generic
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "b64"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-noinc-generic
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "noinc", "b64"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-variable
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "b64"] [.brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-register
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-offset
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.sum "s" (.int 8))]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-noinc-last: STRICTER: `.noinc` comes before the state space (9.7.15.16.18)
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "noinc", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-cluster
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared::cluster", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-global
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "global", "b64"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-global-variable
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-generic-global: without a state space the address is generic, and one of global memory is undefined when the instruction executes
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "b64"] [.brackets [.atom (.ident "g")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-generic-local
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "noinc", "b64"] [.brackets [.atom (.ident "l")]])
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-generic-const
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "b64"] [.brackets [.atom (.ident "c")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-generic-param
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "b64"] [.brackets [.atom (.ident "pbuf")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-local-variable
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "l")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-u64
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "u64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-no-type
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-count
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-no-operand
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-no-brackets
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.atom (.ident "%d")])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-noinc-twice
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "noinc", "noinc", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-sem
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "release", "cta", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- cp-async-mbarrier-arrive-guard
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "s")]] (gd "%p"))
    = .accepted := by decide +kernel
-- cp-async-mbarrier-arrive-narrow-register: PART: an address register of 32 bits, which `ptxas` takes for shared memory
example : verdict (ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "%r")]])
    = .undefined := by decide +kernel
-- cp-async-mbarrier-other
example : verdict (ins "cp" ["async", "mbarrier", "init", "shared", "b64"] [.brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel

/-! ### The features -/

open PTX.Instructions in
example : ([Mbarrier.feature, Mbarrier.sinkFeature, Mbarrier.parityFeature, Mbarrier.ctaFeature,
      Mbarrier.countFeature, Mbarrier.tryFeature, Mbarrier.semFeature, Mbarrier.relaxedFeature,
      Mbarrier.txFeature].all fun f => (PTX.Instructions.table f).isSome) = true := by
  decide +kernel

/-- Whether a kernel of one instruction is valid under a version, for `sm_80` and for
`sm_90`. -/
def validAt (major minor : Nat) (i : Stmt) : Bool × Bool :=
  let ok (sm : Nat) : Bool :=
    (PTX.Instructions.checkModule (modOf
      [.var (var .shared b64 "s"), kernel ([reg b64 "%bd", reg u32 "%r", reg pred "%p"] ++ [i, ret])]
      ⟨major, minor⟩ sm)).toOption.isSome
  (ok 80, ok 90)

-- As `ptxas` has them: the instruction from PTX 7.0 on `sm_80`; `_` from 7.1 for
-- `arrive` and from 7.0 for `arrive_drop`; a count
-- without `.noComplete` and `try_wait` from 7.8 on `sm_90`; `.shared::cta` from 7.8; a
-- synchronization from 8.0, and `.relaxed` from 8.6 on `sm_90`; transactions from 8.0 on
-- `sm_90`. (A module of PTX 7.0 to 7.5 cannot be for `sm_90`.)
example : [validAt 7 0 (ins "mbarrier" ["arrive", "shared", "b64"] [r "%bd", mem "s"]),
    validAt 7 0 (ins "mbarrier" ["arrive", "shared", "b64"] [.atom .bucket, mem "s"]),
    validAt 7 1 (ins "mbarrier" ["arrive", "shared", "b64"] [.atom .bucket, mem "s"]),
    validAt 7 0 (ins "mbarrier" ["arrive_drop", "shared", "b64"] [.atom .bucket, mem "s"]),
    validAt 7 8 (ins "mbarrier" ["arrive", "shared", "b64"] [r "%bd", mem "s", n 2]),
    validAt 7 8 (ins "mbarrier" ["arrive", "noComplete", "shared", "b64"] [r "%bd", mem "s", n 2]),
    validAt 7 5 (ins "mbarrier" ["init", "shared::cta", "b64"] [mem "s", n 1]),
    validAt 7 8 (ins "mbarrier" ["init", "shared::cta", "b64"] [mem "s", n 1])]
    = [(true, false), (false, false), (true, false), (true, false), (false, true), (true, true),
       (false, false), (true, true)] := by decide +kernel
example : [validAt 7 8 (ins "mbarrier" ["try_wait", "shared", "b64"] [r "%p", mem "s", r "%bd"]),
    validAt 7 8 (ins "mbarrier" ["test_wait", "acquire", "cta", "shared", "b64"] [r "%p", mem "s", r "%bd"]),
    validAt 8 0 (ins "mbarrier" ["test_wait", "acquire", "cta", "shared", "b64"] [r "%p", mem "s", r "%bd"]),
    validAt 8 5 (ins "mbarrier" ["test_wait", "relaxed", "cta", "shared", "b64"] [r "%p", mem "s", r "%bd"]),
    validAt 8 6 (ins "mbarrier" ["test_wait", "relaxed", "cta", "shared", "b64"] [r "%p", mem "s", r "%bd"]),
    validAt 7 8 (ins "mbarrier" ["expect_tx", "shared", "b64"] [mem "s", n 16]),
    validAt 8 0 (ins "mbarrier" ["expect_tx", "relaxed", "cta", "shared", "b64"] [mem "s", n 16]),
    validAt 8 0 (ins "mbarrier" ["arrive", "expect_tx", "shared", "b64"] [r "%bd", mem "s", n 16])]
    = [(false, true), (false, false), (true, true), (false, false), (false, true),
       (false, false), (false, true), (false, true)] := by decide +kernel

/-! ### The object -/

/-- An object for `count` arrivals, the first of its CTA. -/
def fresh (count : Nat) : Option Mbar := (Mbar.init 0 count).toOption

/-- The phase, the pending and the expected arrivals, and the transactions. -/
def view (o : Except Mbar.Refused Mbar) : Option (Nat × Nat × Nat × Int) :=
  o.toOption.map fun o => (o.phase, o.pending, o.expected, o.tx)

/-- Why an operation has no result. -/
def why (o : Except Mbar.Refused Mbar) : Option String :=
  match o with
  | .error (.undefined w)   => some ("undefined: " ++ w)
  | .error (.unsupported w) => some ("unsupported: " ++ w)
  | .ok _                   => none

-- An object begins in phase 0. The last pending arrival completes the phase: the next
-- has the expected arrivals pending again, and no wait has answered yes for the one
-- before.
example : [(fresh 2).bind fun o => view (.ok o),
    (fresh 2).bind fun o => view (o.arrive 1 false false),
    (fresh 2).bind fun o => view ((o.arrive 1 false false).bind (·.arrive 1 false false)),
    (fresh 0).bind fun o => view (.ok o), (fresh (2 ^ 20)).bind fun o => view (.ok o)]
    = [some (0, 2, 2, 0), some (0, 1, 2, 0), some (1, 2, 2, 0), none, none] := by decide +kernel
example : ((fresh 2).map (·.waited),
    (fresh 2).bind fun o => (o.arrive 2 false false).toOption.map (·.waited))
    = (some true, some false) := by decide +kernel
-- Transactions keep a phase open, and a completion may come before the expectation.
example : [(fresh 1).bind fun o => view ((o.expect 16).bind (·.arrive 1 false false)),
    (fresh 1).bind fun o =>
      view (((o.expect 16).bind (·.arrive 1 false false)).bind (·.completeTx 16)),
    (fresh 1).bind fun o => view ((o.completeTx 8).bind (·.arrive 1 false false)),
    (fresh 1).bind fun o =>
      view (((o.completeTx 8).bind (·.arrive 1 false false)).bind (·.expect 8)),
    (fresh 1).bind fun o => view (o.expect (2 ^ 20))]
    = [some (0, 0, 1, 16), some (1, 1, 1, 0), some (0, 0, 1, -8), some (1, 1, 1, 0), none] := by
  decide +kernel
-- `arrive_drop` takes from the expected arrivals for the phases that follow.
example : [(fresh 3).bind fun o => view (o.arrive 1 true false),
    (fresh 3).bind fun o => view ((o.arrive 1 true false).bind (·.arrive 2 false false))]
    = [some (0, 2, 2, 0), some (1, 2, 2, 0)] := by decide +kernel
-- An arrival for more than are pending, one with `.noComplete` that completes the phase,
-- one in a phase before a wait has answered yes for the phase before, and an
-- `arrive_drop` that leaves no expected arrival, have no meaning.
example : [(fresh 1).bind fun o => why (o.arrive 2 false false),
    (fresh 1).bind fun o => why (o.arrive 1 false true),
    (fresh 1).bind fun o => why ((o.arrive 1 false false).bind (·.arrive 1 false false)),
    (fresh 1).bind fun o => why (o.arrive 1 true false)]
    = [some "undefined: mbarrier: more arrivals than are pending",
       some "undefined: mbarrier: an arrival with .noComplete that completes the phase",
       some "undefined: mbarrier: an arrival in a phase before a wait has answered yes for \
         the phase before",
       some "undefined: mbarrier.arrive_drop that leaves no expected arrival"] := by
  decide +kernel

/-- An object in phase `phase` that handed out these states: bits, phase, pending count. -/
def withTokens (phase : Nat) (ts : List (Nat × Nat × Nat)) : Mbar :=
  { life := 0, phase, pending := 1, expected := 1,
    tokens := ts.map fun t => ⟨BitVec.ofNat 64 t.1, t.2.1, t.2.2, false⟩ }

-- A wait names the current phase (no), the one before (yes), or neither: by a state, and
-- by the parity. In phase 0 no phase has the other parity.
example : [(withTokens 3 [(7, 3, 1), (8, 2, 1), (9, 1, 1)]).names (.state 7),
    (withTokens 3 [(7, 3, 1), (8, 2, 1), (9, 1, 1)]).names (.state 8),
    (withTokens 3 [(7, 3, 1), (8, 2, 1), (9, 1, 1)]).names (.state 9),
    (withTokens 3 [(7, 3, 1), (8, 2, 1), (9, 1, 1)]).names (.state 5),
    (withTokens 3 []).names (.parity 1), (withTokens 3 []).names (.parity 0),
    (withTokens 0 []).names (.parity 0), (withTokens 0 []).names (.parity 1)]
    = [some false, some true, none, none, some false, some true, some false, none] := by
  decide +kernel
-- The bits of a new state: not those of a state of the object of a phase next to it;
-- and for an arrival with `.noComplete`, with the pending count of every such state that
-- has them, at whatever object. Nothing is asked of the count of other arrivals.
example : [(withTokens 1 [(7, 0, 1)]).admits [] ⟨7, 1, 1, false⟩,
    (withTokens 2 [(7, 0, 1)]).admits [] ⟨7, 2, 1, false⟩,
    (withTokens 0 [(7, 0, 2)]).admits [] ⟨7, 0, 1, false⟩,
    (withTokens 0 []).admits [⟨7, 5, 3, true⟩] ⟨7, 0, 1, false⟩,
    (withTokens 0 []).admits [⟨7, 5, 3, true⟩] ⟨7, 0, 1, true⟩,
    (withTokens 0 []).admits [⟨7, 5, 3, true⟩] ⟨7, 0, 3, true⟩,
    (withTokens 0 []).admits [⟨7, 5, 3, false⟩] ⟨7, 0, 1, true⟩]
    = [false, true, true, true, false, true, true] := by decide +kernel
-- An object that is invalidated leaves the states of its arrivals with `.noComplete`.
example : (((({} : Mbars).add 8
      { withTokens 0 [] with tokens := [⟨7, 0, 2, true⟩, ⟨9, 0, 1, false⟩] }).remove 8).tokens,
    Mbars.pendingOf? [⟨7, 0, 2, true⟩, ⟨9, 0, 1, false⟩] 7,
    Mbars.pendingOf? [⟨7, 0, 2, true⟩, ⟨9, 0, 1, false⟩] 9)
    = ([⟨7, 0, 2, true⟩], some 2, none) := by decide +kernel
-- No byte of an object is free; the bytes beside it are.
example : (({} : Mbars).add 8 (withTokens 0 [])).free 0 8 = true ∧
    (({} : Mbars).add 8 (withTokens 0 [])).free 16 8 = true ∧
    (({} : Mbars).add 8 (withTokens 0 [])).free 4 8 = false ∧
    (({} : Mbars).add 8 (withTokens 0 [])).free 15 1 = false ∧
    ((({} : Mbars).add 8 (withTokens 0 [])).remove 8).free 8 8 = true := by decide +kernel

/-! ### Kernels

As in `scripts/probes/mbarrier.py`, under the same names. The module has a `.global` array
`g` of 128 bytes for what a kernel stores (the probe stores to the buffer of the launch),
whose second half holds eight words, 0x11...11 to 0x88...88, as the buffer of the launch
does; and the `.shared` variables `mb` and `mb2` (`.b64`), `cell` (`.u32`) and `buf` (64
bytes). The registers
are `%s0` to `%s3` and `%x` (`.u64`), `%t`, `%v` and `%c` (`.u32`) and `%p` and `%z`
(`.pred`). Every kernel begins with

```
0  mov.u32 %t, %tid.x
1  setp.eq.u32 %z, %t, 0          // this is thread 0
```

The oracle is asked for the bits of every state an arrival returns, also of one that goes
to `_`, and for the bytes an invalidation leaves. The examples give it the states the
device returned. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u64 "%s0", reg u64 "%s1", reg u64 "%s2", reg u64 "%s3", reg u64 "%x", reg u32 "%t",
   reg u32 "%v", reg u32 "%c", reg pred "%p", reg pred "%z"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "setp" ["eq", "u32"] [r "%z", r "%t", n 0]]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 128⟩, some ⟨0, 8⟩, some ⟨8, 8⟩, some ⟨16, 4⟩, some ⟨32, 64⟩],
    funcVars := [[]], funcs := [0x80000000] }

/-- The module, and the machine at the start of a launch of one CTA of `threads`
threads. -/
def world (body : List Stmt) (threads : Nat) : Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var { var .global b8 "g" [some 128] with
        init := [.open] ++ (List.range 128).map (fun i =>
          val (.int (if i < 64 then 0 else 0x11 * ((i - 64) / 8 + 1)))) ++ [.close] },
     .var (var .shared b64 "mb"), .var (var .shared b64 "mb2"), .var (var .shared u32 "cell"),
     .var { var .shared b8 "buf" [some 64] with align := some 16 },
     kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {},
        shared := [[⟨0, (List.replicate 8 (0 : BitVec 8)).toArray, true⟩,
                    ⟨8, (List.replicate 8 (0 : BitVec 8)).toArray, true⟩,
                    ⟨16, (List.replicate 4 (0 : BitVec 8)).toArray, true⟩,
                    ⟨32, (List.replicate 64 (0 : BitVec 8)).toArray, true⟩]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- An address: a variable, with an offset. -/
def at_ (name : String) (off : Nat := 0) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

def sink : Operand := .atom .bucket

/-- `mbarrier.op{.mods}.shared.b64 operands` -/
def mbarrier (op : String) (operands : List Operand) (mods : List String := [])
    (g : Option Guard := none) : Stmt :=
  ins "mbarrier" ([op] ++ mods ++ ["shared", "b64"]) operands g

def init (obj : String) (count : Nat) (g : Option Guard := none) : Stmt :=
  mbarrier "init" [at_ obj, n count] [] g
def inval (obj : String) : Stmt := mbarrier "inval" [at_ obj]
def arrive (dst : Operand) (obj : String) (rest : List Operand := []) (mods : List String := []) :
    Stmt := mbarrier "arrive" ([dst, at_ obj] ++ rest) mods
def test (obj : String) (state : Operand) (op : String := "test_wait") : Stmt :=
  mbarrier op [r "%p", at_ obj, state]
def testParity (obj : String) (k : Nat) (op : String := "test_wait") : Stmt :=
  mbarrier op [r "%p", at_ obj, n k] ["parity"]

/-- Store a register of 64 bits as word `k` of `g`. -/
def out (k : Nat) (name : String) : Stmt := ins "st" ["global", "u64"] [at_ "g" (8 * k), r name]
/-- Store `%p` as word `k` of `g`: 1 or 0. -/
def pred (k : Nat) : List Stmt :=
  [ins "mov" ["u64"] [r "%x", n 0], ins "mov" ["u64"] [r "%x", n 1] (gd "%p"), out k "%x"]
/-- Store `%c` as word `k` of `g`. -/
def cnt (k : Nat) : List Stmt := [ins "cvt" ["u64", "u32"] [r "%x", r "%c"], out k "%x"]

/-- The instructions among statements. -/
def instructions (body : List Stmt) : Nat :=
  (body.filter fun st => match st with | .instr _ => true | _ => false).length

/-- The run of a kernel without a loop by one thread, as far as its `ret`, under an
oracle: the state, or why it stopped. -/
def run (body : List Stmt) (oracle : List Nat) : Option (Except Stop Exec) :=
  (world body 1).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m
      (List.replicate (prologue.length + instructions body + 1) ⟨0, 0⟩) ⟨M, oracle⟩

/-- The first `k` words of `g` at the end. -/
def words (k : Nat) (s : Exec) : List (Option Nat) :=
  (List.range k).map fun i =>
    ((s.machine.global.load (0x100000 + 8 * i) 8).toOption).map BitVec.toNat

def result (k : Nat) (body : List Stmt) (oracle : List Nat) : Option (List (Option Nat)) :=
  (run body oracle).bind fun x => x.toOption.map (words k)

def stop (body : List Stmt) (oracle : List Nat) : Option Stop :=
  (run body oracle).bind fun x => match x with | .error e => some e | .ok _ => none

-- `self`
example : result 4 ([init "mb" 1, arrive (r "%s0") "mb", out 0 "%s0", test "mb" (r "%s0")] ++
      pred 1 ++ [testParity "mb" 0] ++ pred 2 ++ [testParity "mb" 1] ++ pred 3)
      [0x7ffff80000000000]
    = some [some 0x7ffff80000000000, some 1, some 1, some 0] := by decide +kernel
-- `two arrivals`
example : result 6 ([init "mb" 2, arrive (r "%s0") "mb", out 0 "%s0", test "mb" (r "%s0")] ++
      pred 1 ++ [arrive (r "%s1") "mb", out 2 "%s1", test "mb" (r "%s0")] ++ pred 3 ++
      [test "mb" (r "%s1")] ++ pred 4 ++ [testParity "mb" 1] ++ pred 5)
      [0x7ffff00000000000, 0x7ffff80000000000]
    = some [some 0x7ffff00000000000, some 0, some 0x7ffff80000000000, some 1, some 1, some 0] := by
  decide +kernel
-- `states`
example : result 12 ([init "mb" 3, arrive (r "%s0") "mb" [n 1] ["noComplete"], out 0 "%s0",
      arrive (r "%s1") "mb" [n 1] ["noComplete"], out 1 "%s1", arrive (r "%s2") "mb", out 2 "%s2",
      ins "mbarrier" ["pending_count", "b64"] [r "%c", r "%s0"]] ++ cnt 3 ++
      [ins "mbarrier" ["pending_count", "b64"] [r "%c", r "%s1"]] ++ cnt 4 ++
      [test "mb" (r "%s0")] ++ pred 5 ++
      [arrive (r "%s3") "mb" [n 2] ["noComplete"], out 6 "%s3",
       ins "mbarrier" ["pending_count", "b64"] [r "%c", r "%s3"]] ++ cnt 7 ++
      [test "mb" (r "%s3")] ++ pred 8 ++ [test "mb" (r "%s2")] ++ pred 9 ++
      [arrive (r "%s0") "mb", out 10 "%s0", test "mb" (r "%s3")] ++ pred 11)
      [0x7fffe80000000001, 0x7ffff00000000001, 0x7ffff80000000000, 0xffffe80000000001,
       0xfffff80000000000]
    = some [some 0x7fffe80000000001, some 0x7ffff00000000001, some 0x7ffff80000000000, some 3,
        some 2, some 1, some 0xffffe80000000001, some 3, some 0, some 1,
        some 0xfffff80000000000, some 1] := by decide +kernel
-- `count`
example : result 3 ([init "mb" 5, arrive (r "%s0") "mb" [n 3], test "mb" (r "%s0")] ++ pred 0 ++
      [ins "mov" ["u32"] [r "%v", n 2], arrive sink "mb" [r "%v"], test "mb" (r "%s0")] ++ pred 1 ++
      [testParity "mb" 0] ++ pred 2)
      [0x7fffd80000000000, 0x7ffff00000000000]
    = some [some 0, some 1, some 1] := by decide +kernel
-- `drop`
example : result 5 ([init "mb" 2, mbarrier "arrive_drop" [r "%s0", at_ "mb"], test "mb" (r "%s0")] ++
      pred 0 ++ [arrive (r "%s1") "mb", test "mb" (r "%s0")] ++ pred 1 ++
      [arrive (r "%s2") "mb", out 2 "%s2", test "mb" (r "%s2")] ++ pred 3 ++
      [testParity "mb" 1] ++ pred 4)
      [0x7ffff00000000000, 0x7ffff80000000000, 0xfffff80000000000]
    = some [some 0, some 1, some 0xfffff80000000000, some 1, some 1] := by decide +kernel
-- `transactions`
example : result 4 ([init "mb" 1, mbarrier "expect_tx" [at_ "mb", n 16], arrive (r "%s0") "mb",
      test "mb" (r "%s0")] ++ pred 0 ++
      [mbarrier "complete_tx" [at_ "mb", n 12], test "mb" (r "%s0")] ++ pred 1 ++
      [ins "mov" ["u32"] [r "%v", n 4], mbarrier "complete_tx" [at_ "mb", r "%v"],
       test "mb" (r "%s0")] ++ pred 2 ++ [testParity "mb" 1] ++ pred 3)
      [0x7ffff80000000000]
    = some [some 0, some 0, some 1, some 0] := by decide +kernel
-- `completion first`
example : result 3 ([init "mb" 1, mbarrier "complete_tx" [at_ "mb", n 8], arrive (r "%s0") "mb",
      test "mb" (r "%s0")] ++ pred 0 ++
      [mbarrier "expect_tx" [at_ "mb", n 8], test "mb" (r "%s0")] ++ pred 1 ++
      [testParity "mb" 0] ++ pred 2)
      [0x7ffff80000000000]
    = some [some 0, some 1, some 1] := by decide +kernel
-- `arrive and expect`
example : result 2 ([init "mb" 1, arrive (r "%s0") "mb" [n 32] ["expect_tx"], test "mb" (r "%s0")] ++
      pred 0 ++ [mbarrier "complete_tx" [at_ "mb", n 32], test "mb" (r "%s0") "try_wait"] ++ pred 1)
      [0x7ffff80000000000]
    = some [some 0, some 1] := by decide +kernel
-- `three phases`: the device returns the same bits in phases 0 and 2, which the model
-- accepts of the oracle. The last wait is with the state of phase 0: those bits are also
-- the state of phase 2, and the answer is that of the device.
example : result 5 ([init "mb" 1, arrive (r "%s0") "mb", out 0 "%s0", test "mb" (r "%s0"),
      arrive (r "%s1") "mb", out 1 "%s1", test "mb" (r "%s1"), arrive (r "%s2") "mb",
      out 2 "%s2", test "mb" (r "%s2")] ++ pred 3 ++ [test "mb" (r "%s0")] ++ pred 4)
      [0x7ffff80000000000, 0xfffff80000000000, 0x7ffff80000000000]
    = some [some 0x7ffff80000000000, some 0xfffff80000000000, some 0x7ffff80000000000, some 1,
        some 1] := by decide +kernel
-- `again`: the invalidation asks the oracle for the eight bytes it leaves
example : result 3 ([init "mb" 1, arrive (r "%s0") "mb", test "mb" (r "%s0")] ++ pred 0 ++
      [inval "mb", init "mb" 2, arrive (r "%s1") "mb", test "mb" (r "%s1")] ++ pred 1 ++
      [testParity "mb" 0] ++ pred 2)
      [0x7ffff80000000000, 0x1234, 0x7ffff00000000000]
    = some [some 1, some 0, some 0] := by decide +kernel

/-! #### The states are opaque

Other bits give the same answers, as long as the device could have given them; bits it
cannot have given are no answer of the oracle, and there is no run. -/

example : (result 4 ([init "mb" 1, arrive (r "%s0") "mb", out 0 "%s0", test "mb" (r "%s0")] ++
      pred 1 ++ [testParity "mb" 0] ++ pred 2 ++ [testParity "mb" 1] ++ pred 3) [5],
    -- the states of two phases next to each other with the same bits
    stop [init "mb" 1, arrive (r "%s0") "mb", test "mb" (r "%s0"), arrive (r "%s1") "mb"] [5, 5],
    -- two states of arrivals with `.noComplete` with the same bits and two pending counts
    stop [init "mb" 3, arrive (r "%s0") "mb" [n 1] ["noComplete"],
      arrive (r "%s1") "mb" [n 1] ["noComplete"]] [5, 5],
    -- and at two objects
    stop [init "mb" 3, init "mb2" 2, arrive (r "%s0") "mb" [n 1] ["noComplete"],
      arrive (r "%s1") "mb2" [n 1] ["noComplete"]] [5, 5],
    -- an oracle that has no answer
    stop [init "mb" 1, arrive (r "%s0") "mb"] [])
    = (some [some 5, some 1, some 1, some 0], some .noAnswer, some .noAnswer, some .noAnswer,
       some .noAnswer) := by decide +kernel

-- Two arrivals without `.noComplete` in one phase can return the same bits: nothing is
-- asked of them. And the pending count of a state is still there when its object has
-- been invalidated.
example : (result 2 ([init "mb" 3, arrive (r "%s0") "mb", arrive (r "%s1") "mb", out 0 "%s0",
      out 1 "%s1"]) [5, 5],
    result 1 ([init "mb" 2, arrive (r "%s0") "mb" [n 1] ["noComplete"], arrive (r "%s1") "mb",
      test "mb" (r "%s0"), inval "mb",
      ins "mbarrier" ["pending_count", "b64"] [r "%c", r "%s0"]] ++ cnt 0) [5, 6, 0x1234])
    = (some [some 5, some 5], some [some 2]) := by decide +kernel

/-! #### What has no meaning -/

-- An operation where no object is; `init` where one is; an object that is not memory of
-- eight bytes (`cell` has four).
example : (stop [arrive (r "%s0") "mb"] [1], stop [test "mb" (r "%s0")] [],
    stop [inval "mb"] [1], stop [init "mb" 1, init "mb" 1] [],
    stop [init "cell" 1] [])
    = (some (.failed (.undefined (.violated "an mbarrier operation where no mbarrier object is"))),
       some (.failed (.undefined (.unwritten ⟨0, ⟨u64, 1⟩⟩))),
       some (.failed (.undefined (.violated "an mbarrier operation where no mbarrier object is"))),
       some (.failed (.undefined (.violated "mbarrier.init where an mbarrier object is"))),
       some (.failed (.undefined (.fault .shared (.unmapped 16 8))))) := by decide +kernel
-- The bytes of an object are no memory while it lives: a load and a store have no
-- meaning. After the invalidation they are memory again, and hold what the oracle said.
example : (stop [init "mb" 1, ins "ld" ["shared", "u64"] [r "%x", at_ "mb"]] [],
    stop [init "mb" 1, ins "mov" ["u32"] [r "%v", n 1],
      ins "st" ["shared", "u32"] [at_ "mb" 4, r "%v"]] [],
    result 1 [init "mb" 1, ins "ld" ["shared", "u64"] [r "%x", at_ "mb2"], out 0 "%x"] [],
    result 1 [init "mb" 1, inval "mb", ins "ld" ["shared", "u64"] [r "%x", at_ "mb"], out 0 "%x"]
      [0x1234])
    = (some (.failed (.undefined (.fault .shared (.unmapped 0 8)))),
       some (.failed (.undefined (.fault .shared (.unmapped 4 4)))),
       some [some 0], some [some 0x1234]) := by decide +kernel
-- An arrival for more than are pending; one with `.noComplete` that completes the phase;
-- one in the next phase before a wait has answered yes; a count of 0 from a register.
example : (stop [init "mb" 1, arrive (r "%s0") "mb" [n 2]] [],
    stop [init "mb" 1, arrive (r "%s0") "mb" [n 1] ["noComplete"]] [],
    stop [init "mb" 1, arrive (r "%s0") "mb", arrive (r "%s1") "mb"] [1],
    stop [ins "mov" ["u32"] [r "%v", n 0], mbarrier "init" [at_ "mb", r "%v"]] [])
    = (some (.failed (.undefined (.violated "mbarrier: more arrivals than are pending"))),
       some (.failed (.undefined
         (.violated "mbarrier: an arrival with .noComplete that completes the phase"))),
       some (.failed (.undefined (.violated
         "mbarrier: an arrival in a phase before a wait has answered yes for the phase before"))),
       some (.failed (.undefined
         (.violated "mbarrier.init: a count that is not from 1 to 2^20 - 1")))) := by
  decide +kernel
-- A wait with bits that are no state of the object, or a state of an older phase; with
-- the other parity in phase 0; and the pending count of a state of an arrival without
-- `.noComplete`.
example : (stop [init "mb" 1, arrive (r "%s0") "mb", test "mb" (n 6)] [5],
    stop [init "mb" 1, arrive (r "%s0") "mb", test "mb" (r "%s0"), arrive (r "%s1") "mb",
      test "mb" (r "%s1"), arrive (r "%s2") "mb", test "mb" (r "%s0")] [5, 6, 7],
    stop [init "mb" 1, testParity "mb" 1] [],
    stop [init "mb" 2, arrive (r "%s0") "mb",
      ins "mbarrier" ["pending_count", "b64"] [r "%c", r "%s0"]] [5])
    = (some (.failed (.undefined (.violated
         "mbarrier: a wait for a phase that is neither the current one nor the one before"))),
       some (.failed (.undefined (.violated
         "mbarrier: a wait for a phase that is neither the current one nor the one before"))),
       some (.failed (.undefined (.violated
         "mbarrier: a wait for a phase that is neither the current one nor the one before"))),
       some (.failed (.undefined (.violated
         "mbarrier.pending_count: a state that no arrival with .noComplete returned")))) := by
  decide +kernel
-- "If the decrement causes the expected arrivals count to be zero, the behavior is
-- undefined."
example : stop [init "mb" 1, mbarrier "arrive_drop" [r "%s0", at_ "mb"]] []
    = some (.failed (.undefined
        (.violated "mbarrier.arrive_drop that leaves no expected arrival"))) := by
  decide +kernel

/-! #### An initialization is a store to the bytes

The bytes become an object, so an asynchronous copy to them has to have been seen
complete: "reading from the destination memory location before the asynchronous operation
completes, exhibits undefined behavior", and the copy would write to an object. The step
computes the same either way; the trace says which. -/

/-- Whether the trace of the run of a kernel by one thread is synchronized. -/
def ordered (body : List Stmt) : Option Bool :=
  (world body 1).map fun (m, M) =>
    Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m
      (List.replicate (prologue.length + instructions body + 1) ⟨0, 0⟩) ⟨M, []⟩)

example : (ordered [ins "cp" ["async", "ca", "shared", "global"] [at_ "mb", at_ "g", n 8],
      init "mb" 1],
    ordered [ins "cp" ["async", "ca", "shared", "global"] [at_ "mb", at_ "g", n 8],
      ins "cp" ["async", "wait_all"] [], init "mb" 1])
    = (some false, some true) := by decide +kernel

/-! ### Two threads hand a value over, twice

`handoff` of the probe. Thread 0 gives, thread 1 takes, through `cell`; `mb` says that a
value is there, `mb2` that it was taken. Each object is for one arrival, and a round is a
phase of both:

```
thread 0                               thread 1
  st.shared.u32 [cell], 111
  mbarrier.arrive _, [mb]
                                         wait for phase 0 of mb
                                         ld.shared.u32 %c, [cell]      -> word 0 of g
                                         mbarrier.arrive _, [mb2]
  wait for phase 0 of mb2
  st.shared.u32 [cell], 222
  mbarrier.arrive _, [mb]
                                         wait for phase 1 of mb
                                         ld.shared.u32 %c, [cell]      -> word 1 of g
                                         mbarrier.arrive _, [mb2]
  wait for phase 1 of mb2
```

A wait is a loop around `mbarrier.try_wait.parity`. Before it, thread 0 initializes both
objects and the two meet at `bar.sync 0`. The second object is what lets thread 0 arrive
at `mb` in phase 1: thread 1 has waited for phase 0 by then. -/

/-- A loop around `mbarrier.try_wait.parity` until it answers yes. -/
def await (label obj : String) (parity : Nat) : List Stmt :=
  [L label, testParity obj parity "try_wait", ins "bra" [] [r label] (gd "%p" true)]

/-- The kernel; with `late` thread 0 stores after it has arrived, and not before. -/
def handoff (late : Bool) : List Stmt :=
  let give (v : Nat) : List Stmt :=
    let store := [ins "mov" ["u32"] [r "%v", n v], ins "st" ["shared", "u32"] [at_ "cell", r "%v"]]
    if late then [arrive sink "mb"] ++ store else store ++ [arrive sink "mb"]
  let take (k : Nat) : List Stmt :=
    [ins "ld" ["shared", "u32"] [r "%c", at_ "cell"]] ++ cnt k ++ [arrive sink "mb2"]
  [init "mb" 1 (gd "%z"), init "mb2" 1 (gd "%z"), ins "bar" ["sync"] [n 0],
   ins "bra" [] [r "take"] (gd "%z" true)] ++
  give 111 ++ await "w0" "mb2" 0 ++ give 222 ++ await "w1" "mb2" 1 ++ [ret, L "take"] ++
  await "t0" "mb" 0 ++ take 0 ++ await "t1" "mb" 1 ++ take 1

/-- The states of the four arrivals, two in phase 0 and two in phase 1: what the device
returns for such arrivals in the kernels that store their states (`self`, `drop`). The
probe of this kernel does not store them. -/
def states : List Nat :=
  [0x7ffff80000000000, 0x7ffff80000000000, 0xfffff80000000000, 0xfffff80000000000]

/-- **A run by a rule for who is next.** At step `k` the thread `order[k mod length]`
takes a step if it can, otherwise the first thread that can. The run ends when no thread
can step, or after `fuel` steps. With it the schedule that was taken. -/
def drive (m : LModule IForm) (order : List Nat) :
    Nat → Nat → Exec → List ThreadId → Except Stop (Exec × List ThreadId)
  | 0, _, s, acc => .ok (s, acc.reverse)
  | fuel + 1, k, s, acc =>
    let ready (j : Nat) : Bool :=
      s.machine.running ⟨0, j⟩ && Step.ready PTX.Instructions.semantics m ⟨0, j⟩ s
    match (order.drop (k % order.length) ++ order.take (k % order.length) ++ [0, 1]).find? ready with
    | none   => .ok (s, acc.reverse)
    | some j =>
      match Step.step PTX.Instructions.semantics m ⟨0, j⟩ s with
      | .error e => .error e
      | .ok s'   => drive m order fuel (k + 1) s' (⟨0, j⟩ :: acc)

/-- What a run of the kernel by two threads under a rule gives: whether both threads
have returned, the two words thread 1 stored, how many steps were taken, and whether the
trace of the run is synchronized. -/
def handed (late : Bool) (order : List Nat) :
    Option (Bool × List (Option Nat) × Nat × Bool) :=
  (world (handoff late) 2).bind fun (m, M) =>
    match drive m order 400 0 ⟨M, states⟩ [] with
    | .error _      => none
    | .ok (s, ids)  =>
      some (s.machine.done, words 2 s, ids.length,
        Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, states⟩))

-- Whoever is given the turn, thread 1 gets 111 and then 222, as on the device, and every
-- two operations on `cell` are ordered through the phases of the two objects. The runs
-- differ in how often a thread asks before the answer is yes.
example : handed false [0, 1] = some (true, [some 111, some 222], 57, true) := by decide +kernel
example : handed false [1, 0] = some (true, [some 111, some 222], 57, true) := by decide +kernel
example : handed false [0, 0, 0, 1] = some (true, [some 111, some 222], 81, true) := by
  decide +kernel
example : handed false [1, 1, 1, 0] = some (true, [some 111, some 222], 65, true) := by
  decide +kernel

/-! #### A store after the arrival is not ordered

"There is no ordering and visibility guarantee for memory accesses requested by the thread
after `mbarrier.arrive` having release semantics and prior to `mbarrier.test_wait`." With
the store after the arrival the trace is not synchronized, under every rule; and what
thread 1 gets depends on who is given the turn. -/

example : handed true [0, 1] = some (true, [some 111, some 222], 49, false) := by decide +kernel
example : handed true [1, 1, 1, 0] = some (true, [some 0, some 111], 49, false) := by
  decide +kernel

/-- The arrivals with release semantics and the waits with acquire semantics that were
answered yes, in a run of the kernel under a rule: the thread, whether it is a wait, the
offset of the object, which object it is, and the phase. -/
def syncs (late : Bool) (order : List Nat) : Option (List (Nat × Bool × Nat × Nat × Nat)) :=
  (world (handoff late) 2).bind fun (m, M) =>
    match drive m order 400 0 ⟨M, states⟩ [] with
    | .error _     => none
    | .ok (_, ids) =>
      some ((Trace.ofRun PTX.Instructions.semantics m ids ⟨M, states⟩).filterMap fun e =>
        match e with
        | .release j p _ => some (j.thread, false, p.addr, p.life, p.phase)
        | .acquire j p => some (j.thread, true, p.addr, p.life, p.phase)
        | _            => none)

-- Thread 0 arrives at `mb` (offset 0, the first object) and thread 1 is answered yes for
-- that phase; thread 1 arrives at `mb2` (offset 8, the second) and thread 0 is answered
-- yes; and the same in phase 1. A wait that is answered no is no event.
example : syncs false [1, 1, 1, 0]
    = some [(0, false, 0, 0, 0), (1, true, 0, 0, 0), (1, false, 8, 1, 0), (0, true, 8, 1, 0),
            (0, false, 0, 0, 1), (1, true, 0, 0, 1), (1, false, 8, 1, 1), (0, true, 8, 1, 1)] := by
  decide +kernel

/-! #### With `.relaxed` nothing is ordered

An arrival with `.relaxed.cta` "does not provide any memory ordering semantics and
visibility guarantees": the kernel computes the same, and its trace is not synchronized. -/

/-- The kernel with the arrivals of thread 0 at `mb` relaxed. -/
def relaxed : List Stmt :=
  (handoff false).map fun st =>
    if st == arrive sink "mb" then arrive sink "mb" [] ["relaxed", "cta"] else st

example : ((world relaxed 2).bind fun (m, M) =>
      match drive m [0, 1] 400 0 ⟨M, states⟩ [] with
      | .error _     => none
      | .ok (s, ids) =>
        some (words 2 s,
          Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, states⟩)))
    = some ([some 111, some 222], false) := by decide +kernel

/-! ### Copies an object tracks

`bulk`, `bulk, expected first` and `two bulk copies` of the probe: `cp.async.bulk` from
`g` to `buf`, tracked by `mb`. The bytes are copied when the copy is initiated; the
complete-tx is delivered before a later operation on `mb`, when the oracle says so. Asked
which of the signals that are pending have been delivered, it answers 0 for no more, or
`i + 1` for the signal at place `i`. So the oracle decides how often a thread asks before
the answer is yes, as the timing does on the device (`mbarrier.py --timing`). -/

/-- `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [buf+d], [g+a], size, [mb]` -/
def bulk (d a size : Nat) : Stmt :=
  ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"]
    [at_ "buf" d, at_ "g" a, n size, at_ "mb"]

/-- A loop around `mbarrier.try_wait` with a state, that in `%s0`, until it answers yes. -/
def poll (label : String) (state : String := "%s0") : List Stmt :=
  [L label, test "mb" (r state) "try_wait", ins "bra" [] [r label] (gd "%p" true)]

def load (k off : Nat) : List Stmt :=
  [ins "ld" ["shared", "u64"] [r "%x", at_ "buf" off], out k "%x"]

/-- What a run of a kernel by one thread gives under an oracle, with loops: whether the
thread has returned, the first `k` words of `g`, how many steps it took, whether the trace
is synchronized, and whether no signal is pending at the end. Nothing if the run stops. -/
def tracked (k : Nat) (body : List Stmt) (oracle : List Nat) :
    Option (Bool × List (Option Nat) × Nat × Bool × Bool) :=
  (world body 1).bind fun (m, M) =>
    match drive m [0] 200 0 ⟨M, oracle⟩ [] with
    | .error _     => none
    | .ok (s, ids) =>
      some (s.machine.done, words k s, ids.length,
        Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, oracle⟩),
        ((s.machine.mbars? 0).map (·.quiet)).getD false)

/-- Why such a run stops. -/
def trackedStop (body : List Stmt) (oracle : List Nat) : Option Stop :=
  (world body 1).bind fun (m, M) =>
    match drive m [0] 200 0 ⟨M, oracle⟩ [] with
    | .error e => some e
    | .ok _    => none

def state : Nat := 0x7ffff80000000000

/-- `bulk` of the probe. -/
def bulkKernel : List Stmt :=
  [init "mb" 1, bulk 0 64 32, arrive (r "%s0") "mb" [n 32] ["expect_tx"]] ++ poll "b0" ++
    load 0 0 ++ load 1 24

/-- `two bulk copies` of the probe. -/
def twoCopies : List Stmt :=
  [init "mb" 1, bulk 0 96 16, bulk 48 64 16, arrive (r "%s0") "mb" [n 32] ["expect_tx"]] ++
    poll "b2" ++ load 0 0 ++ load 1 48 ++ load 2 56

-- `bulk`: the thread gets what the device gave, whenever the completion is delivered:
-- before the expectation, before the arrival, or before the first wait. Each run takes
-- twelve steps, its trace is synchronized, and no signal is pending at the end.
example : tracked 2 bulkKernel [1, state]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 12, true, true) := by
  decide +kernel
example : tracked 2 bulkKernel [0, 1, state]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 12, true, true) := by
  decide +kernel
example : tracked 2 bulkKernel [0, 0, state, 1]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 12, true, true) := by
  decide +kernel
-- Delivered before the fourth wait: three waits answer no, and the run takes six steps
-- more.
example : tracked 2 bulkKernel [0, 0, state, 0, 0, 0, 1]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 18, true, true) := by
  decide +kernel
-- An oracle that says no and then has no answer left: under it there is no run that goes
-- on. A statement that every behaviour can be continued to the end is, for such a kernel,
-- about a longer oracle.
example : trackedStop bulkKernel [0, 0, state, 0, 0] = some .noAnswer := by decide +kernel
-- The operations of the run: whether it is a store, its size, the copy it is of, and
-- whether it is of the asynchronous proxy. The two chunks of the copy are, and the
-- store of the initialization, the loads and the stores of the thread are not. Each use
-- of the object is a load of its eight bytes: when it begins to track the copy, at the
-- expectation, at the arrival and at the wait (so that the initialization has to be
-- visible to a thread that uses the object; found in a review).
example : ((world bulkKernel 1).bind fun (m, M) =>
      match drive m [0] 200 0 ⟨M, [1, state]⟩ [] with
      | .error _     => none
      | .ok (_, ids) =>
        some ((Trace.ofRun PTX.Instructions.semantics m ids ⟨M, [1, state]⟩).filterMap fun e =>
          match e with
          | .op o => some (o.write, o.size, o.copy, o.proxy == .async)
          | _     => none))
    = some [(true, 8, none, false), (false, 8, none, false), (false, 16, some 0, true),
        (true, 16, some 0, true), (false, 16, some 0, true), (true, 16, some 0, true),
        (false, 8, none, false), (false, 8, none, false), (false, 8, none, false),
        (false, 8, none, false), (true, 8, none, false), (false, 8, none, false),
        (true, 8, none, false)] := by
  decide +kernel
-- `bulk, expected first`
example : tracked 2 ([init "mb" 1, arrive (r "%s0") "mb" [n 32] ["expect_tx"], bulk 0 64 32] ++
      poll "b1" ++ load 0 0 ++ load 1 24) [state, 0, 1]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 14, true, true) := by
  decide +kernel
-- `two bulk copies`: the signals are delivered in either order, together or apart. In
-- the first run the second copy completes before the first wait, which answers no, and
-- the first copy before the second wait.
example : tracked 3 twoCopies [0, 0, 0, state, 2, 0, 1]
    = some (true, [some 0x5555555555555555, some 0x1111111111111111, some 0x2222222222222222],
        17, true, true) := by decide +kernel
example : tracked 3 twoCopies [1, 1, state]
    = some (true, [some 0x5555555555555555, some 0x1111111111111111, some 0x2222222222222222],
        15, true, true) := by decide +kernel

/-! #### `cp.async.mbarrier.arrive`

`copy and arrive`, `two copies and arrive`, `copy and arrive, noinc`, `noinc alone` and
`arrive without a copy` of the probe: copies of `cp.async` from `g` to `buf`, and the
arrival the system performs at `mb` when they are complete. The arrival is a signal that
is pending, as the completion of a bulk copy is, and the oracle says when it is
delivered. -/

/-- `cp.async.ca.shared.global [buf+d], [g+a], 16` -/
def copy (d a : Nat) : Stmt :=
  ins "cp" ["async", "ca", "shared", "global"] [at_ "buf" d, at_ "g" a, n 16]

/-- `cp.async.mbarrier.arrive{.mods}.shared.b64 [mb]` -/
def systemArrives (mods : List String := []) : Stmt :=
  ins "cp" (["async", "mbarrier", "arrive"] ++ mods ++ ["shared", "b64"]) [at_ "mb"]

/-- The state of an arrival while two are pending, as the device gives it. -/
def state2 : Nat := 0x7ffff00000000000

/-- `copy and arrive` of the probe. -/
def copyArrive : List Stmt :=
  [init "mb" 1, copy 0 64, systemArrives, arrive (r "%s0") "mb"] ++ poll "c0" ++ load 0 0 ++
    load 1 8

-- `copy and arrive`: the object is for one arrival, and the instruction adds one for the
-- system's. Whether the system arrives before the thread or after, the thread gets what
-- the device gave, the trace is synchronized (the copy is before the load of the thread
-- through the phase its arrival landed in), and no signal is pending at the end.
example : tracked 2 copyArrive [1, state]
    = some (true, [some 0x1111111111111111, some 0x2222222222222222], 13, true, true) := by
  decide +kernel
example : tracked 2 copyArrive [0, state2, 1]
    = some (true, [some 0x1111111111111111, some 0x2222222222222222], 13, true, true) := by
  decide +kernel
-- Delivered before the third wait: two waits answer no.
example : tracked 2 copyArrive [0, state2, 0, 0, 1]
    = some (true, [some 0x1111111111111111, some 0x2222222222222222], 17, true, true) := by
  decide +kernel
example : trackedStop copyArrive [0, state2, 0, 0] = some .noAnswer := by decide +kernel
-- `two copies and arrive`: the arrival is for both.
example : tracked 2 ([init "mb" 1, copy 0 64, copy 16 96, systemArrives, arrive (r "%s0") "mb"] ++
      poll "c1" ++ load 0 0 ++ load 1 16) [0, state2, 1]
    = some (true, [some 0x1111111111111111, some 0x5555555555555555], 14, true, true) := by
  decide +kernel
-- `copy and arrive, noinc`: the object is initialized for two.
example : tracked 2 ([init "mb" 2, copy 0 64, systemArrives ["noinc"], arrive (r "%s0") "mb"] ++
      poll "c2" ++ load 0 0 ++ load 1 8) [1, state]
    = some (true, [some 0x1111111111111111, some 0x2222222222222222], 13, true, true) := by
  decide +kernel
-- `noinc alone`: the one arrival the object is for is the system's.
example : tracked 1 ([init "mb" 1, copy 0 64, systemArrives ["noinc"]] ++ await "c3" "mb" 0 ++
      load 0 0) [1]
    = some (true, [some 0x1111111111111111], 10, true, true) := by decide +kernel
example : tracked 1 ([init "mb" 1, copy 0 64, systemArrives ["noinc"]] ++ await "c3" "mb" 0 ++
      load 0 0) [0, 0, 1]
    = some (true, [some 0x1111111111111111], 14, true, true) := by decide +kernel
-- `arrive without a copy`: the system arrives all the same.
example : tracked 1 ([init "mb" 1, systemArrives, arrive (r "%s0") "mb"] ++ poll "c4" ++ pred 0)
      [0, state2, 1] = some (true, [some 1], 11, true, true) := by decide +kernel
-- The arrival is for the copies before the instruction ("all prior `cp.async`
-- operations"): a copy after it is not ordered with the load by the wait, and the trace
-- is not synchronized.
example : tracked 2 ([init "mb" 1, systemArrives, copy 0 64, arrive (r "%s0") "mb"] ++
      poll "c5" ++ load 0 0 ++ load 1 8) [1, state]
    = some (true, [some 0x1111111111111111, some 0x2222222222222222], 13, false, true) := by
  decide +kernel
-- Where no object is, where the pending count would pass its limit, and an invalidation
-- while the arrival is pending.
example : [trackedStop [systemArrives] [], trackedStop [init "mb" 1048575, systemArrives] [],
    trackedStop [init "mb" 1, copy 0 64, systemArrives, inval "mb"] [0]]
    = [some (.failed (.undefined (.violated "an mbarrier operation where no mbarrier object is"))),
       some (.failed (.undefined (.violated
         "cp.async.mbarrier.arrive: a pending count beyond 2^20 - 1"))),
       some (.failed (.undefined (.violated
         "mbarrier.inval of an object while an operation it tracks is in flight")))] := by
  decide +kernel

-- Without a state space the address is a generic one. That of `mb` is the object, also
-- as `mb2` less eight. A variable of global memory is not in the shared memory of the
-- CTA. And where the sum leaves the window of shared memory the form is not defined: the
-- generic address is an address of something else, while with `.shared` it is an address
-- of shared memory at which no object is.
def systemArrivesAt (obj : Operand) (mods : List String := []) : Stmt :=
  ins "cp" (["async", "mbarrier", "arrive"] ++ mods ++ ["b64"]) [obj]
def below (name : String) (k : Nat) : Operand := .brackets [.atom (.sum name (.un .neg (.int k)))]

example : tracked 1 ([init "mb" 1, copy 0 64, systemArrivesAt (at_ "mb") ["noinc"]] ++
      await "c6" "mb" 0 ++ load 0 0) [1]
    = some (true, [some 0x1111111111111111], 10, true, true) := by decide +kernel
example : tracked 1 ([init "mb" 1, copy 0 64, systemArrivesAt (below "mb2" 8) ["noinc"]] ++
      await "c7" "mb" 0 ++ load 0 0) [1]
    = some (true, [some 0x1111111111111111], 10, true, true) := by decide +kernel
example : [trackedStop [init "mb" 1, systemArrivesAt (at_ "g")] [],
    trackedStop [init "mb" 1, systemArrivesAt (at_ "mb" 0x10000)] [],
    trackedStop [init "mb" 1, systemArrivesAt (below "mb" 8)] [],
    trackedStop [init "mb" 1,
      ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [at_ "mb" 0x10000]] []]
    = [some (.failed (.undefined (.violated
         "an mbarrier that is not in the shared memory of the CTA"))),
       some (.failed (.unsupported
         "an address without a state space, formed from a variable, that leaves the memory of the variable")),
       some (.failed (.unsupported
         "an address without a state space, formed from a variable, that leaves the memory of the variable")),
       some (.failed (.undefined (.violated "an mbarrier operation where no mbarrier object is")))] := by
  decide +kernel

-- The rule is that of every address operand, so of `ld` and `st`: inside the window the
-- access without a state space is the access to the variable's space; past the window it
-- is not defined, where with `.shared` it is a fault of shared memory. Global memory has
-- no window: there the address must not be in one.
example : tracked 1 [ins "mov" ["u64"] [r "%x", n 7], ins "st" ["u64"] [at_ "buf" 8, r "%x"],
      ins "mov" ["u64"] [r "%x", n 0], ins "ld" ["u64"] [r "%x", at_ "buf" 8], out 0 "%x"] []
    = some (true, [some 7], 8, true, true) := by decide +kernel
example : [trackedStop [ins "ld" ["u64"] [r "%x", at_ "buf" 0x10000]] [],
    trackedStop [ins "ld" ["shared", "u64"] [r "%x", at_ "buf" 0x10000]] [],
    trackedStop [ins "ld" ["u64"] [r "%x", at_ "g" 0x10000]] [],
    -- from `g` at 0x100000 into the shared window, which begins at 0x30000
    trackedStop [ins "ld" ["u64"] [r "%x", below "g" 0xd0000]] [],
    trackedStop [ins "ld" ["global", "u64"] [r "%x", below "g" 0xd0000]] []]
    = [some (.failed (.unsupported
         "an address without a state space, formed from a variable, that leaves the memory of the variable")),
       some (.failed (.undefined (.fault .shared (.unmapped 65568 8)))),
       some (.failed (.undefined (.fault .global (.unmapped 1114112 8)))),
       some (.failed (.unsupported
         "an address without a state space, formed from a variable, that leaves the memory of the variable")),
       some (.failed (.undefined (.fault .global (.unmapped 196608 8))))] := by decide +kernel

/-! #### The arrival is for the copies the thread has waited for, too

Thread 0 copies to `buf`, waits for the copy itself, and has the system arrive at `mb`,
which is for that one arrival. Both threads wait for the phase and load the first word:

```
both       @%z mbarrier.init [mb], 1
           bar.sync 0
thread 0   cp.async [buf], [g+64], 16;  cp.async.wait_all
           cp.async.mbarrier.arrive.noinc [mb]
both       wait for phase 0 of mb;  ld.shared.u64 %x, [buf]    -> word 0 or 1 of g
```

"All prior `cp.async` operations initiated by the executing thread" are complete when the
system arrives, so the copy is before the load of thread 1 as well, which has nothing
else to order it. -/

def waitedCopy : List Stmt :=
  [init "mb" 1 (gd "%z"), ins "bar" ["sync"] [n 0],
   ins "cp" ["async", "ca", "shared", "global"] [at_ "buf", at_ "g" 64, n 16] (gd "%z"),
   ins "cp" ["async", "wait_all"] [] (gd "%z"),
   ins "cp" ["async", "mbarrier", "arrive", "noinc", "shared", "b64"] [at_ "mb"] (gd "%z")] ++
  await "v0" "mb" 0 ++
  [ins "ld" ["shared", "u64"] [r "%x", at_ "buf"],
   ins "st" ["global", "u64"] [at_ "g", r "%x"] (gd "%z"),
   ins "st" ["global", "u64"] [at_ "g" 8, r "%x"] (gd "%z" true)]

/-- What a run of that kernel by two threads under a rule gives: whether both have
returned, the two words, whether the trace is synchronized, and whether no signal is
pending at the end. -/
def waitedRun (order oracle : List Nat) : Option (Bool × List (Option Nat) × Bool × Bool) :=
  (world waitedCopy 2).bind fun (m, M) =>
    match drive m order 400 0 ⟨M, oracle⟩ [] with
    | .error _     => none
    | .ok (s, ids) =>
      some (s.machine.done, words 2 s,
        Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, oracle⟩),
        ((s.machine.mbars? 0).map (·.quiet)).getD false)

example : waitedRun [0, 1] [1]
    = some (true, [some 0x1111111111111111, some 0x1111111111111111], true, true) := by
  decide +kernel
example : waitedRun [1, 0] [0, 0, 1]
    = some (true, [some 0x1111111111111111, some 0x1111111111111111], true, true) := by
  decide +kernel
example : waitedRun [1, 1, 1, 0] [0, 1]
    = some (true, [some 0x1111111111111111, some 0x1111111111111111], true, true) := by
  decide +kernel

/-! #### A copy that completed in an earlier phase

`later phase`: thread 0 starts a bulk copy to `buf` that `mb` tracks, expects its bytes
and arrives. It does not wait for that phase; thread 1 does, and returns. Then thread 0
arrives at `mb` again, in phase 1, waits for that phase and loads the first word of `buf`:

```
both       @%z mbarrier.init [mb], 1
           bar.sync 0
thread 0   cp.async.bulk [buf], [g+64], 32, [mb]
           mbarrier.arrive.expect_tx _, [mb], 32
thread 1   wait for phase 0 of mb;  ret
thread 0   mbarrier.arrive _, [mb]
           wait for phase 1 of mb;  ld.shared.u64 %x, [buf]    -> word 0 of g
```

A wait with acquire semantics that is answered yes makes visible "all `cp.async.bulk`
asynchronous operations using the same `mbarrier` object requested prior, in program
order, to `mbarrier.arrive` having release semantics during the completed phase"
(9.7.15.16.19). The completion of the copy landed in phase 0, which thread 0 has not
waited for, so the copy is before its load through its own arrival in phase 1 and
nothing else. (The four `mov` give thread 1 the time to wait before thread 0 arrives
again: an arrival in a phase needs that a wait was answered yes for the phase before.) -/

/-- The kernel; `mods` are those of the second arrival of thread 0, and with `early` the
thread loads before its wait and not after. -/
def laterPhase (mods : List String := []) (early : Bool := false) : List Stmt :=
  [init "mb" 1 (gd "%z"), ins "bar" ["sync"] [n 0],
   ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"]
     [at_ "buf", at_ "g" 64, n 32, at_ "mb"] (gd "%z"),
   mbarrier "arrive" [sink, at_ "mb", n 32] ["expect_tx"] (gd "%z"),
   ins "bra" [] [r "past"] (gd "%z")] ++ await "p0" "mb" 0 ++
  [ret, L "past", ins "mov" ["u32"] [r "%v", n 0], ins "mov" ["u32"] [r "%v", n 0],
   ins "mov" ["u32"] [r "%v", n 0], ins "mov" ["u32"] [r "%v", n 0],
   arrive sink "mb" [] mods] ++
  (if early then load 0 0 else []) ++ await "p1" "mb" 1 ++ (if early then [] else load 0 0)

/-- What a run of such a kernel by two threads under a rule gives: whether both have
returned, the first word of `g`, how many steps were taken, whether the trace is
synchronized, and whether no signal is pending at the end. -/
def laterRun (body : List Stmt) (order : List Nat) :
    Option (Bool × List (Option Nat) × Nat × Bool × Bool) :=
  let oracle := [1, 0x7ffff80000000000, 0xfffff80000000000]
  (world body 2).bind fun (m, M) =>
    match drive m order 400 0 ⟨M, oracle⟩ [] with
    | .error _     => none
    | .ok (s, ids) =>
      some (s.machine.done, words 1 s, ids.length,
        Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, oracle⟩),
        ((s.machine.mbars? 0).map (·.quiet)).getD false)

-- Under both rules for who is next the thread gets the copied word and the trace is
-- synchronized.
example : laterRun laterPhase [0, 1]
    = some (true, [some 0x1111111111111111], 28, true, true) := by decide +kernel
example : laterRun laterPhase [1, 0]
    = some (true, [some 0x1111111111111111], 28, true, true) := by decide +kernel
-- With the second arrival `.relaxed` it is not: that arrival is what orders the two. And
-- with the load before the wait it is not: the wait is what the sentence is about.
example : laterRun (laterPhase ["relaxed", "cta"]) [0, 1]
    = some (true, [some 0x1111111111111111], 28, false, true) := by decide +kernel
example : laterRun (laterPhase [] true) [0, 1]
    = some (true, [some 0x1111111111111111], 28, false, true) := by decide +kernel
-- (That the arrival of `mbarrier.arrive_drop` does not order the two, and the other
-- limits of the rule, are tried on traces written by hand in `Fence.lean`: in this
-- kernel a drop would leave the object with no arrival to expect.)
-- The events of the first run at the object: the completion of the copy is
-- delivered in phase 0 (kind 2), thread 0 arrives in phase 0 (kind 0), thread 1 is
-- answered yes for it (kind 1), and thread 0 arrives and is answered yes in phase 1.
example : ((world laterPhase 2).bind fun (m, M) =>
      let oracle := [1, 0x7ffff80000000000, 0xfffff80000000000]
      match drive m [0, 1] 400 0 ⟨M, oracle⟩ [] with
      | .error _     => none
      | .ok (_, ids) =>
        some ((Trace.ofRun PTX.Instructions.semantics m ids ⟨M, oracle⟩).filterMap fun e =>
          match e with
          | .release j p _ => some (j.thread, 0, p.phase)
          | .acquire j p   => some (j.thread, 1, p.phase)
          | .deliver j _ p => some (j.thread, 2, p.phase)
          | _              => none))
    = some [(0, 2, 0), (0, 0, 0), (1, 1, 0), (0, 0, 1), (0, 1, 1)] := by decide +kernel

/-! #### What the trace says, and what has no meaning -/

-- A load of the destination before the wait gets the copied bytes in the model, and the
-- trace is not synchronized. A store to the destination before the copy is not ordered
-- with it either: the copy is in the asynchronous proxy. It is with `fence.proxy.async`
-- between the two.
example : tracked 2 ([init "mb" 1, bulk 0 64 32] ++ load 0 0 ++
      [arrive (r "%s0") "mb" [n 32] ["expect_tx"]] ++ poll "b0" ++ load 1 24) [1, state]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 12, false, true) := by
  decide +kernel
example : tracked 2 ([init "mb" 1, ins "mov" ["u64"] [r "%x", n 7],
      ins "st" ["shared", "u64"] [at_ "buf", r "%x"], bulk 0 64 32,
      arrive (r "%s0") "mb" [n 32] ["expect_tx"]] ++ poll "b0" ++ load 0 0 ++ load 1 24)
      [1, state]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 14, false, true) := by
  decide +kernel
example : tracked 2 ([init "mb" 1, ins "mov" ["u64"] [r "%x", n 7],
      ins "st" ["shared", "u64"] [at_ "buf", r "%x"], ins "fence" ["proxy", "async"] [],
      bulk 0 64 32, arrive (r "%s0") "mb" [n 32] ["expect_tx"]] ++ poll "b0" ++ load 0 0 ++
      load 1 24) [1, state]
    = some (true, [some 0x1111111111111111, some 0x4444444444444444], 15, true, true) := by
  decide +kernel
-- A thread that returns without a wait leaves a signal pending.
example : tracked 0 [init "mb" 1, bulk 0 64 32] [] = some (true, [], 5, true, false) := by
  decide +kernel
-- An object cannot be invalidated while a copy it tracks is in flight; it can when the
-- completion has been delivered. A destination that is not a multiple of 16, a size from
-- a register that is not, and a copy tracked where no object is, have no meaning. And an
-- oracle that names a signal that is not pending gives no run.
example : [trackedStop [init "mb" 1, bulk 0 64 32, inval "mb"] [0],
    trackedStop [init "mb" 1, bulk 0 64 32, inval "mb"] [1, 5],
    trackedStop [init "mb" 1, bulk 8 64 32] [],
    trackedStop [init "mb" 1, ins "mov" ["u32"] [r "%v", n 24],
      ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"]
        [at_ "buf", at_ "g" 64, r "%v", at_ "mb"]] [],
    trackedStop [bulk 0 64 32] [],
    trackedStop [init "mb" 1, bulk 0 64 32, arrive (r "%s0") "mb"] [5, state]]
    = [some (.failed (.undefined (.violated
         "mbarrier.inval of an object while an operation it tracks is in flight"))),
       none,
       some (.failed (.undefined
         (.violated "cp.async.bulk: an address that is not a multiple of 16"))),
       some (.failed (.undefined
         (.violated "cp.async.bulk: a size that is not a multiple of 16"))),
       some (.failed (.undefined (.violated "an mbarrier operation where no mbarrier object is"))),
       some .noAnswer] := by decide +kernel

-- A size of 0 does not excuse an address that is not a multiple of 16; with both
-- aligned it is a copy of nothing, whose completion is pending like any other.
example : (trackedStop [init "mb" 1, bulk 8 64 0] [], trackedStop [init "mb" 1, bulk 0 68 0] [],
    (tracked 0 [init "mb" 1, bulk 0 64 0] []).map (·.2.2.2.2))
    = (some (.failed (.undefined
         (.violated "cp.async.bulk: an address that is not a multiple of 16"))),
       some (.failed (.undefined
         (.violated "cp.async.bulk: an address that is not a multiple of 16"))),
       some false) := by decide +kernel

/-! #### A buffer that is filled again

Two copies to the same bytes, the second after the thread has seen the first complete:
both are in the asynchronous proxy and of one thread block, so they are ordered, and the
trace is synchronized. With a load of the buffer in between it is not: the load is in the
generic proxy. It is with `fence.proxy.async` after the load, one that covers shared
memory. -/

/-- Fill `buf`, wait, do `between`, fill it again, wait, and load. -/
def refill (between : List Stmt) : List Stmt :=
  [init "mb" 1, bulk 0 64 16, arrive (r "%s0") "mb" [n 16] ["expect_tx"]] ++ poll "r0" ++
    between ++ [bulk 0 80 16, arrive (r "%s1") "mb" [n 16] ["expect_tx"]] ++ poll "r1" "%s1" ++
    load 0 0

def fence (mods : List String) (g : Option Guard := none) : Stmt := ins "fence" mods [] g

example : tracked 1 (refill []) [1, state, 1, 0xfffff80000000000]
    = some (true, [some 0x3333333333333333], 14, true, true) := by decide +kernel
example : tracked 2 (refill (load 1 0)) [1, state, 1, 0xfffff80000000000]
    = some (true, [some 0x3333333333333333, some 0x1111111111111111], 16, false, true) := by
  decide +kernel
-- With the fence the thread computes the same in one step more, and the trace is
-- synchronized.
example : tracked 2 (refill (load 1 0 ++ [fence ["proxy", "async"]]))
      [1, state, 1, 0xfffff80000000000]
    = some (true, [some 0x3333333333333333, some 0x1111111111111111], 17, true, true) := by
  decide +kernel
example : (tracked 2 (refill (load 1 0 ++ [fence ["proxy", "async", "shared::cta"]]))
      [1, state, 1, 0xfffff80000000000]).map (·.2.2.2.1) = some true := by decide +kernel
example : (tracked 2 (refill (load 1 0 ++ [fence ["proxy", "async", "shared::cluster"]]))
      [1, state, 1, 0xfffff80000000000]).map (·.2.2.2.1) = some true := by decide +kernel
-- Not with a fence for global memory, with the fence before the load, with a memory
-- fence, or with `membar`.
example : [refill (load 1 0 ++ [fence ["proxy", "async", "global"]]),
      refill ([fence ["proxy", "async"]] ++ load 1 0),
      refill (load 1 0 ++ [fence ["sc", "sys"]]),
      refill (load 1 0 ++ [ins "membar" ["gl"] []]),
      refill (load 1 0 ++ [fence ["proxy", "alias"]])].map
      (fun k => (tracked 2 k [1, state, 1, 0xfffff80000000000]).map (·.2.2.2.1))
    = [some false, some false, some false, some false, some false] := by decide +kernel

/-! #### Two threads read a buffer that is filled twice

`read and refill` of the probe. Thread 0 fills `buf` from global memory with a bulk copy
that `mb` tracks; both threads wait for the phase and load the first word; each executes
`fence.proxy.async.shared::cta` and they meet at a barrier; thread 0 fills the buffer
again, and both wait for the next phase and load:

```
both       @%z mbarrier.init [mb], 1
           bar.sync 0
thread 0   cp.async.bulk [buf], [g+64], 16, [mb];  mbarrier.arrive.expect_tx _, [mb], 16
both       wait for phase 0 of mb;  ld.shared.u64 %x, [buf]    -> word 0 or 1 of g
           fence.proxy.async.shared::cta
           bar.sync 0
thread 0   cp.async.bulk [buf], [g+80], 16, [mb];  mbarrier.arrive.expect_tx _, [mb], 16
both       wait for phase 1 of mb;  ld.shared.u64 %x, [buf]    -> word 2 or 3 of g
```

The load of thread 1 is before the second copy by its fence and the barrier, that of
thread 0 by its own fence. -/

/-- The kernel, with what both threads do after the first load (`after`) and what they do
after the barrier (`met`). -/
def reread (after met : List Stmt) : List Stmt :=
  let fill (a : Nat) : List Stmt :=
    [ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"]
       [at_ "buf", at_ "g" a, n 16, at_ "mb"] (gd "%z"),
     mbarrier "arrive" [sink, at_ "mb", n 16] ["expect_tx"] (gd "%z")]
  let get (k : Nat) : List Stmt :=
    [ins "ld" ["shared", "u64"] [r "%x", at_ "buf"],
     ins "st" ["global", "u64"] [at_ "g" (8 * k), r "%x"] (gd "%z"),
     ins "st" ["global", "u64"] [at_ "g" (8 * (k + 1)), r "%x"] (gd "%z" true)]
  [init "mb" 1 (gd "%z"), ins "bar" ["sync"] [n 0]] ++ fill 64 ++ await "a0" "mb" 0 ++ get 0 ++
    after ++ [ins "bar" ["sync"] [n 0]] ++ met ++ fill 80 ++ await "a1" "mb" 1 ++ get 2

/-- What a run of the kernel by two threads under a rule gives: whether both have
returned, the four words, whether the trace is synchronized, and whether no signal is
pending at the end. -/
def reads (after met : List Stmt) (order oracle : List Nat) :
    Option (Bool × List (Option Nat) × Bool × Bool) :=
  (world (reread after met) 2).bind fun (m, M) =>
    match drive m order 400 0 ⟨M, oracle⟩ [] with
    | .error _     => none
    | .ok (s, ids) =>
      some (s.machine.done, words 4 s,
        Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, oracle⟩),
        ((s.machine.mbars? 0).map (·.quiet)).getD false)

/-- `fence.proxy.async.shared::cta` -/
def fenceShared (g : Option Guard := none) : Stmt := fence ["proxy", "async", "shared::cta"] g

/-- An oracle under which each completion is delivered before the first operation on
`mb` after its copy, and one under which it is delivered after some waits were answered
no. The states are those the device returns for such arrivals. -/
def prompt : List Nat := [1, 0x7ffff80000000000, 1, 0xfffff80000000000]
def tardy : List Nat :=
  [0, 0, 0x7ffff80000000000, 0, 0, 1, 0, 0, 0xfffff80000000000, 0, 1]

-- Both threads get the first word of the first copy and then of the second, as on the
-- device, in these three runs, under two rules for who is given the turn and two
-- oracles for when the completions are delivered; the trace is synchronized, and no
-- signal is pending at the end.
example : reads [fenceShared] [] [0, 1] prompt
    = some (true, [some 0x1111111111111111, some 0x1111111111111111, some 0x3333333333333333,
        some 0x3333333333333333], true, true) := by decide +kernel
example : reads [fenceShared] [] [1, 1, 1, 0] prompt
    = some (true, [some 0x1111111111111111, some 0x1111111111111111, some 0x3333333333333333,
        some 0x3333333333333333], true, true) := by decide +kernel
example : reads [fenceShared] [] [1, 0] tardy
    = some (true, [some 0x1111111111111111, some 0x1111111111111111, some 0x3333333333333333,
        some 0x3333333333333333], true, true) := by decide +kernel
-- Without the fence the threads compute the same, and the trace is not synchronized.
example : (reads [] [] [0, 1] prompt).map (·.2.2) = some (false, true) := by decide +kernel
-- It is enough that thread 0 executes the fence after the barrier: it is after the
-- load of thread 1 there. Before the barrier it is not, and its fence orders its own
-- load only; nor is it enough that thread 1 alone executes one, for the load of thread 0.
example : (reads [] [fence ["proxy", "async"] (gd "%z")] [0, 1] prompt).map (·.2.2.1)
    = some true := by decide +kernel
example : (reads [fence ["proxy", "async"] (gd "%z")] [] [0, 1] prompt).map (·.2.2.1)
    = some false := by decide +kernel
example : (reads [fence ["proxy", "async"] (gd "%z" true)] [] [0, 1] prompt).map (·.2.2.1)
    = some false := by decide +kernel
-- A fence for global memory does not cover the buffer.
example : (reads [fence ["proxy", "async", "global"]] [] [0, 1] prompt).map (·.2.2.1)
    = some false := by decide +kernel

/-- The fences in the trace of a run: the thread, and what the fence is about. -/
def fences (order : List Nat) : Option (List (Nat × PTX.Fence)) :=
  (world (reread [fenceShared] []) 2).bind fun (m, M) =>
    match drive m order 400 0 ⟨M, prompt⟩ [] with
    | .error _     => none
    | .ok (_, ids) =>
      some ((Trace.ofRun PTX.Instructions.semantics m ids ⟨M, prompt⟩).filterMap fun e =>
        match e with
        | .fence j x _ => some (j.thread, x)
        | _          => none)

example : fences [0, 1] = some [(1, .async (some .shared)), (0, .async (some .shared))] := by
  decide +kernel

/-! #### A delivery at any time is a delivery before the next operation

`Mbar.anytime_eq`, on an object for one arrival that tracks a copy of 32 bytes: the
system delivers the completion after the arrival, and the wait that follows answers yes;
the same with the delivery moved up to the wait, as the kernel has it. -/

/-- An operation as something that happens to an object: a wait with the state `b`. -/
def waits (b : Nat) (o : Mbar) : Except Mbar.Refused (Mbar × Option Bool) :=
  .ok (o, o.names (.state (BitVec.ofNat 64 b)))

/-- An arrival that expects 32 bytes and returns the state 7. -/
def arrives (o : Mbar) : Except Mbar.Refused (Mbar × Option Bool) :=
  ((o.expect 32).bind (·.arrive 1 false false)).map fun o' =>
    ({ o' with tokens := o.token 7 false :: o'.tokens }, none)

example : ((fresh 1).map fun o =>
      ((Mbar.anytime [.act arrives, .act (waits 7), .deliver 0, .act (waits 7)]
          (o.attach ⟨0, 0, 0, 32, false, []⟩)).toOption.map (·.2),
       (Mbar.atOps [([], arrives), ([], waits 7), ([0], waits 7)]
          (o.attach ⟨0, 0, 0, 32, false, []⟩)).toOption.map (·.2)))
    = some (some [none, some false, some true], some [none, some false, some true]) := by
  decide +kernel

end PTX.Tests.Instructions.Mbarrier
