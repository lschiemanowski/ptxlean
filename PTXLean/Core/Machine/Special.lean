module

public import PTXLean.Core.Machine.Launch

/-!
# The values of the special registers: definitions

What a thread reads from a special register (chapter 10), for the registers whose value is
fixed while the launch runs: those computed from the launch and the position of the
thread, and those the environment sets (`SpecialReg.Source`). A register whose value may
change from one read to the next has no value here; the kernel asks the oracle.

A vector register has four components and the fourth is zero (10.1). The lane masks are
32 bits, for lanes 0 to 31.
-/

@[expose] public section

namespace PTX

namespace Launch

/-- The components of a register that is computed from the launch and the position. -/
def positionValue (l : Launch) (id : ThreadId) : SpecialReg → Option (List Nat)
  | .tid               => some (l.tid id.thread).toList
  | .ntid              => some l.block.toList
  | .laneid            => some [lane id.thread]
  | .ctaid             => some (l.ctaid id.cta).toList
  | .nctaid            => some l.grid.toList
  | .isExplicitCluster => some [if l.cluster.isSome then 1 else 0]
  | .clusterid         => some (l.clusterid id.cta).toList
  | .nclusterid        => some l.clusters.toList
  | .clusterCtaid      => some (l.clusterCtaid id.cta).toList
  | .clusterNctaid     => some l.clusterDim.toList
  | .clusterCtarank    => some [l.ctarank id.cta]
  | .clusterNctarank   => some [l.nctarank]
  | .lanemaskEq        => some [2 ^ lane id.thread]
  | .lanemaskLt        => some [2 ^ lane id.thread - 1]
  | .lanemaskLe        => some [2 ^ (lane id.thread + 1) - 1]
  | .lanemaskGe        => some [2 ^ 32 - 2 ^ lane id.thread]
  | .lanemaskGt        => some [2 ^ 32 - 2 ^ (lane id.thread + 1)]
  | .dynamicSmemSize   => some [l.dynamicShared]
  | _                  => none

/-- The components of a special register for a thread, if its value is fixed while the
launch runs and known. -/
def sregComps (l : Launch) (id : ThreadId) (r : SpecialReg) : Option (List Nat) :=
  match r.source with
  | .position    => l.positionValue id r
  | .environment => (l.envValue id.cta r).map ([·])
  | .varying     => none

/-- What a thread reads from a special register. `none` for a register the oracle answers,
and for one the environment sets but the launch record does not list. -/
def sreg? (l : Launch) (id : ThreadId) (r : SpecialReg) : Option (BitVec r.type.width) :=
  (l.sregComps id r).map fun cs => r.type.ofComponents fun i => BitVec.ofNat _ (cs.getD i 0)

end Launch

end PTX
