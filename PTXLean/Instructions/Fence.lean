module

public import PTXLean.Instructions.Address

/-!
# `membar`, `fence` (9.7.15.4)

**Status: pilot, defined in part.** "Enforce an ordering of memory operations."

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `membar.cta`, `membar.gl`, `membar.sys` | |
| `fence.scope`, `fence.sc.scope`, `fence.acq_rel.scope`, `fence.acquire.scope`, `fence.release.scope`, with the scopes `.cta`, `.cluster`, `.gpu`, `.sys` | with `.sync_restrict::shared::cta` or `.sync_restrict::shared::cluster`; `fence.mbarrier_init.release.cluster`; `fence.alias.sync_restrict::read.release.sys` |
| `fence.proxy.alias`, `membar.proxy.alias` | with `.acquire` or `.release` and a scope |
| `fence.proxy.async`, `fence.proxy.async.global`, `fence.proxy.async.shared::cta`, `fence.proxy.async.shared::cluster` | `fence.proxy.async::generic` with `.sync_restrict`; `fence.proxy.tensormap::generic`; the fences of the fabric proxy |

## What a fence does

Nothing to the machine. In the model a memory operation is performed when its instruction
is executed, and every thread sees it from then on: there is nothing for a fence to
enforce. What a fence is for is the order of the memory operations of an execution, which
says whether the model is one of the device at all (`docs/design.md`, 9.1). So each form
says what the fence is about (`PTX.Fence`), the kernel records it, and the trace of the
run has an event for it (`Core/Trace`).

* **A memory fence**, with its semantics and its scope. "If the optional `.sem` qualifier
  is absent, `.acq_rel` is assumed by default." "On `sm_70` and higher `membar` is a
  synonym for `fence.sc`, and the `membar` levels `cta`, `gl` and `sys` are synonymous
  with the `fence` scopes `cta`, `gpu` and `sys` respectively." The trace has the event,
  and orders by it (`Trace.carryFence`): `fence.sc` operations that are morally strong are
  ordered as the trace has them (the Fence-SC order, 8.9.3), and a fence with release or
  acquire semantics is the first or the last operation of a release or an acquire
  pattern (8.8), with the strong loads and stores of its thread.
* **`fence.proxy.async`**: "the memory ordering is established between the async proxy
  and the generic proxy", "limited only to operations performed on objects in the state
  space specified. If no state space is specified, then the memory ordering applies on
  all state spaces." This one orders: what a thread did in the generic proxy before the
  fence is before a copy of the asynchronous proxy that is started after it
  (`cp.async.bulk`; `Trace.step`). `.shared::cta` is the shared memory of the CTA of the
  thread, and `.shared::cluster` that of every CTA of its cluster (`Fence.asyncCluster`).
* **`fence.proxy.alias`**, for "memory accesses performed using virtually aliased
  addresses to the same memory location". The model has no such addresses: every
  location has one address in a memory. The event is there and orders nothing.

## Where the model follows `ptxas`, and where the spec

Follows `ptxas` where it is narrower than the text of the spec (CUDA 13.2):

* `membar.proxy` goes with `.alias` only, where the syntax of the spec has every proxy
  kind;
* a bi-directional proxy fence has no `.sem` and no scope ("bi-directional proxy fences
  [...] do not have a `.scope` qualifier", against the second line of the syntax), but
  for `.alias` with `.acquire` or `.release` from PTX 9.4 on, which this `ptxas` does not
  know and which is not defined here.

Follows the spec where `ptxas` takes more (STRICTER): the semantics come before the scope
(`ptxas` takes `fence.cta.sc`), and `.sync_restrict` after the semantics.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Fence.lean`); the features against `ptxas` on every
version and target (`scripts/probes/gating.py`); a kernel that reads a buffer and fills it
again on an RTX 5090 (`scripts/probes/mbarrier.py`), the same in the model, where its
trace is synchronized with the fence and not without. The step of a fence has a law
(`Fence.step`, `Instructions/Steps.lean`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Fence

/-- A decoded instruction: what the fence is about, and the features of the way it is
written. -/
structure Form where
  what  : PTX.Fence
  needs : List Feature
deriving DecidableEq, Repr

/-- "`membar.{cta,gl}` introduced in PTX ISA version 1.4", "supported on all target
architectures". -/
def membarFeature : Feature := ⟨"membar"⟩

/-- "`membar.sys` introduced in PTX ISA version 2.0", "requires `sm_20` or higher". -/
def membarSysFeature : Feature := ⟨"membar.sys"⟩

/-- "`fence` introduced in PTX ISA version 6.0", "requires `sm_70` or higher". -/
def feature : Feature := ⟨"fence"⟩

/-- "`membar.proxy` and `fence.proxy` introduced in PTX ISA version 7.5";
"`membar.proxy` requires `sm_60` or higher". -/
def membarProxyFeature : Feature := ⟨"membar.proxy"⟩

/-- "`membar.proxy` and `fence.proxy` introduced in PTX ISA version 7.5"; "`fence.proxy`
requires `sm_70` or higher". -/
def proxyFeature : Feature := ⟨"fence.proxy"⟩

/-- "`.cluster` scope qualifier introduced in PTX ISA version 7.8", and it "requires
`sm_90` or higher". -/
def clusterFeature : Feature := ⟨"fence with the scope .cluster"⟩

/-- "`fence.proxy.async` is introduced in PTX ISA version 8.0", and it "requires `sm_90`
or higher". -/
def asyncFeature : Feature := ⟨"fence.proxy.async"⟩

/-- "`.acquire` and `.release` qualifiers for `fence` instruction introduced in PTX ISA
version 8.6", and they "require `sm_90` or higher". -/
def semFeature : Feature := ⟨"fence with .acquire or .release"⟩

/-- The instruction is one of these. -/
def claims (i : LInstr) : Bool := i.opcode == "fence" || i.opcode == "membar"

/-- A scope, as it is written. -/
def scope? : String → Option MemScope
  | "cta"     => some .cta
  | "cluster" => some .cluster
  | "gpu"     => some .gpu
  | "sys"     => some .sys
  | _         => none

/-- The semantics of a memory fence, as they are written. -/
def order? : String → Option FenceOrder
  | "sc"      => some .sc
  | "acq_rel" => some .acqRel
  | "acquire" => some .acquire
  | "release" => some .release
  | _         => none

/-- A memory fence of `fence`. -/
def memory (order : FenceOrder) (scope : MemScope) : Form :=
  ⟨.memory order scope,
    feature :: (if order == .acquire || order == .release then [semFeature] else []) ++
      (if scope == .cluster then [clusterFeature] else [])⟩

/-- The forms without an operand that are valid and not defined: the fences that are
restricted to some operations (`.op_restrict`, `.sync_restrict`), the fences in one
direction between two proxies, and a proxy fence for aliases that has semantics. Those
with `::read`, with the fabric proxy and with `.alias` and semantics are of PTX 9.3 and
later, from the spec alone. -/
def restricted (mods : List String) : Bool :=
  match mods with
  | ["mbarrier_init", "release", "cluster"]
  | ["acquire", "sync_restrict::shared::cluster", "cluster"]
  | ["release", "sync_restrict::shared::cta", "cluster"]
  | ["proxy", "async::generic", "acquire", "sync_restrict::shared::cluster", "cluster"]
  | ["proxy", "async::generic", "release", "sync_restrict::shared::cta", "cluster"]
  | ["proxy", "async::generic", "release", "sync_restrict::shared::cluster::read", "cluster"]
  | ["alias", "sync_restrict::read", "release", "sys"] => true
  | ["proxy", "tensormap::generic", "release", s] => (scope? s).isSome
  | ["proxy", "alias", sem, s] => (sem == "acquire" || sem == "release") && (scope? s).isSome
  | ["proxy", kind, "alias", sem, "sys"] =>
    ["generic::fabric", "fabric::generic", "fabric::fabric"].contains kind &&
      (sem == "acquire" || sem == "release")
  | _ => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.operands with
  | [a, .atom (.imm c)] =>
    -- The one form with operands: `fence.proxy.tensormap::generic.acquire.scope [addr], 128`.
    match i.opcode, i.mods with
    | "fence", ["proxy", "tensormap::generic", "acquire", s] =>
      if (scope? s).isNone then invalid "fence: a scope is expected"
      else if c.int?.map (·.1.toNat) != some 128 then
        invalid "fence.proxy.tensormap::generic.acquire: the size is 128"
      else (Addr.of a).bind fun _ => unsupported "fence: the tensormap proxy"
    | _, _ => invalid "membar, fence: no operand is expected"
  | _ :: _ => invalid "membar, fence: no operand is expected"
  | [] =>
    if i.opcode == "membar" then
      match i.mods with
      | ["cta"]            => .ok ⟨.memory .sc .cta, [membarFeature]⟩
      | ["gl"]             => .ok ⟨.memory .sc .gpu, [membarFeature]⟩
      | ["sys"]            => .ok ⟨.memory .sc .sys, [membarSysFeature]⟩
      | ["proxy", "alias"] => .ok ⟨.alias, [membarProxyFeature]⟩
      | _ => invalid "membar: a level, .cta, .gl or .sys, or .proxy.alias is expected"
    else
      match i.mods with
      | ["proxy", "alias"]                    => .ok ⟨.alias, [proxyFeature]⟩
      | ["proxy", "async"]                    => .ok ⟨.async none, [asyncFeature]⟩
      | ["proxy", "async", "global"]          => .ok ⟨.async (some .global), [asyncFeature]⟩
      | ["proxy", "async", "shared::cta"]     => .ok ⟨.async (some .shared), [asyncFeature]⟩
      | ["proxy", "async", "shared::cluster"] => .ok ⟨.asyncCluster, [asyncFeature]⟩
      | [s] =>
        match scope? s with
        | some sc => .ok (memory .acqRel sc)
        | none    => invalid "fence: a scope is expected, .cta, .cluster, .gpu or .sys"
      | [o, s] =>
        match order? o, scope? s with
        | some ord, some sc => .ok (memory ord sc)
        | _, _ =>
          invalid "fence: the semantics, .sc, .acq_rel, .acquire or .release, and then a \
            scope are expected, or a proxy kind after .proxy"
      | mods =>
        if restricted mods then
          unsupported "fence: a fence that is restricted to some operations, one between \
            two proxies in one direction, and one for aliases with semantics"
        else invalid "fence: not a form of the instruction"

/-- A fence has no operand to read or write. -/
def Form.typed (_ : Form) : Bool := true

def decode (i : LInstr) : Except DecodeError Form :=
  (parse i).bind (checked Form.typed)

/-- What the form needs to be available. -/
def features (f : Form) : List Feature := f.needs

/-- What the instructions do: the fence is in the record of the run, and nothing
changes. -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.fence f.what).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end Fence

end Instructions

end PTX
