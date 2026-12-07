module

public import PTXLean.Core.Thread

/-!
# Launches: definitions

A machine is **one launch** of one kernel: a grid of CTAs (thread blocks), optionally
grouped into clusters, each CTA a block of threads (spec 2.2). What the host did before
the launch is the memory the machine starts with; other launches are outside the model.

A `Launch` is an **input**, like the memory layout it contains. It says what the host asks
for (the kernel, the dimensions, the dynamic shared memory) and what the environment fixes
for the whole launch (where things are, and the special registers the driver sets). The
core does not compute these. It says which launches can happen (`Launch.admissible`), and
a theorem about a program holds for every admissible launch. A launch that is not
admissible has no machine: on the device it is refused.

**Positions.** A CTA is named by its linear index in the grid and a thread by its linear
index in the CTA, with `x` running fastest (`Dim3.index`). Everything else is derived from
the two indices:

* `%tid` and `%ctaid` are the coordinates of the indices (10.1, 10.6).
* **Warps** are runs of `warpSize` consecutive threads of a CTA, and the lane of a thread
  is its index in the run: "each warp contains threads of consecutive, increasing thread
  IDs with the first warp containing thread 0" (3.1). That the thread ID meant there is
  the linear index is an assumption; on an RTX 5090, `%laneid` is the linear index modulo
  32 for every block shape tried, and a shuffle from lane 0 reads the thread at the start
  of the run (`scripts/probes/ids.ptx`). A warpgroup is four consecutive warps.
* **Clusters**: the cluster of a CTA and its place in the cluster are quotient and
  remainder of `%ctaid` by the cluster dimensions, and the rank is the linear index of
  that place (2.2.2; confirmed by the same probe).

`warpSize` is 32, the value the constant `WARP_SZ` has in `Syntax`.

**Cluster dimensions** are there if the host gives them or the kernel has a
`.reqnctapercluster` directive; then `%is_explicit_cluster` is true. Without them every
CTA is a cluster of its own.
-/

@[expose] public section

namespace PTX

universe u

/-- The number of threads in a full warp. -/
def warpSize : Nat := 32

/-! ## Three dimensions -/

/-- A shape or a position in up to three dimensions. An unused dimension of a shape is 1,
of a position 0. -/
structure Dim3 where
  x : Nat := 1
  y : Nat := 1
  z : Nat := 1
deriving DecidableEq, Repr

namespace Dim3

/-- The number of positions in a shape. -/
def count (d : Dim3) : Nat := d.x * d.y * d.z

/-- No dimension of the shape is empty. -/
def positive (d : Dim3) : Bool := decide (0 < d.x) && decide (0 < d.y) && decide (0 < d.z)

/-- The position is inside the shape. -/
def contains (d p : Dim3) : Bool := decide (p.x < d.x) && decide (p.y < d.y) && decide (p.z < d.z)

/-- The linear index of a position in a shape; `x` runs fastest. -/
def index (d p : Dim3) : Nat := p.x + d.x * (p.y + d.y * p.z)

/-- The position with a linear index. -/
def coord (d : Dim3) (i : Nat) : Dim3 := ⟨i % d.x, i / d.x % d.y, i / d.x / d.y⟩

def div (d c : Dim3) : Dim3 := ⟨d.x / c.x, d.y / c.y, d.z / c.z⟩
def mod (d c : Dim3) : Dim3 := ⟨d.x % c.x, d.y % c.y, d.z % c.z⟩
def mul (d c : Dim3) : Dim3 := ⟨d.x * c.x, d.y * c.y, d.z * c.z⟩
def add (d c : Dim3) : Dim3 := ⟨d.x + c.x, d.y + c.y, d.z + c.z⟩

/-- Every dimension of `d` is a multiple of that of `c`. -/
def divisibleBy (d c : Dim3) : Bool := d.x % c.x == 0 && d.y % c.y == 0 && d.z % c.z == 0

/-- The shape a directive such as `.maxntid 16, 16` gives; dimensions left out are 1. -/
def ofArgs (args : List Nat) : Dim3 := ⟨args.getD 0 1, args.getD 1 1, args.getD 2 1⟩

/-- The components as a vector register shows them; the fourth is zero. -/
def toList (d : Dim3) : List Nat := [d.x, d.y, d.z, 0]

end Dim3

/-- A thread of a launch. -/
structure ThreadId where
  /-- The linear index of its CTA in the grid. -/
  cta    : Nat
  /-- Its linear index in the CTA. -/
  thread : Nat
deriving DecidableEq, Repr

/-! ## Where the value of a special register comes from -/

/-- The three sources of a special register's value (chapter 10). -/
inductive SpecialReg.Source where
  /-- Computed from the launch and the position of the thread. -/
  | position
  /-- Set by the environment and fixed while the launch runs: a table in the launch
  record. -/
  | environment
  /-- May differ from one read to the next: the oracle answers. `%warpid` and `%smid` are
  here because they name the hardware slot a thread runs in "at the moment when read"
  (10.4, 10.8); on an RTX 5090 three consecutive warps had `%warpid` 2, 3 and 0. -/
  | varying
deriving DecidableEq, Repr

namespace SpecialReg

def source : SpecialReg → Source
  | tid | ntid | laneid | ctaid | nctaid => .position
  | isExplicitCluster | clusterid | nclusterid => .position
  | clusterCtaid | clusterNctaid | clusterCtarank | clusterNctarank => .position
  | lanemaskEq | lanemaskLe | lanemaskLt | lanemaskGe | lanemaskGt => .position
  | dynamicSmemSize => .position
  | warpid | smid | clock | clockHi | clock64 => .varying
  | pm _ | pm64 _ | globaltimer | globaltimerLo | globaltimerHi => .varying
  | _ => .environment

end SpecialReg

/-- For which threads the environment sets a register to one value. -/
inductive SpecialReg.Scope where
  /-- once for the launch -/
  | launch
  /-- for each cluster -/
  | cluster
  /-- for each CTA -/
  | cta
deriving DecidableEq, Repr

namespace SpecialReg

/-- The scope of a register the environment sets.

* per CTA: the per-CTA global memory (10.34), whether the CTA runs on a supplemental SM
  (10.37: "different CTAs of a cluster may read different values"), and `%envreg`, which
  "can contain cta-wide or grid-wide values" (10.27);
* per cluster: `%locality_domain_id` (10.36: "all threads within that cluster always read
  the same value");
* the others once for the launch. -/
def scope : SpecialReg → Scope
  | perctamemoryoffset | localityDomainSupplementalSm | envreg _ => .cta
  | localityDomainId => .cluster
  | _ => .launch

end SpecialReg

/-! ## The launch record -/

/-- One launch of a kernel. -/
structure Launch where
  /-- The kernel, as an index into the module's functions. -/
  entry         : Nat
  /-- The number of CTAs in each dimension (`%nctaid`). -/
  grid          : Dim3
  /-- The number of threads of a CTA in each dimension (`%ntid`). -/
  block         : Dim3
  /-- The number of CTAs of a cluster in each dimension, if the launch has cluster
  dimensions. -/
  cluster       : Option Dim3 := none
  /-- The bytes of shared memory each CTA gets beyond the `.shared` variables of the
  module (`%dynamic_smem_size`). -/
  dynamicShared : Nat := 0
  /-- Where the memory of the module is. -/
  layout        : Layout
  /-- What the assembler may choose at an instruction where it has a choice, by the
  function and the position of the instruction: the choices it may make there, and only
  0 where nothing is listed. Like the layout, it is fixed for the launch and not
  something a program decides. One choice listed is the choice, every time the
  instruction runs. Where several are listed the oracle says which, each time the
  instruction runs (`Sem.choice`): an assembler may turn one instruction into several,
  as when it unrolls a loop, and choose for each. The one choice so far is whether an
  addition without a rounding modifier is fused with a multiplication
  (`docs/design.md`, 8.6). -/
  choices       : List ((Nat × Nat) × List Nat) := []
  /-- What is taken to be true of the device where the spec leaves the result of an
  instruction open: for a name the instruction set gives a meaning, a bound on the error
  of the result, as that instruction understands it. Like the layout and the choices, it
  is fixed for the launch and not something a program decides. Where nothing is listed
  an instruction holds its result to nothing but what the spec says. A bound that is
  listed is an assumption about the device, with whatever evidence it was listed on; it
  is not something the model proves. So far it is for a floating-point `mma.sync`, of
  which the spec says that "the accumulation order, rounding and handling of subnormal
  inputs are unspecified" (`docs/design.md`, 8.6). -/
  accuracy      : List (String × Rat) := []
  /-- For each variable of the kernel, in the order of `LFunction.vars`: its place in the
  window of the kernel parameters, if it is one of them. -/
  params        : List (Option Placement) := []
  /-- The special registers the environment sets, each with its value: for a register of
  any scope, the value where the tables below list none. One that is listed nowhere has no
  value. -/
  env           : List (SpecialReg × Nat) := []
  /-- For each cluster, by its linear index in the grid of clusters: the registers the
  environment sets per cluster (`SpecialReg.scope`). -/
  envCluster    : List (List (SpecialReg × Nat)) := []
  /-- For each CTA: the registers the environment sets per CTA. -/
  envCta        : List (List (SpecialReg × Nat)) := []
deriving DecidableEq, Repr

namespace Launch

/-- The number of CTAs of a cluster in each dimension (`%cluster_nctaid`). -/
def clusterDim (l : Launch) : Dim3 := l.cluster.getD {}

/-- The number of clusters in each dimension (`%nclusterid`). -/
def clusters (l : Launch) : Dim3 := l.grid.div l.clusterDim

/-- The number of CTAs of a cluster (`%cluster_nctarank`). -/
def nctarank (l : Launch) : Nat := l.clusterDim.count

/-- `%ctaid` of a CTA. -/
def ctaid (l : Launch) (cta : Nat) : Dim3 := l.grid.coord cta

/-- `%clusterid` of a CTA: which cluster it is in. -/
def clusterid (l : Launch) (cta : Nat) : Dim3 := (l.ctaid cta).div l.clusterDim

/-- `%cluster_ctaid` of a CTA: its place in its cluster. -/
def clusterCtaid (l : Launch) (cta : Nat) : Dim3 := (l.ctaid cta).mod l.clusterDim

/-- `%cluster_ctarank` of a CTA: the linear index of its place in its cluster. -/
def ctarank (l : Launch) (cta : Nat) : Nat := l.clusterDim.index (l.clusterCtaid cta)

/-- The CTA that has rank `rank` in the cluster of `cta`. -/
def ctaOfRank (l : Launch) (cta rank : Nat) : Nat :=
  l.grid.index (((l.clusterid cta).mul l.clusterDim).add (l.clusterDim.coord rank))

/-- Two CTAs are in the same cluster. -/
def sameCluster (l : Launch) (a b : Nat) : Bool := l.clusterid a == l.clusterid b

/-- The linear index of the cluster of a CTA in the grid of clusters. -/
def clusterIndex (l : Launch) (cta : Nat) : Nat := l.clusters.index (l.clusterid cta)

/-- `%tid` of a thread. -/
def tid (l : Launch) (thread : Nat) : Dim3 := l.block.coord thread

/-- `%laneid` of a thread: its place in its warp. -/
def lane (thread : Nat) : Nat := thread % warpSize

/-- The warp of a thread, counted within its CTA. This is not `%warpid`, which names the
hardware slot the warp runs in at the moment. -/
def warp (thread : Nat) : Nat := thread / warpSize

/-- The warpgroup of a thread, counted within its CTA: four consecutive warps. -/
def warpgroup (thread : Nat) : Nat := thread / (4 * warpSize)

/-- The value the environment set for a register, for a thread of the given CTA: the one
listed for its CTA or its cluster, according to the scope of the register, and otherwise
the one listed for the launch. A register is looked up only in the table of its scope, so
that it has one value where the spec says it has (`envValue_sameCluster`,
`envValue_launch`). -/
def envValue (l : Launch) (cta : Nat) (r : SpecialReg) : Option Nat :=
  let own :=
    match r.scope with
    | .launch  => none
    | .cluster => (l.envCluster[l.clusterIndex cta]?).bind (·.lookup r)
    | .cta     => (l.envCta[cta]?).bind (·.lookup r)
  own.orElse fun _ => l.env.lookup r

/-- The thread is one of the launch. -/
def has (l : Launch) (id : ThreadId) : Bool :=
  decide (id.cta < l.grid.count) && decide (id.thread < l.block.count)

/-- The threads of a CTA that are in the given warp. -/
def warpThreads (l : Launch) (w : Nat) : List Nat :=
  (List.range l.block.count).filter fun t => warp t == w

variable {Form : Type u}

/-! ## Which launches can happen -/

/-- The launch respects one directive of the kernel (11.4, 11.8). On the device a launch
that does not is refused (`scripts/probes/launch.sh`).

* `.maxntid`: the block has no more threads than the product of the bounds.
* `.reqntid`: the block has exactly these dimensions.
* `.reqnctapercluster`: the launch has exactly these cluster dimensions. If the host gives
  none the driver uses those of the directive, so the launch record carries them.
* `.maxclusterrank`: a cluster has no more CTAs than this.
* `.explicitcluster`: the launch has cluster dimensions. -/
def tuningOk (l : Launch) (t : Tuning) : Bool :=
  if t.name == "maxntid" then decide (l.block.count ≤ (Dim3.ofArgs t.args).count)
  else if t.name == "reqntid" then l.block == Dim3.ofArgs t.args
  else if t.name == "reqnctapercluster" then l.cluster == some (Dim3.ofArgs t.args)
  else if t.name == "maxclusterrank" then decide (l.nctarank ≤ t.args.getD 0 0)
  else if t.name == "explicitcluster" then l.cluster.isSome
  else true

/-- The dimensions can be launched. No dimension is empty. A block has at most 1024 by
1024 by 64 threads (10.2) and at most 1024 in all; the last is not in the spec, but the
device refuses more. A grid has at most `2^31 - 1` by 65535 by 65535 CTAs (10.7). With
cluster dimensions, the grid is a whole number of clusters in each dimension, and a
cluster has fewer than `2^32` CTAs: `%cluster_nctarank` is a 32-bit register and
`%cluster_ctarank` is below it (10.16, 10.17). With that, every register computed from the
position holds its value in full (`positionValue_lt`).

The target of the module is not asked: clusters exist from `sm_90` on (2.2.2), but that is
a matter of the device, and an RTX 5090 launches a module for `sm_80` in clusters. -/
def dimsOk (l : Launch) : Bool :=
  l.grid.positive && l.block.positive &&
  decide (l.block.x ≤ 1024) && decide (l.block.y ≤ 1024) && decide (l.block.z ≤ 64) &&
  decide (l.block.count ≤ 1024) &&
  decide (l.grid.x < 2 ^ 31) && decide (l.grid.y ≤ 65535) && decide (l.grid.z ≤ 65535) &&
  match l.cluster with
  | none   => true
  | some c => c.positive && l.grid.divisibleBy c && decide (c.count < 2 ^ 32)

/-- The places of the kernel parameters fit the kernel `f`: there is one for each variable
that is a kernel parameter and none for the others; each has the size the declaration
gives, is at a multiple of the alignment and inside the parameter window; no two
overlap. -/
def paramsOk (l : Launch) (f : LFunction Form) : Bool :=
  l.params.length == f.vars.length &&
  ((f.vars.zipIdx.zip l.params).all fun ((v, i), p) =>
    match p with
    | none   => !f.isKernelParam i
    | some p =>
      f.isKernelParam i && v.size? == some p.size &&
      p.offset % (v.decl.alignment.getD 1) == 0 &&
      (decide (p.offset + p.size ≤ l.layout.windows.param.size) &&
        l.layout.windows.param.base % (v.decl.alignment.getD 1) == 0)) &&
  -- the parameters take no more bytes than PTX has for them (11.3.1), wherever they lie
  decide (((l.params.filterMap id).map (·.size)).foldl (· + ·) 0 ≤ f.config.version.paramLimit) &&
  apart (l.params.filterMap id)
where
  apart : List Placement → Bool
    | [] => true
    | p :: rest => rest.all p.disjoint && apart rest

/-- What the spec promises about the value of a register the environment sets, in a launch
of a kernel with the given directives. The value fits the register, and:

* `%nsmid`: not 0, since `%smid` "ranges from 0 to `%nsmid`-1" (10.8).
* `%nwarpid`: not 0: it is the "maximum number of warp identifiers" (10.5), and the warp
  of the thread that reads it has one.
* `%total_smem_size`: a multiple of the allocation unit, which is 128 or 256 bytes, and it
  includes the memory "allocated (statically and dynamically)" (10.30). Only the dynamic
  part is asked for: on an RTX 5090 a `.shared` variable the kernel does not use is not
  counted (`scripts/probes/smem-size.ptx`), so the size of the variables of the module is
  not a lower bound. If the launch also lists `%aggr_smem_size` and
  `%reserved_smem_offset_cap`, the three describe one allocation: the user's shared
  memory is the aggregate minus the reserved size, and the total is that, rounded up to
  the allocation unit, so less than 256 bytes more.
* `%aggr_smem_size`: includes the dynamic shared memory too, and the memory reserved for
  system software (10.31), whose size is `%reserved_smem_offset_cap` if the launch lists
  it (10.29). On an RTX 5090 it is exactly the user's shared memory plus that size
  (`scripts/probes/smem-size.ptx`).
* `%perctamemorysize`: a multiple of 1024; and either 0, on a driver that has no per-CTA
  global memory, or at least what `.minperctamemory` asks for (10.35).
* `%locality_domain_supplemental_sm`: 0 or 1 (10.37).

Not asked, because it is a matter of the device: that `%locality_domain_id` is below the
number of locality domains (10.36). -/
def valueOk (l : Launch) (tuning : List Tuning) (r : SpecialReg) (v : Nat) : Bool :=
  decide (v < 2 ^ r.type.width) &&
  match r with
  | .nsmid            => decide (0 < v)
  | .nwarpid          => decide (0 < v)
  | .totalSmemSize    =>
    v % 128 == 0 && decide (l.dynamicShared ≤ v) &&
      match l.env.lookup .aggrSmemSize, l.env.lookup .reservedSmemOffsetCap with
      | some aggr, some cap => decide (aggr ≤ v + cap) && decide (v + cap < aggr + 256)
      | _, _                => true
  | .aggrSmemSize     =>
    decide (l.dynamicShared + (l.env.lookup .reservedSmemOffsetCap).getD 0 ≤ v)
  | .perctamemorysize =>
    v % 1024 == 0 &&
      tuning.all fun t => t.name != "minperctamemory" || v == 0 || decide (t.args.getD 0 0 ≤ v)
  | .localityDomainSupplementalSm => decide (v ≤ 1)
  | _ => true

/-- The registers the environment sets are as the spec promises: each is one the
environment sets, listed in a table of its scope or for the whole launch, with a value of
the promised form. That a register has one value in a cluster or in the launch, where the
spec says so, needs no condition: `envValue` reads only the table of its scope. -/
def envOk (l : Launch) (tuning : List Tuning) : Bool :=
  let ok (scope : Option SpecialReg.Scope) (t : List (SpecialReg × Nat)) : Bool :=
    t.all fun (r, v) =>
      r.source == .environment && scope.all (r.scope == ·) && l.valueOk tuning r v
  ok none l.env && l.envCluster.all (ok (some .cluster)) && l.envCta.all (ok (some .cta))

/-- The launch is one the model covers:

* the layout is admissible, and the shared window holds a slice for each CTA of a cluster;
* the entry is a kernel with a body, and the module is in what the model is for: PTX 7.0
  or later, and all of its code for targets that have semantics here (`sm_70` or higher;
  `LModule.inScope`);
* the dimensions can be launched, and the directives of the kernel are respected;
* the kernel parameters have their places;
* the dynamic shared memory fits a 32-bit register;
* the registers the environment sets are as the spec promises.

Theorems hold for every admissible launch, so a condition here takes launches out of what
they cover. Each one is therefore something the spec promises of every launch, or a
launch the driver is known to refuse. It is not claimed that the driver accepts every
admissible launch: a device has limits of its own, such as the size of a cluster or of
shared memory, and those are left out. -/
def admissible (l : Launch) (m : LModule Form) : Bool :=
  l.layout.admissible m &&
  decide (l.nctarank * l.layout.windows.slice ≤ l.layout.windows.shared.size) &&
  decide (l.dynamicShared < 2 ^ 32) &&
  match m.funcs[l.entry]? with
  | none   => false
  | some f =>
    f.kind == .entry && f.body.isSome && m.inScope &&
    l.dimsOk && f.tuning.all l.tuningOk && l.paramsOk f && l.envOk f.tuning

end Launch

end PTX
