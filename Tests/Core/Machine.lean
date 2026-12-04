module

public import PTXLean.Core
public import Tests.Core.Syntax
public import Tests.Core.Linked
public import Tests.Core.Variables

/-!
# Checked examples for `PTXLean.Core.Machine`

Positions, special registers, which launches can happen, and the machine at the start.
What the GPU does in the same situations is in `scripts/probes/ids.ptx`,
`scripts/probes/cluster-shared.ptx`, `scripts/probes/global-persist.ptx` and
`scripts/probes/launch.sh`.
-/

@[expose] public section

namespace PTX.Tests.Machine

open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables DataType

/-! ### Positions -/

-- A block of 5 by 7 by 3 threads: `x` runs fastest (`ids.ptx`).
example : (⟨5, 7, 3⟩ : Dim3).count = 105 := by decide +kernel
example : (⟨5, 7, 3⟩ : Dim3).index ⟨2, 6, 0⟩ = 32 := by decide +kernel
example : (⟨5, 7, 3⟩ : Dim3).coord 32 = ⟨2, 6, 0⟩ := by decide +kernel
example : (⟨5, 7, 3⟩ : Dim3).coord 35 = ⟨0, 0, 1⟩ := by decide +kernel
example : (⟨5, 7, 3⟩ : Dim3).coord 104 = ⟨4, 6, 2⟩ := by decide +kernel
example : (⟨5, 7, 3⟩ : Dim3).contains ⟨4, 6, 2⟩ = true := by decide +kernel
example : (⟨5, 7, 3⟩ : Dim3).contains ⟨5, 0, 0⟩ = false := by decide +kernel
-- A directive gives the dimensions it names; the others are 1.
example : Dim3.ofArgs [16, 4] = ⟨16, 4, 1⟩ := by decide +kernel
example : Dim3.ofArgs [256] = ⟨256, 1, 1⟩ := by decide +kernel

-- Warps are runs of 32 threads: thread 32 is lane 0 of warp 1, thread 35 lane 3.
example : Launch.lane 32 = 0 := by decide +kernel
example : Launch.warp 32 = 1 := by decide +kernel
example : Launch.lane 35 = 3 := by decide +kernel
example : Launch.warp 104 = 3 := by decide +kernel
example : Launch.warpgroup 127 = 0 := by decide +kernel
example : Launch.warpgroup 128 = 1 := by decide +kernel

/-! ### A module and a launch

A module with a `.global` variable, a `.shared` array, a name for the dynamic shared
memory, and a kernel `k(pbuf, n)` with a `.local` variable and a `.param` block for a
call. The launch has 4 by 2 CTAs of
3 by 2 threads, in clusters of 2 by 2, and 8 bytes of dynamic shared memory. A slice of
the shared window is `0x1000` bytes. -/

def items (tuning : List Tuning := []) : List Item :=
  [.var (var .global u32 "g" (init := [val (.int 7)])),
   .var (var .shared u32 "s" [some 4]),
   .var { var .shared b8 "dyn" [none] with linkage := .extern },
   .func { kind := .entry, name := "k", params := [par u64 "pbuf", par u32 "n"], tuning,
           body := some [.decl (var .local u32 "t"), .decl (par u32 "arg"), ret] },
   func "f" (body := some [ret])]

/-- The linked module, for a target and with directives on the kernel. -/
def linkedOn (sm : Nat := 120) (tuning : List Tuning := []) : Option (LModule LInstr) :=
  (check table toy (modOf (items tuning) ⟨9, 2⟩ sm)).toOption

def linked : Option (LModule LInstr) := linkedOn

example : linked.isSome = true := by decide +kernel
example : linked.map (fun m => m.funcs.map fun f => (f.name, f.vars.map (·.name)))
    = some [("k", ["pbuf", "n", "t", "arg"]), ("f", [])] := by decide +kernel

/-- The layout: `g` at `0x100000`, `s` at 0 and `dyn` at 16 of a slice. -/
def layout (m : LModule LInstr) : Layout :=
  { layoutOf m with windows := { windows with slice := 0x1000 } }

example : linked.map (fun m => (layout m).vars)
    = some [some ⟨0x100000, 4⟩, some ⟨0, 16⟩, some ⟨16, 16⟩] := by decide +kernel

def launch (m : LModule LInstr) : Launch :=
  { entry := 0, grid := ⟨4, 2, 1⟩, block := ⟨3, 2, 1⟩, cluster := some ⟨2, 2, 1⟩,
    dynamicShared := 8, layout := layout m,
    params := [some ⟨0, 8⟩, some ⟨8, 4⟩, none, none],
    env := [(.gridid, 5), (.nsmid, 170), (.perctamemorysize, 1024), (.envreg 1, 3),
            (.localityDomainId, 9)],
    envCluster := [[(.localityDomainId, 1)]],
    envCta := [[], [], [], [], [], [(.perctamemoryoffset, 0x5000), (.envreg 1, 4)]] }

/-- The launch with the whole grid as one cluster. -/
def _root_.PTX.Launch.oneCluster (l : Launch) : Launch := { l with cluster := some l.grid }

/-- A value of the launch, after a change to it. -/
def at' {α : Type} (g : Launch → α) (change : Launch → Launch := id) : Option α :=
  linked.map fun m => g (change (launch m))

/-! ### Clusters

The CTAs of the grid, in order, have these ranks on the RTX 5090 too
(`cluster-shared.ptx`). -/

example : at' (fun l => (List.range 8).map l.ctarank) = some [0, 1, 0, 1, 2, 3, 2, 3] := by
  decide +kernel
example : at' (·.nctarank) = some 4 := by decide +kernel
example : at' (·.clusters) = some ⟨2, 1, 1⟩ := by decide +kernel
example : at' (·.ctaid 5) = some ⟨1, 1, 0⟩ := by decide +kernel
example : at' (·.clusterid 5) = some ⟨0, 0, 0⟩ := by decide +kernel
example : at' (·.clusterid 6) = some ⟨1, 0, 0⟩ := by decide +kernel
example : at' (·.clusterCtaid 6) = some ⟨0, 1, 0⟩ := by decide +kernel
-- The CTAs of the cluster of CTA 6, by rank; and those of the cluster of CTA 1.
example : at' (fun l => (List.range 4).map (l.ctaOfRank 6)) = some [2, 3, 6, 7] := by
  decide +kernel
example : at' (fun l => (List.range 4).map (l.ctaOfRank 1)) = some [0, 1, 4, 5] := by
  decide +kernel
example : at' (fun l => (l.sameCluster 2 7, l.sameCluster 2 5)) = some (true, false) := by
  decide +kernel
-- Without cluster dimensions every CTA is a cluster of its own, with rank 0.
example : at' (fun l => (List.range 8).map l.ctarank) (fun l => { l with cluster := none })
    = some [0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
example : at' (fun l => (l.clusters, l.nctarank, l.ctaOfRank 5 0))
    (fun l => { l with cluster := none }) = some (⟨4, 2, 1⟩, 1, 5) := by decide +kernel
-- 6 by 4 CTAs in clusters of 3 by 2 (`ids.ptx`): CTA 2 has rank 2, CTA 9 rank 3.
example : at' (fun l => (l.ctarank 2, l.ctarank 9, l.clusters))
    (fun l => { l with grid := ⟨6, 4, 1⟩, cluster := some ⟨3, 2, 1⟩ })
    = some (2, 3, ⟨2, 2, 1⟩) := by decide +kernel

/-! ### Special registers -/

/-- What thread 4 of CTA 5 reads. -/
def reads (r : SpecialReg) (change : Launch → Launch := id) : Option (Option Nat) :=
  at' (fun l => (l.sreg? ⟨5, 4⟩ r).map (·.toNat)) change

-- Computed from the position. A vector has `x` in the low bits and a fourth component 0.
example : reads .tid = some (some 0x0000000000000000_00000001_00000001) := by decide +kernel
example : reads .ntid = some (some 0x0000000000000001_00000002_00000003) := by decide +kernel
example : reads .ctaid = some (some 0x0000000000000000_00000001_00000001) := by decide +kernel
example : reads .nctaid = some (some 0x0000000000000001_00000002_00000004) := by decide +kernel
example : reads .clusterid = some (some 0) := by decide +kernel
example : reads .nclusterid = some (some 0x0000000000000001_00000001_00000002) := by
  decide +kernel
example : reads .clusterCtaid = some (some 0x0000000000000000_00000001_00000001) := by
  decide +kernel
example : reads .clusterNctaid = some (some 0x0000000000000001_00000002_00000002) := by
  decide +kernel
example : reads .clusterCtarank = some (some 3) := by decide +kernel
example : reads .clusterNctarank = some (some 4) := by decide +kernel
example : reads .isExplicitCluster = some (some 1) := by decide +kernel
example : reads .isExplicitCluster (fun l => { l with cluster := none }) = some (some 0) := by
  decide +kernel
example : reads .dynamicSmemSize = some (some 8) := by decide +kernel
-- The lane and its masks, for lane 4.
example : reads .laneid = some (some 4) := by decide +kernel
example : reads .lanemaskEq = some (some 0x00000010) := by decide +kernel
example : reads .lanemaskLt = some (some 0x0000000f) := by decide +kernel
example : reads .lanemaskLe = some (some 0x0000001f) := by decide +kernel
example : reads .lanemaskGe = some (some 0xfffffff0) := by decide +kernel
example : reads .lanemaskGt = some (some 0xffffffe0) := by decide +kernel
-- Lane 31, in a block of 32 threads: nothing is above it.
example : at' (fun l => (l.sreg? ⟨0, 31⟩ .lanemaskGt).map (·.toNat))
    (fun l => { l with block := ⟨32, 1, 1⟩ }) = some (some 0) := by decide +kernel
example : at' (fun l => (l.sreg? ⟨0, 31⟩ .lanemaskLe).map (·.toNat))
    (fun l => { l with block := ⟨32, 1, 1⟩ }) = some (some 0xffffffff) := by decide +kernel

-- Set by the environment: listed for the launch, listed for the CTA, or not listed.
example : reads .gridid = some (some 5) := by decide +kernel
example : reads .nsmid = some (some 170) := by decide +kernel
example : reads .perctamemoryoffset = some (some 0x5000) := by decide +kernel
example : at' (fun l => (l.sreg? ⟨4, 0⟩ .perctamemoryoffset).map (·.toNat)) = some none := by
  decide +kernel
example : reads (.envreg 3) = some none := by decide +kernel
-- `%envreg` can be set for the launch or for a CTA (10.27): CTA 5 reads 4, CTA 4 reads 3.
example : reads (.envreg 1) = some (some 4) := by decide +kernel
example : at' (fun l => (l.sreg? ⟨4, 0⟩ (.envreg 1)).map (·.toNat)) = some (some 3) := by
  decide +kernel
-- `%locality_domain_id` is set per cluster (10.36). CTAs 0, 1, 4 and 5 are cluster 0, which
-- is listed; the others are cluster 1, which is not, and read the value for the launch.
example : at' (fun l => (List.range 8).map fun c => l.envValue c .localityDomainId)
    = some [some 1, some 1, some 9, some 9, some 1, some 1, some 9, some 9] := by
  decide +kernel
example : at' (fun l => (l.clusterIndex 5, l.clusterIndex 6)) = some (0, 1) := by
  decide +kernel
-- A register is looked up only in the table of its scope: `%gridid` listed for a CTA or a
-- cluster would not be read.
example : reads .gridid (fun l => { l with envCluster := [[(.gridid, 2)]] })
    = some (some 5) := by decide +kernel
example : reads .gridid (fun l => { l with envCta := List.replicate 8 [(.gridid, 1)] })
    = some (some 5) := by decide +kernel
-- Changing over time: no value in the launch.
example : reads .warpid = some none := by decide +kernel
example : reads .clock64 = some none := by decide +kernel
example : reads (.pm 2) = some none := by decide +kernel
example : [SpecialReg.tid, .warpid, .gridid, .smid, .totalSmemSize, .dynamicSmemSize].map
    (·.source) = [.position, .varying, .environment, .varying, .environment, .position] := by
  decide +kernel

/-! ### Which launches can happen

Each refusal for dimensions or directives is one the RTX 5090 gives too (`launch.sh`). -/

/-- Whether the launch is admissible, after a change to it, for a target and directives. -/
def ok (change : Launch → Launch := id) (tuning : List Tuning := []) (sm : Nat := 120) :
    Option Bool :=
  (linkedOn sm tuning).map fun m => (change (launch m)).admissible m

example : ok = some true := by decide +kernel
example : ok (fun l => { l with cluster := none }) = some true := by decide +kernel
-- The grid is not a whole number of clusters.
example : ok (fun l => { l with grid := ⟨5, 2, 1⟩ }) = some false := by decide +kernel
example : ok (fun l => { l with cluster := some ⟨3, 1, 1⟩ }) = some false := by decide +kernel
-- An empty dimension.
example : ok (fun l => { l with block := ⟨0, 1, 1⟩ }) = some false := by decide +kernel
example : ok (fun l => { l with cluster := some ⟨2, 0, 1⟩ }) = some false := by decide +kernel
-- A block of 1024 threads can be launched; one of 1025, of 33 by 32, or 65 deep cannot.
example : ok (fun l => { l with block := ⟨1024, 1, 1⟩ }) = some true := by decide +kernel
example : ok (fun l => { l with block := ⟨1025, 1, 1⟩ }) = some false := by decide +kernel
example : ok (fun l => { l with block := ⟨33, 32, 1⟩ }) = some false := by decide +kernel
example : ok (fun l => { l with block := ⟨16, 1, 65⟩ }) = some false := by decide +kernel
-- A cluster has fewer than `2^32` CTAs, so that `%cluster_nctarank` holds their number and
-- `%cluster_ctarank` is below it (10.16, 10.17). The grid dimensions alone allow more.
example : at' (·.dimsOk) (fun l => { l with grid := ⟨65537, 65535, 1⟩ }.oneCluster)
    = some true := by decide +kernel
example : at' (·.dimsOk) (fun l => { l with grid := ⟨131072, 32768, 1⟩ }.oneCluster)
    = some false := by decide +kernel
example : at' (·.dimsOk) (fun l => { l with grid := ⟨131072, 32768, 1⟩, cluster := none })
    = some true := by decide +kernel
-- The target of the module does not decide whether there are clusters: the RTX 5090
-- launches a module for `sm_80` in clusters. A target below `sm_70` has no semantics here.
example : ok (sm := 80) = some true := by decide +kernel
example : ok (fun l => { l with cluster := none }) (sm := 60) = some false := by decide +kernel

-- `.maxntid 4, 2` bounds the number of threads, not each dimension.
example : ok (fun l => { l with block := ⟨8, 1, 1⟩ }) [⟨"maxntid", [4, 2]⟩] = some true := by
  decide +kernel
example : ok (fun l => { l with block := ⟨9, 1, 1⟩ }) [⟨"maxntid", [4, 2]⟩] = some false := by
  decide +kernel
-- `.reqntid 4, 2` fixes the dimensions.
example : ok (fun l => { l with block := ⟨4, 2, 1⟩ }) [⟨"reqntid", [4, 2]⟩] = some true := by
  decide +kernel
example : ok (fun l => { l with block := ⟨8, 1, 1⟩ }) [⟨"reqntid", [4, 2]⟩] = some false := by
  decide +kernel
-- `.reqnctapercluster` fixes the cluster dimensions, and the launch has them.
example : ok (tuning := [⟨"reqnctapercluster", [2, 2]⟩]) = some true := by decide +kernel
example : ok (tuning := [⟨"reqnctapercluster", [2, 1]⟩]) = some false := by decide +kernel
example : ok (fun l => { l with cluster := none }) [⟨"reqnctapercluster", [2, 2]⟩]
    = some false := by decide +kernel
-- `.maxclusterrank` bounds the CTAs of a cluster; `.explicitcluster` asks for dimensions.
example : ok (tuning := [⟨"maxclusterrank", [4]⟩]) = some true := by decide +kernel
example : ok (tuning := [⟨"maxclusterrank", [2]⟩]) = some false := by decide +kernel
example : ok (tuning := [⟨"explicitcluster", []⟩]) = some true := by decide +kernel
example : ok (fun l => { l with cluster := none }) [⟨"explicitcluster", []⟩] = some false := by
  decide +kernel
-- A directive the launch does not depend on. (`.noreturn` stood here until the check
-- refused it on a kernel: there is then no module to launch.)
example : (ok (tuning := [⟨"minnctapersm", [1]⟩]), ok (tuning := [⟨"noreturn", []⟩]))
    = (some true, none) := by decide +kernel

-- The entry is not a kernel, or no function at all.
example : ok (fun l => { l with entry := 1 }) = some false := by decide +kernel
example : ok (fun l => { l with entry := 9 }) = some false := by decide +kernel
-- The kernel parameters: none missing, none for another variable, the declared size, the
-- alignment, inside the window, not overlapping.
example : ok (fun l => { l with params := [some ⟨0, 8⟩, none, none, none] }) = some false := by
  decide +kernel
example : ok (fun l => { l with params := [some ⟨0, 8⟩, some ⟨8, 4⟩, none, some ⟨16, 4⟩] })
    = some false := by decide +kernel
example : ok (fun l => { l with params := [some ⟨0, 8⟩, some ⟨8, 8⟩, none, none] })
    = some false := by decide +kernel
example : ok (fun l => { l with params := [some ⟨0, 8⟩, some ⟨10, 4⟩, none, none] })
    = some false := by decide +kernel
example : ok (fun l => { l with params := [some ⟨0x1000, 8⟩, some ⟨8, 4⟩, none, none] })
    = some false := by decide +kernel
example : ok (fun l => { l with params := [some ⟨0, 8⟩, some ⟨4, 4⟩, none, none] })
    = some false := by decide +kernel
-- The shared window has no room for four slices of `0x8000` bytes.
example : ok (fun l => { l with layout :=
    { l.layout with windows := { l.layout.windows with slice := 0x8000 } } })
    = some false := by decide +kernel
-- More dynamic shared memory than `%dynamic_smem_size` can say.
example : ok (fun l => { l with dynamicShared := 2 ^ 32 }) = some false := by decide +kernel
-- A register is listed only in a table of its scope, or for the whole launch: `%gridid` is
-- set once for the launch, `%locality_domain_id` per cluster (10.36), `%envreg` per CTA
-- or for the launch (10.27).
example : ok (fun l => { l with envCta := [[(.gridid, 1)]] }) = some false := by decide +kernel
example : ok (fun l => { l with envCluster := [[(.gridid, 1)]] }) = some false := by
  decide +kernel
example : ok (fun l => { l with envCta := [[(.localityDomainId, 1)]] }) = some false := by
  decide +kernel
example : ok (fun l => { l with envCluster := [[(.localityDomainId, 1)],
    [(.localityDomainId, 2)]] }) = some true := by decide +kernel
example : ok (fun l => { l with envCluster := [[(.envreg 0, 1)]] }) = some false := by
  decide +kernel
-- Only a register the environment sets is listed: not one computed from the position, and
-- not one that changes over time.
example : ok (fun l => { l with env := [(.laneid, 0)] }) = some false := by decide +kernel
example : ok (fun l => { l with env := [(.warpid, 0)] }) = some false := by decide +kernel
-- The value fits the register.
example : ok (fun l => { l with env := [(.envreg 0, 2 ^ 32 - 1)] }) = some true := by
  decide +kernel
example : ok (fun l => { l with env := [(.envreg 0, 2 ^ 32)] }) = some false := by
  decide +kernel
example : ok (fun l => { l with env := [(.gridid, 2 ^ 64)] }) = some false := by decide +kernel
-- `%total_smem_size` is a multiple of the allocation unit and includes the dynamic shared
-- memory, here 8 bytes (10.30); `%aggr_smem_size` includes it too (10.31).
example : ok (fun l => { l with env := [(.totalSmemSize, 1024)] }) = some true := by
  decide +kernel
example : ok (fun l => { l with env := [(.totalSmemSize, 1)] }) = some false := by decide +kernel
example : ok (fun l => { l with env := [(.totalSmemSize, 0)] }) = some false := by decide +kernel
example : ok (fun l => { l with env := [(.totalSmemSize, 0)], dynamicShared := 0 })
    = some true := by decide +kernel
example : ok (fun l => { l with env := [(.totalSmemSize, 256)], dynamicShared := 300 })
    = some false := by decide +kernel
example : ok (fun l => { l with env := [(.aggrSmemSize, 4)] }) = some false := by decide +kernel
example : ok (fun l => { l with env := [(.aggrSmemSize, 1032)] }) = some true := by
  decide +kernel
-- The aggregate also includes the memory reserved for system software, whose size is
-- `%reserved_smem_offset_cap` (10.29, 10.31): with 1024 bytes reserved and 8 dynamic ones it
-- is at least 1032.
example : ok (fun l => { l with env := [(.reservedSmemOffsetCap, 1024), (.aggrSmemSize, 8)] })
    = some false := by decide +kernel
example : ok (fun l => { l with env := [(.reservedSmemOffsetCap, 1024), (.aggrSmemSize, 1031)] })
    = some false := by decide +kernel
example : ok (fun l => { l with env := [(.reservedSmemOffsetCap, 1024), (.aggrSmemSize, 1032)] })
    = some true := by decide +kernel
-- If the launch lists all three, they describe one allocation: the user's shared memory is
-- the aggregate minus the reserved size, and the total is that rounded up to the
-- allocation unit. The RTX 5090 gives 128, 1144 and 1024 for 112 static and 8 dynamic bytes.
example : ok (fun l => { l with env :=
    [(.reservedSmemOffsetCap, 1024), (.totalSmemSize, 128), (.aggrSmemSize, 1144)] })
    = some true := by decide +kernel
example : ok (fun l => { l with env :=
    [(.reservedSmemOffsetCap, 1024), (.totalSmemSize, 128), (.aggrSmemSize, 5120)] })
    = some false := by decide +kernel
example : ok (fun l => { l with env :=
    [(.reservedSmemOffsetCap, 1024), (.totalSmemSize, 4096), (.aggrSmemSize, 1144)] })
    = some false := by decide +kernel
-- `%perctamemorysize` is a multiple of 1024; under `.minperctamemory 2048` it is 0, for a
-- driver without per-CTA global memory, or at least 2048 (10.35).
example : ok (fun l => { l with env := [(.perctamemorysize, 1000)] }) = some false := by
  decide +kernel
example : ok (fun l => { l with env := [(.perctamemorysize, 1024)] })
    [⟨"minperctamemory", [2048]⟩] = some false := by decide +kernel
example : ok (fun l => { l with env := [(.perctamemorysize, 0)] })
    [⟨"minperctamemory", [2048]⟩] = some true := by decide +kernel
example : ok (fun l => { l with env := [(.perctamemorysize, 2048)] })
    [⟨"minperctamemory", [2048]⟩] = some true := by decide +kernel
-- `%locality_domain_supplemental_sm` is 0 or 1 (10.37), `%nsmid` is not 0 (10.8).
example : ok (fun l => { l with envCta := [[(.localityDomainSupplementalSm, 1)]] })
    = some true := by decide +kernel
example : ok (fun l => { l with envCta := [[(.localityDomainSupplementalSm, 2)]] })
    = some false := by decide +kernel
example : ok (fun l => { l with env := [(.localityDomainSupplementalSm, 2)] })
    = some false := by decide +kernel
example : ok (fun l => { l with env := [(.nsmid, 0)] }) = some false := by decide +kernel

/-! ### The machine at the start -/

/-- Global memory right after the module is loaded, with a buffer of the host. -/
def loaded (m : LModule LInstr) (l : Launch) : Mem :=
  ((l.layout.image m).bind fun img => img.global.allocAll [Region.zeros 0x200000 64]).getD {}

/-- The memory at the start of a first launch: the buffer pointer and `n`; global memory
as loaded; the shared memory of each CTA in its slice; and for each thread the `.local`
variable `t` and the `.param` block `arg`, which holds 19. -/
def start (m : LModule LInstr) (l : Launch) : Start :=
  { args := [#[0, 0, 0x20, 0, 0, 0, 0, 0], #[6, 0, 0, 0]],
    global := loaded m l,
    shared := (List.range l.grid.count).map fun c =>
      [Region.zeros (0x1000 * l.ctarank c) 16, Region.zeros (0x1000 * l.ctarank c + 16) 8],
    frames := List.replicate l.grid.count
      (List.replicate l.block.count
        [none, none, some (Region.zeros 0x100 4), some { base := 0, bytes := #[19, 0, 0, 0] }]) }

def machine : Option Machine :=
  linked.bind fun m => Machine.init m (launch m) (start m (launch m))

/-- A memory with one more region, whether it fits or not. -/
def also (mem : Mem) (r : Region) : Mem := { mem with regions := mem.regions ++ [r] }

/-- The regions of a CTA's shared memory with the dynamic one changed. -/
def dynamic (f : Region → Region) (rs : List Region) : List Region :=
  rs.take 1 ++ (rs.drop 1).map f

/-- Whether there is a machine, after a change to the launch and to the start. -/
def starts (change : Launch → Launch := id) (alter : Start → Start := id) : Option Bool :=
  linked.map fun m =>
    (Machine.init m (change (launch m)) (alter (start m (change (launch m))))).isSome

example : starts = some true := by decide +kernel
example : starts (fun l => { l with cluster := none, dynamicShared := 0 })
    (fun s => { s with shared := List.replicate 8 [Region.zeros 0 16] }) = some true := by
  decide +kernel
-- A launch that is not admissible has no machine.
example : starts (fun l => { l with grid := ⟨5, 2, 1⟩ }) = some false := by decide +kernel
-- An argument is missing, or has the wrong size.
example : starts (alter := fun s => { s with args := [#[0, 0, 0x20, 0, 0, 0, 0, 0]] })
    = some false := by decide +kernel
example : starts (alter := fun s => { s with args := [#[0, 0, 0x20, 0, 0, 0, 0, 0], #[6, 0]] })
    = some false := by decide +kernel
-- Global memory: a buffer inside a window, or on top of a variable of the module.
example : starts (alter := fun s => { s with global := also s.global (Region.zeros 0x20000 64) })
    = some false := by decide +kernel
example : starts (alter := fun s => { s with global := also s.global (Region.zeros 0x100002 64) })
    = some false := by decide +kernel
-- The variable `g` of the module is missing, read-only, or of another size.
example : starts (alter := fun s => { s with global := {} }) = some false := by decide +kernel
example : starts (alter := fun s => { s with global := { regions := [Region.zeros 0x100000 4 false] } })
    = some false := by decide +kernel
example : starts (alter := fun s => { s with global := { regions := [Region.zeros 0x100000 8] } })
    = some false := by decide +kernel
-- What `g` holds is free: a second launch begins with what the first left
-- (`global-persist.ptx`).
example : starts (alter := fun s => { s with global := { regions := [Region.zeros 0x100000 4] } })
    = some true := by decide +kernel
example : (linked.bind fun m =>
    ((start m (launch m)).global.store 0x100000 4 8).toOption.bind fun g =>
      (Machine.init m (launch m) { start m (launch m) with global := g }).map fun M =>
        (M.global.load 0x100000 4).toOption) = some (some 8) := by decide +kernel
-- Constant memory is read-only.
example : starts (alter := fun s => { s with const := { regions := [Region.zeros 0x100 16 false] } })
    = some true := by decide +kernel
example : starts (alter := fun s => { s with const := { regions := [Region.zeros 0x100 16] } })
    = some false := by decide +kernel
-- Shared memory: every CTA in the slice of rank 0; no dynamic region; a dynamic region
-- that is not where `dyn` is; one of the wrong size.
example : starts (alter := fun s =>
    { s with shared := List.replicate 8 [Region.zeros 0 16, Region.zeros 16 8] })
    = some false := by decide +kernel
example : starts (alter := fun s => { s with shared := s.shared.map (·.take 1) })
    = some false := by decide +kernel
example : starts (alter := fun s => { s with shared := s.shared.map (dynamic fun r =>
    { r with base := r.base + 16 }) }) = some false := by decide +kernel
example : starts (alter := fun s => { s with shared := s.shared.map (dynamic fun r =>
    Region.zeros r.base 12) }) = some false := by decide +kernel
-- A CTA without its memory, a thread without its frame, a frame that does not fit.
example : starts (alter := fun s => { s with shared := s.shared.take 7 }) = some false := by
  decide +kernel
example : starts (alter := fun s => { s with frames := s.frames.map (·.take 5) })
    = some false := by decide +kernel
example : starts (alter := fun s => { s with frames := s.frames.map (·.map fun _ =>
    [none, none, some (Region.zeros 0x102 4), some (Region.zeros 0 4)]) })
    = some false := by decide +kernel
-- A frame variable may be without a region: the launch starts, and the variable has no
-- address. The kernel names no variable, so the start still gives storage to all it names.
def bare (s : Start) : Start :=
  { s with frames := s.frames.map (·.map fun _ => [none, none, none, some (Region.zeros 0 4)]) }
example : starts (alter := bare) = some true := by decide +kernel
example : (linked.bind fun m => (Machine.init m (launch m) (bare (start m (launch m)))).map
    fun M => (M.addr? ⟨5, 4⟩ ⟨.function, 2, .local⟩, M.addr? ⟨5, 4⟩ ⟨.function, 3, .param⟩))
    = some (none, some (.local, 0)) := by decide +kernel
example : linked.map (fun m => ((start m (launch m)).placesNamed (launch m) m,
    (bare (start m (launch m))).placesNamed (launch m) m)) = some (true, true) := by
  decide +kernel

/-! ### A variable the module only declares

`.extern .shared .b8 c[16]` has storage of its own on the device, also when nothing defines
it (`shared-extern-sized.ptx`). A place means storage: if the layout places `c`, the start
has a region for it. -/

/-- A kernel that stores to `c`; whether the launch starts with these regions of shared
memory, whether the start gives storage to what the kernel names, and whether a load from
`c + 4` is defined. `placed` says whether the layout places `c`. -/
def externShared (placed : Bool) (regions : List Region) : Option (Bool × Bool × Option Bool) :=
  (checked [.var { var .shared b8 "c" [some 16] with linkage := .extern, align := some 4 },
      func "k" (kind := .entry) (body := some [reg u32 "%a",
        Syntax.ins "st" ["shared", "u32"] [Syntax.mem "c", Syntax.r "%a"], ret])]).map fun m =>
    let ly := layoutOf m
    let l : Launch := { layout := if placed then ly else { ly with vars := [none] },
                        entry := 0, grid := {}, block := {} }
    let s : Start := { shared := [regions], frames := [[[]]] }
    let M := Machine.init m l s
    (M.isSome, s.placesNamed l m, M.bind fun M =>
      (M.addr? ⟨0, 0⟩ ⟨.module, 0, .shared⟩).bind fun (_, a) =>
        (M.mem? ⟨0, 0⟩ .shared).map fun sh => (sh.load (a + 4) 4).toOption.isSome)

-- Placed and backed: the access is defined.
example : externShared true [Region.zeros 0 16] = some (true, true, some true) := by
  decide +kernel
-- Placed and not backed: no start.
example : externShared true [] = some (false, true, none) := by decide +kernel
-- Not placed: the launch starts, but not with storage for what the kernel names, and the
-- variable has no address.
example : externShared false [] = some (true, false, none) := by decide +kernel

-- It has the CTAs and threads of the launch, and no others.
example : machine.map (fun M => M.ctas.map (·.threads.length))
    = some [6, 6, 6, 6, 6, 6, 6, 6] := by decide +kernel
example : machine.map (fun M => ((M.thread? ⟨7, 5⟩).isSome, (M.thread? ⟨7, 6⟩).isSome,
    (M.thread? ⟨8, 0⟩).isSome)) = some (true, false, false) := by decide +kernel
-- Every thread is in the kernel, at its first instruction, and none has exited.
example : machine.map (fun M => (M.thread? ⟨5, 4⟩).map fun t => t.frames.map fun f =>
    (f.func, f.pc, f.regs.cells.length)) = some (some [(0, 0, 0)]) := by decide +kernel
example : machine.map (·.done) = some false := by decide +kernel
example : machine.map (·.ctaDone 3) = some false := by decide +kernel

-- Global memory: the variable of the module with its initializer, and the host's buffer.
example : machine.map (fun M => M.global.regions.map fun r => (r.base, r.size))
    = some [(0x100000, 4), (0x200000, 64)] := by decide +kernel
example : machine.map (fun M => (M.global.load 0x100000 4).toOption) = some (some 7) := by
  decide +kernel
-- The parameters hold the arguments and cannot be written.
example : machine.map (fun M => ((M.param.load 0 8).toOption, (M.param.load 8 4).toOption))
    = some (some 0x200000, some 6) := by decide +kernel
example : machine.map (fun M => (M.param.store 8 4 1).toOption.isSome) = some false := by
  decide +kernel
-- Shared memory: each CTA has its own, in the slice of its rank.
example : machine.map (fun M => (List.range 8).map fun c =>
    (M.shared? c).map (·.regions.map fun r => (r.base, r.size)))
    = some [some [(0, 16), (16, 8)], some [(0x1000, 16), (0x1010, 8)],
            some [(0, 16), (16, 8)], some [(0x1000, 16), (0x1010, 8)],
            some [(0x2000, 16), (0x2010, 8)], some [(0x3000, 16), (0x3010, 8)],
            some [(0x2000, 16), (0x2010, 8)], some [(0x3000, 16), (0x3010, 8)]] := by
  decide +kernel

/-! ### Memory and addresses as a thread sees them -/

/-- Thread 4 of CTA 5, and its neighbours. -/
def me : ThreadId := ⟨5, 4⟩

-- The address of the `.shared` array `s` differs by CTA; `g` and the parameter do not.
example : machine.map (fun M => (M.addr? ⟨0, 0⟩ ⟨.module, 1, .shared⟩,
    M.addr? me ⟨.module, 1, .shared⟩)) = some (some (.shared, 0), some (.shared, 0x3000)) := by
  decide +kernel
example : machine.map (fun M => (M.addr? ⟨0, 0⟩ ⟨.module, 0, .global⟩,
    M.addr? me ⟨.module, 0, .global⟩))
    = some (some (.global, 0x100000), some (.global, 0x100000)) := by decide +kernel
-- A kernel parameter is in parameter memory. A frame variable is in local memory, also
-- the `.param` block `arg`: it and `pbuf` are both at offset 0, of different memories.
example : machine.map (fun M => (M.addr? me ⟨.function, 0, .param⟩,
    M.addr? me ⟨.function, 1, .param⟩)) = some (some (.param, 0), some (.param, 8)) := by
  decide +kernel
example : machine.map (fun M => (M.addr? me ⟨.function, 2, .local⟩,
    M.addr? me ⟨.function, 3, .param⟩)) = some (some (.local, 0x100), some (.local, 0)) := by
  decide +kernel

/-- What a thread reads from the four bytes of a variable, through its address. -/
def readsVar (ref : VarRef) : Option (Option (BitVec 32)) :=
  machine.map fun M => (M.addr? me ref).bind fun (space, off) =>
    (M.mem? me space).bind fun mem => (mem.load off 4).toOption

example : readsVar ⟨.function, 3, .param⟩ = some (some 19) := by decide +kernel
example : readsVar ⟨.function, 1, .param⟩ = some (some 6) := by decide +kernel
example : readsVar ⟨.module, 0, .global⟩ = some (some 7) := by decide +kernel
-- The windows say the same: of the shared window a CTA is in `.shared` at its own slice
-- only, and the whole cluster is `.shared::cluster` (`cluster-shared.ptx`).
example : at' (fun l => (l.layout.windows.inSpace .shared 0x33000 3,
    l.layout.windows.inSpace .shared 0x33000 0, l.layout.windows.inSpace .shared 0x30000 0))
    = some (true, false, true) := by decide +kernel
example : at' (fun l => (l.layout.windows.inCluster l.nctarank 0x33000,
    l.layout.windows.inCluster l.nctarank 0x34000, l.layout.windows.owner 0x3004))
    = some (true, false, 3) := by decide +kernel

-- A store to shared memory by a thread is seen by its CTA and by no other.
def stored : Option Machine :=
  machine.bind fun M => (M.mem? me .shared).bind fun mem =>
    (mem.store 0x3004 4 0xABCD).toOption.map (M.setMem me .shared)

example : stored.map (fun M => (M.mem? ⟨5, 0⟩ .shared).bind fun mem => (mem.load 0x3004 4).toOption)
    = some (some 0xABCD) := by decide +kernel
example : stored.map (fun M => (M.mem? ⟨1, 0⟩ .shared).bind fun mem => (mem.load 0x1004 4).toOption)
    = some (some 0) := by decide +kernel
example : stored.map (fun M => M.global) = machine.map (·.global) := by decide +kernel
example : stored.map (·.thread? me) = machine.map (·.thread? me) := by decide +kernel
-- An offset of the shared window belongs to the CTA of its cluster with that rank: for
-- CTA 5, rank 2 is CTA 4 and rank 3 itself. There is no rank 4. At the start no CTA has
-- started, so CTA 5 reaches only its own shared memory (2.2.2).
example : machine.map (fun M => (M.sharedOwner? 5 0x2004, M.sharedOwner? 5 0x3004,
    M.sharedOwner? 5 0x4004)) = some (none, some 5, none) := by decide +kernel
example : machine.map (fun M => (M.ctaStarted 4, M.ctaLive 4)) = some (false, false) := by
  decide +kernel
-- Once a thread of CTA 4 has taken a step, CTA 5 reaches it; CTA 6 is of another cluster.
example : machine.map (fun M => ((M.markStarted 4).sharedOwner? 5 0x2004,
    (M.markStarted 6).sharedOwner? 5 0x2004)) = some (some 4, none) := by decide +kernel
example : machine.map (fun M => ((M.markStarted 6).sharedOwner? 2 0x2004,
    (M.markStarted 4).ctaStarted 4, (M.markStarted 4).ctaStarted 5))
    = some (some 6, true, false) := by decide +kernel

-- Local memory is the thread's own: a store by one thread is not seen by its neighbour.
def wrote : Option Machine :=
  machine.bind fun M => (M.mem? me .local).bind fun mem =>
    (mem.store 0x100 4 9).toOption.map (M.setMem me .local)

example : wrote.map (fun M => (M.mem? me .local).bind fun mem => (mem.load 0x100 4).toOption)
    = some (some 9) := by decide +kernel
example : wrote.map (fun M => (M.mem? ⟨5, 3⟩ .local).bind fun mem => (mem.load 0x100 4).toOption)
    = some (some 0) := by decide +kernel
example : wrote.map (fun M => (M.thread? me).map (·.frames)) = machine.map
    (fun M => (M.thread? me).map (·.frames)) := by decide +kernel
-- There is no memory for registers.
example : machine.map (fun M => (M.mem? me .reg).isSome) = some false := by decide +kernel

-- A register written by one thread is read by it and not by another.
def b : RegRef := ⟨0, ⟨u32, 1⟩⟩

def moved : Option Machine :=
  machine.bind fun M => (M.thread? me).map fun t => M.setThread me (t.writeReg b 7)

example : moved.map (fun M => (M.thread? me).map (·.readReg b)) = some (some (some 7)) := by
  decide +kernel
example : moved.map (fun M => (M.thread? ⟨5, 3⟩).map (·.readReg b)) = some (some none) := by
  decide +kernel
example : moved.map (·.shared? 5) = machine.map (·.shared? 5) := by decide +kernel

/-! ### CTAs that have exited -/

/-- The machine after every thread of a CTA has taken a step and exited. -/
def exited (cta : Nat) : Option Machine :=
  machine.map fun M => (List.range 6).foldl (fun M t =>
    match M.thread? ⟨cta, t⟩ with
    | some th => M.setThread ⟨cta, t⟩ th.halt
    | none => M) (M.markStarted cta)

example : (exited 4).map (·.ctaDone 4) = some true := by decide +kernel
example : (exited 4).map (·.ctaDone 5) = some false := by decide +kernel
example : (exited 4).map (·.done) = some false := by decide +kernel
-- Its shared memory is no longer there for the others of its cluster (2.2.2).
example : (exited 4).map (fun M => (M.sharedOwner? 5 0x2004, M.sharedOwner? 5 0x3004))
    = some (none, some 5) := by decide +kernel

end PTX.Tests.Machine
