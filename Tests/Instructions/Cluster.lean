module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for the CTAs of a cluster

The shared memory of another CTA of the cluster (`Interp.home`, `ld` and `st` with
`.shared::cluster`) and the barrier of the cluster (`barrier.cluster`, 9.7.15.3): what
the decoder says, with an example for each probe of `scripts/probes/instructions.sh`
under the same name; and kernels with what an RTX 5090 did (`scripts/probes/cluster.py`,
under the same names).
-/

namespace PTX.Tests.Instructions.Cluster

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- barrier-cluster-wait
example : verdict (ins "barrier" ["cluster", "wait"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-aligned
example : verdict (ins "barrier" ["cluster", "arrive", "aligned"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-wait-aligned
example : verdict (ins "barrier" ["cluster", "wait", "aligned"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-release
example : verdict (ins "barrier" ["cluster", "arrive", "release"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-relaxed
example : verdict (ins "barrier" ["cluster", "arrive", "relaxed"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-release-aligned
example : verdict (ins "barrier" ["cluster", "arrive", "release", "aligned"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-relaxed-aligned
example : verdict (ins "barrier" ["cluster", "arrive", "relaxed", "aligned"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-aligned-release: STRICTER: `.aligned` comes after the synchronization (9.7.15.3)
example : verdict (ins "barrier" ["cluster", "arrive", "aligned", "release"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive-acquire
example : verdict (ins "barrier" ["cluster", "arrive", "acquire"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-wait-acquire
example : verdict (ins "barrier" ["cluster", "wait", "acquire"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-wait-acquire-aligned
example : verdict (ins "barrier" ["cluster", "wait", "acquire", "aligned"] [])
    = .accepted := by decide +kernel
-- barrier-cluster-wait-aligned-acquire: STRICTER: `.aligned` comes after the synchronization (9.7.15.3)
example : verdict (ins "barrier" ["cluster", "wait", "aligned", "acquire"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-wait-release
example : verdict (ins "barrier" ["cluster", "wait", "release"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-wait-relaxed
example : verdict (ins "barrier" ["cluster", "wait", "relaxed"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-red
example : verdict (ins "barrier" ["cluster", "red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- bar-cluster-arrive
example : verdict (ins "bar" ["cluster", "arrive"] [])
    = .invalid := by decide +kernel
-- bar-cluster-wait
example : verdict (ins "bar" ["cluster", "wait"] [])
    = .invalid := by decide +kernel
-- barrier-arrive-cluster
example : verdict (ins "barrier" ["arrive", "cluster"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive-operand
example : verdict (ins "barrier" ["cluster", "arrive"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- barrier-cluster-wait-operand
example : verdict (ins "barrier" ["cluster", "wait"] [.atom (.imm (.int 0))])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive-count
example : verdict (ins "barrier" ["cluster", "arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))])
    = .invalid := by decide +kernel
-- barrier-cluster-alone
example : verdict (ins "barrier" ["cluster"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-cta-arrive
example : verdict (ins "barrier" ["cluster", "cta", "arrive"] [])
    = .invalid := by decide +kernel
-- barrier-cta-cluster-arrive
example : verdict (ins "barrier" ["cta", "cluster", "arrive"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive-wait
example : verdict (ins "barrier" ["cluster", "arrive", "wait"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive-twice
example : verdict (ins "barrier" ["cluster", "arrive", "arrive"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-aligned-twice
example : verdict (ins "barrier" ["cluster", "arrive", "aligned", "aligned"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-twice
example : verdict (ins "barrier" ["cluster", "cluster", "arrive"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-arrive-guard
example : verdict (ins "barrier" ["cluster", "arrive"] [] (gd "%p"))
    = .accepted := by decide +kernel
-- barrier-cluster-arrive-aligned-guard: PART: an aligned barrier under a guard
example : verdict (ins "barrier" ["cluster", "arrive", "aligned"] [] (gd "%p"))
    = .undefined := by decide +kernel
-- barrier-cluster-wait-guard
example : verdict (ins "barrier" ["cluster", "wait"] [] (gd "%p"))
    = .accepted := by decide +kernel
-- barrier-cluster-wait-aligned-guard: PART: an aligned barrier under a guard
example : verdict (ins "barrier" ["cluster", "wait", "aligned"] [] (gd "%p"))
    = .undefined := by decide +kernel
-- barrier-cluster-arrive-uni
example : verdict (ins "barrier" ["cluster", "arrive", "uni"] [])
    = .invalid := by decide +kernel
-- barrier-cluster-warp: COARSE: `bar.warp.sync` (9.7.15.2) is not defined yet; this form of it is not valid
example : verdict (ins "barrier" ["cluster", "warp", "arrive"] [])
    = .undefined := by decide +kernel
-- ld-cluster-register
example : verdict (ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = .accepted := by decide +kernel
-- ld-cluster-offset
example : verdict (ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.sum "s" (.int 16777216))]])
    = .accepted := by decide +kernel
-- ld-cluster-vector: PART: a vector with `.shared::cluster`
example : verdict (ins "ld" ["shared::cluster", "v2", "u32"] [.atom (.ident "%w"), .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- ld-cluster-global
example : verdict (ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- ld-cluster-weak
example : verdict (ins "ld" ["weak", "shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .accepted := by decide +kernel
-- ld-cluster-relaxed: PART: an access with a synchronization other than `.weak`
example : verdict (ins "ld" ["relaxed", "cluster", "shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .undefined := by decide +kernel
-- ld-cluster-and-shared
example : verdict (ins "ld" ["shared::cluster", "shared", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]])
    = .invalid := by decide +kernel
-- ld-cluster-guard
example : verdict (ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]] (gd "%p"))
    = .accepted := by decide +kernel
-- st-cluster
example : verdict (ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.ident "s")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- st-cluster-register
example : verdict (ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.ident "%d")], .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- st-cluster-vector: PART: a vector with `.shared::cluster`
example : verdict (ins "st" ["shared::cluster", "v2", "u32"] [.brackets [.atom (.ident "s")], .atom (.ident "%w")])
    = .undefined := by decide +kernel
-- st-cluster-guard
example : verdict (ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.ident "%d")], .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel

-- ld-cluster-narrow-register: an address register of 32 bits, extended with zeros
example : verdict (ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%r2")]])
    = .accepted := by decide +kernel
-- st-cluster-narrow-register: an address register of 32 bits, extended with zeros
example : verdict (ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.ident "%r2")], .atom (.ident "%r")])
    = .accepted := by decide +kernel

/-! ### Kernels

The launch has two CTAs, which are one cluster unless the test says otherwise. The module
has a `.global` array `w` of two words of 64 bits and a `.shared` variable `s` of 64 bits.
As on the device, `s` is at 0x400 of the shared memory of its CTA, and the shared memory
of the CTA of rank 1 is 0x1000000 after that of rank 0. Every kernel begins with

```
 0  mov.u32 %r, %cluster_ctarank
 1  setp.eq.u32 %p, %r, 0              // the CTA of rank 0
 2  mov.u32 %t, %tid.x
 3  setp.eq.and.u32 %a, %t, T, %p      // the thread that reports, of the CTA of rank 0
 4  setp.eq.and.u32 %b, %t, T, !%p     // and of the CTA of rank 1
 5  setp.eq.u32 %z, %t, 0
 6  setp.ne.u32 %nz, %t, 0
 7  mov.u64 %so, 1024                  // `s` of the other CTA
 8  @%p mov.u64 %so, 16778240
 9  mov.u64 %x, 101
10  @%p mov.u64 %x, 100
11  mov.u64 %y, 7
```

and ends with `ret`. `out` stores `%y` to `w[0]` for the reporting thread of the CTA of
rank 0 and to `w[1]` for that of rank 1. -/

abbrev IForm := PTX.Instructions.Form

/-- Windows with a shared window of two slices of 16 MB. -/
def cwindows : Windows where
  const   := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared  := ⟨0x4000000, 0x2000000⟩
  param   := ⟨0x40000, 0x1000⟩
  slice   := 0x1000000

def layout : Layout :=
  { windows := cwindows, vars := [some ⟨0x100000, 16⟩, some ⟨0x400, 8⟩], funcVars := [[]],
    funcs := [0x80000000] }

def regs : List Stmt :=
  [reg u64 "%so", reg u64 "%x", reg u64 "%y", reg u32 "%r", reg u32 "%t", reg pred "%p",
   reg pred "%a", reg pred "%b", reg pred "%z", reg pred "%nz"]

def prologue (t : Nat) : List Stmt :=
  [ins "mov" ["u32"] [r "%r", r "%cluster_ctarank"],
   ins "setp" ["eq", "u32"] [r "%p", r "%r", n 0],
   ins "mov" ["u32"] [r "%t", sel "%tid" 0],
   ins "setp" ["eq", "and", "u32"] [r "%a", r "%t", n t, r "%p"],
   ins "setp" ["eq", "and", "u32"] [r "%b", r "%t", n t, .atom (.not "%p")],
   ins "setp" ["eq", "u32"] [r "%z", r "%t", n 0],
   ins "setp" ["ne", "u32"] [r "%nz", r "%t", n 0],
   ins "mov" ["u64"] [r "%so", n 1024],
   ins "mov" ["u64"] [r "%so", n 16778240] (gd "%p"),
   ins "mov" ["u64"] [r "%x", n 101],
   ins "mov" ["u64"] [r "%x", n 100] (gd "%p"),
   ins "mov" ["u64"] [r "%y", n 7]]

/-- The length of the prologue: the position of the first instruction of a body. -/
def P : Nat := 12

def out : List Stmt :=
  [ins "st" ["global", "u64"] [mem "w", r "%y"] (gd "%a"),
   ins "st" ["global", "u64"] [.brackets [.atom (.sum "w" (.int 8))], r "%y"] (gd "%b")]

def arrive (mods : List String := []) (g : Option Guard := none) : Stmt :=
  ins "barrier" (["cluster", "arrive"] ++ mods) [] g
def wait (mods : List String := []) (g : Option Guard := none) : Stmt :=
  ins "barrier" (["cluster", "wait"] ++ mods) [] g
def meet : List Stmt := [arrive, wait]
def meetAligned : List Stmt := [arrive ["aligned"], wait ["aligned"]]
/-- Every thread stores `%x` to `s` of its CTA. -/
def put (g : Option Guard := none) : Stmt := ins "st" ["shared", "u64"] [mem "s", r "%x"] g
/-- Load `s` of the other CTA to `%y`, from the address in `%so`. -/
def ldo (space : List String := ["shared::cluster"]) : Stmt :=
  ins "ld" (space ++ ["u64"]) [r "%y", mem "%so"]
/-- Store `%x` to `s` of the other CTA. -/
def sto : Stmt := ins "st" ["shared::cluster", "u64"] [mem "%so", r "%x"]

/-- The module, and the machine at the start of a launch of two CTAs of `threads`
threads, in one cluster or in none. -/
def world (body : List Stmt) (threads : Nat) (t : Nat := 0) (clustered : Bool := true) :
    Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var (var .global u64 "w" [some 2]), .var (var .shared u64 "s"),
     kernel (regs ++ prologue t ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨2, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout,
        cluster := if clustered then some ⟨2, 1, 1⟩ else none }
      { global := ((layout.image m).map (·.global)).getD {},
        shared := [[⟨0x400, (List.replicate 8 (0 : BitVec 8)).toArray, true⟩],
                   [⟨if clustered then 0x1000400 else 0x400,
                     (List.replicate 8 (0 : BitVec 8)).toArray, true⟩]],
        frames := [List.replicate threads [], List.replicate threads []] }).map (m, ·)

/-- The two words of `w`. -/
def words (s : Exec) : List (Option Nat) :=
  (List.range 2).map fun i => ((s.machine.global.load (0x100000 + 8 * i) 8).toOption).map BitVec.toNat

/-- **A run by a rule for who is next.** At step `k` the thread `order[k mod length]`
takes a step if it can, otherwise the first thread of `order` that can. The run ends when
none of them can step, or after `fuel` steps. With it the schedule that was taken. -/
def drive (m : LModule IForm) (order : List ThreadId) :
    Nat → Nat → Exec → List ThreadId → Except Stop (Exec × List ThreadId)
  | 0, _, s, acc => .ok (s, acc.reverse)
  | fuel + 1, k, s, acc =>
    let ready (j : ThreadId) : Bool :=
      s.machine.running j && Step.ready PTX.Instructions.semantics m j s
    match (order.drop (k % order.length) ++ order.take (k % order.length)).find? ready with
    | none   => .ok (s, acc.reverse)
    | some j =>
      match Step.step PTX.Instructions.semantics m j s with
      | .error e => .error e
      | .ok s'   => drive m order fuel (k + 1) s' (j :: acc)

/-- The threads of the two CTAs, those of the CTA of rank 0 first. -/
def everyone (threads : Nat) : List ThreadId :=
  (List.range threads).map (⟨0, ·⟩) ++ (List.range threads).map (⟨1, ·⟩)

/-- The threads of the two CTAs in turn: thread 0 of each, then thread 1 of each. -/
def inTurn (threads : Nat) : List ThreadId :=
  (List.range threads).flatMap fun t => [⟨0, t⟩, ⟨1, t⟩]

/-- What a run of a kernel under a rule gives: why it stopped; or whether every thread
has returned, and the two words of `w`. -/
def run (body : List Stmt) (threads : Nat) (order : List ThreadId) (t : Nat := 0)
    (clustered : Bool := true) (fuel : Nat := 400) :
    Option (Stop ⊕ (Bool × List (Option Nat))) :=
  (world body threads t clustered).map fun (m, M) =>
    match drive m order fuel 0 ⟨M, []⟩ [] with
    | .error e     => .inl e
    | .ok (s, _)   => .inr (s.machine.done, words s)

/-- The run under a schedule that is written out. -/
def under (body : List Stmt) (threads : Nat) (schedule : List ThreadId) (t : Nat := 0) :
    Option (Stop ⊕ (Bool × List (Option Nat))) :=
  (world body threads t).map fun (m, M) =>
    match Run.exec PTX.Instructions.semantics m schedule ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    => .inr (s.machine.done, words s)

/-- Whether the trace of the run of a kernel under a rule is synchronized. -/
def ordered (body : List Stmt) (threads : Nat) (order : List ThreadId) (fuel : Nat := 400) :
    Option Bool :=
  (world body threads).bind fun (m, M) =>
    match drive m order fuel 0 ⟨M, []⟩ [] with
    | .error _     => none
    | .ok (_, ids) =>
      some (Trace.synchronized (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, []⟩))

def c0 : ThreadId := ⟨0, 0⟩
def c1 : ThreadId := ⟨1, 0⟩

/-! #### The shared memory of the other CTA

"An address in shared memory can be read and written by any thread in a CTA cluster"
(5.1.7), and the CTA that accesses "has to make sure that the shared memory of the peer
CTA exists" and that the peer "hasn't exited" (2.2.2). The kernels meet at the barrier of
the cluster first, and once more before they return. -/

def readOther : List Stmt := [put] ++ meet ++ [ldo] ++ out ++ meet

-- `read the other`: each CTA reads what the other stored, whoever is given the turn.
example : run readOther 1 [c0, c1] = some (.inr (true, [some 101, some 100])) := by
  decide +kernel
example : run readOther 1 [c1, c0] = some (.inr (true, [some 101, some 100])) := by
  decide +kernel
example : run readOther 1 [c0, c0, c0, c1] = some (.inr (true, [some 101, some 100])) := by
  decide +kernel
example : run readOther 1 [c1, c1, c1, c0] = some (.inr (true, [some 101, some 100])) := by
  decide +kernel

-- `write the other`: each CTA stores its value to `s` of the other, and after one more
-- meeting reads its own.
example : run ([put] ++ meet ++ [sto] ++ meet ++
      [ins "ld" ["shared", "u64"] [r "%y", mem "s"]] ++ out) 1 [c0, c1] =
    some (.inr (true, [some 101, some 100])) := by decide +kernel

-- `its own, through the cluster`: `.shared::cluster` with `[s]` is the CTA's own variable.
example : run ([ins "st" ["shared::cluster", "u64"] [mem "s", r "%x"],
      ins "ld" ["shared::cluster", "u64"] [r "%y", mem "s"]] ++ out) 1 [c0, c1] =
    some (.inr (true, [some 100, some 101])) := by decide +kernel

-- `the other, with .shared`: "if no sub-qualifier is specified with the `.shared` state
-- space, then it defaults to `::cta`". The address is in no region of the CTA's own
-- shared memory. On the device the launch fails.
example : run ([put] ++ meet ++ [ldo ["shared"]] ++ out ++ meet) 1 [c0, c1] =
    some (.inl (.failed (.undefined (.fault .shared (.unmapped 16778240 8))))) := by
  decide +kernel

-- `the other, with a generic address`: an access without a state space, at the generic
-- address of the other's `s`. (The device's kernel converts the address with
-- `cvta.shared`, which is not defined; here the generic address is written out: the
-- shared window of the test begins at 0x4000000.)
example : run ([put] ++ meet ++ [ins "mov" ["u64"] [r "%so", n 0x4000400],
      ins "mov" ["u64"] [r "%so", n 0x5000400] (gd "%p"), ldo []] ++ out ++ meet) 1 [c0, c1] =
    some (.inr (true, [some 101, some 100])) := by decide +kernel

-- `the other, from the name of its own`: by the text the sum is the address of the
-- other's `s`; on the device the launch fails (error 715, "an illegal instruction was
-- encountered"), where a register with the same address reads it. The load is not defined
-- where it leaves the CTA (`docs/deviations.md`, D29; `scripts/probes/ld-cluster-named.py`).
example : run ([put] ++ meet ++
      [ins "ld" ["shared::cluster", "u64"] [r "%y", .brackets [.atom (.sum "s" (.int 16777216))]]
        (gd "%p"),
       ins "ld" ["shared::cluster", "u64"]
        [r "%y", .brackets [.atom (.sum "s" (.un .neg (.int 16777216)))]] (gd "%p" true)] ++
      out ++ meet) 1 [c0, c1] =
    some (.inl (.failed (.unsupported
      "ld.shared::cluster: an address formed from the name of a variable that leaves the shared memory of the CTA (D29)"))) := by
  decide +kernel

-- `named store, the other`: the same with `st.shared::cluster`; on the device the launch
-- fails in the same way. The store is not defined where it leaves the CTA (D29, unit
-- 9.7.10.11; `St.ownSlice`, `scripts/probes/st-cluster-named.py`).
example : run ([put] ++ meet ++
      [ins "st" ["shared::cluster", "u64"] [.brackets [.atom (.sum "s" (.int 16777216))], r "%x"]
        (gd "%p"),
       ins "st" ["shared::cluster", "u64"]
        [.brackets [.atom (.sum "s" (.un .neg (.int 16777216)))], r "%x"] (gd "%p" true)] ++
      out ++ meet) 1 [c0, c1] =
    some (.inl (.failed (.unsupported
      "st.shared::cluster: an address formed from the name of a variable that leaves the shared memory of the CTA (D29)"))) := by
  decide +kernel

-- Without a state space such an address is a generic one, of the shared memory of the
-- other CTA, which the access to the variable's own memory is not: the form is not
-- defined (`Addr.eval`, `Windows.keeps`). Not probed on the device.
example : run ([put] ++ meet ++
      [ins "ld" ["u64"] [r "%y", .brackets [.atom (.sum "s" (.int 16777216))]] (gd "%p"),
       ins "ld" ["u64"]
        [r "%y", .brackets [.atom (.sum "s" (.un .neg (.int 16777216)))]] (gd "%p" true)] ++
      out ++ meet) 1 [c0, c1] =
    some (.inl (.failed (.unsupported
      "an address without a state space, formed from a variable, that leaves the memory of the variable"))) := by
  decide +kernel

/-! The other CTA has to be there. Without a meeting, which of these happens is a matter
of the schedule, so a kernel that reaches into its peer without making sure of it has a
behaviour that is undefined. (`put` is at position 12, the load at 13.) -/

def reach : List Stmt := [put, ldo] ++ out

-- The CTA of rank 0 comes to its load before a thread of the other has taken a step.
example : under reach 1 (List.replicate 14 c0) =
    some (.inl (.failed (.undefined (.fault .shared (.unmapped 16778240 8))))) := by
  decide +kernel
-- The other has started, and has not stored yet: the load reads what is there.
example : under reach 1 (List.replicate 13 c0 ++ [c1, c0]) =
    some (.inr (false, [some 0, some 0])) := by decide +kernel
-- The other has read and reported and not returned yet.
example : under reach 1 (List.replicate 13 c0 ++ List.replicate 16 c1 ++ [c0]) =
    some (.inr (false, [some 0, some 100])) := by decide +kernel
-- The other has returned: its shared memory is gone.
example : under reach 1 (List.replicate 13 c0 ++ List.replicate 17 c1 ++ [c0]) =
    some (.inl (.failed (.undefined (.fault .shared (.unmapped 16778240 8))))) := by
  decide +kernel

/-! #### The barrier of the cluster -/

-- `relaxed`, `release and acquire`: the kernels compute the same.
example : run ([put, arrive ["relaxed"], wait, ldo] ++ out ++ meet) 1 [c0, c1] =
    some (.inr (true, [some 101, some 100])) := by decide +kernel
example : run ([put, arrive ["release"], wait ["acquire"], ldo] ++ out ++ meet) 1 [c0, c1] =
    some (.inr (true, [some 101, some 100])) := by decide +kernel

/-- CTAs of several threads: thread 0 stores, all meet, and the thread that reports loads
`s` of the other CTA. -/
def twoWarps (aligned : Bool) : List Stmt :=
  [put (gd "%z")] ++ (if aligned then meetAligned else meet) ++ [ldo] ++ out ++
    (if aligned then meetAligned else meet)

-- `aligned, two warps`, `two warps`: CTAs of 34 threads, a warp and two threads of a
-- second; thread 33 reports.
example : run (twoWarps true) 34 (everyone 34) 33 true 4000 =
    some (.inr (true, [some 101, some 100])) := by decide +kernel
example : run (twoWarps false) 34 (inTurn 34) 33 true 4000 =
    some (.inr (true, [some 101, some 100])) := by decide +kernel

-- `arrive twice`: "each thread must arrive at the barrier only once before the barrier
-- completes". Where both have arrived once the barrier has completed, and each arrives
-- again.
example : run ([arrive, arrive, wait] ++ out) 1 [c0, c1] =
    some (.inr (true, [some 7, some 7])) := by decide +kernel
-- Where one arrives twice while the other has not arrived, it is undefined.
example : under ([arrive, arrive, wait] ++ out) 1 (List.replicate 15 c0) =
    some (.inl (.failed (.undefined (.violated
      "a thread that arrives at the barrier of its cluster again before the barrier has completed")))) := by
  decide +kernel
-- `meet twice`: the barrier "is automatically reinitialized".
example : run (meet ++ meet ++ out) 1 [c0, c1] = some (.inr (true, [some 7, some 7])) := by
  decide +kernel

-- `wait without an arrival`, `wait twice`: no meaning here. On the device both end.
example : run ([wait] ++ out) 1 [c0, c1] =
    some (.inl (.failed (.unsupported
      "barrier.cluster.wait by a thread that has not arrived since its last wait"))) := by
  decide +kernel
example : run ([arrive, wait, wait] ++ out) 1 [c0, c1] =
    some (.inl (.failed (.unsupported
      "barrier.cluster.wait by a thread that has not arrived since its last wait"))) := by
  decide +kernel

-- `without a cluster`: a launch that names no cluster has clusters of one CTA. Both CTAs
-- have rank 0, and both report to `w[0]`.
example : run ([put] ++ meet ++ [ins "ld" ["shared::cluster", "u64"] [r "%y", mem "s"]] ++ out)
      1 [c0, c1] 0 false =
    some (.inr (true, [some 100, some 0])) := by decide +kernel

-- `a CTA that exits`: "wait for all non-exited threads of the cluster".
example : run ([ins "exit" [] [] (gd "%p" true)] ++ meet ++ out) 1 [c0, c1] =
    some (.inr (true, [some 7, some 0])) := by decide +kernel
-- `a lane that exits`: all threads but thread 0 exit at once; "wait for all non-exited
-- threads from its warp".
example : run ([ins "exit" [] [] (gd "%nz")] ++ meet ++ out) 32 (everyone 32) 0 true 4000 =
    some (.inr (true, [some 7, some 7])) := by decide +kernel
-- `a lane that exits, aligned`: ".aligned [...] indicates that all threads in the warp
-- must execute the same `barrier.cluster` instruction": undefined. On the device the
-- kernel ends as the one before.
example : run ([ins "exit" [] [] (gd "%nz")] ++ meetAligned ++ out) 32 (everyone 32) 0 true 4000 =
    some (.inl (.failed (.undefined (.violated
      "an aligned barrier.cluster instruction that a thread of the warp exited without coming to")))) := by
  decide +kernel

/-! A thread stands at the instruction until it can go on (`Step.clusterGoes`). -/

/-- Whether each of the threads `ts` can step, after a schedule, and where it is: the
position and the phase. -/
def can (body : List Stmt) (threads : Nat) (schedule ts : List ThreadId) :
    Option (List (Bool × Option (Nat × Nat))) :=
  (world body threads).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m schedule ⟨M, []⟩).toOption.map fun s =>
      ts.map fun j =>
        (Step.ready PTX.Instructions.semantics m j s,
         ((s.machine.thread? j).bind (·.top?)).map fun fr => (fr.pc, fr.phase))

-- One thread in each CTA. The CTA of rank 0 comes to its arrival (position 12): it
-- stands there, and can go on at once, its warp being itself.
example : can (meet ++ out) 1 (List.replicate 13 c0) [c0, c1] =
    some [(true, some (12, 1)), (true, some (0, 0))] := by decide +kernel
-- It goes on to its wait and stands there: it cannot step while the other has not
-- arrived.
example : can (meet ++ out) 1 (List.replicate 15 c0) [c0, c1] =
    some [(false, some (13, 1)), (true, some (0, 0))] := by decide +kernel
-- The other arrives: now it can.
example : can (meet ++ out) 1 (List.replicate 15 c0 ++ List.replicate 13 c1) [c0, c1] =
    some [(true, some (13, 1)), (true, some (12, 1))] := by decide +kernel
example : can (meet ++ out) 1 (List.replicate 15 c0 ++ List.replicate 13 c1 ++ [c0]) [c0, c1] =
    some [(true, some (14, 0)), (true, some (12, 1))] := by decide +kernel

-- Two threads in each CTA. Thread 0 comes to its arrival: it stands there until thread
-- 1 of its warp has arrived too, whatever the other CTA does.
example : can (meet ++ out) 2 (List.replicate 13 c0) [c0, ⟨0, 1⟩] =
    some [(false, some (12, 1)), (true, some (0, 0))] := by decide +kernel
example : can (meet ++ out) 2 (List.replicate 13 c0 ++ List.replicate 13 ⟨0, 1⟩) [c0, ⟨0, 1⟩] =
    some [(true, some (12, 1)), (true, some (12, 1))] := by decide +kernel

-- The aligned forms, two threads in each CTA: both threads of the CTA of rank 0 come to
-- the aligned arrival; thread 0 goes on and comes to the aligned wait while thread 1,
-- which could go on too, still stands at the arrival. That is no difference between
-- them: the warp has met at the arrival (found in a review).
example : under (meetAligned ++ out) 2
      (List.replicate 13 c0 ++ List.replicate 13 ⟨0, 1⟩ ++ [c0, c0]) =
    some (.inr (false, [some 0, some 0])) := by decide +kernel
example : can (meetAligned ++ out) 2
      (List.replicate 13 c0 ++ List.replicate 13 ⟨0, 1⟩ ++ [c0, c0]) [c0, ⟨0, 1⟩] =
    some [(false, some (13, 1)), (true, some (12, 1))] := by decide +kernel

/-- Both threads of a CTA arrive, thread 1 exits, and thread 0 comes to the wait. -/
def leaves (mods : List String) : List Stmt :=
  [arrive mods, ins "exit" [] [] (gd "%nz"), wait mods] ++ out

/-- The schedule for it, in the CTA of rank 0; the other CTA does not move. -/
def leaving : List ThreadId :=
  List.replicate 13 c0 ++ List.replicate 13 ⟨0, 1⟩ ++ [c0, ⟨0, 1⟩, ⟨0, 1⟩, c0, c0]

-- A thread of the warp exits before the aligned wait. The thread that stands at the wait
-- can step, although the other CTA has not arrived, and its step says that this is
-- undefined: a thread that waits for ever does not hide it.
example : can (leaves ["aligned"]) 2 leaving [c0] = some [(true, some (14, 1))] := by
  decide +kernel
example : under (leaves ["aligned"]) 2 (leaving ++ [c0]) =
    some (.inl (.failed (.undefined (.violated
      "an aligned barrier.cluster instruction that a thread of the warp exited without coming to")))) := by
  decide +kernel
-- Without `.aligned` the thread waits for the other CTA.
example : can (leaves []) 2 leaving [c0] = some [(false, some (14, 1))] := by decide +kernel

/-- Thread 0 of each CTA goes to another arrival than the others. -/
def apart (mods : List String) : List Stmt :=
  [ins "bra" [] [r "A"] (gd "%z"), arrive mods, ins "bra" [] [r "B"], L "A", arrive mods, L "B",
   wait] ++ out

-- Threads of a warp at different `barrier.cluster` instructions, aligned ones: undefined
-- when the second comes to its instruction.
example : under (apart ["aligned"]) 2 (List.replicate 14 c0 ++ List.replicate 14 ⟨0, 1⟩) =
    some (.inl (.failed (.undefined (.violated
      "threads of a warp that execute different barrier.cluster instructions, one of them aligned")))) := by
  decide +kernel
-- Without `.aligned` they meet: each has arrived.
example : run (apart []) 2 (everyone 2) = some (.inr (true, [some 7, some 7])) := by
  decide +kernel

/-! #### The trace: `Uniform`

Threads that come to the same aligned instruction by different ways are not told apart
by a step. The trace has what `Uniform` needs: when a thread goes on from an aligned
`barrier.cluster` instruction, the threads of its warp took the same way to it. -/

/-- Whether the trace of the run of a kernel under a rule is uniform. -/
def uniform (body : List Stmt) (threads : Nat) (order : List ThreadId) (fuel : Nat := 400) :
    Option Bool :=
  (world body threads).bind fun (m, M) =>
    match drive m order fuel 0 ⟨M, []⟩ [] with
    | .error _     => none
    | .ok (_, ids) =>
      some (Trace.uniform (everyone threads)
        (Trace.ofRun PTX.Instructions.semantics m ids ⟨M, []⟩))

/-- Thread 0 of each CTA jumps to the meeting; the others execute one more instruction
on their way. -/
def detour (aligned : Bool) : List Stmt :=
  [ins "bra" [] [r "X"] (gd "%z"), ins "mov" ["u64"] [r "%y", n 7], L "X"] ++
    (if aligned then meetAligned else meet) ++ out

example : uniform (meetAligned ++ out) 2 (everyone 2) = some true := by decide +kernel
example : uniform (meetAligned ++ out) 2 (inTurn 2) = some true := by decide +kernel
-- The kernel runs to its end either way; with the aligned forms its trace is not
-- uniform.
example : run (detour true) 2 (everyone 2) = some (.inr (true, [some 7, some 7])) := by
  decide +kernel
example : uniform (detour true) 2 (everyone 2) = some false := by decide +kernel
example : uniform (detour false) 2 (everyone 2) = some true := by decide +kernel

/-! #### The trace: the order of memory operations

"A `barrier.cluster.arrive` operation synchronizes with a `barrier.cluster.wait`
operation" (8.9.4). The store of the one CTA and the load of the other conflict, and are
ordered through the barrier. With `.relaxed` on the arrival "there are no memory ordering
and visibility guarantees": the kernel computes the same, and its trace is not
synchronized. -/

example : ordered readOther 1 [c0, c1] = some true := by decide +kernel
example : ordered readOther 1 [c1, c1, c1, c0] = some true := by decide +kernel
example : ordered ([put, arrive ["relaxed"], wait, ldo] ++ out ++ meet) 1 [c0, c1] =
    some false := by decide +kernel
example : ordered ([put, arrive ["release"], wait ["acquire"], ldo] ++ out ++ meet) 1 [c0, c1] =
    some true := by decide +kernel
-- `write the other`: the two stores to an `s`, by the two CTAs, are ordered too, and
-- the load after the second meeting.
example : ordered ([put] ++ meet ++ [sto] ++ meet ++
      [ins "ld" ["shared", "u64"] [r "%y", mem "s"]] ++ out) 1 [c0, c1] = some true := by
  decide +kernel

end PTX.Tests.Instructions.Cluster
