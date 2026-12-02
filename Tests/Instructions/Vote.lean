module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `vote.sync`, and for `vote` without `.sync`

What the decoder of `PTXLean/Instructions/Vote.lean` says, with an example for each probe
on `vote` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and kernels of one CTA with what
an RTX 5090 gave for them (`scripts/probes/vote.py`).

`vote` without `.sync` is decoded here: the examples say so, where `ptxas` rejects the
probe because it is assembled for a target that no longer has the form. Where the form is
PTX is in `Tests/Instructions/Gating.lean`.
-/

namespace PTX.Tests.Instructions.Vote

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- vote-sync-all
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.imm (.int 4294967295))])
    = .accepted := by decide +kernel
-- vote-sync-any
example : verdict (ins "vote" ["sync", "any", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- vote-sync-uni
example : verdict (ins "vote" ["sync", "uni", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- vote-sync-ballot
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.ident "%br"), .atom (.ident "%p"), .atom (.imm (.int 4294967295))])
    = .accepted := by decide +kernel
-- vote-sync-ballot-u32
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- vote-sync-negated
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.not "%p2"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- vote-sync-ballot-negated
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.ident "%br"), .atom (.not "%p"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- vote-sync-same-register
example : verdict (ins "vote" ["sync", "any", "pred"] [.atom (.ident "%p"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- vote-sync-ballot-pred-type
example : verdict (ins "vote" ["sync", "ballot", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-all-b32
example : verdict (ins "vote" ["sync", "all", "b32"] [.atom (.ident "%br"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-ballot-u32-type
example : verdict (ins "vote" ["sync", "ballot", "u32"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-ballot-b64
example : verdict (ins "vote" ["sync", "ballot", "b64"] [.atom (.ident "%bd"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-no-mode
example : verdict (ins "vote" ["sync", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-two-modes
example : verdict (ins "vote" ["sync", "all", "any", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-no-type
example : verdict (ins "vote" ["sync", "all"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-all-sync: STRICTER: the syntax of the spec has `.sync` before the mode
example : verdict (ins "vote" ["all", "sync", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-type-first: STRICTER: the syntax of the spec has the mode before the type
example : verdict (ins "vote" ["sync", "pred", "all"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-none
example : verdict (ins "vote" ["sync", "none", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-no-mask
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")])
    = .invalid := by decide +kernel
-- vote-sync-two-masks
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-mask-u64
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- vote-sync-mask-signed
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- vote-sync-mask-bits
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- vote-sync-mask-pred
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- vote-sync-mask-negative
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- vote-sync-source-u32
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-source-constant: STRICTER: "operand `a` is a predicate register"
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.imm (.int 1)), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-destination-u32
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-ballot-destination-pred
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-ballot-destination-u64
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.ident "%d"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-ballot-component: PART: a component of a vector register as destination
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%p"), .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- vote-sync-bucket
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.bucket), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-ballot-bucket
example : verdict (ins "vote" ["sync", "ballot", "b32"] [.atom (.bucket), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-guard
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p2"), .atom (.ident "%p"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- vote-sync-special-register
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%is_explicit_cluster"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-sync-mask-special-register
example : verdict (ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%lanemask_le")])
    = .invalid := by decide +kernel
-- vote-all: GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
example : verdict (ins "vote" ["all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")])
    = .accepted := by decide +kernel
-- vote-any: GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
example : verdict (ins "vote" ["any", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")])
    = .accepted := by decide +kernel
-- vote-uni: GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
example : verdict (ins "vote" ["uni", "pred"] [.atom (.ident "%p"), .atom (.not "%p2")])
    = .accepted := by decide +kernel
-- vote-ballot: GATED: PTX below `sm_70` only, from PTX 6.4 (`Tests/Instructions/Gating.lean`)
example : verdict (ins "vote" ["ballot", "b32"] [.atom (.ident "%br"), .atom (.ident "%p")])
    = .accepted := by decide +kernel
-- vote-ballot-pred
example : verdict (ins "vote" ["ballot", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")])
    = .invalid := by decide +kernel
-- vote-all-mask
example : verdict (ins "vote" ["all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- vote-no-mode
example : verdict (ins "vote" ["pred"] [.atom (.ident "%p"), .atom (.ident "%p2")])
    = .invalid := by decide +kernel
-- vote-all-one-operand
example : verdict (ins "vote" ["all", "pred"] [.atom (.ident "%p")])
    = .invalid := by decide +kernel
-- vote-all-destination-u32
example : verdict (ins "vote" ["all", "pred"] [.atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
/-! ### The instruction is a feature -/

open PTX.Instructions.Vote in
example : (features ⟨.all, .bucket, .bucket, some .bucket⟩, features ⟨.all, .bucket, .bucket, none⟩,
    features ⟨.ballot, .bucket, .bucket, none⟩)
    = ([⟨".pred"⟩, ⟨"vote.sync"⟩], [⟨".pred"⟩, ⟨"vote without .sync"⟩],
       [⟨".b32"⟩, ⟨"vote without .sync"⟩, ⟨"vote.ballot without .sync"⟩]) := by decide +kernel

/-! ### The result of a vote -/

open PTX.Instructions.Vote in
example : (result .all [(0, true), (3, true)], result .all [(0, true), (3, false)],
    result .any [(0, false), (3, true)], result .any [(0, false), (3, false)],
    result .uni [(0, false), (3, false)], result .uni [(0, true), (3, false)],
    result .ballot [(0, true), (3, false), (5, true), (31, true)])
    = (1, 0, 1, 0, 1, 0, 0x80000021) := by decide +kernel

/-! ### Kernels

As in `scripts/probes/vote.py`, under the same names. The registers are `%t`, `%d` and
`%m` (`.u32`) and the predicates `%true`, `%false`, `%ne5`, `%lt7`, `%lt16`, `%lt20` and
`%q`. Every thread begins with seven instructions:

```
0  mov.u32 %t, %tid.x
1  setp.eq.u32 %true, %t, %t
2  setp.ne.u32 %false, %t, %t
3  setp.ne.u32 %ne5, %t, 5
4  setp.lt.u32 %lt7, %t, 7
5  setp.lt.u32 %lt16, %t, 16
6  setp.lt.u32 %lt20, %t, 20
```
-/

abbrev IForm := PTX.Instructions.Form

def launch (threads : Nat) : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def regs : List Stmt :=
  [reg u32 "%t", reg u32 "%d", reg u32 "%m", reg pred "%true", reg pred "%false",
   reg pred "%ne5", reg pred "%lt7", reg pred "%lt16", reg pred "%lt20", reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "setp" ["eq", "u32"] [r "%true", r "%t", r "%t"],
   ins "setp" ["ne", "u32"] [r "%false", r "%t", r "%t"],
   ins "setp" ["ne", "u32"] [r "%ne5", r "%t", n 5],
   ins "setp" ["lt", "u32"] [r "%lt7", r "%t", n 7],
   ins "setp" ["lt", "u32"] [r "%lt16", r "%t", n 16],
   ins "setp" ["lt", "u32"] [r "%lt20", r "%t", n 20]]

/-- The linked kernel and the state after a schedule. -/
def after (threads : Nat) (body : List Stmt) (ids : List Nat) :
    Option (LModule IForm × Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m (launch threads)
      { shared := [[]], frames := [List.replicate threads []] }).map (m, ·)).map fun (m, M) =>
    (m, Run.exec PTX.Instructions.semantics m (ids.map fun t => ⟨0, t⟩) ⟨M, []⟩)

/-- Every thread has taken its first `k` steps. -/
def each (threads k : Nat) : List Nat := (List.range threads).flatMap (List.replicate k)

/-- Register `%d` of every thread, or the predicate `%q` as 1 or 0, shortened to runs:
(first thread, last thread, value). -/
def runs (l : List (Option Nat)) : List (Nat × Nat × Option Nat) :=
  (l.zipIdx.foldl (fun acc (v, t) =>
    match acc with
    | (a, _, w) :: rest => if w == v then (a, t, w) :: rest else (t, t, v) :: acc
    | []                => [(t, t, v)]) []).reverse

def ballots (threads : Nat) (s : Exec) : List (Nat × Nat × Option Nat) :=
  runs ((List.range threads).map fun t =>
    (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨1, ⟨u32, 1⟩⟩).map BitVec.toNat)

def preds (threads : Nat) (s : Exec) : List (Nat × Nat × Option Nat) :=
  runs ((List.range threads).map fun t =>
    (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨9, ⟨pred, 1⟩⟩).map BitVec.toNat)

def see {β : Type} (threads : Nat) (body : List Stmt) (ids : List Nat) (g : Exec → β) :
    Option β :=
  (after threads body ids).bind fun (_, x) => x.toOption.map g

def stop (threads : Nat) (body : List Stmt) (ids : List Nat) : Option Stop :=
  (after threads body ids).bind fun (_, x) => match x with | .error e => some e | .ok _ => none

/-- Whether thread `t` can step, and how many threads its step advances. -/
def can (threads : Nat) (body : List Stmt) (ids : List Nat) (t : Nat) : Option (Bool × Nat) :=
  (after threads body ids).bind fun (m, x) =>
    x.toOption.map fun s =>
      (Step.ready PTX.Instructions.semantics m ⟨0, t⟩ s,
       (Step.movers PTX.Instructions.semantics m ⟨0, t⟩ s).length)

def all : Nat := 0xffffffff

/-- `vote.sync.mode.pred %q, a, mask` -/
def vote (mode : String) (a : Operand) (mask : Operand := n all) : Stmt :=
  ins "vote" ["sync", mode, "pred"] [r "%q", a, mask]

/-- `vote.sync.ballot.b32 %d, a, mask` -/
def ballot (a : Operand) (mask : Operand := n all) : Stmt :=
  ins "vote" ["sync", "ballot", "b32"] [r "%d", a, mask]

def notP (name : String) : Operand := .atom (.not name)

/-! #### A whole warp -/

-- One step, named by any thread, advances all 32. While one has not arrived, none can
-- step.
example : (can 32 [vote "all" (r "%true")] (each 32 7) 0,
    can 32 [vote "all" (r "%true")] (each 32 7) 17,
    can 32 [vote "all" (r "%true")] (each 31 7) 0)
    = (some (true, 32), some (true, 32), some (false, 1)) := by decide +kernel
-- `all`, `all, one false`, `any, one false`, `uni, one false`, `any, none`, `uni, none`
example : ([vote "all" (r "%true"), vote "all" (r "%ne5"), vote "any" (r "%ne5"),
      vote "uni" (r "%ne5"), vote "any" (r "%false"), vote "uni" (r "%false")].map fun i =>
        see 32 [i] (each 32 7 ++ [0]) (preds 32))
    = [some [(0, 31, some 1)], some [(0, 31, some 0)], some [(0, 31, some 1)],
       some [(0, 31, some 0)], some [(0, 31, some 0)], some [(0, 31, some 1)]] := by
  decide +kernel
-- `ballot`, `ballot, negated`, `all, negated`
example : [see 32 [ballot (r "%lt7")] (each 32 7 ++ [0]) (ballots 32),
    see 32 [ballot (notP "%lt7")] (each 32 7 ++ [0]) (ballots 32),
    see 32 [vote "all" (notP "%false")] (each 32 7 ++ [0]) (preds 32)]
    = [some [(0, 31, some 0x7f)], some [(0, 31, some 0xffffff80)], some [(0, 31, some 1)]] := by
  decide +kernel

/-! #### Groups of a warp, and warps -/

/-- The lanes below 16 name the mask `0xffff`, the others `0xffff0000`. -/
def halves : List Stmt :=
  [ins "mov" ["u32"] [r "%m", n 0xffff0000], ins "mov" ["u32"] [r "%m", n 0xffff] (gd "%lt16")]

-- `two groups`, `two groups, all`: each group votes among its own; the step named by
-- thread 0 advances sixteen, and so does the one named by thread 16. A lane outside the
-- mask contributes a 0 to a ballot.
example : can 32 (halves ++ [ballot (r "%lt7") (r "%m")]) (each 32 9) 0 = some (true, 16) := by
  decide +kernel
example : [see 32 (halves ++ [ballot (r "%lt7") (r "%m")]) (each 32 9 ++ [0, 16]) (ballots 32),
    see 32 (halves ++ [vote "all" (r "%lt20") (r "%m")]) (each 32 9 ++ [16, 0]) (preds 32)]
    = [some [(0, 15, some 0x7f), (16, 31, some 0)],
       some [(0, 15, some 1), (16, 31, some 0)]] := by decide +kernel
-- `partial warp`, `partial warp, all`: 20 threads and the mask of all lanes. The lanes
-- that have no thread are not waited for.
example : [see 20 [ballot (r "%true")] (each 20 7 ++ [0]) (ballots 20),
    see 20 [vote "all" (r "%true")] (each 20 7 ++ [3]) (preds 20)]
    = [some [(0, 19, some 0xfffff)], some [(0, 19, some 1)]] := by decide +kernel
-- `two warps`: 64 threads, each warp for itself.
example : see 64 [ballot (r "%lt7")] (each 64 7 ++ [0, 32]) (ballots 64)
    = some [(0, 31, some 0x7f), (32, 63, some 0)] := by decide +kernel

/-! #### What is undefined, and what never meets -/

-- "The behavior of `vote.sync` is undefined if the executing thread is not in the
-- `membermask`."
example : stop 32 [vote "all" (r "%true") (n 0xfffffffe)] (each 32 7 ++ [0])
    = some (.failed (.undefined (.violated
        "a thread that is not among the lanes its collective instruction names"))) := by
  decide +kernel
-- Threads at a `vote.sync` and threads at a `shfl.sync` with the same mask do not meet:
-- the lanes below 16 are at the one, the others at the other, and none can step.
example : can 32 [ins "bra" [] [r "other"] (gd "%lt16"), ballot (r "%true"),
      ins "bra" [] [r "done"], L "other",
      ins "shfl" ["sync", "up", "b32"] [r "%d", r "%t", n 0, n 31, n all], L "done"]
      (each 32 8) 0
    = some (false, 1) := by decide +kernel

/-! ### `vote` without `.sync` has no program

The form is decoded, so that the check of a module can say where it is PTX. A machine that
comes to it stops. -/

example : stop 32 [ins "vote" ["all", "pred"] [r "%q", r "%true"]] (each 32 7 ++ [0])
    = some (.failed (.unsupported
        "vote without .sync: a form of the targets below sm_70")) := by decide +kernel

/-! No machine comes to it from a module that is valid: the floor of a launch is about all
the code of the module and about its version (`LModule.inScope`; found in a review, when
it was about the target of the kernel where it begins).

* a kernel of PTX 7.0 for `sm_80` whose body goes on with `.target sm_60`, and then has
  the removed form, or `vote.sync`, which `sm_6x` has by another rule than the one here;
* a module of PTX 6.3 for `sm_75`.

All three pass the check with the feature table, and are not launched. The first kernel
without the `.target` does not pass the check; the second does, and is launched. -/

/-- A module of the kernel `body`: whether it passes the check, and if so whether the
launch with 32 threads is admissible, and whether a machine starts. -/
def floor (version : Version) (sm : Nat) (body : List Stmt) : Option (Bool × Bool) :=
  (PTX.Instructions.checkModule
    (modOf [kernel (regs ++ prologue ++ body ++ [ret])] version sm)).toOption.map fun m =>
    ((launch 32).admissible m,
     (Machine.init m (launch 32) { shared := [[]], frames := [List.replicate 32 []] }).isSome)

example : floor ⟨7, 0⟩ 80
      [.target { arch := ⟨60, .base⟩ }, ins "vote" ["all", "pred"] [r "%q", r "%true"]]
    = some (false, false) := by decide +kernel
example : floor ⟨7, 0⟩ 80 [.target { arch := ⟨60, .base⟩ }, vote "all" (r "%true")]
    = some (false, false) := by decide +kernel
example : floor ⟨6, 3⟩ 75 [ins "vote" ["all", "pred"] [r "%q", r "%true"]]
    = some (false, false) := by decide +kernel
example : floor ⟨7, 0⟩ 80 [ins "vote" ["all", "pred"] [r "%q", r "%true"]] = none := by
  decide +kernel
example : floor ⟨7, 0⟩ 80 [vote "all" (r "%true")] = some (true, true) := by decide +kernel
-- A function of the module that no kernel calls is asked too.
example : ((PTX.Instructions.checkModule (modOf
      [func "f" (body := some [.target { arch := ⟨60, .base⟩ }, ret]),
       kernel (regs ++ prologue ++ [ret])] ⟨7, 0⟩ 80)).toOption.map fun m =>
        (m.inScope, (launch 32).admissible m)) = some (false, false) := by decide +kernel
-- Without `.sync` a component of a vector register is a destination, as for `ptxas`; with
-- it the form is not defined.
example : (verdict (ins "vote" ["ballot", "b32"] [sel "%vb" 0, r "%p"]),
    verdict (ins "vote" ["sync", "ballot", "b32"] [sel "%vb" 0, r "%p", n all]))
    = (.accepted, .undefined) := by decide +kernel

end PTX.Tests.Instructions.Vote
