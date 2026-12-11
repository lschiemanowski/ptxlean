module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `griddepcontrol` (9.7.15.14)

What the decoder of `PTXLean/Instructions/Griddepcontrol.lean` says, with one example for
each probe on `griddepcontrol` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); the cases of other versions and
targets with the feature table (`seenAt`), as `ptxas` was given them; which form each action
decodes to; and a kernel, stepped, that ends as the same kernel without `griddepcontrol`.

What the device does, in a launch without dependencies, is in
`scripts/probes/griddepcontrol.py`: the registers and the memory are as without the
instruction.
-/

namespace PTX.Tests.Instructions.Griddepcontrol

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The two actions -/

-- griddepcontrol-launch-dependents: the example of the section
example : verdict (ins "griddepcontrol" ["launch_dependents"] []) = .accepted := by
  decide +kernel
-- griddepcontrol-wait: the example of the section
example : verdict (ins "griddepcontrol" ["wait"] []) = .accepted := by decide +kernel
-- griddepcontrol-launch-dependents-guard
example : verdict (ins "griddepcontrol" ["launch_dependents"] [] (gd "%p")) = .accepted := by
  decide +kernel
-- griddepcontrol-launch-dependents-guard-negated
example : verdict (ins "griddepcontrol" ["launch_dependents"] [] (gd "%p" true))
    = .accepted := by decide +kernel
-- griddepcontrol-wait-guard
example : verdict (ins "griddepcontrol" ["wait"] [] (gd "%p")) = .accepted := by
  decide +kernel
-- griddepcontrol-wait-guard-negated
example : verdict (ins "griddepcontrol" ["wait"] [] (gd "%p" true)) = .accepted := by
  decide +kernel
-- griddepcontrol-repeated: "Repeated invocations [...] no additional side effects"
example : verdictOf [ins "griddepcontrol" ["launch_dependents"] [],
    ins "griddepcontrol" ["launch_dependents"] [], ins "griddepcontrol" ["wait"] [],
    ins "griddepcontrol" ["wait"] []] = .accepted := by decide +kernel

/-! ### One action, and no operand -/

-- griddepcontrol-no-action
example : verdict (ins "griddepcontrol" [] []) = .invalid := by decide +kernel
-- griddepcontrol-both
example : verdict (ins "griddepcontrol" ["wait", "launch_dependents"] []) = .invalid := by
  decide +kernel
-- griddepcontrol-both-reversed
example : verdict (ins "griddepcontrol" ["launch_dependents", "wait"] []) = .invalid := by
  decide +kernel
-- griddepcontrol-wait-twice
example : verdict (ins "griddepcontrol" ["wait", "wait"] []) = .invalid := by decide +kernel
-- griddepcontrol-launch-dependents-twice
example : verdict (ins "griddepcontrol" ["launch_dependents", "launch_dependents"] [])
    = .invalid := by decide +kernel
-- griddepcontrol-unknown-action
example : verdict (ins "griddepcontrol" ["launch"] []) = .invalid := by decide +kernel
-- griddepcontrol-type-before
example : verdict (ins "griddepcontrol" ["b32", "wait"] []) = .invalid := by decide +kernel
-- griddepcontrol-type-after
example : verdict (ins "griddepcontrol" ["wait", "b32"] []) = .invalid := by decide +kernel
-- griddepcontrol-sync-before
example : verdict (ins "griddepcontrol" ["sync", "wait"] []) = .invalid := by decide +kernel
-- griddepcontrol-sync-after
example : verdict (ins "griddepcontrol" ["wait", "sync"] []) = .invalid := by decide +kernel
-- griddepcontrol-uni
example : verdict (ins "griddepcontrol" ["uni", "launch_dependents"] []) = .invalid := by
  decide +kernel
-- griddepcontrol-wait-register
example : verdict (ins "griddepcontrol" ["wait"] [r "%r"]) = .invalid := by decide +kernel
-- griddepcontrol-wait-constant
example : verdict (ins "griddepcontrol" ["wait"] [n 1]) = .invalid := by decide +kernel
-- griddepcontrol-wait-bucket
example : verdict (ins "griddepcontrol" ["wait"] [.atom .bucket]) = .invalid := by
  decide +kernel
-- griddepcontrol-launch-dependents-predicate
example : verdict (ins "griddepcontrol" ["launch_dependents"] [r "%p"]) = .invalid := by
  decide +kernel
-- griddepcontrol-launch-dependents-address
example : verdict (ins "griddepcontrol" ["launch_dependents"] [mem "g"]) = .invalid := by
  decide +kernel
-- griddepcontrol-guard-not-ptx: the action is checked under a guard as well
example : verdict (ins "griddepcontrol" [] [] (gd "%p")) = .invalid := by decide +kernel

/-! ### Versions and targets

"Introduced in PTX ISA version 7.8", "Requires `sm_90` or higher". A module of the version
and the target, as `ptxas` was given it (`probev`). -/

/-- What the check of a module says, with the feature table of the instruction set. -/
inductive Seen where
  | accepted
  /-- The instruction decodes, and a feature it uses is not there under the version and
  the target. -/
  | unavailable
  | invalid
  | other
deriving DecidableEq, Repr

/-- A module of the version and the target `sm_N`, whose kernel has the instruction. -/
def moduleAt (version : Version) (sm : Nat) (i : Stmt) : Module :=
  { version, target := { arch := ⟨sm, .base⟩ }, addressSize := some .a64,
    items := [kernel [reg pred "%p", i, ret]] }

def seenAt (version : Version) (sm : Nat) (i : Stmt) : Seen :=
  match PTX.Instructions.checkModule (moduleAt version sm i) with
  | .ok _ => .accepted
  | .error (.core (.unavailable _ _ _)) => .unavailable
  | .error (.core (.link (.decode _ _ (.invalid _)))) => .invalid
  | .error _ => .other

-- griddepcontrol-wait-version-7.8
example : seenAt ⟨7, 8⟩ 90 (ins "griddepcontrol" ["wait"] []) = .accepted := by decide +kernel
-- griddepcontrol-launch-dependents-version-7.8
example : seenAt ⟨7, 8⟩ 90 (ins "griddepcontrol" ["launch_dependents"] []) = .accepted := by
  decide +kernel
/- Before PTX 7.8. `ptxas` refuses it (its message, read by hand on 2026-12-11 and not in the
saved logs: "Modifier '.wait' requires PTX ISA .version 7.8 or later");
the model refuses the module one step earlier, for its target: `sm_90` is a target from
PTX 7.8 on (`CheckError.badTarget`). Both refuse it. Since no target of PTX 7.7 is `sm_90` or
higher, the version of the feature row is checked by the row itself, below. -/
-- griddepcontrol-wait-version-7.7
example : seenAt ⟨7, 7⟩ 90 (ins "griddepcontrol" ["wait"] []) = .other := by
  decide +kernel
-- griddepcontrol-launch-dependents-version-7.7
example : seenAt ⟨7, 7⟩ 90 (ins "griddepcontrol" ["launch_dependents"] []) = .other := by
  decide +kernel
-- griddepcontrol-wait-sm89: `ptxas` refuses it (by hand, 2026-12-11: "requires .target sm_90
-- or higher")
example : seenAt ⟨7, 8⟩ 89 (ins "griddepcontrol" ["wait"] []) = .unavailable := by
  decide +kernel
-- griddepcontrol-launch-dependents-sm89
example : seenAt ⟨9, 2⟩ 89 (ins "griddepcontrol" ["launch_dependents"] []) = .unavailable := by
  decide +kernel
-- griddepcontrol-wait-sm80
example : seenAt ⟨9, 2⟩ 80 (ins "griddepcontrol" ["wait"] []) = .unavailable := by
  decide +kernel
-- griddepcontrol-wait-sm120
example : seenAt ⟨9, 2⟩ 120 (ins "griddepcontrol" ["wait"] []) = .accepted := by
  decide +kernel
-- griddepcontrol-launch-dependents-sm100
example : seenAt ⟨8, 6⟩ 100 (ins "griddepcontrol" ["launch_dependents"] []) = .accepted := by
  decide +kernel

open PTX.Instructions in
example : (Griddepcontrol.features .wait, Griddepcontrol.features .launchDependents)
    = ([⟨"griddepcontrol"⟩], [⟨"griddepcontrol"⟩]) := by decide +kernel
/-- Whether the row of the feature holds under the version and the target `sm_N`. -/
def rowHolds (version : Version) (sm : Nat) : Option Bool :=
  (PTX.Instructions.table PTX.Instructions.Griddepcontrol.feature).map
    (·.holds { version, arch := ⟨sm, .base⟩ })

-- The row: from PTX 7.8, on `sm_90` and higher; not with PTX 7.7, on any target.
example : [rowHolds ⟨7, 8⟩ 90, rowHolds ⟨9, 2⟩ 120, rowHolds ⟨7, 7⟩ 90, rowHolds ⟨7, 7⟩ 120,
      rowHolds ⟨9, 5⟩ 89]
    = [some true, some true, some false, some false, some false] := by decide +kernel

/-! ### The form each action decodes to -/

/-- The decoded form of one `griddepcontrol` in a kernel. -/
def formOf (mods : List String) : Option PTX.Instructions.Form :=
  ((link PTX.Instructions.decoder (modOf [kernel [ins "griddepcontrol" mods [], ret]])).toOption.bind
    fun m => (m.funcs[0]?.bind (·.body)).bind (·[0]?)).map (·.form)

open PTX.Instructions in
example : [formOf ["launch_dependents"], formOf ["wait"]]
    = [some (.griddepcontrol .launchDependents), some (.griddepcontrol .wait)] := by
  decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread, and the same kernel with every
`griddepcontrol` taken out: the registers end the same. In a launch that is alone `.wait`
has nothing to wait for, and the thread is not held.

```
0  griddepcontrol.wait
1  mov.u32 %a, 5
2  griddepcontrol.launch_dependents
3  add.u32 %a, %a, 1            // 6
4  griddepcontrol.wait
5  setp.eq.u32 %q, %a, 6        // true
6  @%q griddepcontrol.launch_dependents
7  @!%q griddepcontrol.wait
8  mul.lo.u32 %c, %a, 7         // 42
9  griddepcontrol.launch_dependents
```
-/

def regs : List Stmt := [reg u32 "%a", reg u32 "%c", reg pred "%q"]

def body : List Stmt :=
  [ins "griddepcontrol" ["wait"] [],
   ins "mov" ["u32"] [r "%a", n 5],
   ins "griddepcontrol" ["launch_dependents"] [],
   ins "add" ["u32"] [r "%a", r "%a", n 1],
   ins "griddepcontrol" ["wait"] [],
   ins "setp" ["eq", "u32"] [r "%q", r "%a", n 6],
   ins "griddepcontrol" ["launch_dependents"] [] (gd "%q"),
   ins "griddepcontrol" ["wait"] [] (gd "%q" true),
   ins "mul" ["lo", "u32"] [r "%c", r "%a", n 7],
   ins "griddepcontrol" ["launch_dependents"] []]

/-- The body without `griddepcontrol`. -/
def bodyWithout : List Stmt :=
  body.filter fun
    | .instr i => i.opcode != "griddepcontrol"
    | _ => true

/-- The registers `%a` and `%c` after the statements, run by one thread; nothing if the
module is not valid or a step stops. -/
def results (stmts : List Stmt) : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule (modOf [kernel (regs ++ stmts ++ [ret])])).toOption.bind
    fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate stmts.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 2).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

example : bodyWithout.length = 4 := by decide +kernel
example : results body = some [some 6, some 42] := by decide +kernel
example : results bodyWithout = some [some 6, some 42] := by decide +kernel

end PTX.Tests.Instructions.Griddepcontrol
