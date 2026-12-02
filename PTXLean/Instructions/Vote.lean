module

public import PTXLean.Instructions.Common

/-!
# `vote.sync` (9.7.15.10), and `vote` without `.sync` (9.7.15.9)

**Status: pilot, defined in part.** The pilot for a form that was removed: `vote` without
`.sync`.

| Defined | Decoded, and no target that has it has semantics here | Not defined (decodes as `unsupported`) |
|---|---|---|
| `vote.sync.mode.pred d, {!}a, membermask` with the modes `.all`, `.any` and `.uni`; `vote.sync.ballot.b32 d, {!}a, membermask` | `vote.mode.pred d, {!}a` and `vote.ballot.b32 d, {!}a` | `vote.sync` with a component of a vector register as destination |

## `vote.sync`

"`vote.sync` will cause executing thread to wait until all non-exited threads
corresponding to `membermask` have executed `vote.sync` with the same qualifiers and same
`membermask` value before resuming execution." "In the mode form, `vote.sync` performs a
reduction of the source predicate across all non-exited threads in `membermask`": `.all`
is "true if source predicate is True for all non-exited threads in `membermask`", `.any`
"for some thread", `.uni` "if source predicate has the same value in all non-exited
threads". "In the ballot form [...] `vote.sync.ballot.b32` simply copies the predicate from
each thread in `membermask` into the corresponding bit position of destination register
`d`, where the bit position corresponds to the thread's lane id. A thread not specified in
`membermask` will contribute a 0". "The behavior of `vote.sync` is undefined if the
executing thread is not in the `membermask`."

It is a collective form (`Semantics.collective`), executed in one step of the group, as
`shfl.sync` is: the threads meet on the mode and the mask, each brings its predicate, with
the `!` of its own operand applied, and each writes the same result. The key the threads
agree on begins with a number for the instruction, 1 here and 0 for `shfl.sync`, so that
a thread at one never meets a thread at the other.

## `vote` without `.sync`: a removed form

"The `vote` instruction without a `.sync` qualifier is deprecated in PTX ISA version 6.0",
and "support for `vote` instruction without a `.sync` qualifier is removed in PTX ISA
version 6.4 for `.target sm_70` or higher". So in the versions in scope (7.0 and later) it
is PTX for the targets below `sm_70` only. `ptxas` says so of the targets it has (`sm_75`
and higher): it takes the instruction with `.version 6.3` and rejects it from 6.4 on.

The form is decoded, and names the feature `vote without .sync`, which the feature table
of the library has with two clauses: from PTX 1.2 on `sm_12` and higher until 6.4, and
from 6.4 on the targets from `sm_12` to below `sm_70` (`Instructions/Features.lean`). So the check of a
module answers as the spec does: the form is not available on `sm_70` and higher, and is
valid PTX below. It is the one kind of form here that decodes and has no program, and a
machine that came to it would stop as `unsupported`. Decoding it as `unsupported` would
hide from the check that the form exists and where. The deprecated `shfl` is treated the
same (`Instructions/Shfl.lean`).

No machine comes to it. A launch asks that the module is of PTX 7.0 or later and that
all of its code, every function and every instruction, is for `sm_70` or higher
(`Launch.admissible`, `LModule.inScope`). That it asks this of all the code was found in
a review: the floor was about the target of the kernel where it begins, and a kernel for
`sm_80` whose body goes on with `.target sm_60`, or a module of PTX 6.3 for `sm_75`,
passed the check with this form and could be launched. Worse, the first could execute
`vote.sync` there by the rule of `sm_70`, where the spec asks of `sm_6x` that the
threads execute the same instruction in convergence. Both are tests now
(`Tests/Instructions/Vote.lean`): the modules pass the check, and are not launched.

Follows `ptxas` where it is narrower than the text of the spec: the bit bucket is not a
destination.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Vote.lean`); `vote.sync` on an RTX 5090
(`scripts/probes/vote.py`, the same kernels in the model in the tests); the removed form
against `ptxas` across versions (`scripts/probes/gating.py`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Vote

inductive Mode where
  | all | any | uni | ballot
deriving DecidableEq, Repr

def modes : List (String × Mode) :=
  [("all", .all), ("any", .any), ("uni", .uni), ("ballot", .ballot)]

/-- The mode as a number, for the key the threads have to agree on. -/
def Mode.code : Mode → Nat
  | .all => 0 | .any => 1 | .uni => 2 | .ballot => 3

/-- The type the mode goes with: `.b32` for a ballot, `.pred` otherwise. -/
def Mode.type : Mode → DataType
  | .ballot => .b32
  | _       => .pred

/-- `vote{.sync}.mode.type dst, a{, mask}`; `a` is a predicate register or its complement.
Without `.sync` there is no mask. -/
structure Form where
  mode : Mode
  dst  : LAtom
  a    : LAtom
  mask : Option LAtom
deriving DecidableEq, Repr

/-- The form is `vote.sync`. -/
def Form.sync (f : Form) : Bool := f.mask.isSome

/-- The operands of the form can be read and written. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite f.mode.type f.dst && Sem.canRead .pred f.a && f.mask.all (Sem.canRead .u32 ·)

/-- A predicate register, or the complement of one. -/
def isSource : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | .notReg _   => true
  | _           => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let count (m : String) : Nat := (i.mods.filter (· == m)).length
  let ms := i.mods.filterMap (modes.lookup ·)
  if i.mods.any fun m => (modes.lookup m).isNone && !["sync", "pred", "b32"].contains m then
    invalid "vote: a modifier or a type the instruction does not have"
  else if count "sync" > 1 || count "pred" + count "b32" > 1 then
    invalid "vote: a modifier or a type twice"
  else
    match ms with
    | []          => invalid "vote: a mode is expected"
    | _ :: _ :: _ => invalid "vote: more than one mode"
    | [mode]      =>
      let sync := count "sync" == 1
      if i.mods != (if sync then ["sync"] else []) ++
          [(modes.find? (·.2 == mode)).elim "" (·.1), if mode == .ballot then "b32" else "pred"]
      then
        invalid "vote: the modifiers are .sync, the mode and its type, in this order; .pred \
          goes with .all, .any and .uni, and .b32 with .ballot"
      else
        let form (dst a : LAtom) (mask : Option LAtom) : Except DecodeError Form :=
          if !(isRegister dst && Sem.canWrite mode.type dst) then
            invalid "vote: the destination is not a register of the type"
          else if !(isSource a && Sem.canRead .pred a) then
            invalid "vote: the source is not a predicate register or the complement of one"
          else if !mask.all (fun m => isValue m && Sem.canRead .u32 m) then
            invalid "vote.sync: the mask is not a register of 32 bits or a constant"
          -- Without `.sync` the form has no program, and what is asked of it is where it
          -- is PTX.
          else if mask.isSome && !Sem.guardSafe dst then
            unsupported "vote.sync: a component of a vector register as destination"
          else .ok ⟨mode, dst, a, mask⟩
        match sync, i.operands.mapM atom? with
        | true, some [dst, a, mask] => form dst a (some mask)
        | false, some [dst, a]      => form dst a none
        | true, _  => invalid "vote.sync: a destination, a source and a mask are expected"
        | false, _ => invalid "vote: a destination and a source are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- `vote.sync`: "introduced in PTX ISA version 6.0", "requires `sm_30` or higher". -/
def feature : Feature := ⟨"vote.sync"⟩

/-- `vote` without `.sync`: introduced in PTX 1.2 on `sm_12` and higher, and "not
supported on `sm_70` or higher starting PTX ISA version 6.4". -/
def removedFeature : Feature := ⟨"vote without .sync"⟩

/-- "`vote.ballot.b32` requires `sm_20` or higher." -/
def ballotFeature : Feature := ⟨"vote.ballot without .sync"⟩

def features (f : Form) : List Feature :=
  f.mode.type.feature?.toList ++
    (if f.sync then [feature]
     else removedFeature :: (if f.mode == .ballot then [ballotFeature] else []))

/-- On what terms a thread meets others: the instruction and its mode, and the lanes its
mask names. The first number of the key is the instruction's: 1, where `shfl.sync` has
0. -/
def meets (f : Form) : Prog Eff Meet :=
  match f.mask with
  | some m =>
    (Sem.read .u32 m).bind fun mask => .pure { key := [1, f.mode.code], mask := mask.toNat }
  | none   => Sem.unsupported "vote without .sync: a form of the targets below sm_70"

/-- What a thread offers: its predicate, complemented if its operand says so. -/
def offer (f : Form) : Prog Eff (List Nat) :=
  (Sem.read .pred f.a).bind fun p => .pure [p.toNat % 2]

/-- The predicates of the threads that take part, by lane: for the thread's own lane what
it brought, for another what that lane brought, nothing for a lane that does not take
part. -/
def ballots (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) :
    List (Nat × Bool) :=
  (List.range warpSize).filterMap fun j =>
    if j == lane then some (j, own.getD 0 0 != 0)
    else (table j).map fun d => (j, d.getD 0 0 != 0)

/-- **The result of a vote** over the predicates of the lanes that take part: for a
ballot, bit `j` is the predicate of lane `j`, and 0 for a lane that does not take part. -/
def result (mode : Mode) (bs : List (Nat × Bool)) : Nat :=
  match mode with
  | .all    => (bs.all (·.2)).toNat
  | .any    => (bs.any (·.2)).toNat
  | .uni    => (bs.all (·.2) || bs.all (!·.2)).toNat
  | .ballot => bs.foldl (fun n b => if b.2 then n ||| 1 <<< b.1 else n) 0

/-- What a thread does when all have arrived: it writes the result of the vote. -/
def accept (f : Form) (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) :
    Prog Eff Control :=
  (Sem.write f.mode.type f.dst (BitVec.ofNat _ (result f.mode (ballots lane own table)))).bind
    fun _ => Prog.pure Control.next

/-- `vote.sync` as the threads execute it together. -/
def collective (f : Form) : Collective :=
  { meets := meets f, offer := offer f, accept := accept f }

/-- The collective of the form, if it has one: `vote.sync`. -/
def collective? (f : Form) : Option Collective := if f.sync then some (collective f) else none

/-- The form is not executed by one thread: `vote.sync` is executed by its group, and
`vote` without `.sync` has no program. -/
def exec (f : Form) : Prog Eff Control :=
  if f.sync then Sem.unsupported "vote.sync: the threads it names execute it together"
  else Sem.unsupported "vote without .sync: a form of the targets below sm_70"

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end Vote

end Instructions

end PTX
