module

public import PTXLean.Instructions.Address

/-!
# `mbarrier` (9.7.15.16)

**Status: pilot, defined in part.** The first instruction whose object lives in memory:
the object and what the operations do to it are in the core
(`Core/Memory/Mbarrier.lean`, `Interp.mbar`).

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `mbarrier.init{.shared{::cta}}.b64 [addr], count` | `.layout::v1` |
| `mbarrier.inval{.shared{::cta}}.b64 [addr]` | |
| `mbarrier.arrive` and `mbarrier.arrive_drop`, with `.noComplete`, with `.expect_tx`, with a count, with `.release.cta` or `.relaxed.cta`, into a 64-bit register or `_` | an object in `.shared::cluster`; the scope `.cluster`; `.multicast::cluster::32b`; a component of a vector register as destination |
| `mbarrier.test_wait` and `mbarrier.try_wait`, with a state or with `.parity`, with `.acquire.cta` or `.relaxed.cta` | `.phase_type::*`, a report predicate and a report value; the scope `.cluster` |
| `mbarrier.expect_tx` and `mbarrier.complete_tx`, with `.relaxed.cta` | an object in `.shared::cluster`; the scope `.cluster`; `.multicast` |
| `mbarrier.pending_count.b64 count, state` | `.layout::v0`; `mbarrier.check_layout` |

Not defined either: `cp.async.mbarrier.arrive` (`Instructions/CpAsync.lean`), and every
asynchronous operation an `mbarrier` tracks. So the tx-count changes only by
`mbarrier.expect_tx`, `.complete_tx` and `.arrive.expect_tx` here, and nothing completes
later than the instruction that causes it.

## The operations

Each instruction computes the address of the object and performs one of the operations
of the spec on it (`MbarOp`): `init` with "the unsigned 32-bit integer `count`"; `inval`;
the expect-tx and the complete-tx operation; the arrive-on operation; and the test of a
wait.

* **`mbarrier.arrive`** "performs an arrive-on operation on the `mbarrier` object", with
  the count 1 if none is given, and "returns an opaque 64-bit register capturing the phase
  of the `mbarrier` object prior to the arrive-on operation in the destination operand
  `state`". With `.expect_tx`, "an expect-tx operation is performed prior to the
  arrive-on operation", and "the count argument of the arrive-on operation is assumed to
  be 1". The state is asked for from the kernel also when it goes to `_`.
* **`mbarrier.arrive_drop`** "decrements the expected arrival count of the `mbarrier`
  object by the value specified by the 32-bit integer operand `count`" and then arrives.
* **`mbarrier.test_wait`** "is a non-blocking instruction which tests for the completion
  of the phase", the one "specified by the 64-bit unsigned integer operand `state`", or
  "indicated by the 32-bit unsigned integer operand `phaseParity`". **`mbarrier.try_wait`**
  "is a potentially blocking instruction": "if the phase is not complete, the executing
  thread may be suspended", and it "resumes execution when the specified phase completes
  OR before the phase completes following a system-dependent time limit". So it answers
  as `test_wait` does, and when is no matter of the model: the two are one form here, and
  the time hint is not read. No thread ever waits at an `mbarrier`.
* **`mbarrier.pending_count`** has "the pending count of the `mbarrier` object prior to
  the arrive-on operation from which the state register was obtained", for a state "of a
  prior `mbarrier.arrive.noComplete` or `mbarrier.arrive_drop.noComplete` instruction".

**Memory synchronization.** An arrival has release semantics, a wait acquire semantics,
"if the `.sem` qualifier is absent", in the scope `.cta`; with `.relaxed` neither "does
[...] provide any memory ordering semantics and visibility guarantees". The form says
which (`sync`), for the trace: what a thread did before its arrival is ordered before
what a thread does after a wait that was answered yes for that phase (`Core/Trace`).

**Availability** (the features below; each row is from the notes of the spec, and
`ptxas` agrees on every version and target tried, 2026-12-02).

## Where the model follows `ptxas`, and where the spec

Follows `ptxas` where it is narrower than the text of the spec, or the spec does not say:

* a count, a parity and a time hint are a register of 32 bits of an integer or bit type,
  or a constant; a state is one of 64 bits;
* a constant count of `mbarrier.init` is from 1 to `2^20 - 1`, a constant count of an
  arrival is not 0, and a constant parity is 0 or 1;
* `.noComplete` goes with `.release.cta` and not with `.relaxed`;
* `_` is no destination of a wait or of `mbarrier.pending_count`, and the only one of an
  arrival at an object in `.shared::cluster` ("sink symbol '_' is mandatory", which the
  spec says too);
* a variable that is not `.shared` is no address of an `mbarrier`, also where the
  instruction names no state space.

Follows the spec where `ptxas` takes more (STRICTER): the modifiers come in the order of
the syntax, the variant, the synchronization, the state space and the type, where `ptxas`
takes `mbarrier.init.b64.shared` and `mbarrier.arrive.shared.release.cta.b64`.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Mbarrier.lean`); kernels on an RTX 5090
(`scripts/probes/mbarrier.py`), the same in the model.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Mbarrier

/-- The address operand of an instruction, with the state space it names. -/
structure Obj where
  space : Option StateSpace
  addr  : Addr
deriving DecidableEq, Repr

/-- A decoded instruction. `needs` are the features of the way it is written. -/
inductive Form where
  /-- `mbarrier.init [addr], count` -/
  | init (obj : Obj) (count : LAtom) (needs : List Feature)
  /-- `mbarrier.inval [addr]` -/
  | inval (obj : Obj) (needs : List Feature)
  /-- `mbarrier.expect_tx [addr], n`, or `mbarrier.complete_tx` with `complete` -/
  | tx (complete : Bool) (obj : Obj) (n : LAtom) (needs : List Feature)
  /-- `mbarrier.arrive state, [addr]{, count}`: the destination, none for `_`; the count,
  none for 1; the count of `.expect_tx`; whether it is `arrive_drop`; `.noComplete`; and
  the scope of its release semantics, none with `.relaxed`. -/
  | arrive (dst : Option LAtom) (obj : Obj) (count expect : Option LAtom)
      (drop noComplete : Bool) (sync : Option MemScope) (needs : List Feature)
  /-- `mbarrier.test_wait p, [addr], state`, and `mbarrier.try_wait`: with `parity` the
  argument is the parity of the phase; the scope of its acquire semantics, none with
  `.relaxed`. -/
  | wait (dst : LAtom) (obj : Obj) (parity : Bool) (arg : LAtom) (sync : Option MemScope)
      (needs : List Feature)
  /-- `mbarrier.pending_count count, state` -/
  | pending (dst state : LAtom)
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.0", "requires `sm_80` or higher": `mbarrier.init`,
`.inval`, `.arrive`, `.arrive_drop`, `.test_wait` and `.pending_count`. -/
def feature : Feature := ⟨"mbarrier"⟩

/-- "Support for sink symbol '_' as the destination operand is introduced in PTX ISA
version 7.1": of `mbarrier.arrive`. The notes of `mbarrier.arrive_drop` do not have the
sentence, and `ptxas` takes `_` there with PTX 7.0. -/
def sinkFeature : Feature := ⟨"mbarrier.arrive with _"⟩

/-- "Modifier `.parity` is introduced in PTX ISA version 7.1." -/
def parityFeature : Feature := ⟨"mbarrier with .parity"⟩

/-- "Support for sub-qualifier `::cta` on `.shared` introduced in PTX ISA version 7.8." -/
def ctaFeature : Feature := ⟨"mbarrier with .shared::cta"⟩

/-- "Support for `count` argument without the modifier `.noComplete` introduced in PTX
ISA version 7.8", and it "requires `sm_90` or higher". -/
def countFeature : Feature := ⟨"mbarrier.arrive with a count and without .noComplete"⟩

/-- "`mbarrier.try_wait` introduced in PTX ISA version 7.8", and it "requires `sm_90` or
higher". -/
def tryFeature : Feature := ⟨"mbarrier.try_wait"⟩

/-- "Support for `.scope` and `.sem` qualifiers introduced in PTX ISA version 8.0." -/
def semFeature : Feature := ⟨"mbarrier with .sem and .scope"⟩

/-- "Support for `.relaxed` qualifier introduced in PTX ISA version 8.6", and it
"requires `sm_90` or higher": on an arrival and on a wait. -/
def relaxedFeature : Feature := ⟨"mbarrier.arrive or a wait with .relaxed"⟩

/-- `mbarrier.expect_tx` and `mbarrier.complete_tx`, "introduced in PTX ISA version 8.0",
and the "qualifier `.expect_tx`", which "requires `sm_90` or higher", as they do. -/
def txFeature : Feature := ⟨"mbarrier: transactions"⟩

/-- The instruction is one of these. -/
def claims (i : LInstr) : Bool := i.opcode == "mbarrier"

/-- The operations, as the instruction names them. -/
def operations : List String :=
  ["init", "inval", "arrive", "arrive_drop", "test_wait", "try_wait", "pending_count",
   "expect_tx", "complete_tx", "check_layout"]

/-- The qualifiers of PTX 9.3 and 9.4, which are not defined. -/
def later : List String :=
  ["layout::v0", "layout::v1", "phase_type::primary", "phase_type::conditional",
   "multicast::cluster::32b"]

/-- What is written between the operation and the type, in the order of the syntax: a
variant of the operation, a synchronization with its scope, and a state space. -/
structure Quals where
  variant : Option String := none
  sem     : Option (String × String) := none
  space   : Option String := none
deriving DecidableEq, Repr

/-- The qualifiers of an instruction whose modifiers after the operation are `mods`:
`variants` are the variants the operation has, and `orders` its synchronizations. -/
def quals (variants orders : List String) (mods : List String) : Except DecodeError Quals :=
  let (variant, m1) : Option String × List String :=
    match mods with
    | v :: r => if variants.contains v then (some v, r) else (none, mods)
    | []     => (none, [])
  let (sem, m2) : Option (String × String) × List String :=
    match m1 with
    | a :: b :: r => if orders.contains a then (some (a, b), r) else (none, m1)
    | _           => (none, m1)
  let (space, m3) : Option String × List String :=
    match m2 with
    | sp :: r =>
      if ["shared", "shared::cta", "shared::cluster"].contains sp then (some sp, r) else (none, m2)
    | [] => (none, [])
  if m3 != ["b64"] then
    invalid "mbarrier: a variant, a synchronization with its scope, a state space and the \
      type .b64 are expected, in this order"
  else if sem.any fun x => !["cta", "cluster"].contains x.2 then
    invalid "mbarrier: the scope is .cta or .cluster"
  else .ok { variant, sem, space }

/-- The object an instruction is on: its address, with the state space the instruction
names. With `cluster` the instruction can be on an object of another CTA of the cluster,
which is not defined. -/
def obj (cfg : Config) (cluster : Bool) (q : Quals) (o : LOperand) :
    Except DecodeError (Obj × List Feature) :=
  (Addr.of o).bind fun p =>
    if q.space == some "shared::cluster" && !cluster then
      invalid "mbarrier: an operation that is not on an object in .shared::cluster"
    -- A variable is a `.shared` one also where the instruction names no state space
    -- (`ptxas`: "Illegal state space for address operand").
    else if !p.goesWith (some .shared) then
      invalid "mbarrier: the address is a register or a .shared variable"
    else if q.space == some "shared::cluster" then
      unsupported "mbarrier: an object in the shared memory of another CTA of the cluster"
    else if q.sem.any (·.2 == "cluster") then unsupported "mbarrier: the scope .cluster"
    else if cfg.addressSize != .a64 then unsupported "mbarrier: 32-bit addressing"
    else
      p.get.map fun addr =>
        (⟨q.space.map fun _ => .shared, addr⟩,
         (if q.space == some "shared::cta" then [ctaFeature] else []) ++
           (if q.space.isNone && !p.named then [genericFeature] else []) ++
           (if q.sem.isSome then [semFeature] else []))

/-- A count, a parity or a time hint: a register of 32 bits of an integer or bit type, or
a constant. -/
def isCount (a : LAtom) : Bool := isValue a && Sem.canRead .u32 a

/-- A state: a register of 64 bits of an integer or bit type, or a constant. -/
def isState (a : LAtom) : Bool := isValue a && Sem.canRead .u64 a

/-- The value of a constant operand. -/
def constant? : LAtom → Option Nat
  | .imm c => c.int?.map (·.1.toNat)
  | _      => none

/-- A constant that is negative. -/
def negative : LAtom → Bool
  | .imm c => c.int?.any fun x => x.2 && x.1.toInt < 0
  | _      => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match i.mods with
  | [] => invalid "mbarrier: an operation is expected"
  | op :: mods =>
    if !operations.contains op then invalid "mbarrier: not an operation of the instruction"
    else if mods.any later.contains then
      unsupported "mbarrier: the layouts, the phase types and .multicast"
    else if op == "check_layout" then invalid "mbarrier.check_layout: a layout is expected"
    else if op == "pending_count" then
      match mods, i.operands.mapM atom? with
      | ["b64"], some [dst, state] =>
        if !(isRegister dst && Sem.canWrite .u32 dst && isState state) then
          invalid "mbarrier.pending_count: a register of 32 bits and a state are expected"
        else if !Sem.guardSafe dst then
          unsupported "mbarrier.pending_count: a component of a vector register as destination"
        else .ok (.pending dst state)
      | ["b64"], _ => invalid "mbarrier.pending_count: a destination and a state are expected"
      | _, _       => invalid "mbarrier.pending_count: only the type .b64 is expected"
    else if op == "init" || op == "inval" then
      (quals [] [] mods).bind fun q =>
        match op, i.operands with
        | "init", [a, .atom count] =>
          (obj cfg false q a).bind fun (o, needs) =>
            if !isCount count then
              invalid "mbarrier.init: the count is a register of 32 bits or a constant"
            else if negative count || (constant? count).any (fun n => n == 0 || Mbar.limit < n)
            then invalid "mbarrier.init: a count that is not from 1 to 2^20 - 1"
            else .ok (.init o count needs)
        | "inval", [a] => (obj cfg false q a).map fun (o, needs) => .inval o needs
        | "init", _    => invalid "mbarrier.init: an address and a count are expected"
        | _, _         => invalid "mbarrier.inval: an address is expected"
    else if op == "expect_tx" || op == "complete_tx" then
      (quals [] ["relaxed"] mods).bind fun q =>
        match i.operands with
        | [a, .atom n] =>
          (obj cfg true q a).bind fun (o, needs) =>
            if !isCount n then
              invalid "mbarrier: the count is a register of 32 bits or a constant"
            else .ok (.tx (op == "complete_tx") o n (txFeature :: needs))
        | _ => invalid "mbarrier: an address and a count are expected"
    else if op == "arrive" || op == "arrive_drop" then
      (quals ["noComplete", "expect_tx"] ["release", "relaxed"] mods).bind fun q =>
        if q.variant == some "noComplete" && q.sem.any (· != ("release", "cta")) then
          invalid "mbarrier: .noComplete goes with .release.cta only"
        else
          match i.operands with
          | .atom dst :: a :: rest =>
            if q.space == some "shared::cluster" && dst != .bucket then
              invalid "mbarrier: an arrival at an object in .shared::cluster returns no state"
            else
            (obj cfg true q a).bind fun (o, needs) =>
              let relaxed := q.sem.any (·.1 == "relaxed")
              let sync : Option MemScope := if relaxed then none else some .cta
              let needs := needs ++ (if relaxed then [relaxedFeature] else []) ++
                (if dst == .bucket && op == "arrive" then [sinkFeature] else [])
              if !(dst == .bucket || (isRegister dst && Sem.canWrite .u64 dst)) then
                invalid "mbarrier: the state is a register of 64 bits or _"
              else
                match q.variant, rest.mapM atom? with
                | none, some [] =>
                  if !Sem.guardSafe dst then
                    unsupported "mbarrier: a component of a vector register as destination"
                  else .ok (.arrive (if dst == .bucket then none else some dst) o none none
                    (op == "arrive_drop") false sync needs)
                | some v, some [n] =>
                  if !isCount n then
                    invalid "mbarrier: the count is a register of 32 bits or a constant"
                  else if v == "noComplete" && (negative n || constant? n == some 0) then
                    invalid "mbarrier: an arrival count of 0"
                  else if !Sem.guardSafe dst then
                    unsupported "mbarrier: a component of a vector register as destination"
                  else if v == "expect_tx" then
                    .ok (.arrive (if dst == .bucket then none else some dst) o none (some n)
                      (op == "arrive_drop") false sync (txFeature :: needs))
                  else
                    .ok (.arrive (if dst == .bucket then none else some dst) o (some n) none
                      (op == "arrive_drop") true sync needs)
                | none, some [n] =>
                  if !isCount n then
                    invalid "mbarrier: the count is a register of 32 bits or a constant"
                  else if negative n || constant? n == some 0 then
                    invalid "mbarrier: an arrival count of 0"
                  else if !Sem.guardSafe dst then
                    unsupported "mbarrier: a component of a vector register as destination"
                  else .ok (.arrive (if dst == .bucket then none else some dst) o (some n) none
                    (op == "arrive_drop") false sync (countFeature :: needs))
                | _, _ =>
                  invalid "mbarrier: a state, an address and a count are expected; with \
                    .noComplete and .expect_tx the count is not optional"
          | _ => invalid "mbarrier: a state and an address are expected"
    else
      -- `test_wait` and `try_wait`
      (quals ["parity"] ["acquire", "relaxed"] mods).bind fun q =>
        match i.operands with
        | .atom dst :: a :: .atom arg :: rest =>
          (obj cfg false q a).bind fun (o, needs) =>
            let parity := q.variant == some "parity"
            let relaxed := q.sem.any (·.1 == "relaxed")
            let needs := needs ++ (if relaxed then [relaxedFeature] else []) ++
              (if parity then [parityFeature] else []) ++
              (if op == "try_wait" then [tryFeature] else [])
            if !(isRegister dst && Sem.canWrite .pred dst) then
              invalid "mbarrier: the result of a wait is a predicate register"
            else if !(if parity then isCount arg else isState arg) then
              invalid "mbarrier: a wait names the phase by a state of 64 bits, or with \
                .parity by a number of 32 bits"
            else if parity && (negative arg || (constant? arg).any (1 < ·)) then
              invalid "mbarrier: a constant parity is 0 or 1"
            else
              match op, rest.mapM atom? with
              | _, some [] => .ok (.wait dst o parity arg (if relaxed then none else some .cta) needs)
              | "try_wait", some [hint] =>
                if !isCount hint then
                  invalid "mbarrier.try_wait: the time hint is a register of 32 bits or a constant"
                else .ok (.wait dst o parity arg (if relaxed then none else some .cta) needs)
              | _, _ => invalid "mbarrier: a predicate, an address and a state are expected, \
                  and for try_wait a time hint after them"
        | _ => invalid "mbarrier: a predicate, an address and a state are expected"

/-- The operands of the form can be read and written. -/
def Form.typed : Form → Bool
  | .init o count _ => o.addr.typed && Sem.canRead .u32 count
  | .inval o _      => o.addr.typed
  | .tx _ o n _     => o.addr.typed && Sem.canRead .u32 n
  | .arrive dst o count expect _ _ _ _ =>
    o.addr.typed && dst.all (Sem.canWrite .u64 ·) && count.all (Sem.canRead .u32 ·) &&
      expect.all (Sem.canRead .u32 ·)
  | .wait dst o parity arg _ _ =>
    o.addr.typed && Sem.canWrite .pred dst &&
      (if parity then Sem.canRead .u32 arg else Sem.canRead .u64 arg)
  | .pending dst state => Sem.canWrite .u32 dst && Sem.canRead .u64 state

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- What the form needs to be available. -/
def features : Form → List Feature
  | .init _ _ needs | .inval _ needs | .tx _ _ _ needs | .arrive _ _ _ _ _ _ _ needs
  | .wait _ _ _ _ _ needs => feature :: needs
  | .pending _ _ => [feature]

/-- What the instructions do: the address is computed, the operands are read, and the
operation is performed on the object (`Interp.mbar`). -/
def exec : Form → Prog Eff Control
  | .init o count _ =>
    (o.addr.eval o.space).bind fun a =>
      (Sem.read .u32 count).bind fun c =>
        (Sem.mbar a.1.space a.2 (.init c.toNat)).bind fun _ => .pure .next
  | .inval o _ =>
    (o.addr.eval o.space).bind fun a =>
      (Sem.mbar a.1.space a.2 .inval).bind fun _ => .pure .next
  | .tx complete o n _ =>
    (o.addr.eval o.space).bind fun a =>
      (Sem.read .u32 n).bind fun c =>
        (Sem.mbar a.1.space a.2 (if complete then .complete c.toNat else .expect c.toNat)).bind
          fun _ => .pure .next
  | .arrive dst o count expect drop noComplete sync _ =>
    (o.addr.eval o.space).bind fun a =>
      (match count with
       | some c => (Sem.read .u32 c).bind fun v => .pure v.toNat
       | none   => .pure 1).bind fun n =>
        (match expect with
         | some e =>
           (Sem.read .u32 e).bind fun v =>
             (Sem.mbar a.1.space a.2 (.expect v.toNat)).bind fun _ => .pure ()
         | none   => .pure ()).bind fun _ =>
          (Sem.mbar a.1.space a.2 (.arrive n drop noComplete sync)).bind
            fun (st : BitVec 64) =>
              (match dst with
               | some d => Sem.write .u64 d st
               | none   => .pure ()).bind fun _ => .pure .next
  | .wait dst o parity arg sync _ =>
    (o.addr.eval o.space).bind fun a =>
      (if parity then (Sem.read .u32 arg).bind fun v => .pure (Mbar.Probe.parity v.toNat)
       else (Sem.read .u64 arg).bind fun v => .pure (Mbar.Probe.state v)).bind fun probe =>
        (Sem.mbar a.1.space a.2 (.test probe sync)).bind fun (yes : Bool) =>
          (Sem.write .pred dst (BitVec.ofBool yes)).bind fun _ => .pure .next
  | .pending dst state =>
    (Sem.read .u64 state).bind fun st =>
      (Sem.pendingOf st).bind fun n =>
        (Sem.write .u32 dst (BitVec.ofNat 32 n)).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end Mbarrier

end Instructions

end PTX
