module

public import PTXLean.Instructions.Common

/-!
# `bar.sync` and `barrier.sync`: wait at a barrier of the CTA (PTX ISA 9.7.15.1), and the barrier of a cluster (9.7.15.3)

```
barrier{.cta}.sync{.aligned}      a{, b};
bar{.cta}.sync                    a{, b};
```

"Performs barrier synchronization and communication within a CTA. Each CTA instance has
sixteen barriers numbered 0..15." Operand `a` is the barrier, "an immediate constant or
register with value 0 through 15", and `b` "the number of threads participating in the
barrier. If no thread count is specified, all threads in the CTA participate". "When
specifying a thread count, the value must be a multiple of the warp size."

## What it does

The instruction "causes executing thread to wait for all non-exited threads from its warp
and marks warps' arrival at barrier", and to wait "for non-exited threads of all other
warps participating in the barrier to arrive". "When a barrier completes, the waiting
threads are restarted without delay, and the barrier is reinitialized so that it can be
immediately reused."

Here the thread reads the barrier and the count, signals its arrival (the effect `arrive`)
and stays at the instruction in a later phase: it is parked. What a barrier waits for,
when it is complete and for which threads, and the step that then moves those threads on,
are the kernel's (`Step.participants`, `Step.release`, `PTXLean/Core/Step/Basic.lean`). An
instruction whose guard fails is not executed: the thread does not arrive.

## Aligned

"`bar{.cta}.sync` is equivalent to `barrier{.cta}.sync.aligned`", and for a target of
`sm_6x` or below `barrier` without `.aligned` is too. An aligned instruction "indicates
that all threads in CTA will execute the same `barrier{.cta}` instruction. In
conditionally executed code, an aligned `barrier{.cta}` instruction should only be used if
it is known that all threads in CTA evaluate the condition identically, otherwise behavior
is undefined." What the model makes of it (`Interp.arrived`, `Step.resume`):

* arrivals at one barrier, one of them by an aligned instruction, are at the same
  instruction, whichever came first. Two threads of a warp at different ones are
  undefined. Two warps at different ones have no meaning here: the spec's own example of
  a producer and a consumer has warps at `bar.arrive` and at `bar.sync` on one barrier;
* when a barrier with an aligned arrival and no count completes, no thread of the CTA
  has exited. A thread that exited did not execute the instruction the others execute:
  undefined. For `barrier.sync` without `.aligned` such a thread is not waited for, which
  is what the device does for both. (With a count, in either form, a warp of which a
  thread has exited does not count and its threads have no meaning: `Step.broken`.);
* an aligned instruction under a guard is not defined here. A thread whose guard fails
  would pass an instruction that others execute, and telling that apart from a thread
  that is only later needs what `mma.sync` has for it (`Thread.passed`).

Not found: a thread that is alive, never comes to an aligned instruction, and does not
exit either. The others wait for it.

Not found either: threads that come to the same aligned instruction by different ways, in
different rounds of a loop for one. The function and position of an arrival say where the
thread is, not how it came there, and such threads meet here where the spec has undefined
behaviour. That the threads of a kernel come to each aligned barrier alike is an
obligation of a theorem about the kernel (`Uniform`, `docs/design.md` 9.1).

"The optional `.cta` qualifier simply indicates CTA-level applicability of the barrier
and it doesn't change the semantics of the instruction."

## `bar.arrive` and `bar.red`

Forms of their own (`More`), so that what is proved of `bar.sync` stays as it is.

* **`bar.arrive a, b`**: every barrier instruction "causes executing thread to wait for
  all non-exited threads from its warp and marks warps' arrival at barrier", and
  `bar.arrive` "does not cause executing thread to wait for threads of other
  participating warps". So the thread signals its arrival and stays at the instruction
  until every thread of its warp that has not exited has arrived at the barrier; then it
  goes on, and its arrival stays until the barrier completes (`Step.meets?`,
  `Step.passes?`). "A non-zero thread count is required." What the thread did before is
  ordered before what a thread that waits at the barrier does after it has completed;
  what it does after its arrival is not (`Core/Trace`). A barrier that is complete while
  no thread waits at it is completed by the step of a thread that arrived: "when a
  barrier completes [...] the barrier is reinitialized so that it can be immediately
  reused", so a warp can come to `bar.arrive 0, 32` twice in a row.
* **`bar.red`** "performs a reduction operation across threads. The `c` predicate (or its
  complement) from all threads in the CTA are combined using the specified reduction
  operator. Once the barrier count is reached, the final value is written to the
  destination register in all threads waiting at the barrier." The thread brings its
  predicate with its arrival (`Eff.bring`), and the kernel writes the result when the
  barrier completes (`Step.reduce`): the number of threads with a true predicate for
  `.popc`, whether all had one for `.and`, whether any had one for `.or`, over the
  threads the barrier completes for.
* "`barrier{.cta}.red` should not be intermixed with `barrier{.cta}.sync` or
  `barrier{.cta}.arrive` using the same active barrier. Execution in this case is
  unpredictable." It is undefined here, and so are two reductions of different kinds at
  one barrier, of which the spec says nothing: on an RTX 5090 the launch fails in each of
  these cases ("an illegal instruction was encountered").

Follows `ptxas` where it is narrower than the text: the destination of `.popc` is a
register of 32 bits of an integer or bit type, and that of `.and` and `.or` a predicate
register; the bit bucket is none. Follows the spec where `ptxas` takes more (STRICTER):
the modifiers come in the order `.red`, the reduction, `.aligned`, the type. The last
operand is a predicate register, its complement, or an integer constant ("integer
constants may be used as predicates", 4.5.3). Not defined: a component of a vector
register as destination, and an aligned form under a guard.

## `barrier.cluster` (9.7.15.3)

```
barrier.cluster.arrive{.sem}{.aligned};      .sem = {.release, .relaxed}
barrier.cluster.wait{.acquire}{.aligned};
```

"Performs barrier synchronization and communication within a cluster." One barrier for
each cluster, and no operands. `barrier.cluster.arrive` "marks warps' arrival at barrier
without causing executing thread to wait for threads of other participating warps";
`barrier.cluster.wait` "causes the executing thread to wait for all non-exited threads of
the cluster to perform `barrier.cluster.arrive`"; and both "cause the executing thread to
wait for all non-exited threads from its warp". "When all non-exited threads in the
cluster have executed `barrier.cluster.arrive`, the barrier completes and is
automatically reinitialized", and "each thread must arrive at the barrier only once
before the barrier completes".

A form of `More` too. The thread comes to the instruction (the effect `cluster`) and
stays at it in a later phase; when it goes on is the kernel's (`Step.clusterGoes`,
`Interp.clustered`, where the rules are). A wait of a thread that has not arrived since
its last wait is not defined: the spec describes the wait after an arrival.

Memory: "a `barrier.cluster.arrive` operation synchronizes with a `barrier.cluster.wait`
operation" (8.9.4). An arrival has `.release` semantics unless it says `.relaxed`, which
"specifies that there are no memory ordering and visibility guarantees"; a wait has
`.acquire` semantics, written or not. In the trace of a run an arrival that synchronizes
is before every wait for the completion it belongs to, and the threads of a warp are
asked to have come to an aligned form the same way (`Core/Trace`, `Uniform`).

Follows the spec where `ptxas` takes more (STRICTER): `.aligned` comes after the
synchronization. Not defined: an aligned form under a guard, as for the other barriers.
It is `barrier`, not `bar`, and it has no `.cta`.

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`),
and what the threads of a CTA do with an RTX 5090 (`scripts/probes/bar.py`): threads that
exited, before or while others wait, are not waited for; one warp is a count of 32; a
count of 64 with one of two warps exited is never reached. The device does this for
`bar.sync`, and lets two warps at two `bar.sync` instructions meet; the model is stricter
for the aligned forms, as said above, and has what the device does for `barrier.sync`.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Bar

/-- `bar{.cta}.sync a{, b}` or `barrier{.cta}.sync{.aligned} a{, b}`. -/
structure Form where
  /-- The barrier. -/
  a       : LAtom
  /-- The thread count, if one is given. -/
  b       : Option LAtom
  aligned : Bool
  needs   : List Feature
deriving DecidableEq, Repr

/-- The operands can be read as `.u32`. -/
def Form.typed (f : Form) : Bool := Sem.canRead .u32 f.a && f.b.all (Sem.canRead .u32)

/-- "`bar.sync` without a thread count introduced in PTX ISA version 1.0." -/
def feature : Feature := ⟨"bar.sync"⟩

/-- "Register operands, thread count, and `bar.{arrive,red}` introduced in PTX ISA version
2.0", and they "require `sm_20` or higher". -/
def countFeature : Feature := ⟨"bar with a register operand or a thread count"⟩

/-- "`barrier` instruction introduced in PTX ISA version 6.0", and it "requires `sm_30` or
higher". -/
def barrierFeature : Feature := ⟨"barrier"⟩

/-- "`.cta` qualifier introduced in PTX ISA version 7.8." -/
def ctaFeature : Feature := ⟨"bar and barrier with .cta"⟩

/-- The instruction is one of these. -/
def claims (i : LInstr) : Bool := i.opcode == "bar" || i.opcode == "barrier"

def kinds : List String := ["sync", "arrive", "red"]
def others : List String := ["cta", "aligned", "popc", "and", "or", "u32", "pred"]

/-- Which form an instruction is, if it is one that is defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  let count (name : String) : Nat := (i.mods.filter (· == name)).length
  if i.mods.contains "warp" then unsupported "bar.warp.sync: not defined yet"
  else if i.mods.contains "cluster" then unsupported "barrier.cluster: decoded as a form of its own"
  else if i.mods.any fun m => !(kinds ++ others).contains m then
    invalid "bar: a modifier the instruction does not have"
  else if (kinds ++ ["cta", "aligned"]).any fun k => count k > 1 then
    invalid "bar: a modifier twice"
  else if i.opcode == "bar" && i.mods.contains "aligned" then
    invalid "bar: .aligned is written with barrier"
  else
    match i.mods.filter (kinds.contains ·) with
    | ["sync"] =>
      if i.mods.any (["popc", "and", "or", "u32", "pred"].contains ·) then
        invalid "bar.sync: a modifier of bar.red"
      else if i.mods != (if i.mods.contains "cta" then ["cta"] else []) ++ ["sync"] ++
          (if i.mods.contains "aligned" then ["aligned"] else []) then
        invalid "bar.sync: the modifiers are .cta, .sync and .aligned, in this order"
      else
        let ok (x : LAtom) : Bool := isValue x && Sem.canRead .u32 x
        -- A constant is checked where it is written: `ptxas` does.
        let below (x : LAtom) (p : Nat → Bool) : Bool :=
          match x with
          | .imm c => (c.toBits? .u32).any fun v => p v.toNat
          | _      => true
        let form (a : LAtom) (b : Option LAtom) : Except DecodeError Form :=
          if !(ok a && b.all ok) then
            invalid "bar.sync: the barrier and the thread count are registers of 32 bits or \
              constants"
          else if !below a (· < 16) then invalid "bar.sync: the barriers are 0 to 15"
          else if !b.all (below · (· % warpSize == 0)) then
            invalid "bar.sync: a thread count is a multiple of the warp size"
          else if i.guarded && (i.opcode == "bar" || i.mods.contains "aligned" ||
              cfg.arch.num < 70) then
            unsupported "bar.sync: an aligned barrier under a guard"
          else
            .ok ⟨a, b, i.opcode == "bar" || i.mods.contains "aligned" || cfg.arch.num < 70,
              (if i.opcode == "barrier" then [barrierFeature] else []) ++
              (if i.mods.contains "cta" then [ctaFeature] else []) ++
              (if b.isSome || isRegister a then [countFeature] else [])⟩
        match i.operands.mapM atom? with
        | some [a]    => form a none
        | some [a, b] => form a (some b)
        | _           => invalid "bar.sync: a barrier, and a thread count if wanted, are expected"
    -- These two are forms of their own (`More`, `parseMore`).
    | ["arrive"] => unsupported "bar.arrive: decoded as a form of its own"
    | ["red"]    => unsupported "bar.red: decoded as a form of its own"
    | []         => invalid "bar: one of .sync, .arrive and .red is expected"
    | _          => invalid "bar: more than one of .sync, .arrive and .red"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features (f : Form) : List Feature := feature :: f.needs

/-- What the instruction does: the thread reads the barrier and the count, signals its
arrival, and stays at the instruction in a later phase until the barrier completes. -/
def exec (f : Form) : Prog Eff Control :=
  (Sem.read .u32 f.a).bind fun a =>
    (match f.b with
      | none   => Prog.pure none
      | some b => (Sem.read .u32 b).bind fun n => Prog.pure (some n.toNat)).bind fun count =>
      (Sem.arrive a.toNat count f.aligned true).bind fun _ => Prog.pure (Control.phase 1)

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## What the program does -/

section Laws

variable {d : Decls} {id : ThreadId} {s : Exec} {fr : Frame} {rest : List Frame}

/-- The thread count the instruction names is `count`: none, or what its second operand
reads as. -/
def CountIs (f : Form) (d : Decls) (id : ThreadId) (s : Exec) (count : Option Nat) : Prop :=
  match f.b with
  | none   => count = none
  | some b => ∃ n : BitVec DataType.u32.width, Interp.Reads d id .u32 b s n ∧ count = some n.toNat

/-- It is so where a step begins. -/
theorem CountIs.enter {f : Form} {count : Option Nat} {id' : ThreadId}
    (h : CountIs f d id s count) : CountIs f d id (Step.enter id' s) count := by
  unfold CountIs at h ⊢
  split
  · next hb => rw [hb] at h; exact h
  · next b hb =>
    rw [hb] at h
    obtain ⟨n, hn, e⟩ := h
    exact ⟨n, hn.enter, e⟩

/-- **What `bar.sync` does.** The barrier reads as `a` and the count is `count`; the
arrival has a meaning (`Interp.arrived`, `Interp.arrived_ok`). Then the arrival is
recorded with the thread, and the thread stays at the instruction in phase 1. -/
theorem behaves_exec (f : Form) {a : BitVec DataType.u32.width} {count : Option Nat}
    {x : Arrival} (h : Step.InCall s id fr rest) (ha : Interp.Reads d id .u32 f.a s a)
    (hb : CountIs f d id s count)
    (hok : ∀ th, s.machine.thread? id = some th →
      Interp.arrived id a.toNat count f.aligned true th s.machine =
        .ok { th with arrivals := x :: th.arrivals }) :
    Interp.Behaves d id (exec f) s (.ok (.phase 1, Step.arrivedAt id x s)) := by
  unfold exec
  rw [ha.behaves_bind]
  unfold CountIs at hb
  cases hfb : f.b with
  | none =>
    rw [hfb] at hb
    subst hb
    exact (h.behaves_arrive_bind hok _ _).mpr (Interp.behaves_pure _ _)
  | some b =>
    rw [hfb] at hb
    obtain ⟨n, hn, rfl⟩ := hb
    show Interp.Behaves d id (((Sem.read .u32 b).bind fun n => Prog.pure (some n.toNat)).bind
      fun count => (Sem.arrive a.toNat count f.aligned true).bind fun _ =>
        Prog.pure (Control.phase 1)) s _
    rw [Prog.bind_assoc, hn.behaves_bind]
    exact (h.behaves_arrive_bind hok _ _).mpr (Interp.behaves_pure _ _)

end Laws

/-! ## `bar.arrive` and `bar.red` -/

/-- A decoded `bar.arrive` or `bar.red`. -/
inductive More where
  /-- `bar{.cta}.arrive a, b` or `barrier{.cta}.arrive{.aligned} a, b` -/
  | arrive (a b : LAtom) (aligned : Bool) (needs : List Feature)
  /-- `bar{.cta}.red.op.type d, a{, b}, {!}c`: the reduction, the register the result goes
  to, the barrier, the thread count if one is given, and the predicate. -/
  | red (op : RedOp) (dst : RegRef) (a : LAtom) (b : Option LAtom) (c : LAtom) (aligned : Bool)
      (needs : List Feature)
  /-- `barrier.cluster.arrive{.sem}{.aligned}` (`wait` false) or
  `barrier.cluster.wait{.acquire}{.aligned}`; `sync` says that it synchronizes memory,
  which an arrival with `.relaxed` does not. -/
  | cluster (wait aligned sync : Bool) (needs : List Feature)
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.8", and "requires `sm_90` or higher" (9.7.15.3). -/
def clusterFeature : Feature := ⟨"barrier.cluster"⟩

/-- "Support for `.acquire`, `.relaxed`, `.release` qualifiers introduced in PTX ISA version
8.0" (9.7.15.3). -/
def clusterSemFeature : Feature := ⟨"barrier.cluster with a synchronization"⟩

/-- The instruction is `bar.arrive`, `bar.red` or `barrier.cluster`. -/
def more (i : LInstr) : Bool :=
  claims i && !i.mods.contains "warp" &&
    (i.mods.contains "cluster" ||
      ((i.mods.contains "arrive" || i.mods.contains "red") && !i.mods.contains "sync"))

/-- Which form a `barrier.cluster` is. The spelling is that of the syntax: `.cluster`,
`.arrive` or `.wait`, the synchronization, `.aligned`; `ptxas` also takes `.aligned`
before the synchronization (STRICTER). It has no operands. -/
def parseCluster (i : LInstr) : Except DecodeError More :=
  let al := i.mods.contains "aligned"
  let tail := if al then ["aligned"] else []
  let form (wait sync named : Bool) : Except DecodeError More :=
    if !i.operands.isEmpty then invalid "barrier.cluster: no operands are expected"
    else if i.guarded && al then unsupported "barrier.cluster: an aligned barrier under a guard"
    else
      .ok (.cluster wait al sync
        (clusterFeature :: (if named then [clusterSemFeature] else [])))
  if i.opcode != "barrier" then invalid "bar: .cluster is written with barrier"
  else if i.mods == ["cluster", "arrive"] ++ tail then form false true false
  else if i.mods == ["cluster", "arrive", "release"] ++ tail then form false true true
  else if i.mods == ["cluster", "arrive", "relaxed"] ++ tail then form false false true
  else if i.mods == ["cluster", "wait"] ++ tail then form true true false
  else if i.mods == ["cluster", "wait", "acquire"] ++ tail then form true true true
  else invalid "barrier.cluster: .arrive with .release or .relaxed, or .wait with .acquire, and \
    .aligned, in this order"

/-- A barrier or a thread count: a register of 32 bits or a constant; a constant is
checked where it is written, as `ptxas` does. -/
def number (x : LAtom) (p : Nat → Bool) : Bool :=
  isValue x && Sem.canRead .u32 x &&
    match x with
    | .imm c => (c.toBits? .u32).any fun v => p v.toNat
    | _      => true

/-- Which form a `bar.arrive` or a `bar.red` is, if it is one that is defined. -/
def parseMore (cfg : Config) (i : LInstr) : Except DecodeError More :=
  let cta := i.mods.contains "cta"
  let al := i.mods.contains "aligned"
  let aligned := i.opcode == "bar" || al || cfg.arch.num < 70
  let needs := (if i.opcode == "barrier" then [barrierFeature] else []) ++
    (if cta then [ctaFeature] else []) ++ [countFeature]
  if i.mods.contains "cluster" then parseCluster i
  else if i.opcode == "bar" && al then invalid "bar: .aligned is written with barrier"
  else if i.mods.contains "warp" then
    invalid "bar: a modifier the instruction does not have"
  else if i.mods.contains "arrive" then
    if i.mods != (if cta then ["cta"] else []) ++ ["arrive"] ++ (if al then ["aligned"] else [])
    then invalid "bar.arrive: the modifiers are .cta, .arrive and .aligned, in this order"
    else
      match i.operands.mapM atom? with
      | some [a, b] =>
        if !(number a (· < 16)) then
          invalid "bar.arrive: the barrier is a register of 32 bits or a constant from 0 to 15"
        else if !(number b fun n => n != 0 && n % warpSize == 0) then
          invalid "bar.arrive: the thread count is a register of 32 bits or a constant that is \
            not 0 and a multiple of the warp size"
        else if i.guarded && aligned then unsupported "bar.arrive: an aligned barrier under a guard"
        else .ok (.arrive a b aligned needs)
      | _ => invalid "bar.arrive: a barrier and a thread count are expected"
  else
    let form (op : RedOp) (d a : LAtom) (b : Option LAtom) (c : LAtom) : Except DecodeError More :=
      let t : DataType := if op == .popc then .u32 else .pred
      -- "Integer constants may be used as predicates" (4.5.3).
      let source : Bool :=
        match c with
        | .reg r none => r.type == ⟨.pred, 1⟩
        | .notReg _   => true
        | .imm k      => k.int?.isSome
        | _           => false
      if !(number a (· < 16)) then
        invalid "bar.red: the barrier is a register of 32 bits or a constant from 0 to 15"
      else if !(b.all (number · (· % warpSize == 0))) then
        invalid "bar.red: the thread count is a register of 32 bits or a constant that is a \
          multiple of the warp size"
      else if !source then
        invalid "bar.red: the last operand is a predicate, its complement, or an integer constant"
      else if !(isRegister d && Sem.canWrite t d) then
        invalid "bar.red: the destination is a register of 32 bits for .popc, and a predicate \
          register for .and and .or"
      else
        match d with
        | .reg r none =>
          if i.guarded && aligned then unsupported "bar.red: an aligned barrier under a guard"
          else .ok (.red op r a b c aligned needs)
        | _ => unsupported "bar.red: a component of a vector register as destination"
    let ops : Option (RedOp × String) :=
      if i.mods.contains "popc" then some (.popc, "popc")
      else if i.mods.contains "and" then some (.and, "and")
      else if i.mods.contains "or" then some (.or, "or")
      else none
    match ops with
    | none => invalid "bar.red: a reduction is expected, .popc, .and or .or"
    | some (op, name) =>
      if i.mods != (if cta then ["cta"] else []) ++ ["red", name] ++
          (if al then ["aligned"] else []) ++ [if op == .popc then "u32" else "pred"] then
        invalid "bar.red: the modifiers are .cta, .red, the reduction, .aligned and the type, \
          in this order; the type is .u32 for .popc and .pred for .and and .or"
      else
        match i.operands.mapM atom? with
        | some [d, a, c]    => form op d a none c
        | some [d, a, b, c] => form op d a (some b) c
        | _ => invalid "bar.red: a destination, a barrier, a thread count if wanted, and a \
            predicate are expected"

/-- The operands of the form can be read and written. -/
def More.typed : More → Bool
  | .arrive a b _ _ => Sem.canRead .u32 a && Sem.canRead .u32 b
  | .red op dst a b c _ _ =>
    Sem.canWrite (if op == .popc then DataType.u32 else .pred) (.reg dst) && Sem.canRead .u32 a &&
      b.all (Sem.canRead .u32) && Sem.canRead .pred c
  | .cluster .. => true

def decodeMore (cfg : Config) (i : LInstr) : Except DecodeError More :=
  (parseMore cfg i).bind (checked More.typed)

def featuresMore : More → List Feature
  | .arrive _ _ _ needs | .red _ _ _ _ _ _ needs => feature :: needs
  | .cluster _ _ _ needs => needs

/-- A thread waits at each: at `bar.red` for the barrier to complete, at `bar.arrive` for
the threads of its own warp, at `barrier.cluster.arrive` for those too, and at
`barrier.cluster.wait` for them and for the barrier of the cluster. -/
def More.waits : More → Bool
  | .arrive ..  => true
  | .red ..     => true
  | .cluster .. => true

/-- The two that record an arrival at a barrier of the CTA: `bar.arrive` and `bar.red`.
`barrier.cluster` records what the thread has done at the barrier of its cluster. -/
def More.arrives : More → Bool
  | .arrive ..  => true
  | .red ..     => true
  | .cluster .. => false

/-- What the two do. `bar.arrive`: the thread signals its arrival as one that does not
wait for the other warps, and stays at the instruction until the threads of its own warp
have arrived (`Step.meets?`). `bar.red`: it reads its predicate, signals its arrival with
it, and stays at the instruction until the barrier completes; the result is written then,
by the kernel. `barrier.cluster`: the thread comes to the instruction (`Eff.cluster`) and
stays there until the kernel lets it go on (`Step.clusterGoes`). -/
def execMore : More → Prog Eff Control
  | .arrive a b aligned _ =>
    (Sem.read .u32 a).bind fun x =>
      (Sem.read .u32 b).bind fun n =>
        (Sem.arrive x.toNat (some n.toNat) aligned false).bind fun _ =>
          Prog.pure (Control.phase 1)
  | .red op dst a b c aligned _ =>
    (Sem.read .u32 a).bind fun x =>
      (match b with
        | none   => Prog.pure none
        | some b => (Sem.read .u32 b).bind fun n => Prog.pure (some n.toNat)).bind fun count =>
        (Sem.read .pred c).bind fun v =>
          (Sem.bring x.toNat count aligned { op, value := v != 0, dst }).bind fun _ =>
            Prog.pure (Control.phase 1)
  | .cluster wait aligned sync _ =>
    (Sem.cluster wait aligned sync).bind fun _ => Prog.pure (Control.phase 1)

/-- What the decoder accepts is well typed. -/
theorem typed_of_decodeMore {cfg : Config} {i : LInstr} {f : More}
    (h : decodeMore cfg i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end Bar

end Instructions

end PTX
