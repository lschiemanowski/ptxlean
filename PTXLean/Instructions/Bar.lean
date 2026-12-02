module

public import PTXLean.Instructions.Common

/-!
# `bar.sync` and `barrier.sync`: wait at a barrier of the CTA (PTX ISA 9.7.15.1)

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

## What is not here

`bar.arrive`, which signals and does not wait, and `bar.red`, which also combines a
predicate of all threads. The state is made for the first: an arrival says whether its
thread waits (`Arrival.waits`).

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
  else if i.mods.contains "cluster" then unsupported "barrier.cluster: not defined yet"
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
    | ["arrive"] => unsupported "bar.arrive: not defined yet"
    | ["red"]    => unsupported "bar.red: not defined yet"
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

end Bar

end Instructions

end PTX
