module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels

/-!
# The exchange kernel, run in the model

`Exchange.exchanges` (`Kernels/Exchange/Proof.lean`) is about every launch of the kernel of
one CTA that is a row of threads, and every schedule. These examples run launches that can
be evaluated, under a few schedules: the buffer ends as the theorem says, a thread that
waits at the barrier has no step while another has not come to it, and the same kernel
without the barrier gives another result under one of the schedules. At the end the
theorem is applied to one of the launches.

The kernel as printed from this module runs on an RTX 5090 in `scripts/probes/bar.py`
(`neighbours`).
-/

@[expose] public section

namespace PTX.Tests.Kernels.Exchange

open PTX.Kernels.Exchange PTX.Kernels.Exchange.Example
open PTX.Instructions (semantics)

/-- The records of three threads, the word behind them, and one more word that must stay
as it is. -/
def g : Mem :=
  (memory 0x200000 (List.replicate 6 0xaaaaaaaa ++ [0xbbbbbbbb, 0xcccccccc])).get
    (by decide +kernel)
def buf : BitVec 64 := 0x200000

/-- Each thread of a list takes `k` steps, one thread after the other. -/
def each (k : Nat) (l : List Nat) : List ThreadId := l.flatMap fun t => List.replicate k ⟨0, t⟩

/-- A schedule `k` times over: the threads in turns. -/
def turns (k : Nat) (l : List Nat) : List ThreadId :=
  (List.replicate k (l.map fun t => (⟨0, t⟩ : ThreadId))).flatten

/-- Why the run stopped, if it did. -/
def stop (r : Option (Except Stop Exec)) : Option Stop :=
  r.bind fun x => match x with | .error e => some e | .ok _ => none

/-- What the buffer of three threads holds when each has read what its neighbour wrote:
the records `(0, 8)`, `(8, 16)` and `(16, 0xbbbbbbbb)`, and the two words behind them. -/
def expected : List (Option (BitVec 32)) :=
  [some 0, some 8, some 8, some 16, some 16, some 0xbbbbbbbb, some 0xbbbbbbbb, some 0xcccccccc]

/-! ## The kernel -/

-- Eleven instructions.
example : linked.funcs.map (fun f => (f.name, f.body.map (·.length)))
    = [("exchange", some 11)] := by decide +kernel

-- What the threads give and get.
example : ((List.range 3).map gives, (List.range 3).map (gets 3 0xbbbbbbbb))
    = ([0, 8, 16], [8, 16, 0xbbbbbbbb]) := by decide +kernel

/-! ## Launches

Three threads. A thread takes eight steps to the barrier (the eighth is its arrival), one
step completes the barrier for all, and each then takes three steps to its end. -/

-- one thread after the other to the barrier, the step that completes it, and one after
-- the other to the end
example : outcome 3 (each 8 [0, 1, 2] ++ each 1 [1] ++ each 3 [0, 1, 2]) g buf 8
    = some (true, expected) := by decide +kernel
-- in turns, the last thread first; the step that completes the barrier is named by thread
-- 2, and the threads go to the end in turns
example : outcome 3 (turns 8 [2, 1, 0] ++ each 1 [2] ++ turns 3 [0, 2, 1]) g buf 8
    = some (true, expected) := by decide +kernel
-- thread 0 is at the barrier before the others have begun; thread 2 has returned before
-- thread 1 goes on
example : outcome 3 (each 8 [0] ++ turns 8 [1, 2] ++ each 1 [0] ++ each 3 [2, 0, 1]) g buf 8
    = some (true, expected) := by decide +kernel
-- on the way: when all wait, every first word is written and no second word
example : outcome 3 (each 8 [0, 1, 2]) g buf 8
    = some (false, [some 0, some 0xaaaaaaaa, some 8, some 0xaaaaaaaa, some 16, some 0xaaaaaaaa,
        some 0xbbbbbbbb, some 0xcccccccc]) := by decide +kernel
-- one thread: it reads the word behind its record
example : outcome 1 (each 8 [0] ++ each 1 [0] ++ each 3 [0]) g buf 3
    = some (true, [some 0, some 0xaaaaaaaa, some 0xaaaaaaaa]) := by decide +kernel

/-! ## The barrier -/

-- A thread that waits has no step while another has not come to the barrier: a schedule
-- that names it has no meaning.
example : stop (run 3 (each 8 [0, 1] ++ each 1 [0]) g buf)
    = some (.failed (.unsupported "a thread that waits at a barrier that is not complete")) := by
  decide +kernel

/-- The kernel without the barrier. -/
def unsynchronized : Module :=
  { module with items := module.items.map fun it => match it with
      | .func f => .func { f with body := f.body.map fun b => b.filter fun st =>
          match st with
          | .instr i => i.opcode != "bar"
          | _        => true }
      | it => it }

/-- The buffer after a schedule of the kernel without the barrier. -/
def unsyncWords (ids : List ThreadId) : Option (List (Option (BitVec 32))) :=
  (link PTX.Instructions.decoder unsynchronized).toOption.bind fun m =>
    (Machine.init m (launch 3) (start 3 g buf)).bind fun M =>
      (Run.exec semantics m ids ⟨M, []⟩).toOption.map fun s =>
        (List.range 8).map fun i => (s.machine.global.load (word buf i) 4).toOption

-- Without the barrier, with thread 0 run to its end before the others begin: thread 0
-- reads the first word of thread 1 before thread 1 has written it.
example : unsyncWords (each 10 [0, 1, 2])
    = some [some 0, some 0xaaaaaaaa, some 8, some 0xaaaaaaaa, some 16, some 0xbbbbbbbb,
        some 0xbbbbbbbb, some 0xcccccccc] := by decide +kernel

/-! ## The trace

What a run did, as events (`PTXLean/Core/Trace/Basic.lean`), and the three properties a
theorem about a kernel with a barrier is to establish of it (`docs/design.md`, 9.1). The
theorem `exchanges` does not speak of the trace; here the properties are checked for the
schedules above. -/

/-- The trace of a schedule of `k` threads. -/
def trace (k : Nat) (ids : List ThreadId) : Option (List Trace.Event) :=
  (machine? k g buf).map fun M => Trace.ofRun semantics linked ids ⟨M, []⟩

/-- Whether a trace of three threads is synchronized, has no data race, and is uniform. -/
def shows (tr : Option (List Trace.Event)) : Option (Bool × Bool × Bool) :=
  tr.map fun t =>
    (Trace.synchronized t, Trace.raceFree t, Trace.uniform [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩] t)

-- One thread: where it is at each step, the load of the parameter, the store of its first
-- word, the barrier that completes for it alone, the load of the word behind its record,
-- the store of its second word, and its exit.
example : trace 1 (each 8 [0] ++ each 1 [0] ++ each 3 [0])
    = some [.at ⟨0, 0⟩ 0 0, .op ⟨⟨0, 0⟩, false, .param, 0, 8, none, none, none, .generic, 0, false⟩, .at ⟨0, 0⟩ 0 1,
        .at ⟨0, 0⟩ 0 2, .at ⟨0, 0⟩ 0 3, .at ⟨0, 0⟩ 0 4, .at ⟨0, 0⟩ 0 5, .at ⟨0, 0⟩ 0 6,
        .op ⟨⟨0, 0⟩, true, .global, 0x200000, 4, none, none, none, .generic, 0, false⟩, .at ⟨0, 0⟩ 0 7,
        .arrive ⟨0, 0⟩ 0 true, .barrier 0 0 [⟨0, 0⟩] true [⟨0, 0⟩], .at ⟨0, 0⟩ 0 8,
        .op ⟨⟨0, 0⟩, false, .global, 0x200008, 4, none, none, none, .generic, 0, false⟩, .at ⟨0, 0⟩ 0 9,
        .op ⟨⟨0, 0⟩, true, .global, 0x200004, 4, none, none, none, .generic, 0, false⟩, .at ⟨0, 0⟩ 0 10, .exit ⟨0, 0⟩] := by
  decide +kernel
-- Three threads, under the schedules above and one that stops on the way: synchronized,
-- without a data race, and uniform.
example : [each 8 [0, 1, 2] ++ each 1 [1] ++ each 3 [0, 1, 2],
      each 8 [0] ++ turns 8 [1, 2] ++ each 1 [0] ++ each 3 [2, 0, 1],
      each 8 [0] ++ each 5 [1, 2]].map (fun ids => shows (trace 3 ids))
    = [some (true, true, true), some (true, true, true), some (true, true, true)] := by
  decide +kernel

/-- The trace of a schedule of the kernel without the barrier. -/
def unsyncTrace (ids : List ThreadId) : Option (List Trace.Event) :=
  (link PTX.Instructions.decoder unsynchronized).toOption.bind fun m =>
    (Machine.init m (launch 3) (start 3 g buf)).map fun M =>
      Trace.ofRun semantics m ids ⟨M, []⟩

-- Without the barrier the trace is not synchronized: the load of a thread and the store
-- of its neighbour to the same word are not ordered. That is so under the schedule that
-- gives the wrong result, and under one that happens to give the right one: the property
-- is about what orders the operations, not about the order a schedule put them in.
example : ((shows (unsyncTrace (each 10 [0, 1, 2]))).map (·.1),
    (shows (unsyncTrace (each 10 [2, 1, 0]))).map (·.1),
    unsyncWords (each 10 [2, 1, 0]))
    = (some false, some false, some expected) := by decide +kernel

/-! ## Without what the theorem asks for -/

-- a buffer that is too short: the store of the last thread is outside the allocation
example : stop (run 5 (each 7 [4]) g buf)
    = some (.failed (.undefined (.fault .global (.unmapped 0x200020 4)))) := by decide +kernel

/-! ## The theorem, applied -/

def M : Machine := (machine? 3 g buf).get (by decide +kernel)

theorem hinit : Machine.init linked (launch 3) (start 3 g buf) = some M :=
  (Option.some_get _).symm

theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok v => simp only [Except.toOption, Option.some.injEq] at h; rw [h]

theorem ok_of_isSome {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok v => exact ⟨v, rfl⟩

/-- Every behaviour of this launch is without a failure; when all three threads have
returned, each record holds what its thread gave and what it got; and every behaviour can
be continued to the end. -/
example : ∀ ids out, Run.Behaves semantics linked ids ⟨M, []⟩ out → ∃ s', out = .ok s' ∧
      (s'.machine.done = true → ∀ t, t < 3 →
        s'.machine.global.load (word buf (2 * t)) 4 = .ok (gives t) ∧
        s'.machine.global.load (word buf (2 * t + 1)) 4 = .ok (gets 3 0xbbbbbbbb t)) ∧
      ∃ ids' s'', Run.Behaves semantics linked ids' s' (.ok s'') ∧ s''.machine.done = true :=
  exchanges [] hinit rfl rfl rfl (by decide) (by decide +kernel)
    (fun i hi => by
      obtain ⟨g', hg'⟩ := ok_of_isSome (x := g.store (word buf i) 4 0)
        (by
          have : ∀ j, j < 6 → (g.store (word buf j) 4 0).toOption.isSome = true := by
            decide +kernel
          exact this i hi)
      exact ⟨0, g', hg'⟩)
    (ok_of_toOption (by decide +kernel : (g.load (word buf (2 * 3)) 4).toOption = some 0xbbbbbbbb))

/-! ## In the form of `Trust`

`Exchange.runs` is the theorem in the form a theorem about a kernel is to have
(`PTXLean/Core/Trust/Basic.lean`), for the half that is about the runs. Applied to the
launch above. The other half, what the traces show, is not proved; the traces of the
schedules above are evaluated. -/

/-- The launch is one the form is about: `Machine.init` accepts it, and every variable
the code names has storage. -/
theorem hbegins : Trust.Begins linked (launch 3) (start 3 g buf) M :=
  ⟨hinit, by decide +kernel⟩

/-- It satisfies what the contract asks. -/
theorem hgiven : Given (launch 3) (start 3 g buf) :=
  ⟨3, buf, rfl, rfl, rfl, by decide, by decide +kernel,
    (fun i hi => by
      obtain ⟨g', hg'⟩ := ok_of_isSome (x := g.store (word buf i) 4 0)
        (by
          have : ∀ j, j < 6 → (g.store (word buf j) 4 0).toOption.isSome = true := by
            decide +kernel
          exact this i hi)
      exact ⟨0, g', hg'⟩),
    0xbbbbbbbb,
    ok_of_toOption (by decide +kernel : (g.load (word buf (2 * 3)) 4).toOption = some 0xbbbbbbbb)⟩

-- No run of the launch fails, under any schedule and any oracle, and the launch can end.
example (oracle : List Nat) (f : Failure) : ¬ Run.Fails semantics linked ⟨M, oracle⟩ f :=
  runs.not_fails hbegins hgiven oracle f
example : ∃ oracle s', Run.Ends semantics linked ⟨M, oracle⟩ s' := runs.ends hbegins hgiven

end PTX.Tests.Kernels.Exchange
