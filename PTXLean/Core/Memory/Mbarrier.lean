module

public import PTXLean.Core.Memory.Basic

/-!
# The `mbarrier` object (9.7.15.16)

"`mbarrier` is a barrier created in shared memory": an "opaque object in memory", of the
type `.b64` and with an alignment of 8 bytes, which is initialized, operated on and
invalidated by instructions of its own. This file has the object and what each operation
does to it. Where the objects of a CTA are kept is the machine's (`Cta.mbars`), and which
operation an instruction performs is the instruction's.

**Status: in part.** The operations a thread performs: initialize, invalidate,
expect-tx, complete-tx, arrive-on and the test of a wait, for the layout `.layout::v0`;
and what the system performs later (`Signal`): the complete-tx for an asynchronous
operation the object tracks, and the arrive-on for the copies of a thread
(`cp.async.mbarrier.arrive`). Not here yet: the report of `.layout::v1`, and objects in
the shared memory of another CTA of the cluster.

## What the object is

It "keeps track of the following information" (9.7.15.16.3): the current phase, the
"count of pending arrivals for the current phase", the "count of expected arrivals for
the next phase", and the "count of pending asynchronous memory operations (or
transactions) tracked by the current phase", the tx-count. With `.layout::v0` the primary
and the conditional phase "advance in unison", so there is one phase here.

**The object is not in the bytes.** The spec does not give its layout, and "performing any
non-`mbarrier` or `mbarrier.init` operations on an initialized `mbarrier` object results
in undefined behavior". So the eight bytes are no memory while the object lives (an
ordinary access to one of them has no meaning: `Mbars.free`, in `Interp.within`), and the
object is a record beside the memory, found by its address.

**Phases.** "An `mbarrier` object completes the current primary phase when all of the
following conditions are met: the count of the pending arrivals has reached zero; the
tx-count has reached zero." Then "the `mbarrier` object transitions to the next primary
and conditional phases" and "the pending arrival count is reinitialized to the expected
arrival count" (9.7.15.16.8). This is `settle`, applied after every operation that changes
a count. The tx-count is a number with a sign, from `-(2^20 - 1)` to `2^20 - 1` (Table
43): a completion may come before the expectation it answers.

**A wait before the next arrival.** "For each primary phase of the `mbarrier` object, at
least one `test_wait` or `try_wait` operation must be performed which returns `True` for
`waitComplete` before an arrive-on operation in the subsequent primary phase"
(9.7.15.16.5.1). The object remembers whether that happened (`waited`), and an arrival
without it has no meaning.

**The state an arrival returns.** `mbarrier.arrive` "returns an opaque 64-bit register
capturing the phase of the `mbarrier` object prior to the arrive-on operation", and the
"contents of the state operand are implementation specific". So the bits are not chosen
here: the oracle gives them, and the object remembers which bits it handed out for which
phase and which pending count (`Token`). Two things are asked of the bits, because the
device could not do what the spec says without them (`admits`):

* a wait tells the current phase from the one before by the state alone, so the states of
  two phases of an object next to each other are different;
* `mbarrier.pending_count` has the pending count from the state alone, with no address,
  for a state "of a prior `mbarrier.arrive.noComplete` or `mbarrier.arrive_drop.noComplete`
  instruction". So two such states with the same bits have the same pending count, at
  whatever object of the launch, also one that was invalidated since (`Mbars.retired`).

Nothing else is asked: the states of two arrivals in one phase may be the same or not,
those of phases further apart too, and a state of an arrival without `.noComplete` need
not say anything of a count (a device may give a tag of the phase and no more). A wait is
"valid only for the current incomplete phase" and "the immediately preceding phase": a
state of an older phase, or bits that are no state of the object, name no phase
(`names`).

**A statement is for every oracle.** Where the oracle gives the same bits twice, a state
of an older phase or of another object is taken for the state with those bits that the
wait can be about, as on a device that gives them. The spec gives such a wait no
meaning. A theorem that holds for every oracle holds for the one that never repeats
bits, under which the wait fails here; so it is not about a program that depends on the
repetition. Except one that looks first: a program can compare the bits of two states and
execute the wait on the older only if they are the same, and then no oracle makes it
fail. The spec gives that wait no meaning; a device cannot tell the two states apart, and
neither does the model, which knows a state by its bits. (Noted in a review, with the
like for `stackrestore`, which knows a saved stack pointer by its value.)

## Operations in flight

"Upon completion of each of the asynchronous operations, the complete-tx operation will be
performed on the `mbarrier` object and thus progress the `mbarrier` toward the completion
of the current phase" (9.7.15.16.6). When that is, the spec does not say, and a program
sees it: a wait answers no while the operation is in flight. So an operation the object
tracks leaves a signal with the object (`Signal`, `attach`), and the signal is delivered
later (`land`).

**Later is before the next operation on the object.** Nothing but an operation on the
object sees its state. So a delivery at any time between two operations is the same as
one directly before the second, and the kernel delivers only there: before each operation
on the object the oracle says which of the pending signals have been delivered, in which
order (`Interp.deliver`). `anytime_eq` is that statement about the object: whatever the
system delivers when, the operations get the answers they get with the same deliveries
moved up to the operation that follows them. What it leaves out is deliveries after the
last operation, which no operation sees: one of them can have no meaning (a count out of
range), and the model does not find that. A statement about a kernel that tracks
operations should therefore end with no signal pending (`Mbars.quiet`).

An object with a signal pending cannot be invalidated: the completion would be performed
on something that is no object.

## Restrictions of the model

* With the parity of a phase, a wait in phase 0 for the other parity names no phase:
  there is none before the first.
-/

@[expose] public section

namespace PTX

/-- A state an arrival returned: the bits, and the phase and the pending count of the
object before the arrival, and whether the arrival was one with `.noComplete`. -/
structure Mbar.Token where
  bits       : BitVec 64
  phase      : Nat
  pending    : Nat
  noComplete : Bool
deriving DecidableEq, Repr

/-- **A signal to an object that is pending**: something the system will perform on it
later.

* An operation in flight that the object tracks, the operation number `op` of thread
  `thread` of CTA `cta`, will perform a complete-tx of `bytes` on it when it completes
  (`cp.async.bulk`).
* With `arrive`: the system will perform an arrive-on when the copies `also` of that
  thread are complete (`cp.async.mbarrier.arrive`: "causes an arrive-on operation to be
  triggered by the system on the `mbarrier` object upon the completion of all prior
  `cp.async` operations initiated by the executing thread"). `op` and `bytes` say
  nothing then. -/
structure Mbar.Signal where
  cta    : Nat
  thread : Nat
  op     : Nat
  bytes  : Nat
  arrive : Bool := false
  also   : List Nat := []
deriving DecidableEq, Repr

/-- An `mbarrier` object. -/
structure Mbar where
  /-- Which object this is, among those the CTA ever had: a number an initialization
  gives. An object at the address of an earlier one that was invalidated is another. -/
  life     : Nat
  phase    : Nat := 0
  pending  : Nat
  expected : Nat
  tx       : Int := 0
  /-- A wait has answered yes for the phase before this one; in phase 0 there is none
  before. -/
  waited   : Bool := true
  /-- The states its arrivals returned, the last first. -/
  tokens   : List Mbar.Token := []
  /-- The signals that are pending, in the order in which they were attached. -/
  signals  : List Mbar.Signal := []
deriving DecidableEq, Repr

namespace Mbar

/-- The size of the object in memory, in bytes: its type is `.b64`. -/
def size : Nat := 8

/-- The largest count of the layout `.layout::v0` (Table 43). -/
def limit : Nat := 2 ^ 20 - 1

/-- Why an operation on an object has no result. -/
inductive Refused where
  /-- The spec gives it no meaning. -/
  | undefined (what : String)
  /-- The model has no semantics for it. -/
  | unsupported (what : String)
deriving DecidableEq, Repr

/-- The current phase is complete: no arrival and no transaction is pending. -/
def complete (o : Mbar) : Bool := o.pending == 0 && o.tx == 0

/-- **The transition to the next phase**, if the current one is complete. -/
def settle (o : Mbar) : Mbar :=
  if o.complete then { o with phase := o.phase + 1, pending := o.expected, waited := false }
  else o

/-- `mbarrier.init`: "the primary and conditional phases are initialized to zero", "the
expected arrival and pending arrival counts are initialized to `count`", and "the initial
transaction count `tx-count` is initialized to zero". -/
def init (life count : Nat) : Except Refused Mbar :=
  if count == 0 || limit < count then
    .error (.undefined "mbarrier.init: a count that is not from 1 to 2^20 - 1")
  else .ok { life, pending := count, expected := count }

/-- The expect-tx operation: it "increases the `tx-count` of an `mbarrier` object by the
value specified by `expectCount`". -/
def expect (o : Mbar) (n : Nat) : Except Refused Mbar :=
  if limit < (o.tx + n).natAbs then
    .error (.undefined "mbarrier: a transaction count beyond 2^20 - 1")
  else .ok ({ o with tx := o.tx + n }).settle

/-- The complete-tx operation: "`tx-count` is decremented by `completeCount`", and "if the
current phase has been completed then the `mbarrier` transitions to the next phase". -/
def completeTx (o : Mbar) (n : Nat) : Except Refused Mbar :=
  if limit < (o.tx - n).natAbs then
    .error (.undefined "mbarrier: a transaction count beyond 2^20 - 1")
  else .ok ({ o with tx := o.tx - n }).settle

/-- **The arrive-on operation** with the argument `count`: "the pending arrival count is
decremented by `count`", and the object goes on to the next phase if that completes the
current one. With `drop`, as `mbarrier.arrive_drop` has it, the expected arrival count is
decremented by `count` first, "for all the subsequent phases". An arrival with
`.noComplete` "must not cause the `mbarrier` to complete its current phase, otherwise the
behavior is undefined". -/
def arrive (o : Mbar) (count : Nat) (drop noComplete : Bool) : Except Refused Mbar :=
  if !o.waited then
    .error (.undefined
      "mbarrier: an arrival in a phase before a wait has answered yes for the phase before")
  else if count == 0 || limit < count then
    .error (.undefined "mbarrier: an arrival count that is not from 1 to 2^20 - 1")
  else if o.pending < count then
    .error (.undefined "mbarrier: more arrivals than are pending")
  else if drop && o.expected < count then
    .error (.undefined "mbarrier.arrive_drop: more than the expected arrivals")
  else if drop && o.expected == count then
    -- "If the decrement causes the expected arrivals count to be zero, the behavior is
    -- undefined" (9.7.15.16.17).
    .error (.undefined "mbarrier.arrive_drop that leaves no expected arrival")
  else
    let o' := { o with expected := if drop then o.expected - count else o.expected,
                       pending := o.pending - count }
    if noComplete && o'.complete then
      .error (.undefined "mbarrier: an arrival with .noComplete that completes the phase")
    else .ok o'.settle

/-- An operation in flight that the object tracks from now on. -/
def attach (o : Mbar) (sig : Signal) : Mbar := { o with signals := o.signals ++ [sig] }

/-- **The object will get an arrival from the system** (`cp.async.mbarrier.arrive`).
Without `.noinc` "the pending count of the `mbarrier` object is incremented by 1 prior to
the asynchronous arrive-on operation", which "results in a zero-net change for the
pending count"; it "should not exceed the limit [...]. Otherwise, the behavior is
undefined." With `.noinc` the arrival "must be accounted for in the initialization of
the `mbarrier` object". -/
def awaitArrival (o : Mbar) (noinc : Bool) : Except Refused Mbar :=
  if noinc then .ok o
  else if limit < o.pending + 1 then
    .error (.undefined "cp.async.mbarrier.arrive: a pending count beyond 2^20 - 1")
  else .ok { o with pending := o.pending + 1 }

/-- **The pending signal at place `i` is delivered**: it is pending no more, and what it
stands for is performed, a complete-tx or an arrive-on with the count 1. With the object,
the signal. -/
def land (o : Mbar) (i : Nat) : Except Refused (Mbar × Signal) :=
  match o.signals[i]? with
  | none     => .error (.unsupported "mbarrier: a signal that is not pending")
  | some sig =>
    (if sig.arrive then ({ o with signals := o.signals.eraseIdx i }).arrive 1 false false
     else ({ o with signals := o.signals.eraseIdx i }).completeTx sig.bytes).map (·, sig)

/-- The pending signals at these places delivered, one after the other; a place is among
those that are pending when its turn comes. -/
def landAll : List Nat → Mbar → Except Refused Mbar
  | [], o      => .ok o
  | i :: is, o => (o.land i).bind fun x => landAll is x.1

/-- What an operation on an object is told about the object, for the record of a run:
which object it is, the phase it is in when the operation is performed, and the signals
that were delivered before it, each with the phase it landed in. -/
structure Seen where
  life      : Nat
  phase     : Nat
  delivered : List (Signal × Nat) := []
deriving DecidableEq, Repr

/-- The state an arrival at the object returns, with the bits `bits`: it captures the
object before the arrival. -/
def token (o : Mbar) (bits : BitVec 64) (noComplete : Bool) : Token :=
  ⟨bits, o.phase, o.pending, noComplete⟩

/-- **Bits the device can have given** for a state of the object, beside the states
`others` of all the objects of the launch: no state of the object of a phase next to it
has the same bits; and if it is of an arrival with `.noComplete`, every such state with
the same bits has the same pending count. -/
def admits (o : Mbar) (others : List Token) (t : Token) : Bool :=
  (o.tokens.all fun u => u.bits != t.bits || (u.phase + 1 != t.phase && t.phase + 1 != u.phase)) &&
    (!t.noComplete ||
      others.all fun u => !u.noComplete || u.bits != t.bits || u.pending == t.pending)

/-- How a wait says which phase it is about: by the state an arrival returned, or by the
parity of the phase. -/
inductive Probe where
  | state (bits : BitVec 64)
  | parity (p : Nat)
deriving DecidableEq, Repr

/-- **The phase a wait names**, and with it the answer: the current phase, which is not
complete (`false`), or the one before, which is (`true`); or neither. -/
def names (o : Mbar) : Probe → Option Bool
  | .state b =>
    if o.tokens.any fun t => t.bits == b && t.phase == o.phase then some false
    else if o.tokens.any fun t => t.bits == b && t.phase + 1 == o.phase then some true
    else none
  | .parity p =>
    if p % 2 == o.phase % 2 then some false
    else if o.phase == 0 then none
    else some true

end Mbar

/-- **The `mbarrier` objects of a CTA**, each with the offset of its eight bytes in the
shared memory of the CTA. -/
structure Mbars where
  /-- How many objects were ever initialized: the number of the next (`Mbar.life`). -/
  next : Nat := 0
  objs : List (Nat × Mbar) := []
  /-- The states that arrivals with `.noComplete` returned at objects that were
  invalidated since: `mbarrier.pending_count` is still about them. -/
  retired : List Mbar.Token := []
deriving DecidableEq, Repr

namespace Mbars

/-- The object at an offset. -/
def find? (m : Mbars) (off : Nat) : Option Mbar := m.objs.lookup off

/-- The object at an offset replaced. -/
def set (m : Mbars) (off : Nat) (o : Mbar) : Mbars :=
  { m with objs := m.objs.map fun x => if x.1 == off then (off, o) else x }

/-- A new object at an offset, as the next of the CTA. -/
def add (m : Mbars) (off : Nat) (o : Mbar) : Mbars :=
  { m with next := m.next + 1, objs := (off, o) :: m.objs }

/-- The object at an offset removed. The states of its arrivals with `.noComplete` are
kept. -/
def remove (m : Mbars) (off : Nat) : Mbars :=
  { m with objs := m.objs.filter (·.1 != off),
           retired := ((m.objs.filter (·.1 == off)).flatMap fun x =>
             x.2.tokens.filter (·.noComplete)) ++ m.retired }

/-- **No object has one of the `n` bytes at `off`.** -/
def free (m : Mbars) (off n : Nat) : Bool :=
  m.objs.all fun x => decide (off + n ≤ x.1) || decide (x.1 + Mbar.size ≤ off)

/-- The states the arrivals at the objects returned, with those that are kept of objects
that were invalidated. -/
def tokens (m : Mbars) : List Mbar.Token := m.objs.flatMap (·.2.tokens) ++ m.retired

/-- `mbarrier.pending_count`: the pending count a state has among these, if it is "the
result of a prior `mbarrier.arrive.noComplete` or `mbarrier.arrive_drop.noComplete`
instruction". -/
def pendingOf? (ts : List Mbar.Token) (bits : BitVec 64) : Option Nat :=
  (ts.find? fun t => t.bits == bits && t.noComplete).map (·.pending)

/-- **No signal is pending** at an object of the CTA: every operation in flight that an
object tracked has completed, as far as the objects know. -/
def quiet (m : Mbars) : Bool := m.objs.all (·.2.signals.isEmpty)

@[simp] theorem free_empty (off n : Nat) : ({} : Mbars).free off n = true := rfl

end Mbars

/-! ## Deliveries at any time, and deliveries before an operation -/

namespace Mbar

/-- One thing that happens to an object: the system delivers the pending signal at a
place, or an operation is performed, which gives the object afterwards and an answer. -/
inductive Happening (α : Type) where
  | deliver (i : Nat)
  | act (f : Mbar → Except Refused (Mbar × α))

/-- **Deliveries at any time**: the things happen one after the other. The object at the
end and the answers of the operations, or why something had no meaning. -/
def anytime {α : Type} : List (Happening α) → Mbar → Except Refused (Mbar × List α)
  | [], o              => .ok (o, [])
  | .deliver i :: r, o => (o.land i).bind fun x => anytime r x.1
  | .act f :: r, o     =>
    (f o).bind fun x => (anytime r x.1).map fun y => (y.1, x.2 :: y.2)

/-- **Deliveries before an operation**, as the kernel has them: each operation comes with
the places of the signals that are delivered directly before it. -/
def atOps {α : Type} :
    List (List Nat × (Mbar → Except Refused (Mbar × α))) → Mbar → Except Refused (Mbar × List α)
  | [], o           => .ok (o, [])
  | (is, f) :: r, o =>
    (landAll is o).bind fun o1 =>
      (f o1).bind fun x => (atOps r x.1).map fun y => (y.1, x.2 :: y.2)

/-- The operations with their deliveries, as things that happen one after the other. -/
def spread {α : Type} :
    List (List Nat × (Mbar → Except Refused (Mbar × α))) → List (Happening α)
  | []           => []
  | (is, f) :: r => is.map .deliver ++ .act f :: spread r

theorem anytime_delivers {α : Type} (is : List Nat) (r : List (Happening α)) (o : Mbar) :
    anytime (is.map .deliver ++ r) o = (landAll is o).bind fun o1 => anytime r o1 := by
  induction is generalizing o with
  | nil => rfl
  | cons i is ih =>
    show ((o.land i).bind fun x => anytime (is.map .deliver ++ r) x.1) = _
    cases h : o.land i with
    | error e => simp [landAll, h, Except.bind]
    | ok x => simp only [landAll, h, Except.bind]; exact ih x.1

/-- Deliveries before the operations are deliveries at those times. -/
theorem anytime_spread {α : Type}
    (l : List (List Nat × (Mbar → Except Refused (Mbar × α)))) (o : Mbar) :
    anytime (spread l) o = atOps l o := by
  induction l generalizing o with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨is, f⟩ := x
    show anytime (is.map .deliver ++ .act f :: spread r) o = _
    rw [anytime_delivers]
    show ((landAll is o).bind fun o1 => (f o1).bind fun x =>
      (anytime (spread r) x.1).map fun y => (y.1, x.2 :: y.2)) = _
    simp only [ih]
    rfl

/-- Things that happen one after the other are operations with the deliveries directly
before them, and deliveries after the last operation. -/
theorem exists_spread {α : Type} (hs : List (Happening α)) :
    ∃ (l : List (List Nat × (Mbar → Except Refused (Mbar × α)))) (tail : List Nat),
      hs = spread l ++ tail.map .deliver := by
  induction hs with
  | nil => exact ⟨[], [], rfl⟩
  | cons h r ih =>
    obtain ⟨l, tail, e⟩ := ih
    cases h with
    | act f => exact ⟨([], f) :: l, tail, by rw [e]; rfl⟩
    | deliver i =>
      cases l with
      | nil => exact ⟨[], i :: tail, by rw [e]; rfl⟩
      | cons x l =>
        obtain ⟨is, f⟩ := x
        exact ⟨(i :: is, f) :: l, tail, by rw [e]; rfl⟩

theorem anytime_append {α : Type} (a b : List (Happening α)) (o : Mbar) :
    anytime (a ++ b) o =
      (anytime a o).bind fun x => (anytime b x.1).map fun y => (y.1, x.2 ++ y.2) := by
  induction a generalizing o with
  | nil =>
    show anytime b o = (anytime b o).map fun y => (y.1, y.2)
    cases anytime b o <;> rfl
  | cons h r ih =>
    cases h with
    | deliver i =>
      show ((o.land i).bind fun x => anytime (r ++ b) x.1) = _
      cases hl : o.land i with
      | error e => simp [anytime, hl, Except.bind]
      | ok x => simp only [anytime, hl, Except.bind]; exact ih x.1
    | act f =>
      show ((f o).bind fun x => (anytime (r ++ b) x.1).map fun y => (y.1, x.2 :: y.2)) = _
      cases hf : f o with
      | error e => simp [anytime, hf, Except.bind]
      | ok x =>
        simp only [anytime, hf, Except.bind, ih]
        cases anytime r x.1 with
        | error e => rfl
        | ok y =>
          show Except.map _ (Except.map _ (anytime b y.1)) = Except.map _ (anytime b _)
          cases anytime b y.1 <;> rfl

theorem anytime_deliveries {α : Type} (tail : List Nat) (o : Mbar) :
    anytime (tail.map (.deliver : Nat → Happening α)) o = (landAll tail o).map fun o' => (o', []) := by
  have := anytime_delivers (α := α) tail [] o
  simp only [List.append_nil] at this
  rw [this]
  cases landAll tail o <;> rfl

/-- **A delivery at any time is a delivery before the next operation.** Whatever happens
to an object, deliveries of the system and operations in any order, is: the operations,
each with the deliveries that came directly before it, as the kernel has them (`atOps`);
and then the deliveries after the last operation. The operations get the same answers,
and the object is the same at the end. The deliveries after the last operation are all
that the kernel's form leaves out: no operation sees them, and they can only add that
one of them has no meaning. -/
theorem anytime_eq {α : Type} (hs : List (Happening α)) (o : Mbar) :
    ∃ (l : List (List Nat × (Mbar → Except Refused (Mbar × α)))) (tail : List Nat),
      hs = spread l ++ tail.map .deliver ∧
      anytime hs o =
        (atOps l o).bind fun x => (landAll tail x.1).map fun o' => (o', x.2) := by
  obtain ⟨l, tail, e⟩ := exists_spread hs
  refine ⟨l, tail, e, ?_⟩
  rw [e, anytime_append, anytime_spread]
  cases atOps l o with
  | error err => rfl
  | ok x =>
    show (anytime (tail.map .deliver) x.1).map (fun y => (y.1, x.2 ++ y.2)) = _
    rw [anytime_deliveries]
    show _ = (landAll tail x.1).map fun o' => (o', x.2)
    cases landAll tail x.1 with
    | error err => rfl
    | ok o' => simp [Except.map]

end Mbar

end PTX
