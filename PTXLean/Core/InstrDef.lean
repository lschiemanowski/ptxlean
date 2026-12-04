module

public import PTXLean.Core.Effect

/-!
# The instruction interface: definitions

The core defines no instruction. An instruction set is supplied from outside, as two
halves over one type `Form` of decoded instructions:

* the **static half**, `Decoder Form` (`Linked/Basic.lean`): how an instruction is decoded
  under a configuration, where its operands are checked against its type, and which
  features a decoded form needs;
* the **dynamic half**, `Semantics Form`: what a decoded form does when a thread executes
  it, as a program over the effects (`Effect/Basic.lean`) whose result says where control
  goes.

Both are stated over `Form`, so they cannot disagree on what was decoded. `InstrSet`
puts them together. How an instruction set is organised inside (one form per opcode, a
table, a sum of forms) is its own business.

The program of a form is a value built from the effects, so it can do nothing the effect
list does not have, and the kernel decides what each effect does (`Interp`). The guard of
an instruction is not part of the form; the kernel handles it.

**Collective forms.** Some instructions are executed by threads of a warp together:
"`shfl.sync` will cause executing thread to wait until all non-exited threads
corresponding to `membermask` have executed `shfl.sync` with the same qualifiers and same
`membermask` value" (9.7.10.6). Such a form has, in place of one program, three for each
thread that takes part (`Collective`):

* its **terms** (`meets`): which lanes it names and what has to agree for threads to meet
  (`Meet`);
* its **offer**: what it brings for the others, read from its operands;
* its **accept**: what the thread does once the group has met, given its lane, what it
  brought and what each lane brought.

The kernel does the meeting (`Step.step`): it decides who takes part, runs every offer
before any accept, and advances all of them in one step. An instruction cannot read
another thread's registers; it gets what the other threads offered.

The terms are apart from the offer because they are read first, of a thread that may turn
out not to take part: whether two threads meet must not depend on whether the data of one
of them can be read. And neither the terms nor the offer can ask the oracle: they are
read without being executed, so there would be no answer to hold them to
(`Step.peek`).

A form with a collective part is executed that way when its guard holds. A guard that
fails skips the instruction for that thread alone, as everywhere: the thread has not
executed it, and the others go on waiting for it.

Not here yet: groups other than the lanes of a warp (a warpgroup, a CTA).
-/

@[expose] public section

namespace PTX

universe u

/-- On what terms a thread meets others at an instruction that the threads of a warp
execute together. -/
structure Meet where
  /-- What the threads have to agree on to meet: the instruction and its qualifiers, as
  numbers the instruction set gives a meaning. The mask has to agree too. -/
  key  : List Nat
  /-- The lanes of the warp the thread names: bit `i` is lane `i`. The thread meets the
  threads at those lanes that have not exited. -/
  mask : Nat
deriving DecidableEq, Repr

/-- A form the threads of a warp execute together. `meets` and `offer` are for reading the
operands: what they change is dropped, and they cannot ask the oracle. -/
structure Collective where
  /-- The form is one the whole warp executes at one place ("aligned"): the group is the
  32 lanes of the warp, all at this very instruction with a guard that holds. The mask of
  `meets` is not used then. -/
  aligned : Bool := false
  /-- The meeting orders memory among the threads that take part: what each did before
  it is before what each does after it. So for `bar.warp.sync`, which "also guarantee[s]
  memory ordering among threads participating in barrier" (9.7.15.2); not for a shuffle
  or a vote. The kernel does not look at this field; it is in the record of a run
  (`Trace.Event.group`). -/
  orders : Bool := false
  /-- On what terms the thread meets others. -/
  meets  : Prog Eff Meet
  /-- What the thread brings for the others. It is read only of a thread that takes part. -/
  offer  : Prog Eff (List Nat)
  /-- What a thread does once the group has met: for its lane, what it brought, and what
  each lane brought, nothing for a lane that does not take part. -/
  accept : Nat → List Nat → (Nat → Option (List Nat)) → Prog Eff Control

/-- The dynamic half of an instruction set: what each decoded form does. -/
structure Semantics (Form : Type u) where
  /-- What a thread does when it executes the form, and where control goes then. -/
  exec : Form → Prog Eff Control
  /-- For a form that threads execute together: what each of them brings and does. Such a
  form is executed through this and not through `exec`. -/
  collective : Form → Option Collective := fun _ => none
  /-- The form is one a thread can wait at (`Control.phase`): a barrier. Only a thread at
  such a form is ever parked, so a module without one has only ordinary steps
  (`Step.Plain`). -/
  waits : Form → Bool := fun _ => false

/-- An instruction set: how instructions are decoded and what the decoded forms do. -/
structure InstrSet (Form : Type u) where
  decoder   : Decoder Form
  semantics : Semantics Form

end PTX
