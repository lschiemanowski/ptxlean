module

public import PTXLean.Core.Trace

/-!
# What a theorem about a kernel has to say

A theorem of this project is a statement about the model. This file says, once, what such
a statement has to establish about a kernel so that it says something about a device, and
what is then still taken on faith (`docs/design.md`, 9.1). Nothing here is an axiom: the
definitions are propositions about the model, and the links to the device are the text
below.

## The form

`Meets sem m pre post`: the kernel of the module `m` meets the contract with the
precondition `pre`, on the launch and the memory it starts with, and the postcondition
`post`, on the machine at the end. It has three parts.

* `Runs`: **what the runs do.** From the start of every launch that satisfies `pre`,
  under every oracle and every schedule: the run does not fail (no undefined behaviour,
  no fault, nothing the model has no meaning for); if every thread has exited, `post`
  holds; and the launch can be finished from where the run stands, by some schedule under
  some answers of the oracle from there on.
* `Traces`: **what the traces show.** The trace of every such run is `Trace.Synchronized`
  and `Trace.Uniform`.
* `Settles`: **nothing is left pending.** When every thread has exited, no `mbarrier`
  object of the launch has a signal that is pending. A signal that is pending is one the
  system delivers at a time of its own, and the model checks a delivery only when an
  operation on the object asks for it; one that is never asked for is never checked. So
  a kernel that returns with an arrival of the system pending in a phase in which no
  arrival is legal would pass `Runs`, and on the device the arrival comes
  (9.7.15.16.5.1; found in a review). This asks more than is needed: a signal whose
  delivery is legal in every order could stay.

"Can be finished" and not "ends": fairness is not in the model, so a schedule that never
gives a waiting thread its turn, or an oracle that answers "not yet" to a thread that
asks in a loop, is a run that goes on for ever. What is said is that no run is stuck: no
state a run reaches is one the launch cannot end from. The answers of the oracle from
there on are free in this, because the run has not asked for them yet. That also covers
an oracle that is too short: the schedule that asks for the missing answer has no
behaviour to speak of (`Run.Behaves`), and the launch can be finished under an oracle
that is long enough.

Two things this does not say. It does not say that the launch can be finished under the
oracle it was given: a word that is no answer to the next question is not repaired by
adding to it. And it does not say that a device finishes: the schedule that ends the
launch is one of the model, and a device may never take it (a processor that suspends a
thread which returns while its warp has diverged, `Step/Call.lean`). So a theorem of this
form is that nothing goes wrong and the result is right if the launch ends, and that the
model does not exclude the end.

## What is checked, what is proved, what is taken on faith

**Checked by evaluation, for a module.** That it passes the check of the instruction set
(for PTX: `Instructions.checkModule`, and `Instructions.Meets` puts it beside this form):
it links, every instruction decodes, every feature it uses is there under its version
and target, and it keeps the rules around calls. That is less than "valid PTX": the
availability of some directives and the `debug` option of `.target` are not checked
(`TODO.md`). That the model is for the module (`LModule.inScope`: PTX 7.0 or later, every
target `sm_70` or later) is part of what `Machine.init` asks of a launch
(`Launch.admissible`), so a theorem of this form is about such modules only.

**Asked of a launch** (`Begins`). It is one `Machine.init` accepts; and the variables its
code names have storage (`Start.placesNamed`): the static ones named by the kernel and by
the functions it can reach through the names in the code, on a path that is taken or
not, and the frame variables of the kernel. A function reached only through an address
loaded from memory is not among them.

**Proved, for a kernel.** `Runs`, `Traces` and `Settles`.

**Taken on faith.** Lean does not check these; each has what backs it.

0. *The definitions.* Lean checks the proofs, not that the definitions say what PTX is:
   the core, and each instruction's definition, which decides what the instruction does
   and which answers of the oracle it allows. And a theorem is about a module as a syntax
   tree; the text that is assembled is printed from the tree, and that the two say the
   same is tested on what is printed and not proved. There is no parser yet.
1. *The binary.* The model is of a module assembled without the optimizer (`ptxas -O0`)
   and loaded as that binary. Backed by the differential tests (`lake exe instrfuzz`,
   `scripts/probes`), and by `docs/deviations.md` for the forms where the device was seen
   to differ, which are not defined here. Where the spec does not say, the model has what
   the test device was seen to do: memory is little-endian, the elements of a vector lie
   in order, `.ftz` has its boundary after rounding, the threads of a block are in warps
   by their linear index, and the shared memories of the CTAs of a cluster lie one slice
   apart (`docs/design.md`, 12). And the device
   runs a thread at times the spec does not allow (`docs/deviations.md`, D5); the model
   does not fix when a thread runs, so it has both.
2. *Memory (assumption A1).* For an execution whose trace is synchronized, the memory
   model of the spec (chapter 8) allows no outcome but those of the model, which executes
   one step after the other. `Traces` is the premise of this; the conclusion is not
   proved. The trace takes the order of the `fence.sc` operations and which write a read
   observes from the run of the model, so the assumption includes that an execution of
   the device is one of these runs with its own such order and its own observations. It includes that an asynchronous copy, which the model performs when it is
   initiated, is observed as that by a synchronized execution: by what the threads load,
   and by memory once a wait has seen the copy complete. It does not include the bytes of
   a destination that no wait has seen complete, so a postcondition that speaks of those,
   at the end of a launch as well, is not covered. It is about memories in which a byte
   has one address: two mappings of one allocation by the host look disjoint to the
   check. Only this one assumption about memory is made: a kernel whose trace is race
   free and not synchronized (a counter of `atom.add`) has a theorem about the model, and
   no link to the device is claimed for it.
3. *Aligned instructions.* An aligned instruction executed under a condition its threads
   did not evaluate alike has no meaning in the spec, and the step gives it one where the
   threads meet all the same. `Trace.Uniform`, in `Traces`, rules such executions out. It
   is the strict form, and rules out valid ones too: threads that take different ways and
   come together before an aligned instruction that no branch is a condition of.
4. *The oracle.* What the device decides and the program does not (the bits of a NaN, an
   approximate result, where the frame of a call lies, when the completion of a copy is
   delivered) is an answer of the oracle. The model refuses an answer where the
   instruction or the launch gives a bound: the results an approximate instruction
   allows, `%smid` below `%nsmid`, and for the floating-point `mma.sync` a bound the
   launch lists (`Launch.accuracy`), which a theorem asks for in `pre`. Elsewhere it
   takes any answer of the right width (the bits of a NaN). That the device's answers are within
   the bounds is assumed; the bound for `mma.sync` was measured on one device. Where the
   model takes any answer, a theorem about every oracle covers more than the device
   does. A theorem that needs a bound the model does not hold the oracle to cannot be
   stated in this form, since `pre` is about the launch and its memory: the bound has to
   become part of what the step allows first.
5. *Storage.* The assembler keeps every variable an instruction names (`Begins.placed`),
   and the device puts the frames of calls and the stack where the model can: the model
   has more layouts than the device (a callee's stack anywhere in the local window), so a
   statement about every layout of the model covers the device's. One restriction on
   layouts is the model's own: a variable lies at a multiple of its alignment in its
   window and the window begins at one, where the spec asks only that its address is one
   (5.4.5); a device that aligns the address with neither is not covered for alignments
   above 16. And the device has room
   for them: in the model a call or an `alloca` for which the local window has no room
   has no answer, and so no behaviour; that the stack of the device is as large as the
   model's window is not known.
6. *The launch is alone.* The machine is one launch with the memory it starts with. No
   other grid runs while the launch does, no host thread touches its memory, and no
   cluster of the launch is cancelled before it starts (`docs/coverage.md`, decision 6).

## Not in the form

Explicit rounding is not asked. A module in which every floating-point instruction names
its rounding mode has nothing to fuse (`Instructions.explicitRounding`). For another the
launch lists, for each instruction, what the assembler may have made of it
(`Launch.choices`), and the oracle says which on each execution; a theorem about every
launch and every oracle is about every such choice.
-/

@[expose] public section

namespace PTX

universe u

namespace Trust

variable {Form : Type u}

/-- The threads of a launch: every thread of the block in every CTA of the grid. -/
def threads (l : Launch) : List ThreadId :=
  (List.range l.grid.count).flatMap fun c => (List.range l.block.count).map fun t => ⟨c, t⟩

/-- **A launch begins**: the machine `M` is the one at the start of the launch `l` of the
module with the memory `st`, and every variable the code of the launch names has storage.
`Machine.init` accepts admissible launches only, so the module is one the model is for
(`LModule.inScope`). -/
structure Begins (m : LModule Form) (l : Launch) (st : Start) (M : Machine) : Prop where
  init   : Machine.init m l st = some M
  placed : st.placesNamed l m = true

/-- **What the runs do.** From the start of every launch that satisfies `pre`, under every
oracle and every schedule: the run does not fail; if every thread has exited, `post`
holds of the machine; and the launch can be finished from the state the run is in, by
some schedule, under some answers of the oracle from there on. -/
def Runs (sem : Semantics Form) (m : LModule Form) (pre : Launch → Start → Prop)
    (post : Launch → Start → Machine → Prop) : Prop :=
  ∀ l st M, Begins m l st M → pre l st → ∀ oracle ids out,
    Run.Behaves sem m ids ⟨M, oracle⟩ out →
      ∃ s', out = .ok s' ∧ (s'.machine.done = true → post l st s'.machine) ∧
        ∃ oracle' ids' s'', Run.Completes sem m ids' ⟨s'.machine, oracle'⟩ s''

/-- **What the traces show.** The trace of every run from the start of a launch that
satisfies `pre` is synchronized and uniform. -/
def Traces (sem : Semantics Form) (m : LModule Form) (pre : Launch → Start → Prop) : Prop :=
  ∀ l st M, Begins m l st M → pre l st → ∀ oracle ids out,
    Run.Behaves sem m ids ⟨M, oracle⟩ out →
      Trace.Synchronized (Trace.ofRun sem m ids ⟨M, oracle⟩) ∧
        Trace.Uniform (threads l) (Trace.ofRun sem m ids ⟨M, oracle⟩)

/-- No signal is pending at an `mbarrier` object of the machine, in any CTA. -/
def quiet (M : Machine) : Bool := M.ctas.all (·.mbars.quiet)

/-- **Nothing is left pending.** Where a run from the start of a launch that satisfies
`pre` has every thread exited, no `mbarrier` object has a signal that is pending. -/
def Settles (sem : Semantics Form) (m : LModule Form) (pre : Launch → Start → Prop) : Prop :=
  ∀ l st M, Begins m l st M → pre l st → ∀ oracle ids s',
    Run.Behaves sem m ids ⟨M, oracle⟩ (.ok s') → s'.machine.done = true →
      quiet s'.machine = true

/-- **The kernel meets its contract.** What a theorem about a kernel has to establish. -/
structure Meets (sem : Semantics Form) (m : LModule Form) (pre : Launch → Start → Prop)
    (post : Launch → Start → Machine → Prop) : Prop where
  runs    : Runs sem m pre post
  traces  : Traces sem m pre
  settles : Settles sem m pre

end Trust

end PTX
