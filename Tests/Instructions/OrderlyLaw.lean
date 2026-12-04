module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The condition on programs, applied

An instruction set is orderly (`Step.orderly_of_parks`,
`PTXLean/Core/Logic/Orderly.lean`) if each of its programs parks (`Step.Parks`: effects
that are no arrivals, and then an end, or one arrival after which the thread stays at the
instruction), a thread waits at every form that records an arrival at a barrier of a CTA,
and what a thread does in a group step performs no arrival. The kernel runs programs that
do otherwise. The examples show that `Parks` refuses five of them; they are statements
about the programs, and no run is made:

* an arrival, and on to the next instruction;
* two arrivals;
* an arrival that does not wait for the other warps and names no thread count;
* an arrival after which the thread stays in the first phase, where it executes the
  instruction again;
* an arrival at a barrier of the CTA where the form is said to record none (`Parks false`;
  the program itself is that of a barrier).

And the theorem for a module: the instruction set of PTX is orderly, so every state a run
of the module reaches from the start of a launch has the invariant.
-/

namespace PTX.Tests.Instructions.OrderlyLaw

open PTX.Interp PTX.Step
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

example : ¬ Calm (Sem.arrive 0 none false true) := by
  intro h
  cases h with
  | step _ _ hq => cases hq

example : ¬ Parks true
    ((Sem.arrive 0 none false true).bind fun _ => Prog.pure Control.next) := by
  intro h
  cases h with
  | step _ _ hq => cases hq
  | arrive _ _ _ _ _ n _ _ _ hk => cases hk ()

example : ¬ Parks true
    ((Sem.arrive 0 none false true).bind fun _ =>
      (Sem.arrive 1 none false true).bind fun _ => Prog.pure (Control.phase 1)) := by
  intro h
  cases h with
  | step _ _ hq => cases hq
  | arrive _ _ _ _ _ n _ _ _ hk => cases hk ()

example : ¬ Parks true
    ((Sem.arrive 0 none false false).bind fun _ => Prog.pure (Control.phase 1)) := by
  intro h
  cases h with
  | step _ _ hq => cases hq
  | arrive _ _ _ _ _ n _ hw => cases hw rfl

example : ¬ Parks true
    ((Sem.arrive 0 none false true).bind fun _ => Prog.pure (Control.phase 0)) := by
  intro h
  cases h with
  | step _ _ hq => cases hq
  | arrive _ _ _ _ _ n _ _ hn hk =>
    have e := hk ()
    cases e
    exact hn rfl

example : ¬ Parks false
    ((Sem.arrive 0 none false true).bind fun _ => Prog.pure (Control.phase 1)) := by
  intro h
  cases h with
  | step _ _ hq => cases hq
  | arrive _ _ _ _ _ n harr => cases harr

/-! ## A module -/

abbrev IForm := PTX.Instructions.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [ins "bar" ["sync"] [n 0], ret]])).toOption).get (by decide +kernel)

/-- Every state a run of the module reaches from the start of a launch has the
invariant. -/
example {l : Launch} {st : Start} {ids : Run.Schedule} {s s' : Exec}
    (hi : Machine.init lm l st = some s.machine)
    (hr : Run.exec PTX.Instructions.semantics lm ids s = .ok s') :
    Step.Sound PTX.Instructions.semantics PTX.Instructions.arrives lm s'.machine :=
  Step.Sound.exec (PTX.Instructions.orderly lm) (Step.Sound.init hi) hr

end PTX.Tests.Instructions.OrderlyLaw
