module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Laws

/-!
# A launch that ends, proved from the laws of its instructions

The loop kernel of `Tests/Instructions/Laws.lean`, in a launch of one thread, from the
state after its thirteenth step: the loop has been left, and three instructions remain.

```
5  @%p bra L        the guard does not hold: skipped
6  bra.uni E
8  ret
```

Each of the three steps has a law there (`lstep13`, `lstep14`, `lstep15`), which says
what the step does for every outcome. Here they are put together into a statement about
the launch (`Run.Behaves.step`, `Run.behaves_singleton`):

* it ends, in the state the laws give (`tail_completes`);
* it ends in no other state (`tail_ends`), and no behaviour of it fails (`tail_no_failure`).

The second needs no further look at the kernel: a launch of one thread that ends has one
run (`Run.ends_unique`, `Run.not_fails_of_ends`).
-/

namespace PTX.Tests.Instructions.Run

open PTX.Instructions (semantics)
open PTX.Tests.Instructions.Laws

/-- The kernel has no instruction that threads execute together: every step of it is a
step of one thread. -/
instance : Step.Plain semantics lm := ⟨by decide +kernel⟩

/-- Steps of the one thread leave it the only one. -/
theorem sole_lsteps : ∀ (k : Nat) {s s' : Exec}, lsteps k s = some s' →
    Run.Sole s.machine id0 → Run.Sole s'.machine id0
  | 0, s, s', h, hs => by cases h; exact hs
  | k + 1, s, s', h, hs => by
    unfold lsteps at h
    cases ht : Step.thread semantics lm id0 s with
    | error e => rw [ht] at h; cases h
    | ok s1 =>
      rw [ht] at h
      have hstep : Step.step semantics lm id0 s = .ok s1 := by
        rw [Step.step_of_plain (Step.Plain.collective? _ _) (Step.Plain.parked _ _)]
        exact ht
      exact sole_lsteps k h (hs.step hstep)

/-- The launch has one thread. -/
theorem sole_start : Run.Sole lM0 id0 :=
  Run.sole_of_init (m := lm) (Option.some_get _).symm (by decide +kernel) (by decide +kernel)

theorem sole_u13 : Run.Sole u13.machine id0 :=
  sole_lsteps 13 (s := ⟨lM0, []⟩) (Option.some_get _).symm sole_start

/-- **The launch ends**: three steps of the thread, and every thread has exited. -/
theorem tail_completes : Run.Completes semantics lm [id0, id0, id0] u13 u16 :=
  ⟨Run.Behaves.step (by decide +kernel) ((lstep13 _).mpr rfl)
    (Run.Behaves.step (by decide +kernel) ((lstep14 _).mpr rfl)
      (Run.Behaves.step (by decide +kernel) ((lstep15 _).mpr rfl) (Run.behaves_nil.mpr rfl))),
   by decide +kernel⟩

/-- **It ends in that state only.** -/
theorem tail_ends (s' : Exec) : Run.Ends semantics lm u13 s' ↔ s' = u16 :=
  ⟨fun h => Run.ends_unique sole_u13 h ⟨_, tail_completes⟩, fun h => h ▸ ⟨_, tail_completes⟩⟩

/-- **No behaviour of it fails.** -/
theorem tail_no_failure (f : Failure) : ¬ Run.Fails semantics lm u13 f :=
  Run.not_fails_of_ends sole_u13 ⟨_, tail_completes⟩ f

/-- Every behaviour is a part of that run: at most three steps, of that thread, and none
fails. -/
theorem tail_prefix {ids : Run.Schedule} {out : Except Failure Exec}
    (h : Run.Behaves semantics lm ids u13 out) : ∃ s1, out = .ok s1 ∧ ids <+: [id0, id0, id0] :=
  Run.behaves_of_completes sole_u13 tail_completes h

-- What the run as executed gives is that state.
example : (Run.exec semantics lm [id0, id0, id0] u13).toOption = some u16 := by decide +kernel
-- Before the `ret`, `%acc` is 6, the sum of 3, 2 and 1. After it the thread has exited
-- and has no registers.
example : (u15.machine.thread? id0).bind (·.readReg ⟨1, ⟨.u32, 1⟩⟩) = some 6 := by decide +kernel
example : u16.machine.done = true := by decide +kernel
example : u13.machine.running id0 = true := by decide +kernel

end PTX.Tests.Instructions.Run
