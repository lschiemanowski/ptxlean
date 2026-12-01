module

public import PTXLean.Core.Run.Basic
public import PTXLean.Core.Run.Lemmas

/-!
# Runs

Sequences of steps, and what a launch can do (`docs/design.md`, 8.6). So far: steps of
threads, one at a time, in the order a schedule gives.

* `Run/Basic.lean`: schedules, the run as executed, behaviours, launches that end.
* `Run/Lemmas.lean`: behaviours taken apart and put together; what a run cannot change;
  launches of one thread.
-/
