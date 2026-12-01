module

public import PTXLean.Core.Step.Call
public import PTXLean.Core.Step.Basic
public import PTXLean.Core.Step.Lemmas
public import PTXLean.Core.Step.Group

/-!
# Steps

One transition of the machine (`docs/design.md`, 8.5). So far: one step of one thread.

* `Step/Call.lean`: calls and returns: the calling convention, which is the kernel's.
* `Step/Basic.lean`: guards, control, the step of a thread.
* `Step/Lemmas.lean`: what a step of a thread cannot change.
* `Step/Group.lean`: the step a schedule names, of a thread alone or with its group, and
  what it cannot change.
-/
