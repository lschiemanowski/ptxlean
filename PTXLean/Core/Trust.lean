module

public import PTXLean.Core.Trust.Basic
public import PTXLean.Core.Trust.Lemmas

/-!
# What a theorem about a kernel has to say

The form of a theorem about a kernel, and what is taken on faith beside it
(`docs/design.md`, 9.1).

* `Trust/Basic.lean`: `Trust.Meets`, with its parts `Runs`, `Traces` and `Settles`; what is asked of
  a launch (`Begins`); and the list of what is checked, proved and taken on faith.
* `Trust/Lemmas.lean`: a stronger precondition and a weaker postcondition; `Runs` for a
  launch of one thread from one run that ends.
-/
