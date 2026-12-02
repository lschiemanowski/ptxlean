module

public import PTXLean.Core.Trace.Basic
public import PTXLean.Core.Trace.Lemmas

/-!
# The trace of a run

What a run did, as events read off its steps, and what a theorem asks of it
(`docs/design.md`, 7.3 and 9.1).

* `Trace/Basic.lean`: the events, how they are read off a step and a run (`Trace.ofRun`),
  and the properties `Synchronized`, `RaceFree` and `Uniform`.
* `Trace/Lemmas.lean`: the trace of a run put together from its parts; the events of the
  kinds of step; a synchronized trace has no data race.
-/
