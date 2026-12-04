module

public import Kernels.Exchange.Proof

/-!
# The exchange: in the form of `Trust`

What `Exchange.exchanges` gives, in the form a theorem about a kernel is to have
(`Trust.Meets`, `PTXLean/Core/Trust/Basic.lean`): the contract as a precondition `Given`
and a postcondition `Promised`, and `runs : Trust.Runs semantics linked Given Promised`,
the part of the form that is about what the runs do.

It says less in one point: `exchanges` continues every behaviour to the end from the
state it is in, with the oracle as it is there, where the form has the launch finished
under some oracle.

**Not proved: the other two parts.** `Trust.Traces`: that the trace of every run is
synchronized and uniform. It is checked by evaluation under the schedules of
`Tests/Kernels/Exchange.lean`. And `Trust.Settles`: that no `mbarrier` object has a signal
pending at the end; the kernel has no such object, which is again a fact about the
programs of its instructions. So there is no `Instructions.Meets` for this kernel yet.
-/

@[expose] public section

namespace PTX.Kernels.Exchange

open PTX.Instructions (semantics)

/-- **What is asked of the launch**: one CTA that is a row of `n` threads, a buffer at
`buf` as the argument, with a record of two words for each thread that can be stored to
and a word behind them that can be loaded, all below `2^64`. -/
def Given (l : Launch) (st : Start) : Prop :=
  ∃ (n : Nat) (buf : BitVec 64),
    st.args = [arg 8 buf] ∧ l.grid = ⟨1, 1, 1⟩ ∧ l.block = ⟨n, 1, 1⟩ ∧ n ≤ 2 ^ 32 ∧
    buf.toNat + 8 * (n + 1) ≤ 2 ^ 64 ∧
    (∀ i, i < 2 * n → ∃ v g', st.global.store (word buf i) 4 v = .ok g') ∧
    ∃ x : BitVec 32, st.global.load (word buf (2 * n)) 4 = .ok x

/-- **What holds at the end**: whichever `n` and `buf` the conditions hold for, each
thread has written its word, and has got the word of the thread after it, the last one
the word `x` behind the records as it was at the start. -/
def Promised (l : Launch) (st : Start) (M : Machine) : Prop :=
  ∀ (n : Nat) (buf : BitVec 64) (x : BitVec 32),
    st.args = [arg 8 buf] → l.grid = ⟨1, 1, 1⟩ → l.block = ⟨n, 1, 1⟩ → n ≤ 2 ^ 32 →
    buf.toNat + 8 * (n + 1) ≤ 2 ^ 64 →
    (∀ i, i < 2 * n → ∃ v g', st.global.store (word buf i) 4 v = .ok g') →
    st.global.load (word buf (2 * n)) 4 = .ok x →
    ∀ t, t < n →
      M.global.load (word buf (2 * t)) 4 = .ok (gives t) ∧
      M.global.load (word buf (2 * t + 1)) 4 = .ok (gets n x t)

/-- **What the runs of the kernel do**: under every schedule no run fails, the words are
exchanged when every thread has returned, and every run can be finished. -/
theorem runs : Trust.Runs semantics linked Given Promised := by
  rintro l st M hb ⟨n, buf, hargs, hgrid, hblock, hn, hfit, hstore, x, hlast⟩ oracle ids out hbeh
  obtain ⟨s', hout, _, ids', s'', hfin, hd⟩ :=
    exchanges oracle hb.init hargs hgrid hblock hn hfit hstore hlast ids out hbeh
  subst hout
  refine ⟨s', rfl, fun hd' => ?_, s'.oracle, ids', s'', ⟨hfin, hd⟩⟩
  intro n' buf' x' hargs' hgrid' hblock' hn' hfit' hstore' hlast'
  obtain ⟨s1, hout1, hdone1, _⟩ :=
    exchanges oracle hb.init hargs' hgrid' hblock' hn' hfit' hstore' hlast' ids _ hbeh
  cases hout1
  exact hdone1 hd'

end PTX.Kernels.Exchange
