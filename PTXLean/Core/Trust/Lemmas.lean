module

public import PTXLean.Core.Trust.Basic
public import PTXLean.Core.Run.Lemmas

/-!
# What a theorem about a kernel has to say: lemmas

* `Runs.mono`, `Traces.mono`, `Settles.mono`, `Meets.mono`: a contract with a stronger precondition and a
  weaker postcondition is met too.
* `Runs.not_fails`, `Runs.post_of_ends`, `Runs.ends`: what `Runs` gives in the words of
  `Run`: the launch does not fail, `post` holds wherever it ends, and it can end.
* `runs_of_sole`: for a launch of one thread, `Runs` follows from a run that ends, with
  `post` at its end, under every oracle. With one thread a launch has one schedule, so
  every behaviour is a part of that run. (A kernel of one thread that asks the oracle has
  no such run under an oracle that is too short; it can have `Runs` all the same, and
  this lemma is not the way to it.)
-/

@[expose] public section

namespace PTX

universe u

namespace Trust

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form}
  {pre pre' : Launch → Start → Prop} {post post' : Launch → Start → Machine → Prop}

theorem Runs.mono (h : Runs sem m pre post) (hpre : ∀ l st, pre' l st → pre l st)
    (hpost : ∀ l st M, pre' l st → post l st M → post' l st M) : Runs sem m pre' post' := by
  intro l st M hb hp oracle ids out hbeh
  obtain ⟨s', hout, hdone, hfin⟩ := h l st M hb (hpre l st hp) oracle ids out hbeh
  exact ⟨s', hout, fun hd => hpost l st _ hp (hdone hd), hfin⟩

theorem Traces.mono (h : Traces sem m pre) (hpre : ∀ l st, pre' l st → pre l st) :
    Traces sem m pre' :=
  fun l st M hb hp oracle ids out hbeh => h l st M hb (hpre l st hp) oracle ids out hbeh

theorem Settles.mono (h : Settles sem m pre) (hpre : ∀ l st, pre' l st → pre l st) :
    Settles sem m pre' :=
  fun l st M hb hp oracle ids s' hbeh hd => h l st M hb (hpre l st hp) oracle ids s' hbeh hd

theorem Meets.mono (h : Meets sem m pre post) (hpre : ∀ l st, pre' l st → pre l st)
    (hpost : ∀ l st M, pre' l st → post l st M → post' l st M) : Meets sem m pre' post' :=
  ⟨h.runs.mono hpre hpost, h.traces.mono hpre, h.settles.mono hpre⟩

/-- A kernel with `Runs` does not fail, under any oracle. -/
theorem Runs.not_fails (h : Runs sem m pre post) {l : Launch} {st : Start} {M : Machine}
    (hb : Begins m l st M) (hp : pre l st) (oracle : List Nat) (f : Failure) :
    ¬ Run.Fails sem m ⟨M, oracle⟩ f := by
  rintro ⟨ids, hf⟩
  obtain ⟨_, hout, _⟩ := h l st M hb hp oracle ids _ hf
  cases hout

/-- With `Runs`, `post` holds of every state the launch ends in. -/
theorem Runs.post_of_ends (h : Runs sem m pre post) {l : Launch} {st : Start} {M : Machine}
    (hb : Begins m l st M) (hp : pre l st) {oracle : List Nat} {s' : Exec}
    (he : Run.Ends sem m ⟨M, oracle⟩ s') : post l st s'.machine := by
  obtain ⟨ids, hbeh, hd⟩ := he
  obtain ⟨s1, hout, hdone, _⟩ := h l st M hb hp oracle ids _ hbeh
  cases hout
  exact hdone hd

/-- With `Runs` the launch can end, under some oracle: the statement is not about a
kernel that has no run to its end. -/
theorem Runs.ends (h : Runs sem m pre post) {l : Launch} {st : Start} {M : Machine}
    (hb : Begins m l st M) (hp : pre l st) : ∃ oracle s', Run.Ends sem m ⟨M, oracle⟩ s' := by
  obtain ⟨s1, hout, _, oracle', ids', s'', hc⟩ :=
    h l st M hb hp [] [] _ (Run.behaves_nil.mpr rfl)
  cases hout
  exact ⟨oracle', s'', ids', hc⟩

/-- **A launch of one thread.** If no thread but `id` is running at the start of every
launch that satisfies `pre`, and under every oracle the launch has a run that ends with
`post`, then the kernel has `Runs`: with one thread every behaviour is a part of that run,
so it does not fail, it is that run if every thread has exited, and the rest of that run
finishes it. -/
theorem runs_of_sole {id : ThreadId}
    (h : ∀ l st M, Begins m l st M → pre l st → Run.Sole M id ∧
      ∀ oracle, ∃ s', Run.Ends sem m ⟨M, oracle⟩ s' ∧ post l st s'.machine) :
    Runs sem m pre post := by
  intro l st M hb hp oracle ids' out hbeh
  obtain ⟨hsole, hends⟩ := h l st M hb hp
  obtain ⟨sE, ⟨ids, hc⟩, hpost⟩ := hends oracle
  obtain ⟨s1, hout, hpre⟩ := Run.behaves_of_completes hsole hc hbeh
  subst hout
  obtain ⟨rest, hrest⟩ := hpre
  subst hrest
  -- the rest of the run that ends, from where the behaviour stands
  have hrestb : Run.Behaves sem m rest s1 (.ok sE) := by
    rcases Run.behaves_append.mp hc.1 with ⟨s2, h1, h2⟩ | ⟨f, _, h2⟩
    · cases Run.behaves_unique h1 hbeh
      exact h2
    · cases h2.2
  refine ⟨s1, rfl, fun hd => ?_, s1.oracle, rest, sE, hrestb, hc.2⟩
  obtain ⟨_, he⟩ := Run.behaves_of_done hd hrestb
  cases he
  exact hpost

end Trust

end PTX
