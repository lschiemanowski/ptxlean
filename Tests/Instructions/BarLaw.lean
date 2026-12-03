module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The laws of a barrier, applied: the threads of a CTA meet at `bar.sync`

```
0  bar.sync 0
1  ret
```

The CTA has `n` threads, each in the kernel at instruction 0: some have arrived at the
barrier and wait there (`Waiting`), the others have not executed the instruction yet
(`Fresh`). The states are not computed.

* `arrive`, from `Bar.step_arrive` and `Interp.arrived_ok`
  (`PTXLean/Instructions/Steps.lean`, `PTXLean/Core/Logic/Barrier.lean`): the step of a
  thread that has not arrived has exactly one outcome. In it the thread waits, and every
  other thread is as it was. So the threads can arrive in any order.
* `wait`, from `Step.not_ready_of_fresh`: while a thread has not arrived, a thread that
  waits has no step: it neither goes on nor fails.
* `meet`, from `Step.completes?_of_all`, `Step.takes_release` and `Step.release_spec`:
  when all `n` wait, the step named by any of them has exactly one outcome, in which every
  thread is at instruction 1, in its first phase, with no arrival left.
-/

namespace PTX.Tests.Instructions.BarLaw

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [ins "bar" ["sync"] [n 0], ret]])).toOption).get (by decide +kernel)

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

def st0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)

theorem hst0 : fn.body.bind (·[0]?) = some st0 := (Option.some_get _).symm

/-- `bar.sync 0`. -/
def f0 : PTX.Instructions.Bar.Form := ⟨.imm (.s64 0), none, true, []⟩

theorem hform0 : st0.form = .bar f0 := by decide +kernel
theorem hguard0 : st0.guard = none := by decide +kernel

/-- The arrival of a thread at the barrier, with its place in the order. -/
def x0 (stamp : Nat) : Arrival :=
  { barrier := 0, count := none, waits := true, aligned := true, site := (0, 0), stamp }

/-- Thread `l` of the CTA is at the instruction and has not executed it. -/
def Fresh (s : Exec) (l : Nat) : Prop :=
  ∃ fr, Step.InCall s ⟨0, l⟩ fr [] ∧ fr.func = 0 ∧ fr.pc = 0 ∧ fr.phase = 0 ∧
    Step.Arrivals s ⟨0, l⟩ []

/-- Thread `l` has arrived at the barrier and waits. -/
def Waiting (s : Exec) (l : Nat) : Prop :=
  ∃ fr stamp, Step.InCall s ⟨0, l⟩ fr [] ∧ fr.func = 0 ∧ fr.pc = 0 ∧ fr.phase = 1 ∧
    Step.Arrivals s ⟨0, l⟩ [x0 stamp]

theorem Fresh.congr {s s' : Exec} {l : Nat} (h : Fresh s l)
    (e : s'.machine.thread? ⟨0, l⟩ = s.machine.thread? ⟨0, l⟩) : Fresh s' l := by
  obtain ⟨fr, hin, h1, h2, h3, harr⟩ := h
  exact ⟨fr, hin.of_thread? e, h1, h2, h3, harr.of_thread? e⟩

theorem Waiting.congr {s s' : Exec} {l : Nat} (h : Waiting s l)
    (e : s'.machine.thread? ⟨0, l⟩ = s.machine.thread? ⟨0, l⟩) : Waiting s' l := by
  obtain ⟨fr, stamp, hin, h1, h2, h3, harr⟩ := h
  exact ⟨fr, stamp, hin.of_thread? e, h1, h2, h3, harr.of_thread? e⟩

/-- **A thread arrives.** The CTA has the threads 0 to `n - 1`, each fresh or waiting, and
thread `j` is fresh. Then its step has exactly one outcome: it waits at the barrier, and
every other thread is as it was. -/
theorem arrive (s : Exec) (n : Nat) (hn : s.machine.launch.block.count = n)
    (hstate : ∀ l < n, Fresh s l ∨ Waiting s l)
    (hout : ∀ l, n ≤ l → s.machine.thread? ⟨0, l⟩ = none) {j : Nat} (hj : Fresh s j) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, j⟩ s out ↔ out = .ok s') ∧ Waiting s' j ∧
      ∀ l, l ≠ j → s'.machine.thread? ⟨0, l⟩ = s.machine.thread? ⟨0, l⟩ := by
  obtain ⟨fr, hin, hfunc, hpc, hphase, harr⟩ := hj
  have hat : Step.At lm ⟨0, j⟩ s st0 (Decls.of lm fn st0.config) := by
    refine hin.at hphase ?_ ?_
    · rw [hfunc]; exact hfn
    · rw [hpc]; exact hst0
  have ha : Interp.Reads (Decls.of lm fn st0.config) ⟨0, j⟩ .u32 f0.a s (0 : BitVec u32.width) :=
    Interp.reads_imm (by decide +kernel)
  -- the arrival has a meaning: no other thread has arrived otherwise
  obtain ⟨th, hth, hfr⟩ := hin
  obtain ⟨th0, e0, harr0⟩ := harr
  rw [hth] at e0
  cases e0
  have htop : th.top? = some fr := by simp [Thread.top?, hfr]
  obtain ⟨stamp, hok⟩ := Interp.arrived_ok (id := ⟨0, j⟩) (a := 0) (count := none) (aligned := true)
    (waits := true) (M := s.machine) htop (by decide) (by simp) (fun b h => nomatch h)
    (fun y hy => by rw [harr0] at hy; cases hy)
    (fun k th' y _ hth' hy => by
      by_cases hk : k < n
      · rcases hstate k hk with ⟨_, ⟨th1, e1, _⟩, _, _, _, ⟨th2, e2, ha2⟩⟩ |
          ⟨_, st, ⟨th1, e1, _⟩, _, _, _, ⟨th2, e2, ha2⟩⟩
        · rw [hth'] at e2
          cases e2
          rw [ha2] at hy
          cases hy
        · rw [hth'] at e2
          cases e2
          rw [ha2] at hy
          have : y = x0 st := by
            simp only [List.find?_cons, x0] at hy
            exact (Option.some.inj hy).symm
          rw [this, hfunc, hpc]
          exact ⟨rfl, rfl⟩
      · rw [hout k (by omega)] at hth'
        cases hth')
  have hx : (⟨0, none, true, true, (fr.func, fr.pc), stamp, none⟩ : Arrival) = x0 stamp := by
    rw [hfunc, hpc]
    rfl
  rw [hx] at hok
  have hin : Step.InCall s ⟨0, j⟩ fr [] := ⟨th, hth, hfr⟩
  obtain ⟨s', hb, hin', harr', hk⟩ := PTX.Instructions.Bar.step_arrive f0 (a := 0)
    (count := none) (x := x0 stamp) (l := []) hin hat (Step.guardHolds_of_none hguard0 s)
    hform0 ha rfl ⟨th, hth, harr0⟩
    (fun th' hth' => by
      rw [hth] at hth'
      cases hth'
      exact hok)
  have hcol : semantics.collective st0.form = none := by rw [hform0]; rfl
  refine ⟨s', fun out => ?_, ⟨_, stamp, hin', hfunc, hpc, rfl, harr'⟩, fun l hl => ?_⟩
  · rw [Step.takes_of_at hat hcol]
    exact ⟨fun h => Step.behaves_unique h hb, fun e => e ▸ hb⟩
  · have hne : (⟨0, j⟩ : ThreadId) ≠ ⟨0, l⟩ := fun e => hl (congrArg ThreadId.thread e).symm
    exact (hk.others _ hne).trans (Step.thread?_onThread_of_ne _ _ hne)

/-- **A thread that waits takes no step while another has not arrived.** The CTA has the
threads 0 to `n - 1`, each fresh or waiting; thread `i` waits and thread `j` is fresh.
Then thread `i` has no step, with any outcome: it does not go on, and it does not fail. -/
theorem wait (s : Exec) (n : Nat) (hn : s.machine.launch.block.count = n)
    (hstate : ∀ l < n, Fresh s l ∨ Waiting s l) {i j : Nat} (hi : Waiting s i) (hjn : j < n)
    (hj : Fresh s j) (out : Except Failure Exec) : ¬ Step.Takes semantics lm ⟨0, i⟩ s out := by
  obtain ⟨fr, stamp, ⟨th, hth, hfr⟩, hf, hpc, hph, ⟨th', hth', ha⟩⟩ := hi
  rw [hth] at hth'
  cases hth'
  obtain ⟨frj, hinj, _, _, _, ⟨thj, hthj, haj⟩⟩ := hj
  have hin : Step.InCall s ⟨0, i⟩ fr [] := ⟨th, hth, hfr⟩
  have hpark : Step.parked semantics lm s.machine ⟨0, i⟩ = true :=
    hin.parked (by rw [hf]; exact hfn) (by rw [hpc]; exact hst0) (by rw [hform0]; rfl)
      (by rw [hph]; decide)
  refine Step.not_takes_of_not_ready (Step.not_ready_of_fresh hpark (a := 0) (k := j)
    (x := x0 stamp) hth (by rw [ha]; rfl) rfl rfl (by rw [hn]; exact hjn) hinj.running
    (fun th'' h'' => by
      rw [hthj] at h''
      cases h''
      rw [haj]
      rfl)
    (fun y hy => ?_)) out
  obtain ⟨hlt, thy, hthy, hfy⟩ := Step.mem_arrivals.mp hy
  rcases hstate y.1 (hn ▸ hlt) with ⟨_, _, _, _, _, ⟨t1, e1, a1⟩⟩ |
      ⟨_, st, _, _, _, _, ⟨t1, e1, a1⟩⟩
  · rw [hthy] at e1
    cases e1
    rw [a1] at hfy
    cases hfy
  · rw [hthy] at e1
    cases e1
    rw [a1] at hfy
    have : y.2 = x0 st := by
      simp only [List.find?_cons, x0] at hfy
      exact (Option.some.inj hfy).symm
    rw [this]
    rfl

/-- **The threads meet.** All `n` threads of the CTA wait at the barrier. Then the step
named by any of them has exactly one outcome: every thread is at instruction 1, in its
first phase, with no arrival left. -/
theorem meet (s : Exec) (n : Nat) (hn : s.machine.launch.block.count = n)
    (hall : ∀ l < n, Waiting s l) {i0 : Nat} (h0 : i0 < n) :
    ∃ s', (∀ out, Step.Takes semantics lm ⟨0, i0⟩ s out ↔ out = .ok s') ∧
      ∀ l < n, ∃ fr', Step.InCall s' ⟨0, l⟩ fr' [] ∧ fr'.pc = 1 ∧ fr'.phase = 0 ∧
        Step.Arrivals s' ⟨0, l⟩ [] := by
  -- what is known of each thread
  have known : ∀ l < n, ∃ fr stamp th, s.machine.thread? ⟨0, l⟩ = some th ∧
      th.frames = [fr] ∧ fr.func = 0 ∧ fr.pc = 0 ∧ fr.phase = 1 ∧ th.arrivals = [x0 stamp] := by
    intro l hl
    obtain ⟨fr, stamp, ⟨th, hth, hfr⟩, h1, h2, h3, ⟨th', hth', ha⟩⟩ := hall l hl
    rw [hth] at hth'
    cases hth'
    exact ⟨fr, stamp, th, hth, hfr, h1, h2, h3, ha⟩
  have hfind : ∀ stamp, [x0 stamp].find? (·.barrier == 0) = some (x0 stamp) := fun _ => rfl
  have hfindw : ∀ stamp, [x0 stamp].find? (·.waits) = some (x0 stamp) := fun _ => rfl
  obtain ⟨fr0, stamp0, th0, hth0, hfr0, hf0, hpc0, hph0, ha0⟩ := known i0 h0
  have hin0 : Step.InCall s ⟨0, i0⟩ fr0 [] := ⟨th0, hth0, hfr0⟩
  have hpark : Step.parked semantics lm s.machine ⟨0, i0⟩ = true :=
    hin0.parked (by rw [hf0]; exact hfn) (by rw [hpc0]; exact hst0) (by rw [hform0]; rfl)
      (by rw [hph0]; decide)
  have hrun : ∀ l < n, s.machine.running ⟨0, l⟩ = true := fun l hl => by
    obtain ⟨fr, _, th, hth, hfr, _⟩ := known l hl
    exact Step.InCall.running ⟨th, hth, hfr⟩
  have hc : Step.completes? s.machine ⟨0, i0⟩ = some (0, Step.arrivals s.machine 0 0) :=
    Step.completes?_of_all hth0 (by simp [Thread.done, hfr0]) (by rw [hn]; exact h0)
      (by rw [ha0]; exact hfind _) (by rw [ha0]; exact hfindw _)
      (fun k hk _ => by
        obtain ⟨_, stamp, th, hth, _, _, _, _, ha⟩ := known k (hn ▸ hk)
        exact ⟨th, x0 stamp, hth, by rw [ha]; exact hfind _, rfl⟩)
      (fun y hy => by
        obtain ⟨hlt, th, hth, hfd⟩ := Step.mem_arrivals.mp hy
        obtain ⟨_, stamp, th', hth', _, _, _, _, ha⟩ := known y.1 (hn ▸ hlt)
        rw [hth] at hth'
        cases hth'
        rw [ha, hfind] at hfd
        rw [← Option.some.inj hfd]
        rfl)
  have hmiss : ((Step.arrivals s.machine 0 0).any (·.2.aligned) &&
      Step.missing s.machine 0 (Step.arrivals s.machine 0 0)) = false := by
    have : Step.missing s.machine 0 (Step.arrivals s.machine 0 0) = false := by
      unfold Step.missing
      rw [List.any_eq_false]
      intro k hk
      rw [hrun k (hn ▸ List.mem_range.mp hk)]
      simp
    rw [this, Bool.and_false]
  have hbring : ∀ y ∈ Step.arrivals s.machine 0 0, y.2.brings = none := by
    intro y hy
    obtain ⟨hlt, th, hth, hfd⟩ := Step.mem_arrivals.mp hy
    obtain ⟨_, stamp, th', hth', _, _, _, _, ha⟩ := known y.1 (hn ▸ hlt)
    rw [hth] at hth'
    cases hth'
    rw [ha, hfind] at hfd
    rw [← Option.some.inj hfd]
    rfl
  refine ⟨_, Step.takes_release hpark hc hmiss hbring, fun l hl => ?_⟩
  obtain ⟨_, _, _, _, _, _, hrel⟩ :=
    Step.release_spec s.machine 0 0 (Step.nodup_arrivals s.machine 0 0)
  obtain ⟨fr, stamp, th, hth, hfr, _, hpc, _, ha⟩ := known l hl
  have hmem : (l, x0 stamp) ∈ Step.arrivals s.machine 0 0 :=
    Step.mem_arrivals.mpr ⟨by rw [hn]; exact hl, th, hth, by rw [ha]; exact hfind _⟩
  have hthr := hrel (l, x0 stamp) hmem
  rw [hth] at hthr
  obtain ⟨hfr', harr', _⟩ := Step.released_of (a := 0) hfr (by rw [ha]; exact hfind stamp) rfl
  refine ⟨fr.advance, ⟨_, hthr, hfr'⟩, by simp [hpc], rfl, ⟨_, hthr, ?_⟩⟩
  rw [harr', ha]
  rfl

end PTX.Tests.Instructions.BarLaw
