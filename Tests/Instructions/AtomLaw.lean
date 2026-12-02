module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# The law of `atom.add`, applied: a counter that many threads add to

```
.reg .u64 %p;  .reg .u32 %b, %old;
0  atom.global.add.u32 %old, [%p], %b
1  ret
```

Some threads are at instruction 0, all with the same address in `%p` and each with a
number of its own in `%b`; no other thread runs. The word at the address holds `v0` and
can be written. `counter` says, from `Atom.step_global` and `Ret.step`
(`PTXLean/Instructions/Steps.lean`):

* no behaviour fails, **whatever the schedule**: whichever thread steps next, and however
  the additions and the `ret`s of the threads are interleaved;
* whenever all threads have exited, the word holds `v0` plus the sum of the numbers of
  all the threads, taken in 32 bits;
* and there is a schedule under which they all exit.

So no addition is lost. That is what atomic means here: the load, the addition and the
store of one `atom.add` are one step of its thread, and no step of another thread comes
between them (`docs/design.md`, 8.5). With `ld`, `add` and `st` in its place the statement
is false: two threads can load the same value, and one of the additions is lost.

The proof is an invariant of the states a schedule can reach (`Inv`): the threads that
have added are known by a list, and the word holds `v0` plus the sum of their numbers.
Every step of a running thread keeps it (`inv_step`), so every behaviour does
(`inv_run`). The state is not computed.

What each thread gets back in `%old` is in `Atom.step_global`: what the word held before
its step, which is `v0` plus the numbers of the threads that added before it.

**From a prepared state, not from a launch.** The theorem is about states in which the
registers hold the address and the numbers already. No launch of this module reaches one:
its threads begin with nothing in `%p` and `%b`, and their first step fails on a register
that was never written. So what is proved is what the instruction does under every
interleaving, and that some schedule completes from such a state. A kernel that sets its
registers up first has the sum from its launch: that is `Counter.counts`
(`Kernels/Counter/Proof.lean`), whose invariant follows each thread through its setup as
well, with the additions of other threads in between.

The threads may be of any CTAs: the form has the scope `.gpu`, which includes every
thread of the launch (`scripts/probes/atom.py` runs 16 CTAs of 64 threads). With a
narrower scope the instruction is not defined (`PTXLean/Instructions/Atom.lean`).
-/

namespace PTX.Tests.Instructions.AtomLaw

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

def lm : LModule IForm :=
  ((link PTX.Instructions.decoder (modOf [kernel
    [reg u64 "%p", reg u32 "%b", reg u32 "%old",
     ins "atom" ["global", "add", "u32"] [r "%old", .brackets [.atom (.ident "%p")], r "%b"],
     ret]])).toOption).get (by decide +kernel)

instance : Step.Plain semantics lm := ⟨by decide +kernel⟩

def fn : LFunction IForm := (lm.funcs[0]?).get (by decide +kernel)

theorem hfn : lm.funcs[0]? = some fn := (Option.some_get _).symm

def st0 : LStmt IForm := (fn.body.bind (·[0]?)).get (by decide +kernel)
def st1 : LStmt IForm := (fn.body.bind (·[1]?)).get (by decide +kernel)

theorem hst0 : fn.body.bind (·[0]?) = some st0 := (Option.some_get _).symm
theorem hst1 : fn.body.bind (·[1]?) = some st1 := (Option.some_get _).symm

abbrev rP : RegRef := ⟨0, ⟨u64, 1⟩⟩
abbrev rB : RegRef := ⟨1, ⟨u32, 1⟩⟩
abbrev rOld : RegRef := ⟨2, ⟨u32, 1⟩⟩

/-- `atom.global.add.u32 %old, [%p], %b`. -/
def f0 : PTX.Instructions.Atom.Form := ⟨{}, u32, .reg rOld none, .reg rP 0, .reg rB none, []⟩

theorem hform0 : st0.form = .atom f0 := by decide +kernel
theorem hform1 : st1.form = .ret .ret := by decide +kernel
theorem hguard0 : st0.guard = none := by decide +kernel
theorem hguard1 : st1.guard = none := by decide +kernel
theorem hdecl0 : [rP, rB, rOld].all (Decls.of lm fn st0.config).hasReg = true := by
  decide +kernel

/-! ## The sum of what the threads add -/

/-- The sum of the numbers of the threads of a list, in 32 bits. -/
def total (b : ThreadId → BitVec 32) : List ThreadId → BitVec 32
  | []     => 0
  | j :: l => b j + total b l

/-- The sum does not depend on the order. -/
theorem total_perm {b : ThreadId → BitVec 32} {l l' : List ThreadId} (h : l.Perm l') :
    total b l = total b l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (b x + ·) ih
  | swap x y l =>
    show b y + (b x + total b l) = b x + (b y + total b l)
    rw [← BitVec.add_assoc, BitVec.add_comm (b y), BitVec.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Where a thread is -/

/-- Thread `j` is at the `atom.add`, with the address `p` in `%p` and its number in
`%b`. -/
def Before (b : ThreadId → BitVec 32) (p : BitVec 64) (s : Exec) (j : ThreadId) : Prop :=
  ∃ fr, Step.InCall s j fr [] ∧ fr.func = 0 ∧ fr.pc = 0 ∧ fr.phase = 0 ∧
    fr.readReg rP = some p ∧ fr.readReg rB = some (b j)

/-- Thread `j` is at the `ret`. -/
def AtRet (s : Exec) (j : ThreadId) : Prop :=
  ∃ fr, Step.InCall s j fr [] ∧ fr.func = 0 ∧ fr.pc = 1 ∧ fr.phase = 0

theorem Before.congr {b : ThreadId → BitVec 32} {p : BitVec 64} {s s' : Exec} {j : ThreadId}
    (h : Before b p s j) (e : s'.machine.thread? j = s.machine.thread? j) : Before b p s' j := by
  obtain ⟨fr, ⟨th, h1, h2⟩, rest⟩ := h
  exact ⟨fr, ⟨th, e.trans h1, h2⟩, rest⟩

theorem AtRet.congr {s s' : Exec} {j : ThreadId} (h : AtRet s j)
    (e : s'.machine.thread? j = s.machine.thread? j) : AtRet s' j := by
  obtain ⟨fr, ⟨th, h1, h2⟩, rest⟩ := h
  exact ⟨fr, ⟨th, e.trans h1, h2⟩, rest⟩

theorem Before.running {b : ThreadId → BitVec 32} {p : BitVec 64} {s : Exec} {j : ThreadId}
    (h : Before b p s j) : s.machine.running j = true := by
  obtain ⟨_, hin, _⟩ := h
  exact hin.running

theorem AtRet.running {s : Exec} {j : ThreadId} (h : AtRet s j) :
    s.machine.running j = true := by
  obtain ⟨_, hin, _⟩ := h
  exact hin.running

/-! ## The invariant -/

/-- What holds of every state a schedule can reach. The threads of `all` are the ones
that run; those of `past` have added, and of them those of `gone` have exited. The word
at `p` holds `v0` plus the numbers of the threads that have added. -/
structure Inv (all : List ThreadId) (b : ThreadId → BitVec 32) (p : BitVec 64) (v0 : BitVec 32)
    (past gone : List ThreadId) (s : Exec) : Prop where
  nodup    : past.Nodup
  sub      : ∀ j ∈ past, j ∈ all
  before   : ∀ j ∈ all, j ∉ past → Before b p s j
  atRet    : ∀ j ∈ past, j ∉ gone → AtRet s j
  exited   : ∀ j ∈ gone, s.machine.running j = false
  rest     : ∀ j, j ∉ all → s.machine.running j = false
  word     : s.machine.global.load p.toNat 4 = .ok (v0 + total b past)
  storable : ∀ w : BitVec 32, ∃ g', s.machine.global.store p.toNat 4 w = .ok g'
  apart    : Step.GlobalApart s

variable {all : List ThreadId} {b : ThreadId → BitVec 32} {p : BitVec 64} {v0 : BitVec 32}
  {past gone : List ThreadId} {s : Exec} {j : ThreadId}

/-- The value `atom.add` stores, as the instruction computes it: the word and the source
in the bits of the type, and their sum in the bytes of the word. -/
def sum32 (x : BitVec 32) (y : BitVec u32.width) : BitVec 32 :=
  (fun y' : BitVec 32 => BitVec.setWidth 32 (BitVec.setWidth 32 x + y')) y

theorem stored (x y : BitVec 32) : sum32 x (u32.narrow y) = x + y := by
  have e : u32.narrow y = y := DataType.narrow_self u32 y
  exact (congrArg (sum32 x) e).trans (by
    show BitVec.setWidth 32 (BitVec.setWidth 32 x + y) = x + y
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq])

/-- **A thread that has not added takes its step**: it adds its number to the word, and
is at the `ret`. -/
theorem step_atom (h : Inv all b p v0 past gone s) (hj : j ∈ all) (hp : j ∉ past) :
    ∃ s', Step.Behaves semantics lm j s (.ok s') ∧ Inv all b p v0 (j :: past) gone s' := by
  obtain ⟨fr, hin, hfunc, hpc, hphase, hrp, hrb⟩ := h.before j hj hp
  have d0 : ∀ r ∈ [rP, rB, rOld], (Decls.of lm fn st0.config).hasReg r = true :=
    List.all_eq_true.mp hdecl0
  have hat : Step.At lm j s st0 (Decls.of lm fn st0.config) := by
    refine hin.at hphase ?_ ?_
    · rw [hfunc]; exact hfn
    · rw [hpc]; exact hst0
  have hrd : Interp.Reads (Decls.of lm fn st0.config) j u32 (.reg rB none) s (u32.narrow (b j)) :=
    hin.reads_reg rfl (by decide) (d0 _ (by simp)) hrb
  have hpr : Interp.Reads (Decls.of lm fn st0.config) j .b64 (.reg rP none) s (b64.narrow p) :=
    hin.reads_reg rfl (by decide) (d0 _ (by simp)) hrp
  have ea : ((b64.narrow p).toNat + (0 : BitVec 64).toNat) % 2 ^ 64 = p.toNat := by
    rw [DataType.toNat_narrow_of_width_eq b64 p rfl]
    show (p.toNat + 0) % 2 ^ 64 = p.toNat
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.isLt]
  have he : PTX.Instructions.Addr.EvalsTo (Decls.of lm fn st0.config) j (some .global) false
      (.reg rP 0) s { space := some .global } p.toNat := by
    have := PTX.Instructions.Addr.evalsTo_reg (space := some .global) (entry := false)
      (off := 0) hpr
    rwa [ea] at this
  have hl : s.machine.global.load p.toNat (f0.t.width / 8) = .ok (v0 + total b past) := h.word
  obtain ⟨g', hst0⟩ := h.storable (v0 + total b past + b j)
  have hst : s.machine.global.store p.toNat 4 (sum32 (v0 + total b past) (u32.narrow (b j))) =
      .ok g' :=
    Eq.mpr (congrArg (fun w : BitVec 32 => s.machine.global.store p.toNat 4 w = .ok g')
      (stored _ _)) hst0
  obtain ⟨s', hb, hin', hglob, hk⟩ := PTX.Instructions.Atom.step_global f0 (r := rOld)
    (b := u32.narrow (b j)) (old := v0 + total b past) hin h.apart hat (Step.guardHolds_of_none hguard0 s) hform0 rfl rfl
    (by decide) (d0 _ (by simp)) hrd he rfl rfl (by decide) hl hst
  have other : ∀ i, i ≠ j → s'.machine.thread? i = s.machine.thread? i :=
    fun i hne => hk.others i (Ne.symm hne)
  refine ⟨s', hb, ?_⟩
  refine
    { nodup := List.nodup_cons.mpr ⟨hp, h.nodup⟩
      sub := fun i hi => ?_
      before := fun i hi hn => ?_
      atRet := fun i hi hn => ?_
      exited := fun i hi => ?_
      rest := fun i hi => ?_
      word := ?_
      storable := fun w => ?_
      apart := (h.apart.store hst).kept hk }
  · rcases List.mem_cons.mp hi with e | hi
    · rw [e]; exact hj
    · exact h.sub i hi
  · have hne : i ≠ j := fun e => hn (e ▸ List.mem_cons_self)
    exact (h.before i hi fun hc => hn (List.mem_cons_of_mem _ hc)).congr (other i hne)
  · rcases List.mem_cons.mp hi with e | hi
    · rw [e]
      exact ⟨_, hin', by simp [hfunc], by simp [hpc], rfl⟩
    · have hne : i ≠ j := fun e => hp (e ▸ hi)
      exact (h.atRet i hi hn).congr (other i hne)
  · have hne : i ≠ j := fun e => by
      have := h.exited i hi
      rw [e, hin.running] at this
      cases this
    exact (Machine.running_congr (other i hne)).trans (h.exited i hi)
  · have hne : i ≠ j := fun e => hi (e ▸ hj)
    exact (Machine.running_congr (other i hne)).trans (h.rest i hi)
  · rw [hglob]
    refine (Mem.load_store_same hst).trans (congrArg Except.ok ?_)
    refine (stored (v0 + total b past) (b j)).trans ?_
    show v0 + total b past + b j = v0 + (b j + total b past)
    rw [BitVec.add_assoc, BitVec.add_comm (total b past)]
  · rw [hglob]
    exact Mem.store_after_store hst w

/-- **A thread at the `ret` takes its step**: it exits, and the word is as it was. -/
theorem step_ret (h : Inv all b p v0 past gone s) (hj : j ∈ past) (hg : j ∉ gone) :
    ∃ s', Step.Behaves semantics lm j s (.ok s') ∧ Inv all b p v0 past (j :: gone) s' := by
  obtain ⟨fr, hin, hfunc, hpc, hphase⟩ := h.atRet j hj hg
  have hat : Step.At lm j s st1 (Decls.of lm fn st1.config) := by
    refine hin.at hphase ?_ ?_
    · rw [hfunc]; exact hfn
    · rw [hpc]; exact hst1
  obtain ⟨s', hb, hrun, hk⟩ := PTX.Instructions.Ret.step .ret hin hat
    (Step.guardHolds_of_none hguard1 s) hform1
  have other : ∀ i, i ≠ j → s'.machine.thread? i = s.machine.thread? i :=
    fun i hne => hk.others i (Ne.symm hne)
  refine ⟨s', hb, ?_⟩
  refine
    { nodup := h.nodup
      sub := h.sub
      before := fun i hi hn => ?_
      atRet := fun i hi hn => ?_
      exited := fun i hi => ?_
      rest := fun i hi => ?_
      word := by rw [hk.global]; exact h.word
      storable := fun w => by rw [hk.global]; exact h.storable w
      apart := h.apart.kept hk }
  · have hne : i ≠ j := fun e => hn (e ▸ hj)
    exact (h.before i hi hn).congr (other i hne)
  · have hne : i ≠ j := fun e => hn (e ▸ List.mem_cons_self)
    exact (h.atRet i hi fun hc => hn (List.mem_cons_of_mem _ hc)).congr (other i hne)
  · rcases List.mem_cons.mp hi with e | hi
    · rw [e]; exact hrun
    · have hne : i ≠ j := fun e => hg (e ▸ hi)
      exact (Machine.running_congr (other i hne)).trans (h.exited i hi)
  · have hne : i ≠ j := fun e => hi (e ▸ h.sub j hj)
    exact (Machine.running_congr (other i hne)).trans (h.rest i hi)

/-- **Every step of a running thread keeps the invariant**, and does not fail. -/
theorem inv_step {out : Except Failure Exec} (h : Inv all b p v0 past gone s)
    (hr : s.machine.running j = true) (ht : Step.Takes semantics lm j s out) :
    ∃ s' past' gone', out = .ok s' ∧ Inv all b p v0 past' gone' s' := by
  have hj : j ∈ all := Classical.byContradiction fun hn => by
    rw [h.rest j hn] at hr; cases hr
  have hb := (Step.takes_of_plain (Step.Plain.collective? _ _) (Step.Plain.parked _ _)).mp ht
  by_cases hp : j ∈ past
  · have hg : j ∉ gone := fun hg => by rw [h.exited j hg] at hr; cases hr
    obtain ⟨s', hb', hi⟩ := step_ret h hp hg
    exact ⟨s', past, j :: gone, Step.behaves_unique hb hb', hi⟩
  · obtain ⟨s', hb', hi⟩ := step_atom h hj hp
    exact ⟨s', j :: past, gone, Step.behaves_unique hb hb', hi⟩

/-- **Every behaviour keeps the invariant**, and does not fail: whatever the schedule. -/
theorem inv_run : ∀ (ids : Run.Schedule) {past gone : List ThreadId} {s : Exec}
    {out : Except Failure Exec}, Inv all b p v0 past gone s →
    Run.Behaves semantics lm ids s out →
    ∃ s' past' gone', out = .ok s' ∧ Inv all b p v0 past' gone' s'
  | [], past, gone, s, _, h, hb => ⟨s, past, gone, Run.behaves_nil.mp hb, h⟩
  | j :: ids, _, _, _, _, h, hb => by
    obtain ⟨hr, ⟨s1, ht, hb1⟩ | ⟨f, ht, _, _⟩⟩ := Run.behaves_cons.mp hb
    · obtain ⟨s', past', gone', e, hi⟩ := inv_step h hr ht
      cases e
      exact inv_run ids hi hb1
    · obtain ⟨s', _, _, e, _⟩ := inv_step h hr ht
      cases e

/-- The threads of a list that have not added take their steps, one after the other. -/
theorem run_atoms : ∀ (l : List ThreadId) {past : List ThreadId} {s : Exec},
    Inv all b p v0 past gone s → l.Nodup → (∀ j ∈ l, j ∈ all ∧ j ∉ past) →
    ∃ s' past', Run.Behaves semantics lm l s (.ok s') ∧ (∀ i, i ∈ past' ↔ i ∈ l ∨ i ∈ past) ∧
      Inv all b p v0 past' gone s'
  | [], past, s, h, _, _ => ⟨s, past, Run.behaves_nil.mpr rfl, fun _ => by simp, h⟩
  | j :: l, past, s, h, hn, hm => by
    obtain ⟨hjl, hl⟩ := List.nodup_cons.mp hn
    have hj := hm j List.mem_cons_self
    obtain ⟨s1, hb, hi⟩ := step_atom h hj.1 hj.2
    obtain ⟨s', past', hb', hiff, hi'⟩ := run_atoms l hi hl fun i hil =>
      ⟨(hm i (List.mem_cons_of_mem _ hil)).1, fun hc => by
        rcases List.mem_cons.mp hc with e | hc
        · exact hjl (e ▸ hil)
        · exact (hm i (List.mem_cons_of_mem _ hil)).2 hc⟩
    refine ⟨s', past', Run.Behaves.step (h.before j hj.1 hj.2).running hb hb', fun i => ?_, hi'⟩
    rw [hiff i, List.mem_cons, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1)
      · exact .inl (.inr h1)
      · exact .inl (.inl h1)
      · exact .inr h1
    · rintro ((h1 | h1) | h1)
      · exact .inr (.inl h1)
      · exact .inl h1
      · exact .inr (.inr h1)

/-- The threads of a list that are at the `ret` take their steps, one after the other. -/
theorem run_rets : ∀ (l : List ThreadId) {gone : List ThreadId} {s : Exec},
    Inv all b p v0 past gone s → l.Nodup → (∀ j ∈ l, j ∈ past ∧ j ∉ gone) →
    ∃ s' gone', Run.Behaves semantics lm l s (.ok s') ∧ (∀ i, i ∈ gone' ↔ i ∈ l ∨ i ∈ gone) ∧
      Inv all b p v0 past gone' s'
  | [], gone, s, h, _, _ => ⟨s, gone, Run.behaves_nil.mpr rfl, fun _ => by simp, h⟩
  | j :: l, gone, s, h, hn, hm => by
    obtain ⟨hjl, hl⟩ := List.nodup_cons.mp hn
    have hj := hm j List.mem_cons_self
    obtain ⟨s1, hb, hi⟩ := step_ret h hj.1 hj.2
    obtain ⟨s', gone', hb', hiff, hi'⟩ := run_rets l hi hl fun i hil =>
      ⟨(hm i (List.mem_cons_of_mem _ hil)).1, fun hc => by
        rcases List.mem_cons.mp hc with e | hc
        · exact hjl (e ▸ hil)
        · exact (hm i (List.mem_cons_of_mem _ hil)).2 hc⟩
    refine ⟨s', gone', Run.Behaves.step (h.atRet j hj.1 hj.2).running hb hb', fun i => ?_, hi'⟩
    rw [hiff i, List.mem_cons, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1)
      · exact .inl (.inr h1)
      · exact .inl (.inl h1)
      · exact .inr h1
    · rintro ((h1 | h1) | h1)
      · exact .inr (.inl h1)
      · exact .inl h1
      · exact .inr (.inr h1)

/-- **A counter that many threads add to.** The threads of `all` are at the `atom.add`,
each with the address `p` in `%p` and its number `b j` in `%b`; no other thread runs; the
word at `p` holds `v0` and can be written. Then:

* no behaviour fails, whatever the schedule, and whenever all threads have exited the
  word holds `v0` plus the numbers of all the threads;
* there is a schedule under which all threads exit. -/
theorem counter (all : List ThreadId) (hall : all.Nodup) (b : ThreadId → BitVec 32)
    (p : BitVec 64) (v0 : BitVec 32) (s : Exec)
    (hstart : ∀ j ∈ all, Before b p s j) (hrest : ∀ j, j ∉ all → s.machine.running j = false)
    (hword : s.machine.global.load p.toNat 4 = .ok v0)
    (hstore : ∀ w : BitVec 32, ∃ g', s.machine.global.store p.toNat 4 w = .ok g')
    (hap : Step.GlobalApart s) :
    (∀ ids out, Run.Behaves semantics lm ids s out → ∃ s', out = .ok s' ∧
      (s'.machine.done = true →
        s'.machine.global.load p.toNat 4 = .ok (v0 + total b all))) ∧
    ∃ s', Run.Ends semantics lm s s' := by
  have h0 : Inv all b p v0 [] [] s :=
    { nodup := List.nodup_nil
      sub := fun _ hj => nomatch hj
      before := fun j hj _ => hstart j hj
      atRet := fun _ hj => nomatch hj
      exited := fun _ hj => nomatch hj
      rest := hrest
      word := by
        have e : v0 + total b [] = v0 := BitVec.add_zero v0
        rw [e]; exact hword
      storable := hstore
      apart := hap }
  constructor
  · intro ids out hb
    obtain ⟨s', past', gone', e, hi⟩ := inv_run ids h0 hb
    refine ⟨s', e, fun hd => ?_⟩
    have hperm : past'.Perm all := (List.perm_ext_iff_of_nodup hi.nodup hall).mpr fun j =>
      ⟨hi.sub j, fun hj => Classical.byContradiction fun hn => by
        have := (hi.before j hj hn).running
        rw [Machine.running_eq_false_of_done hd j] at this
        cases this⟩
    rw [← total_perm hperm]
    exact hi.word
  · obtain ⟨s1, past1, hb1, hiff1, hi1⟩ := run_atoms all h0 hall fun j hj =>
      ⟨hj, fun hc => nomatch hc⟩
    obtain ⟨s2, gone2, hb2, hiff2, hi2⟩ := run_rets all hi1 hall fun j hj =>
      ⟨(hiff1 j).mpr (.inl hj), fun hc => nomatch hc⟩
    refine ⟨s2, all ++ all, hb1.append hb2, Machine.done_of_not_running fun j => ?_⟩
    by_cases hj : j ∈ all
    · exact hi2.exited j ((hiff2 j).mpr (.inl hj))
    · exact hi2.rest j hj

end PTX.Tests.Instructions.AtomLaw
