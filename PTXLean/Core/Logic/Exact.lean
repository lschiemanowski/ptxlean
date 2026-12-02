module

public import PTXLean.Core.Logic.Step

/-!
# Logic: exact values and the assembler's choice

A register can hold an exact value besides its bits (`Exact`), which an instruction left
there for a later one, and an instruction can ask what the assembler chose at its position
(`Launch.choices`). Both are for multiply-add fusion (`docs/design.md`, 8.6): a
multiplication without a rounding modifier leaves its exact product, and an addition
without one, where the assembler chose to fuse, uses it in place of the rounded bits.

* `Holds d id a s c`: thread `id` finds the operand `a` holding `c`, an exact value or
  none. What follows the question behaves as it does with `c` (`Holds.behaves_bind`).
* `keepIn id a c s`: the state after the destination `a` was made to hold `c`; `Keeps`:
  that this is what `Sem.keep` does (`Keeps.behaves_bind`). A destination that was just
  written can keep a value (`Writes.keeps`), and then holds it (`holds_keepIn_reg`).
* A write drops what the destination held (`holds_setDest_reg`), so an exact value never
  outlives the bits it belongs to.
* `Allows d id s cs`: the assembler may choose among `cs` at the instruction, which is
  what the launch lists for the position (`allows`).
* `Chooses d id s k`: its choice is `k` every time, and the oracle is not asked
  (`Chooses.behaves_bind`): the launch lists `k` alone (`Allows.chooses`), or nothing and
  `k` is 0 (`chooses_zero`). Where the launch lists several, the oracle says which each
  time the instruction runs (`Allows.behaves_choice_bind`).
* Each holds the same where a step begins (`Holds.enter`, `Keeps.enter`, `Allows.enter`,
  `Chooses.enter`).
* What the launch lists about the device under a name (`Launch.accuracy`) is what
  `Sem.accuracy` gives, and what follows behaves as it does with that
  (`Interp.behaves_accuracy_bind`); it is the same where a step begins
  (`Step.enters_accuracy`).
-/

@[expose] public section

namespace PTX

namespace Step

variable {d : Decls} {id id' : ThreadId}

theorem enters_exactOf (r : RegRef) (i : Fin r.type.len) (s : Exec) :
    Enters d id id' (Sem.exactOf r i) s := by
  unfold Enters
  rw [Sem.exactOf, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t => rfl
  · rfl

theorem enters_keepExact (r : RegRef) (i : Fin r.type.len) (c : Exact) (s : Exec) :
    Enters d id id' (Sem.keepExact r i c) s := by
  unfold Enters
  rw [Sem.keepExact, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter]
  split
  · cases Interp.thread id s with
    | error e => rfl
    | ok t => simp [Except.bind, Except.map, enter_setThread]
  · rfl

theorem enters_accuracy (name : String) (s : Exec) : Enters d id id' (Sem.accuracy name) s := by
  unfold Enters
  rw [Interp.run_accuracy, Interp.run_accuracy]
  rfl

theorem enters_choices (s : Exec) : Enters d id id' Sem.choices s := by
  unfold Enters
  rw [Sem.choices, Interp.run_perform, Interp.run_perform]
  simp only [Interp.handle, thread_enter, launch_enter]
  cases Interp.thread id s with
  | error e => rfl
  | ok t => rfl

/-- A question to the oracle is answered the same where a step begins. -/
theorem enters_choose (c : Code) (ok : c.type → Prop) (s : Exec) :
    Enters d id id' (Sem.choose c ok) s := by
  unfold Enters
  rw [Interp.run_choose, Interp.run_choose]
  unfold Interp.ask
  have h : (enter id' s).oracle = s.oracle := rfl
  rw [h]
  cases s.oracle with
  | nil => rfl
  | cons n rest =>
    dsimp only
    cases hc : c.ofNat? n with
    | none => rfl
    | some x => rfl

theorem enters_choice (s : Exec) : Enters d id id' Sem.choice s := by
  unfold Sem.choice
  refine enters_bind (enters_choices s) fun cs s' _ => ?_
  split
  · exact enters_pure _ _
  · exact enters_pure _ _
  · exact enters_bind (enters_choose _ _ _) fun _ _ _ => enters_pure _ _

theorem enters_exactAt (a : LAtom) (s : Exec) : Enters d id id' (Sem.exactAt a) s := by
  unfold Sem.exactAt
  split
  · split
    · exact enters_exactOf _ _ _
    · unfold Enters; rfl
  · split
    · exact enters_exactOf _ _ _
    · unfold Enters; rfl
  · unfold Enters; rfl

theorem enters_keep (a : LAtom) (c : Option Exact) (s : Exec) :
    Enters d id id' (Sem.keep a c) s := by
  unfold Sem.keep
  split
  · unfold Enters; rfl
  · split
    · split
      · exact enters_keepExact _ _ _ _
      · unfold Enters; rfl
    · split
      · exact enters_keepExact _ _ _ _
      · unfold Enters; rfl
    · unfold Enters; rfl

end Step

namespace Interp

variable {β : Type} {d : Decls} {id : ThreadId}

/-! ## What an operand holds -/

/-- **Thread `id` finds the operand `a` holding `c`**: an exact value besides its bits, or
none. The question leaves the state as it is. -/
def Holds (d : Decls) (id : ThreadId) (a : LAtom) (s : Exec) (c : Option Exact) : Prop :=
  run d id (Sem.exactAt a) s = .ok (c, s)

theorem Holds.behaves {a : LAtom} {s : Exec} {c : Option Exact} (h : Holds d id a s c) :
    Behaves d id (Sem.exactAt a) s (.ok (c, s)) :=
  ⟨admitted_exactAt _ _, h⟩

/-- What follows the question behaves as it does with what the operand holds. -/
theorem Holds.behaves_bind {a : LAtom} {s : Exec} {c : Option Exact} (h : Holds d id a s c)
    (f : Option Exact → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.exactAt a).bind f) s out ↔ Behaves d id (f c) s out :=
  behaves_bind_of_ok h.behaves f out

/-- An operand holds one thing. -/
theorem Holds.unique {a : LAtom} {s : Exec} {c c' : Option Exact} (h1 : Holds d id a s c)
    (h2 : Holds d id a s c') : c = c' := by
  have := h1.symm.trans h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at this
  exact this.1

/-- A declared scalar register holds what its thread has for it. -/
theorem holds_reg {r : RegRef} {s : Exec} {th : Thread} (h1 : r.type.len = 1)
    (hr : d.hasReg r = true) (ht : thread id s = .ok th) :
    Holds d id (.reg r none) s (th.exactAt r 0) := by
  unfold Holds Sem.exactAt
  simp only [h1, ↓reduceDIte]
  exact run_exactOf r _ hr ht

/-- A component of a declared vector register holds what its thread has for it. -/
theorem holds_comp {r : RegRef} {i : Fin 4} {s : Exec} {th : Thread}
    (h1 : r.type.selects i.val = true) (hr : d.hasReg r = true) (ht : thread id s = .ok th) :
    Holds d id (.reg r (some i)) s (th.exactAt r i.val) := by
  unfold Holds Sem.exactAt
  simp only [h1, ↓reduceDIte]
  exact run_exactOf r _ hr ht

/-- A declared scalar register for which its thread has no exact value holds none. -/
theorem holds_reg_none {r : RegRef} {s : Exec} {th : Thread} (h1 : r.type.len = 1)
    (hr : d.hasReg r = true) (ht : thread id s = .ok th) (he : th.exactAt r 0 = none) :
    Holds d id (.reg r none) s none := by
  have := holds_reg (d := d) (r := r) h1 hr ht
  rwa [he] at this

/-- A component for which its thread has no exact value holds none. -/
theorem holds_comp_none {r : RegRef} {i : Fin 4} {s : Exec} {th : Thread}
    (h1 : r.type.selects i.val = true) (hr : d.hasReg r = true) (ht : thread id s = .ok th)
    (he : th.exactAt r i.val = none) : Holds d id (.reg r (some i)) s none := by
  have := holds_comp (d := d) (r := r) (i := i) h1 hr ht
  rwa [he] at this

/-- A constant holds no exact value. -/
theorem holds_imm (c : Const) (s : Exec) : Holds d id (.imm c) s none := rfl

/-! ## Making a destination hold a value -/

/-- **The state after the destination `a` was made to hold `c`**: the exact value is with
the register or the component; nothing changes for no value, for another kind of operand,
or for a thread that does not exist. -/
def keepIn (id : ThreadId) (a : LAtom) (c : Option Exact) (s : Exec) : Exec :=
  match c, a, s.machine.thread? id with
  | some c, .reg r none, some th =>
    if r.type.len = 1 then setThread id (th.keepExact r 0 c) s else s
  | some c, .reg r (some i), some th =>
    if r.type.selects i.val = true then setThread id (th.keepExact r i.val c) s else s
  | _, _, _ => s

@[simp] theorem keepIn_none (a : LAtom) (s : Exec) : keepIn id a none s = s := by
  unfold keepIn; split <;> simp_all

/-- **Thread `id` can make the destination `a` hold a value**: `Sem.keep` ends, in the
state `keepIn` gives, for every value. -/
def Keeps (d : Decls) (id : ThreadId) (a : LAtom) (s : Exec) : Prop :=
  ∀ c : Option Exact, run d id (Sem.keep a c) s = .ok ((), keepIn id a c s)

theorem Keeps.behaves {a : LAtom} {s : Exec} (h : Keeps d id a s) (c : Option Exact) :
    Behaves d id (Sem.keep a c) s (.ok ((), keepIn id a c s)) :=
  ⟨admitted_keep _ _ _, h c⟩

/-- What follows behaves as it does from the state in which the destination holds the
value. -/
theorem Keeps.behaves_bind {a : LAtom} {s : Exec} (h : Keeps d id a s) (c : Option Exact)
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.keep a c).bind f) s out ↔ Behaves d id (f ()) (keepIn id a c s) out :=
  behaves_bind_of_ok (h.behaves c) f out

/-- A declared scalar register of a running thread can be made to hold a value. -/
theorem keeps_reg {r : RegRef} {s : Exec} {th : Thread} (hr : d.hasReg r = true)
    (ht : thread id s = .ok th) : Keeps d id (.reg r none) s := by
  intro c
  cases c with
  | none => simp [Sem.keep]
  | some c =>
    by_cases h1 : r.type.len = 1
    · simp only [Sem.keep, h1, ↓reduceDIte, keepIn, (thread?_of_thread ht).1, ↓reduceIte]
      exact run_keepExact r _ c hr ht
    · simp [Sem.keep, keepIn, h1, (thread?_of_thread ht).1]

/-- So can a component of a declared vector register. -/
theorem keeps_comp {r : RegRef} {i : Fin 4} {s : Exec} {th : Thread} (hr : d.hasReg r = true)
    (ht : thread id s = .ok th) : Keeps d id (.reg r (some i)) s := by
  intro c
  cases c with
  | none => simp [Sem.keep]
  | some c =>
    by_cases h1 : r.type.selects i.val = true
    · simp only [Sem.keep, h1, ↓reduceDIte, keepIn, (thread?_of_thread ht).1, ↓reduceIte]
      exact run_keepExact r _ c hr ht
    · simp [Sem.keep, keepIn, h1, (thread?_of_thread ht).1]

/-- The bit bucket holds nothing, and asking it to is nothing. -/
theorem keeps_bucket (s : Exec) : Keeps d id .bucket s := by
  intro c
  cases c <;> simp [Sem.keep, keepIn]

/-- **A destination that can be written can keep a value once it is written.** -/
theorem Writes.keeps {t : DataType} {a : LAtom} {s : Exec} {fit : Fit}
    (h : Writes d id t a s fit) (v : BitVec t.width) : Keeps d id a (setDest id t a v s) := by
  cases a with
  | reg r c =>
    cases c with
    | none =>
      obtain ⟨_, _, hr, th, ht⟩ := h.reg_inv
      exact keeps_reg hr (thread_setDest_reg v ht)
    | some i =>
      obtain ⟨_, _, hr, th, ht⟩ := h.comp_inv
      exact keeps_comp hr (thread_setDest_comp v ht)
  | _ =>
    intro c
    cases c <;> simp [Sem.keep, keepIn]

/-- After a scalar register was made to hold a value, the thread is the old one with that
value kept. -/
theorem thread_keepIn_reg {r : RegRef} {c : Exact} {s : Exec} {th : Thread}
    (h1 : r.type.len = 1) (ht : thread id s = .ok th) :
    thread id (keepIn id (.reg r none) (some c) s) = .ok (th.keepExact r 0 c) := by
  obtain ⟨h2, h3⟩ := thread?_of_thread ht
  apply thread_of_thread?
  · simp only [keepIn, h2, h1, ↓reduceIte, setThread]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h2]; rfl)
  · simpa [Thread.keepExact] using h3

/-- **A register holds the value it was made to hold.** -/
theorem holds_keepIn_reg {r : RegRef} {c : Exact} {s : Exec} {th : Thread}
    (h1 : r.type.len = 1) (hr : d.hasReg r = true) (ht : thread id s = .ok th) :
    Holds d id (.reg r none) (keepIn id (.reg r none) (some c) s) (some c) := by
  have := holds_reg (d := d) (r := r) h1 hr (thread_keepIn_reg (r := r) (c := c) h1 ht)
  rwa [Thread.exactAt_keepExact_same _ _ _ _ (thread?_of_thread ht).2] at this

/-- **A write drops what the register held**: after it the register holds no exact
value. -/
theorem holds_setDest_reg {t : DataType} {r : RegRef} {s : Exec} {th : Thread}
    (v : BitVec t.width) (h1 : r.type.len = 1) (hr : d.hasReg r = true)
    (ht : thread id s = .ok th) :
    Holds d id (.reg r none) (setDest id t (.reg r none) v s) none := by
  have := holds_reg (d := d) (r := r) h1 hr (thread_setDest_reg (t := t) (r := r) v ht)
  rwa [Thread.exactAt_writeReg_same _ _ _ h1] at this

@[simp] theorem oracle_keepIn (a : LAtom) (c : Option Exact) (s : Exec) :
    (keepIn id a c s).oracle = s.oracle := by
  unfold keepIn; split
  · split <;> rfl
  · split <;> rfl
  · rfl

@[simp] theorem launch_keepIn (a : LAtom) (c : Option Exact) (s : Exec) :
    (keepIn id a c s).machine.launch = s.machine.launch := by
  unfold keepIn; split
  · split <;> simp [setThread]
  · split <;> simp [setThread]
  · rfl

/-- A thread that is running is still running after a destination was made to hold a
value. -/
theorem thread_keepIn {a : LAtom} (c : Option Exact) {s : Exec} {th : Thread}
    (ht : thread id s = .ok th) : ∃ th', thread id (keepIn id a c s) = .ok th' := by
  obtain ⟨h1, h2⟩ := thread?_of_thread ht
  have step : ∀ g : Frame → Frame,
      thread id (setThread id (th.modifyTop g) s) = .ok (th.modifyTop g) := fun g => by
    apply thread_of_thread?
    · simp only [setThread]
      exact Machine.thread?_setThread_same _ _ _ (by rw [h1]; rfl)
    · simpa using h2
  unfold keepIn
  split
  · next heq =>
    rw [h1] at heq; cases heq
    split
    · exact ⟨_, step _⟩
    · exact ⟨th, ht⟩
  · next heq =>
    rw [h1] at heq; cases heq
    split
    · exact ⟨_, step _⟩
    · exact ⟨th, ht⟩
  · exact ⟨th, ht⟩

/-! ## What the launch lists about the device -/

/-- **What follows a look at what the launch lists about the device behaves as it does
with what is listed.** -/
theorem behaves_accuracy_bind (name : String) (s : Exec) (f : Option Rat → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.accuracy name).bind f) s out ↔
      Behaves d id (f (s.machine.launch.accuracy.lookup name)) s out :=
  behaves_bind_of_ok ⟨admitted_accuracy name s, run_accuracy name s⟩ f out

/-! ## The assembler's choice -/

/-- **The assembler may choose among `cs` at the instruction thread `id` is at.** -/
def Allows (d : Decls) (id : ThreadId) (s : Exec) (cs : List Nat) : Prop :=
  run d id Sem.choices s = .ok (cs, s)

/-- They are what the launch lists for the position of the instruction, nothing if it
lists nothing. -/
theorem allows {s : Exec} {th : Thread} (ht : thread id s = .ok th) :
    Allows d id s
      ((th.top?.bind fun f => s.machine.launch.choices.lookup (f.func, f.pc)).getD []) :=
  run_choices ht

/-- **The assembler's choice at the instruction thread `id` is at is `k`**, every time,
and the oracle is not asked: the launch lists `k` alone there, or nothing and `k` is 0. -/
def Chooses (d : Decls) (id : ThreadId) (s : Exec) (k : Nat) : Prop :=
  run d id Sem.choice s = .ok (k, s)

theorem Chooses.behaves {s : Exec} {k : Nat} (h : Chooses d id s k) :
    Behaves d id Sem.choice s (.ok (k, s)) :=
  ⟨admitted_choice _, h⟩

/-- What follows the question behaves as it does with the choice. -/
theorem Chooses.behaves_bind {s : Exec} {k : Nat} (h : Chooses d id s k)
    (f : Nat → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id (Sem.choice.bind f) s out ↔ Behaves d id (f k) s out :=
  behaves_bind_of_ok h.behaves f out

/-- One choice listed is the choice. -/
theorem Allows.chooses {s : Exec} {k : Nat} (h : Allows d id s [k]) : Chooses d id s k := by
  unfold Chooses Sem.choice
  rw [run_bind_of_ok _ _ h]
  rfl

/-- Nothing listed is the choice 0. -/
theorem Allows.chooses_zero {s : Exec} (h : Allows d id s []) : Chooses d id s 0 := by
  unfold Chooses Sem.choice
  rw [run_bind_of_ok _ _ h]
  rfl

/-- A launch that lists no choice chooses 0 everywhere: nothing is fused. -/
theorem chooses_zero {s : Exec} {th : Thread} (ht : thread id s = .ok th)
    (h : s.machine.launch.choices = []) : Chooses d id s 0 := by
  have := allows (d := d) ht
  rw [h] at this
  exact Allows.chooses_zero (by simpa using this)

/-- **Several choices listed: the oracle says which, this time.** If the launch lists the
choices `cs`, at least two, and the next answer of the oracle is the place `i` in that
list, the choice is the one at that place, and the answer is used up. Every place is
permitted. -/
theorem Allows.behaves_choice {s s' : Exec} {cs : List Nat} (h : Allows d id s cs)
    (h2 : 2 ≤ cs.length) {i : (Code.below cs.length).type}
    (hask : ask (.below cs.length) s = .ok (i, s')) :
    Behaves d id Sem.choice s (.ok (cs.getD ((Code.below cs.length).toNat i) 0, s')) := by
  refine ⟨admitted_choice _, ?_⟩
  unfold Sem.choice
  rw [run_bind_of_ok _ _ h]
  match cs, h2, i, hask with
  | [], h2, _, _ => simp at h2
  | [_], h2, _, _ => simp at h2
  | a :: b :: rest, _, i, hask =>
    show run d id ((Sem.choose (.below (a :: b :: rest).length)).bind _) s = _
    rw [run_bind_of_ok _ _ (by rw [run_choose]; exact hask)]
    rfl

/-- What follows the question behaves as it does with the choice the oracle named. -/
theorem Allows.behaves_choice_bind {s s' : Exec} {cs : List Nat} (h : Allows d id s cs)
    (h2 : 2 ≤ cs.length) {i : (Code.below cs.length).type}
    (hask : ask (.below cs.length) s = .ok (i, s'))
    (f : Nat → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id (Sem.choice.bind f) s out ↔
      Behaves d id (f (cs.getD ((Code.below cs.length).toNat i) 0)) s' out :=
  behaves_bind_of_ok (h.behaves_choice h2 hask) f out

end Interp

/-! ## Where a step begins -/

namespace Interp

variable {d : Decls} {id id' : ThreadId}

theorem keepIn_enter (a : LAtom) (c : Option Exact) (s : Exec) :
    keepIn id a c (Step.enter id' s) = Step.enter id' (keepIn id a c s) := by
  unfold keepIn
  simp only [Step.thread?_enter]
  split
  · split <;> simp [Step.enter_setThread]
  · split <;> simp [Step.enter_setThread]
  · rfl

/-- An operand holds the same where the step begins. -/
theorem Holds.enter {a : LAtom} {s : Exec} {c : Option Exact} (h : Holds d id a s c) :
    Holds d id a (Step.enter id' s) c := by
  unfold Holds at h ⊢
  rw [Step.enters_exactAt a s, h]; rfl

/-- A destination that can keep a value can keep it where the step begins. -/
theorem Keeps.enter {a : LAtom} {s : Exec} (h : Keeps d id a s) :
    Keeps d id a (Step.enter id' s) := by
  intro c
  rw [Step.enters_keep a c s, h c, keepIn_enter]; rfl

/-- What the assembler may choose is the same where the step begins. -/
theorem Allows.enter {s : Exec} {cs : List Nat} (h : Allows d id s cs) :
    Allows d id (Step.enter id' s) cs := by
  unfold Allows at h ⊢
  rw [Step.enters_choices s, h]; rfl

/-- The assembler's choice is the same where the step begins. -/
theorem Chooses.enter {s : Exec} {k : Nat} (h : Chooses d id s k) :
    Chooses d id (Step.enter id' s) k := by
  unfold Chooses at h ⊢
  rw [Step.enters_choice s, h]; rfl

end Interp

end PTX
