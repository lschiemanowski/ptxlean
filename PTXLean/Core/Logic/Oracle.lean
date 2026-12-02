module

public import PTXLean.Core.Logic.Operand

/-!
# Logic: asking the oracle

An instruction asks the oracle where the spec leaves a result open (`Sem.choose`, with
what the answer must satisfy). A law about such an instruction has the answer as a
hypothesis: the oracle is part of the state, so from a state there is still one behaviour.

* `Interp.ask_cons`: how the oracle answers, from the answers that are left.
* `Interp.behaves_choose_bind`: what follows a question behaves as it does with the
  answer, from the state with that answer used up, if the answer is one the question
  permits.
* `Interp.not_behaves_choose_bind`: an answer the question does not permit is no
  behaviour, whatever follows. So a law need not say what a program does with a wrong
  answer; there is nothing to say.
* A destination that can be written can be written after the oracle was asked
  (`Writes.of_ask`): writing does not look at the answers that are left
  (`run_write_oracle`, `setDest_oracle`).

A run for which the oracle has no answer left is no behaviour either
(`Interp.not_behaves_of_noAnswer`).
-/

@[expose] public section

namespace PTX

namespace Interp

variable {α β : Type} {d : Decls} {id : ThreadId}

/-- An answer of the oracle that is one the question permits is a behaviour. -/
theorem behaves_choose {c : Code} {ok : c.type → Prop} {s s' : Exec} {x : c.type}
    (hask : ask c s = .ok (x, s')) (hok : ok x) :
    Behaves d id (Sem.choose c ok) s (.ok (x, s')) := by
  refine ⟨(admitted_choose c ok s).mpr fun x' s'' h => ?_, by rw [run_choose]; exact hask⟩
  rw [hask] at h
  cases h
  exact hok

/-- What follows a question behaves as it does with the answer, if the answer is one the
question permits. -/
theorem behaves_choose_bind {c : Code} {ok : c.type → Prop} {s s' : Exec} {x : c.type}
    (hask : ask c s = .ok (x, s')) (hok : ok x) (f : c.type → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.choose c ok).bind f) s out ↔ Behaves d id (f x) s' out :=
  behaves_bind_of_ok (behaves_choose hask hok) f out

/-- An answer the question does not permit is no behaviour, whatever follows. -/
theorem not_behaves_choose_bind {c : Code} {ok : c.type → Prop} {s s' : Exec} {x : c.type}
    (hask : ask c s = .ok (x, s')) (hok : ¬ ok x) (f : c.type → Prog Eff β)
    (out : Except Failure (β × Exec)) : ¬ Behaves d id ((Sem.choose c ok).bind f) s out := by
  rintro ⟨ha, -⟩
  exact hok ((admitted_choose c ok s).mp ((admitted_bind _ _ _).mp ha).1 x s' hask)

/-- The oracle answers or has no answer; it does not fail. -/
theorem ask_ne_failed (c : Code) (s : Exec) (f : Failure) : ask c s ≠ .error (.failed f) := by
  unfold ask
  split
  · exact fun h => by cases h
  · split <;> exact fun h => by cases h

/-- An answer is the next number of the oracle, read as a value of the type asked for;
the state afterwards has that number used up. -/
theorem ask_inv {c : Code} {s s' : Exec} {x : c.type} (h : ask c s = .ok (x, s')) :
    ∃ n rest, s.oracle = n :: rest ∧ c.ofNat? n = some x ∧ s' = { s with oracle := rest } := by
  unfold ask at h
  split at h
  · cases h
  · next n rest ho =>
    split at h
    · next y hy => cases h; exact ⟨n, rest, ho, hy, rfl⟩
    · cases h

/-- **Whatever follows a question behaves from an answer the question permits**: a
behaviour of a program that begins with a question, with any outcome, is a behaviour of
what follows with an answer the oracle gave and the question permits. -/
theorem behaves_choose_bind_inv {c : Code} {ok : c.type → Prop} {s : Exec}
    (f : c.type → Prog Eff β) {out : Except Failure (β × Exec)}
    (h : Behaves d id ((Sem.choose c ok).bind f) s out) :
    ∃ x s', ask c s = .ok (x, s') ∧ ok x ∧ Behaves d id (f x) s' out := by
  rcases (behaves_bind _ _ _ _).mp h with ⟨x, s', h1, h2⟩ | ⟨e, h1, _⟩
  · have hask : ask c s = .ok (x, s') := by
      have := h1.2
      rw [run_choose] at this
      exact this
    exact ⟨x, s', hask, (admitted_choose c ok s).mp h1.1 x s' hask, h2⟩
  · have := h1.2
    rw [run_choose] at this
    exact absurd this (ask_ne_failed c s e)

/-- How the oracle answers: its next answer, read as a value of the type asked for, and
the state with that answer used up. -/
theorem ask_cons {c : Code} {s : Exec} {n : Nat} {rest : List Nat} {x : c.type}
    (ho : s.oracle = n :: rest) (hx : c.ofNat? n = some x) :
    ask c s = .ok (x, { s with oracle := rest }) := by
  unfold ask
  simp [ho, hx]

/-- The state an answer leaves is the state before, with one answer less. -/
theorem ask_eq {c : Code} {s s' : Exec} {x : c.type} (h : ask c s = .ok (x, s')) :
    s' = { s with oracle := s'.oracle } := by
  unfold ask at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

/-- Writing to a destination does not look at the answers of the oracle. -/
theorem run_write_oracle (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit) (s : Exec)
    (o : List Nat) :
    run d id (Sem.write t a v fit) { s with oracle := o } =
      (run d id (Sem.write t a v fit) s).map fun r => (r.1, { r.2 with oracle := o }) := by
  unfold Sem.write
  split
  · split
    · rw [Sem.writeReg, run_perform, run_perform]
      simp only [handle]
      split
      · show (thread id s).bind _ = _
        cases thread id s <;> rfl
      · rfl
    · unfold Sem.unsupported; rw [run_fail, run_fail]; rfl
  · split
    · rw [Sem.writeComp, run_perform, run_perform]
      simp only [handle]
      split
      · show (thread id s).bind _ = _
        cases thread id s <;> rfl
      · rfl
    · unfold Sem.unsupported; rw [run_fail, run_fail]; rfl
  · rfl
  · unfold Sem.unsupported; rw [run_fail, run_fail]; rfl

theorem setDest_oracle (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) (o : List Nat) :
    setDest id t a v { s with oracle := o } = { setDest id t a v s with oracle := o } := by
  cases hth : s.machine.thread? id with
  | none =>
    cases a with
    | reg r c => cases c <;> simp [setDest, hth]
    | _ => simp [setDest]
  | some th =>
    cases a with
    | reg r c => cases c <;> simp [setDest, hth, setThread]
    | _ => simp [setDest]

/-- A destination that can be written can be written whatever answers the oracle has
left. -/
theorem Writes.withOracle {t : DataType} {a : LAtom} {s : Exec} {fit : Fit}
    (h : Writes d id t a s fit) (o : List Nat) : Writes d id t a { s with oracle := o } fit := by
  intro v
  rw [run_write_oracle, h v]
  show Except.ok ((), { setDest id t a v s with oracle := o }) = _
  rw [← setDest_oracle]

/-- A destination that can be written can be written after the oracle was asked. -/
theorem Writes.of_ask {t : DataType} {a : LAtom} {s s' : Exec} {fit : Fit} {c : Code}
    {x : c.type} (h : Writes d id t a s fit) (hask : ask c s = .ok (x, s')) :
    Writes d id t a s' fit := by
  rw [ask_eq hask]
  exact h.withOracle _

end Interp

end PTX
