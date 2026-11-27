module

public import PTXLean.Core.Prog.Basic

/-!
# Effect programs: laws

* `Prog.pure_bind`, `Prog.bind_pure`, `Prog.bind_assoc`: `Prog E` is a lawful monad, so
  `do` blocks can be rearranged as usual.
* `Prog.run_pure`, `Prog.run_perform`, `Prog.run_bind`: a reading in a lawful monad maps
  the structure of a program to that of the monad. Running `p >>= f` is running `p` and
  then `f`.
* `Prog.log_pure`, `Prog.log_perform`, `Prog.log_bind`: the effects of `p >>= f` are those
  of `p` followed by those of `f`, if `p` gets that far.
* `Prog.log_run`: recording does not change the run. The result of `log` is the result of
  `run` with the same handler.
* `Prog.run_step_apply`, `Prog.run_bind_apply`: a run against a state that can fail,
  written out: where one part ends the next begins, and a failure ends the run.
* `Prog.run_rel`: what the handler preserves at every effect, every program preserves.
-/

@[expose] public section

namespace PTX

universe v

namespace Prog

variable {E : Type → Type} {α β γ : Type}

@[simp] theorem pure_bind (a : α) (f : α → Prog E β) : (Prog.pure a).bind f = f a := rfl

@[simp] theorem step_bind {ι : Type} (e : E ι) (k : ι → Prog E α) (f : α → Prog E β) :
    (Prog.step e k).bind f = .step e fun x => (k x).bind f := rfl

@[simp] theorem bind_pure (p : Prog E α) : p.bind .pure = p := by
  induction p with
  | pure a => rfl
  | step e k ih => simp only [step_bind, ih]

theorem bind_assoc (p : Prog E α) (f : α → Prog E β) (g : β → Prog E γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | pure a => rfl
  | step e k ih => simp only [step_bind, ih]

instance : LawfulMonad (Prog E) := LawfulMonad.mk'
  (id_map := fun p => bind_pure p)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun p f g => bind_assoc p f g)

@[simp] theorem pure_eq (a : α) : (Pure.pure a : Prog E α) = Prog.pure a := rfl

@[simp] theorem bind_eq (p : Prog E α) (f : α → Prog E β) : p >>= f = p.bind f := rfl

@[simp] theorem perform_bind {ι : Type} (e : E ι) (f : ι → Prog E α) :
    (perform e).bind f = .step e f := rfl

section run

variable {M : Type → Type v} [Monad M] (h : {ι : Type} → E ι → M ι)

@[simp] theorem run_pure (a : α) : (Prog.pure a : Prog E α).run h = Pure.pure a := rfl

@[simp] theorem run_step {ι : Type} (e : E ι) (k : ι → Prog E α) :
    (Prog.step e k).run h = h e >>= fun x => (k x).run h := rfl

/-- Performing one effect is answering it. -/
@[simp] theorem run_perform [LawfulMonad M] {ι : Type} (e : E ι) : (perform e).run h = h e := by
  simp [perform]

/-- Running `p` and then `f` is running `p`, then running `f` on its result. -/
theorem run_bind [LawfulMonad M] (p : Prog E α) (f : α → Prog E β) :
    (p.bind f).run h = p.run h >>= fun a => (f a).run h := by
  induction p with
  | pure a => simp
  | step e k ih => simp [ih]

end run

section log

variable {σ ε : Type} (h : {ι : Type} → E ι → StateT σ (Except ε) ι)

@[simp] theorem log_pure (a : α) (s : σ) :
    (Prog.pure a : Prog E α).log h s = ([], .ok (a, s)) := rfl

theorem log_step_ok {ι : Type} (e : E ι) (k : ι → Prog E α) {s s' : σ} {x : ι}
    (hx : h e s = .ok (x, s')) :
    (Prog.step e k).log h s = (⟨e, some x⟩ :: ((k x).log h s').1, ((k x).log h s').2) := by
  rw [log]; simp only [hx]

theorem log_step_error {ι : Type} (e : E ι) (k : ι → Prog E α) {s : σ} {err : ε}
    (hx : h e s = .error err) :
    (Prog.step e k).log h s = ([⟨e, none⟩], .error err) := by
  rw [log]; simp only [hx]

/-- One effect is performed, and its answer is the result. -/
theorem log_perform {ι : Type} (e : E ι) (s : σ) :
    (perform e).log h s = ([⟨e, (h e s).toOption.map (·.1)⟩], h e s) := by
  unfold perform
  cases hx : h e s with
  | error err => rw [log_step_error h e _ hx]; rfl
  | ok r => obtain ⟨x, s'⟩ := r; rw [log_step_ok h e _ hx]; rfl

/-- The effects of `p` and then `f` are those of `p` followed by those of `f`; if `p` stops
at an effect that fails, they are those of `p`. -/
theorem log_bind (p : Prog E α) (f : α → Prog E β) (s : σ) :
    (p.bind f).log h s =
      match (p.log h s).2 with
      | .ok (a, s') => ((p.log h s).1 ++ ((f a).log h s').1, ((f a).log h s').2)
      | .error err  => ((p.log h s).1, .error err) := by
  induction p generalizing s with
  | pure a => simp
  | step e k ih =>
    rw [step_bind]
    cases hx : h e s with
    | error err => rw [log_step_error h e _ hx, log_step_error h e _ hx]
    | ok r =>
      obtain ⟨x, s'⟩ := r
      rw [log_step_ok h e _ hx, log_step_ok h e _ hx, ih]
      split <;> simp_all

/-- A run with a state that can fail, one effect at a time: the handler answers the
effect, and the run goes on from the state it gives, or stops where it fails. -/
theorem run_step_apply {ι : Type} (e : E ι) (k : ι → Prog E α) (s : σ) :
    (Prog.step e k).run h s =
      match h e s with
      | .ok (x, s') => (k x).run h s'
      | .error err  => .error err := by
  rw [run_step]
  show (h e s >>= fun r => (k r.1).run h r.2) = _
  cases h e s with
  | error err => rfl
  | ok r => rfl

/-- Performing one effect from a state is answering it there. -/
theorem run_perform_apply {ι : Type} (e : E ι) (s : σ) : (perform e).run h s = h e s := by
  unfold perform
  rw [run_step_apply]
  cases h e s with
  | error err => rfl
  | ok r => rfl

/-- Running `p` and then `f`, from a state: `f` starts where `p` ends. -/
theorem run_bind_apply (p : Prog E α) (f : α → Prog E β) (s : σ) :
    (p.bind f).run h s =
      match p.run h s with
      | .ok (a, s') => (f a).run h s'
      | .error err  => .error err := by
  induction p generalizing s with
  | pure a => rfl
  | step e k ih =>
    rw [step_bind, run_step_apply, run_step_apply]
    cases h e s with
    | error err => rfl
    | ok r => obtain ⟨x, s'⟩ := r; exact ih x s'

/-- Recording does not change the run. -/
theorem log_run (p : Prog E α) (s : σ) : (p.log h s).2 = p.run h s := by
  induction p generalizing s with
  | pure a => rfl
  | step e k ih =>
    rw [run_step_apply]
    cases hx : h e s with
    | error err => rw [log_step_error h e _ hx]
    | ok r =>
      obtain ⟨x, s'⟩ := r
      rw [log_step_ok h e _ hx, ih]

/-- A relation between states that every state has to itself, that is transitive, and that
holds from a state to the one the handler gives for any effect, holds from the start of a
run to its end. This is how a property of the handler becomes a property of every
program. -/
theorem run_rel (R : σ → σ → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ {ι : Type} (e : E ι) {s s' : σ} {x : ι}, h e s = .ok (x, s') → R s s')
    (p : Prog E α) {s s' : σ} {a : α} (hr : p.run h s = .ok (a, s')) : R s s' := by
  induction p generalizing s with
  | pure b =>
    have : s = s' := by
      have h2 : (Except.ok (b, s) : Except ε (α × σ)) = .ok (a, s') := hr
      cases h2; rfl
    exact this ▸ refl s
  | step e k ih =>
    rw [run_step_apply] at hr
    cases hx : h e s with
    | error err => rw [hx] at hr; cases hr
    | ok r =>
      obtain ⟨x, s1⟩ := r
      rw [hx] at hr
      exact trans (step e hx) (ih x hr)

end log

end Prog

end PTX
