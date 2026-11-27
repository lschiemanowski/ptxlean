module

/-!
# Effect programs: definitions

A **program over an effect type `E`** is a result, or one effect and what to do with its
answer. `E ι` is the type of the effects whose answer has type `ι`, so the answer type
depends on the effect. Nothing here knows about PTX.

A program says what is asked of the world, in which order, and how the answers are used.
It does not say what the answers are. That is the business of a **handler**, which
answers each effect in a monad, and of a **reading**, which applies a handler to a whole
program:

* `Prog.run`: answer every effect in a monad `M`. With a state monad this executes the
  program; with a monad that can fail it also says where execution stops.
* `Prog.log`: the same execution against a state that can fail, with a **record**: the
  effects that were performed, in order, each with the answer it got, up to and including
  one that failed. It takes the handler `run` takes, and its result is the result of
  `run` (`Prog.log_run`). The record is how a run is inspected, and how conditions on
  answers are stated.

The record is that of one run. A continuation is a Lean function, so a program cannot be
analysed without running it, and what it performs can depend on every answer before. A
claim about all runs, such as "it writes only its destination", is a test over chosen
states, or a proof.

`Prog E` is a monad, so programs are written in `do` notation, and `Prog.perform e` is the
program that performs one effect and returns its answer.

There is no separate relational reading. The kernel executes a program against a machine
and an oracle, and "the program may do this" means "for some oracle"
(`docs/design.md`, 8.4).
-/

@[expose] public section

namespace PTX

universe v

/-- A program over an effect type `E` with result type `α`. -/
inductive Prog (E : Type → Type) (α : Type) : Type 1 where
  /-- Finish with a result. -/
  | pure (a : α) : Prog E α
  /-- Perform the effect `e` and continue with `k` applied to its answer. -/
  | step {ι : Type} (e : E ι) (k : ι → Prog E α) : Prog E α

namespace Prog

variable {E : Type → Type} {α β : Type}

/-- Run `p`, then `f` on its result. -/
def bind : Prog E α → (α → Prog E β) → Prog E β
  | .pure a, f   => f a
  | .step e k, f => .step e fun x => (k x).bind f

instance : Monad (Prog E) where
  pure := Prog.pure
  bind := Prog.bind

/-- Perform one effect and return its answer. -/
def perform {ι : Type} (e : E ι) : Prog E ι := .step e .pure

/-- Answer every effect in the monad `M`, by `h`. -/
def run {M : Type → Type v} [Monad M] (h : {ι : Type} → E ι → M ι) : Prog E α → M α
  | .pure a   => Pure.pure a
  | .step e k => h e >>= fun x => (k x).run h

/-- One effect that a program performed, and the answer it got, if it got one. -/
structure Performed (E : Type → Type) : Type 1 where
  {ι : Type}
  effect : E ι
  answer : Option ι

/-- Run a program from the state `s` with the handler `h`, as `run` does, and record the
effects performed, in order, with their answers. An effect that fails is recorded without
an answer and ends the run. -/
def log {σ ε : Type} (h : {ι : Type} → E ι → StateT σ (Except ε) ι) :
    Prog E α → σ → List (Performed E) × Except ε (α × σ)
  | .pure a, s   => ([], .ok (a, s))
  | .step e k, s =>
    match h e s with
    | .ok (x, s') => (⟨e, some x⟩ :: ((k x).log h s').1, ((k x).log h s').2)
    | .error err  => ([⟨e, none⟩], .error err)

end Prog

end PTX
