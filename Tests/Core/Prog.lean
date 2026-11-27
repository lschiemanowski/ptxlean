module

import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Prog`

A toy effect type with a counter that can be read and set, and an effect that stops. The
readings of a program over it: run against a state, and the same run with a record.
-/

namespace PTX.Tests.Prog

/-- Read the counter, set it, or stop. -/
inductive Toy : Type → Type where
  | get : Toy Nat
  | put (n : Nat) : Toy Unit
  | stop : Toy Empty

/-- Return the counter and add one to it. -/
def incr : Prog Toy Nat := do
  let n ← .perform .get
  .perform (.put (n + 1))
  pure n

/-- Stop if the counter is above `limit`. -/
def guard (limit : Nat) : Prog Toy Unit := do
  let n ← .perform .get
  if n > limit then .step .stop Empty.elim else pure ()

/-- What the effects do to a counter; `stop` fails. -/
def handle {ι : Type} : Toy ι → StateT Nat (Except Unit) ι
  | .get   => get
  | .put n => set n
  | .stop  => fun _ => .error ()

/-- The result and the counter after running a program from a counter. -/
def exec {α : Type} (p : Prog Toy α) (start : Nat) : Option (α × Nat) :=
  (p.run handle start).toOption

example : exec incr 5 = some (5, 6) := by decide +kernel
-- Programs compose in `do` notation: the second sees what the first did.
example : exec (do let a ← incr; let b ← incr; pure (a + b)) 5 = some (11, 7) := by
  decide +kernel
-- A program that stops has no result, and nothing after the stop happens.
example : exec (guard 3) 3 = some ((), 3) := by decide +kernel
example : exec (guard 3) 4 = none := by decide +kernel
example : exec (do let _ ← incr; guard 3; incr) 3 = none := by decide +kernel

/-! ### Recording what a program does -/

/-- An effect by name, with the number it puts or the number it got. -/
def describe : Prog.Performed Toy → String × Nat
  | ⟨.get, n⟩   => ("get", n.getD 0)
  | ⟨.put n, _⟩ => ("put", n)
  | ⟨.stop, _⟩  => ("stop", 0)

/-- The effects a program performs when run from a counter, and what `exec` gives. -/
def recorded {α : Type} (p : Prog Toy α) (start : Nat) :
    List (String × Nat) × Option (α × Nat) :=
  ((p.log handle start).1.map describe, (p.log handle start).2.toOption)

example : recorded incr 7 = ([("get", 7), ("put", 8)], some (7, 8)) := by decide +kernel
-- The record is that of the run: the second `get` sees what the first `put` did.
example : recorded (do let _ ← incr; incr) 7
    = ([("get", 7), ("put", 8), ("get", 8), ("put", 9)], some (8, 9)) := by decide +kernel
-- The effect that fails is the last one recorded, without an answer.
example : recorded (do let _ ← incr; guard 7; incr) 7
    = ([("get", 7), ("put", 8), ("get", 8), ("stop", 0)], none) := by decide +kernel
example : recorded (pure 3 : Prog Toy Nat) 7 = ([], some (3, 7)) := by decide +kernel

/-- Read the counter, add one to it, read it again, and write 99 if it changed. -/
def changed : Prog Toy Bool := do
  let a ← .perform .get
  .perform (.put (a + 1))
  let b ← .perform .get
  if a != b then .perform (.put 99)
  pure (a != b)

-- What a program performs can depend on what it did before. The record shows the write
-- that a rule giving the same answer to both reads would never reach.
example : recorded changed 5
    = ([("get", 5), ("put", 6), ("get", 6), ("put", 99)], some (true, 99)) := by decide +kernel
-- Recording does not change the run (`Prog.log_run`).
example : (recorded changed 5).2 = exec changed 5 := by decide +kernel

end PTX.Tests.Prog
