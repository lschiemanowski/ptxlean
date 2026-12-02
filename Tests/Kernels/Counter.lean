module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels

/-!
# The counter kernel, run in the model

`Counter.counts` (`Kernels/Counter/Proof.lean`) is about every launch of the kernel and
every schedule. These examples run launches that can be evaluated, under a few schedules:
what the theorem asks for holds of them, and the word ends as the theorem says. They also
show what the model does where something the theorem asks for is missing. At the end the
theorem is applied to one of them.

The same kernel, with a store of what each thread got back, runs on an RTX 5090 in
`scripts/probes/atom.py` (`counter`, `ctas`).
-/

@[expose] public section

namespace PTX.Tests.Kernels.Counter

open PTX.Kernels.Counter PTX.Kernels.Counter.Example
open PTX.Instructions (semantics)

/-- The word, between two others that must stay as they are. -/
def g : Mem := (memory 0x200000 [0xaaaaaaaa, 7, 0xbbbbbbbb]).get (by decide +kernel)
def w : BitVec 64 := 0x200004

/-- Thread `t` of CTA `c`. -/
def th (c t : Nat) : ThreadId := ⟨c, t⟩

/-- The six threads of two CTAs of three. -/
def six : List ThreadId := [th 0 0, th 0 1, th 0 2, th 1 0, th 1 1, th 1 2]

/-- Each thread of a list takes `k` steps, one thread after the other. -/
def each (k : Nat) (l : List ThreadId) : List ThreadId := l.flatMap (List.replicate k)

/-- A schedule `k` times over: the threads in turns. -/
def turns (k : Nat) (l : List ThreadId) : List ThreadId := (List.replicate k l).flatten

/-- Why the run stopped, if it did. -/
def stop (r : Option (Except Stop Exec)) : Option Stop :=
  r.bind fun x => match x with | .error e => some e | .ok _ => none

/-- The three words of the allocation after a run. -/
def words (ids : List ThreadId) : Option (List (Option (BitVec 32))) :=
  ((run 2 3 ids g w).bind (·.toOption)).map fun s =>
    [0x200000, 0x200004, 0x200008].map fun a => (s.machine.global.load a 4).toOption

/-! ## The kernel -/

-- Five instructions.
example : linked.funcs.map (fun f => (f.name, f.body.map (·.length))) = [("count", some 5)] := by
  decide +kernel

-- The threads of a launch of two CTAs of three threads, what each adds, and the sum.
example : threads (launch 2 3) = six := by decide +kernel
example : (threads (launch 2 3)).map (addend (launch 2 3)) = [1, 2, 3, 1, 2, 3] := by
  decide +kernel
example : total (addend (launch 2 3)) (threads (launch 2 3)) = 12 := by decide +kernel

/-! ## Launches

Two CTAs of three threads: the word is 7 and ends as 19, in every order tried. -/

-- one thread after the other, each to its end
example : outcome 2 3 (each 5 six) g w = some (true, some 19) := by decide +kernel
-- in turns: all load the address, then all read `%tid.x`, and so on
example : outcome 2 3 (turns 5 six) g w = some (true, some 19) := by decide +kernel
-- thread 2 of CTA 1 has added and returned before any other has loaded the address; the
-- others then go in turns, the other way round
example : outcome 2 3 (List.replicate 5 (th 1 2) ++ turns 5 [th 1 1, th 1 0, th 0 2, th 0 1, th 0 0])
    g w = some (true, some 19) := by decide +kernel
-- on the way: nothing is added before a thread's fourth step, and all is by the fourth
-- step of the last; the threads have not returned
example : (outcome 2 3 (turns 3 six) g w, outcome 2 3 (turns 3 six ++ [th 0 2, th 1 1]) g w,
    outcome 2 3 (turns 4 six) g w)
    = (some (false, some 7), some (false, some 12), some (false, some 19)) := by decide +kernel
-- the words beside it are as they were
example : words (turns 5 six) = some [some 0xaaaaaaaa, some 19, some 0xbbbbbbbb] := by
  decide +kernel
-- one thread, and 64: 7 + 1, and 7 + 64 * 65 / 2
example : (outcome 1 1 (each 5 [th 0 0]) g w,
    outcome 1 64 (each 5 ((List.range 64).map (th 0))) g w)
    = (some (true, some 8), some (true, some 2087)) := by decide +kernel

/-! ## The trace

The additions of two threads to one word are not ordered by anything, so the trace of the
counter is not synchronized (`Trace.Synchronized`, the premise of assumption A1). It has
no data race in the sense of the spec (8.7.1, `Trace.RaceFree`): the two operations of
one `atom.add` and those of another are morally strong relative to each other. That the
counter comes out right all the same is what `counts` proves of the model. -/

-- synchronized, race free
example : (machine? 2 3 g w).map (fun M =>
      let tr := Trace.ofRun semantics linked (turns 5 six) ⟨M, []⟩
      (Trace.synchronized tr, Trace.raceFree tr))
    = some (false, true) := by decide +kernel

/-! ## Without what the theorem asks for -/

-- an address that is not a multiple of four: the `atom.add` of the first thread to come
-- to it is undefined
example : stop (run 2 3 (List.replicate 4 (th 0 0)) g 0x200006)
    = some (.failed (.undefined (.fault .global (.misaligned 0x200006 4)))) := by decide +kernel
-- an address where nothing is allocated
example : stop (run 2 3 (List.replicate 4 (th 0 0)) g 0x300000)
    = some (.failed (.undefined (.fault .global (.unmapped 0x300000 4)))) := by decide +kernel

/-! ## The theorem, applied -/

def M : Machine := (machine? 2 3 g w).get (by decide +kernel)

theorem hinit : Machine.init linked (launch 2 3) (start 2 3 g w) = some M :=
  (Option.some_get _).symm

theorem ok_of_toOption {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) :
    x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok v => simp only [Except.toOption, Option.some.injEq] at h; rw [h]

theorem ok_of_isSome {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok v => exact ⟨v, rfl⟩

/-- Every behaviour of this launch is without a failure and, when all six threads have
returned, has 19 in the word; and it can end. -/
example : (∀ ids out, Run.Behaves semantics linked ids ⟨M, []⟩ out → ∃ s', out = .ok s' ∧
      (s'.machine.done = true → s'.machine.global.load w.toNat 4 = .ok 19)) ∧
    ∃ s', Run.Ends semantics linked ⟨M, []⟩ s' :=
  counts (v0 := 7) [] hinit rfl
    (ok_of_toOption (by decide +kernel : (g.load w.toNat 4).toOption = some 7))
    (ok_of_isSome (by decide +kernel : (g.store w.toNat 4 7).toOption.isSome = true))

end PTX.Tests.Kernels.Counter
