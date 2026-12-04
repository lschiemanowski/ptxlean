module

public import Kernels.Dot.Proof

/-!
# The dot product, one thread: in the form of `Trust`

What `Dot.correct` gives, in the form a theorem about a kernel is to have (`Trust.Meets`,
`PTXLean/Core/Trust/Basic.lean`): the contract as a precondition `Given` and a
postcondition `Promised`, and `runs : Trust.Runs semantics linked Given Promised`, the
part of the form that is about what the runs do.

It is not the same statement. The form adds that no behaviour fails and that every
behaviour can be finished, which `Dot.correct_all` has in other words. And it says less
in two points: `Dot.correct` has the launch end under the oracle it was given, where the
form has it end under some oracle; and it has the oracle untouched at the end, which a
postcondition on the machine cannot say. Both are particular to a kernel that asks the
oracle nothing.

**Not proved: the other two parts.** `Trust.Traces`: that the trace of every run is
synchronized and uniform. The kernel has one thread and no aligned instruction, so there
is nothing to order and nothing to compare; but that every memory operation of the trace
is by the thread itself and none by an asynchronous copy is a fact about the programs of
its instructions, which no theorem states yet. It is checked by evaluation on launches
(`Tests/Kernels/Dot.lean`). And `Trust.Settles`: that no `mbarrier` object has a signal
pending at the end; the kernel has no such object, which is a fact of the same kind. So
there is no `Instructions.Meets` for this kernel yet.
-/

@[expose] public section

namespace PTX.Kernels.Dot

open PTX.Instructions (semantics)

/-- **What is asked of the launch**: one thread, and for some addresses `x`, `y`, `out`
and a count `n` as arguments, the conditions of `Correct`. -/
def Given (l : Launch) (st : Start) : Prop :=
  l.grid.count = 1 ∧ l.block.count = 1 ∧
    ∃ (x y out : BitVec 64) (n : BitVec 32) (xs ys : List (BitVec 32)) (sum : BitVec 32)
      (g' : Mem),
      st.args = [arg 8 x, arg 8 y, arg 8 out, arg 4 n] ∧
      words? st.global x.toNat n.toNat = some xs ∧
      words? st.global y.toNat n.toNat = some ys ∧
      ref xs ys = some sum ∧ st.global.store out.toNat 4 sum = .ok g'

/-- **What holds at the end**: whichever `x`, `y`, `out`, `n`, arrays and sum the
conditions hold for, global memory is the memory at the start with the sum stored at
`out`, and constant memory is as it was. -/
def Promised (_ : Launch) (st : Start) (M : Machine) : Prop :=
  ∀ (x y out : BitVec 64) (n : BitVec 32) (xs ys : List (BitVec 32)) (sum : BitVec 32)
    (g' : Mem),
    st.args = [arg 8 x, arg 8 y, arg 8 out, arg 4 n] →
    words? st.global x.toNat n.toNat = some xs →
    words? st.global y.toNat n.toNat = some ys →
    ref xs ys = some sum → st.global.store out.toNat 4 sum = .ok g' →
    M.global = g' ∧ M.const = st.const

/-- **What the runs of the kernel do**: no run fails, the sum is stored when the thread
has returned, and every run can be finished. -/
theorem runs : Trust.Runs semantics linked Given Promised := by
  apply Trust.runs_of_sole (id := ⟨0, 0⟩)
  rintro l st M hb ⟨hg, hbl, x, y, out, n, xs, ys, sum, g', hargs, hxs, hys, href, hstore⟩
  refine ⟨Run.sole_of_init hb.init hg hbl, fun oracle => ?_⟩
  obtain ⟨s', hends, _, _, _⟩ :=
    correct l st M oracle x y out n xs ys sum g' hb.init hg hbl hargs hxs hys href hstore
  refine ⟨s', hends, ?_⟩
  intro x' y' out' n' xs' ys' sum' g'' hargs' hxs' hys' href' hstore'
  obtain ⟨s'', hends', h1, h2, _⟩ :=
    correct l st M oracle x' y' out' n' xs' ys' sum' g'' hb.init hg hbl hargs' hxs' hys' href'
      hstore'
  cases Run.ends_unique (Run.sole_of_init hb.init hg hbl) hends hends'
  exact ⟨h1, h2⟩

end PTX.Kernels.Dot
