module

public import Kernels.Dot.Basic

/-!
# The dot product, one thread: what is to be proved

`Correct` is the statement about the kernel of `Kernels/Dot/Basic.lean`. It is a
definition, and was fixed before the proof was written; the proof is `Dot.correct`
(`Kernels/Dot/Proof.lean`), a theorem of this type. The statement did not have to change
for it.

**What is given.** A launch of the kernel with one thread, in whatever layout, with
whatever the environment sets, and under any oracle:

* the arguments are three addresses `x`, `y`, `out` and a count `n`;
* global memory at the start holds `n` words at `x` and `n` words at `y`, each where a
  load can read it (`words?`): allocated, and at a multiple of four. They are `xs` and
  `ys`;
* the dot product of `xs` and `ys` as the kernel is to compute it has a value, `sum`
  (`ref`): no sum on the way is a NaN;
* `sum` can be stored at `out`: four bytes of a writable allocation, at a multiple of
  four. The memory with it stored is `g'`.

Nothing is asked about where the three ranges lie relative to each other. The cell at
`out` may be one of the elements: the kernel stores once, after the last load.

That the ranges of addresses do not wrap around is not asked either: memory at the start
of a launch lies below `2^64` (`Start.memOk`), so the elements do.

**What follows.** The launch ends: there is a schedule under which the thread returns
(`Run.Ends`). In the state it ends in, global memory is `g'`, the memory of the start with
`sum` stored at `out` and nothing else changed; constant memory is as it was; and no
answer of the oracle was used.

For one thread that is everything the launch can do: it ends in that state only, every
behaviour is a part of that run, and none fails (`Run.ends_unique`,
`Run.behaves_of_completes`, `Run.not_fails_of_ends`, with `Run.sole_of_init`);
`Dot.correct_all` says so for this kernel.

**Not covered.** A NaN on the way: the oracle chooses its bits, so the statement would be
that the cell holds some NaN; it is a statement of its own. How far `sum` is from the
exact dot product: that is over the reals (`Kernels/Reals`).
-/

@[expose] public section

namespace PTX.Kernels.Dot

/-- A value as an argument of a kernel: its bytes, least significant first. -/
def arg (k : Nat) (v : BitVec (8 * k)) : Array (BitVec 8) := (Mem.toBytes k v).toArray

/-- The `k` 32-bit words the memory holds from `addr` on, as loads read them. Nothing if
one of them cannot be loaded: bytes that are not allocated, or an address that is not a
multiple of four. -/
def words? (m : Mem) (addr k : Nat) : Option (List (BitVec 32)) :=
  (List.range k).mapM fun i => (m.load (addr + 4 * i) 4).toOption

/-- **The kernel computes the dot product.** For a launch with one thread whose arguments
are `x`, `y`, `out` and `n`: if memory holds the `n` words `xs` at `x` and `ys` at `y`,
their dot product as the kernel is to compute it is `sum`, and `sum` can be stored at
`out`, then the launch ends, with `sum` stored at `out` and global memory otherwise as it
was. -/
def Correct : Prop :=
  ∀ (l : Launch) (st : Start) (M : Machine) (oracle : List Nat)
    (x y out : BitVec 64) (n : BitVec 32) (xs ys : List (BitVec 32)) (sum : BitVec 32)
    (g' : Mem),
    Machine.init linked l st = some M →
    l.grid.count = 1 → l.block.count = 1 →
    st.args = [arg 8 x, arg 8 y, arg 8 out, arg 4 n] →
    words? st.global x.toNat n.toNat = some xs →
    words? st.global y.toNat n.toNat = some ys →
    ref xs ys = some sum →
    st.global.store out.toNat 4 sum = .ok g' →
    ∃ s', Run.Ends Instructions.semantics linked ⟨M, oracle⟩ s' ∧
      s'.machine.global = g' ∧ s'.machine.const = st.const ∧ s'.oracle = oracle

end PTX.Kernels.Dot
