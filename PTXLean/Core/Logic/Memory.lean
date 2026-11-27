module

public import PTXLean.Core.Logic.Operand

/-!
# Logic: memory

What a law about an instruction that loads or stores is stated and proved with, in the way
of `Logic/Operand.lean`.

* `Interp.Loads d id acc t addr s v`: thread `id` loads the value `v` of type `t` from the
  address `addr`, with the access `acc` (the state space the instruction names, and the
  variable if it names one). `loads_of_mem` gives it from the memory: the thread has
  memory for the state space the address is in, the bytes lie inside the variable if the
  access names one, and the memory has them.
* `Interp.Stores d id acc t addr s` and `Interp.storeAt id acc t addr v s`: the store is
  possible, and the state afterwards. `stores_of_mem` gives it from the memory: the
  address is aligned and in a writable region. `storeAt` makes the checks of the
  handler, so it is the state after the store when the store ends and the state as it
  was when it does not (`run_store_eq`); an access that leaves the variable it names
  changes nothing.
* `Loads.behaves_bind`, `Stores.behaves_bind`: what follows a load behaves as it does with
  the value loaded, and what follows a store as it does from the state `storeAt` gives.
* A store leaves the answers of the oracle and the launch as they are, and the thread
  running (`oracle_storeAt`, `launch_storeAt`, `thread_storeAt`).

Not here: the laws that say when an access is undefined (a fault, a misaligned address,
an access outside the variable it names); that a value stored is the value loaded
afterwards, which `Mem.load_store_same` says of the memory and a rule for sequences of
steps will say of the machine; atomic accesses and accesses with an ordering.
-/

@[expose] public section

namespace PTX

namespace Interp

variable {α β : Type} {d : Decls} {id : ThreadId}

/-! ## Loading -/

/-- **Thread `id` loads `v`**, a value of type `t`, from the address `addr`: `Sem.load` ends
with `v` and leaves the state as it is. -/
def Loads (d : Decls) (id : ThreadId) (acc : Access) (t : DataType) (addr : Nat) (s : Exec)
    (v : BitVec t.width) : Prop :=
  run d id (Sem.load acc t addr) s = .ok (v, s)

theorem Loads.behaves {acc : Access} {t : DataType} {addr : Nat} {s : Exec} {v : BitVec t.width}
    (h : Loads d id acc t addr s v) : Behaves d id (Sem.load acc t addr) s (.ok (v, s)) :=
  ⟨admitted_load _ _ _ _, h⟩

/-- What follows a load behaves as it does with the value loaded. -/
theorem Loads.behaves_bind {acc : Access} {t : DataType} {addr : Nat} {s : Exec}
    {v : BitVec t.width} (h : Loads d id acc t addr s v) (f : BitVec t.width → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.load acc t addr).bind f) s out ↔ Behaves d id (f v) s out :=
  behaves_bind_of_ok h.behaves f out

/-- A load from memory the thread has, inside the variable the access names if it names
one: the bytes there, as a value of the type. -/
theorem loads_of_mem {acc : Access} {t : DataType} {addr : Nat} {s : Exec} {th : Thread}
    {mem : Mem} {bytes : BitVec (8 * (t.width / 8))} (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (t.width / 8) = true)
    (hl : mem.load (locate acc addr s).2 (t.width / 8) = .ok bytes) :
    Loads d id acc t addr s (bytes.setWidth t.width) := by
  unfold Loads Sem.load
  rw [run_bind_of_ok _ _ (a := bytes) (s' := s) (by rw [run_load acc addr _ ht hm hw, hl])]
  rfl

/-! ## Storing -/

/-- **The state after thread `id` stored `v`**, a value of type `t`, at the address `addr`.
It is the state the handler gives when the store ends, and the state as it is whenever
the handler stops: the thread is not running, it has no memory for the state space, the
access leaves the variable it names, or the memory refuses the store (`run_store_eq`). -/
def storeAt (id : ThreadId) (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : Exec :=
  match thread id s, s.machine.mem? id (locate acc addr s).1 with
  | .ok _, some mem =>
    if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (t.width / 8) then
      match mem.store (locate acc addr s).2 (t.width / 8) (v.setWidth _) with
      | .ok mem' => { s with machine := s.machine.setMem id (locate acc addr s).1 mem' }
      | .error _ => s
    else s
  | _, _ => s

/-- **`storeAt` is what the handler does**: a store ends in the state `storeAt` gives, or
it stops and `storeAt` is the state as it was. -/
theorem run_store_eq (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) :
    run d id (Sem.store acc t addr v) s = .ok ((), storeAt id acc t addr v s) ∨
      ∃ e, run d id (Sem.store acc t addr v) s = .error e ∧ storeAt id acc t addr v s = s := by
  unfold Sem.store storeAt
  rw [run_perform]
  simp only [handle]
  cases thread id s with
  | error e => exact .inr ⟨e, rfl, rfl⟩
  | ok th =>
    simp only [Except.bind]
    cases s.machine.mem? id (locate acc addr s).1 with
    | none => exact .inr ⟨_, rfl, rfl⟩
    | some mem =>
      simp only
      by_cases hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (t.width / 8)
          = true
      · simp only [hw, ↓reduceIte]
        cases mem.store (locate acc addr s).2 (t.width / 8) (v.setWidth _) with
        | ok mem' => exact .inl rfl
        | error f => exact .inr ⟨_, rfl, rfl⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        exact .inr ⟨_, rfl, trivial⟩

/-- **Thread `id` can store a value of type `t` at the address `addr`**: `Sem.store` ends,
in the state `storeAt` gives, for every value. -/
def Stores (d : Decls) (id : ThreadId) (acc : Access) (t : DataType) (addr : Nat) (s : Exec) :
    Prop :=
  ∀ v : BitVec t.width, run d id (Sem.store acc t addr v) s = .ok ((), storeAt id acc t addr v s)

theorem Stores.behaves {acc : Access} {t : DataType} {addr : Nat} {s : Exec}
    (h : Stores d id acc t addr s) (v : BitVec t.width) :
    Behaves d id (Sem.store acc t addr v) s (.ok ((), storeAt id acc t addr v s)) :=
  ⟨admitted_store _ _ _ _ _, h v⟩

/-- What follows a store behaves as it does from the state with the value stored. -/
theorem Stores.behaves_bind {acc : Access} {t : DataType} {addr : Nat} {s : Exec}
    (h : Stores d id acc t addr s) (v : BitVec t.width) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.store acc t addr v).bind f) s out ↔
      Behaves d id (f ()) (storeAt id acc t addr v s) out :=
  behaves_bind_of_ok (h.behaves v) f out

/-- A store to an aligned address in a writable region of memory the thread has, inside
the variable the access names if it names one. -/
theorem stores_of_mem {acc : Access} {t : DataType} {addr : Nat} {s : Exec} {th : Thread}
    {mem : Mem} {r : Region} (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (t.width / 8) = true)
    (hal : Mem.aligned (locate acc addr s).2 (t.width / 8) = true)
    (hr : mem.region? (locate acc addr s).2 (t.width / 8) = some r)
    (hwr : r.writable = true) : Stores d id acc t addr s := by
  intro v
  have hst : ∃ mem', mem.store (locate acc addr s).2 (t.width / 8) (v.setWidth _) = .ok mem' := by
    simp [Mem.store, hal, Mem.writeBytes, hr, hwr]
  obtain ⟨mem', hst⟩ := hst
  unfold Sem.store storeAt
  rw [run_store acc addr _ _ ht hm hw]
  simp only [ht, hm, hw, hst, ↓reduceIte]

@[simp] theorem oracle_storeAt (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : (storeAt id acc t addr v s).oracle = s.oracle := by
  unfold storeAt; split <;> (try split) <;> (try split) <;> rfl

@[simp] theorem launch_storeAt (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : (storeAt id acc t addr v s).machine.launch = s.machine.launch := by
  unfold storeAt; split <;> (try split) <;> (try split) <;> simp

/-- A thread that is running is still running after memory was replaced. -/
theorem thread_setMem {s : Exec} {th : Thread} (ht : thread id s = .ok th) (sp : StateSpace)
    (mem : Mem) : ∃ th', thread id { s with machine := s.machine.setMem id sp mem } = .ok th' := by
  obtain ⟨h1, h2⟩ := thread?_of_thread ht
  cases sp
  case «local» =>
    refine ⟨{ th with «local» := mem }, thread_of_thread? ?_ (by simpa [Thread.done] using h2)⟩
    simp only [Machine.setMem, h1]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h1]; rfl)
  all_goals exact ⟨th, thread_of_thread?
    (by first | exact h1 | simpa [Machine.setMem] using h1) h2⟩

/-- A thread that is running is still running after a store. -/
theorem thread_storeAt (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    {s : Exec} {th : Thread} (ht : thread id s = .ok th) :
    ∃ th', thread id (storeAt id acc t addr v s) = .ok th' := by
  unfold storeAt
  split
  · split
    · split
      · exact thread_setMem ht _ _
      · exact ⟨th, ht⟩
    · exact ⟨th, ht⟩
  · exact ⟨th, ht⟩

end Interp

end PTX
