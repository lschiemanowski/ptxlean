module

public import PTXLean.Core.Logic.Operand

/-!
# Logic: memory

What a law about an instruction that loads or stores is stated and proved with, in the way
of `Logic/Operand.lean`.

* `Interp.Loads d id acc t addr s v`: thread `id` loads the value `v` of type `t` from the
  address `addr`, with the access `acc` (the state space the instruction names, and the
  variable if it names one). `loads_of_mem` gives it from the memory: the access is to
  memory of the thread itself (`Interp.home`; not to the shared memory of another CTA of
  its cluster), the thread has memory for the state space the address is in, the bytes
  lie inside the variable if the access names one, and the memory has them.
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
    {mem : Mem} {bytes : BitVec (8 * (t.width / 8))} (hh : home acc addr id s = id)
    (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (t.width / 8) = true)
    (hl : mem.load (locate acc addr s).2 (t.width / 8) = .ok bytes) :
    Loads d id acc t addr s (bytes.setWidth t.width) := by
  unfold Loads Sem.load
  rw [run_bind_of_ok _ _ (a := bytes) (s' := s) (run_load acc addr _ hh ht hm hw hl)]
  rfl

/-! ## Loading a vector -/

/-- **Thread `id` loads the vector `vs`**, `n` values of type `t`, from the address `addr`:
`Sem.loadVec` ends with them and leaves the state as it is. -/
def LoadsVec (d : Decls) (id : ThreadId) (acc : Access) (t : DataType) (n addr : Nat) (s : Exec)
    (vs : List (BitVec t.width)) : Prop :=
  run d id (Sem.loadVec acc t n addr) s = .ok (vs, s)

@[simp] theorem admitted_loadVec (acc : Access) (t : DataType) (n addr : Nat) (s : Exec) :
    Admitted d id (Sem.loadVec acc t n addr) s := by
  unfold Sem.loadVec
  rw [admitted_bind]
  exact ⟨(admitted_perform _ s).mpr fun _ _ _ => trivial, fun _ _ _ => admitted_pure _ _⟩

theorem LoadsVec.behaves {acc : Access} {t : DataType} {n addr : Nat} {s : Exec}
    {vs : List (BitVec t.width)} (h : LoadsVec d id acc t n addr s vs) :
    Behaves d id (Sem.loadVec acc t n addr) s (.ok (vs, s)) :=
  ⟨admitted_loadVec _ _ _ _ _, h⟩

/-- What follows the load of a vector behaves as it does with the values loaded. -/
theorem LoadsVec.behaves_bind {acc : Access} {t : DataType} {n addr : Nat} {s : Exec}
    {vs : List (BitVec t.width)} (h : LoadsVec d id acc t n addr s vs)
    (f : List (BitVec t.width) → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.loadVec acc t n addr).bind f) s out ↔ Behaves d id (f vs) s out :=
  behaves_bind_of_ok h.behaves f out

/-- A vector has as many elements as it is said to have. -/
@[simp] theorem length_elems (t : DataType) (n : Nat) (v : BitVec (8 * (n * (t.width / 8)))) :
    (Sem.elems t n v).length = n := by
  simp [Sem.elems]

/-- Where the bytes are does not depend on what the access says of elements. -/
@[simp] theorem locate_vecAccess (acc : Access) (t : DataType) (addr : Nat) (s : Exec) :
    locate (Sem.vecAccess acc t) addr s = locate acc addr s := rfl

@[simp] theorem within_vecAccess (acc : Access) (t : DataType) (s : Exec) (sp : StateSpace)
    (mem : Mem) (off n : Nat) (owner : ThreadId) :
    within (Sem.vecAccess acc t) id s sp mem off n owner = within acc id s sp mem off n owner :=
  rfl

/-- A load of a vector from memory the thread has, inside the variable the access names
if it names one: the bytes there, as the elements. The memory gives the bytes only at an
address that is a multiple of the size of the whole vector (`Mem.load`). -/
theorem loadsVec_of_mem {acc : Access} {t : DataType} {n addr : Nat} {s : Exec} {th : Thread}
    {mem : Mem} {bytes : BitVec (8 * (n * (t.width / 8)))} (hh : home acc addr id s = id)
    (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (n * (t.width / 8))
      = true)
    (hl : mem.load (locate acc addr s).2 (n * (t.width / 8)) = .ok bytes) :
    LoadsVec d id acc t n addr s (Sem.elems t n bytes) := by
  unfold LoadsVec Sem.loadVec
  rw [run_bind_of_ok _ _ (a := bytes) (s' := s)
    (run_load (Sem.vecAccess acc t) addr _ hh ht hm hw hl)]
  rfl

/-! ## Storing -/

/-- **The state after thread `id` wrote the `n` bytes `v`** at the address `addr`. It is the
state the handler gives when the store ends, and the state as it is whenever the handler
stops: the thread is not running, it has no memory for the state space, the access leaves
the variable it names, or the memory refuses the store (`run_storeBytes_eq`). The memory
is that of the thread, or the shared memory of another CTA of its cluster (`home`). -/
def storeBytesAt (id : ThreadId) (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) (s : Exec) :
    Exec :=
  match thread id s, s.machine.mem? (home acc addr id s) (locate acc addr s).1 with
  | .ok _, some mem =>
    if within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n (home acc addr id s) then
      match mem.store (locate acc addr s).2 n v with
      | .ok mem' =>
        { s with machine := s.machine.setMem (home acc addr id s) (locate acc addr s).1 mem' }
      | .error _ => s
    else s
  | _, _ => s

/-- **`storeBytesAt` is what the handler does**: a store ends in the state it gives, or it
stops and the state is as it was. -/
theorem run_storeBytes_eq (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) (s : Exec) :
    run d id (Prog.perform (.store acc addr n v)) s = .ok ((), storeBytesAt id acc addr n v s) ∨
      ∃ e, run d id (Prog.perform (.store acc addr n v)) s = .error e ∧
        storeBytesAt id acc addr n v s = s := by
  unfold storeBytesAt
  rw [run_perform]
  simp only [handle]
  cases thread id s with
  | error e => exact .inr ⟨e, rfl, rfl⟩
  | ok th =>
    simp only [Except.bind]
    cases s.machine.mem? (home acc addr id s) (locate acc addr s).1 with
    | none =>
      obtain ⟨e, he⟩ := noMemory_error (α := Unit × Exec) (locate acc addr s).1 (locate acc addr s).2 n
      exact .inr ⟨e, he, rfl⟩
    | some mem =>
      simp only
      by_cases hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n
          (home acc addr id s) = true
      · simp only [hw, ↓reduceIte]
        cases mem.store (locate acc addr s).2 n v with
        | ok mem' => exact .inl rfl
        | error f => exact .inr ⟨_, rfl, rfl⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        exact .inr ⟨_, rfl, trivial⟩

/-- A store of bytes to an aligned address in a writable region of memory the thread has,
inside the variable the access names if it names one, ends. -/
theorem run_storeBytes_of_mem {acc : Access} {addr n : Nat} {s : Exec} {th : Thread}
    {mem : Mem} {r : Region} (hh : home acc addr id s = id) (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = true)
    (hal : Mem.aligned (locate acc addr s).2 n = true)
    (hr : mem.region? (locate acc addr s).2 n = some r)
    (hwr : r.writable = true) (v : BitVec (8 * n)) :
    run d id (Prog.perform (.store acc addr n v)) s = .ok ((), storeBytesAt id acc addr n v s) := by
  have hst : ∃ mem', mem.store (locate acc addr s).2 n v = .ok mem' := by
    simp [Mem.store, hal, Mem.writeBytes, hr, hwr]
  obtain ⟨mem', hst⟩ := hst
  unfold storeBytesAt
  rw [run_store acc addr _ _ hh ht hm hw]
  simp only [hh, ht, hm, hw, hst, ↓reduceIte]

@[simp] theorem oracle_storeBytesAt (acc : Access) (addr n : Nat) (v : BitVec (8 * n))
    (s : Exec) : (storeBytesAt id acc addr n v s).oracle = s.oracle := by
  unfold storeBytesAt; split <;> (try split) <;> (try split) <;> rfl

@[simp] theorem launch_storeBytesAt (acc : Access) (addr n : Nat) (v : BitVec (8 * n))
    (s : Exec) : (storeBytesAt id acc addr n v s).machine.launch = s.machine.launch := by
  unfold storeBytesAt; split <;> (try split) <;> (try split) <;> simp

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
theorem thread_storeBytesAt (acc : Access) (addr n : Nat) (v : BitVec (8 * n))
    {s : Exec} {th : Thread} (ht : thread id s = .ok th) :
    ∃ th', thread id (storeBytesAt id acc addr n v s) = .ok th' := by
  unfold storeBytesAt
  split
  · split
    · split
      · rcases setMem_home (id := id) acc addr s s.machine _ with ⟨sp, m, e⟩ | ⟨c, m, e⟩
        · rw [e]; exact thread_setMem ht _ _
        · rw [e]
          obtain ⟨h1, h2⟩ := thread?_of_thread ht
          exact ⟨th, thread_of_thread? (by simpa using h1) h2⟩
      · exact ⟨th, ht⟩
    · exact ⟨th, ht⟩
  · exact ⟨th, ht⟩

/-! ### One value -/

/-- **The state after thread `id` stored `v`**, a value of type `t`, at the address `addr`.
It is the state the handler gives when the store ends, and the state as it is whenever
the handler stops (`run_store_eq`). -/
def storeAt (id : ThreadId) (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : Exec :=
  storeBytesAt id acc addr (t.width / 8) (v.setWidth _) s

/-- **`storeAt` is what the handler does**: a store ends in the state `storeAt` gives, or
it stops and `storeAt` is the state as it was. -/
theorem run_store_eq (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) :
    run d id (Sem.store acc t addr v) s = .ok ((), storeAt id acc t addr v s) ∨
      ∃ e, run d id (Sem.store acc t addr v) s = .error e ∧ storeAt id acc t addr v s = s :=
  run_storeBytes_eq acc addr _ _ s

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
    {mem : Mem} {r : Region} (hh : home acc addr id s = id) (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (t.width / 8) = true)
    (hal : Mem.aligned (locate acc addr s).2 (t.width / 8) = true)
    (hr : mem.region? (locate acc addr s).2 (t.width / 8) = some r)
    (hwr : r.writable = true) : Stores d id acc t addr s :=
  fun v => run_storeBytes_of_mem hh ht hm hw hal hr hwr _

@[simp] theorem oracle_storeAt (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : (storeAt id acc t addr v s).oracle = s.oracle :=
  oracle_storeBytesAt _ _ _ _ _

@[simp] theorem launch_storeAt (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : (storeAt id acc t addr v s).machine.launch = s.machine.launch :=
  launch_storeBytesAt _ _ _ _ _

/-- A thread that is running is still running after a store. -/
theorem thread_storeAt (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    {s : Exec} {th : Thread} (ht : thread id s = .ok th) :
    ∃ th', thread id (storeAt id acc t addr v s) = .ok th' :=
  thread_storeBytesAt _ _ _ _ ht

/-! ### A vector -/

/-- **The state after thread `id` stored the vector `vs`**, `n` values of type `t`, at the
address `addr`: all its bytes written in one access. -/
def storeVecAt (id : ThreadId) (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) (s : Exec) : Exec :=
  storeBytesAt id (Sem.vecAccess acc t) addr (n * (t.width / 8)) (Sem.pack t n vs) s

/-- **Thread `id` can store a vector of `n` values of type `t` at the address `addr`**:
`Sem.storeVec` ends, in the state `storeVecAt` gives, for every vector. -/
def StoresVec (d : Decls) (id : ThreadId) (acc : Access) (t : DataType) (n addr : Nat)
    (s : Exec) : Prop :=
  ∀ vs : List (BitVec t.width),
    run d id (Sem.storeVec acc t n addr vs) s = .ok ((), storeVecAt id acc t n addr vs s)

@[simp] theorem admitted_storeVec (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) (s : Exec) : Admitted d id (Sem.storeVec acc t n addr vs) s :=
  (admitted_perform _ s).mpr fun _ _ _ => trivial

theorem StoresVec.behaves {acc : Access} {t : DataType} {n addr : Nat} {s : Exec}
    (h : StoresVec d id acc t n addr s) (vs : List (BitVec t.width)) :
    Behaves d id (Sem.storeVec acc t n addr vs) s (.ok ((), storeVecAt id acc t n addr vs s)) :=
  ⟨admitted_storeVec _ _ _ _ _ _, h vs⟩

/-- What follows the store of a vector behaves as it does from the state with it stored. -/
theorem StoresVec.behaves_bind {acc : Access} {t : DataType} {n addr : Nat} {s : Exec}
    (h : StoresVec d id acc t n addr s) (vs : List (BitVec t.width)) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.storeVec acc t n addr vs).bind f) s out ↔
      Behaves d id (f ()) (storeVecAt id acc t n addr vs s) out :=
  behaves_bind_of_ok (h.behaves vs) f out

/-- A store of a vector to a writable region of memory the thread has, at an address that
is a multiple of the size of the whole vector, inside the variable the access names if it
names one. -/
theorem storesVec_of_mem {acc : Access} {t : DataType} {n addr : Nat} {s : Exec} {th : Thread}
    {mem : Mem} {r : Region} (hh : home acc addr id s = id) (ht : thread id s = .ok th)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 (n * (t.width / 8))
      = true)
    (hal : Mem.aligned (locate acc addr s).2 (n * (t.width / 8)) = true)
    (hr : mem.region? (locate acc addr s).2 (n * (t.width / 8)) = some r)
    (hwr : r.writable = true) : StoresVec d id acc t n addr s :=
  fun vs => run_storeBytes_of_mem (acc := Sem.vecAccess acc t) hh ht hm hw hal hr hwr _

@[simp] theorem oracle_storeVecAt (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) (s : Exec) :
    (storeVecAt id acc t n addr vs s).oracle = s.oracle :=
  oracle_storeBytesAt _ _ _ _ _

@[simp] theorem launch_storeVecAt (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) (s : Exec) :
    (storeVecAt id acc t n addr vs s).machine.launch = s.machine.launch :=
  launch_storeBytesAt _ _ _ _ _

/-- A thread that is running is still running after the store of a vector. -/
theorem thread_storeVecAt (acc : Access) (t : DataType) (n addr : Nat)
    (vs : List (BitVec t.width)) {s : Exec} {th : Thread} (ht : thread id s = .ok th) :
    ∃ th', thread id (storeVecAt id acc t n addr vs s) = .ok th' :=
  thread_storeBytesAt _ _ _ _ ht

end Interp

end PTX
