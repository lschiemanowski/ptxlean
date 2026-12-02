module

public import PTXLean.Core.Interp.Basic

/-!
# The interpreter: laws

What a program does, one effect at a time, so that clients do not unfold the handler:

* `Interp.run_pure`, `Interp.run_bind`: a run follows the structure of the program.
* `Interp.run_readReg`, `run_writeReg`, `run_readComp`, `run_writeComp`, `run_sreg`,
  `run_addrOf`, `run_load`, `run_store`, `run_ctx`, `run_choose`, `run_fail`: what each
  effect does for a thread that is running, with references that are declared.
* `Interp.run_fail_ne_noAnswer`: an instruction cannot say that the oracle has no answer.

What no program can do, whatever it is. These hold for every instruction an instruction
set can define, because they hold for every effect:

* `Interp.run_launch`: the launch record does not change.
* `Interp.run_thread_of_ne`: the state of every other thread does not change: its calls,
  its registers and its local memory. (Global memory, and the shared memory of the CTA,
  can change: that is what a store is for.)
* `Interp.handle_ok`: all an effect can do to the machine is replace the state of the
  thread that performs it, or the memory of one state space as that thread sees it.
* `Interp.run_oracle`: the oracle is only used up, from the front.
* `Interp.run_machine`: the general form, for any relation between machines that
  replacing the state of the executing thread respects.

About the entry point:

* `Interp.exec_eq_run`: for a thread at an instruction, `exec` is `run` under the
  declarations of that instruction.
* `Interp.exec_of_decls?_none`: a thread that is not at an instruction executes nothing,
  whatever the program.

About the record and behaviours:

* `Interp.log_run`: the record is that of the run.
* `Interp.admitted_pure`, `admitted_bind`, `admitted_perform`: whether the oracle
  respected what was asked follows the structure of the program, and for one effect it
  says that the answer is one the effect permits.
* `Interp.admitted_choose`: for a `choose`, that the answer satisfies what was asked for.
  The other effects ask nothing of the oracle (`admitted_readReg` and the like), and
  neither does operand access (`admitted_read`, `admitted_write`).
* `Interp.behaves_ok_iff`, `behaves_error_iff`: a behaviour, spelled out.
* `Interp.behaves_unique`: a program has at most one behaviour from a state.
* `Interp.not_behaves_of_noAnswer`: a run the oracle has no answer for is no behaviour,
  also if nothing was asked that it could have got wrong.
* `Interp.behaves_pure`, `behaves_bind`: behaviours follow the structure of the program.
-/

@[expose] public section

namespace PTX

universe u

namespace Interp

variable {Form : Type u} {α β : Type} {d : Decls} {id : ThreadId}

/-! ## A run, one effect at a time -/

@[simp] theorem run_pure (a : α) (s : Exec) : run d id (.pure a) s = .ok (a, s) := rfl

theorem run_bind (p : Prog Eff α) (f : α → Prog Eff β) (s : Exec) :
    run d id (p.bind f) s =
      match run d id p s with
      | .ok (a, s') => run d id (f a) s'
      | .error err  => .error err := by
  unfold run
  rw [Prog.run_bind_apply]
  cases Prog.run (handle d id) p s with
  | error err => rfl
  | ok r => rfl

theorem run_bind_of_ok (p : Prog Eff α) (f : α → Prog Eff β) {s s' : Exec} {a : α}
    (h : run d id p s = .ok (a, s')) : run d id (p.bind f) s = run d id (f a) s' := by
  rw [run_bind, h]

theorem run_bind_of_error (p : Prog Eff α) (f : α → Prog Eff β) {s : Exec} {err : Stop}
    (h : run d id p s = .error err) : run d id (p.bind f) s = .error err := by
  rw [run_bind, h]

theorem run_perform {ι : Type} (e : Eff ι) (s : Exec) :
    run d id (Prog.perform e) s = handle d id e s :=
  Prog.run_perform_apply _ e s

theorem run_ctx (s : Exec) :
    run d id Sem.ctx s =
      .ok ({ config := d.config, windows := s.machine.launch.layout.windows,
             funcs := s.machine.launch.layout.funcs, tables := d.tables }, s) := by
  rw [Sem.ctx, run_perform]; rfl

theorem run_readReg (r : RegRef) {s : Exec} {t : Thread} (hr : d.hasReg r = true)
    (ht : thread id s = .ok t) :
    run d id (Sem.readReg r) s =
      match t.readReg r with
      | some v => .ok (v, s)
      | none   => undefined (.unwritten r) := by
  rw [Sem.readReg, run_perform]; simp only [handle, hr, ht, ↓reduceIte]; rfl

theorem run_writeReg (r : RegRef) (v : BitVec r.type.width) {s : Exec} {t : Thread}
    (hr : d.hasReg r = true) (ht : thread id s = .ok t) :
    run d id (Sem.writeReg r v) s = .ok ((), setThread id (t.writeReg r v) s) := by
  rw [Sem.writeReg, run_perform]; simp only [handle, hr, ht, ↓reduceIte]; rfl

theorem run_readComp (r : RegRef) (i : Fin r.type.len) {s : Exec} {t : Thread}
    (hr : d.hasReg r = true) (ht : thread id s = .ok t) :
    run d id (Sem.readComp r i) s =
      match t.readComp r i.val with
      | some v => .ok (v, s)
      | none   => undefined (.unwritten r) := by
  rw [Sem.readComp, run_perform]; simp only [handle, hr, ht, ↓reduceIte]; rfl

theorem run_writeComp (r : RegRef) (i : Fin r.type.len) (v : BitVec r.type.base.width)
    {s : Exec} {t : Thread} (hr : d.hasReg r = true) (ht : thread id s = .ok t) :
    run d id (Sem.writeComp r i v) s = .ok ((), setThread id (t.writeComp r i.val v) s) := by
  rw [Sem.writeComp, run_perform]; simp only [handle, hr, ht, ↓reduceIte]; rfl

theorem run_exactOf (r : RegRef) (i : Fin r.type.len) {s : Exec} {t : Thread}
    (hr : d.hasReg r = true) (ht : thread id s = .ok t) :
    run d id (Sem.exactOf r i) s = .ok (t.exactAt r i.val, s) := by
  rw [Sem.exactOf, run_perform]; simp only [handle, hr, ht, ↓reduceIte]; rfl

theorem run_keepExact (r : RegRef) (i : Fin r.type.len) (c : Exact) {s : Exec} {t : Thread}
    (hr : d.hasReg r = true) (ht : thread id s = .ok t) :
    run d id (Sem.keepExact r i c) s = .ok ((), setThread id (t.keepExact r i.val c) s) := by
  rw [Sem.keepExact, run_perform]; simp only [handle, hr, ht, ↓reduceIte]; rfl

/-- What the assembler may choose for the instruction the thread is at: what the launch
lists for its position, nothing if it lists nothing. -/
theorem run_choices {s : Exec} {t : Thread} (ht : thread id s = .ok t) :
    run d id Sem.choices s =
      .ok (((t.top?.bind fun f => s.machine.launch.choices.lookup (f.func, f.pc)).getD []), s) := by
  rw [Sem.choices, run_perform]; simp only [handle, ht]; rfl

/-- The carry flag of a thread that has one, read by an instruction of the kind that
wrote it. -/
theorem run_carry {s : Exec} {t : Thread} {k : FlagKind} {c : Bool} (ht : thread id s = .ok t)
    (hc : t.carry = some (k, c)) : run d id (Sem.carry k) s = .ok (c, s) := by
  rw [Sem.carry, run_perform]; simp only [handle, ht, Except.bind, hc, ↓reduceIte]

/-- Reading a carry flag that has no value is undefined behaviour. -/
theorem run_carry_none {s : Exec} {t : Thread} (k : FlagKind) (ht : thread id s = .ok t)
    (hc : t.carry = none) :
    run d id (Sem.carry k) s = .error (.failed (.undefined .noCarry)) := by
  rw [Sem.carry, run_perform]; simp only [handle, ht, Except.bind, hc]; rfl

/-- A carry flag that an instruction of the other kind wrote has no meaning for this
one (`FlagKind`). -/
theorem run_carry_other {s : Exec} {t : Thread} {k k' : FlagKind} {c : Bool}
    (ht : thread id s = .ok t) (hc : t.carry = some (k', c)) (hne : k' ≠ k) :
    run d id (Sem.carry k) s = .error (.failed (.unsupported
      "a carry flag that an addition wrote and a subtraction reads, or the other way round")) := by
  rw [Sem.carry, run_perform]; simp only [handle, ht, Except.bind, hc, if_neg hne]; rfl

/-- Setting the carry flag changes the thread, and nothing else. -/
theorem run_setCarry (k : FlagKind) (c : Bool) {s : Exec} {t : Thread}
    (ht : thread id s = .ok t) :
    run d id (Sem.setCarry k c) s =
      .ok ((), setThread id { t with carry := some (k, c) } s) := by
  rw [Sem.setCarry, run_perform]; simp only [handle, ht]; rfl

/-- What the launch lists about the device under a name. -/
theorem run_accuracy (name : String) (s : Exec) :
    run d id (Sem.accuracy name) s = .ok (s.machine.launch.accuracy.lookup name, s) := by
  rw [Sem.accuracy, run_perform]; rfl

/-- A register that is not declared where the instruction stands, or not with this type,
is not read. -/
theorem run_readReg_of_not_hasReg (r : RegRef) (s : Exec) (hr : d.hasReg r = false) :
    run d id (Sem.readReg r) s = unsupported "a register that is not declared" := by
  rw [Sem.readReg, run_perform]; simp [handle, hr]

/-- A register that is not declared where the instruction stands, or not with this type,
is not written. -/
theorem run_writeReg_of_not_hasReg (r : RegRef) (v : BitVec r.type.width) (s : Exec)
    (hr : d.hasReg r = false) :
    run d id (Sem.writeReg r v) s = unsupported "a register that is not declared" := by
  rw [Sem.writeReg, run_perform]; simp [handle, hr]

/-- A special register whose value the launch and the position give. -/
theorem run_sreg (r : SpecialReg) {s : Exec} {t : Thread} {v : BitVec r.type.width}
    (ht : thread id s = .ok t) (hv : s.machine.launch.sreg? id r = some v) :
    run d id (Sem.sreg r) s = .ok (v, s) := by
  rw [Sem.sreg, run_perform]; simp only [handle, ht, hv]; rfl

theorem run_addrOf (v : VarRef) {s : Exec} {t : Thread} (hv : d.hasVar v = true)
    (ht : thread id s = .ok t) :
    run d id (Sem.addrOf v) s =
      match s.machine.addr? id v with
      | some a => .ok (a, s)
      | none   => undefined (.noStorage v) := by
  rw [Sem.addrOf, run_perform]; simp only [handle, hv, ht, ↓reduceIte]; rfl

/-- A load, for a thread that is running: the bytes at the place `locate` gives, in the
memory the thread has for that state space, or the fault. -/
theorem within_of_var_none (acc : Access) (s : Exec) (space : StateSpace) (mem : Mem)
    (off n : Nat) (h : acc.var = none) : within acc id s space mem off n = true := by
  unfold within; rw [h]

theorem run_load (acc : Access) (addr n : Nat) {s : Exec} {t : Thread} {mem : Mem}
    (ht : thread id s = .ok t) (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = true) :
    run d id (Prog.perform (.load acc addr n)) s =
      match mem.load (locate acc addr s).2 n with
      | .ok v    => .ok (v, s)
      | .error f => undefined (.fault (locate acc addr s).1 f) := by
  rw [run_perform]; simp only [handle, ht, hm, hw, ↓reduceIte]; rfl

/-- A load that says it is to a variable and leaves it is undefined behaviour. -/
theorem run_load_outside (acc : Access) (addr n : Nat) {s : Exec} {t : Thread} {mem : Mem}
    (ht : thread id s = .ok t) (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = false) :
    run d id (Prog.perform (.load acc addr n)) s =
      undefined (.fault (locate acc addr s).1 (.unmapped (locate acc addr s).2 n)) := by
  rw [run_perform]; simp only [handle, ht, hm, hw]; rfl

/-- A store, for a thread that is running: the memory with the bytes written, or the
fault. -/
theorem run_store (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) {s : Exec} {t : Thread}
    {mem : Mem} (ht : thread id s = .ok t)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = true) :
    run d id (Prog.perform (.store acc addr n v)) s =
      match mem.store (locate acc addr s).2 n v with
      | .ok mem' =>
        .ok ((), { s with machine := s.machine.setMem id (locate acc addr s).1 mem' })
      | .error f => undefined (.fault (locate acc addr s).1 f) := by
  rw [run_perform]; simp only [handle, ht, hm, hw, ↓reduceIte]; rfl

theorem run_choose (c : Code) (ok : c.type → Prop) (s : Exec) :
    run d id (Sem.choose c ok) s = ask c s := by
  rw [Sem.choose, run_perform]; rfl

theorem run_fail (f : Failure) (s : Exec) :
    run d id (Sem.fail f : Prog Eff α) s = .error (.failed f) := by
  unfold Sem.fail run
  rw [Prog.run_step_apply]; rfl

/-- An instruction cannot say that the oracle has no answer: whatever it fails with, the
run stops as failed. -/
theorem run_fail_ne_noAnswer (f : Failure) (s : Exec) :
    run d id (Sem.fail f : Prog Eff α) s ≠ .error .noAnswer := by
  rw [run_fail]; intro h; cases h

/-! ## What no program can do -/

theorem ask_ok {c : Code} {s s' : Exec} {x : c.type} (h : ask c s = .ok (x, s')) :
    s'.machine = s.machine ∧ ∃ n, s.oracle = n :: s'.oracle := by
  unfold ask at h
  split at h
  · cases h
  · next n rest hs =>
    split at h
    · cases h; exact ⟨rfl, n, hs⟩
    · cases h

/-- What one effect can do to the machine: nothing, replace the state of the thread that
performs it, or replace the memory of a state space as that thread sees it. -/
def Touched (id : ThreadId) (M M' : Machine) : Prop :=
  M' = M ∨ (∃ t, M' = M.setThread id t) ∨ ∃ space mem, M' = M.setMem id space mem

/-- What one effect can change: nothing, the state of the thread that performs it, or
memory as that thread sees it; and it uses up the oracle from the front. -/
theorem handle_ok {ι : Type} (e : Eff ι) {s s' : Exec} {x : ι}
    (h : handle d id e s = .ok (x, s')) :
    Touched id s.machine s'.machine ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  have same : ∀ {s s' : Exec}, s' = s →
      Touched id s.machine s'.machine ∧ ∃ used, s.oracle = used ++ s'.oracle :=
    fun h => h ▸ ⟨.inl rfl, [], rfl⟩
  have asked : ∀ {c : Code} {s s' : Exec} {x : c.type}, ask c s = .ok (x, s') →
      Touched id s.machine s'.machine ∧ ∃ used, s.oracle = used ++ s'.oracle :=
    fun h => ⟨.inl (ask_ok h).1, (ask_ok h).2.elim fun n hn => ⟨[n], hn⟩⟩
  cases e with
  | ctx => simp only [handle] at h; cases h; exact same rfl
  | readReg r =>
    simp only [handle] at h
    by_cases hd : d.hasReg r = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t =>
        rw [ht] at h
        simp only [Except.bind] at h
        split at h <;> cases h
        exact same rfl
    · simp only [hd] at h; cases h
  | writeReg r v =>
    simp only [handle] at h
    by_cases hd : d.hasReg r = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t => rw [ht] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
    · simp only [hd] at h; cases h
  | readComp r i =>
    simp only [handle] at h
    by_cases hd : d.hasReg r = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t =>
        rw [ht] at h
        simp only [Except.bind] at h
        split at h <;> cases h
        exact same rfl
    · simp only [hd] at h; cases h
  | writeComp r i v =>
    simp only [handle] at h
    by_cases hd : d.hasReg r = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t => rw [ht] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
    · simp only [hd] at h; cases h
  | exactOf r i =>
    simp only [handle] at h
    by_cases hd : d.hasReg r = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t => rw [ht] at h; cases h; exact same rfl
    · simp only [hd] at h; cases h
  | keepExact r i c =>
    simp only [handle] at h
    by_cases hd : d.hasReg r = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t => rw [ht] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
    · simp only [hd] at h; cases h
  | choices =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact same rfl
  | accuracy name => simp only [handle] at h; cases h; exact same rfl
  | carry k =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · split at h
        · cases h; exact same rfl
        · cases h
      · cases h
  | setCarry k c =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
  | arrive a count aligned waits =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      cases ha : arrived id a count aligned waits t s.machine with
      | error err => rw [ha] at h; cases h
      | ok t' => rw [ha] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
  | initiate dst n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h
      · cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
  | commit =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
  | await n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact ⟨.inr (.inl ⟨_, rfl⟩), [], rfl⟩
  | sreg r =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h; exact same rfl
      · by_cases hv : (r.source == SpecialReg.Source.varying) = true
        · simp only [hv, ↓reduceIte] at h; exact asked (c := .bits r.type.width) h
        · simp only [hv] at h; cases h
  | addrOf v =>
    simp only [handle] at h
    by_cases hd : d.hasVar v = true
    · simp only [hd, ↓reduceIte] at h
      cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t =>
        rw [ht] at h
        simp only [Except.bind] at h
        split at h <;> cases h
        exact same rfl
    · simp only [hd] at h; cases h
  | load acc addr n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h
      · split at h
        · split at h <;> cases h
          exact same rfl
        · cases h
  | store acc addr n v =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h
      · split at h
        · split at h <;> cases h
          exact ⟨.inr (.inr ⟨_, _, rfl⟩), [], rfl⟩
        · cases h
  | choose c ok => exact asked h
  | fail f => cases h

/-- A relation between machines that every machine has to itself, that is transitive, and
that holds from a machine to the one where the state of the executing thread or the memory
it sees is replaced, holds from the start of a run to its end. -/
theorem run_machine (R : Machine → Machine → Prop) (refl : ∀ M, R M M)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (set : ∀ M t, R M (M.setThread id t))
    (mem : ∀ M space m, R M (M.setMem id space m))
    (p : Prog Eff α) {s s' : Exec} {a : α} (h : run d id p s = .ok (a, s')) :
    R s.machine s'.machine :=
  Prog.run_rel (handle d id) (fun s s' => R s.machine s'.machine)
    (fun _ => refl _) trans
    (fun e _ _ _ he => by
      rcases (handle_ok e he).1 with h | ⟨t, h⟩ | ⟨space, m, h⟩ <;> rw [h]
      · exact refl _
      · exact set _ t
      · exact mem _ space m)
    p h

/-- The launch record does not change. -/
theorem run_launch (p : Prog Eff α) {s s' : Exec} {a : α} (h : run d id p s = .ok (a, s')) :
    s'.machine.launch = s.machine.launch :=
  run_machine (fun M M' => M'.launch = M.launch) (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun _ _ => Machine.launch_setThread _ _ _) (fun _ _ _ => Machine.launch_setMem _ _ _ _) p h

/-- The state of every other thread does not change: its calls, its registers and its
local memory. -/
theorem run_thread_of_ne (p : Prog Eff α) {s s' : Exec} {a : α} {id' : ThreadId}
    (hne : id ≠ id') (h : run d id p s = .ok (a, s')) :
    s'.machine.thread? id' = s.machine.thread? id' :=
  run_machine (fun M M' => M'.thread? id' = M.thread? id') (fun _ => rfl)
    (fun h1 h2 => h2.trans h1) (fun _ t => Machine.thread?_setThread_of_ne _ t hne)
    (fun _ space m => Machine.thread?_setMem_of_ne _ space m hne) p h

/-- The oracle is only used up, from the front. -/
theorem run_oracle (p : Prog Eff α) {s s' : Exec} {a : α} (h : run d id p s = .ok (a, s')) :
    ∃ used, s.oracle = used ++ s'.oracle :=
  Prog.run_rel (handle d id) (fun s s' => ∃ used, s.oracle = used ++ s'.oracle)
    (fun _ => ⟨[], rfl⟩)
    (fun ⟨u1, h1⟩ ⟨u2, h2⟩ => ⟨u1 ++ u2, by rw [h1, h2, List.append_assoc]⟩)
    (fun e _ _ _ he => (handle_ok e he).2)
    p h

/-! ## The entry point -/

/-- For a thread at an instruction, executing is running under the declarations of that
instruction. -/
theorem exec_eq_run (m : LModule Form) (p : Prog Eff α) {s : Exec} {d : Decls}
    (h : decls? m s.machine id = some d) : exec m id p s = run d id p s := by
  simp only [exec, h]

/-- A thread that is not at an instruction executes nothing, whatever the program: not
even a program without effects. -/
theorem exec_of_decls?_none (m : LModule Form) (p : Prog Eff α) {s : Exec}
    (h : decls? m s.machine id = none) :
    exec m id p s = unsupported "a thread that is not at an instruction" := by
  simp only [exec, h]

/-- An execution that does not stop is a run under the declarations of the instruction
the thread is at. -/
theorem exec_ok (m : LModule Form) (p : Prog Eff α) {s s' : Exec} {a : α}
    (h : exec m id p s = .ok (a, s')) :
    ∃ d, decls? m s.machine id = some d ∧ run d id p s = .ok (a, s') := by
  unfold exec at h
  split at h
  · next d hd => exact ⟨d, hd, h⟩
  · cases h

/-- A thread that does not exist is not at an instruction. -/
theorem decls?_of_thread?_none (m : LModule Form) {M : Machine} (h : M.thread? id = none) :
    decls? m M id = none := by
  simp [decls?, h]

/-! ## The record -/

/-- The record is that of the run. -/
theorem log_run (p : Prog Eff α) (s : Exec) :
    (p.log (handle d id) s).2 = run d id p s :=
  Prog.log_run _ p s

@[simp] theorem admitted_pure (a : α) (s : Exec) : Admitted d id (.pure a) s := by
  intro e he
  cases he

/-- The oracle respected what `p` and then `f` asked if it did so for `p`, and for `f`
from where `p` ended. -/
theorem admitted_bind (p : Prog Eff α) (f : α → Prog Eff β) (s : Exec) :
    Admitted d id (p.bind f) s ↔
      Admitted d id p s ∧
        ∀ a s', run d id p s = .ok (a, s') → Admitted d id (f a) s' := by
  unfold Admitted record
  rw [Prog.log_bind, ← log_run]
  cases (p.log (handle d id) s).2 with
  | error err => simp
  | ok r =>
    obtain ⟨a, s'⟩ := r
    simp only [List.mem_append, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨fun e he => h e (.inl he), fun a' s'' ⟨ha, hs⟩ e he => by
        subst ha; subst hs; exact h e (.inr he)⟩
    · rintro ⟨h1, h2⟩ e (he | he)
      · exact h1 e he
      · exact h2 a s' ⟨rfl, rfl⟩ e he

/-- For one effect: its answer, if it got one, is one it permits. -/
theorem admitted_perform {ι : Type} (e : Eff ι) (s : Exec) :
    Admitted d id (Prog.perform e) s ↔
      ∀ x s', handle d id e s = .ok (x, s') → e.admits x := by
  unfold Admitted record
  rw [Prog.log_perform]
  cases handle d id e s with
  | error err => simp [Eff.Admitted, Except.toOption]
  | ok r => obtain ⟨x, s'⟩ := r; simp [Eff.Admitted, Except.toOption]

/-- For a `choose`: the answer of the oracle satisfies what was asked for. -/
theorem admitted_choose (c : Code) (ok : c.type → Prop) (s : Exec) :
    Admitted d id (Sem.choose c ok) s ↔ ∀ x s', ask c s = .ok (x, s') → ok x :=
  admitted_perform (.choose c ok) s

@[simp] theorem admitted_ctx (s : Exec) : Admitted d id Sem.ctx s :=
  (admitted_perform .ctx s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_readReg (r : RegRef) (s : Exec) : Admitted d id (Sem.readReg r) s :=
  (admitted_perform (.readReg r) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_writeReg (r : RegRef) (v : BitVec r.type.width) (s : Exec) :
    Admitted d id (Sem.writeReg r v) s :=
  (admitted_perform (.writeReg r v) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_readComp (r : RegRef) (i : Fin r.type.len) (s : Exec) :
    Admitted d id (Sem.readComp r i) s :=
  (admitted_perform (.readComp r i) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_writeComp (r : RegRef) (i : Fin r.type.len)
    (v : BitVec r.type.base.width) (s : Exec) : Admitted d id (Sem.writeComp r i v) s :=
  (admitted_perform (.writeComp r i v) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_exactOf (r : RegRef) (i : Fin r.type.len) (s : Exec) :
    Admitted d id (Sem.exactOf r i) s :=
  (admitted_perform (.exactOf r i) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_keepExact (r : RegRef) (i : Fin r.type.len) (c : Exact) (s : Exec) :
    Admitted d id (Sem.keepExact r i c) s :=
  (admitted_perform (.keepExact r i c) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_choices (s : Exec) : Admitted d id Sem.choices s :=
  (admitted_perform .choices s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_carry (k : FlagKind) (s : Exec) : Admitted d id (Sem.carry k) s :=
  (admitted_perform (.carry k) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_setCarry (k : FlagKind) (c : Bool) (s : Exec) :
    Admitted d id (Sem.setCarry k c) s :=
  (admitted_perform (.setCarry k c) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_arrive (a : Nat) (count : Option Nat) (aligned waits : Bool) (s : Exec) :
    Admitted d id (Sem.arrive a count aligned waits) s :=
  (admitted_perform (.arrive a count aligned waits) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_initiate (dst n : Nat) (s : Exec) :
    Admitted d id (Sem.initiate dst n) s :=
  (admitted_perform (.initiate dst n) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_commit (s : Exec) : Admitted d id Sem.commit s :=
  (admitted_perform .commit s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_await (n : Nat) (s : Exec) : Admitted d id (Sem.await n) s :=
  (admitted_perform (.await n) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_accuracy (name : String) (s : Exec) :
    Admitted d id (Sem.accuracy name) s :=
  (admitted_perform (.accuracy name) s).mpr fun _ _ _ => trivial

/-- The assembler's choice asks nothing the oracle could answer wrongly: every one of the
choices listed is permitted. -/
@[simp] theorem admitted_choice (s : Exec) : Admitted d id Sem.choice s := by
  unfold Sem.choice
  rw [admitted_bind]
  refine ⟨admitted_choices s, fun cs s' _ => ?_⟩
  split
  · exact admitted_pure _ _
  · exact admitted_pure _ _
  · rw [admitted_bind]
    exact ⟨(admitted_choose _ _ _).mpr fun _ _ _ => trivial, fun _ _ _ => admitted_pure _ _⟩

@[simp] theorem admitted_sreg (r : SpecialReg) (s : Exec) : Admitted d id (Sem.sreg r) s :=
  (admitted_perform (.sreg r) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_addrOf (v : VarRef) (s : Exec) : Admitted d id (Sem.addrOf v) s :=
  (admitted_perform (.addrOf v) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_load (acc : Access) (t : DataType) (addr : Nat) (s : Exec) :
    Admitted d id (Sem.load acc t addr) s := by
  unfold Sem.load
  rw [admitted_bind]
  exact ⟨(admitted_perform _ s).mpr fun _ _ _ => trivial, fun _ _ _ => admitted_pure _ _⟩

@[simp] theorem admitted_store (acc : Access) (t : DataType) (addr : Nat) (v : BitVec t.width)
    (s : Exec) : Admitted d id (Sem.store acc t addr v) s :=
  (admitted_perform _ s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_fail (f : Failure) (s : Exec) :
    Admitted d id (Sem.fail f : Prog Eff α) s := by
  intro e he
  have h : record d id (Sem.fail f : Prog Eff α) s = [⟨.fail f, none⟩] := by
    unfold record Sem.fail
    rw [Prog.log_step_error (handle d id) (.fail f) _ (err := .failed f) rfl]
  rw [h] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  trivial

@[simp] theorem admitted_unsupported (what : String) (s : Exec) :
    Admitted d id (Sem.unsupported what : Prog Eff α) s :=
  admitted_fail _ s

@[simp] theorem admitted_undefined (why : UBReason) (s : Exec) :
    Admitted d id (Sem.undefined why : Prog Eff α) s :=
  admitted_fail _ s

/-- Reading an operand asks nothing of the oracle. -/
@[simp] theorem admitted_read (t : DataType) (a : LAtom) (fit : Fit) (s : Exec) :
    Admitted d id (Sem.read t a fit) s := by
  unfold Sem.read
  split
  · split
    · rw [admitted_bind]; exact ⟨admitted_readReg _ _, fun _ _ _ => admitted_pure _ _⟩
    · exact admitted_unsupported _ _
  · split
    · rw [admitted_bind]; exact ⟨admitted_readComp _ _ _, fun _ _ _ => admitted_pure _ _⟩
    · exact admitted_unsupported _ _
  · split
    · rw [admitted_bind]; exact ⟨admitted_sreg _ _, fun _ _ _ => admitted_pure _ _⟩
    · exact admitted_unsupported _ _
  · split
    · rw [admitted_bind]; exact ⟨admitted_sreg _ _, fun _ _ _ => admitted_pure _ _⟩
    · exact admitted_unsupported _ _
  · split
    · exact admitted_pure _ _
    · exact admitted_unsupported _ _
  · split
    · rw [admitted_bind]; exact ⟨admitted_readReg _ _, fun _ _ _ => admitted_pure _ _⟩
    · exact admitted_unsupported _ _
  · exact admitted_unsupported _ _

/-- Writing to an operand asks nothing of the oracle. -/
@[simp] theorem admitted_exactAt (a : LAtom) (s : Exec) : Admitted d id (Sem.exactAt a) s := by
  unfold Sem.exactAt
  split
  · split
    · exact admitted_exactOf _ _ _
    · exact admitted_pure _ _
  · split
    · exact admitted_exactOf _ _ _
    · exact admitted_pure _ _
  · exact admitted_pure _ _

@[simp] theorem admitted_keep (a : LAtom) (c : Option Exact) (s : Exec) :
    Admitted d id (Sem.keep a c) s := by
  unfold Sem.keep
  split
  · exact admitted_pure _ _
  · split
    · split
      · exact admitted_keepExact _ _ _ _
      · exact admitted_pure _ _
    · split
      · exact admitted_keepExact _ _ _ _
      · exact admitted_pure _ _
    · exact admitted_pure _ _

@[simp] theorem admitted_write (t : DataType) (a : LAtom) (v : BitVec t.width) (fit : Fit)
    (s : Exec) : Admitted d id (Sem.write t a v fit) s := by
  unfold Sem.write
  split
  · split
    · exact admitted_writeReg _ _ _
    · exact admitted_unsupported _ _
  · split
    · exact admitted_writeComp _ _ _ _
    · exact admitted_unsupported _ _
  · exact admitted_pure _ _
  · exact admitted_unsupported _ _

/-! ## Behaviours -/

theorem behaves_ok_iff (p : Prog Eff α) (s s' : Exec) (a : α) :
    Behaves d id p s (.ok (a, s')) ↔ Admitted d id p s ∧ run d id p s = .ok (a, s') :=
  Iff.rfl

theorem behaves_error_iff (p : Prog Eff α) (s : Exec) (f : Failure) :
    Behaves d id p s (.error f) ↔ Admitted d id p s ∧ run d id p s = .error (.failed f) :=
  Iff.rfl

/-- A run the oracle has no answer for is no behaviour, whether or not anything was asked
that the oracle could have got wrong. -/
theorem not_behaves_of_noAnswer (p : Prog Eff α) {s : Exec}
    (h : run d id p s = .error .noAnswer) (out : Except Failure (α × Exec)) :
    ¬ Behaves d id p s out := by
  rintro ⟨_, hr⟩
  rw [h] at hr
  cases out <;> cases hr

/-- A program has at most one behaviour from a state: the oracle is part of the state. -/
theorem behaves_unique (p : Prog Eff α) {s : Exec} {o1 o2 : Except Failure (α × Exec)}
    (h1 : Behaves d id p s o1) (h2 : Behaves d id p s o2) : o1 = o2 := by
  have h := h1.2.symm.trans h2.2
  cases o1 <;> cases o2 <;> simp [Except.mapError] at h <;> simp [h]

@[simp] theorem behaves_pure (a : α) (s : Exec) : Behaves d id (.pure a) s (.ok (a, s)) :=
  ⟨admitted_pure a s, rfl⟩

/-- `p` and then `f` behave as `f` does from where `p` ended; if `p` fails, so does the
whole. -/
theorem behaves_bind (p : Prog Eff α) (f : α → Prog Eff β) (s : Exec)
    (out : Except Failure (β × Exec)) :
    Behaves d id (p.bind f) s out ↔
      (∃ a s', Behaves d id p s (.ok (a, s')) ∧ Behaves d id (f a) s' out) ∨
      (∃ e, Behaves d id p s (.error e) ∧ out = .error e) := by
  unfold Behaves
  rw [admitted_bind]
  cases hp : run d id p s with
  | ok r =>
    obtain ⟨a, s'⟩ := r
    rw [run_bind_of_ok p f hp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact .inl ⟨a, s', ⟨h1, rfl⟩, h2 a s' rfl, h3⟩
    · rintro (⟨a', s'', ⟨h1, h2⟩, h3, h4⟩ | ⟨e, ⟨_, h2⟩, _⟩)
      · cases h2
        exact ⟨⟨h1, fun a'' s''' h => by cases h; exact h3⟩, h4⟩
      · cases h2
  | error err =>
    rw [run_bind_of_error p f hp]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      cases out with
      | ok r => cases h3
      | error e =>
        have he : err = Stop.failed e := Except.error.inj h3
        exact .inr ⟨e, ⟨h1, he ▸ rfl⟩, rfl⟩
    · rintro (⟨a', s'', ⟨_, h2⟩, _⟩ | ⟨e, ⟨h1, h2⟩, h3⟩)
      · cases h2
      · subst h3
        have he : err = Stop.failed e := Except.error.inj h2
        exact ⟨⟨h1, fun a s' h => by cases h⟩, he ▸ rfl⟩

end Interp

end PTX
