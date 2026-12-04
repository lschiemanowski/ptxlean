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
             funcs := s.machine.launch.layout.funcs, tables := d.tables,
             elems := d.elems }, s) := by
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

/-- **What `activemask` gives**, if it gives something: a mask with the bit of the thread
and no bit of a thread that has exited or is not there (`activeOk`), in a state that
differs by the answer of the oracle that was used. Nothing else is known of it. -/
theorem run_activemask_ok {s s' : Exec} {v : BitVec 32}
    (h : run d id Sem.activemask s = .ok (v, s')) :
    activeOk s.machine id v = true ∧ askBits 32 s = .ok (v, s') := by
  rw [Sem.activemask, run_perform] at h
  simp only [handle] at h
  cases ht : thread id s with
  | error err => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Except.bind] at h
    cases ho : askBits 32 s with
    | error err => rw [ho] at h; cases h
    | ok r =>
      rw [ho] at h
      simp only at h
      split at h
      · next hok => cases h; exact ⟨hok, rfl⟩
      · cases h

/-- A mask the oracle gives that fits is what `activemask` gives. -/
theorem run_activemask {s s' : Exec} {t : Thread} {v : BitVec 32} (ht : thread id s = .ok t)
    (ho : askBits 32 s = .ok (v, s')) (hok : activeOk s.machine id v = true) :
    run d id Sem.activemask s = .ok (v, s') := by
  rw [Sem.activemask, run_perform]
  simp only [handle, ht, Except.bind, ho, hok, ↓reduceIte]

theorem run_addrOf (v : VarRef) {s : Exec} {t : Thread} (hv : d.hasVar v = true)
    (ht : thread id s = .ok t) :
    run d id (Sem.addrOf v) s =
      match s.machine.addr? id v with
      | some a => .ok (a, s)
      | none   => undefined (.noStorage v) := by
  rw [Sem.addrOf, run_perform]; simp only [handle, hv, ht, ↓reduceIte]; rfl

/-- A load of bytes that have a value, for a thread that is running: the bytes at the
place `locate` gives, in the memory the thread has for that state space. (Bytes without
one are what the oracle says, `Mem.loadWith`.) -/
theorem within_of_var_none (acc : Access) (s : Exec) (space : StateSpace) (mem : Mem)
    (off n : Nat) (h : acc.var = none) (hf : s.machine.mbarFree id space off n = true) :
    within acc id s space mem off n = true := by
  unfold within; rw [h, hf]; rfl

theorem run_load (acc : Access) (addr n : Nat) {s : Exec} {t : Thread} {mem : Mem}
    (hh : home acc addr id s = id)
    (ht : thread id s = .ok t) (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = true)
    {v : BitVec (8 * n)} (hl : mem.load (locate acc addr s).2 n = .ok v) :
    run d id (Prog.perform (.load acc addr n)) s = .ok (v, s) := by
  rw [run_perform]; simp only [handle, hh, ht, hm, hw, ↓reduceIte, hl]; rfl

/-- A load that says it is to a variable and leaves it is undefined behaviour. -/
theorem run_load_outside (acc : Access) (addr n : Nat) {s : Exec} {t : Thread} {mem : Mem}
    (hh : home acc addr id s = id)
    (ht : thread id s = .ok t) (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = false) :
    run d id (Prog.perform (.load acc addr n)) s =
      undefined (.fault (locate acc addr s).1 (.unmapped (locate acc addr s).2 n)) := by
  rw [run_perform]; simp only [handle, hh, ht, hm, hw]; rfl

/-- A store, for a thread that is running: the memory with the bytes written, or the
fault. -/
theorem run_store (acc : Access) (addr n : Nat) (v : BitVec (8 * n)) {s : Exec} {t : Thread}
    {mem : Mem} (hh : home acc addr id s = id) (ht : thread id s = .ok t)
    (hm : s.machine.mem? id (locate acc addr s).1 = some mem)
    (hw : within acc id s (locate acc addr s).1 mem (locate acc addr s).2 n = true) :
    run d id (Prog.perform (.store acc addr n v)) s =
      match mem.store (locate acc addr s).2 n v with
      | .ok mem' =>
        .ok ((), { s with machine := s.machine.setMem id (locate acc addr s).1 mem' })
      | .error f => undefined (.fault (locate acc addr s).1 f) := by
  rw [run_perform]; simp only [handle, hh, ht, hm, hw, ↓reduceIte]; rfl

/-- An access that finds no memory does not end. -/
theorem noMemory_ne_ok (space : StateSpace) (off n : Nat) (x : α) :
    (noMemory space off n : Except Stop α) ≠ .ok x := by
  unfold noMemory; split <;> exact fun h => nomatch h

/-- An access that finds no memory stops. -/
theorem noMemory_error (space : StateSpace) (off n : Nat) :
    ∃ e, (noMemory space off n : Except Stop α) = .error e := by
  unfold noMemory; split <;> exact ⟨_, rfl⟩

/-- An access that finds no memory stops with the same, whatever is done with a result. -/
theorem noMemory_map {β : Type} (f : α → β) (space : StateSpace) (off n : Nat) :
    Except.map f (noMemory space off n : Except Stop α) = noMemory space off n := by
  unfold noMemory; split <;> rfl

/-- An access that names its state space, and not `.shared::cluster`, is to the memory of
the thread itself. -/
theorem home_of_space {acc : Access} {sp : StateSpace} (h : acc.space = some sp)
    (hc : acc.cluster = false) (addr : Nat) (s : Exec) : home acc addr id s = id := by
  unfold home
  rw [h, hc]
  rfl

/-- An access to memory that is not shared memory is to the memory of the thread itself. -/
theorem home_of_not_shared {acc : Access} {addr : Nat} {s : Exec}
    (h : (locate acc addr s).1 ≠ .shared) : home acc addr id s = id := by
  unfold home
  split
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact absurd hc.1.2 h
  · rfl

/-- A store to the memory an access is to replaces a memory the thread sees, or the shared
memory of a CTA. -/
theorem setMem_home (acc : Access) (addr : Nat) (s : Exec) (M : Machine) (mem : Mem) :
    (∃ space m, M.setMem (home acc addr id s) (locate acc addr s).1 mem = M.setMem id space m) ∨
      ∃ c m, M.setMem (home acc addr id s) (locate acc addr s).1 mem = M.setShared c m := by
  unfold home
  split
  · next h =>
    have hsp : (locate acc addr s).1 = .shared := by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    rw [hsp]
    exact .inr ⟨_, mem, rfl⟩
  · exact .inl ⟨_, mem, rfl⟩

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

/-- **Where a thread stands**: its arrivals at the barriers of its CTA, its record at the
barrier of its cluster, and the function, the position and the phase of the call it is
executing. An effect other than an arrival leaves it as it is (`Eff.quiet`,
`handle_ok`). -/
def standing (t : Thread) : List Arrival × ClusterBar × Option (Nat × Nat × Nat) :=
  (t.arrivals, t.cluster, t.top?.map fun f => (f.func, f.pc, f.phase))

/-- A change of the frame of the current call that keeps the function, the position and
the phase leaves the thread standing where it stands. -/
theorem standing_modifyTop (t : Thread) (g : Frame → Frame)
    (hg : ∀ f, (g f).func = f.func ∧ (g f).pc = f.pc ∧ (g f).phase = f.phase) :
    standing (t.modifyTop g) = standing t := by
  unfold standing Thread.modifyTop Thread.top?
  cases h : t.frames with
  | nil => simp [h]
  | cons f rest => simp [(hg f).1, (hg f).2.1, (hg f).2.2]

/-- **The effects that are not an arrival**: all but the arrival at a barrier of the CTA,
with or without a predicate for its reduction, and the arrival or wait at the barrier of
the cluster. -/
def _root_.PTX.Eff.quiet {ι : Type} : Eff ι → Bool
  | .arrive _ _ _ _ => false
  | .bring _ _ _ _  => false
  | .cluster _ _ _  => false
  | _               => true

/-- What one effect can do to the machine: nothing, replace the state of the thread that
performs it, replace the memory of a state space as that thread sees it, replace the
`mbarrier` objects of its CTA, with the shared memory or without, or replace the shared
memory of a CTA (a store to the shared memory of another CTA of the cluster). With
`keeps`, the state the thread is replaced by stands where the thread stood
(`standing`). -/
def Touched (id : ThreadId) (M M' : Machine) (keeps : Bool := false) : Prop :=
  M' = M ∨
    (∃ t, M' = M.setThread id t ∧
      (keeps = true → ∀ t0, M.thread? id = some t0 → standing t = standing t0)) ∨
    (∃ space mem, M' = M.setMem id space mem) ∨
    (∃ ms, M' = M.setMbars id.cta ms) ∨
    (∃ mem ms, M' = (M.setMem id .shared mem).setMbars id.cta ms) ∨
    ∃ c mem, M' = M.setShared c mem

theorem thread?_of_ok {s : Exec} {t : Thread} (h : thread id s = .ok t) :
    s.machine.thread? id = some t := by
  unfold thread at h
  split at h
  · cases h
  · next t' ht =>
    split at h
    · cases h
    · cases h; exact ht

/-- The state of the thread replaced by one that stands where it stood. -/
theorem touched_set {s : Exec} {t t' : Thread} (q : Bool) (ht : thread id s = .ok t)
    (hs : q = true → standing t' = standing t) :
    Touched id s.machine (setThread id t' s).machine q ∧
      ∃ used, s.oracle = used ++ (setThread id t' s).oracle :=
  ⟨.inr (.inl ⟨_, rfl, fun hq t0 h0 => by
    rw [thread?_of_ok ht] at h0
    cases h0
    exact hs hq⟩), [], rfl⟩

/-- Asking for the stack of a call changes nothing of the machine, and uses up the oracle
from the front. -/
theorem stackOf_ok {s s' : Exec} {x : Thread × Stack} (h : stackOf id s = .ok (x, s')) :
    s'.machine = s.machine ∧ thread id s = .ok x.1 ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  unfold stackOf at h
  cases ht : thread id s with
  | error e => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl, [], rfl⟩
      · cases ha : ask (.below (s.machine.launch.layout.windows.local.size + 1)) s with
        | error e => rw [ha] at h; cases h
        | ok r =>
          rw [ha] at h
          simp only at h
          split at h
          · cases h
          · cases h
            obtain ⟨hm, n, hn⟩ := ask_ok ha
            exact ⟨hm, rfl, [n], hn⟩

/-- `stacksave` changes the thread that executes it, at most. -/
theorem stackptr_ok {s s' : Exec} {x : Nat} (h : stackptr id s = .ok (x, s')) :
    Touched id s.machine s'.machine true ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  unfold stackptr at h
  cases hs : stackOf id s with
  | error e => rw [hs] at h; cases h
  | ok r =>
    rw [hs] at h
    cases h
    obtain ⟨hm, ht, used, hu⟩ := stackOf_ok hs
    refine ⟨.inr (.inl ⟨_, congrArg (fun M : Machine => M.setThread id _) hm,
      fun _ t0 h0 => ?_⟩), used, hu⟩
    rw [thread?_of_ok ht] at h0
    cases h0
    exact standing_modifyTop _ _ fun f => ⟨rfl, rfl, rfl⟩

/-- `alloca` changes the thread that executes it. -/
theorem alloca_ok {n align : Nat} {s s' : Exec} {x : Nat} (h : alloca id n align s = .ok (x, s')) :
    Touched id s.machine s'.machine true ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  unfold alloca at h
  split at h
  · cases h
  · cases hs : stackOf id s with
    | error e => rw [hs] at h; cases h
    | ok r =>
      rw [hs] at h
      simp only [Except.bind] at h
      obtain ⟨hm, ht, u0, hu0⟩ := stackOf_ok hs
      cases ha : ask (.below (r.2.machine.launch.layout.windows.local.size + 1)) r.2 with
      | error e => rw [ha] at h; cases h
      | ok b =>
        rw [ha] at h
        simp only at h
        obtain ⟨hm1, n1, hn1⟩ := ask_ok ha
        cases hv : askBits (8 * n) b.2 with
        | error e => rw [hv] at h; cases h
        | ok v =>
          rw [hv] at h
          simp only at h
          obtain ⟨hm2, n2, hn2⟩ := ask_ok hv
          split at h
          · cases h
          · split at h
            · cases h
            · cases h
              refine ⟨.inr (.inl ⟨_, congrArg (fun M : Machine => M.setThread id _)
                (hm2.trans (hm1.trans hm)), fun _ t0 h0 => ?_⟩), u0 ++ [n1, n2], ?_⟩
              · rw [thread?_of_ok ht] at h0
                cases h0
                exact standing_modifyTop _ _ fun f => ⟨rfl, rfl, rfl⟩
              · show s.oracle = (u0 ++ [n1, n2]) ++ v.2.oracle
                rw [hu0, hn1, hn2]
                simp

/-- `stackrestore` changes the thread that executes it. -/
theorem restore_ok {p : Nat} {s s' : Exec} {x : Unit} (h : restore id p s = .ok (x, s')) :
    Touched id s.machine s'.machine true ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  unfold restore at h
  cases ht : thread id s with
  | error e => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact touched_set true ht fun _ => standing_modifyTop _ _ fun f => ⟨rfl, rfl, rfl⟩
      · cases h

/-- Delivering signals changes nothing of the machine, and uses up the oracle from the
front. -/
theorem deliver_ok : ∀ (fuel : Nat) (o : Mbar) (acc : List (Mbar.Signal × Nat)) {s s' : Exec}
    {x : Mbar × List (Mbar.Signal × Nat)}, deliver fuel o acc s = .ok (x, s') →
    s'.machine = s.machine ∧ ∃ used, s.oracle = used ++ s'.oracle
  | 0, o, acc, s, s', x, h => by cases h; exact ⟨rfl, [], rfl⟩
  | fuel + 1, o, acc, s, s', x, h => by
    simp only [deliver] at h
    split at h
    · cases h; exact ⟨rfl, [], rfl⟩
    · cases hq : ask (.below (o.signals.length + 1)) s with
      | error e => rw [hq] at h; cases h
      | ok z =>
        obtain ⟨i, s1⟩ := z
        rw [hq] at h
        simp only [Except.bind] at h
        obtain ⟨hm, n, hn⟩ := ask_ok hq
        split at h
        · cases h; exact ⟨hm, [n], hn⟩
        · split at h
          · next e _ => cases e <;> cases h
          · obtain ⟨hm2, u, hu⟩ := deliver_ok fuel _ _ h
            exact ⟨hm2.trans hm, n :: u, by rw [hn, hu]; rfl⟩

/-- **What the kernel delivers is deliveries of signals at places, one after the other**
(`Mbar.landAll`): the object the handler goes on with is the object with the pending
signals at some places delivered in turn. So an operation of the handler on an object is
one of `Mbar.atOps`, with these places. -/
theorem deliver_landAll : ∀ (fuel : Nat) (o : Mbar) (acc : List (Mbar.Signal × Nat))
    {s s' : Exec} {x : Mbar × List (Mbar.Signal × Nat)}, deliver fuel o acc s = .ok (x, s') →
    ∃ is, Mbar.landAll is o = .ok x.1
  | 0, o, acc, s, s', x, h => by cases h; exact ⟨[], rfl⟩
  | fuel + 1, o, acc, s, s', x, h => by
    simp only [deliver] at h
    split at h
    · cases h; exact ⟨[], rfl⟩
    · cases hq : ask (.below (o.signals.length + 1)) s with
      | error e => rw [hq] at h; cases h
      | ok z =>
        obtain ⟨i, s1⟩ := z
        rw [hq] at h
        simp only [Except.bind] at h
        split at h
        · cases h; exact ⟨[], rfl⟩
        · next j _ =>
          split at h
          · next e _ => cases e <;> cases h
          · next y hy =>
            obtain ⟨is, his⟩ := deliver_landAll fuel _ _ h
            exact ⟨j :: is, by simp only [Mbar.landAll, hy, Except.bind]; exact his⟩

/-- Finding the object an operation is on, with its signals delivered, changes nothing of
the machine. -/
theorem mbarLive_ok {space : Option StateSpace} {addr : Nat} {s s' : Exec}
    {y : Nat × Cta × Mbar × Mbar.Seen} (h : mbarLive id space addr s = .ok (y, s')) :
    s'.machine = s.machine ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  simp only [mbarLive] at h
  cases hob : mbarObj id space addr s with
  | error e => rw [hob] at h; cases h
  | ok z =>
    rw [hob] at h
    simp only [Except.bind] at h
    cases hd : deliver z.2.2.signals.length z.2.2 [] s with
    | error e => rw [hd] at h; cases h
    | ok w =>
      obtain ⟨x, s1⟩ := w
      rw [hd] at h
      cases h
      exact deliver_ok _ _ _ hd

/-- What an operation on an `mbarrier` object can change: the objects of the CTA, and with
`inval` its shared memory; and it uses up the oracle from the front. -/
theorem mbar_ok {keeps : Bool} {space : Option StateSpace} {addr : Nat} {op : MbarOp} {s s' : Exec}
    {x : Mbar.Seen × op.result} (h : mbar id space addr op s = .ok (x, s')) :
    Touched id s.machine s'.machine keeps ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  cases op with
  | init count =>
    simp only [mbar] at h
    cases hat : mbarAt id space addr s with
    | error e => rw [hat] at h; cases h
    | ok y =>
      rw [hat] at h
      simp only [Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next e _ => cases e <;> cases h
          · cases h; exact ⟨.inr (.inr (.inr (.inl ⟨_, rfl⟩))), [], rfl⟩
  | inval =>
    simp only [mbar] at h
    cases hl : mbarLive id space addr s with
    | error e => rw [hl] at h; cases h
    | ok z =>
      obtain ⟨y, s1⟩ := z
      rw [hl] at h
      simp only [Except.bind] at h
      obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
      split at h
      · cases h
      · cases hq : askBits (8 * Mbar.size) s1 with
        | error e => rw [hq] at h; cases h
        | ok w =>
          obtain ⟨b, s2⟩ := w
          rw [hq] at h
          simp only at h
          obtain ⟨hm, n, hn⟩ := ask_ok hq
          split at h
          · cases h
          · next mem _ =>
            cases h
            refine ⟨.inr (.inr (.inr (.inr (.inl ⟨mem, y.2.1.mbars.remove y.1, ?_⟩)))), u1 ++ [n], ?_⟩
            · show (s2.machine.setMem id .shared mem).setMbars id.cta _ = _
              rw [hm, hm1]
            · rw [hu1, hn, List.append_assoc]; rfl
  | expect n =>
    simp only [mbar] at h
    cases hl : mbarLive id space addr s with
    | error e => rw [hl] at h; cases h
    | ok z =>
      obtain ⟨y, s1⟩ := z
      rw [hl] at h
      simp only [Except.bind] at h
      obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
      split at h
      · next e _ => cases e <;> cases h
      · cases h; exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1]; rfl⟩))), u1, hu1⟩
  | complete n =>
    simp only [mbar] at h
    cases hl : mbarLive id space addr s with
    | error e => rw [hl] at h; cases h
    | ok z =>
      obtain ⟨y, s1⟩ := z
      rw [hl] at h
      simp only [Except.bind] at h
      obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
      split at h
      · next e _ => cases e <;> cases h
      · cases h; exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1]; rfl⟩))), u1, hu1⟩
  | arrive count drop noComplete sync =>
    simp only [mbar] at h
    cases hl : mbarLive id space addr s with
    | error e => rw [hl] at h; cases h
    | ok z =>
      obtain ⟨y, s1⟩ := z
      rw [hl] at h
      simp only [Except.bind] at h
      obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
      split at h
      · next e _ => cases e <;> cases h
      · cases hq : askBits 64 s1 with
        | error e => rw [hq] at h; cases h
        | ok w =>
          obtain ⟨b, s2⟩ := w
          rw [hq] at h
          simp only at h
          obtain ⟨hm, n, hn⟩ := ask_ok hq
          split at h
          · cases h
            exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1, ← hm]; rfl⟩))), u1 ++ [n],
              by rw [hu1, hn, List.append_assoc]; rfl⟩
          · cases h
  | test probe sync =>
    simp only [mbar] at h
    cases hl : mbarLive id space addr s with
    | error e => rw [hl] at h; cases h
    | ok z =>
      obtain ⟨y, s1⟩ := z
      rw [hl] at h
      simp only [Except.bind] at h
      obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
      split at h
      · cases h
      · cases h; exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1]; rfl⟩))), u1, hu1⟩
      · cases h; exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1]; rfl⟩))), u1, hu1⟩

/-- What attaching a signal to an object can change: the objects of the CTA. -/
theorem track_ok {keeps : Bool} {space : Option StateSpace} {addr op bytes : Nat} {s s' : Exec}
    {x : Mbar.Seen} (h : track id space addr op bytes s = .ok (x, s')) :
    Touched id s.machine s'.machine keeps ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  simp only [track] at h
  cases hl : mbarLive id space addr s with
  | error e => rw [hl] at h; cases h
  | ok z =>
    obtain ⟨y, s1⟩ := z
    rw [hl] at h
    simp only [Except.bind] at h
    obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
    cases h
    exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1]; rfl⟩))), u1, hu1⟩

theorem arriveAsync_ok {keeps : Bool} {space : Option StateSpace} {addr : Nat} {noinc : Bool} {s s' : Exec}
    {x : Mbar.Seen} (h : arriveAsync id space addr noinc s = .ok (x, s')) :
    Touched id s.machine s'.machine keeps ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  simp only [arriveAsync] at h
  cases ht : thread id s with
  | error e => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [Except.bind] at h
    cases hl : mbarLive id space addr s with
    | error e => rw [hl] at h; cases h
    | ok z =>
      obtain ⟨y, s1⟩ := z
      rw [hl] at h
      simp only at h
      obtain ⟨hm1, u1, hu1⟩ := mbarLive_ok hl
      split at h
      · next e _ => cases e <;> cases h
      · cases h
        exact ⟨.inr (.inr (.inr (.inl ⟨_, by rw [← hm1]; rfl⟩))), u1, hu1⟩

/-- What one effect can change: nothing, the state of the thread that performs it, memory
as that thread sees it, or the `mbarrier` objects of its CTA; and it uses up the oracle
from the front. -/
theorem handle_ok {ι : Type} (e : Eff ι) {s s' : Exec} {x : ι}
    (h : handle d id e s = .ok (x, s')) :
    Touched id s.machine s'.machine e.quiet ∧ ∃ used, s.oracle = used ++ s'.oracle := by
  have same : ∀ {q : Bool} {s s' : Exec}, s' = s →
      Touched id s.machine s'.machine q ∧ ∃ used, s.oracle = used ++ s'.oracle :=
    fun h => h ▸ ⟨.inl rfl, [], rfl⟩
  have asked : ∀ {q : Bool} {c : Code} {s s' : Exec} {x : c.type}, ask c s = .ok (x, s') →
      Touched id s.machine s'.machine q ∧ ∃ used, s.oracle = used ++ s'.oracle :=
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
      | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => standing_modifyTop _ _ fun f =>
          ⟨Frame.func_writeReg _ _ _, Frame.pc_writeReg _ _ _, Frame.phase_writeReg _ _ _⟩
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
      | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => standing_modifyTop _ _ fun f => ⟨rfl, rfl, rfl⟩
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
      | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => standing_modifyTop _ _ fun f => ⟨rfl, rfl, rfl⟩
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
    | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => rfl
  | arrive a count aligned waits =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      cases ha : arrived id a count aligned waits t s.machine with
      | error err => rw [ha] at h; cases h
      | ok t' => rw [ha] at h; cases h; exact touched_set _ ht fun hq => by simp [Eff.quiet] at hq
  | cluster wait aligned sync =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      cases ha : clustered id wait aligned t s.machine with
      | error err => rw [ha] at h; cases h
      | ok t' => rw [ha] at h; cases h; exact touched_set _ ht fun hq => by simp [Eff.quiet] at hq
  | bring a count aligned b =>
    simp only [handle] at h
    split at h
    · cases ht : thread id s with
      | error err => rw [ht] at h; cases h
      | ok t =>
        rw [ht] at h
        simp only [Except.bind] at h
        cases ha : arrived id a count aligned true t s.machine with
        | error err => rw [ha] at h; cases h
        | ok t' =>
          rw [ha] at h; cases h; exact touched_set _ ht fun hq => by simp [Eff.quiet] at hq
    · cases h
  | initiate dst n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h
      · cases h; exact touched_set _ ht fun _ => rfl
  | commit =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => rfl
  | await n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => rfl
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
        · simp only [hv, ↓reduceIte, Except.bind] at h
          cases ho : askBits r.type.width s with
          | error err => rw [ho] at h; cases h
          | ok v =>
            rw [ho] at h
            simp only at h
            split at h
            · cases h
            · cases h; exact asked (c := .bits r.type.width) ho
        · simp only [hv] at h; cases h
  | activemask =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      cases ho : askBits 32 s with
      | error err => rw [ho] at h; cases h
      | ok r =>
        rw [ho] at h
        simp only at h
        split at h
        · cases h; exact asked (c := .bits 32) ho
        · cases h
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
      · exact absurd h (noMemory_ne_ok _ _ _ _)
      · split at h
        · split at h
          · cases h; exact same rfl
          · cases ho : askBits (8 * n) s with
            | error err => rw [ho] at h; cases h
            | ok r =>
              rw [ho] at h
              simp only at h
              split at h
              · cases h; exact asked (c := .bits (8 * n)) ho
              · cases h
          · cases h
        · cases h
  | store acc addr n v =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · exact absurd h (noMemory_ne_ok _ _ _ _)
      · split at h
        · split at h <;> cases h
          rcases setMem_home (id := id) acc addr s s.machine _ with ⟨sp, m, e⟩ | ⟨c, m, e⟩
          · exact ⟨.inr (.inr (.inl ⟨sp, m, e⟩)), [], rfl⟩
          · exact ⟨.inr (.inr (.inr (.inr (.inr ⟨c, m, e⟩)))), [], rfl⟩
        · cases h
  | discard acc addr n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
          exact ⟨.inr (.inr (.inl ⟨.global, _, rfl⟩)), [], rfl⟩
  | forget acc addr n =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h
      · cases h; exact same rfl
      · split at h
        · cases h
        · split at h
          · exact absurd h (noMemory_ne_ok _ _ _ _)
          · split at h
            · split at h <;> cases h
              exact ⟨.inr (.inr (.inl ⟨_, _, rfl⟩)), [], rfl⟩
            · cases h
  | mbar space addr op =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; exact mbar_ok h
  | issue =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact touched_set _ ht fun _ => rfl
  | track space addr op bytes =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; exact track_ok h
  | arriveAsync space addr noinc => simp only [handle] at h; exact arriveAsync_ok h
  | pendingOf state =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t =>
      rw [ht] at h
      simp only [Except.bind] at h
      split at h <;> cases h
      exact same rfl
  | fence f =>
    simp only [handle] at h
    cases ht : thread id s with
    | error err => rw [ht] at h; cases h
    | ok t => rw [ht] at h; cases h; exact same rfl
  | stackptr => exact stackptr_ok h
  | alloca n align => exact alloca_ok h
  | restore p => exact restore_ok h
  | choose c ok => exact asked h
  | fail f => cases h

/-- A relation between machines that every machine has to itself, that is transitive, and
that holds from a machine to the one where the state of the executing thread, the memory
it sees, the `mbarrier` objects of its CTA or the shared memory of a CTA are replaced
(a store can be to the shared memory of another CTA of the cluster, `home`), holds from
the start of a run to its end. -/
theorem run_machine (R : Machine → Machine → Prop) (refl : ∀ M, R M M)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (set : ∀ M t, R M (M.setThread id t))
    (mem : ∀ M space m, R M (M.setMem id space m))
    (mbars : ∀ M ms, R M (M.setMbars id.cta ms))
    (shared : ∀ M c m, R M (M.setShared c m))
    (p : Prog Eff α) {s s' : Exec} {a : α} (h : run d id p s = .ok (a, s')) :
    R s.machine s'.machine :=
  Prog.run_rel (handle d id) (fun s s' => R s.machine s'.machine)
    (fun _ => refl _) trans
    (fun e _ _ _ he => by
      rcases (handle_ok e he).1 with h | ⟨t, h, _⟩ | ⟨space, m, h⟩ | ⟨ms, h⟩ | ⟨m, ms, h⟩ | ⟨c, m, h⟩ <;>
        rw [h]
      · exact refl _
      · exact set _ t
      · exact mem _ space m
      · exact mbars _ ms
      · exact trans (mem _ _ m) (mbars _ ms)
      · exact shared _ c m)
    p h

/-- The launch record does not change. -/
theorem run_launch (p : Prog Eff α) {s s' : Exec} {a : α} (h : run d id p s = .ok (a, s')) :
    s'.machine.launch = s.machine.launch :=
  run_machine (fun M M' => M'.launch = M.launch) (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun _ _ => Machine.launch_setThread _ _ _) (fun _ _ _ => Machine.launch_setMem _ _ _ _)
    (fun _ _ => rfl) (fun _ _ _ => Machine.launch_setShared _ _ _) p h

/-- The state of every other thread does not change: its calls, its registers and its
local memory. -/
theorem run_thread_of_ne (p : Prog Eff α) {s s' : Exec} {a : α} {id' : ThreadId}
    (hne : id ≠ id') (h : run d id p s = .ok (a, s')) :
    s'.machine.thread? id' = s.machine.thread? id' :=
  run_machine (fun M M' => M'.thread? id' = M.thread? id') (fun _ => rfl)
    (fun h1 h2 => h2.trans h1) (fun _ t => Machine.thread?_setThread_of_ne _ t hne)
    (fun _ space m => Machine.thread?_setMem_of_ne _ space m hne)
    (fun _ _ => Machine.thread?_setMbars _ _ _ _)
    (fun _ _ _ => Machine.thread?_setShared _ _ _ _) p h

/-- The oracle is only used up, from the front. -/
theorem run_oracle (p : Prog Eff α) {s s' : Exec} {a : α} (h : run d id p s = .ok (a, s')) :
    ∃ used, s.oracle = used ++ s'.oracle :=
  Prog.run_rel (handle d id) (fun s s' => ∃ used, s.oracle = used ++ s'.oracle)
    (fun _ => ⟨[], rfl⟩)
    (fun ⟨u1, h1⟩ ⟨u2, h2⟩ => ⟨u1 ++ u2, by rw [h1, h2, List.append_assoc]⟩)
    (fun e _ _ _ he => (handle_ok e he).2)
    p h

/-! ## Programs that perform no arrival -/

/-- **A program that performs no arrival**: none of its effects, whatever the answers to
them, is an arrival at a barrier (`Eff.quiet`). Every instruction but the barriers has
such a program. -/
inductive Calm {α : Type} : Prog Eff α → Prop
  | pure (a : α) : Calm (.pure a)
  | step {ι : Type} (e : Eff ι) (k : ι → Prog Eff α) :
    e.quiet = true → (∀ x, Calm (k x)) → Calm (.step e k)

theorem Calm.perform {ι : Type} (e : Eff ι) (h : e.quiet = true) : Calm (Prog.perform e) :=
  .step e _ h fun x => .pure x

theorem Calm.bind {p : Prog Eff α} {f : α → Prog Eff β} (hp : Calm p)
    (hf : ∀ a, Calm (f a)) : Calm (p.bind f) := by
  induction hp with
  | pure a => exact hf a
  | step e k hq _ ih => exact .step e _ hq fun x => ih x

theorem Calm.fail (f : Failure) : Calm (Sem.fail f : Prog Eff α) :=
  .step _ _ rfl fun x => nomatch x

/-- A memory of a thread replaced: the thread stands where it stood. -/
theorem setMem_stands (M : Machine) (space : StateSpace) (mem : Mem) {t0 : Thread}
    (h0 : M.thread? id = some t0) :
    ∃ t1, (M.setMem id space mem).thread? id = some t1 ∧ standing t1 = standing t0 := by
  cases space <;> simp only [Machine.setMem] <;> first
    | exact ⟨t0, h0, rfl⟩
    | exact ⟨t0, by rw [Machine.thread?_setShared]; exact h0, rfl⟩
    | (rw [h0]
       exact ⟨_, Machine.thread?_setThread_same _ _ _ (by rw [h0]; rfl), rfl⟩)

/-- **What an effect that is not an arrival touches leaves the thread standing where it
stood.** -/
theorem Touched.stands {M M' : Machine} (h : Touched id M M' true) {t0 : Thread}
    (h0 : M.thread? id = some t0) :
    ∃ t1, M'.thread? id = some t1 ∧ Interp.standing t1 = Interp.standing t0 := by
  rcases h with h | ⟨t, h, hs⟩ | ⟨space, mem, h⟩ | ⟨ms, h⟩ | ⟨mem, ms, h⟩ | ⟨c, mem, h⟩ <;>
    subst h
  · exact ⟨t0, h0, rfl⟩
  · exact ⟨t, Machine.thread?_setThread_same _ _ _ (by rw [h0]; rfl), hs rfl t0 h0⟩
  · exact setMem_stands M space mem h0
  · exact ⟨t0, by rw [Machine.thread?_setMbars]; exact h0, rfl⟩
  · obtain ⟨t1, h1, e⟩ := setMem_stands M .shared mem h0
    exact ⟨t1, by rw [Machine.thread?_setMbars]; exact h1, e⟩
  · exact ⟨t0, by rw [Machine.thread?_setShared]; exact h0, rfl⟩

/-- **A run of a program that performs no arrival leaves the thread standing where it
stood**: with the arrivals it had, what it had done at the barrier of its cluster, and in
the same function, at the same position, in the same phase. -/
theorem Calm.run_stands {p : Prog Eff α} (hc : Calm p) : ∀ {s s' : Exec} {a : α} {t0 : Thread},
    run d id p s = .ok (a, s') → s.machine.thread? id = some t0 →
    ∃ t1, s'.machine.thread? id = some t1 ∧ standing t1 = standing t0 := by
  induction hc with
  | pure b =>
    intro s s' a t0 h h0
    have h2 : (Except.ok (b, s) : Except Stop (α × Exec)) = .ok (a, s') := h
    cases h2
    exact ⟨t0, h0, rfl⟩
  | step e k hq _ ih =>
    intro s s' a t0 h h0
    unfold run at h
    rw [Prog.run_step_apply] at h
    cases hx : handle d id e s with
    | error err => rw [hx] at h; cases h
    | ok r =>
      obtain ⟨x, s1⟩ := r
      rw [hx] at h
      have hT := (handle_ok e hx).1
      rw [hq] at hT
      obtain ⟨t1, h1, e1⟩ := hT.stands h0
      obtain ⟨t2, h2, e2⟩ := ih x h h1
      exact ⟨t2, h2, e2.trans e1⟩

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

@[simp] theorem admitted_cluster (wait aligned sync : Bool) (s : Exec) :
    Admitted d id (Sem.cluster wait aligned sync) s :=
  (admitted_perform (.cluster wait aligned sync) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_activemask (s : Exec) : Admitted d id Sem.activemask s :=
  (admitted_perform .activemask s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_arriveAsync (space : Option StateSpace) (addr : Nat) (noinc : Bool)
    (s : Exec) : Admitted d id (Sem.arriveAsync space addr noinc) s := by
  unfold Sem.arriveAsync
  rw [admitted_bind]
  exact ⟨(admitted_perform _ s).mpr fun _ _ _ => trivial, fun _ _ _ => admitted_pure _ _⟩

@[simp] theorem admitted_setCarry (k : FlagKind) (c : Bool) (s : Exec) :
    Admitted d id (Sem.setCarry k c) s :=
  (admitted_perform (.setCarry k c) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_arrive (a : Nat) (count : Option Nat) (aligned waits : Bool) (s : Exec) :
    Admitted d id (Sem.arrive a count aligned waits) s :=
  (admitted_perform (.arrive a count aligned waits) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_bring (a : Nat) (count : Option Nat) (aligned : Bool) (b : Brought)
    (s : Exec) : Admitted d id (Sem.bring a count aligned b) s :=
  (admitted_perform (.bring a count aligned b) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_initiate (dst n : Nat) (s : Exec) :
    Admitted d id (Sem.initiate dst n) s :=
  (admitted_perform (.initiate dst n) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_commit (s : Exec) : Admitted d id Sem.commit s :=
  (admitted_perform .commit s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_await (n : Nat) (s : Exec) : Admitted d id (Sem.await n) s :=
  (admitted_perform (.await n) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_mbar (space : Option StateSpace) (addr : Nat) (op : MbarOp) (s : Exec) :
    Admitted d id (Sem.mbar space addr op) s := by
  unfold Sem.mbar
  rw [admitted_bind]
  exact ⟨(admitted_perform _ s).mpr fun _ _ _ => trivial, fun _ _ _ => admitted_pure _ _⟩

@[simp] theorem admitted_issue (s : Exec) : Admitted d id Sem.issue s :=
  (admitted_perform .issue s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_track (space : Option StateSpace) (addr op bytes : Nat) (s : Exec) :
    Admitted d id (Sem.track space addr op bytes) s := by
  unfold Sem.track
  rw [admitted_bind]
  exact ⟨(admitted_perform _ s).mpr fun _ _ _ => trivial, fun _ _ _ => admitted_pure _ _⟩

@[simp] theorem admitted_pendingOf (state : BitVec 64) (s : Exec) :
    Admitted d id (Sem.pendingOf state) s :=
  (admitted_perform (.pendingOf state) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_fence (f : Fence) (s : Exec) : Admitted d id (Sem.fence f) s :=
  (admitted_perform (.fence f) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_forget (acc : Access) (addr n : Nat) (s : Exec) :
    Admitted d id (Sem.forget acc addr n) s :=
  (admitted_perform (.forget acc addr n) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_discard (acc : Access) (addr n : Nat) (s : Exec) :
    Admitted d id (Sem.discard acc addr n) s :=
  (admitted_perform (.discard acc addr n) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_stackptr (s : Exec) : Admitted d id Sem.stackptr s :=
  (admitted_perform .stackptr s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_alloca (n align : Nat) (s : Exec) :
    Admitted d id (Sem.alloca n align) s :=
  (admitted_perform (.alloca n align) s).mpr fun _ _ _ => trivial

@[simp] theorem admitted_restore (p : Nat) (s : Exec) : Admitted d id (Sem.restore p) s :=
  (admitted_perform (.restore p) s).mpr fun _ _ _ => trivial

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
