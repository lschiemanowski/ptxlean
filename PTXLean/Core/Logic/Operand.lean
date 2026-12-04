module

public import PTXLean.Core.Interp
public import PTXLean.Core.Step

/-!
# Logic: operands

What an instruction does is stated as a law about its program: from a state in which its
operands have these values, the program has this one behaviour (`Interp.Behaves`). This
file has what such a law is stated and proved with, for the two things every instruction
does, reading sources and writing a destination.

* `Interp.Reads d id t a s x`: thread `id` reads the operand `a` as the bits `x`, with an
  instruction of type `t`, in the state `s`. It covers a register, a component of a vector
  register, a constant, `!p`, and a special register the launch gives (`reads_reg`,
  `reads_comp`, `reads_imm`, `reads_notReg`, `reads_sreg`, `reads_sreg_comp` for one like
  `%tid.x`), so a law is stated once for all of them.
* `Interp.Writes d id t a s`: thread `id` can write to the destination `a`, and
  `Interp.setDest id t a v s` is the state afterwards (`writes_reg`, `writes_comp`,
  `writes_bucket`). The state afterwards is given, not described: everything a write does
  not change is unchanged because `setDest` does not change it (`oracle_setDest`,
  `launch_setDest`, `thread?_setDest_of_ne`, `thread_setDest_reg`). A destination that
  can be written can still be written after another one was set (`Writes.after_setDest`), for
  an instruction with two results.
* `Reads.behaves_bind`, `Writes.behaves_bind`: what follows a read behaves as it does with
  the value read, and what follows a write as it does from the state `setDest` gives.
  With `Interp.behaves_pure` these are the rules a law about a program of reads, a
  computation and a write is proved with, without unfolding the interpreter
  (`Instructions/Mov.lean`, `Instructions/Add.lean`).
* `Interp.behaves_iff_of_behaves`: a behaviour is the only one, so a law that gives one
  behaviour gives all of them. `Interp.behaves_bind_of_ok`: what follows a program that
  behaves with a result behaves as it does with that result; the two rules above are
  cases of it.

Not here: a read the oracle answers (a special register that varies; the rule for a
question to the oracle is in `Logic/Oracle.lean`), memory, and the laws that say when a
read or a write is undefined.
-/

@[expose] public section

namespace PTX

universe u

namespace Interp

variable {Form : Type u} {α β : Type} {d : Decls} {id : ThreadId}

/-- A behaviour is the only one. -/
theorem behaves_iff_of_behaves {p : Prog Eff α} {s : Exec} {o : Except Failure (α × Exec)}
    (h : Behaves d id p s o) (out : Except Failure (α × Exec)) :
    Behaves d id p s out ↔ out = o :=
  ⟨fun h' => behaves_unique p h' h, fun e => e ▸ h⟩

/-- What follows a program that behaves with a result behaves as it does with that result,
from the state the program left. -/
theorem behaves_bind_of_ok {p : Prog Eff α} {s s' : Exec} {a : α}
    (h : Behaves d id p s (.ok (a, s'))) (f : α → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id (p.bind f) s out ↔ Behaves d id (f a) s' out := by
  rw [Interp.behaves_bind]
  constructor
  · rintro (⟨a', s'', h1, h2⟩ | ⟨e, h1, _⟩)
    · have := Interp.behaves_unique _ h1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact h2
    · have := Interp.behaves_unique _ h1 h
      cases this
  · exact fun h2 => .inl ⟨a, s', h, h2⟩

/-- What follows a question about the context behaves as it does with the answer: the
configuration, the windows, the addresses of the functions and the call tables, which do
not depend on the state of the threads. -/
theorem behaves_ctx_bind (f : Ctx → Prog Eff β) (s : Exec) (out : Except Failure (β × Exec)) :
    Behaves d id (Sem.ctx.bind f) s out ↔
      Behaves d id (f (Ctx.mk d.config s.machine.launch.layout.windows
        s.machine.launch.layout.funcs d.tables d.elems)) s out :=
  behaves_bind_of_ok ⟨admitted_ctx s, run_ctx s⟩ f out

/-- A thread that is running is a thread of the machine. -/
theorem thread?_of_thread {s : Exec} {th : Thread} (h : thread id s = .ok th) :
    s.machine.thread? id = some th ∧ th.done = false := by
  unfold thread at h
  split at h
  · cases h
  · next t ht =>
    split at h
    · cases h
    · next hd => cases h; exact ⟨ht, by simpa using hd⟩

theorem thread_of_thread? {s : Exec} {th : Thread} (h : s.machine.thread? id = some th)
    (hd : th.done = false) : thread id s = .ok th := by
  simp [thread, h, hd]

/-! ## Reading an operand -/

/-- **Thread `id` reads the operand `a` as `x`**, for an instruction of type `t`: `Sem.read`
ends with `x` and leaves the state as it is. An operand the oracle answers for (a special
register that varies) is not read in this sense. -/
def Reads (d : Decls) (id : ThreadId) (t : DataType) (a : LAtom) (s : Exec)
    (x : BitVec t.width) (fit : Fit := .exact) : Prop :=
  run d id (Sem.read t a fit) s = .ok (x, s)

/-- Reading is a behaviour: it asks nothing of the oracle. -/
theorem Reads.behaves {t : DataType} {a : LAtom} {s : Exec} {x : BitVec t.width} {fit : Fit}
    (h : Reads d id t a s x fit) : Behaves d id (Sem.read t a fit) s (.ok (x, s)) :=
  ⟨admitted_read _ _ _ _, h⟩

/-- An operand reads as one value. -/
theorem Reads.unique {t : DataType} {a : LAtom} {s : Exec} {x y : BitVec t.width} {fit : Fit}
    (h1 : Reads d id t a s x fit) (h2 : Reads d id t a s y fit) : x = y := by
  have := h1.symm.trans h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at this
  exact this.1

/-- What follows a read behaves as it does with the value read. -/
theorem Reads.behaves_bind {t : DataType} {a : LAtom} {s : Exec} {x : BitVec t.width} {fit : Fit}
    (h : Reads d id t a s x fit) (f : BitVec t.width → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.read t a fit).bind f) s out ↔ Behaves d id (f x) s out :=
  behaves_bind_of_ok h.behaves f out

/-- A scalar register that was written reads as its low bits. -/
theorem reads_reg {t : DataType} {r : RegRef} {fit : Fit} {s : Exec} {th : Thread}
    {v : BitVec r.type.width} (h1 : r.type.len = 1) (h2 : fit.accepts t r.type.base = true)
    (hr : d.hasReg r = true) (ht : thread id s = .ok th) (hv : th.readReg r = some v) :
    Reads d id t (.reg r none) s (t.narrow v) fit := by
  unfold Reads
  rw [Sem.read_reg t r fit h1 h2,
    run_bind_of_ok _ _ (a := v) (s' := s) (by rw [run_readReg r hr ht, hv])]
  rfl

/-- A component of a vector register that was written reads as its low bits. -/
theorem reads_comp {t : DataType} {r : RegRef} {i : Fin 4} {fit : Fit} {s : Exec} {th : Thread}
    {v : BitVec r.type.base.width} (h1 : r.type.selects i.val = true)
    (h2 : fit.accepts t r.type.base = true) (hr : d.hasReg r = true)
    (ht : thread id s = .ok th) (hv : th.readComp r i.val = some v) :
    Reads d id t (.reg r (some i)) s (t.narrow v) fit := by
  unfold Reads
  rw [Sem.read_comp t r i fit h1 h2,
    run_bind_of_ok _ _ (a := v) (s' := s) (by rw [run_readComp r _ hr ht, hv])]
  rfl

/-- A constant reads as its bits in the type of the instruction. -/
theorem reads_imm {t : DataType} {c : Const} {fit : Fit} {s : Exec} {v : BitVec t.width}
    (h : c.toBits? t = some v) : Reads d id t (.imm c) s v fit := by
  unfold Reads
  rw [Sem.read_imm t c fit h]
  rfl

/-- `!p` reads as the complement of the predicate register. -/
theorem reads_notReg {r : RegRef} {fit : Fit} {s : Exec} {th : Thread} {v : BitVec r.type.width}
    (h : r.type = ⟨.pred, 1⟩) (hr : d.hasReg r = true) (ht : thread id s = .ok th)
    (hv : th.readReg r = some v) :
    Reads d id .pred (.notReg r) s (DataType.pred.narrow (~~~v)) fit := by
  unfold Reads
  have : Sem.read .pred (.notReg r) fit =
      (Sem.readReg r).bind fun v => .pure (DataType.pred.narrow (~~~v)) := by
    simp [Sem.read, h]
  rw [this, run_bind_of_ok _ _ (a := v) (s' := s) (by rw [run_readReg r hr ht, hv])]
  rfl

/-- A special register whose value the launch and the position give reads as that. -/
theorem reads_sreg {t : DataType} {r : SpecialReg} {fit : Fit} {s : Exec} {th : Thread}
    {v : BitVec r.type.width} (h1 : r.type.len = 1) (h2 : fit.acceptsSreg t r = true)
    (ht : thread id s = .ok th) (hv : s.machine.launch.sreg? id r = some v) :
    Reads d id t (.sreg r none) s (t.narrow v) fit := by
  unfold Reads
  have : Sem.read t (.sreg r none) fit = (Sem.sreg r).bind fun v => .pure (t.narrow v) := by
    simp [Sem.read, h1, h2]
  rw [this, run_bind_of_ok _ _ (a := v) (s' := s) (run_sreg r ht hv)]
  rfl

/-- A component of a vector special register whose value the launch and the position
give, such as `%tid.x`, reads as that component. -/
theorem reads_sreg_comp {t : DataType} {r : SpecialReg} {i : Fin 4} {fit : Fit} {s : Exec}
    {th : Thread} {v : BitVec r.type.width} (h1 : r.type.selects i.val = true)
    (h2 : fit.acceptsSreg t r = true) (ht : thread id s = .ok th)
    (hv : s.machine.launch.sreg? id r = some v) :
    Reads d id t (.sreg r (some i)) s (t.narrow (r.type.component v i)) fit := by
  unfold Reads
  have : Sem.read t (.sreg r (some i)) fit =
      (Sem.sreg r).bind fun v => .pure (t.narrow (r.type.component v i)) := by
    simp [Sem.read, h1, h2]
  rw [this, run_bind_of_ok _ _ (a := v) (s' := s) (run_sreg r ht hv)]
  rfl

/-! ## Writing to a destination -/

/-- **The state after thread `id` wrote `v` to the destination `a`**, for an instruction of
type `t`: the register or the component is set, widened to its declared width; the bit
bucket and a thread that does not exist leave the state as it is. -/
def setDest (id : ThreadId) (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) : Exec :=
  match a, s.machine.thread? id with
  | .reg r none, some th     => setThread id (th.writeReg r (t.widen _ v)) s
  | .reg r (some i), some th => setThread id (th.writeComp r i.val (t.widen _ v)) s
  | _, _                     => s

/-- **Thread `id` can write to the destination `a`**, for an instruction of type `t`:
`Sem.write` ends, in the state `setDest` gives, for every value. -/
def Writes (d : Decls) (id : ThreadId) (t : DataType) (a : LAtom) (s : Exec)
    (fit : Fit := .exact) : Prop :=
  ∀ v : BitVec t.width, run d id (Sem.write t a v fit) s = .ok ((), setDest id t a v s)

/-- Writing is a behaviour: it asks nothing of the oracle. -/
theorem Writes.behaves {t : DataType} {a : LAtom} {s : Exec} {fit : Fit}
    (h : Writes d id t a s fit) (v : BitVec t.width) :
    Behaves d id (Sem.write t a v fit) s (.ok ((), setDest id t a v s)) :=
  ⟨admitted_write _ _ _ _ _, h v⟩

/-- What follows a write behaves as it does from the state with the destination set. -/
theorem Writes.behaves_bind {t : DataType} {a : LAtom} {s : Exec} {fit : Fit}
    (h : Writes d id t a s fit) (v : BitVec t.width) (f : Unit → Prog Eff β)
    (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.write t a v fit).bind f) s out ↔
      Behaves d id (f ()) (setDest id t a v s) out :=
  behaves_bind_of_ok (h.behaves v) f out

/-- A declared scalar register that fits the type can be written. -/
theorem writes_reg {t : DataType} {r : RegRef} {fit : Fit} {s : Exec} {th : Thread}
    (h1 : r.type.len = 1) (h2 : fit.accepts t r.type.base = true) (hr : d.hasReg r = true)
    (ht : thread id s = .ok th) : Writes d id t (.reg r none) s fit := by
  intro v
  rw [Sem.write_reg t r v fit h1 h2, run_writeReg r _ hr ht]
  simp [setDest, (thread?_of_thread ht).1]

/-- A component of a declared vector register that fits the type can be written. -/
theorem writes_comp {t : DataType} {r : RegRef} {i : Fin 4} {fit : Fit} {s : Exec} {th : Thread}
    (h1 : r.type.selects i.val = true) (h2 : fit.accepts t r.type.base = true)
    (hr : d.hasReg r = true) (ht : thread id s = .ok th) :
    Writes d id t (.reg r (some i)) s fit := by
  intro v
  rw [Sem.write_comp t r i v fit h1 h2, run_writeComp r _ _ hr ht]
  simp [setDest, (thread?_of_thread ht).1]

/-- The bit bucket can be written. -/
theorem writes_bucket {t : DataType} {fit : Fit} {s : Exec} : Writes d id t .bucket s fit :=
  fun _ => rfl

/-! ## What setting a destination changes -/

@[simp] theorem oracle_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    (setDest id t a v s).oracle = s.oracle := by
  unfold setDest; split <;> rfl

@[simp] theorem launch_setDest (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec) :
    (setDest id t a v s).machine.launch = s.machine.launch := by
  unfold setDest; split <;> simp [setThread]

/-- Setting a destination leaves every other thread as it is. -/
theorem thread?_setDest_of_ne (t : DataType) (a : LAtom) (v : BitVec t.width) (s : Exec)
    {id' : ThreadId} (h : id ≠ id') :
    (setDest id t a v s).machine.thread? id' = s.machine.thread? id' := by
  unfold setDest; split <;> simp [setThread, Machine.thread?_setThread_of_ne _ _ h]

/-- After a register was set, the thread is the old one with the register written. -/
theorem thread_setDest_reg {t : DataType} {r : RegRef} {s : Exec} {th : Thread}
    (v : BitVec t.width) (ht : thread id s = .ok th) :
    thread id (setDest id t (.reg r none) v s) = .ok (th.writeReg r (t.widen _ v)) := by
  obtain ⟨h1, h2⟩ := thread?_of_thread ht
  apply thread_of_thread?
  · simp only [setDest, h1, setThread]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h1]; rfl)
  · simpa [Thread.writeReg] using h2

/-- After a component was set, the thread is the old one with the component written. -/
theorem thread_setDest_comp {t : DataType} {r : RegRef} {i : Fin 4} {s : Exec} {th : Thread}
    (v : BitVec t.width) (ht : thread id s = .ok th) :
    thread id (setDest id t (.reg r (some i)) v s) =
      .ok (th.writeComp r i.val (t.widen _ v)) := by
  obtain ⟨h1, h2⟩ := thread?_of_thread ht
  apply thread_of_thread?
  · simp only [setDest, h1, setThread]
    exact Machine.thread?_setThread_same _ _ _ (by rw [h1]; rfl)
  · simpa [Thread.writeComp] using h2

/-- A thread that is running is still running after a destination was set. -/
theorem thread_setDest {t : DataType} {a : LAtom} (v : BitVec t.width) {s : Exec} {th : Thread}
    (ht : thread id s = .ok th) : ∃ th', thread id (setDest id t a v s) = .ok th' := by
  cases a with
  | reg r c =>
    cases c with
    | none   => exact ⟨_, thread_setDest_reg v ht⟩
    | some i => exact ⟨_, thread_setDest_comp v ht⟩
  | _ => exact ⟨th, by simpa [setDest] using ht⟩

@[simp] theorem setDest_bucket (t : DataType) (v : BitVec t.width) (s : Exec) :
    setDest id t .bucket v s = s := by
  unfold setDest; split <;> simp_all

/-! ## Two writes in a row -/

/-- A register that can be written fits the type, is declared, and its thread is
running. -/
theorem Writes.reg_inv {t : DataType} {r : RegRef} {s : Exec} {fit : Fit}
    (h : Writes d id t (.reg r none) s fit) :
    r.type.len = 1 ∧ fit.accepts t r.type.base = true ∧ d.hasReg r = true ∧
      ∃ th, thread id s = .ok th := by
  have hv := h 0
  have e : Sem.write t (.reg r none) 0 fit =
      if (r.type.len == 1 && fit.accepts t r.type.base) = true then
        Sem.writeReg r (t.widen _ 0)
      else Sem.unsupported "a register operand that does not fit the instruction type" := rfl
  rw [e] at hv
  by_cases hc : (r.type.len == 1 && fit.accepts t r.type.base) = true
  · simp only [hc, ↓reduceIte] at hv
    have hc' := hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    by_cases hr : d.hasReg r = true
    · refine ⟨hc'.1, hc'.2, hr, ?_⟩
      cases hth : thread id s with
      | ok th => exact ⟨th, rfl⟩
      | error err =>
        rw [Sem.writeReg, run_perform] at hv
        simp only [handle, hr, hth, ↓reduceIte] at hv
        cases hv
    · rw [run_writeReg_of_not_hasReg _ _ _ (by simpa using hr)] at hv
      cases hv
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv
    unfold Sem.unsupported at hv
    rw [run_fail] at hv
    cases hv

/-- A component that can be written fits the type, is declared, and its thread is
running. -/
theorem Writes.comp_inv {t : DataType} {r : RegRef} {i : Fin 4} {s : Exec} {fit : Fit}
    (h : Writes d id t (.reg r (some i)) s fit) :
    r.type.selects i.val = true ∧ fit.accepts t r.type.base = true ∧ d.hasReg r = true ∧
      ∃ th, thread id s = .ok th := by
  have hv := h 0
  by_cases hc : r.type.selects i.val = true ∧ fit.accepts t r.type.base = true
  · rw [Sem.write_comp t r i 0 fit hc.1 hc.2] at hv
    by_cases hr : d.hasReg r = true
    · refine ⟨hc.1, hc.2, hr, ?_⟩
      cases hth : thread id s with
      | ok th => exact ⟨th, rfl⟩
      | error err =>
        rw [Sem.writeComp, run_perform] at hv
        simp only [handle, hr, hth, ↓reduceIte] at hv
        cases hv
    · rw [Sem.writeComp, run_perform] at hv
      simp only [handle, hr] at hv
      cases hv
  · have e : Sem.write t (.reg r (some i)) 0 fit =
        Sem.unsupported "a vector component that does not fit the instruction type" := by
      simp [Sem.write, hc]
    rw [e] at hv
    unfold Sem.unsupported at hv
    rw [run_fail] at hv
    cases hv

/-- **A destination that can be written can still be written after another destination
was set.** -/
theorem Writes.after_setDest {t : DataType} {a : LAtom} {s : Exec} {fit : Fit}
    (h : Writes d id t a s fit) (t' : DataType) (a' : LAtom) (v' : BitVec t'.width) :
    Writes d id t a (Interp.setDest id t' a' v' s) fit := by
  cases a with
  | bucket => exact writes_bucket
  | reg r c =>
    cases c with
    | none =>
      obtain ⟨h1, h2, hr, th, hth⟩ := h.reg_inv
      obtain ⟨th', hth'⟩ := thread_setDest (t := t') (a := a') v' hth
      exact writes_reg h1 h2 hr hth'
    | some i =>
      obtain ⟨h1, h2, hr, th, hth⟩ := h.comp_inv
      obtain ⟨th', hth'⟩ := thread_setDest (t := t') (a := a') v' hth
      exact writes_comp h1 h2 hr hth'
  | _ =>
    exfalso
    have hv := h 0
    unfold Sem.write Sem.unsupported at hv
    rw [run_fail] at hv
    cases hv

/-! ## Several sources -/

@[simp] theorem admitted_readAll (t : DataType) (fit : Fit) :
    ∀ (as : List LAtom) (s : Exec), Admitted d id (Sem.readAll t fit as) s
  | [], s => admitted_pure _ _
  | a :: as, s => by
    show Admitted d id ((Sem.read t a fit).bind fun v =>
      (Sem.readAll t fit as).bind fun vs => .pure (v :: vs)) s
    rw [admitted_bind]
    refine ⟨admitted_read _ _ _ _, fun v s' _ => ?_⟩
    rw [admitted_bind]
    exact ⟨admitted_readAll t fit as s', fun _ _ _ => admitted_pure _ _⟩

/-- **Thread `id` reads the operands `as` as the values `xs`**, one for one. -/
inductive ReadsAll (d : Decls) (id : ThreadId) (t : DataType) (s : Exec) (fit : Fit) :
    List LAtom → List (BitVec t.width) → Prop where
  | nil : ReadsAll d id t s fit [] []
  | cons {a : LAtom} {as : List LAtom} {x : BitVec t.width} {xs : List (BitVec t.width)}
      (h : Reads d id t a s x fit) (hs : ReadsAll d id t s fit as xs) :
      ReadsAll d id t s fit (a :: as) (x :: xs)

/-- **Operands that each read as a value read as the list of the values**, and the state
is as it was. -/
theorem run_readAll {t : DataType} {fit : Fit} {s : Exec} :
    ∀ {as : List LAtom} {xs : List (BitVec t.width)},
      ReadsAll d id t s fit as xs → run d id (Sem.readAll t fit as) s = .ok (xs, s)
  | _, _, .nil => rfl
  | a :: as, x :: xs, .cons h hs => by
    show run d id ((Sem.read t a fit).bind fun v =>
      (Sem.readAll t fit as).bind fun vs => .pure (v :: vs)) s = _
    rw [run_bind_of_ok _ _ h, run_bind_of_ok _ _ (run_readAll hs)]
    rfl

/-- What follows the reading of several operands behaves as it does with their values. -/
theorem behaves_readAll_bind {t : DataType} {fit : Fit} {s : Exec} {as : List LAtom}
    {xs : List (BitVec t.width)} (h : ReadsAll d id t s fit as xs)
    (f : List (BitVec t.width) → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.readAll t fit as).bind f) s out ↔ Behaves d id (f xs) s out :=
  behaves_bind_of_ok ⟨admitted_readAll _ _ _ _, run_readAll h⟩ f out

/-! ## Several destinations -/

/-- The state after thread `id` set destinations to values, one for one, in order. -/
def setDests (id : ThreadId) (t : DataType) : List LAtom → List (BitVec t.width) → Exec → Exec
  | a :: as, v :: vs, s => setDests id t as vs (setDest id t a v s)
  | _, _, s             => s

@[simp] theorem admitted_writeAll (t : DataType) (fit : Fit) :
    ∀ (as : List LAtom) (vs : List (BitVec t.width)) (s : Exec),
      Admitted d id (Sem.writeAll t fit as vs) s
  | [], _, s => admitted_pure _ _
  | _ :: _, [], s => admitted_pure _ _
  | a :: as, v :: vs, s => by
    show Admitted d id ((Sem.write t a v fit).bind fun _ => Sem.writeAll t fit as vs) s
    rw [admitted_bind]
    exact ⟨admitted_write _ _ _ _ _, fun _ s' _ => admitted_writeAll t fit as vs s'⟩

/-- **Destinations that can each be written can be written one after the other**, and the
state afterwards is `setDests`. -/
theorem run_writeAll {t : DataType} {fit : Fit} :
    ∀ (as : List LAtom) (vs : List (BitVec t.width)) {s : Exec},
      (∀ a ∈ as, Writes d id t a s fit) →
      run d id (Sem.writeAll t fit as vs) s = .ok ((), setDests id t as vs s)
  | [], _, s, _ => rfl
  | _ :: _, [], s, _ => rfl
  | a :: as, v :: vs, s, h => by
    show run d id ((Sem.write t a v fit).bind fun _ => Sem.writeAll t fit as vs) s = _
    rw [run_bind_of_ok _ _ (h a List.mem_cons_self v)]
    exact run_writeAll as vs fun b hb => (h b (List.mem_cons_of_mem _ hb)).after_setDest t a v

theorem behaves_writeAll {t : DataType} {fit : Fit} (as : List LAtom) (vs : List (BitVec t.width))
    {s : Exec} (h : ∀ a ∈ as, Writes d id t a s fit) :
    Behaves d id (Sem.writeAll t fit as vs) s (.ok ((), setDests id t as vs s)) :=
  ⟨admitted_writeAll _ _ _ _ _, run_writeAll as vs h⟩

/-- What follows the writing of several destinations behaves as it does from the state
with them set. -/
theorem behaves_writeAll_bind {t : DataType} {fit : Fit} (as : List LAtom)
    (vs : List (BitVec t.width)) {s : Exec} (h : ∀ a ∈ as, Writes d id t a s fit)
    (f : Unit → Prog Eff β) (out : Except Failure (β × Exec)) :
    Behaves d id ((Sem.writeAll t fit as vs).bind f) s out ↔
      Behaves d id (f ()) (setDests id t as vs s) out :=
  behaves_bind_of_ok (behaves_writeAll as vs h) f out

/-- A thread that is running is still running after destinations were set. -/
theorem thread_setDests {t : DataType} : ∀ (as : List LAtom) (vs : List (BitVec t.width))
    {s : Exec} {th : Thread}, thread id s = .ok th → ∃ th', thread id (setDests id t as vs s) = .ok th'
  | [], _, s, th, h => ⟨th, h⟩
  | _ :: _, [], s, th, h => ⟨th, h⟩
  | a :: as, v :: vs, s, th, h => by
    obtain ⟨th1, h1⟩ := thread_setDest (t := t) (a := a) v h
    exact thread_setDests as vs h1

end Interp

end PTX
