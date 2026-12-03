module

public import Kernels.Counter.Basic

/-!
# A counter that every thread of a launch adds to: the proof

`counts`: for every launch of the kernel (`Kernels/Counter/Basic.lean`) whose argument is
the address of a word of global memory that can be read and written,

* no behaviour fails, **whatever the schedule**;
* whenever all threads have exited, the word holds what it held at the start plus the sum
  of what the threads add (`addend`: `%tid.x + 1` each), taken in 32 bits;
* and there is a schedule under which all threads exit.

So no addition is lost, from the launch on. `Tests/Instructions/AtomLaw.lean` says the same
of threads that already stand at the `atom.add` with their registers set; here every
thread begins at its first instruction with nothing in its registers, and a thread may be
anywhere in its setup while others add.

The proof is an invariant of the states a schedule can reach (`Inv`). Of every thread
that has not added it says where it is and what its registers hold by then (`Stage`):
before the load of the address, before `%tid.x` is read, before the number is computed, or
at the `atom.add`. The threads that have added are a list, and the word holds the start
value plus the sum of their numbers. Every step of a running thread keeps the invariant
(`inv_step`): a step of the setup moves that thread one stage on and changes nothing the
others see (`Inv.kept`, from `Step.Kept`), and the `atom.add` is one step
(`Atom.step_global`). So every behaviour keeps it (`inv_run`). The start of a launch
satisfies it (`start`, from `Machine.init`).

Nothing here evaluates a step of the kernel.
-/

@[expose] public section

namespace PTX.Kernels.Counter

open DataType
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

/-! ## The kernel, taken apart -/

theorem funcs_length : linked.funcs.length = 1 := by decide +kernel

/-- The kernel has no instruction that threads execute together. -/
instance plain : Step.Plain semantics linked := ⟨by decide +kernel⟩

def fn : LFunction IForm := (linked.funcs[0]?).get (by decide +kernel)

theorem hfn : linked.funcs[0]? = some fn := (Option.some_get _).symm

/-- A frame of the kernel is in `fn`. -/
theorem hfn_of {fr : Frame} (h : fr.func = 0) : linked.funcs[fr.func]? = some fn :=
  (congrArg (fun k => linked.funcs[k]?) h).trans hfn

/-- The instruction at a position. -/
def stmtAt (k : Nat) (h : (fn.body.bind (·[k]?)).isSome = true) : LStmt IForm :=
  (fn.body.bind (·[k]?)).get h

def st0 : LStmt IForm := stmtAt 0 (by decide +kernel)
def st1 : LStmt IForm := stmtAt 1 (by decide +kernel)
def st2 : LStmt IForm := stmtAt 2 (by decide +kernel)
def st3 : LStmt IForm := stmtAt 3 (by decide +kernel)
def st4 : LStmt IForm := stmtAt 4 (by decide +kernel)

/-- The registers `%p`, `%t`, `%b` and `%old`, and the parameter `w`. -/
abbrev rP : RegRef := ⟨0, ⟨u64, 1⟩⟩
abbrev rT : RegRef := ⟨1, ⟨u32, 1⟩⟩
abbrev rB : RegRef := ⟨2, ⟨u32, 1⟩⟩
abbrev rOld : RegRef := ⟨3, ⟨u32, 1⟩⟩
abbrev vW : VarRef := ⟨.function, 0, .param⟩

/-- The forms the instructions decode to. -/
def fLd : PTX.Instructions.Ld.Form := ⟨some .param, false, u64, .reg rP none, .var vW 0, []⟩
def fMov : PTX.Instructions.Mov.Form := ⟨u32, .reg rT none, .sreg .tid (some 0)⟩
def fAdd : PTX.Instructions.Add.Form := ⟨u32, false, .reg rB none, .reg rT none, .imm (.s64 1)⟩
def fAtom : PTX.Instructions.Atom.Form :=
  ⟨{}, u32, .reg rOld none, .reg rP 0, .reg rB none, []⟩

theorem form0 : st0.form = .ld fLd := by decide +kernel
theorem form1 : st1.form = .mov fMov := by decide +kernel
theorem form2 : st2.form = .add fAdd := by decide +kernel
theorem form3 : st3.form = .atom fAtom := by decide +kernel
theorem form4 : st4.form = .ret .ret := by decide +kernel

theorem guard0 : st0.guard = none := by decide +kernel
theorem guard1 : st1.guard = none := by decide +kernel
theorem guard2 : st2.guard = none := by decide +kernel
theorem guard3 : st3.guard = none := by decide +kernel
theorem guard4 : st4.guard = none := by decide +kernel

/-- The parameter of the kernel: the variable it is, that it does not live in the frame,
its size and its alignment; and that it is declared where it is loaded. -/
theorem params_eq : fn.params = [.var vW] := by decide +kernel
theorem var0 : fn.vars[0]?.map (fun v => (fn.inFrame 0 v, v.size?, v.decl.alignment.getD 1))
    = some (false, some 8, 8) := by decide +kernel
theorem hasVar0 : (Decls.of linked fn st0.config).hasVar vW = true := by decide +kernel
theorem address_bits : linked.config.addressSize.bits = 64 := by decide +kernel

/-- The declarations at an instruction of the kernel. -/
abbrev declsAt (st : LStmt IForm) : Decls := Decls.of linked fn st.config

/-- A register of the kernel is declared, wherever the instruction stands. -/
theorem hasReg (cfg : Config) (r : RegRef) (h : (fn.regs[r.id]? == some r.type) = true) :
    (Decls.of linked fn cfg).hasReg r = true := h

/-- A thread whose frame is of the kernel is at the instruction at its position. -/
theorem at_ {s : Exec} {id : ThreadId} {fr : Frame} {rest : List Frame}
    (h : Step.InCall s id fr rest) {k : Nat} (hf : fr.func = 0) (hp : fr.pc = k)
    (hph : fr.phase = 0) (hk : (fn.body.bind (·[k]?)).isSome = true) :
    Step.At linked id s (stmtAt k hk) (declsAt (stmtAt k hk)) := by
  refine h.at hph (hfn_of hf) ?_
  rw [hp]
  exact (Option.some_get _).symm

/-! ## Values -/

theorem arg_toList (k : Nat) (v : BitVec (8 * k)) : (arg k v).toList = Mem.toBytes k v := by
  simp [arg]

theorem arg_size (k : Nat) (v : BitVec (8 * k)) : (arg k v).size = k := by simp [arg]

/-- The value `%p` has after the argument `w` was loaded into it. -/
theorem value64 (w : BitVec 64) :
    u64.widen rP.type.width
      ((Mem.ofBytes (u64.width / 8) (arg 8 w).toList).setWidth u64.width) = w := by
  have e : Mem.ofBytes 8 (arg 8 w).toList = w := by
    rw [arg_toList]; exact Mem.ofBytes_toBytes 8 w
  show BitVec.setWidth 64 (BitVec.setWidth 64 (Mem.ofBytes 8 (arg 8 w).toList)) = w
  rw [e]; simp

/-- What the launch gives a thread for `%tid`. -/
def tidValue (l : Launch) (j : ThreadId) : BitVec SpecialReg.tid.type.width :=
  SpecialReg.tid.type.ofComponents fun i => BitVec.ofNat _ ((l.tid j.thread).toList.getD i 0)

theorem sreg_tid (l : Launch) (j : ThreadId) : l.sreg? j .tid = some (tidValue l j) := rfl

/-- The value `%t` has after `%tid.x` was moved into it. -/
theorem valueTid (l : Launch) (j : ThreadId) :
    u32.widen rT.type.width
      (u32.narrow (SpecialReg.tid.type.component (tidValue l j) ((0 : Fin 4) : Nat))) =
      tidx l j := by
  have e : SpecialReg.tid.type.component (tidValue l j) 0 = tidx l j :=
    VarType.component_ofComponents _ _ 0 (by decide)
  show BitVec.setWidth 32 (BitVec.setWidth 32
    (SpecialReg.tid.type.component (tidValue l j) 0)) = tidx l j
  rw [e]
  show BitVec.setWidth 32 (BitVec.setWidth 32 (tidx l j : BitVec 32)) = tidx l j
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- The sum does not depend on the order. -/
theorem total_perm {b : ThreadId → BitVec 32} {l l' : List ThreadId} (h : l.Perm l') :
    total b l = total b l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (b x + ·) ih
  | swap x y l =>
    show b y + (b x + total b l) = b x + (b y + total b l)
    rw [← BitVec.add_assoc, BitVec.add_comm (b y), BitVec.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## The threads of a launch -/

theorem mem_threads {l : Launch} {j : ThreadId} : j ∈ threads l ↔ l.has j = true := by
  constructor
  · intro h
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    simp [Launch.has, List.mem_range.mp hc, List.mem_range.mp ht]
  · intro h
    simp only [Launch.has, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.mem_flatMap.mpr ⟨j.cta, List.mem_range.mpr h.1,
      List.mem_map.mpr ⟨j.thread, List.mem_range.mpr h.2, rfl⟩⟩

theorem nodup_grid (ts : List Nat) (ht : ts.Nodup) : ∀ cs : List Nat, cs.Nodup →
    (cs.flatMap fun c => ts.map fun t => (⟨c, t⟩ : ThreadId)).Nodup
  | [], _ => List.nodup_nil
  | c :: cs, hc => by
    rw [List.nodup_cons] at hc
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, nodup_grid ts ht cs hc.2, fun a ha b hb e => ?_⟩
    · refine PTX.Instructions.nodup_of_map (fun j : ThreadId => j.thread) _ ?_
      have e : (ts.map fun t => (⟨c, t⟩ : ThreadId)).map (fun j : ThreadId => j.thread) = ts := by
        simp [List.map_map, Function.comp_def]
      rw [e]
      exact ht
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨c', hc', hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨t', _, rfl⟩ := List.mem_map.mp hm
      cases e
      exact hc.1 hc'

theorem nodup_threads (l : Launch) : (threads l).Nodup :=
  nodup_grid _ List.nodup_range _ List.nodup_range

/-! ## What the launch gives -/

/-- **What the launch gave the kernel**: the function it entered is the kernel; its
parameter has a place in the parameter window, at a multiple of its size; and parameter
memory is one region at that place, with the argument. -/
structure Params (s : Exec) (p0 : Placement) (w : BitVec 64) : Prop where
  entry   : s.machine.launch.entry = 0
  place   : s.machine.launch.params[0]? = some (some p0)
  regions : s.machine.param.regions =
    [{ base := p0.offset, bytes := arg 8 w, writable := false }]
  wf      : s.machine.param.WellFormed
  al      : p0.offset % 8 = 0
  lt      : p0.offset < 2 ^ s.machine.launch.layout.windows.spaceBits
  b       : p0.offset < 2 ^ 64

namespace Params

variable {s s' : Exec} {id : ThreadId} {p0 : Placement} {w : BitVec 64}

/-- Steps that keep parameter memory and the launch keep it. -/
theorem kept (P : Params s p0 w) (k : Step.Kept id s s') : Params s' p0 w := by
  obtain ⟨e, q, r, wf, a, l, c⟩ := P
  refine ⟨?_, ?_, ?_, ?_, a, ?_, c⟩ <;>
    first
    | (rw [k.launch]; assumption)
    | (rw [k.param]; assumption)

/-- It does not depend on global memory. -/
theorem withGlobal (P : Params s p0 w) (g : Mem) :
    Params { s with machine := { s.machine with global := g } } p0 w :=
  ⟨P.entry, P.place, P.regions, P.wf, P.al, P.lt, P.b⟩

/-- No region of parameter memory is empty. -/
theorem pos (P : Params s p0 w) : ∀ r ∈ s.machine.param.regions, 0 < r.size := by
  intro r hr
  rw [P.regions] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [hr]
  simp [Region.size, arg_size]

end Params

/-- **The start of the launch.** The launch gave the kernel its argument, and every thread
of the launch is in a call of the kernel at its first instruction, the parameter without a
region in its frame. -/
theorem start {l : Launch} {st : Start} {M : Machine} (hinit : Machine.init linked l st = some M)
    {w : BitVec 64} (hargs : st.args = [arg 8 w]) (o : List Nat) :
    ∃ p0, Params ⟨M, o⟩ p0 w ∧ ∀ j, l.has j = true →
      ∃ fr, Step.InCall ⟨M, o⟩ j fr [] ∧ fr.func = 0 ∧ fr.pc = 0 ∧ fr.phase = 0 ∧
        fr.addr? 0 = none := by
  have hl : M.launch = l := Machine.launch_init hinit
  -- Parameter memory.
  obtain ⟨f', rsp, hf', hpr, hregs⟩ := Machine.param_init hinit
  have hentry : l.entry = 0 := by
    have := (List.getElem?_eq_some_iff.mp hf').1
    rw [funcs_length] at this
    omega
  rw [hentry, hfn] at hf'
  cases hf'
  obtain ⟨v0, hv0, e0⟩ := Option.map_eq_some_iff.mp var0
  simp only [Prod.mk.injEq] at e0
  have hlen : rsp.length = 1 := by
    rw [Start.paramRegions_length hpr, params_eq]; rfl
  obtain ⟨q0, b0, hq0, ha0, hs0, hr0⟩ :=
    Start.paramRegions_get hpr (j := 0) (v := vW) (by rw [params_eq]; rfl)
  rw [hargs] at ha0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0
  subst ha0
  have hrsp : rsp = [{ base := q0.offset, bytes := arg 8 w, writable := false }] := by
    match rsp, hlen, hr0 with
    | [a], _, h0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      rw [h0]
  -- The place.
  have hadm := Machine.admissible_of_init hinit
  have hok := Launch.paramsOk_of_admissible hadm (by rw [hentry]; exact hfn)
  obtain ⟨_, hz0, hal0, hbd0⟩ := Launch.paramsOk_get hok hv0 hq0
  rw [e0.2.1] at hz0
  rw [e0.2.2] at hal0
  simp only [Option.some.injEq] at hz0
  have hwin := Launch.wellFormed_of_admissible hadm
  rw [address_bits] at hwin
  have hsz := (Windows.size_le_of_wellFormed _ _ hwin).2.2.2
  have hend := Windows.param_end_le_of_wellFormed _ _ hwin
  have hwf := (Machine.wellFormed_init hinit).2.2.1
  refine ⟨q0, ⟨?_, ?_, ?_, hwf, hal0, ?_, ?_⟩, fun j hhas => ?_⟩
  · show M.launch.entry = 0
    rw [hl]; exact hentry
  · show M.launch.params[0]? = _
    rw [hl]; exact hq0
  · show M.param.regions = _
    rw [hregs, hrsp]
  · show _ < 2 ^ M.launch.layout.windows.spaceBits
    rw [hl]; omega
  · omega
  · -- The threads.
    obtain ⟨f, rs, hf, hfit, hin⟩ := Step.inCall_init hinit hhas o
    rw [hentry, hfn] at hf
    cases hf
    rw [hentry] at hin
    exact ⟨Frame.new 0 rs, hin, rfl, rfl, rfl,
      Frame.addr?_new_none _ _ _ (Frame.none_of_fits hfit hv0 e0.1)⟩

/-! ## Where a thread is -/

/-- **How far a thread that has not added has come**, by its frame: before the load of
the address; with the address in `%p`; with its number in `%t` too; or at the `atom.add`,
with the address in `%p` and what it adds in `%b`. -/
inductive Stage (l : Launch) (w : BitVec 64) (j : ThreadId) (fr : Frame) : Prop where
  | load (hpc : fr.pc = 0) (hno : fr.addr? 0 = none)
  | tid (hpc : fr.pc = 1) (hp : fr.readReg rP = some w)
  | add (hpc : fr.pc = 2) (hp : fr.readReg rP = some w) (ht : fr.readReg rT = some (tidx l j))
  | atom (hpc : fr.pc = 3) (hp : fr.readReg rP = some w)
      (hb : fr.readReg rB = some (addend l j))

/-- Thread `j` has not added: it is in the kernel, at one of those stages. -/
def Before (l : Launch) (w : BitVec 64) (s : Exec) (j : ThreadId) : Prop :=
  ∃ fr, Step.InCall s j fr [] ∧ fr.func = 0 ∧ fr.phase = 0 ∧ Stage l w j fr

/-- Thread `j` is at the `ret`. -/
def AtRet (s : Exec) (j : ThreadId) : Prop :=
  ∃ fr, Step.InCall s j fr [] ∧ fr.func = 0 ∧ fr.pc = 4 ∧ fr.phase = 0

theorem Before.congr {l : Launch} {w : BitVec 64} {s s' : Exec} {j : ThreadId}
    (h : Before l w s j) (e : s'.machine.thread? j = s.machine.thread? j) : Before l w s' j := by
  obtain ⟨fr, ⟨th, h1, h2⟩, rest⟩ := h
  exact ⟨fr, ⟨th, e.trans h1, h2⟩, rest⟩

theorem AtRet.congr {s s' : Exec} {j : ThreadId} (h : AtRet s j)
    (e : s'.machine.thread? j = s.machine.thread? j) : AtRet s' j := by
  obtain ⟨fr, ⟨th, h1, h2⟩, rest⟩ := h
  exact ⟨fr, ⟨th, e.trans h1, h2⟩, rest⟩

theorem Before.running {l : Launch} {w : BitVec 64} {s : Exec} {j : ThreadId}
    (h : Before l w s j) : s.machine.running j = true := by
  obtain ⟨_, hin, _⟩ := h
  exact hin.running

theorem AtRet.running {s : Exec} {j : ThreadId} (h : AtRet s j) :
    s.machine.running j = true := by
  obtain ⟨_, hin, _⟩ := h
  exact hin.running

/-! ## The invariant -/

/-- What holds of every state a schedule can reach. The threads of `all` are the ones
that run; those of `past` have added, and of them those of `gone` have exited. The word
at `w` holds `v0` plus the numbers of the threads that have added. The launch is `l`, and
parameter memory holds the argument. -/
structure Inv (l : Launch) (all : List ThreadId) (w : BitVec 64) (v0 : BitVec 32)
    (p0 : Placement) (past gone : List ThreadId) (s : Exec) : Prop where
  nodup    : past.Nodup
  sub      : ∀ j ∈ past, j ∈ all
  before   : ∀ j ∈ all, j ∉ past → Before l w s j
  atRet    : ∀ j ∈ past, j ∉ gone → AtRet s j
  exited   : ∀ j ∈ gone, s.machine.running j = false
  rest     : ∀ j, j ∉ all → s.machine.running j = false
  word     : s.machine.global.load w.toNat 4 = .ok (v0 + total (addend l) past)
  storable : ∀ x : BitVec 32, ∃ g', s.machine.global.store w.toNat 4 x = .ok g'
  apart    : Step.GlobalApart s
  params   : Params s p0 w
  launch   : s.machine.launch = l

variable {l : Launch} {all : List ThreadId} {w : BitVec 64} {v0 : BitVec 32} {p0 : Placement}
  {past gone : List ThreadId} {s : Exec} {j : ThreadId}

/-- **A step of the setup keeps the invariant**: a step of a thread that has not added,
which leaves what `Step.Kept` lists as it was and the thread at a stage. -/
theorem Inv.kept {s' : Exec} (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hk : Step.Kept j s s') (hb : Before l w s' j) : Inv l all w v0 p0 past gone s' := by
  have other : ∀ i, i ≠ j → s'.machine.thread? i = s.machine.thread? i :=
    fun i hne => hk.others i (Ne.symm hne)
  have hrun := (h.before j hj hp).running
  refine
    { nodup := h.nodup
      sub := h.sub
      before := fun i hi hn => ?_
      atRet := fun i hi hn => ?_
      exited := fun i hi => ?_
      rest := fun i hi => ?_
      word := by rw [hk.global]; exact h.word
      storable := fun x => by rw [hk.global]; exact h.storable x
      apart := h.apart.kept hk
      params := h.params.kept hk
      launch := hk.launch.trans h.launch }
  · by_cases e : i = j
    · rw [e]; exact hb
    · exact (h.before i hi hn).congr (other i e)
  · have hne : i ≠ j := fun e => hp (e ▸ hi)
    exact (h.atRet i hi hn).congr (other i hne)
  · have hne : i ≠ j := fun e => by
      have := h.exited i hi
      rw [e, hrun] at this
      cases this
    exact (Machine.running_congr (other i hne)).trans (h.exited i hi)
  · have hne : i ≠ j := fun e => hi (e ▸ hj)
    exact (Machine.running_congr (other i hne)).trans (h.rest i hi)

/-! ## The steps -/

section Steps

variable {fr : Frame}

/-- What a frame is after one register was written and the thread went on. -/
theorem wrote {s : Exec} {j : ThreadId} {fr : Frame} {r : RegRef} {v : BitVec r.type.width}
    (_ : Step.InCall s j ((fr.writeReg r v).advance) []) {k : Nat} (hf : fr.func = 0)
    (hpc : fr.pc = k) (hw : 0 < r.type.base.width) :
    ((fr.writeReg r v).advance).func = 0 ∧ ((fr.writeReg r v).advance).pc = k + 1 ∧
      ((fr.writeReg r v).advance).readReg r = some v ∧
      ∀ q : RegRef, r.id ≠ q.id → ((fr.writeReg r v).advance).readReg q = fr.readReg q :=
  ⟨(Frame.func_writeReg _ _ _).trans hf, congrArg (· + 1) ((Frame.pc_writeReg _ _ _).trans hpc),
   Frame.readReg_writeReg_same fr r v hw, fun q hne => Frame.readReg_writeReg_of_ne fr r q v hne⟩

/-- 0: `ld.param.u64 %p, [w]`. -/
theorem step_load (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 0)
    (hno : fr.addr? 0 = none) :
    ∃ s' fr', Step.Behaves semantics linked j s (.ok s') ∧ Inv l all w v0 p0 past gone s' ∧
      Step.InCall s' j fr' [] ∧ fr'.func = 0 ∧ fr'.phase = 0 ∧ fr'.pc = 1 ∧
      fr'.readReg rP = some w := by
  have P := h.params
  have hat : Step.At linked j s st0 (declsAt st0) := at_ hin hf hpc hph _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step_param fLd (r := rP) (v := vW)
    (place := p0) (bytes := arg 8 w) hin hat (Step.guardHolds_of_none guard0 s) form0 rfl rfl rfl
    hasVar0 rfl rfl (hf.trans P.entry.symm) hno P.place
    (by rw [P.regions]; simp) P.wf P.pos (arg_size 8 w) P.al P.lt P.b
    (hin.writes_reg (fit := .wide) (r := rP) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hsame, _⟩ := wrote h1 hf hpc (by decide)
  have hP := hsame.trans (congrArg some (value64 w))
  exact ⟨s1, _, hb, h.kept hj hp k1 ⟨_, h1, hfunc, rfl, .tid hpc' hP⟩, h1, hfunc, rfl, hpc', hP⟩

/-- 1: `mov.u32 %t, %tid.x`. -/
theorem step_tid (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 1)
    (hP : fr.readReg rP = some w) :
    ∃ s' fr', Step.Behaves semantics linked j s (.ok s') ∧ Inv l all w v0 p0 past gone s' ∧
      Step.InCall s' j fr' [] ∧ fr'.func = 0 ∧ fr'.phase = 0 ∧ fr'.pc = 2 ∧
      fr'.readReg rP = some w ∧ fr'.readReg rT = some (tidx l j) := by
  have hat : Step.At linked j s st1 (declsAt st1) := at_ hin hf hpc hph _
  obtain ⟨th, hth, _⟩ := hin.thread
  have hv : s.machine.launch.sreg? j .tid = some (tidValue l j) := by
    rw [h.launch]; exact sreg_tid l j
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Mov.step fMov (r := rT)
    (x := u32.narrow (SpecialReg.tid.type.component (tidValue l j) ((0 : Fin 4) : Nat)))
    hin hat (Step.guardHolds_of_none guard1 s) form1 rfl
    (Interp.reads_sreg_comp (i := 0) (by decide) (by decide) hth hv) rfl
    (hin.writes_reg (r := rT) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hsame, hother⟩ := wrote h1 hf hpc (by decide)
  have hP' := (hother rP (by decide)).trans hP
  have hT := hsame.trans (congrArg some (valueTid l j))
  exact ⟨s1, _, hb, h.kept hj hp k1 ⟨_, h1, hfunc, rfl, .add hpc' hP' hT⟩, h1, hfunc, rfl, hpc',
    hP', hT⟩

/-- 2: `add.u32 %b, %t, 1`. -/
theorem step_add (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 2)
    (hP : fr.readReg rP = some w) (hT : fr.readReg rT = some (tidx l j)) :
    ∃ s' fr', Step.Behaves semantics linked j s (.ok s') ∧ Inv l all w v0 p0 past gone s' ∧
      Step.InCall s' j fr' [] ∧ fr'.func = 0 ∧ fr'.phase = 0 ∧ fr'.pc = 3 ∧
      fr'.readReg rP = some w ∧ fr'.readReg rB = some (addend l j) := by
  have hat : Step.At linked j s st2 (declsAt st2) := at_ hin hf hpc hph _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Add.step fAdd (r := rB) (x := tidx l j) (y := 1)
    hin hat (Step.guardHolds_of_none guard2 s) form2 rfl
    (hin.reads_reg (t := u32) (r := rT) rfl (by decide) (hasReg _ _ (by decide +kernel)) hT)
    (Interp.reads_imm (by decide +kernel))
    (hin.writes_reg (r := rB) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hsame, hother⟩ := wrote h1 hf hpc (by decide)
  have hP' := (hother rP (by decide)).trans hP
  have hB : ((fr.writeReg rB (fAdd.t.widen _
      (PTX.Instructions.Add.value fAdd (tidx l j) 1))).advance).readReg rB =
      some (addend l j) := hsame
  exact ⟨s1, _, hb, h.kept hj hp k1 ⟨_, h1, hfunc, rfl, .atom hpc' hP' hB⟩, h1, hfunc, rfl, hpc',
    hP', hB⟩

/-- The value `atom.add` stores, as the instruction computes it: the word and the source
in the bits of the type, and their sum in the bytes of the word. -/
def sum32 (x : BitVec 32) (y : BitVec u32.width) : BitVec 32 :=
  (fun y' : BitVec 32 => BitVec.setWidth 32 (BitVec.setWidth 32 x + y')) y

theorem stored (x y : BitVec 32) : sum32 x (u32.narrow y) = x + y := by
  have e : u32.narrow y = y := DataType.narrow_self u32 y
  exact (congrArg (sum32 x) e).trans (by
    show BitVec.setWidth 32 (BitVec.setWidth 32 x + y) = x + y
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq])

/-- 3: `atom.global.add.u32 %old, [%p], %b`. The thread adds its number to the word, in
one step, and is at the `ret`. -/
theorem step_atom (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 3)
    (hP : fr.readReg rP = some w) (hB : fr.readReg rB = some (addend l j)) :
    ∃ s', Step.Behaves semantics linked j s (.ok s') ∧
      Inv l all w v0 p0 (j :: past) gone s' := by
  have hat : Step.At linked j s st3 (declsAt st3) := at_ hin hf hpc hph _
  have hrd : Interp.Reads (declsAt st3) j u32 (.reg rB none) s (u32.narrow (addend l j)) :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hB
  have hpr : Interp.Reads (declsAt st3) j .b64 (.reg rP none) s (b64.narrow w) :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hP
  have ea : ((b64.narrow w).toNat + (0 : BitVec 64).toNat) % 2 ^ 64 = w.toNat := by
    rw [DataType.toNat_narrow_of_width_eq b64 w rfl]
    show (w.toNat + 0) % 2 ^ 64 = w.toNat
    rw [Nat.add_zero, Nat.mod_eq_of_lt w.isLt]
  have he : PTX.Instructions.Addr.EvalsTo (declsAt st3) j (some .global) false
      (.reg rP 0) s { space := some .global } w.toNat := by
    have := PTX.Instructions.Addr.evalsTo_reg (space := some .global) (entry := false)
      (off := 0) hpr
    rwa [ea] at this
  have hl : s.machine.global.load w.toNat (fAtom.t.width / 8) =
      .ok (v0 + total (addend l) past) := h.word
  obtain ⟨g', hst0⟩ := h.storable (v0 + total (addend l) past + addend l j)
  have hst : s.machine.global.store w.toNat 4
      (sum32 (v0 + total (addend l) past) (u32.narrow (addend l j))) = .ok g' :=
    Eq.mpr (congrArg (fun x : BitVec 32 => s.machine.global.store w.toNat 4 x = .ok g')
      (stored _ _)) hst0
  obtain ⟨s', hb, hin', hglob, hk⟩ := PTX.Instructions.Atom.step_global fAtom (r := rOld)
    (b := u32.narrow (addend l j)) (old := v0 + total (addend l) past) hin h.apart hat
    (Step.guardHolds_of_none guard3 s) form3 rfl rfl
    (by decide) (hasReg _ _ (by decide +kernel)) hrd he rfl rfl (by decide) hl hst
  have other : ∀ i, i ≠ j → s'.machine.thread? i = s.machine.thread? i :=
    fun i hne => hk.others i (Ne.symm hne)
  refine ⟨s', hb, ?_⟩
  refine
    { nodup := List.nodup_cons.mpr ⟨hp, h.nodup⟩
      sub := fun i hi => ?_
      before := fun i hi hn => ?_
      atRet := fun i hi hn => ?_
      exited := fun i hi => ?_
      rest := fun i hi => ?_
      word := ?_
      storable := fun x => ?_
      apart := (h.apart.store hst).kept hk
      params := (h.params.withGlobal g').kept hk
      launch := hk.launch.trans h.launch }
  · rcases List.mem_cons.mp hi with e | hi
    · rw [e]; exact hj
    · exact h.sub i hi
  · have hne : i ≠ j := fun e => hn (e ▸ List.mem_cons_self)
    exact (h.before i hi fun hc => hn (List.mem_cons_of_mem _ hc)).congr (other i hne)
  · rcases List.mem_cons.mp hi with e | hi
    · rw [e]
      exact ⟨_, hin', by simp [hf], by simp [hpc], rfl⟩
    · have hne : i ≠ j := fun e => hp (e ▸ hi)
      exact (h.atRet i hi hn).congr (other i hne)
  · have hne : i ≠ j := fun e => by
      have := h.exited i hi
      rw [e, hin.running] at this
      cases this
    exact (Machine.running_congr (other i hne)).trans (h.exited i hi)
  · have hne : i ≠ j := fun e => hi (e ▸ hj)
    exact (Machine.running_congr (other i hne)).trans (h.rest i hi)
  · rw [hglob]
    refine (Mem.load_store_same hst).trans (congrArg Except.ok ?_)
    refine (stored (v0 + total (addend l) past) (addend l j)).trans ?_
    show v0 + total (addend l) past + addend l j = v0 + (addend l j + total (addend l) past)
    rw [BitVec.add_assoc, BitVec.add_comm (total (addend l) past)]
  · rw [hglob]
    exact Mem.store_after_store hst x

/-- 4: `ret`. A thread that has added exits, and the word is as it was. -/
theorem step_ret (h : Inv l all w v0 p0 past gone s) (hj : j ∈ past) (hg : j ∉ gone) :
    ∃ s', Step.Behaves semantics linked j s (.ok s') ∧
      Inv l all w v0 p0 past (j :: gone) s' := by
  obtain ⟨fr, hin, hf, hpc, hph⟩ := h.atRet j hj hg
  have hat : Step.At linked j s st4 (declsAt st4) := at_ hin hf hpc hph _
  obtain ⟨s', hb, hrun, hk⟩ := PTX.Instructions.Ret.step .ret hin hat
    (Step.guardHolds_of_none guard4 s) form4
  have other : ∀ i, i ≠ j → s'.machine.thread? i = s.machine.thread? i :=
    fun i hne => hk.others i (Ne.symm hne)
  refine ⟨s', hb, ?_⟩
  refine
    { nodup := h.nodup
      sub := h.sub
      before := fun i hi hn => ?_
      atRet := fun i hi hn => ?_
      exited := fun i hi => ?_
      rest := fun i hi => ?_
      word := by rw [hk.global]; exact h.word
      storable := fun x => by rw [hk.global]; exact h.storable x
      apart := h.apart.kept hk
      params := h.params.kept hk
      launch := hk.launch.trans h.launch }
  · have hne : i ≠ j := fun e => hn (e ▸ hj)
    exact (h.before i hi hn).congr (other i hne)
  · have hne : i ≠ j := fun e => hn (e ▸ List.mem_cons_self)
    exact (h.atRet i hi fun hc => hn (List.mem_cons_of_mem _ hc)).congr (other i hne)
  · rcases List.mem_cons.mp hi with e | hi
    · rw [e]; exact hrun
    · have hne : i ≠ j := fun e => hg (e ▸ hi)
      exact (Machine.running_congr (other i hne)).trans (h.exited i hi)
  · have hne : i ≠ j := fun e => hi (e ▸ h.sub j hj)
    exact (Machine.running_congr (other i hne)).trans (h.rest i hi)

end Steps

/-! ## Every schedule -/

/-- **Every step of a running thread keeps the invariant**, and does not fail. -/
theorem inv_step {out : Except Failure Exec} (h : Inv l all w v0 p0 past gone s)
    (hr : s.machine.running j = true) (ht : Step.Takes semantics linked j s out) :
    ∃ s' past' gone', out = .ok s' ∧ Inv l all w v0 p0 past' gone' s' := by
  have hj : j ∈ all := Classical.byContradiction fun hn => by
    rw [h.rest j hn] at hr; cases hr
  have hb := (Step.takes_of_plain (Step.Plain.collective? _ _) (Step.Plain.parked _ _)).mp ht
  by_cases hp : j ∈ past
  · have hg : j ∉ gone := fun hg => by rw [h.exited j hg] at hr; cases hr
    obtain ⟨s', hb', hi⟩ := step_ret h hp hg
    exact ⟨s', past, j :: gone, Step.behaves_unique hb hb', hi⟩
  · obtain ⟨fr, hin, hf, hph, hstage⟩ := h.before j hj hp
    cases hstage with
    | load hpc hno =>
      obtain ⟨s', _, hb', hi, _⟩ := step_load h hj hp hin hf hph hpc hno
      exact ⟨s', past, gone, Step.behaves_unique hb hb', hi⟩
    | tid hpc hP =>
      obtain ⟨s', _, hb', hi, _⟩ := step_tid h hj hp hin hf hph hpc hP
      exact ⟨s', past, gone, Step.behaves_unique hb hb', hi⟩
    | add hpc hP hT =>
      obtain ⟨s', _, hb', hi, _⟩ := step_add h hj hp hin hf hph hpc hP hT
      exact ⟨s', past, gone, Step.behaves_unique hb hb', hi⟩
    | atom hpc hP hB =>
      obtain ⟨s', hb', hi⟩ := step_atom h hj hp hin hf hph hpc hP hB
      exact ⟨s', j :: past, gone, Step.behaves_unique hb hb', hi⟩

/-- **Every behaviour keeps the invariant**, and does not fail: whatever the schedule. -/
theorem inv_run : ∀ (ids : Run.Schedule) {past gone : List ThreadId} {s : Exec}
    {out : Except Failure Exec}, Inv l all w v0 p0 past gone s →
    Run.Behaves semantics linked ids s out →
    ∃ s' past' gone', out = .ok s' ∧ Inv l all w v0 p0 past' gone' s'
  | [], past, gone, s, _, h, hb => ⟨s, past, gone, Run.behaves_nil.mp hb, h⟩
  | j :: ids, _, _, _, _, h, hb => by
    obtain ⟨hr, ⟨s1, ht, hb1⟩ | ⟨f, ht, _, _⟩⟩ := Run.behaves_cons.mp hb
    · obtain ⟨s', past', gone', e, hi⟩ := inv_step h hr ht
      cases e
      exact inv_run ids hi hb1
    · obtain ⟨s', _, _, e, _⟩ := inv_step h hr ht
      cases e

/-! ## A schedule that ends -/

section Finish

variable {fr : Frame}

/-- A thread at the `atom.add` adds. -/
theorem finish_atom (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 3)
    (hP : fr.readReg rP = some w) (hB : fr.readReg rB = some (addend l j)) :
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧
      Inv l all w v0 p0 (j :: past) gone s' := by
  obtain ⟨s', hb, hi⟩ := step_atom h hj hp hin hf hph hpc hP hB
  exact ⟨[j], s', Run.Behaves.step hin.running hb (Run.behaves_nil.mpr rfl), hi⟩

theorem finish_add (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 2)
    (hP : fr.readReg rP = some w) (hT : fr.readReg rT = some (tidx l j)) :
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧
      Inv l all w v0 p0 (j :: past) gone s' := by
  obtain ⟨s1, fr1, hb, hi, hin1, hf1, hph1, hpc1, hP1, hB1⟩ :=
    step_add h hj hp hin hf hph hpc hP hT
  obtain ⟨ids, s', hb', hi'⟩ := finish_atom hi hj hp hin1 hf1 hph1 hpc1 hP1 hB1
  exact ⟨j :: ids, s', Run.Behaves.step hin.running hb hb', hi'⟩

theorem finish_tid (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 1)
    (hP : fr.readReg rP = some w) :
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧
      Inv l all w v0 p0 (j :: past) gone s' := by
  obtain ⟨s1, fr1, hb, hi, hin1, hf1, hph1, hpc1, hP1, hT1⟩ :=
    step_tid h hj hp hin hf hph hpc hP
  obtain ⟨ids, s', hb', hi'⟩ := finish_add hi hj hp hin1 hf1 hph1 hpc1 hP1 hT1
  exact ⟨j :: ids, s', Run.Behaves.step hin.running hb hb', hi'⟩

theorem finish_load (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past)
    (hin : Step.InCall s j fr []) (hf : fr.func = 0) (hph : fr.phase = 0) (hpc : fr.pc = 0)
    (hno : fr.addr? 0 = none) :
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧
      Inv l all w v0 p0 (j :: past) gone s' := by
  obtain ⟨s1, fr1, hb, hi, hin1, hf1, hph1, hpc1, hP1⟩ :=
    step_load h hj hp hin hf hph hpc hno
  obtain ⟨ids, s', hb', hi'⟩ := finish_tid hi hj hp hin1 hf1 hph1 hpc1 hP1
  exact ⟨j :: ids, s', Run.Behaves.step hin.running hb hb', hi'⟩

end Finish

/-- **A thread that has not added can go on alone until it has**, wherever it is. -/
theorem finish (h : Inv l all w v0 p0 past gone s) (hj : j ∈ all) (hp : j ∉ past) :
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧
      Inv l all w v0 p0 (j :: past) gone s' := by
  obtain ⟨fr, hin, hf, hph, hstage⟩ := h.before j hj hp
  cases hstage with
  | load hpc hno => exact finish_load h hj hp hin hf hph hpc hno
  | tid hpc hP => exact finish_tid h hj hp hin hf hph hpc hP
  | add hpc hP hT => exact finish_add h hj hp hin hf hph hpc hP hT
  | atom hpc hP hB => exact finish_atom h hj hp hin hf hph hpc hP hB

/-- The threads of a list that have not added go on until they have, one after the
other. -/
theorem run_adds : ∀ (ts : List ThreadId) {past : List ThreadId} {s : Exec},
    Inv l all w v0 p0 past gone s → ts.Nodup → (∀ j ∈ ts, j ∈ all ∧ j ∉ past) →
    ∃ ids s' past', Run.Behaves semantics linked ids s (.ok s') ∧
      (∀ i, i ∈ past' ↔ i ∈ ts ∨ i ∈ past) ∧ Inv l all w v0 p0 past' gone s'
  | [], past, s, h, _, _ => ⟨[], s, past, Run.behaves_nil.mpr rfl, fun _ => by simp, h⟩
  | j :: ts, past, s, h, hn, hm => by
    obtain ⟨hjl, hl⟩ := List.nodup_cons.mp hn
    have hj := hm j List.mem_cons_self
    obtain ⟨ids1, s1, hb, hi⟩ := finish h hj.1 hj.2
    obtain ⟨ids2, s', past', hb', hiff, hi'⟩ := run_adds ts hi hl fun i hil =>
      ⟨(hm i (List.mem_cons_of_mem _ hil)).1, fun hc => by
        rcases List.mem_cons.mp hc with e | hc
        · exact hjl (e ▸ hil)
        · exact (hm i (List.mem_cons_of_mem _ hil)).2 hc⟩
    refine ⟨ids1 ++ ids2, s', past', hb.append hb', fun i => ?_, hi'⟩
    rw [hiff i, List.mem_cons, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1)
      · exact .inl (.inr h1)
      · exact .inl (.inl h1)
      · exact .inr h1
    · rintro ((h1 | h1) | h1)
      · exact .inr (.inl h1)
      · exact .inl h1
      · exact .inr (.inr h1)

/-- The threads of a list that are at the `ret` take their steps, one after the other. -/
theorem run_rets : ∀ (ts : List ThreadId) {gone : List ThreadId} {s : Exec},
    Inv l all w v0 p0 past gone s → ts.Nodup → (∀ j ∈ ts, j ∈ past ∧ j ∉ gone) →
    ∃ s' gone', Run.Behaves semantics linked ts s (.ok s') ∧
      (∀ i, i ∈ gone' ↔ i ∈ ts ∨ i ∈ gone) ∧ Inv l all w v0 p0 past gone' s'
  | [], gone, s, h, _, _ => ⟨s, gone, Run.behaves_nil.mpr rfl, fun _ => by simp, h⟩
  | j :: ts, gone, s, h, hn, hm => by
    obtain ⟨hjl, hl⟩ := List.nodup_cons.mp hn
    have hj := hm j List.mem_cons_self
    obtain ⟨s1, hb, hi⟩ := step_ret h hj.1 hj.2
    obtain ⟨s', gone', hb', hiff, hi'⟩ := run_rets ts hi hl fun i hil =>
      ⟨(hm i (List.mem_cons_of_mem _ hil)).1, fun hc => by
        rcases List.mem_cons.mp hc with e | hc
        · exact hjl (e ▸ hil)
        · exact (hm i (List.mem_cons_of_mem _ hil)).2 hc⟩
    refine ⟨s', gone', Run.Behaves.step (h.atRet j hj.1 hj.2).running hb hb', fun i => ?_, hi'⟩
    rw [hiff i, List.mem_cons, List.mem_cons]
    constructor
    · rintro (h1 | h1 | h1)
      · exact .inl (.inr h1)
      · exact .inl (.inl h1)
      · exact .inr h1
    · rintro ((h1 | h1) | h1)
      · exact .inr (.inl h1)
      · exact .inl h1
      · exact .inr (.inr h1)

/-! ## The theorem -/

/-- **Every thread of a launch adds to one word, and no addition is lost.** For a launch
of the kernel, of any grid and block, whose argument `w` is the address of a word of
global memory that holds `v0` and can be written (a store of `v0` there succeeds):

* no behaviour fails, whatever the schedule, and whenever all threads have exited the
  word holds `v0` plus what the threads add, `%tid.x + 1` each, in 32 bits;
* there is a schedule under which all threads exit. -/
theorem counts {l : Launch} {st : Start} {M : Machine} (oracle : List Nat) {w : BitVec 64}
    {v0 : BitVec 32} (hinit : Machine.init linked l st = some M) (hargs : st.args = [arg 8 w])
    (hword : st.global.load w.toNat 4 = .ok v0)
    (hstore : ∃ g', st.global.store w.toNat 4 v0 = .ok g') :
    (∀ ids out, Run.Behaves semantics linked ids ⟨M, oracle⟩ out → ∃ s', out = .ok s' ∧
      (s'.machine.done = true →
        s'.machine.global.load w.toNat 4 = .ok (v0 + total (addend l) (threads l)))) ∧
    ∃ s', Run.Ends semantics linked ⟨M, oracle⟩ s' := by
  obtain ⟨p0, P, hthreads⟩ := start hinit hargs oracle
  have hglob : M.global = st.global := (Machine.global_init hinit).1
  have h0 : Inv l (threads l) w v0 p0 [] [] ⟨M, oracle⟩ :=
    { nodup := List.nodup_nil
      sub := fun _ hj => nomatch hj
      before := fun j hj _ => by
        obtain ⟨fr, hin, hf, hpc, hph, hno⟩ := hthreads j (mem_threads.mp hj)
        exact ⟨fr, hin, hf, hph, .load hpc hno⟩
      atRet := fun _ hj => nomatch hj
      exited := fun _ hj => nomatch hj
      rest := fun j hj => by
        have hs := Machine.isSome_thread?_init hinit j
        have hn : l.has j = false := by
          cases hh : l.has j with
          | false => rfl
          | true => exact absurd (mem_threads.mpr hh) hj
        rw [hn] at hs
        show Machine.running M j = false
        unfold Machine.running
        cases ht : M.thread? j with
        | none => rfl
        | some t => rw [ht] at hs; cases hs
      word := by
        have e : v0 + total (addend l) [] = v0 := BitVec.add_zero v0
        show M.global.load w.toNat 4 = _
        rw [e, hglob]; exact hword
      storable := fun x => by
        show ∃ g', M.global.store w.toNat 4 x = .ok g'
        rw [hglob]
        obtain ⟨g', hg'⟩ := hstore
        exact Mem.store_any hg' x
      apart := Step.globalApart_init hinit oracle
      params := P
      launch := Machine.launch_init hinit }
  constructor
  · intro ids out hb
    obtain ⟨s', past', gone', e, hi⟩ := inv_run ids h0 hb
    refine ⟨s', e, fun hd => ?_⟩
    have hperm : past'.Perm (threads l) :=
      (List.perm_ext_iff_of_nodup hi.nodup (nodup_threads l)).mpr fun j =>
        ⟨hi.sub j, fun hj => Classical.byContradiction fun hn => by
          have := (hi.before j hj hn).running
          rw [Machine.running_eq_false_of_done hd j] at this
          cases this⟩
    rw [← total_perm hperm]
    exact hi.word
  · obtain ⟨ids1, s1, past1, hb1, hiff1, hi1⟩ := run_adds (threads l) h0 (nodup_threads l)
      fun j hj => ⟨hj, fun hc => nomatch hc⟩
    obtain ⟨s2, gone2, hb2, hiff2, hi2⟩ := run_rets (threads l) hi1 (nodup_threads l)
      fun j hj => ⟨(hiff1 j).mpr (.inl hj), fun hc => nomatch hc⟩
    refine ⟨s2, ids1 ++ threads l, hb1.append hb2, Machine.done_of_not_running fun j => ?_⟩
    by_cases hj : j ∈ threads l
    · exact hi2.exited j ((hiff2 j).mpr (.inl hj))
    · exact hi2.rest j hj

end PTX.Kernels.Counter
