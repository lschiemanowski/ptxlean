module

public import Kernels.Exchange.Basic

/-!
# Threads that read what their neighbours wrote before a barrier: the proof

`exchanges`: for every launch of the kernel (`Kernels/Exchange/Basic.lean`) of one CTA
that is a row of `n` threads, whose argument is the address of a buffer of global memory
with a record of two words for each thread and one word more,

* no behaviour fails, **whatever the schedule**;
* whenever all threads have exited, the first word of the record of thread `t` holds what
  thread `t` gives (`gives`), and its second word holds what thread `t + 1` gives, or for
  the last thread the word behind the records as the launch found it (`gets`);
* and **every behaviour can be continued** to one in which all threads have exited: no
  schedule leads to a state from which the launch cannot end.

So every thread reads what its neighbour wrote, although the neighbour may have run
before it or after it: a thread that is at the barrier cannot go on while another has not
come to it (`Step.not_ready_of_fresh`), a thread that has come to it has written its word,
and the step that completes the barrier moves all of them on at once
(`Step.takes_release`).

The proof is an invariant of the states a schedule can reach (`Inv`), in two phases.
Before the barrier completes every thread is on its way to it, or waits at it (`Pre`,
with how far it has come and what its registers hold by then); a thread that is at the
barrier or waits has written its word. After it, every thread is on its way from it, or
has exited (`Post`); every first word is written, and a thread that is past its second
store has written what it got. Every step of a thread keeps the invariant (`inv_step`):
a step of an ordinary instruction is the step of its thread (`Step.takes_of_at`), with the
law of its instruction; the step of a thread that waits is the one that completes the
barrier, and there is none while a thread is still on its way.

Nothing here evaluates a step of the kernel.
-/

@[expose] public section

namespace PTX.Kernels.Exchange

open DataType
open PTX.Instructions (semantics)

abbrev IForm := PTX.Instructions.Form

/-! ## The kernel, taken apart -/

theorem funcs_length : linked.funcs.length = 1 := by decide +kernel

def fn : LFunction IForm := (linked.funcs[0]?).get (by decide +kernel)

theorem hfn : linked.funcs[0]? = some fn := (Option.some_get _).symm

/-- A frame of the kernel is in `fn`. -/
theorem hfn_of {fr : Frame} (h : fr.func = 0) : linked.funcs[fr.func]? = some fn :=
  (congrArg (fun k => linked.funcs[k]?) h).trans hfn

/-- The instruction at a position. -/
def stmtAt (k : Nat) (h : (fn.body.bind (·[k]?)).isSome = true) : LStmt IForm :=
  (fn.body.bind (·[k]?)).get h

theorem hstmt (k : Nat) (h : (fn.body.bind (·[k]?)).isSome = true) :
    fn.body.bind (·[k]?) = some (stmtAt k h) := (Option.some_get _).symm

def st0 : LStmt IForm := stmtAt 0 (by decide +kernel)
def st1 : LStmt IForm := stmtAt 1 (by decide +kernel)
def st2 : LStmt IForm := stmtAt 2 (by decide +kernel)
def st3 : LStmt IForm := stmtAt 3 (by decide +kernel)
def st4 : LStmt IForm := stmtAt 4 (by decide +kernel)
def st5 : LStmt IForm := stmtAt 5 (by decide +kernel)
def st6 : LStmt IForm := stmtAt 6 (by decide +kernel)
def st7 : LStmt IForm := stmtAt 7 (by decide +kernel)
def st8 : LStmt IForm := stmtAt 8 (by decide +kernel)
def st9 : LStmt IForm := stmtAt 9 (by decide +kernel)
def st10 : LStmt IForm := stmtAt 10 (by decide +kernel)

/-- The registers `%p`, `%a`, `%q` and `%v`, and the parameter `buf`. -/
abbrev rP : RegRef := ⟨0, ⟨u64, 1⟩⟩
abbrev rA : RegRef := ⟨1, ⟨u64, 1⟩⟩
abbrev rQ : RegRef := ⟨2, ⟨u64, 1⟩⟩
abbrev rV : RegRef := ⟨3, ⟨u32, 1⟩⟩
abbrev vBuf : VarRef := ⟨.function, 0, .param⟩

/-- The forms the instructions decode to. -/
def fLd : PTX.Instructions.Ld.Form := ⟨some .param, false, u64, .reg rP none, .var vBuf 0, []⟩
def fCvt : PTX.Instructions.Cvt.Form := ⟨u64, u32, false, .reg rA none, .sreg .tid (some 0)⟩
def fDbl : PTX.Instructions.Add.Form := ⟨u64, false, .reg rA none, .reg rA none, .reg rA none⟩
def fSum : PTX.Instructions.Add.Form := ⟨u64, false, .reg rQ none, .reg rP none, .reg rA none⟩
def fGive : PTX.Instructions.St.Form := ⟨some .global, u32, .reg rQ 0, .reg rA none, []⟩
def fBar : PTX.Instructions.Bar.Form := ⟨.imm (.s64 0), none, true, []⟩
def fTake : PTX.Instructions.Ld.Form := ⟨some .global, false, u32, .reg rV none, .reg rQ 8, []⟩
def fKeep : PTX.Instructions.St.Form := ⟨some .global, u32, .reg rQ 4, .reg rV none, []⟩

theorem form0 : st0.form = .ld fLd := by decide +kernel
theorem form1 : st1.form = .cvt fCvt := by decide +kernel
theorem form2 : st2.form = .add fDbl := by decide +kernel
theorem form3 : st3.form = .add fDbl := by decide +kernel
theorem form4 : st4.form = .add fDbl := by decide +kernel
theorem form5 : st5.form = .add fSum := by decide +kernel
theorem form6 : st6.form = .st fGive := by decide +kernel
theorem form7 : st7.form = .bar fBar := by decide +kernel
theorem form8 : st8.form = .ld fTake := by decide +kernel
theorem form9 : st9.form = .st fKeep := by decide +kernel
theorem form10 : st10.form = .ret .ret := by decide +kernel

theorem guard0 : st0.guard = none := by decide +kernel
theorem guard1 : st1.guard = none := by decide +kernel
theorem guard2 : st2.guard = none := by decide +kernel
theorem guard3 : st3.guard = none := by decide +kernel
theorem guard4 : st4.guard = none := by decide +kernel
theorem guard5 : st5.guard = none := by decide +kernel
theorem guard6 : st6.guard = none := by decide +kernel
theorem guard7 : st7.guard = none := by decide +kernel
theorem guard8 : st8.guard = none := by decide +kernel
theorem guard9 : st9.guard = none := by decide +kernel
theorem guard10 : st10.guard = none := by decide +kernel

/-- The parameter of the kernel: the variable it is, that it does not live in the frame,
its size and its alignment; and that it is declared where it is loaded. -/
theorem params_eq : fn.params = [.var vBuf] := by decide +kernel
theorem var0 : fn.vars[0]?.map (fun v => (fn.inFrame 0 v, v.size?, v.decl.alignment.getD 1))
    = some (false, some 8, 8) := by decide +kernel
theorem hasVar0 : (Decls.of linked fn st0.config).hasVar vBuf = true := by decide +kernel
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

/-- The value `%p` has after the argument `buf` was loaded into it. -/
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

/-- `%tid.x` of thread `k` of a row of `n` threads. -/
theorem tid_x (l : Launch) {n k : Nat} (hb : l.block = ⟨n, 1, 1⟩) (hk : k < n) :
    (l.tid k).x = k := by
  show (l.block.coord k).x = k
  rw [hb]
  exact Nat.mod_eq_of_lt hk

/-- The value `%a` has after `%tid.x` was converted into it: the number of the thread. -/
theorem valueTid (l : Launch) {n k : Nat} (hb : l.block = ⟨n, 1, 1⟩) (hk : k < n)
    (hn : n ≤ 2 ^ 32) :
    u64.widen rA.type.width (PTX.Instructions.Cvt.convert u64 u32 false
      (u32.narrow (SpecialReg.tid.type.component (tidValue l ⟨0, k⟩) ((0 : Fin 4) : Nat)))) =
      BitVec.ofNat 64 k := by
  have e : SpecialReg.tid.type.component (tidValue l ⟨0, k⟩) 0 = BitVec.ofNat 32 (l.tid k).x :=
    VarType.component_ofComponents _ _ 0 (by decide)
  rw [PTX.Instructions.Cvt.convert_unsigned u64 u32 _ rfl]
  show BitVec.setWidth 64 (BitVec.ofNat 64 (BitVec.setWidth 32
    (SpecialReg.tid.type.component (tidValue l ⟨0, k⟩) 0)).toNat) = _
  rw [e, tid_x l hb hk]
  show BitVec.setWidth 64 (BitVec.ofNat 64 (BitVec.setWidth 32 (BitVec.ofNat 32 k)).toNat) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A doubling: what `add.u64 %a, %a, %a` leaves in `%a`. -/
theorem valueDbl (a : Nat) :
    fDbl.t.widen rA.type.width (PTX.Instructions.Add.value fDbl
      (u64.narrow (BitVec.ofNat 64 a : BitVec rA.type.width))
      (u64.narrow (BitVec.ofNat 64 a : BitVec rA.type.width))) = BitVec.ofNat 64 (2 * a) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.ofNat 64 a) +
    BitVec.setWidth 64 (BitVec.ofNat 64 a)) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, ← BitVec.ofNat_add, Nat.two_mul]

/-- The address of the record: what `add.u64 %q, %p, %a` leaves in `%q`. -/
theorem valueSum (buf a : BitVec 64) :
    fSum.t.widen rQ.type.width (PTX.Instructions.Add.value fSum
      (u64.narrow (buf : BitVec rP.type.width)) (u64.narrow (a : BitVec rA.type.width))) =
      buf + a := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 buf + BitVec.setWidth 64 a) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- Where the access `[%q+off]` of thread `k` is: `off` bytes into its record. -/
theorem address (buf : BitVec 64) {n k off : Nat} (hfit : buf.toNat + 8 * (n + 1) ≤ 2 ^ 64)
    (hk : k < n) (ho : off ≤ 8) :
    ((b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)).toNat +
      (BitVec.ofNat 64 off).toNat) % 2 ^ 64 = buf.toNat + 8 * k + off := by
  show ((BitVec.setWidth 64 (buf + BitVec.ofNat 64 (8 * k))).toNat +
    (BitVec.ofNat 64 off).toNat) % 2 ^ 64 = _
  rw [BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : 8 * k % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  have h2 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, Nat.mod_eq_of_lt (a := buf.toNat + 8 * k) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- What `st.global.u32 [%q], %a` stores: what the thread gives. -/
theorem valueGive (k : Nat) :
    BitVec.setWidth (8 * (fGive.t.width / 8))
      (u32.narrow (BitVec.ofNat 64 (8 * k) : BitVec rA.type.width)) = gives k := by
  show BitVec.setWidth 32 (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * k))) = BitVec.ofNat 32 (8 * k)
  apply BitVec.eq_of_toNat_eq
  simp

/-- What is in `%v` after a word was loaded into it, and what a store of `%v` stores. -/
theorem valueTake (v : BitVec 32) :
    fTake.t.widen rV.type.width (BitVec.setWidth fTake.t.width (v : BitVec (8 * (fTake.t.width / 8)))) = v := by
  show BitVec.setWidth 32 (BitVec.setWidth 32 v) = v
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem valueKeep (v : BitVec 32) :
    BitVec.setWidth (8 * (fKeep.t.width / 8)) (u32.narrow (v : BitVec rV.type.width)) = v := by
  show BitVec.setWidth 32 (BitVec.setWidth 32 v) = v
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]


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
region in its frame and no arrival at a barrier. -/
theorem start {l : Launch} {st : Start} {M : Machine} (hinit : Machine.init linked l st = some M)
    {w : BitVec 64} (hargs : st.args = [arg 8 w]) (o : List Nat) :
    ∃ p0, Params ⟨M, o⟩ p0 w ∧ ∀ j, l.has j = true →
      ∃ fr, Step.InCall ⟨M, o⟩ j fr [] ∧ fr.func = 0 ∧ fr.pc = 0 ∧ fr.phase = 0 ∧
        fr.addr? 0 = none ∧
        Step.Arrivals ⟨M, o⟩ j [] := by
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
    Start.paramRegions_get hpr (j := 0) (v := vBuf) (by rw [params_eq]; rfl)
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
      Frame.addr?_new_none _ _ _ (Frame.none_of_fits hfit hv0 e0.1), Step.arrivals_init hinit hhas o⟩

/-! ## Where a thread is -/

/-- The words of the buffer are four bytes apart. -/
theorem word_apart (buf : BitVec 64) {i j : Nat} (h : i ≠ j) :
    word buf j + 4 ≤ word buf i ∨ word buf i + 4 ≤ word buf j := by
  unfold word; omega

/-- The arrival of a thread at the barrier of the kernel. -/
def arrival (stamp : Nat) : Arrival :=
  { barrier := 0, count := none, waits := true, aligned := true, site := (0, 7), stamp }

/-- **What is asked of the launch and of the buffer**: the block is a row of `n` threads,
so that `%tid.x` is the number of the thread; and the records of the threads and the word
behind them end below `2^64`. -/
structure Shape (l : Launch) (n : Nat) (buf : BitVec 64) : Prop where
  block : l.block = ⟨n, 1, 1⟩
  small : n ≤ 2 ^ 32
  fit   : buf.toNat + 8 * (n + 1) ≤ 2 ^ 64

/-- **How far a thread has come before the barrier completes**, by its frame: before the
load of the address; with the address in `%p`; with `2^i` times its number in `%a`, for
`i` from 0 to 3; with the address of its record in `%q`; at the barrier, its word
written; or waiting at the barrier, with its arrival. -/
inductive Pre (buf : BitVec 64) (s : Exec) (k : Nat) (fr : Frame) : Prop where
  | load (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 0)
      (hno : fr.addr? 0 = none)
  | tid (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 1)
      (hP : fr.readReg rP = some buf)
  | dbl (i : Nat) (hi : i ≤ 3) (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ [])
      (hpc : fr.pc = 2 + i) (hP : fr.readReg rP = some buf)
      (hA : fr.readReg rA = some (BitVec.ofNat 64 (2 ^ i * k)))
  | give (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 6)
      (hA : fr.readReg rA = some (BitVec.ofNat 64 (8 * k)))
      (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
  | bar (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 7)
      (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
      (hmem : s.machine.global.load (word buf (2 * k)) 4 = .ok (gives k))
  | wait (stamp : Nat) (hph : fr.phase = 1) (harr : Step.Arrivals s ⟨0, k⟩ [arrival stamp])
      (hpc : fr.pc = 7) (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
      (hmem : s.machine.global.load (word buf (2 * k)) 4 = .ok (gives k))

/-- Thread `k` is in the kernel, on its way to the barrier or waiting at it. -/
def Before (buf : BitVec 64) (s : Exec) (k : Nat) : Prop :=
  ∃ fr, Step.InCall s ⟨0, k⟩ fr [] ∧ fr.func = 0 ∧ Pre buf s k fr

/-- Thread `k` waits at the barrier. -/
def Waits (buf : BitVec 64) (s : Exec) (k : Nat) : Prop :=
  ∃ fr stamp, Step.InCall s ⟨0, k⟩ fr [] ∧ fr.func = 0 ∧ fr.phase = 1 ∧
    Step.Arrivals s ⟨0, k⟩ [arrival stamp] ∧ fr.pc = 7 ∧
    fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)) ∧
    s.machine.global.load (word buf (2 * k)) 4 = .ok (gives k)

/-- **How far a thread has come after the barrier**: before the load of its neighbour's
word; with what it got in `%v`; or at the `ret`, its second word written. -/
inductive Post (buf : BitVec 64) (n : Nat) (x : BitVec 32) (s : Exec) (k : Nat) (fr : Frame) :
    Prop where
  | take (hpc : fr.pc = 8) (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
  | keep (hpc : fr.pc = 9) (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
      (hV : fr.readReg rV = some (gets n x k))
  | ret (hpc : fr.pc = 10)
      (hmem : s.machine.global.load (word buf (2 * k + 1)) 4 = .ok (gets n x k))

/-- Thread `k` is past the barrier: in the kernel at one of those stages, or it has exited
and its second word is written. -/
def After (buf : BitVec 64) (n : Nat) (x : BitVec 32) (s : Exec) (k : Nat) : Prop :=
  (∃ fr, Step.InCall s ⟨0, k⟩ fr [] ∧ fr.func = 0 ∧ fr.phase = 0 ∧ Post buf n x s k fr) ∨
    (s.machine.running ⟨0, k⟩ = false ∧
      s.machine.global.load (word buf (2 * k + 1)) 4 = .ok (gets n x k))

/-! ## The invariant -/

/-- The first phase: every thread is on its way to the barrier, or waits at it. -/
def PhaseA (buf : BitVec 64) (n : Nat) (s : Exec) : Prop := ∀ k, k < n → Before buf s k

/-- The second phase: every thread has written its first word and is past the barrier. -/
def PhaseB (buf : BitVec 64) (n : Nat) (x : BitVec 32) (s : Exec) : Prop :=
  (∀ k, k < n → s.machine.global.load (word buf (2 * k)) 4 = .ok (gives k)) ∧
    ∀ k, k < n → After buf n x s k

/-- **What holds of every state a schedule can reach.** The launch is `l`; the threads
that run are the threads 0 to `n - 1` of CTA 0; global memory is apart from the windows,
parameter memory holds the argument, every word of the records can be stored to, and the
word behind the records is as it was; and the threads are in one of the two phases. -/
structure Inv (l : Launch) (n : Nat) (buf : BitVec 64) (x : BitVec 32) (p0 : Placement)
    (s : Exec) : Prop where
  launch   : s.machine.launch = l
  outside  : ∀ id : ThreadId, ¬ (id.cta = 0 ∧ id.thread < n) → s.machine.running id = false
  apart    : Step.GlobalApart s
  params   : Params s p0 buf
  storable : ∀ i, i < 2 * n → ∀ v : BitVec 32,
    ∃ g', s.machine.global.store (word buf i) 4 v = .ok g'
  last     : s.machine.global.load (word buf (2 * n)) 4 = .ok x
  phase    : PhaseA buf n s ∨ PhaseB buf n x s

/-- **What a step of thread `k` left as it was**: the launch, parameter memory, the other
threads, that global memory is apart from the windows and that the words of the records
can be stored to, and every word of the buffer but the word `w`, if the step stored to
one. -/
structure Moved (buf : BitVec 64) (n k : Nat) (w : Option Nat) (s s' : Exec) : Prop where
  launch   : s'.machine.launch = s.machine.launch
  param    : s'.machine.param = s.machine.param
  others   : ∀ id : ThreadId, id ≠ ⟨0, k⟩ → s'.machine.thread? id = s.machine.thread? id
  apart    : Step.GlobalApart s'
  storable : ∀ i, i < 2 * n → ∀ v : BitVec 32,
    ∃ g', s'.machine.global.store (word buf i) 4 v = .ok g'
  loads    : ∀ i, w ≠ some i →
    s'.machine.global.load (word buf i) 4 = s.machine.global.load (word buf i) 4

variable {l : Launch} {n k : Nat} {buf : BitVec 64} {x : BitVec 32} {p0 : Placement}
  {s s' : Exec} {w : Option Nat} {fr : Frame}

theorem Params.congr {w : BitVec 64} (P : Params s p0 w)
    (hl : s'.machine.launch = s.machine.launch) (hp : s'.machine.param = s.machine.param) :
    Params s' p0 w := by
  obtain ⟨e, q, r, wf, a, lt, c⟩ := P
  refine ⟨?_, ?_, ?_, ?_, a, ?_, c⟩ <;>
    first
    | (rw [hl]; assumption)
    | (rw [hp]; assumption)

/-- A step that keeps what `Step.Kept` lists. -/
theorem Moved.of_kept (h : Inv l n buf x p0 s) (hk : Step.Kept ⟨0, k⟩ s s') :
    Moved buf n k none s s' :=
  { launch := hk.launch
    param := hk.param
    others := fun id hne => hk.others id (Ne.symm hne)
    apart := h.apart.kept hk
    storable := fun i hi v => by rw [hk.global]; exact h.storable i hi v
    loads := fun i _ => by rw [hk.global] }

/-- A step that stores to word `i` and keeps the rest. -/
theorem Moved.of_store (h : Inv l n buf x p0 s) {i : Nat} {v : BitVec 32} {g' : Mem}
    (hst : s.machine.global.store (word buf i) 4 v = .ok g')
    (hk : Step.Kept ⟨0, k⟩ { s with machine := { s.machine with global := g' } } s') :
    Moved buf n k (some i) s s' :=
  { launch := hk.launch
    param := hk.param
    others := fun id hne => hk.others id (Ne.symm hne)
    apart := (h.apart.store hst).kept hk
    storable := fun j hj v' => by
      rw [hk.global]
      obtain ⟨g2, h2⟩ := h.storable j hj v'
      exact Mem.store_after hst h2 v'
    loads := fun j hj => by
      rw [hk.global]
      exact Mem.load_store_disjoint hst (word_apart buf (fun e => hj (congrArg some e))) }

/-- The step of an arrival at the barrier. -/
theorem Moved.of_arrive (h : Inv l n buf x p0 s) {a : Arrival}
    (hk : Step.Kept ⟨0, k⟩ (Step.arrivedAt ⟨0, k⟩ a s) s') : Moved buf n k none s s' :=
  { launch := hk.launch.trans (Step.launch_onThread _ _)
    param := hk.param.trans (Step.param_onThread _ _)
    others := fun id hne =>
      (hk.others id (Ne.symm hne)).trans (Step.thread?_onThread_of_ne _ _ (Ne.symm hne))
    apart := by
      refine Step.GlobalApart.kept ?_ hk
      intro r hr v hv
      rw [Step.arrivedAt, Step.global_onThread] at hr
      rw [Step.arrivedAt, Step.launch_onThread] at hv
      exact h.apart r hr v hv
    storable := fun i hi v => by
      rw [hk.global, Step.arrivedAt, Step.global_onThread]; exact h.storable i hi v
    loads := fun i _ => by rw [hk.global, Step.arrivedAt, Step.global_onThread] }

/-- **The invariant after a step of a thread**, from what it left and the phase after. -/
theorem Inv.moved (h : Inv l n buf x p0 s) (hk : k < n) (hm : Moved buf n k w s s')
    (hw : w ≠ some (2 * n)) (hph : PhaseA buf n s' ∨ PhaseB buf n x s') : Inv l n buf x p0 s' :=
  { launch := hm.launch.trans h.launch
    outside := fun id hid => by
      have hne : id ≠ ⟨0, k⟩ := fun e => hid (e ▸ ⟨rfl, hk⟩)
      exact (Machine.running_congr (hm.others id hne)).trans (h.outside id hid)
    apart := hm.apart
    params := h.params.congr hm.launch hm.param
    storable := hm.storable
    last := (hm.loads (2 * n) hw).trans h.last
    phase := hph }

theorem ne_tid {k' k : Nat} (h : k' ≠ k) : (⟨0, k'⟩ : ThreadId) ≠ ⟨0, k⟩ :=
  fun e => h (congrArg ThreadId.thread e)

theorem Pre.moved {k' : Nat} {fr : Frame} (h : Pre buf s k' fr) (hm : Moved buf n k w s s')
    (hne : k' ≠ k) (hw : w ≠ some (2 * k')) : Pre buf s' k' fr := by
  have e := hm.others ⟨0, k'⟩ (ne_tid hne)
  have hl := hm.loads (2 * k') hw
  cases h with
  | load hph harr hpc hno => exact .load hph (harr.of_thread? e) hpc hno
  | tid hph harr hpc hP => exact .tid hph (harr.of_thread? e) hpc hP
  | dbl i hi hph harr hpc hP hA => exact .dbl i hi hph (harr.of_thread? e) hpc hP hA
  | give hph harr hpc hA hQ => exact .give hph (harr.of_thread? e) hpc hA hQ
  | bar hph harr hpc hQ hmem => exact .bar hph (harr.of_thread? e) hpc hQ (hl.trans hmem)
  | wait st hph harr hpc hQ hmem => exact .wait st hph (harr.of_thread? e) hpc hQ (hl.trans hmem)

theorem Before.moved {k' : Nat} (h : Before buf s k') (hm : Moved buf n k w s s')
    (hne : k' ≠ k) (hw : w ≠ some (2 * k')) : Before buf s' k' := by
  obtain ⟨fr, hin, hf, hp⟩ := h
  exact ⟨fr, hin.of_thread? (hm.others _ (ne_tid hne)), hf, hp.moved hm hne hw⟩

theorem Waits.moved {k' : Nat} (h : Waits buf s k') (hm : Moved buf n k w s s')
    (hne : k' ≠ k) (hw : w ≠ some (2 * k')) : Waits buf s' k' := by
  obtain ⟨fr, st, hin, hf, hph, harr, hpc, hQ, hmem⟩ := h
  have e := hm.others ⟨0, k'⟩ (ne_tid hne)
  exact ⟨fr, st, hin.of_thread? e, hf, hph, harr.of_thread? e, hpc, hQ,
    (hm.loads (2 * k') hw).trans hmem⟩

theorem After.moved {k' : Nat} (h : After buf n x s k') (hm : Moved buf n k w s s')
    (hne : k' ≠ k) (hw : w ≠ some (2 * k' + 1)) : After buf n x s' k' := by
  have e := hm.others ⟨0, k'⟩ (ne_tid hne)
  have hl := hm.loads (2 * k' + 1) hw
  rcases h with ⟨fr, hin, hf, hph, hp⟩ | ⟨hr, hmem⟩
  · refine .inl ⟨fr, hin.of_thread? e, hf, hph, ?_⟩
    cases hp with
    | take hpc hQ => exact .take hpc hQ
    | keep hpc hQ hV => exact .keep hpc hQ hV
    | ret hpc hmem => exact .ret hpc (hl.trans hmem)
  · exact .inr ⟨(Machine.running_congr e).trans hr, hl.trans hmem⟩

/-- The first phase after a step of thread `k` that stored to no word of another thread. -/
theorem PhaseA.moved (hA : PhaseA buf n s) (hm : Moved buf n k w s s')
    (hw : w = none ∨ w = some (2 * k)) (hb : Before buf s' k) : PhaseA buf n s' :=
  fun k' hk' => by
    by_cases e : k' = k
    · rw [e]; exact hb
    · refine (hA k' hk').moved hm e fun hc => ?_
      rcases hw with h0 | h0 <;> rw [h0] at hc
      · cases hc
      · exact e (by have := Option.some.inj hc; omega)

/-- The second phase after such a step of thread `k`. -/
theorem PhaseB.moved (hB : PhaseB buf n x s) (hm : Moved buf n k w s s')
    (hw : w = none ∨ w = some (2 * k + 1)) (ha : After buf n x s' k) : PhaseB buf n x s' := by
  refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
  · refine (hm.loads (2 * k') fun hc => ?_).trans (hB.1 k' hk')
    rcases hw with h0 | h0 <;> rw [h0] at hc
    · cases hc
    · have := Option.some.inj hc; omega
  · by_cases e : k' = k
    · rw [e]; exact ha
    · refine (hB.2 k' hk').moved hm e fun hc => ?_
      rcases hw with h0 | h0 <;> rw [h0] at hc
      · cases hc
      · exact e (by have := Option.some.inj hc; omega)

/-- The block has `n` threads. -/
theorem count_eq (sh : Shape l n buf) (h : Inv l n buf x p0 s) :
    s.machine.launch.block.count = n := by
  rw [h.launch, sh.block]
  simp [Dim3.count]

/-! ## The steps before the barrier -/

/-- What a frame is after one register was written and the thread went on. -/
theorem wrote (fr : Frame) (r : RegRef) (v : BitVec r.type.width) (hf : fr.func = 0)
    (hw : 0 < r.type.base.width) :
    ((fr.writeReg r v).advance).func = 0 ∧ ((fr.writeReg r v).advance).pc = fr.pc + 1 ∧
      ((fr.writeReg r v).advance).phase = 0 ∧
      ((fr.writeReg r v).advance).readReg r = some v ∧
      ∀ q : RegRef, r.id ≠ q.id → ((fr.writeReg r v).advance).readReg q = fr.readReg q :=
  ⟨(Frame.func_writeReg _ _ _).trans hf, congrArg (· + 1) (Frame.pc_writeReg _ _ _), rfl,
   Frame.readReg_writeReg_same fr r v hw, fun q hne => Frame.readReg_writeReg_of_ne fr r q v hne⟩

/-- **What a step of thread `k` on its way to the barrier gives**: a state in which the
thread is one instruction further, or waits at the barrier; the step left the rest as it
was (`Moved`), and stored to no word but the first of the thread's record. -/
def RawA (buf : BitVec 64) (n k : Nat) (s : Exec) (fr : Frame) : Prop :=
  ∃ s' fr' w, Step.Takes semantics linked ⟨0, k⟩ s (.ok s') ∧ Moved buf n k w s s' ∧
    (w = none ∨ w = some (2 * k)) ∧ Step.InCall s' ⟨0, k⟩ fr' [] ∧ fr'.func = 0 ∧
    Pre buf s' k fr' ∧ ((fr'.pc = fr.pc + 1 ∧ fr'.phase = 0) ∨ (fr.pc = 7 ∧ fr'.phase = 1))

/-- 0: `ld.param.u64 %p, [buf]`. -/
theorem raw_load (h : Inv l n buf x p0 s) (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0)
    (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 0)
    (hno : fr.addr? 0 = none) : RawA buf n k s fr := by
  have P := h.params
  have hat : Step.At linked ⟨0, k⟩ s st0 (declsAt st0) := at_ hin hf hpc hph _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step_param fLd (r := rP) (v := vBuf)
    (place := p0) (bytes := arg 8 buf) hin hat (Step.guardHolds_of_none guard0 s) form0 rfl rfl rfl
    hasVar0 rfl rfl (hf.trans P.entry.symm) hno P.place
    (by rw [P.regions]; simp) P.wf P.pos (arg_size 8 buf) P.al P.lt P.b
    (hin.writes_reg (fit := .wide) (r := rP) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hph', hsame, _⟩ := wrote fr rP _ hf (by decide)
  have hP := hsame.trans (congrArg some (value64 buf))
  have hcol : semantics.collective st0.form = none := by rw [form0]; rfl
  exact ⟨s1, _, none, (Step.takes_of_at hat hcol).mpr hb, Moved.of_kept h k1, .inl rfl, h1, hfunc,
    .tid hph' (harr.of_kept k1 h1.running) (hpc'.trans (by rw [hpc])) hP, .inl ⟨hpc', hph'⟩⟩

/-- 1: `cvt.u64.u32 %a, %tid.x`. -/
theorem raw_tid (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hk : k < n)
    (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hph : fr.phase = 0)
    (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 1) (hP : fr.readReg rP = some buf) :
    RawA buf n k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st1 (declsAt st1) := at_ hin hf hpc hph _
  obtain ⟨th, hth, _⟩ := hin.thread
  have hv : s.machine.launch.sreg? ⟨0, k⟩ .tid = some (tidValue l ⟨0, k⟩) := by
    rw [h.launch]; exact sreg_tid l _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Cvt.step fCvt (r := rA)
    (x := u32.narrow (SpecialReg.tid.type.component (tidValue l ⟨0, k⟩) ((0 : Fin 4) : Nat)))
    hin hat (Step.guardHolds_of_none guard1 s) form1 rfl
    (Interp.reads_sreg_comp (i := 0) (by decide) (by decide) hth hv)
    (hin.writes_reg (fit := .wide) (r := rA) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hph', hsame, hother⟩ := wrote fr rA _ hf (by decide)
  have hP' := (hother rP (by decide)).trans hP
  have hA := hsame.trans (congrArg some (valueTid l sh.block hk sh.small))
  have hcol : semantics.collective st1.form = none := by rw [form1]; rfl
  exact ⟨s1, _, none, (Step.takes_of_at hat hcol).mpr hb, Moved.of_kept h k1, .inl rfl, h1, hfunc,
    .dbl 0 (by omega) hph' (harr.of_kept k1 h1.running) (hpc'.trans (by rw [hpc])) hP'
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hA), .inl ⟨hpc', hph'⟩⟩

/-- 2 to 4: `add.u64 %a, %a, %a`. -/
theorem raw_dbl {st : LStmt IForm} (h : Inv l n buf x p0 s) (hin : Step.InCall s ⟨0, k⟩ fr [])
    (hf : fr.func = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) {i : Nat} (hi : i < 3)
    (hpc : fr.pc = 2 + i) (hat : Step.At linked ⟨0, k⟩ s st (declsAt st))
    (hform : st.form = .add fDbl) (hguard : st.guard = none) (hP : fr.readReg rP = some buf)
    (hA : fr.readReg rA = some (BitVec.ofNat 64 (2 ^ i * k))) : RawA buf n k s fr := by
  have hrd : Interp.Reads (declsAt st) ⟨0, k⟩ u64 (.reg rA none) s
      (u64.narrow (BitVec.ofNat 64 (2 ^ i * k) : BitVec rA.type.width)) :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hA
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Add.step fDbl (r := rA) hin hat
    (Step.guardHolds_of_none hguard s) hform rfl hrd hrd
    (hin.writes_reg (r := rA) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hph', hsame, hother⟩ := wrote fr rA _ hf (by decide)
  have hP' := (hother rP (by decide)).trans hP
  have hA' := hsame.trans (congrArg some (valueDbl (2 ^ i * k)))
  have e : 2 * (2 ^ i * k) = 2 ^ (i + 1) * k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
  rw [e] at hA'
  have hcol : semantics.collective st.form = none := by rw [hform]; rfl
  exact ⟨s1, _, none, (Step.takes_of_at hat hcol).mpr hb, Moved.of_kept h k1, .inl rfl, h1, hfunc,
    .dbl (i + 1) (by omega) hph' (harr.of_kept k1 h1.running) (by rw [hpc', hpc]; omega) hP' hA',
    .inl ⟨hpc', hph'⟩⟩

/-- 5: `add.u64 %q, %p, %a`. -/
theorem raw_sum (h : Inv l n buf x p0 s) (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0)
    (hph : fr.phase = 0) (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 5)
    (hP : fr.readReg rP = some buf) (hA : fr.readReg rA = some (BitVec.ofNat 64 (8 * k))) :
    RawA buf n k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st5 (declsAt st5) := at_ hin hf hpc hph _
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Add.step fSum (r := rQ) hin hat
    (Step.guardHolds_of_none guard5 s) form5 rfl
    (hin.reads_reg (t := u64) (r := rP) rfl (by decide) (hasReg _ _ (by decide +kernel)) hP)
    (hin.reads_reg (t := u64) (r := rA) rfl (by decide) (hasReg _ _ (by decide +kernel)) hA)
    (hin.writes_reg (r := rQ) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hph', hsame, hother⟩ := wrote fr rQ _ hf (by decide)
  have hA' := (hother rA (by decide)).trans hA
  have hQ := hsame.trans (congrArg some (valueSum buf (BitVec.ofNat 64 (8 * k))))
  have hcol : semantics.collective st5.form = none := by rw [form5]; rfl
  exact ⟨s1, _, none, (Step.takes_of_at hat hcol).mpr hb, Moved.of_kept h k1, .inl rfl, h1, hfunc,
    .give hph' (harr.of_kept k1 h1.running) (hpc'.trans (by rw [hpc])) hA' hQ, .inl ⟨hpc', hph'⟩⟩

/-- 6: `st.global.u32 [%q], %a`. The thread writes the first word of its record. -/
theorem raw_give (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hk : k < n)
    (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hph : fr.phase = 0)
    (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 6)
    (hA : fr.readReg rA = some (BitVec.ofNat 64 (8 * k)))
    (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k))) : RawA buf n k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st6 (declsAt st6) := at_ hin hf hpc hph _
  have hrd : Interp.Reads (declsAt st6) ⟨0, k⟩ u32 (.reg rA none) s
      (u32.narrow (BitVec.ofNat 64 (8 * k) : BitVec rA.type.width)) .wide :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hA
  have hqr : Interp.Reads (declsAt st6) ⟨0, k⟩ .b64 (.reg rQ none) s
      (b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)) :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hQ
  have ea : ((b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)).toNat +
      (0 : BitVec 64).toNat) % 2 ^ 64 = word buf (2 * k) :=
    (address buf sh.fit hk (off := 0) (by omega)).trans (by unfold word; omega)
  have he : PTX.Instructions.Addr.EvalsTo (declsAt st6) ⟨0, k⟩ (some .global) false
      (.reg rQ 0) s { space := some .global } (word buf (2 * k)) := by
    have := PTX.Instructions.Addr.evalsTo_reg (space := some .global) (entry := false)
      (off := 0) hqr
    rwa [ea] at this
  obtain ⟨g', hst0⟩ := h.storable (2 * k) (by omega) (gives k)
  have hst : s.machine.global.store (word buf (2 * k)) (fGive.t.width / 8)
      (BitVec.setWidth (8 * (fGive.t.width / 8))
        (u32.narrow (BitVec.ofNat 64 (8 * k) : BitVec rA.type.width))) = .ok g' :=
    Eq.mpr (congrArg (fun v : BitVec 32 =>
      s.machine.global.store (word buf (2 * k)) 4 v = .ok g') (valueGive k)) hst0
  obtain ⟨s1, hb, h1, hglob, k1⟩ := PTX.Instructions.St.step_global fGive
    (a := word buf (2 * k)) hin h.apart hat (Step.guardHolds_of_none guard6 s) form6 hrd he
    (by decide) hst
  have hcol : semantics.collective st6.form = none := by rw [form6]; rfl
  have harr0 : Step.Arrivals { s with machine := { s.machine with global := g' } } ⟨0, k⟩ [] :=
    harr
  refine ⟨s1, _, some (2 * k), (Step.takes_of_at hat hcol).mpr hb, Moved.of_store h hst0 k1,
    .inr rfl, h1, hf, .bar rfl (harr0.of_kept k1 h1.running) (by simp [hpc]) hQ ?_,
    .inl ⟨rfl, rfl⟩⟩
  rw [hglob]
  exact Mem.load_store_same hst0

/-- The arrivals of a thread on its way to the barrier: none, or the one it waits with. -/
theorem Pre.arrivals {k' : Nat} {fr' : Frame} (h : Pre buf s k' fr') :
    Step.Arrivals s ⟨0, k'⟩ [] ∨ ∃ st, Step.Arrivals s ⟨0, k'⟩ [arrival st] := by
  cases h with
  | load _ harr _ _ => exact .inl harr
  | tid _ harr _ _ => exact .inl harr
  | dbl _ _ _ harr _ _ _ => exact .inl harr
  | give _ harr _ _ _ => exact .inl harr
  | bar _ harr _ _ _ => exact .inl harr
  | wait st _ harr _ _ _ => exact .inr ⟨st, harr⟩

/-- 7: `bar.sync 0`. The thread arrives at the barrier and waits. -/
theorem raw_bar (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hA : PhaseA buf n s)
    (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hph : fr.phase = 0)
    (harr : Step.Arrivals s ⟨0, k⟩ []) (hpc : fr.pc = 7)
    (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
    (hmem : s.machine.global.load (word buf (2 * k)) 4 = .ok (gives k)) : RawA buf n k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st7 (declsAt st7) := at_ hin hf hpc hph _
  have ha : Interp.Reads (declsAt st7) ⟨0, k⟩ .u32 fBar.a s (0 : BitVec u32.width) :=
    Interp.reads_imm (by decide +kernel)
  obtain ⟨th, hth, hfr⟩ := hin
  obtain ⟨th0, e0, harr0⟩ := harr
  rw [hth] at e0
  cases e0
  have htop : th.top? = some fr := by simp [Thread.top?, hfr]
  obtain ⟨stamp, hok⟩ := Interp.arrived_ok (id := ⟨0, k⟩) (a := 0) (count := none)
    (aligned := true) (waits := true) (M := s.machine) htop (by decide) (by simp)
    (fun b hb => nomatch hb)
    (fun y hy => by rw [harr0] at hy; cases hy)
    (fun k' th' y hlt' hth' hy => by
      by_cases hk' : k' < n
      · obtain ⟨fr', _, _, hp'⟩ := hA k' hk'
        rcases hp'.arrivals with ⟨t1, e1, a1⟩ | ⟨st, t1, e1, a1⟩
        · rw [hth'] at e1
          cases e1
          rw [a1] at hy
          cases hy
        · rw [hth'] at e1
          cases e1
          rw [a1] at hy
          have : y = arrival st := by
            simp only [List.find?_cons, arrival] at hy
            exact (Option.some.inj hy).symm
          rw [this, hf, hpc]
          exact ⟨rfl, rfl⟩
      · exact absurd (count_eq sh h ▸ hlt') hk')
  have hx : (⟨0, none, true, true, (fr.func, fr.pc), stamp, none⟩ : Arrival) = arrival stamp := by
    rw [hf, hpc]
    rfl
  rw [hx] at hok
  have hin : Step.InCall s ⟨0, k⟩ fr [] := ⟨th, hth, hfr⟩
  obtain ⟨s1, hb, h1, harr', k1⟩ := PTX.Instructions.Bar.step_arrive fBar (a := 0)
    (count := none) (x := arrival stamp) (l := []) hin hat (Step.guardHolds_of_none guard7 s)
    form7 ha rfl ⟨th, hth, harr0⟩
    (fun th' hth' => by
      rw [hth] at hth'
      cases hth'
      exact hok)
  have hcol : semantics.collective st7.form = none := by rw [form7]; rfl
  have hm := Moved.of_arrive h k1
  refine ⟨s1, _, none, (Step.takes_of_at hat hcol).mpr hb, hm, .inl rfl, h1, hf,
    .wait stamp rfl harr' hpc hQ ?_, .inr ⟨hpc, rfl⟩⟩
  exact (hm.loads (2 * k) (by simp)).trans hmem

/-- **A step of a thread on its way to the barrier**, whichever instruction it is at. -/
theorem rawA (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hA : PhaseA buf n s) (hk : k < n)
    (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hp : Pre buf s k fr)
    (hph : fr.phase = 0) : RawA buf n k s fr := by
  cases hp with
  | load _ harr hpc hno => exact raw_load h hin hf hph harr hpc hno
  | tid _ harr hpc hP => exact raw_tid sh h hk hin hf hph harr hpc hP
  | dbl i hi _ harr hpc hP hA' =>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact raw_dbl h hin hf harr (by omega) hpc
        (at_ hin hf hpc hph _ : Step.At linked ⟨0, k⟩ s st2 (declsAt st2)) form2 guard2 hP hA'
    · exact raw_dbl h hin hf harr (by omega) hpc
        (at_ hin hf hpc hph _ : Step.At linked ⟨0, k⟩ s st3 (declsAt st3)) form3 guard3 hP hA'
    · exact raw_dbl h hin hf harr (by omega) hpc
        (at_ hin hf hpc hph _ : Step.At linked ⟨0, k⟩ s st4 (declsAt st4)) form4 guard4 hP hA'
    · exact raw_sum h hin hf hph harr hpc hP hA'
  | give _ harr hpc hA' hQ => exact raw_give sh h hk hin hf hph harr hpc hA' hQ
  | bar _ harr hpc hQ hmem => exact raw_bar sh h hA hin hf hph harr hpc hQ hmem
  | wait st hph' _ _ _ _ => rw [hph] at hph'; cases hph'


/-! ## The steps after the barrier -/

/-- **What a step of thread `k` past the barrier gives**: a state in which the thread is
one instruction further, or has exited with its second word written; the step left the
rest as it was, and stored to no word but the second of the thread's record. -/
def RawB (buf : BitVec 64) (n : Nat) (x : BitVec 32) (k : Nat) (s : Exec) (fr : Frame) : Prop :=
  ∃ s' w, Step.Takes semantics linked ⟨0, k⟩ s (.ok s') ∧ Moved buf n k w s s' ∧
    (w = none ∨ w = some (2 * k + 1)) ∧
    ((∃ fr', Step.InCall s' ⟨0, k⟩ fr' [] ∧ fr'.func = 0 ∧ fr'.phase = 0 ∧
        Post buf n x s' k fr' ∧ fr'.pc = fr.pc + 1) ∨
      (s'.machine.running ⟨0, k⟩ = false ∧
        s'.machine.global.load (word buf (2 * k + 1)) 4 = .ok (gets n x k)))

/-- 8: `ld.global.u32 %v, [%q+8]`. The thread reads what its neighbour wrote, or for the
last thread the word behind the records. -/
theorem raw_take (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hB : PhaseB buf n x s)
    (hk : k < n) (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hph : fr.phase = 0)
    (hpc : fr.pc = 8) (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k))) :
    RawB buf n x k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st8 (declsAt st8) := at_ hin hf hpc hph _
  have hqr : Interp.Reads (declsAt st8) ⟨0, k⟩ .b64 (.reg rQ none) s
      (b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)) :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hQ
  have ea : ((b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)).toNat +
      (8 : BitVec 64).toNat) % 2 ^ 64 = word buf (2 * k + 2) :=
    (address buf sh.fit hk (off := 8) (by omega)).trans (by unfold word; omega)
  have he : PTX.Instructions.Addr.EvalsTo (declsAt st8) ⟨0, k⟩ (some .global) false
      (.reg rQ 8) s { space := some .global } (word buf (2 * k + 2)) := by
    have := PTX.Instructions.Addr.evalsTo_reg (space := some .global) (entry := false)
      (off := 8) hqr
    rwa [ea] at this
  have hload : s.machine.global.load (word buf (2 * k + 2)) (fTake.t.width / 8) =
      .ok (gets n x k) := by
    unfold gets
    by_cases hlt : k + 1 < n
    · simp only [hlt, ↓reduceIte]
      exact hB.1 (k + 1) hlt
    · simp only [hlt, ↓reduceIte]
      have e : 2 * k + 2 = 2 * n := by omega
      rw [e]
      exact h.last
  obtain ⟨s1, hb, h1, k1⟩ := PTX.Instructions.Ld.step fTake (r := rV) hin hat
    (Step.guardHolds_of_none guard8 s) form8 rfl he
    (hin.loads_global h.apart (by decide) hload)
    (hin.writes_reg (fit := .wide) (r := rV) rfl (by decide) (hasReg _ _ (by decide +kernel)))
  obtain ⟨hfunc, hpc', hph', hsame, hother⟩ := wrote fr rV _ hf (by decide)
  have hQ' := (hother rQ (by decide)).trans hQ
  have hV := hsame.trans (congrArg some (valueTake (gets n x k)))
  have hcol : semantics.collective st8.form = none := by rw [form8]; rfl
  exact ⟨s1, none, (Step.takes_of_at hat hcol).mpr hb, Moved.of_kept h k1, .inl rfl,
    .inl ⟨_, h1, hfunc, hph', .keep (hpc'.trans (by rw [hpc])) hQ' hV, hpc'⟩⟩

/-- 9: `st.global.u32 [%q+4], %v`. The thread writes the second word of its record. -/
theorem raw_keep (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hk : k < n)
    (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hph : fr.phase = 0)
    (hpc : fr.pc = 9) (hQ : fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k)))
    (hV : fr.readReg rV = some (gets n x k)) : RawB buf n x k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st9 (declsAt st9) := at_ hin hf hpc hph _
  have hrd : Interp.Reads (declsAt st9) ⟨0, k⟩ u32 (.reg rV none) s
      (u32.narrow (gets n x k : BitVec rV.type.width)) .wide :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hV
  have hqr : Interp.Reads (declsAt st9) ⟨0, k⟩ .b64 (.reg rQ none) s
      (b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)) :=
    hin.reads_reg rfl (by decide) (hasReg _ _ (by decide +kernel)) hQ
  have ea : ((b64.narrow (buf + BitVec.ofNat 64 (8 * k) : BitVec rQ.type.width)).toNat +
      (4 : BitVec 64).toNat) % 2 ^ 64 = word buf (2 * k + 1) :=
    (address buf sh.fit hk (off := 4) (by omega)).trans (by unfold word; omega)
  have he : PTX.Instructions.Addr.EvalsTo (declsAt st9) ⟨0, k⟩ (some .global) false
      (.reg rQ 4) s { space := some .global } (word buf (2 * k + 1)) := by
    have := PTX.Instructions.Addr.evalsTo_reg (space := some .global) (entry := false)
      (off := 4) hqr
    rwa [ea] at this
  obtain ⟨g', hst0⟩ := h.storable (2 * k + 1) (by omega) (gets n x k)
  have hst : s.machine.global.store (word buf (2 * k + 1)) (fKeep.t.width / 8)
      (BitVec.setWidth (8 * (fKeep.t.width / 8))
        (u32.narrow (gets n x k : BitVec rV.type.width))) = .ok g' :=
    Eq.mpr (congrArg (fun v : BitVec 32 =>
      s.machine.global.store (word buf (2 * k + 1)) 4 v = .ok g') (valueKeep (gets n x k))) hst0
  obtain ⟨s1, hb, h1, hglob, k1⟩ := PTX.Instructions.St.step_global fKeep
    (a := word buf (2 * k + 1)) hin h.apart hat (Step.guardHolds_of_none guard9 s) form9 hrd he
    (by decide) hst
  have hcol : semantics.collective st9.form = none := by rw [form9]; rfl
  refine ⟨s1, some (2 * k + 1), (Step.takes_of_at hat hcol).mpr hb, Moved.of_store h hst0 k1,
    .inr rfl, .inl ⟨_, h1, hf, rfl, .ret (by simp [hpc]) ?_, rfl⟩⟩
  rw [hglob]
  exact Mem.load_store_same hst0

/-- 10: `ret`. The thread exits. -/
theorem raw_ret (h : Inv l n buf x p0 s) (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0)
    (hph : fr.phase = 0) (hpc : fr.pc = 10)
    (hmem : s.machine.global.load (word buf (2 * k + 1)) 4 = .ok (gets n x k)) :
    RawB buf n x k s fr := by
  have hat : Step.At linked ⟨0, k⟩ s st10 (declsAt st10) := at_ hin hf hpc hph _
  obtain ⟨s1, hb, hrun, k1⟩ := PTX.Instructions.Ret.step .ret hin hat
    (Step.guardHolds_of_none guard10 s) form10
  have hm := Moved.of_kept h k1
  have hcol : semantics.collective st10.form = none := by rw [form10]; rfl
  exact ⟨s1, none, (Step.takes_of_at hat hcol).mpr hb, hm, .inl rfl,
    .inr ⟨hrun, (hm.loads _ (by simp)).trans hmem⟩⟩

/-- **A step of a thread past the barrier**, whichever instruction it is at. -/
theorem rawB (sh : Shape l n buf) (h : Inv l n buf x p0 s) (hB : PhaseB buf n x s) (hk : k < n)
    (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hph : fr.phase = 0)
    (hp : Post buf n x s k fr) : RawB buf n x k s fr := by
  cases hp with
  | take hpc hQ => exact raw_take sh h hB hk hin hf hph hpc hQ
  | keep hpc hQ hV => exact raw_keep sh h hk hin hf hph hpc hQ hV
  | ret hpc hmem => exact raw_ret h hin hf hph hpc hmem

/-! ## The invariant after a step -/

theorem Inv.nextA (h : Inv l n buf x p0 s) (hA : PhaseA buf n s) (hk : k < n)
    (hm : Moved buf n k w s s') (hw : w = none ∨ w = some (2 * k)) (hb : Before buf s' k) :
    Inv l n buf x p0 s' ∧ PhaseA buf n s' := by
  have hA' := hA.moved hm hw hb
  refine ⟨h.moved hk hm (fun hc => ?_) (.inl hA'), hA'⟩
  rcases hw with h0 | h0 <;> rw [h0] at hc
  · cases hc
  · have := Option.some.inj hc; omega

theorem Inv.nextB (h : Inv l n buf x p0 s) (hB : PhaseB buf n x s) (hk : k < n)
    (hm : Moved buf n k w s s') (hw : w = none ∨ w = some (2 * k + 1))
    (ha : After buf n x s' k) : Inv l n buf x p0 s' ∧ PhaseB buf n x s' := by
  have hB' := hB.moved hm hw ha
  refine ⟨h.moved hk hm (fun hc => ?_) (.inr hB'), hB'⟩
  rcases hw with h0 | h0 <;> rw [h0] at hc
  · cases hc
  · have := Option.some.inj hc; omega

/-! ## The barrier -/

theorem hst7 : fn.body.bind (·[7]?) = some st7 := hstmt 7 _

/-- A thread on its way to the barrier that is not in its first phase waits at it. -/
theorem Pre.waits (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hp : Pre buf s k fr)
    (hph : fr.phase ≠ 0) : Waits buf s k := by
  cases hp with
  | wait st hph' harr hpc hQ hmem => exact ⟨fr, st, hin, hf, hph', harr, hpc, hQ, hmem⟩
  | load h0 _ _ _ => exact absurd h0 hph
  | tid h0 _ _ _ => exact absurd h0 hph
  | dbl _ _ h0 _ _ _ _ => exact absurd h0 hph
  | give h0 _ _ _ _ => exact absurd h0 hph
  | bar h0 _ _ _ _ => exact absurd h0 hph

theorem Pre.pc_le {fr : Frame} (hp : Pre buf s k fr) : fr.pc ≤ 7 := by
  cases hp <;> omega

theorem Post.pc_le {fr : Frame} (hp : Post buf n x s k fr) : fr.pc ≤ 10 := by
  cases hp <;> omega

theorem Before.running (h : Before buf s k) : s.machine.running ⟨0, k⟩ = true := by
  obtain ⟨_, hin, _⟩ := h
  exact hin.running

/-- A thread before the barrier waits at it, or has not arrived. -/
theorem Before.waits_or_fresh (h : Before buf s k) :
    Waits buf s k ∨ Step.Arrivals s ⟨0, k⟩ [] := by
  obtain ⟨fr, hin, hf, hp⟩ := h
  cases hp with
  | wait st hph harr hpc hQ hmem => exact .inl ⟨fr, st, hin, hf, hph, harr, hpc, hQ, hmem⟩
  | load _ harr _ _ => exact .inr harr
  | tid _ harr _ _ => exact .inr harr
  | dbl _ _ _ harr _ _ _ => exact .inr harr
  | give _ harr _ _ _ => exact .inr harr
  | bar _ harr _ _ _ => exact .inr harr

/-- A thread that waits at the barrier is parked. -/
theorem parked_of (hin : Step.InCall s ⟨0, k⟩ fr []) (hf : fr.func = 0) (hpc : fr.pc = 7)
    (hph : fr.phase = 1) : Step.parked semantics linked s.machine ⟨0, k⟩ = true :=
  hin.parked (hfn_of hf) (by rw [hpc]; exact hst7) (by rw [form7]; rfl) (by rw [hph]; decide)

/-- **While a thread has not arrived, a thread that waits takes no step**, with any
outcome. -/
theorem no_step_while_fresh (sh : Shape l n buf) (h : Inv l n buf x p0 s)
    (hA : PhaseA buf n s) {k' : Nat} (hw : Waits buf s k) (hk' : k' < n)
    (hfresh : Step.Arrivals s ⟨0, k'⟩ []) (out : Except Failure Exec) :
    ¬ Step.Takes semantics linked ⟨0, k⟩ s out := by
  obtain ⟨fr, stamp, hin, hf, hph, ⟨th, hth, ha⟩, hpc, _, _⟩ := hw
  have hn := count_eq sh h
  refine Step.not_takes_of_not_ready (Step.not_ready_of_fresh (parked_of hin hf hpc hph) (a := 0)
    (k := k') (x := arrival stamp) hth (by rw [ha]; rfl) rfl rfl (by rw [hn]; exact hk')
    (hA k' hk').running
    (fun th'' h'' => by
      obtain ⟨t, e, a⟩ := hfresh
      rw [e] at h''
      cases h''
      rw [a]
      rfl)
    (fun y hy => ?_)) out
  obtain ⟨hlt, thy, hthy, hfy⟩ := Step.mem_arrivals.mp hy
  obtain ⟨fr', _, _, hp'⟩ := hA y.1 (hn ▸ hlt)
  rcases hp'.arrivals with ⟨t1, e1, a1⟩ | ⟨st, t1, e1, a1⟩
  · rw [hthy] at e1
    cases e1
    rw [a1] at hfy
    cases hfy
  · rw [hthy] at e1
    cases e1
    rw [a1] at hfy
    have : y.2 = arrival st := by
      simp only [List.find?_cons, arrival] at hfy
      exact (Option.some.inj hfy).symm
    rw [this]
    rfl

/-- **The barrier completes.** When every thread waits, the step named by any of them has
one outcome: every thread is past the barrier, at the load of its neighbour's word. -/
theorem release_step (sh : Shape l n buf) (h : Inv l n buf x p0 s)
    (hall : ∀ k', k' < n → Waits buf s k') (hk : k < n) :
    ∃ s', Step.Takes semantics linked ⟨0, k⟩ s (.ok s') ∧ Inv l n buf x p0 s' ∧
      PhaseB buf n x s' := by
  have hn := count_eq sh h
  have known : ∀ k', k' < n → ∃ fr stamp th, s.machine.thread? ⟨0, k'⟩ = some th ∧
      th.frames = [fr] ∧ fr.func = 0 ∧ fr.pc = 7 ∧ fr.phase = 1 ∧
      th.arrivals = [arrival stamp] ∧
      fr.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k')) ∧
      s.machine.global.load (word buf (2 * k')) 4 = .ok (gives k') := by
    intro k' hk'
    obtain ⟨fr, stamp, ⟨th, hth, hfr⟩, h1, h3, ⟨th', hth', ha⟩, h2, hQ, hmem⟩ := hall k' hk'
    rw [hth] at hth'
    cases hth'
    exact ⟨fr, stamp, th, hth, hfr, h1, h2, h3, ha, hQ, hmem⟩
  have hfind : ∀ stamp, [arrival stamp].find? (·.barrier == 0) = some (arrival stamp) :=
    fun _ => rfl
  have hfindw : ∀ stamp, [arrival stamp].find? (·.waits) = some (arrival stamp) := fun _ => rfl
  obtain ⟨fr0, stamp0, th0, hth0, hfr0, hf0, hpc0, hph0, ha0, _, _⟩ := known k hk
  have hin0 : Step.InCall s ⟨0, k⟩ fr0 [] := ⟨th0, hth0, hfr0⟩
  have hpark := parked_of hin0 hf0 hpc0 hph0
  have hrun : ∀ k', k' < n → s.machine.running ⟨0, k'⟩ = true := fun k' hk' => by
    obtain ⟨fr, _, th, hth, hfr, _⟩ := known k' hk'
    exact Step.InCall.running ⟨th, hth, hfr⟩
  have hc : Step.completes? s.machine ⟨0, k⟩ = some (0, Step.arrivals s.machine 0 0) :=
    Step.completes?_of_all hth0 (by simp [Thread.done, hfr0]) (by rw [hn]; exact hk)
      (by rw [ha0]; exact hfind _) (by rw [ha0]; exact hfindw _)
      (fun k' hk' _ => by
        obtain ⟨_, stamp, th, hth, _, _, _, _, ha, _, _⟩ := known k' (hn ▸ hk')
        exact ⟨th, arrival stamp, hth, by rw [ha]; exact hfind _, rfl⟩)
      (fun y hy => by
        obtain ⟨hlt, th, hth, hfd⟩ := Step.mem_arrivals.mp hy
        obtain ⟨_, stamp, th', hth', _, _, _, _, ha, _, _⟩ := known y.1 (hn ▸ hlt)
        rw [hth] at hth'
        cases hth'
        rw [ha, hfind] at hfd
        rw [← Option.some.inj hfd]
        rfl)
  have hmiss : ((Step.arrivals s.machine 0 0).any (·.2.aligned) &&
      Step.missing s.machine 0 (Step.arrivals s.machine 0 0)) = false := by
    have : Step.missing s.machine 0 (Step.arrivals s.machine 0 0) = false := by
      unfold Step.missing
      rw [List.any_eq_false]
      intro k' hk'
      rw [hrun k' (hn ▸ List.mem_range.mp hk')]
      simp
    rw [this, Bool.and_false]
  obtain ⟨hl, hg, _, hpar, _, hoth, hrel⟩ :=
    Step.release_spec s.machine 0 0 (Step.nodup_arrivals s.machine 0 0)
  generalize hs' : ({ s with machine := Step.release s.machine 0 0 (Step.arrivals s.machine 0 0) }
    : Exec) = s' at *
  have hl' : s'.machine.launch = s.machine.launch := by rw [← hs']; exact hl
  have hg' : s'.machine.global = s.machine.global := by rw [← hs']; exact hg
  have hpar' : s'.machine.param = s.machine.param := by rw [← hs']; exact hpar
  have hbring : ∀ y ∈ Step.arrivals s.machine 0 0, y.2.brings = none := by
    intro y hy
    obtain ⟨hlt, th, hth, hfd⟩ := Step.mem_arrivals.mp hy
    obtain ⟨_, stamp, th', hth', _, _, _, _, ha, _, _⟩ := known y.1 (hn ▸ hlt)
    rw [hth] at hth'
    cases hth'
    rw [ha, hfind] at hfd
    rw [← Option.some.inj hfd]
    rfl
  refine ⟨s', (Step.takes_release hpark hc hmiss hbring _).mpr (by rw [hs']), ?_⟩
  have after : ∀ k', k' < n → ∃ fr', Step.InCall s' ⟨0, k'⟩ fr' [] ∧ fr'.func = 0 ∧
      fr'.phase = 0 ∧ fr'.pc = 8 ∧
      fr'.readReg rQ = some (buf + BitVec.ofNat 64 (8 * k')) := by
    intro k' hk'
    obtain ⟨fr, stamp, th, hth, hfr, hf, hpc, _, ha, hQ, _⟩ := known k' hk'
    have hmem : (k', arrival stamp) ∈ Step.arrivals s.machine 0 0 :=
      Step.mem_arrivals.mpr ⟨by rw [hn]; exact hk', th, hth, by rw [ha]; exact hfind _⟩
    have hthr := hrel (k', arrival stamp) hmem
    rw [hth] at hthr
    obtain ⟨hfr', _, _⟩ := Step.released_of (a := 0) hfr (by rw [ha]; exact hfind stamp) rfl
    refine ⟨fr.advance, ⟨_, ?_, hfr'⟩, hf, rfl, by simp [hpc], hQ⟩
    rw [← hs']
    exact hthr
  have hPB : PhaseB buf n x s' :=
    ⟨fun k' hk' => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hmem⟩ := known k' hk'
      rw [hg']
      exact hmem,
    fun k' hk' => by
      obtain ⟨fr', hin', hf', hph', hpc', hQ'⟩ := after k' hk'
      exact .inl ⟨fr', hin', hf', hph', .take hpc' hQ'⟩⟩
  refine ⟨?_, hPB⟩
  exact
    { launch := hl'.trans h.launch
      outside := fun id hid => by
        have e : s'.machine.thread? id = s.machine.thread? id := by
          rw [← hs']
          refine hoth id fun hmem => ?_
          obtain ⟨y, hy, e⟩ := List.mem_map.mp hmem
          have hlt := (Step.mem_arrivals.mp hy).1
          rw [← e] at hid
          exact hid ⟨rfl, hn ▸ hlt⟩
        exact (Machine.running_congr e).trans (h.outside id hid)
      apart := by
        intro r hr v hv
        rw [hg'] at hr
        rw [hl'] at hv
        exact h.apart r hr v hv
      params := h.params.congr hl' hpar'
      storable := fun i hi v => by rw [hg']; exact h.storable i hi v
      last := by rw [hg']; exact h.last
      phase := .inr hPB }


/-! ## Every schedule -/

/-- A thread that runs is one of the threads of the block. -/
theorem tid_of_running (h : Inv l n buf x p0 s) {j : ThreadId}
    (hr : s.machine.running j = true) : ∃ k, k < n ∧ j = ⟨0, k⟩ := by
  refine Classical.byContradiction fun hc => ?_
  have := h.outside j fun hj => hc ⟨j.thread, hj.2, by
    obtain ⟨c, t⟩ := j
    obtain ⟨h0, _⟩ := hj
    simp only at h0
    rw [h0]⟩
  rw [hr] at this
  cases this

/-- **Every step of a running thread keeps the invariant**, and does not fail. A thread
that waits at the barrier has a step only when every thread waits there. -/
theorem inv_step (sh : Shape l n buf) {j : ThreadId} {out : Except Failure Exec}
    (h : Inv l n buf x p0 s) (hr : s.machine.running j = true)
    (ht : Step.Takes semantics linked j s out) : ∃ s', out = .ok s' ∧ Inv l n buf x p0 s' := by
  obtain ⟨k, hk, rfl⟩ := tid_of_running h hr
  rcases h.phase with hA | hB
  · obtain ⟨fr, hin, hf, hp⟩ := hA k hk
    by_cases hph : fr.phase = 0
    · obtain ⟨s', fr', w, htk, hm, hw, hin', hf', hp', _⟩ := rawA sh h hA hk hin hf hp hph
      exact ⟨s', Step.takes_unique ht htk, (h.nextA hA hk hm hw ⟨fr', hin', hf', hp'⟩).1⟩
    · have hwait : Waits buf s k := hp.waits hin hf hph
      by_cases hall : ∀ k', k' < n → Waits buf s k'
      · obtain ⟨s', htk, hi, _⟩ := release_step sh h hall hk
        exact ⟨s', Step.takes_unique ht htk, hi⟩
      · exfalso
        obtain ⟨k', hk'⟩ := Classical.not_forall.mp hall
        have hlt : k' < n := Classical.byContradiction fun hc => hk' fun h' => absurd h' hc
        rcases (hA k' hlt).waits_or_fresh with hw' | hfresh
        · exact hk' fun _ => hw'
        · exact no_step_while_fresh sh h hA hwait hlt hfresh out ht
  · rcases hB.2 k hk with ⟨fr, hin, hf, hph, hp⟩ | ⟨hrun, _⟩
    · obtain ⟨s', w, htk, hm, hw, ha⟩ := rawB sh h hB hk hin hf hph hp
      refine ⟨s', Step.takes_unique ht htk, (h.nextB hB hk hm hw ?_).1⟩
      rcases ha with ⟨fr', hin', hf', hph', hp', _⟩ | hdone
      · exact .inl ⟨fr', hin', hf', hph', hp'⟩
      · exact .inr hdone
    · rw [hr] at hrun
      cases hrun

/-- **Every behaviour keeps the invariant**, and does not fail: whatever the schedule. -/
theorem inv_run (sh : Shape l n buf) : ∀ (ids : Run.Schedule) {s : Exec}
    {out : Except Failure Exec}, Inv l n buf x p0 s →
    Run.Behaves semantics linked ids s out → ∃ s', out = .ok s' ∧ Inv l n buf x p0 s'
  | [], s, _, h, hb => ⟨s, Run.behaves_nil.mp hb, h⟩
  | j :: ids, _, _, h, hb => by
    obtain ⟨hr, ⟨s1, ht, hb1⟩ | ⟨f, ht, _, _⟩⟩ := Run.behaves_cons.mp hb
    · obtain ⟨s', e, hi⟩ := inv_step sh h hr ht
      cases e
      exact inv_run sh ids hi hb1
    · obtain ⟨s', e, _⟩ := inv_step sh h hr ht
      cases e

/-! ## Every schedule can be continued to the end -/

/-- **A thread on its way to the barrier can go on alone until it waits there**, wherever
it is; the threads that wait still wait. -/
theorem toWait (sh : Shape l n buf) (hk : k < n) (m : Nat) : ∀ {s : Exec} {fr : Frame},
    Inv l n buf x p0 s → PhaseA buf n s → Step.InCall s ⟨0, k⟩ fr [] → fr.func = 0 →
    Pre buf s k fr → 7 - fr.pc ≤ m →
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧ Inv l n buf x p0 s' ∧
      PhaseA buf n s' ∧ Waits buf s' k ∧ ∀ k', k' ≠ k → Waits buf s k' → Waits buf s' k' := by
  induction m with
  | zero =>
    intro s fr h hA hin hf hp hm
    by_cases hph : fr.phase = 0
    · obtain ⟨s1, fr1, w, htk, hmv, hw, hin1, hf1, hp1, hprog⟩ := rawA sh h hA hk hin hf hp hph
      obtain ⟨h1, hA1⟩ := h.nextA hA hk hmv hw ⟨fr1, hin1, hf1, hp1⟩
      rcases hprog with ⟨hpc1, _⟩ | ⟨_, hph1⟩
      · exfalso
        have := hp1.pc_le
        omega
      · refine ⟨[⟨0, k⟩], s1, Run.Behaves.take hin.running htk (Run.behaves_nil.mpr rfl), h1,
          hA1, hp1.waits hin1 hf1 (by rw [hph1]; decide), fun k' hne hx => ?_⟩
        refine hx.moved hmv hne fun hc => ?_
        rcases hw with h0 | h0 <;> rw [h0] at hc
        · cases hc
        · exact hne (by have := Option.some.inj hc; omega)
    · exact ⟨[], s, Run.behaves_nil.mpr rfl, h, hA, hp.waits hin hf hph, fun _ _ hx => hx⟩
  | succ m ih =>
    intro s fr h hA hin hf hp hm
    by_cases hph : fr.phase = 0
    · obtain ⟨s1, fr1, w, htk, hmv, hw, hin1, hf1, hp1, hprog⟩ := rawA sh h hA hk hin hf hp hph
      obtain ⟨h1, hA1⟩ := h.nextA hA hk hmv hw ⟨fr1, hin1, hf1, hp1⟩
      have keep : ∀ k', k' ≠ k → Waits buf s k' → Waits buf s1 k' := fun k' hne hx => by
        refine hx.moved hmv hne fun hc => ?_
        rcases hw with h0 | h0 <;> rw [h0] at hc
        · cases hc
        · exact hne (by have := Option.some.inj hc; omega)
      rcases hprog with ⟨hpc1, _⟩ | ⟨_, hph1⟩
      · obtain ⟨ids, s', hb, h', hA', hw', hkeep⟩ := ih h1 hA1 hin1 hf1 hp1 (by omega)
        exact ⟨⟨0, k⟩ :: ids, s', Run.Behaves.take hin.running htk hb, h', hA', hw',
          fun k' hne hx => hkeep k' hne (keep k' hne hx)⟩
      · exact ⟨[⟨0, k⟩], s1, Run.Behaves.take hin.running htk (Run.behaves_nil.mpr rfl), h1,
          hA1, hp1.waits hin1 hf1 (by rw [hph1]; decide), keep⟩
    · exact ⟨[], s, Run.behaves_nil.mpr rfl, h, hA, hp.waits hin hf hph, fun _ _ hx => hx⟩

/-- The threads of a list go on, one after the other, until each waits at the barrier. -/
theorem gather (sh : Shape l n buf) : ∀ (ts : List Nat) {s : Exec}, (∀ k ∈ ts, k < n) →
    Inv l n buf x p0 s → PhaseA buf n s →
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧ Inv l n buf x p0 s' ∧
      PhaseA buf n s' ∧ (∀ k ∈ ts, Waits buf s' k) ∧ ∀ k', Waits buf s k' → Waits buf s' k'
  | [], s, _, h, hA => ⟨[], s, Run.behaves_nil.mpr rfl, h, hA, (fun _ hk => nomatch hk),
      fun _ hx => hx⟩
  | k :: ts, s, hts, h, hA => by
    have hk := hts k List.mem_cons_self
    obtain ⟨fr, hin, hf, hp⟩ := hA k hk
    obtain ⟨ids1, s1, hb1, h1, hA1, hw1, keep1⟩ := toWait sh hk 7 h hA hin hf hp (by omega)
    obtain ⟨ids2, s2, hb2, h2, hA2, hw2, keep2⟩ :=
      gather sh ts (fun j hj => hts j (List.mem_cons_of_mem _ hj)) h1 hA1
    refine ⟨ids1 ++ ids2, s2, hb1.append hb2, h2, hA2, fun j hj => ?_, fun k' hx => ?_⟩
    · rcases List.mem_cons.mp hj with e | hj
      · rw [e]; exact keep2 _ hw1
      · exact hw2 j hj
    · by_cases e : k' = k
      · rw [e]; exact keep2 k hw1
      · exact keep2 k' (keep1 k' e hx)

/-- **A thread past the barrier can go on alone until it has exited**; the other threads
are as they were. -/
theorem toExit (sh : Shape l n buf) (hk : k < n) (m : Nat) : ∀ {s : Exec} {fr : Frame},
    Inv l n buf x p0 s → PhaseB buf n x s → Step.InCall s ⟨0, k⟩ fr [] → fr.func = 0 →
    fr.phase = 0 → Post buf n x s k fr → 10 - fr.pc ≤ m →
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧ Inv l n buf x p0 s' ∧
      PhaseB buf n x s' ∧ s'.machine.running ⟨0, k⟩ = false ∧
      ∀ id : ThreadId, id ≠ ⟨0, k⟩ → s'.machine.thread? id = s.machine.thread? id := by
  induction m with
  | zero =>
    intro s fr h hB hin hf hph hp hm
    obtain ⟨s1, w, htk, hmv, hw, ha⟩ := rawB sh h hB hk hin hf hph hp
    rcases ha with ⟨fr1, hin1, hf1, hph1, hp1, hpc1⟩ | hdone
    · exfalso
      have := hp1.pc_le
      omega
    · obtain ⟨h1, hB1⟩ := h.nextB hB hk hmv hw (.inr hdone)
      exact ⟨[⟨0, k⟩], s1, Run.Behaves.take hin.running htk (Run.behaves_nil.mpr rfl), h1, hB1,
        hdone.1, hmv.others⟩
  | succ m ih =>
    intro s fr h hB hin hf hph hp hm
    obtain ⟨s1, w, htk, hmv, hw, ha⟩ := rawB sh h hB hk hin hf hph hp
    rcases ha with ⟨fr1, hin1, hf1, hph1, hp1, hpc1⟩ | hdone
    · obtain ⟨h1, hB1⟩ := h.nextB hB hk hmv hw (.inl ⟨fr1, hin1, hf1, hph1, hp1⟩)
      obtain ⟨ids, s', hb, h', hB', hgone, hoth⟩ := ih h1 hB1 hin1 hf1 hph1 hp1 (by omega)
      exact ⟨⟨0, k⟩ :: ids, s', Run.Behaves.take hin.running htk hb, h', hB', hgone,
        fun id hne => (hoth id hne).trans (hmv.others id hne)⟩
    · obtain ⟨h1, hB1⟩ := h.nextB hB hk hmv hw (.inr hdone)
      exact ⟨[⟨0, k⟩], s1, Run.Behaves.take hin.running htk (Run.behaves_nil.mpr rfl), h1, hB1,
        hdone.1, hmv.others⟩

/-- The threads of a list go on, one after the other, until each has exited. -/
theorem drain (sh : Shape l n buf) : ∀ (ts : List Nat) {s : Exec}, (∀ k ∈ ts, k < n) →
    Inv l n buf x p0 s → PhaseB buf n x s →
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧ Inv l n buf x p0 s' ∧
      PhaseB buf n x s' ∧ (∀ k ∈ ts, s'.machine.running ⟨0, k⟩ = false) ∧
      ∀ id : ThreadId, s.machine.running id = false → s'.machine.running id = false
  | [], s, _, h, hB => ⟨[], s, Run.behaves_nil.mpr rfl, h, hB, (fun _ hk => nomatch hk),
      fun _ hx => hx⟩
  | k :: ts, s, hts, h, hB => by
    have hk := hts k List.mem_cons_self
    have first : ∃ ids1 s1, Run.Behaves semantics linked ids1 s (.ok s1) ∧
        Inv l n buf x p0 s1 ∧ PhaseB buf n x s1 ∧ s1.machine.running ⟨0, k⟩ = false ∧
        ∀ id : ThreadId, s.machine.running id = false → s1.machine.running id = false := by
      rcases hB.2 k hk with ⟨fr, hin, hf, hph, hp⟩ | ⟨hrun, _⟩
      · obtain ⟨ids1, s1, hb1, h1, hB1, hgone, hoth⟩ :=
          toExit sh hk 10 h hB hin hf hph hp (by omega)
        refine ⟨ids1, s1, hb1, h1, hB1, hgone, fun id hx => ?_⟩
        by_cases e : id = ⟨0, k⟩
        · rw [e]; exact hgone
        · exact (Machine.running_congr (hoth id e)).trans hx
      · exact ⟨[], s, Run.behaves_nil.mpr rfl, h, hB, hrun, fun _ hx => hx⟩
    obtain ⟨ids1, s1, hb1, h1, hB1, hgone1, keep1⟩ := first
    obtain ⟨ids2, s2, hb2, h2, hB2, hgone2, keep2⟩ :=
      drain sh ts (fun j hj => hts j (List.mem_cons_of_mem _ hj)) h1 hB1
    refine ⟨ids1 ++ ids2, s2, hb1.append hb2, h2, hB2, fun j hj => ?_,
      fun id hx => keep2 id (keep1 id hx)⟩
    rcases List.mem_cons.mp hj with e | hj
    · rw [e]; exact keep2 _ hgone1
    · exact hgone2 j hj

/-- **From every state a schedule can reach, the launch can end.** -/
theorem can_end (sh : Shape l n buf) (h : Inv l n buf x p0 s) :
    ∃ ids s', Run.Behaves semantics linked ids s (.ok s') ∧ s'.machine.done = true := by
  have toB : ∃ ids s1, Run.Behaves semantics linked ids s (.ok s1) ∧ Inv l n buf x p0 s1 ∧
      PhaseB buf n x s1 := by
    rcases h.phase with hA | hB
    · obtain ⟨ids, s1, hb, h1, hA1, hw, _⟩ :=
        gather sh (List.range n) (fun k hk => List.mem_range.mp hk) h hA
      have hall : ∀ k', k' < n → Waits buf s1 k' := fun k' hk' => hw k' (List.mem_range.mpr hk')
      by_cases hn : n = 0
      · exact ⟨ids, s1, hb, h1, fun k hk => by omega, fun k hk => by omega⟩
      · obtain ⟨s2, htk, h2, hB2⟩ := release_step sh h1 hall (k := 0) (by omega)
        obtain ⟨fr, _, hin, _⟩ := hall 0 (by omega)
        exact ⟨ids ++ [⟨0, 0⟩], s2,
          hb.append (Run.Behaves.take hin.running htk (Run.behaves_nil.mpr rfl)), h2, hB2⟩
    · exact ⟨[], s, Run.behaves_nil.mpr rfl, h, hB⟩
  obtain ⟨ids1, s1, hb1, h1, hB1⟩ := toB
  obtain ⟨ids2, s2, hb2, h2, _, hgone, _⟩ :=
    drain sh (List.range n) (fun k hk => List.mem_range.mp hk) h1 hB1
  refine ⟨ids1 ++ ids2, s2, hb1.append hb2, Machine.done_of_not_running fun id => ?_⟩
  by_cases hid : id.cta = 0 ∧ id.thread < n
  · obtain ⟨c, t⟩ := id
    obtain ⟨h0, hlt⟩ := hid
    simp only at h0 hlt
    rw [h0]
    exact hgone t (List.mem_range.mpr hlt)
  · exact h2.outside id hid

/-! ## The theorem -/

/-- **Every thread reads what its neighbour wrote before the barrier.** For a launch of the
kernel of one CTA that is a row of `n` threads, whose argument `buf` is the address of a
buffer of global memory in which every word of the `n` records can be written (a store
there succeeds) and the word behind them holds `x`:

* no behaviour fails, whatever the schedule;
* whenever all threads have exited, the first word of the record of thread `t` holds
  `8 * t`, and its second word holds `8 * (t + 1)`, or `x` for the last thread;
* every behaviour can be continued to one after which all threads have exited. -/
theorem exchanges {l : Launch} {st : Start} {M : Machine} (oracle : List Nat) {n : Nat}
    {buf : BitVec 64} {x : BitVec 32} (hinit : Machine.init linked l st = some M)
    (hargs : st.args = [arg 8 buf]) (hgrid : l.grid = ⟨1, 1, 1⟩) (hblock : l.block = ⟨n, 1, 1⟩)
    (hn : n ≤ 2 ^ 32) (hfit : buf.toNat + 8 * (n + 1) ≤ 2 ^ 64)
    (hstore : ∀ i, i < 2 * n → ∃ v g', st.global.store (word buf i) 4 v = .ok g')
    (hlast : st.global.load (word buf (2 * n)) 4 = .ok x) :
    ∀ ids out, Run.Behaves semantics linked ids ⟨M, oracle⟩ out → ∃ s', out = .ok s' ∧
      (s'.machine.done = true → ∀ t, t < n →
        s'.machine.global.load (word buf (2 * t)) 4 = .ok (gives t) ∧
        s'.machine.global.load (word buf (2 * t + 1)) 4 = .ok (gets n x t)) ∧
      ∃ ids' s'', Run.Behaves semantics linked ids' s' (.ok s'') ∧ s''.machine.done = true := by
  have sh : Shape l n buf := ⟨hblock, hn, hfit⟩
  obtain ⟨p0, P, hthreads⟩ := start hinit hargs oracle
  have hglob : M.global = st.global := (Machine.global_init hinit).1
  have hhas : ∀ id : ThreadId, l.has id = true ↔ id.cta = 0 ∧ id.thread < n := fun id => by
    simp [Launch.has, hgrid, hblock, Dim3.count]
  have h0 : Inv l n buf x p0 ⟨M, oracle⟩ :=
    { launch := Machine.launch_init hinit
      outside := fun id hid => by
        have hs := Machine.isSome_thread?_init hinit id
        have hno : l.has id = false := by
          cases hh : l.has id with
          | false => rfl
          | true => exact absurd ((hhas id).mp hh) hid
        rw [hno] at hs
        show Machine.running M id = false
        unfold Machine.running
        cases ht : M.thread? id with
        | none => rfl
        | some t => rw [ht] at hs; cases hs
      apart := Step.globalApart_init hinit oracle
      params := P
      storable := fun i hi v => by
        show ∃ g', M.global.store (word buf i) 4 v = .ok g'
        rw [hglob]
        obtain ⟨v0, g', hg'⟩ := hstore i hi
        exact Mem.store_any hg' v
      last := by
        show M.global.load (word buf (2 * n)) 4 = _
        rw [hglob]
        exact hlast
      phase := .inl fun k hk => by
        obtain ⟨fr, hin, hf, hpc, hph, hno, harr⟩ := hthreads ⟨0, k⟩ ((hhas _).mpr ⟨rfl, hk⟩)
        exact ⟨fr, hin, hf, .load hph harr hpc hno⟩ }
  intro ids out hb
  obtain ⟨s', e, hi⟩ := inv_run sh ids h0 hb
  refine ⟨s', e, fun hd t ht => ?_, can_end sh hi⟩
  rcases hi.phase with hA | hB
  · have := (hA t ht).running
    rw [Machine.running_eq_false_of_done hd] at this
    cases this
  · refine ⟨hB.1 t ht, ?_⟩
    rcases hB.2 t ht with ⟨fr, hin, _⟩ | ⟨_, hmem⟩
    · have := hin.running
      rw [Machine.running_eq_false_of_done hd] at this
      cases this
    · exact hmem

end PTX.Kernels.Exchange
