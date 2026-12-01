module

public import PTXLean.Instructions.Set

/-!
# The laws of the instructions, as steps of a thread in a call

The law of an instruction is about its program (`Mov.behaves_exec` and the others). A
proof about a kernel goes from one step to the next, and what it carries along is the
frame of the thread (`Step.InCall`, `Core/Logic/After.lean`). Here each law is put in
that form, for the instruction set of this library (`Instructions.semantics`):

> if the thread is in a call with frame `fr`, at a statement of this form whose guard lets
> it run, and the operands read as these values, then the step is a behaviour; afterwards
> the thread is in the same call, with this frame; and the memories, the launch record,
> the answers of the oracle and the other threads are as they were (`Step.Kept`).

`Step.Kept` is that list and no more: a step also marks the CTA of its thread as started,
which is not in it.

The frame afterwards is written out: the old one with the destination written and the
position one further, or with the position the branch names. What its registers hold then
follows from the laws on frames (`Frame.readReg_writeReg_same`,
`Frame.readReg_writeReg_of_ne`, `Frame.readReg_advance`).

Here so far: `mov`, integer `add`, `setp` with one destination and no third source, `bra`,
`ret` in a kernel, `ld` (and `ld` of a kernel parameter by its name, `Ld.step_param`), `fma`
with a result that is not a NaN, each with a scalar register as destination, and `st` to global memory, whose step changes global memory and
keeps the rest. A statement that its guard skips is `Step.InCall.step_skip`, for every
instruction.

The last laws are of another kind: `Shfl.step_group_asked` is the step of the threads a
`shfl.sync` names, taken together. It is given what is known of each of them, lane by
lane, and gives the frame of each afterwards. A member whose source lane is not among
them takes an answer of the oracle; `Shfl.step_group` is the case in which none does.

Not here yet: the other floating-point instructions and a NaN result, stores to the other
state spaces, vector loads and stores, calls, and destinations that are components of a
vector register; for `shfl.sync`, a second destination.
-/

@[expose] public section

namespace PTX

namespace Instructions

variable {m : LModule Instructions.Form} {id : ThreadId} {d : Decls} {s : Exec} {fr : Frame}
  {rest : List Frame} {st : LStmt Instructions.Form}

/-- **A step of `mov`** from a source that holds no exact value: the destination register
has the value of the source. -/
theorem Mov.step (f : Mov.Form) {r : RegRef} {x : BitVec f.t.width}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.mov f)
    (hdst : f.dst = .reg r none)
    (hr : Interp.Reads d id f.t f.src s x .legacy) (he : Interp.Holds d id f.src s none)
    (hw : Interp.Writes d id f.t f.dst s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ x)).advance) rest ∧ Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hb := Mov.behaves_exec (s := Step.enter id s) f hr.enter he.enter hw.enter
  rw [hdst] at hb
  exact hb

/-- **A step of integer `add`**: the destination register has the sum. -/
theorem Add.step (f : Add.Form) {r : RegRef} {x y : BitVec f.t.width}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.add f)
    (hdst : f.dst = .reg r none)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id f.t f.dst s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (Add.value f x y))).advance) rest ∧
      Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hbe := Add.behaves_exec (s := Step.enter id s) f ha.enter hb.enter hw.enter
  rw [hdst] at hbe
  exact hbe

/-- **A step of `setp`** with one destination and no third source: the predicate register
says whether the comparison holds. -/
theorem Setp.step (f : Setp.Form) {r : RegRef} {x y : BitVec f.t.width}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.setp f)
    (hp : f.p = .reg r none) (hq : f.q = none) (hcomb : f.comb = none)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hw : Interp.Writes d id .pred f.p s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (DataType.pred.widen _
        (BitVec.ofBool (Setp.holds f.cmp f.ftz f.t x y)))).advance) rest ∧
      Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hbe := Setp.behaves_exec (s := Step.enter id s) f ha.enter hb.enter (c := false)
    (by simp [Setp.CombReads, hcomb]) hw.enter (fun dq e => by rw [hq] at e; cases e)
  have e : Setp.after id f x y false (Step.enter id s) =
      Interp.setDest id .pred (.reg r none) (BitVec.ofBool (Setp.holds f.cmp f.ftz f.t x y))
        (Step.enter id s) := by
    simp [Setp.after, hq, Setp.results, hcomb, hp]
  rw [e] at hbe
  exact hbe

/-- **A step of `bra`** whose guard lets it run: the thread is at the position the branch
names. -/
theorem Bra.step (f : Bra.Form) {fn : LFunction Instructions.Form}
    {body : List (LStmt Instructions.Form)}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.bra f)
    (hfn : m.funcs[fr.func]? = some fn) (hbody : fn.body = some body)
    (hpc : f.pc < body.length) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧ Step.InCall s' id (fr.jump f.pc) rest ∧
      Step.Kept id s s' := by
  refine h.step_jump hat ?_ hfn hbody hpc
  rw [Step.behaves_program_iff hg.enter, hform]
  exact Bra.behaves_exec f _

/-- **A step of `ret` in a kernel**: the thread ends. -/
theorem Ret.step (f : Ret.Form) (h : Step.InCall s id fr []) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.ret f) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧ s'.machine.running id = false ∧
      Step.Kept id s s' := by
  refine h.step_ret hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact Ret.behaves_exec f _

/-- **A step of `ld`** into a scalar register: the register has the value loaded. Where
the address is and what is loaded from it are for the caller to say
(`Addr.evalsTo_reg`, `Addr.evalsTo_var`; `Step.InCall.loads_global`,
`Step.InCall.loads_param`). -/
theorem Ld.step (f : Ld.Form) {r : RegRef} {acc : Access} {a : Nat} {v : BitVec f.t.width}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.ld f)
    (hdst : f.dst = .reg r none)
    (he : Addr.EvalsTo d id f.space f.entry f.addr s acc a)
    (hl : Interp.Loads d id acc f.t a s v) (hw : Interp.Writes d id f.t f.dst s .wide) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ v)).advance) rest ∧ Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hb := Ld.behaves_exec (s := Step.enter id s) f he.enter hl.enter hw.enter
  rw [hdst] at hb
  exact hb

/-- **A step of `ld` of a kernel parameter by its name**: the register has the argument.
The variable is a `.param` variable of the kernel without a region in the frame; the
launch placed it; and parameter memory has a region at that place with the bytes of the
argument (`Start.paramRegions_get` and `Launch.paramsOk_get` give these at the start, and
steps that keep parameter memory keep them). -/
theorem Ld.step_param (f : Ld.Form) {r : RegRef} {v : VarRef} {place : Placement}
    {bytes : Array (BitVec 8)} (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.ld f)
    (hdst : f.dst = .reg r none) (haddr : f.addr = .var v 0)
    (hv : d.hasVar v = true) (hsp : v.space = .param) (hsc : v.scope = .function)
    (hfunc : fr.func = s.machine.launch.entry) (hfr : fr.addr? v.idx = none)
    (hpl : s.machine.launch.params[v.idx]? = some (some place))
    (hmem : ({ base := place.offset, bytes, writable := false } : Region) ∈
      s.machine.param.regions)
    (hwf : s.machine.param.WellFormed) (hpos : ∀ y ∈ s.machine.param.regions, 0 < y.size)
    (hsize : bytes.size = f.t.width / 8) (hal : place.offset % (f.t.width / 8) = 0)
    (hlt : place.offset < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hlt64 : place.offset < 2 ^ 64) (hw : Interp.Writes d id f.t f.dst s .wide) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _
        ((Mem.ofBytes (f.t.width / 8) bytes.toList).setWidth f.t.width))).advance) rest ∧
      Step.Kept id s s' := by
  have hadr := h.addr?_param hsp hsc hfunc hfr hpl
  obtain ⟨th, hth, _⟩ := h.thread
  have he := Addr.evalsTo_var (d := d) (space := f.space) (entry := f.entry) (off := 0) hv hth
    hadr (by simp)
  have e1 : (if v.space == .param then some v else none) = some v := by simp [hsp]
  have e2 : (place.offset + (0 : BitVec 64).toNat) % 2 ^ 64 = place.offset := by
    simpa using Nat.mod_eq_of_lt hlt64
  rw [e1, e2, ← haddr] at he
  exact Ld.step f h hat hg hform hdst he
    (h.loads_param hadr hmem hwf hpos hsize hal hlt) hw

/-- **A step of `st` to global memory**: global memory is the memory with the value
stored, and the rest of what `Step.Kept` lists is as it was. -/
theorem St.step_global (f : St.Form) {a : Nat} {v : BitVec f.t.width} {g' : Mem}
    (h : Step.InCall s id fr rest) (hapart : Step.GlobalApart s) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.st f)
    (hr : Interp.Reads d id f.t f.src s v .wide)
    (he : Addr.EvalsTo d id f.space false f.addr s { space := some .global } a)
    (hn : 0 < f.t.width / 8)
    (hst : s.machine.global.store a (f.t.width / 8) (v.setWidth _) = .ok g') :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧ Step.InCall s' id fr.advance rest ∧
      s'.machine.global = g' ∧
      Step.Kept id { s with machine := { s.machine with global := g' } } s' := by
  refine h.step_store_global hapart hat hn hst ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact St.behaves_exec (s := Step.enter id s) f hr.enter he.enter
    ((h.enter (id' := id)).stores_global
      (hapart.kept (Step.kept_enter (id := id) (id' := id) s)) hn hst)

/-- **A step of `fma`** whose result is not a NaN: the destination register has the
encoding of the value. That the value has one is a hypothesis here; with the reals it is
a theorem (`PTXLean/Reals/Fma.lean`). -/
theorem Fma.step (f : Fma.Form) {fmt : FloatFormat} {r : RegRef} {x y z : BitVec f.t.width}
    {n : Nat} (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.fma f)
    (hdst : f.dst = .reg r none) (hf : formatOf f.t = some fmt)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Interp.Reads d id f.t f.c s z) (hw : Interp.Writes d id f.t f.dst s)
    (hv : Fma.value f x y z ≠ .nan) (hn : fmt.encode? (Fma.value f x y z) = some n) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (BitVec.ofNat _ n))).advance) rest ∧
      Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hbe := Fma.behaves_exec (s := Step.enter id s) f hf ha.enter hb.enter hc.enter hw.enter
    hv hn
  rw [hdst] at hbe
  exact hbe

/-! ## `shfl.sync`: a step of the group

The threads its mask names take the step together (`Step.group`,
`Core/Logic/Group.lean`). What is known of each of them is the same as for a thread
alone, its frame, and it is given lane by lane; what comes out is the frame of each
afterwards, and that the memories, the launch record, the answers of the oracle and the
other threads are as they were (`Step.KeptAll`). -/

/-- What `shfl.sync` offers, as numbers. -/
def Shfl.data (a b c : BitVec DataType.b32.width) : List Nat := [a.toNat, b.toNat, c.toNat]

/-- **Thread `j` is at a `shfl.sync`** of the mode `mode` whose mask reads as `mk`, in a
call with frame `fr`, at the statement `st` under the declarations `d`: its guard holds,
its sources read as `a`, `b` and `c`, and it writes the register `r` and no predicate.
Everything but where the thread stands (`at_`) is about the frame alone. -/
structure Shfl.Member (m : LModule Instructions.Form) (s : Exec) (mode : Shfl.Mode)
    (mk : BitVec DataType.u32.width) (j : ThreadId) (fr : Frame)
    (st : LStmt Instructions.Form) (d : Decls) (f : Shfl.Form) (r : RegRef)
    (a b c : BitVec DataType.b32.width) : Prop where
  at_      : Step.At m j s st d
  form     : st.form = Instructions.Form.shfl f
  guard    : Step.Guard d fr st.guard
  mode     : f.mode = mode
  noPred   : f.p = none
  dst      : f.dst = .reg r none
  len      : r.type.len = 1
  fits     : Fit.exact.accepts .b32 r.type.base = true
  declared : d.hasReg r = true
  mask     : Step.Operand d fr .u32 f.mask mk
  a        : Step.Operand d fr .b32 f.a a
  b        : Step.Operand d fr .b32 f.b b
  c        : Step.Operand d fr .b32 f.c c

/-- It is so in every state in which the thread is as it was. -/
theorem Shfl.Member.of_thread? {mode : Shfl.Mode} {mk : BitVec DataType.u32.width}
    {j : ThreadId} {st : LStmt Instructions.Form} {f : Shfl.Form} {r : RegRef}
    {a b c : BitVec DataType.b32.width} {s' : Exec}
    (h : Shfl.Member m s mode mk j fr st d f r a b c)
    (e : s'.machine.thread? j = s.machine.thread? j) :
    Shfl.Member m s' mode mk j fr st d f r a b c :=
  { h with at_ := h.at_.of_thread? e }

/-- The members do their parts one after the other: each writes what it takes to its
destination and goes on, and the others are as they were. A member marked by `miss` asks
the oracle for what it takes: the answers stand at the head of the oracle, in the order
of the members, and `o'` is left of it afterwards. -/
theorem Shfl.accepts_chain {mode : Shfl.Mode} {mk : BitVec DataType.u32.width}
    {table : Nat → Option (List Nat)}
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (st : ThreadId → LStmt Instructions.Form) (d : ThreadId → Decls) (f : ThreadId → Shfl.Form)
    (r : ThreadId → RegRef) (a b c v : ThreadId → BitVec DataType.b32.width)
    (miss : ThreadId → Bool) :
    ∀ (tl : List ThreadId) (cur : Exec) (o' : List Nat), tl.Nodup →
      (∀ j ∈ tl, Step.InCall cur j (fr j) (rest j)) →
      (∀ j ∈ tl, Shfl.Member m cur mode mk j (fr j) (st j) (d j) (f j) (r j) (a j) (b j) (c j)) →
      (∀ j ∈ tl, miss j = false →
        Shfl.taken (Launch.lane j.thread) (Shfl.data (a j) (b j) (c j)) table
          (Shfl.source (f j).mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1 = .pure (v j)) →
      (∀ j ∈ tl, miss j = true →
        Shfl.taken (Launch.lane j.thread) (Shfl.data (a j) (b j) (c j)) table
          (Shfl.source (f j).mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1 =
            Sem.choose (.bits 32)) →
      cur.oracle = ((tl.filter miss).map fun j => (v j).toNat) ++ o' →
      ∃ s', Step.Accepts m table
          (tl.map fun j => (j, Shfl.collective (f j), Shfl.data (a j) (b j) (c j))) cur s' ∧
        (∀ j ∈ tl, Step.InCall s' j
          (((fr j).writeReg (r j) (DataType.b32.widen _ (v j))).advance) (rest j)) ∧
        Step.KeptAll tl { cur with oracle := o' } s'
  | [], cur, o', _, _, _, _, _, ho => by
    have e : ({ cur with oracle := o' } : Exec) = cur := by
      have : cur.oracle = o' := ho
      rw [← this]
    exact ⟨cur, .nil cur, fun _ h => absurd h List.not_mem_nil, e ▸ Step.KeptAll.refl _ _⟩
  | j :: tl, cur, o', hnd, hin, hmem, hval, hask, ho => by
    rw [List.nodup_cons] at hnd
    have hM := hmem j List.mem_cons_self
    have hI := hin j List.mem_cons_self
    have hw : Interp.Writes (d j) j .b32 (f j).dst (Step.enter j cur) := by
      rw [hM.dst]; exact hI.enter.writes_reg hM.len hM.fits hM.declared
    have hne : ∀ k ∈ tl, j ≠ k := fun k hk e => hnd.1 (e ▸ hk)
    cases hmj : miss j with
    | false =>
      have hbe := Shfl.behaves_accept (s := Step.enter j cur) (f j) hM.noPred
        (hval j List.mem_cons_self hmj) hw
      have hprog : Interp.Behaves (d j) j
          (Step.program (Step.acting (Shfl.accept (f j) (Launch.lane j.thread)
            (Shfl.data (a j) (b j) (c j)) table)) (st j)) (Step.enter j cur)
          (.ok (.next, Interp.setDest j .b32 (.reg (r j) none) (v j) (Step.enter j cur))) := by
        rw [Step.behaves_program_iff (hM.guard.holds hI.enter)]
        rw [hM.dst] at hbe
        exact hbe
      obtain ⟨s1, hb1, hin1, hk1⟩ := hI.step_setDest hM.at_ hprog
      have ho1 : s1.oracle = ((tl.filter miss).map fun j => (v j).toNat) ++ o' := by
        rw [hk1.oracle, ho, List.filter_cons_of_neg (by simp [hmj])]
      obtain ⟨s', hacc, hin', hkept⟩ := Shfl.accepts_chain fr rest st d f r a b c v miss tl s1 o'
        hnd.2
        (fun k hk => (hin k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
        (fun k hk => (hmem k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
        (fun k hk => hval k (List.mem_cons_of_mem _ hk))
        (fun k hk => hask k (List.mem_cons_of_mem _ hk)) ho1
      refine ⟨s', .cons hb1 hacc, fun k hk => ?_,
        Step.KeptAll.cons_with (o := cur.oracle) hk1 hkept⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hin1.of_thread? (hkept.others _ hnd.1)
      · exact hin' k hk
    | true =>
      have ho0 : (Step.enter j cur).oracle =
          (v j).toNat :: (((tl.filter miss).map fun j => (v j).toNat) ++ o') := by
        show cur.oracle = _
        rw [ho, List.filter_cons_of_pos hmj]
        rfl
      have hq := Interp.ask_cons (c := .bits 32) ho0 (Shfl.ofNat?_toNat (v j))
      have hbe := Shfl.behaves_accept_asked (f j) hM.noPred (hask j List.mem_cons_self hmj) hq hw
      have hprog : Interp.Behaves (d j) j
          (Step.program (Step.acting (Shfl.accept (f j) (Launch.lane j.thread)
            (Shfl.data (a j) (b j) (c j)) table)) (st j)) (Step.enter j cur)
          (.ok (.next, Interp.setDest j .b32 (.reg (r j) none) (v j)
            { Step.enter j cur with
              oracle := ((tl.filter miss).map fun j => (v j).toNat) ++ o' })) := by
        rw [Step.behaves_program_iff (hM.guard.holds hI.enter)]
        rw [hM.dst] at hbe
        exact hbe
      obtain ⟨s1, hb1, hin1, hk1⟩ := hI.step_setDest_with hM.at_ _ hprog
      obtain ⟨s', hacc, hin', hkept⟩ := Shfl.accepts_chain fr rest st d f r a b c v miss tl s1 o'
        hnd.2
        (fun k hk => (hin k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
        (fun k hk => (hmem k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
        (fun k hk => hval k (List.mem_cons_of_mem _ hk))
        (fun k hk => hask k (List.mem_cons_of_mem _ hk)) hk1.oracle
      refine ⟨s', .cons hb1 hacc, fun k hk => ?_, Step.KeptAll.cons_with hk1 hkept⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hin1.of_thread? (hkept.others _ hnd.1)
      · exact hin' k hk

/-- **A step of `shfl.sync`.** The threads `ids` are the ones the mask names; each is in a
call, at a `shfl.sync` of the same mode and mask (`Shfl.Member`). Lane `i` brings `x i`.
The members marked by `miss` are those whose source lane is the lane of none of them: what
such a one takes the oracle says, and the answers `ans` of these members stand at the
head of the oracle, in the order of the lanes, with `o'` after them. Then the step, named
by any member, has exactly one outcome: a state in which every member has in its
destination the `a` of its source lane, or its answer, and is one statement further; the
oracle has `o'` left; and the memories, the launch record and the other threads are as
they were (`Step.KeptAll`). The step also marks the CTA of the naming thread as started,
which `Step.KeptAll` does not speak of. -/
theorem Shfl.step_group_asked {mode : Shfl.Mode} {mk : BitVec DataType.u32.width}
    {ids : List ThreadId} (hids : Step.named s.machine id mk.toNat = ids) (hid : id ∈ ids)
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (st : ThreadId → LStmt Instructions.Form) (d : ThreadId → Decls) (f : ThreadId → Shfl.Form)
    (r : ThreadId → RegRef) (a b c : ThreadId → BitVec DataType.b32.width)
    (hin : ∀ j ∈ ids, Step.InCall s j (fr j) (rest j))
    (hmem : ∀ j ∈ ids, Shfl.Member m s mode mk j (fr j) (st j) (d j) (f j) (r j) (a j) (b j) (c j))
    (x : Nat → BitVec DataType.b32.width) (hx : ∀ j ∈ ids, x (Launch.lane j.thread) = a j)
    (miss : ThreadId → Bool) (ans : ThreadId → BitVec DataType.b32.width) (o' : List Nat)
    (hsrc : ∀ j ∈ ids, miss j = false → ∃ k ∈ ids, Launch.lane k.thread =
      (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1)
    (hmiss : ∀ j ∈ ids, miss j = true → ∀ k ∈ ids, Launch.lane k.thread ≠
      (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1)
    (ho : s.oracle = ((ids.filter miss).map fun j => (ans j).toNat) ++ o') :
    ∃ s', (∀ out, Step.Takes semantics m id s out ↔ out = .ok s') ∧
      (∀ j ∈ ids, Step.InCall s' j
        (((fr j).writeReg (r j) (DataType.b32.widen _
          (if miss j then ans j
           else x (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1))).advance)
        (rest j)) ∧
      Step.KeptAll ids { s with oracle := o' } s' := by
  -- the members and what they bring
  let ms : List (ThreadId × Collective × List Nat) :=
    ids.map fun j => (j, Shfl.collective (f j), Shfl.data (a j) (b j) (c j))
  have hfst : ms.map (·.1) = ids := by simp [ms, List.map_map, Function.comp_def]
  have hlanes : (ms.map fun y => Launch.lane y.1.thread).Nodup := by
    have : (ms.map fun y => Launch.lane y.1.thread) = ids.map fun j => Launch.lane j.thread := by
      simp [ms, List.map_map, Function.comp_def]
    rw [this, ← hids]
    exact Step.nodup_lanes_named _ _
  have hnd : ids.Nodup := hids ▸ Step.nodup_named _ _
  -- every member, where the step begins and without the oracle
  let s0 := Step.enter id s
  have hI0 : ∀ j ∈ ids, Step.InCall ({ s0 with oracle := [] } : Exec) j (fr j) (rest j) :=
    fun j hj => (hin j hj).enter
  have hdecl : ∀ j ∈ ids, Interp.decls? m s0.machine j = some (d j) := fun j hj => by
    rw [Step.decls?_enter]; exact (hmem j hj).at_.decls
  have hmeets : ∀ j ∈ ids, Step.peek m j (Shfl.meets (f j)) s0 = .ok ⟨[mode.code], mk.toNat⟩ :=
    fun j hj => by
      have := Shfl.run_meets (f j) ((hmem j hj).mask.reads (hI0 j hj))
      rw [(hmem j hj).mode] at this
      exact Step.peek_eq (hdecl j hj) this
  -- the meeting
  have hcol : Step.collective? semantics m s.machine id =
      some (st id, Shfl.collective (f id)) :=
    Step.collective?_of_at (hmem id hid).at_ (by rw [(hmem id hid).form]; rfl)
  have hg : Step.guardHolds m id (st id) s0 = .ok true :=
    Step.guardHolds_of (hdecl id hid) ((hmem id hid).guard.holds (hI0 id hid))
  have hmeet : Step.meeting semantics m id (Shfl.collective (f id)) s0 = .ok (some ms) := by
    refine Step.meeting_eq (own := ⟨[mode.code], mk.toNat⟩) (hmeets id hid) ?_ ?_ ?_ ?_
    · exact (Step.mem_named (hids ▸ hid : id ∈ Step.named s.machine id mk.toNat)).2.2
    · rw [hfst]; show Step.named (Step.enter id s).machine id mk.toNat = ids
      rw [Step.named_enter]; exact hids
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have hrun := Shfl.run_meets (f j) ((hmem j hj).mask.reads (hI0 j hj))
      rw [(hmem j hj).mode] at hrun
      exact Step.arrived_of (hmem j hj).at_.enter (by rw [(hmem j hj).form]; rfl) rfl
        ((hmem j hj).guard.holds (hI0 j hj)) hrun
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact Step.peek_eq (hdecl j hj) (Shfl.run_offer (f j) ((hmem j hj).a.reads (hI0 j hj))
        ((hmem j hj).b.reads (hI0 j hj)) ((hmem j hj).c.reads (hI0 j hj)))
  have hm : Step.meeting? semantics m id s = some (.ok (some ms)) := by
    rw [Step.meeting?_eq hcol rfl hg, hmeet]
  -- what each takes
  let v : ThreadId → BitVec DataType.b32.width := fun j =>
    if miss j then ans j
    else x (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1
  have hval : ∀ j ∈ ids, miss j = false →
      Shfl.taken (Launch.lane j.thread) (Shfl.data (a j) (b j) (c j))
        (Step.brought ms) (Shfl.source (f j).mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1 =
      .pure (v j) := by
    intro j hj hmj
    have hv : v j = x (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1 := by
      show (if miss j then ans j else _) = _
      rw [hmj]; rfl
    rw [hv, (hmem j hj).mode]
    obtain ⟨k, hk, hlk⟩ := hsrc j hj hmj
    have hkm : (k, Shfl.collective (f k), Shfl.data (a k) (b k) (c k)) ∈ ms :=
      List.mem_map.mpr ⟨k, hk, rfl⟩
    have hb := Step.brought_of_mem hlanes hkm
    rw [hlk] at hb
    have hown : (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1 =
        Launch.lane j.thread →
        (Shfl.data (a k) (b k) (c k)).getD 0 0 = (Shfl.data (a j) (b j) (c j)).getD 0 0 := by
      intro e
      have : k = j := Step.eq_of_lane_eq (hids ▸ hk : k ∈ Step.named s.machine id mk.toNat)
        (hids ▸ hj) (hlk.trans e)
      rw [this]
    rw [Shfl.taken_of_table hb hown, ← hlk, hx k hk]
    congr 1
    apply BitVec.eq_of_toNat_eq
    show (a k).toNat % 2 ^ 32 = (a k).toNat
    exact Nat.mod_eq_of_lt (a k).isLt
  have hask : ∀ j ∈ ids, miss j = true →
      Shfl.taken (Launch.lane j.thread) (Shfl.data (a j) (b j) (c j))
        (Step.brought ms) (Shfl.source (f j).mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1 =
      Sem.choose (.bits 32) := by
    intro j hj hmj
    rw [(hmem j hj).mode]
    refine Shfl.taken_of_none (Step.brought_none fun y hy => ?_) fun e => hmiss j hj hmj j hj e.symm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    exact hmiss j hj hmj k hk
  have ho0 : s0.oracle = ((ids.filter miss).map fun j => (v j).toNat) ++ o' := by
    show s.oracle = _
    rw [ho]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hmj : miss j = true := (List.mem_filter.mp hj).2
    show (ans j).toNat = (if miss j then ans j else _ : BitVec DataType.b32.width).toNat
    rw [hmj]; rfl
  -- the members do their parts
  obtain ⟨s', hacc, hin', hkept⟩ := Shfl.accepts_chain (table := Step.brought ms) fr rest st d f r
    a b c v miss ids s0 o' hnd (fun j hj => (hin j hj).enter)
    (fun j hj => (hmem j hj).of_thread? (Step.thread?_enter _ _)) hval hask ho0
  exact ⟨s', Step.takes_group hm hacc, hin',
    Step.KeptAll.after (id' := id)
      (Step.kept_enter (id := id) (id' := id) ({ s with oracle := o' } : Exec))
      (Step.thread?_enter _ _) hkept⟩

/-- **A step of `shfl.sync`, when every source lane is there.** As `Shfl.step_group_asked`,
when the source lane of each member is the lane of one of them: every one of them has the
`a` of its source lane in its destination and is one statement further, and the
memories, the launch record, the oracle and the other threads are as they were
(`Step.KeptAll`). The oracle is not asked. -/
theorem Shfl.step_group {mode : Shfl.Mode} {mk : BitVec DataType.u32.width}
    {ids : List ThreadId} (hids : Step.named s.machine id mk.toNat = ids) (hid : id ∈ ids)
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (st : ThreadId → LStmt Instructions.Form) (d : ThreadId → Decls) (f : ThreadId → Shfl.Form)
    (r : ThreadId → RegRef) (a b c : ThreadId → BitVec DataType.b32.width)
    (hin : ∀ j ∈ ids, Step.InCall s j (fr j) (rest j))
    (hmem : ∀ j ∈ ids, Shfl.Member m s mode mk j (fr j) (st j) (d j) (f j) (r j) (a j) (b j) (c j))
    (x : Nat → BitVec DataType.b32.width) (hx : ∀ j ∈ ids, x (Launch.lane j.thread) = a j)
    (hsrc : ∀ j ∈ ids, ∃ k ∈ ids, Launch.lane k.thread =
      (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1) :
    ∃ s', (∀ out, Step.Takes semantics m id s out ↔ out = .ok s') ∧
      (∀ j ∈ ids, Step.InCall s' j
        (((fr j).writeReg (r j) (DataType.b32.widen _
          (x (Shfl.source mode (Launch.lane j.thread) (b j).toNat (c j).toNat).1))).advance)
        (rest j)) ∧
      Step.KeptAll ids s s' := by
  obtain ⟨s', htakes, hin', hkept⟩ := Shfl.step_group_asked hids hid fr rest st d f r a b c hin hmem
    x hx (fun _ => false) a s.oracle (fun j hj _ => hsrc j hj) (fun _ _ h => absurd h (by simp))
    (by simp)
  exact ⟨s', htakes, hin', hkept⟩

end Instructions

end PTX
