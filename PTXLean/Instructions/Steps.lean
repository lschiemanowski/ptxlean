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
> the thread is in the same call, with this frame; and everything else is as it was
> (`Step.Kept`).

The frame afterwards is written out: the old one with the destination written and the
position one further, or with the position the branch names. What its registers hold then
follows from the laws on frames (`Frame.readReg_writeReg_same`,
`Frame.readReg_writeReg_of_ne`, `Frame.readReg_advance`).

Here so far: `mov`, integer `add`, `setp` with one destination and no third source, `bra`,
`ret` in a kernel, `ld` (and `ld` of a kernel parameter by its name, `Ld.step_param`), `fma`
with a result that is not a NaN, each with a scalar register as destination, and `st` to global memory, whose step changes global memory and
keeps the rest. A statement that its guard skips is `Step.InCall.step_skip`, for every
instruction.

Not here yet: the other floating-point instructions and a NaN result, stores to the other
state spaces, vector loads and stores, calls, and destinations that are components of a
vector register.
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
stored, and everything else is as it was. -/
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

end Instructions

end PTX
