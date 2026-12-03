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
> the answers of the oracle and the other threads are as they were, and so are the local
> memory and the carry flag of the thread itself (`Step.Kept`).

`Step.Kept` is that list and no more: a step also marks the CTA of its thread as started,
which is not in it.

The frame afterwards is written out: the old one with the destination written and the
position one further, or with the position the branch names. What its registers hold then
follows from the laws on frames (`Frame.readReg_writeReg_same`,
`Frame.readReg_writeReg_of_ne`, `Frame.readReg_advance`).

Here so far: `mov`, integer `add`, integer `cvt`, `setp` with one destination and no third source, `bra`,
`ret` in a kernel, `ld` (and `ld` of a kernel parameter by its name, `Ld.step_param`), `fma`
with a result that is not a NaN, each with a scalar register as destination, and `st` to global memory, whose step changes global memory and
keeps the rest. `Atom.step_global` is the step of `atom.add` on global memory: it changes
the word and writes what the word held to the destination, in one step. `Addc.step` and
`Addc.step_cc`, and `Subc.step` and `Subc.step_cc`, are the steps of the additions and the
subtractions with the carry flag: the flag the instruction reads is given as one of its
kind (`Step.Carry`), and a step that writes it is said relative to the state with the new
flag (`Step.carried`). `Ld.step_shared` and `St.step_shared` are `ld` and `st` on the
shared memory of the CTA. `Bar.step_arrive` is the step of a thread that arrives at a
barrier and waits; the step that later moves it on is not of an instruction but of the
kernel (`Step.takes_release`, `Core/Logic/Barrier.lean`). A statement that its guard skips is `Step.InCall.step_skip`, for every
instruction.

The last laws are of another kind: `Shfl.step_group_asked` is the step of the threads a
`shfl.sync` names, taken together. It is given what is known of each of them, lane by
lane, and gives the frame of each afterwards. A member whose source lane is not among
them takes an answer of the oracle; `Shfl.step_group` is the case in which none does.
`Mma.step_group` is the step of a whole warp at an integer `mma.sync`: every lane has its
four elements of D afterwards, computed from what all lanes held before, so that an
accumulator may be its own destination. `Mma.element_of_holds` (`Mma.lean`) says what an
element is when the lanes hold the fragments of matrices A and B.
`MmaFloat.step_group` is the same for `mma.sync` with half-precision elements, whose
result the oracle says: it is about an oracle that begins with values the bound of the
launch allows, and says that the step puts them in the destinations. What such a value is
within, as a number, is `MmaFloat.allowed_bound` (`MmaFloat.lean`).
`MmaFloat.step_group_inv` is the other direction: a step that is taken at all was given
such values, so the law applies to every step and nothing is assumed about the oracle.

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

/-- **A step of `cvt` between integer types**: the destination register has the source
converted, extended to its width as the destination type says. -/
theorem Cvt.step (f : Cvt.Form) {r : RegRef} {x : BitVec f.a.width}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.cvt f)
    (hdst : f.dst = .reg r none)
    (ha : Interp.Reads d id f.a f.src s x .wide) (hw : Interp.Writes d id f.d f.dst s .wide) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.d.widen _ (Cvt.convert f.d f.a f.sat x))).advance) rest ∧
      Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hbe := Cvt.behaves_exec (s := Step.enter id s) f ha.enter hw.enter
  rw [hdst] at hbe
  exact hbe

/-- **A step of `addc` without `.cc`**: the destination register has the sum of the
sources and the carry, and the carry is as it was. -/
theorem Addc.step (f : Addc.Form) {r : RegRef} {x y : BitVec f.t.width} {cin : Bool}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.addc f)
    (hco : f.carryOut = false) (hdst : f.dst = .reg r none)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Addc.CarryIn f s id cin) (hw : Interp.Writes d id f.t f.dst s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (Addc.value f x y cin))).advance) rest ∧
      Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact Addc.behaves_exec f hco hdst h.enter ha.enter hb.enter hc.enter hw.enter

/-- **A step of `add.cc` or `addc.cc`**: the destination register has the sum, the thread
has the carry out of it, and what `Step.Kept` lists is as it was in the state with that
carry. -/
theorem Addc.step_cc (f : Addc.Form) {r : RegRef} {x y : BitVec f.t.width} {cin : Bool}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.addc f)
    (hco : f.carryOut = true) (hdst : f.dst = .reg r none)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Addc.CarryIn f s id cin) (hw : Interp.Writes d id f.t f.dst s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (Addc.value f x y cin))).advance) rest ∧
      Step.Carry s' id .carry (Addc.carry f x y cin) ∧
      Step.Kept id (Step.carried id .carry (Addc.carry f x y cin) s) s' := by
  refine h.step_setDest_carry hat _ _ ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact Addc.behaves_exec_cc f hco hdst h.enter ha.enter hb.enter hc.enter hw.enter

/-- **A step of `subc` without `.cc`**: the destination register has the first source
less the second and the borrow, and the flag is as it was. -/
theorem Subc.step (f : Subc.Form) {r : RegRef} {x y : BitVec f.t.width} {bin : Bool}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.subc f)
    (hco : f.borrowOut = false) (hdst : f.dst = .reg r none)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Subc.BorrowIn f s id bin) (hw : Interp.Writes d id f.t f.dst s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (Subc.value f x y bin))).advance) rest ∧
      Step.Kept id s s' := by
  refine h.step_setDest hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact Subc.behaves_exec f hco hdst h.enter ha.enter hb.enter hc.enter hw.enter

/-- **A step of `sub.cc` or `subc.cc`**: the destination register has the difference, the
thread has the borrow out of it as the flag of a subtraction, and what `Step.Kept` lists
is as it was in the state with that flag. -/
theorem Subc.step_cc (f : Subc.Form) {r : RegRef} {x y : BitVec f.t.width} {bin : Bool}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.subc f)
    (hco : f.borrowOut = true) (hdst : f.dst = .reg r none)
    (ha : Interp.Reads d id f.t f.a s x) (hb : Interp.Reads d id f.t f.b s y)
    (hc : Subc.BorrowIn f s id bin) (hw : Interp.Writes d id f.t f.dst s) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (Subc.value f x y bin))).advance) rest ∧
      Step.Carry s' id .borrow (Subc.borrow f x y bin) ∧
      Step.Kept id (Step.carried id .borrow (Subc.borrow f x y bin) s) s' := by
  refine h.step_setDest_carry hat _ _ ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact Subc.behaves_exec_cc f hco hdst h.enter ha.enter hb.enter hc.enter hw.enter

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

/-- **A step of `membar` or `fence`**: the thread goes on, and nothing else changes. What
the fence is for is in the trace of the run, not in the state. -/
theorem Fence.step (f : Fence.Form) (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.fence f) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧ Step.InCall s' id fr.advance rest ∧
      Step.Kept id s s' := by
  refine h.step_next hat ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact (h.enter.behaves_fence_bind f.what _ _).mpr (Interp.behaves_pure _ _)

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
steps that keep parameter memory keep them). The instruction names the state space, as
the decoder requires for a `.param` variable. -/
theorem Ld.step_param (f : Ld.Form) {r : RegRef} {v : VarRef} {place : Placement}
    {bytes : Array (BitVec 8)} (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.ld f)
    (hdst : f.dst = .reg r none) (haddr : f.addr = .var v 0) (hnamed : f.space.isSome = true)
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
    hadr (by simp) (by cases hf : f.space <;> simp [hf] at hnamed ⊢)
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

/-- **A step of `atom.add` on global memory**: the location has the sum of what it had
and the source, taken in the bits of the type; the destination register has what the
location had; and the rest of what `Step.Kept` lists is as it was. The load, the addition
and the store are one step of the thread: no step of another thread comes between them. -/
theorem Atom.step_global (f : Atom.Form) {r : RegRef} {acc : Access} {a : Nat}
    {b : BitVec f.t.width} {old : BitVec (8 * (f.t.width / 8))} {g' : Mem}
    (h : Step.InCall s id fr rest) (hapart : Step.GlobalApart s) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.atom f)
    (hdst : f.dst = .reg r none) (h1 : r.type.len = 1)
    (h2 : Fit.exact.accepts f.t r.type.base = true) (hreg : d.hasReg r = true)
    (hb : Interp.Reads d id f.t f.src s b)
    (he : Addr.EvalsTo d id (some .global) false f.addr s acc a)
    (hs : acc.space = some .global) (hv : acc.var = none) (hn : 0 < f.t.width / 8)
    (hl : s.machine.global.load a (f.t.width / 8) = .ok old)
    (hst : s.machine.global.store a (f.t.width / 8)
      ((old.setWidth f.t.width + b).setWidth _) = .ok g') :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (old.setWidth f.t.width))).advance) rest ∧
      s'.machine.global = g' ∧
      Step.Kept id { s with machine := { s.machine with global := g' } } s' := by
  have hin := h.enter (id' := id)
  have hap := hapart.kept (Step.kept_enter (id := id) (id' := id) s)
  have hs' : (Atom.access f acc).space = some .global := hs
  have hv' : (Atom.access f acc).var = none := hv
  refine h.step_store_global_setDest hapart hat hs' hv' hn hst ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  have hw : Interp.Writes d id f.t f.dst (Interp.storeAt id (Atom.access f acc) f.t a
      (old.setWidth f.t.width + b) (Step.enter id s)) := by
    rw [hin.storeAt_global_of hap hs' hv' hn hst, hdst]
    exact ((h.withGlobal g').enter (id' := id)).writes_reg h1 h2 hreg
  have hbe := Atom.behaves_exec (s := Step.enter id s) f hb.enter he.enter
    (hin.loads_global_of hap hs' hv' hn hl) (hin.stores_global_of hap hs' hv' hn hst) hw
  rw [hdst] at hbe
  exact hbe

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

The threads its mask names take the step together (`Step.step`,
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
  have hmeets : ∀ j ∈ ids, Step.peek m j (Shfl.meets (f j)) s0 = .ok ⟨[0, mode.code], mk.toNat⟩ :=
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
    refine Step.meeting_eq (own := ⟨[0, mode.code], mk.toNat⟩) (hmeets id hid) ?_ ?_ ?_ ?_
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

/-! ## `mma.sync`: a step of the warp

The 32 threads of a warp take the step together, at one instruction
(`Step.alignedAt`). So the statement, its declarations and its form are the same for all,
and what differs from thread to thread is the frame and what its sources read as. -/

/-- What `mma.sync` brings, as numbers. -/
def Mma.data (xs : List (BitVec DataType.b32.width)) : List Nat := xs.map (·.toNat)

/-- **Thread `j` is at the `mma.sync` `st`** of the form `f`, in a call with frame `fr`:
its guard holds, its seven sources (two registers of A, one of B, four of C) read as
`xs`, and it writes the registers `rd`, which are different registers: with one of them
twice the behaviour is undefined (6.4.3). Everything but where the thread stands (`at_`)
is about the frame alone. -/
structure Mma.Member (m : LModule Instructions.Form) (s : Exec) (j : ThreadId) (fr : Frame)
    (st : LStmt Instructions.Form) (d : Decls) (f : Mma.Form) (rd : List RegRef)
    (xs : List (BitVec DataType.b32.width)) : Prop where
  at_   : Step.At m j s st d
  form  : st.form = Instructions.Form.mma f
  guard : Step.Guard d fr st.guard
  dst   : f.d = rd.map (.reg · none)
  apart : (rd.map (·.id)).Nodup
  dstOk : ∀ r ∈ rd, r.type.len = 1 ∧ Fit.exact.accepts .b32 r.type.base = true ∧
    d.hasReg r = true
  srcs  : Step.Operands d fr .b32 (f.a ++ [f.b] ++ f.c) xs

/-- Registers with different numbers are different destinations. -/
theorem unique_regs : ∀ (rd : List RegRef), (rd.map (·.id)).Nodup →
    unique (rd.map (LAtom.reg · none)) = true
  | [], _ => rfl
  | r :: rd, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have hn : (rd.map (LAtom.reg · none)).contains (LAtom.reg r none) = false := by
      cases hc : (rd.map (LAtom.reg · none)).contains (LAtom.reg r none) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨r', hr', e⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        have : r' = r := by injection e
        exact h.1 (List.mem_map.mpr ⟨r', hr', by rw [this]⟩)
    show (!(rd.map (LAtom.reg · none)).contains (LAtom.reg r none) &&
      unique (rd.map (LAtom.reg · none))) = true
    rw [hn, unique_regs rd h.2]
    rfl

/-- It is so in every state in which the thread is as it was. -/
theorem Mma.Member.of_thread? {j : ThreadId} {st : LStmt Instructions.Form} {f : Mma.Form}
    {rd : List RegRef} {xs : List (BitVec DataType.b32.width)} {s' : Exec}
    (h : Mma.Member m s j fr st d f rd xs)
    (e : s'.machine.thread? j = s.machine.thread? j) : Mma.Member m s' j fr st d f rd xs :=
  { h with at_ := h.at_.of_thread? e }

/-- The members do their parts one after the other: each writes its four elements to its
destinations and goes on, and the others are as they were. -/
theorem Mma.accepts_chain {table : Nat → Option (List Nat)}
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame) {st : LStmt Instructions.Form}
    {f : Mma.Form} {rd : List RegRef} (xs : ThreadId → List (BitVec DataType.b32.width)) :
    ∀ (tl : List ThreadId) (cur : Exec), tl.Nodup →
      (∀ j ∈ tl, Step.InCall cur j (fr j) (rest j)) →
      (∀ j ∈ tl, Mma.Member m cur j (fr j) st d f rd (xs j)) →
      ∃ s', Step.Accepts m table
          (tl.map fun j => (j, Mma.collective f, Mma.data (xs j))) cur s' ∧
        (∀ j ∈ tl, Step.InCall s' j
          ((Step.writeRegs (fr j) .b32 rd ((List.range 4).map
            (Mma.element f (Launch.lane j.thread) (Mma.data (xs j)) table))).advance) (rest j)) ∧
        Step.KeptAll tl cur s'
  | [], cur, _, _, _ =>
    ⟨cur, .nil cur, fun _ h => absurd h List.not_mem_nil, Step.KeptAll.refl _ _⟩
  | j :: tl, cur, hnd, hin, hmem => by
    rw [List.nodup_cons] at hnd
    have hM := hmem j List.mem_cons_self
    have hI := hin j List.mem_cons_self
    have hw : ∀ a ∈ f.d, Interp.Writes d j .b32 a (Step.enter j cur) := by
      rw [hM.dst]
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact hI.enter.writes_reg (hM.dstOk r hr).1 (hM.dstOk r hr).2.1 (hM.dstOk r hr).2.2
    have hbe := Mma.behaves_accept (s := Step.enter j cur) f (Launch.lane j.thread)
      (Mma.data (xs j)) table (by rw [hM.dst]; exact unique_regs rd hM.apart) hw
    have hprog : Interp.Behaves d j
        (Step.program (Step.acting (Mma.accept f (Launch.lane j.thread)
          (Mma.data (xs j)) table)) st) (Step.enter j cur)
        (.ok (.next, Interp.setDests j .b32 (rd.map (.reg · none))
          ((List.range 4).map (Mma.element f (Launch.lane j.thread) (Mma.data (xs j)) table))
          (Step.enter j cur))) := by
      rw [Step.behaves_program_iff (hM.guard.holds hI.enter)]
      rw [hM.dst] at hbe
      exact hbe
    obtain ⟨s1, hb1, hin1, hk1⟩ := hI.step_setDests hM.at_ hprog
    have hne : ∀ k ∈ tl, j ≠ k := fun k hk e => hnd.1 (e ▸ hk)
    obtain ⟨s', hacc, hin', hkept⟩ := Mma.accepts_chain fr rest xs tl s1 hnd.2
      (fun k hk => (hin k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
      (fun k hk => (hmem k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
    refine ⟨s', .cons hb1 hacc, fun k hk => ?_, .cons hk1 hkept⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hin1.of_thread? (hkept.others _ hnd.1)
    · exact hin' k hk

/-- **What a destination holds after the step**: in the frame `Mma.step_group` gives, the
`k`-th of the four destinations holds the `k`-th element, as its register has it; and a
register that is not a destination is as it was. -/
theorem Mma.readReg_result {rd : List RegRef} (hrd : (rd.map (·.id)).Nodup) (fr : Frame)
    (el : Nat → BitVec DataType.b32.width) {k : Nat} (hk : k < 4) {r : RegRef}
    (hr : rd[k]? = some r) (hw : 0 < r.type.base.width) :
    (Step.writeRegs fr .b32 rd ((List.range 4).map el)).advance.readReg r =
      some (DataType.b32.widen _ (el k)) := by
  rw [Frame.readReg_advance]
  refine Step.readReg_writeRegs .b32 rd _ fr k r (el k) hrd hr ?_ hw
  rw [List.getElem?_map, List.getElem?_range hk]
  rfl

theorem Mma.readReg_other {rd : List RegRef} (fr : Frame) (vs : List (BitVec DataType.b32.width))
    {r : RegRef} (hr : r.id ∉ rd.map (·.id)) :
    (Step.writeRegs fr .b32 rd vs).advance.readReg r = fr.readReg r := by
  rw [Frame.readReg_advance]
  exact Step.readReg_writeRegs_of_not_mem .b32 r rd vs fr hr

/-- A list whose images under a function are different has no element twice. -/
theorem nodup_of_map {α β : Type} (g : α → β) : ∀ l : List α, (l.map g).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map g l h.2⟩

/-- **A step of integer `mma.sync`.** The 32 threads of the warp of `id` are each in a
call, at the same `mma.sync` (`Mma.Member`), at the same place, having passed it equally
often without executing it (`Step.passes`). Lane `l` brings `x l`: its
two registers of A, its register of B and its four of C, as they are before the step.
Then the step, named by any of them, has exactly one outcome: a state in which every one
of them has its four elements of D in its destinations (`Mma.element`, from what all
lanes brought) and is one statement further; the memories, the launch record, the oracle
and the other threads are as they were (`Step.KeptAll`). A destination may be one of the
thread's own sources: every source is read before any destination is written. What a
register holds in that frame is `Mma.readReg_result` and `Mma.readReg_other`; the local
memory and the carry flag of every thread are as they were (`Step.KeptAll.own`). -/
theorem Mma.step_group {st : LStmt Instructions.Form} {f : Mma.Form} {rd : List RegRef}
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (xs : ThreadId → List (BitVec DataType.b32.width))
    (hin : ∀ j ∈ Step.warpOf id, Step.InCall s j (fr j) (rest j))
    (hmem : ∀ j ∈ Step.warpOf id, Mma.Member m s j (fr j) st d f rd (xs j))
    (hplace : ∀ j ∈ Step.warpOf id, (fr j).func = (fr id).func ∧ (fr j).pc = (fr id).pc)
    (hvisit : ∀ j ∈ Step.warpOf id, Step.passes s.machine j ((fr id).func, (fr id).pc) =
      Step.passes s.machine id ((fr id).func, (fr id).pc))
    (x : Nat → List Nat)
    (hx : ∀ j ∈ Step.warpOf id, x (Launch.lane j.thread) = Mma.data (xs j)) :
    ∃ s', (∀ out, Step.Takes semantics m id s out ↔ out = .ok s') ∧
      (∀ j ∈ Step.warpOf id, Step.InCall s' j
        ((Step.writeRegs (fr j) .b32 rd ((List.range 4).map
          (Mma.element f (Launch.lane j.thread) (x (Launch.lane j.thread))
            (Mma.tableOf x)))).advance) (rest j)) ∧
      Step.KeptAll (Step.warpOf id) s s' := by
  have hid : id ∈ Step.warpOf id := Step.self_mem_warpOf id
  let ms : List (ThreadId × Collective × List Nat) :=
    (Step.warpOf id).map fun j => (j, Mma.collective f, Mma.data (xs j))
  have hnd : (Step.warpOf id).Nodup :=
    nodup_of_map (fun j : ThreadId => Launch.lane j.thread) _
      (by rw [Step.lanes_warpOf]; exact List.nodup_range)
  -- every member, where the step begins and without the oracle
  let s0 := Step.enter id s
  have hI0 : ∀ j ∈ Step.warpOf id, Step.InCall ({ s0 with oracle := [] } : Exec) j (fr j) (rest j) :=
    fun j hj => (hin j hj).enter
  have hdecl : ∀ j ∈ Step.warpOf id, Interp.decls? m s0.machine j = some d := fun j hj => by
    rw [Step.decls?_enter]; exact (hmem j hj).at_.decls
  have hphase : ∀ j ∈ Step.warpOf id, (fr j).phase = 0 := fun j hj => by
    have h1 := (hmem j hj).at_.phase
    obtain ⟨th, h2, h3⟩ := hin j hj
    unfold Step.phase at h1
    simpa [h2, Thread.top?, h3] using h1
  -- the meeting
  have hcol : Step.collective? semantics m s.machine id = some (st, Mma.collective f) :=
    Step.collective?_of_at (hmem id hid).at_ (by rw [(hmem id hid).form]; rfl)
  have hm : Step.meeting? semantics m id s = some (.ok (some ms)) := by
    refine Step.meeting?_aligned_eq (own := ⟨Mma.key f, 0xffffffff⟩) hcol rfl ?_ ?_ ?_ ?_ ?_
    · exact fun j hj => (hin j hj).enter.running
    · intro j hj
      rw [Step.position?_of_inCall (hin j hj).enter, Step.position?_of_inCall (hin id hid).enter,
        (hplace j hj).1, (hplace j hj).2, hphase j hj, hphase id hid, Step.passes_enter,
        Step.passes_enter, hvisit j hj]
    · exact fun j hj => Step.guardHolds_of (hdecl j hj) ((hmem j hj).guard.holds (hI0 j hj))
    · exact fun j hj => Step.peek_eq (hdecl j hj) (Mma.run_meets f _)
    · exact fun j hj => Step.peek_eq (hdecl j hj)
        (Mma.run_offer f ((hmem j hj).srcs.reads (hI0 j hj)))
  have hbr : Step.brought ms = Mma.tableOf x := Step.brought_warpOf hx
  -- the members do their parts
  obtain ⟨s', hacc, hin', hkept⟩ := Mma.accepts_chain (table := Step.brought ms) fr rest xs
    (Step.warpOf id) s0 hnd (fun j hj => (hin j hj).enter)
    (fun j hj => (hmem j hj).of_thread? (Step.thread?_enter _ _))
  refine ⟨s', Step.takes_group hm hacc, fun j hj => ?_,
    Step.KeptAll.after (id' := id) (Step.kept_enter (id := id) (id' := id) s)
      (Step.thread?_enter _ _) hkept⟩
  have := hin' j hj
  rw [hbr, ← hx j hj] at this
  exact this

/-! ## `mma.sync` with half-precision elements: a step of the warp

As for the integer form, with one difference: what a thread writes is not computed. It is
what the oracle says, held to the bound the launch lists (`MmaFloat.allowed`). So the law
is about an oracle that begins with answers the bound allows, four for each lane in the
order of the lanes, and says that the step puts them in the destinations. -/

/-- **Thread `j` is at the `mma.sync` `st`** of the form `f` with half-precision elements,
in a call with frame `fr`: its guard holds, its ten sources (four registers of A, two of
B, four of C) read as `xs`, and it writes the registers `rd`, which are different
registers. -/
structure MmaFloat.Member (m : LModule Instructions.Form) (s : Exec) (j : ThreadId)
    (fr : Frame) (st : LStmt Instructions.Form) (d : Decls) (f : MmaFloat.Form)
    (rd : List RegRef) (xs : List (BitVec DataType.b32.width)) : Prop where
  at_   : Step.At m j s st d
  form  : st.form = Instructions.Form.mmaFloat f
  guard : Step.Guard d fr st.guard
  dst   : f.d = rd.map (.reg · none)
  apart : (rd.map (·.id)).Nodup
  dstOk : ∀ r ∈ rd, r.type.len = 1 ∧ Fit.exact.accepts .b32 r.type.base = true ∧
    d.hasReg r = true
  srcs  : Step.Operands d fr .b32 (f.a ++ f.b ++ f.c) xs

theorem MmaFloat.Member.of_thread? {j : ThreadId} {st : LStmt Instructions.Form}
    {f : MmaFloat.Form} {rd : List RegRef} {xs : List (BitVec DataType.b32.width)} {s' : Exec}
    (h : MmaFloat.Member m s j fr st d f rd xs)
    (e : s'.machine.thread? j = s.machine.thread? j) : MmaFloat.Member m s' j fr st d f rd xs :=
  { h with at_ := h.at_.of_thread? e }

/-- The members do their parts one after the other: each takes its four answers from the
head of the oracle, writes them to its destinations and goes on. -/
theorem MmaFloat.accepts_chain {table : Nat → Option (List Nat)} {bound : Option Rat}
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame) {st : LStmt Instructions.Form}
    {f : MmaFloat.Form} {rd : List RegRef}
    (xs ans : ThreadId → List (BitVec DataType.b32.width)) :
    ∀ (tl : List ThreadId) (cur : Exec) (o' : List Nat), tl.Nodup →
      cur.machine.launch.accuracy.lookup MmaFloat.contract = bound →
      (∀ j ∈ tl, Step.InCall cur j (fr j) (rest j)) →
      (∀ j ∈ tl, MmaFloat.Member m cur j (fr j) st d f rd (xs j)) →
      (∀ j ∈ tl, MmaFloat.AllAllowed bound (Launch.lane j.thread) (Mma.data (xs j)) table
        (List.range 4) (ans j)) →
      cur.oracle = (tl.flatMap fun j => (ans j).map (·.toNat)) ++ o' →
      ∃ s', Step.Accepts m table
          (tl.map fun j => (j, MmaFloat.collective f, Mma.data (xs j))) cur s' ∧
        (∀ j ∈ tl, Step.InCall s' j
          ((Step.writeRegs (fr j) .b32 rd (ans j)).advance) (rest j)) ∧
        Step.KeptAll tl { cur with oracle := o' } s'
  | [], cur, o', _, _, _, _, _, ho => by
    have e : ({ cur with oracle := o' } : Exec) = cur := by
      have : cur.oracle = o' := ho
      rw [← this]
    exact ⟨cur, .nil cur, fun _ h => absurd h List.not_mem_nil, e ▸ Step.KeptAll.refl _ _⟩
  | j :: tl, cur, o', hnd, hb, hin, hmem, hok, ho => by
    rw [List.nodup_cons] at hnd
    have hM := hmem j List.mem_cons_self
    have hI := hin j List.mem_cons_self
    have ho0 : (Step.enter j cur).oracle = (ans j).map (·.toNat) ++
        ((tl.flatMap fun j => (ans j).map (·.toNat)) ++ o') := by
      show cur.oracle = _
      rw [ho, List.flatMap_cons, List.append_assoc]
    have hw : ∀ a ∈ f.d, Interp.Writes d j .b32 a
        ({ Step.enter j cur with
          oracle := (tl.flatMap fun j => (ans j).map (·.toNat)) ++ o' } : Exec) := by
      rw [hM.dst]
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact (hI.enter.withOracle _).writes_reg (hM.dstOk r hr).1 (hM.dstOk r hr).2.1
        (hM.dstOk r hr).2.2
    have hbe := MmaFloat.behaves_accept (s := Step.enter j cur) f (Launch.lane j.thread)
      (Mma.data (xs j)) table (by rw [hM.dst]; exact unique_regs rd hM.apart) hb
      (hok j List.mem_cons_self) ho0 hw
    have hprog : Interp.Behaves d j
        (Step.program (Step.acting (MmaFloat.accept f (Launch.lane j.thread)
          (Mma.data (xs j)) table)) st) (Step.enter j cur)
        (.ok (.next, Interp.setDests j .b32 (rd.map (.reg · none)) (ans j)
          { Step.enter j cur with
            oracle := (tl.flatMap fun j => (ans j).map (·.toNat)) ++ o' })) := by
      rw [Step.behaves_program_iff (hM.guard.holds hI.enter)]
      rw [hM.dst] at hbe
      exact hbe
    obtain ⟨s1, hb1, hin1, hk1⟩ := hI.step_setDests_with hM.at_ _ hprog
    have hne : ∀ k ∈ tl, j ≠ k := fun k hk e => hnd.1 (e ▸ hk)
    obtain ⟨s', hacc, hin', hkept⟩ := MmaFloat.accepts_chain fr rest xs ans tl s1 o' hnd.2
      (by rw [hk1.launch]; exact hb)
      (fun k hk => (hin k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
      (fun k hk => (hmem k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
      (fun k hk => hok k (List.mem_cons_of_mem _ hk)) hk1.oracle
    refine ⟨s', .cons hb1 hacc, fun k hk => ?_, Step.KeptAll.cons_with hk1 hkept⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hin1.of_thread? (hkept.others _ hnd.1)
    · exact hin' k hk

/-- The 32 threads at the `mma.sync` meet, each with its sources. -/
theorem MmaFloat.meeting_group {st : LStmt Instructions.Form} {f : MmaFloat.Form}
    {rd : List RegRef} (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (xs : ThreadId → List (BitVec DataType.b32.width))
    (hin : ∀ j ∈ Step.warpOf id, Step.InCall s j (fr j) (rest j))
    (hmem : ∀ j ∈ Step.warpOf id, MmaFloat.Member m s j (fr j) st d f rd (xs j))
    (hplace : ∀ j ∈ Step.warpOf id, (fr j).func = (fr id).func ∧ (fr j).pc = (fr id).pc)
    (hvisit : ∀ j ∈ Step.warpOf id, Step.passes s.machine j ((fr id).func, (fr id).pc) =
      Step.passes s.machine id ((fr id).func, (fr id).pc)) :
    Step.meeting? semantics m id s = some (.ok (some
      ((Step.warpOf id).map fun j => (j, MmaFloat.collective f, Mma.data (xs j))))) := by
  have hid : id ∈ Step.warpOf id := Step.self_mem_warpOf id
  let s0 := Step.enter id s
  have hI0 : ∀ j ∈ Step.warpOf id, Step.InCall ({ s0 with oracle := [] } : Exec) j (fr j) (rest j) :=
    fun j hj => (hin j hj).enter
  have hdecl : ∀ j ∈ Step.warpOf id, Interp.decls? m s0.machine j = some d := fun j hj => by
    rw [Step.decls?_enter]; exact (hmem j hj).at_.decls
  have hphase : ∀ j ∈ Step.warpOf id, (fr j).phase = 0 := fun j hj => by
    have h1 := (hmem j hj).at_.phase
    obtain ⟨th, h2, h3⟩ := hin j hj
    unfold Step.phase at h1
    simpa [h2, Thread.top?, h3] using h1
  have hcol : Step.collective? semantics m s.machine id = some (st, MmaFloat.collective f) :=
    Step.collective?_of_at (hmem id hid).at_ (by rw [(hmem id hid).form]; rfl)
  refine Step.meeting?_aligned_eq (own := ⟨MmaFloat.key, 0xffffffff⟩) hcol rfl ?_ ?_ ?_ ?_ ?_
  · exact fun j hj => (hin j hj).enter.running
  · intro j hj
    rw [Step.position?_of_inCall (hin j hj).enter, Step.position?_of_inCall (hin id hid).enter,
      (hplace j hj).1, (hplace j hj).2, hphase j hj, hphase id hid, Step.passes_enter,
      Step.passes_enter, hvisit j hj]
  · exact fun j hj => Step.guardHolds_of (hdecl j hj) ((hmem j hj).guard.holds (hI0 j hj))
  · exact fun j hj => Step.peek_eq (hdecl j hj) (MmaFloat.run_meets f _)
  · exact fun j hj => Step.peek_eq (hdecl j hj)
        (MmaFloat.run_offer f ((hmem j hj).srcs.reads (hI0 j hj)))

/-- Lists made of the elements of a list by functions that agree on them. -/
theorem flatMap_congr_mem {α β : Type} {g h : α → List β} :
    ∀ l : List α, (∀ a ∈ l, g a = h a) → l.flatMap g = l.flatMap h
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.flatMap_cons, List.flatMap_cons, hl a List.mem_cons_self,
      flatMap_congr_mem l fun b hb => hl b (List.mem_cons_of_mem _ hb)]

/-- **What the members were given.** Where the members do their parts, with any outcome
the oracle was held to, the oracle began with four values for each, in their order, each a
result the bound allows for its element. -/
theorem MmaFloat.accepts_inv {table : Nat → Option (List Nat)} {bound : Option Rat}
    (fr : ThreadId → Frame) (rest : ThreadId → List Frame) {st : LStmt Instructions.Form}
    {f : MmaFloat.Form} {rd : List RegRef}
    (xs : ThreadId → List (BitVec DataType.b32.width)) (out : Except Failure Exec) :
    ∀ (tl : List ThreadId) (cur : Exec), tl.Nodup →
      cur.machine.launch.accuracy.lookup MmaFloat.contract = bound →
      (∀ j ∈ tl, Step.InCall cur j (fr j) (rest j)) →
      (∀ j ∈ tl, MmaFloat.Member m cur j (fr j) st d f rd (xs j)) →
      Step.AcceptsAdmitted m table
        (tl.map fun j => (j, MmaFloat.collective f, Mma.data (xs j))) cur →
      Step.accepts m table
        (tl.map fun j => (j, MmaFloat.collective f, Mma.data (xs j))) cur =
          out.mapError .failed →
      ∃ (ans : ThreadId → List (BitVec DataType.b32.width)) (o' : List Nat),
        (∀ j ∈ tl, MmaFloat.AllAllowed bound (Launch.lane j.thread) (Mma.data (xs j)) table
          (List.range 4) (ans j)) ∧
        cur.oracle = (tl.flatMap fun j => (ans j).map (·.toNat)) ++ o'
  | [], cur, _, _, _, _, _, _ =>
    ⟨fun _ => [], cur.oracle, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | j :: tl, cur, hnd, hb, hin, hmem, hadm, hacc => by
    rw [List.nodup_cons] at hnd
    have hM := hmem j List.mem_cons_self
    have hI := hin j List.mem_cons_self
    have hu : unique f.d = true := by rw [hM.dst]; exact unique_regs rd hM.apart
    have hd : Interp.decls? m (Step.enter j cur).machine j = some d := by
      rw [Step.decls?_enter]; exact hM.at_.decls
    have hacc' : (Step.thread (Step.acting (MmaFloat.accept f (Launch.lane j.thread)
        (Mma.data (xs j)) table)) m j cur).bind (Step.accepts m table
          (tl.map fun j => (j, MmaFloat.collective f, Mma.data (xs j)))) =
        out.mapError .failed := hacc
    -- what the accept of `j` was given
    obtain ⟨vs, o1, hall, ho1⟩ : ∃ (vs : List (BitVec 32)) (o1 : List Nat),
        MmaFloat.AllAllowed bound (Launch.lane j.thread) (Mma.data (xs j)) table
          (List.range 4) vs ∧ cur.oracle = vs.map (·.toNat) ++ o1 := by
      have hA : Interp.Admitted d j (Step.program (Step.acting (MmaFloat.accept f
          (Launch.lane j.thread) (Mma.data (xs j)) table)) st) (Step.enter j cur) :=
        hadm.1 st d hM.at_.stmt hM.at_.phase hd
      have key : ∀ pout, Interp.Behaves d j (Step.program (Step.acting (MmaFloat.accept f
          (Launch.lane j.thread) (Mma.data (xs j)) table)) st) (Step.enter j cur) pout →
          ∃ (vs : List (BitVec 32)) (o1 : List Nat),
            MmaFloat.AllAllowed bound (Launch.lane j.thread) (Mma.data (xs j)) table
              (List.range 4) vs ∧ cur.oracle = vs.map (·.toNat) ++ o1 := by
        intro pout hbeh
        have h2 := (Step.behaves_program_iff (hM.guard.holds hI.enter) pout).mp hbeh
        obtain ⟨vs, o1, h3, h4⟩ := MmaFloat.behaves_accept_inv f _ _ table hu h2
        exact ⟨vs, o1, hb ▸ h3, h4⟩
      cases hr : Interp.run d j (Step.program (Step.acting (MmaFloat.accept f
          (Launch.lane j.thread) (Mma.data (xs j)) table)) st) (Step.enter j cur) with
      | ok r => exact key (.ok r) ⟨hA, hr⟩
      | error e =>
        cases e with
        | failed e => exact key (.error e) ⟨hA, hr⟩
        | noAnswer =>
          exfalso
          have hth : Step.thread (Step.acting (MmaFloat.accept f (Launch.lane j.thread)
              (Mma.data (xs j)) table)) m j cur = .error .noAnswer := by
            unfold Step.thread
            rw [hM.at_.stmt]
            simp only [hM.at_.phase, ↓reduceIte]
            rw [Interp.exec_eq_run m _ hd, hr]
            rfl
          rw [hth] at hacc'
          cases out <;> cases hacc'
    -- so the step of `j` is the one the law describes, and the others follow
    have ho0 : (Step.enter j cur).oracle = vs.map (·.toNat) ++ o1 := ho1
    have hw : ∀ a ∈ f.d, Interp.Writes d j .b32 a
        ({ Step.enter j cur with oracle := o1 } : Exec) := by
      rw [hM.dst]
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact (hI.enter.withOracle _).writes_reg (hM.dstOk r hr).1 (hM.dstOk r hr).2.1
        (hM.dstOk r hr).2.2
    have hbe := MmaFloat.behaves_accept (s := Step.enter j cur) f (Launch.lane j.thread)
      (Mma.data (xs j)) table hu hb hall ho0 hw
    have hprog : Interp.Behaves d j
        (Step.program (Step.acting (MmaFloat.accept f (Launch.lane j.thread)
          (Mma.data (xs j)) table)) st) (Step.enter j cur)
        (.ok (.next, Interp.setDests j .b32 (rd.map (.reg · none)) vs
          { Step.enter j cur with oracle := o1 })) := by
      rw [Step.behaves_program_iff (hM.guard.holds hI.enter)]
      rw [hM.dst] at hbe
      exact hbe
    obtain ⟨s1, hb1, hin1, hk1⟩ := hI.step_setDests_with hM.at_ _ hprog
    have hth1 : Step.thread (Step.acting (MmaFloat.accept f (Launch.lane j.thread)
        (Mma.data (xs j)) table)) m j cur = .ok s1 := hb1.2
    rw [hth1] at hacc'
    have hne : ∀ k ∈ tl, j ≠ k := fun k hk e => hnd.1 (e ▸ hk)
    obtain ⟨ans', o', hall', ho'⟩ := MmaFloat.accepts_inv (table := table) (bound := bound)
      fr rest xs out tl s1 hnd.2
      (by rw [hk1.launch]; exact hb)
      (fun k hk => (hin k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
      (fun k hk => (hmem k (List.mem_cons_of_mem _ hk)).of_thread? (hk1.others k (hne k hk)))
      (hadm.2 s1 hth1) hacc'
    have ho1' : o1 = (tl.flatMap fun k => (ans' k).map (·.toNat)) ++ o' := hk1.oracle.symm.trans ho'
    obtain ⟨ans, hj, hsame⟩ : ∃ ans : ThreadId → List (BitVec DataType.b32.width),
        ans j = vs ∧ ∀ k ∈ tl, ans k = ans' k :=
      ⟨fun k => if k = j then vs else ans' k, if_pos rfl,
        fun k hk => if_neg fun e => hne k hk e.symm⟩
    refine ⟨ans, o', fun k hk => ?_, ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · rw [hj]; exact hall
      · rw [hsame k hk]; exact hall' k hk
    · have e1 : (tl.flatMap fun k => (ans k).map (·.toNat)) =
          tl.flatMap fun k => (ans' k).map (·.toNat) :=
        flatMap_congr_mem tl fun k hk => by rw [hsame k hk]
      rw [List.flatMap_cons, hj, e1, ho1, ho1', List.append_assoc]
      rfl

/-- **A step of `mma.sync` with half-precision elements.** The 32 threads of the warp of
`id` are each in a call, at the same `mma.sync` (`MmaFloat.Member`), at the same place,
having passed it equally often without executing it (`Step.passes`).
Lane `l` brings `x l`: its four registers of A, its two of B and its four of C. The launch
lists `bound` for the form, or nothing. The oracle begins with four values for each lane,
in the order of the lanes, each a result the bound allows for its element
(`MmaFloat.allowed`), with `o'` after them. Then the step, named by any of them, has
exactly one outcome: a state in which every lane has its four values in its destinations
and is one statement further; the oracle has `o'` left; and the memories, the launch
record and the other threads are as they were (`Step.KeptAll`). What the values are
within, as numbers, is `MmaFloat.allowed_bound`. -/
theorem MmaFloat.step_group {st : LStmt Instructions.Form} {f : MmaFloat.Form}
    {rd : List RegRef} (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (xs ans : ThreadId → List (BitVec DataType.b32.width)) {bound : Option Rat}
    (o' : List Nat)
    (hin : ∀ j ∈ Step.warpOf id, Step.InCall s j (fr j) (rest j))
    (hmem : ∀ j ∈ Step.warpOf id, MmaFloat.Member m s j (fr j) st d f rd (xs j))
    (hplace : ∀ j ∈ Step.warpOf id, (fr j).func = (fr id).func ∧ (fr j).pc = (fr id).pc)
    (hvisit : ∀ j ∈ Step.warpOf id, Step.passes s.machine j ((fr id).func, (fr id).pc) =
      Step.passes s.machine id ((fr id).func, (fr id).pc))
    (x : Nat → List Nat)
    (hx : ∀ j ∈ Step.warpOf id, x (Launch.lane j.thread) = Mma.data (xs j))
    (hb : s.machine.launch.accuracy.lookup MmaFloat.contract = bound)
    (hok : ∀ j ∈ Step.warpOf id, MmaFloat.AllAllowed bound (Launch.lane j.thread)
      (x (Launch.lane j.thread)) (Mma.tableOf x) (List.range 4) (ans j))
    (ho : s.oracle = ((Step.warpOf id).flatMap fun j => (ans j).map (·.toNat)) ++ o') :
    ∃ s', (∀ out, Step.Takes semantics m id s out ↔ out = .ok s') ∧
      (∀ j ∈ Step.warpOf id, Step.InCall s' j
        ((Step.writeRegs (fr j) .b32 rd (ans j)).advance) (rest j)) ∧
      Step.KeptAll (Step.warpOf id) { s with oracle := o' } s' := by
  have hid : id ∈ Step.warpOf id := Step.self_mem_warpOf id
  let ms : List (ThreadId × Collective × List Nat) :=
    (Step.warpOf id).map fun j => (j, MmaFloat.collective f, Mma.data (xs j))
  have hnd : (Step.warpOf id).Nodup :=
    nodup_of_map (fun j : ThreadId => Launch.lane j.thread) _
      (by rw [Step.lanes_warpOf]; exact List.nodup_range)
  let s0 := Step.enter id s
  have hm : Step.meeting? semantics m id s = some (.ok (some ms)) :=
    MmaFloat.meeting_group fr rest xs hin hmem hplace hvisit
  have hbr : Step.brought ms = Mma.tableOf x := Step.brought_warpOf hx
  obtain ⟨s', hacc, hin', hkept⟩ := MmaFloat.accepts_chain (table := Step.brought ms)
    (bound := bound) fr rest xs ans (Step.warpOf id) s0 o' hnd hb
    (fun j hj => (hin j hj).enter)
    (fun j hj => (hmem j hj).of_thread? (Step.thread?_enter _ _))
    (fun j hj => by
      have := hok j hj
      rw [hx j hj, ← hbr] at this
      exact this)
    ho
  exact ⟨s', Step.takes_group hm hacc, hin',
    Step.KeptAll.after (id' := id)
      (Step.kept_enter (id := id) (id' := id) ({ s with oracle := o' } : Exec))
      (Step.thread?_enter _ _) hkept⟩


/-- **Every step of `mma.sync` with half-precision elements was given results within the
bound.** The 32 threads of the warp of `id` are at the `mma.sync` as in `step_group`.
Then wherever the step is taken, with whatever outcome, the oracle began with four values
for each lane, in the order of the lanes, each a result the bound allows for its element.
So `step_group` applies to every step that is taken: nothing is assumed about the answers
of the oracle, which `Step.Takes` holds to the question. -/
theorem MmaFloat.step_group_inv {st : LStmt Instructions.Form} {f : MmaFloat.Form}
    {rd : List RegRef} (fr : ThreadId → Frame) (rest : ThreadId → List Frame)
    (xs : ThreadId → List (BitVec DataType.b32.width)) {bound : Option Rat}
    (hin : ∀ j ∈ Step.warpOf id, Step.InCall s j (fr j) (rest j))
    (hmem : ∀ j ∈ Step.warpOf id, MmaFloat.Member m s j (fr j) st d f rd (xs j))
    (hplace : ∀ j ∈ Step.warpOf id, (fr j).func = (fr id).func ∧ (fr j).pc = (fr id).pc)
    (hvisit : ∀ j ∈ Step.warpOf id, Step.passes s.machine j ((fr id).func, (fr id).pc) =
      Step.passes s.machine id ((fr id).func, (fr id).pc))
    (x : Nat → List Nat)
    (hx : ∀ j ∈ Step.warpOf id, x (Launch.lane j.thread) = Mma.data (xs j))
    (hb : s.machine.launch.accuracy.lookup MmaFloat.contract = bound)
    {out : Except Failure Exec} (ht : Step.Takes semantics m id s out) :
    ∃ (ans : ThreadId → List (BitVec DataType.b32.width)) (o' : List Nat),
      (∀ j ∈ Step.warpOf id, MmaFloat.AllAllowed bound (Launch.lane j.thread)
        (x (Launch.lane j.thread)) (Mma.tableOf x) (List.range 4) (ans j)) ∧
      s.oracle = ((Step.warpOf id).flatMap fun j => (ans j).map (·.toNat)) ++ o' := by
  let ms : List (ThreadId × Collective × List Nat) :=
    (Step.warpOf id).map fun j => (j, MmaFloat.collective f, Mma.data (xs j))
  have hnd : (Step.warpOf id).Nodup :=
    nodup_of_map (fun j : ThreadId => Launch.lane j.thread) _
      (by rw [Step.lanes_warpOf]; exact List.nodup_range)
  have hm : Step.meeting? semantics m id s = some (.ok (some ms)) :=
    MmaFloat.meeting_group fr rest xs hin hmem hplace hvisit
  have hbr : Step.brought ms = Mma.tableOf x := Step.brought_warpOf hx
  have hadm : Step.AcceptsAdmitted m (Step.brought ms) ms (Step.enter id s) := by
    have := ht.2.1
    rw [Step.allowed_eq s (Step.parked_of_meeting? hm), hm] at this
    exact this
  have hacc : Step.accepts m (Step.brought ms) ms (Step.enter id s) = out.mapError .failed := by
    have := ht.2.2
    rw [Step.step_eq s (Step.parked_of_meeting? hm), hm] at this
    exact this
  obtain ⟨ans, o', hall, ho⟩ := MmaFloat.accepts_inv (table := Step.brought ms)
    (bound := bound) fr rest xs out (Step.warpOf id) (Step.enter id s) hnd hb
    (fun j hj => (hin j hj).enter)
    (fun j hj => (hmem j hj).of_thread? (Step.thread?_enter _ _)) hadm hacc
  refine ⟨ans, o', fun j hj => ?_, ho⟩
  have := hall j hj
  rw [hbr, ← hx j hj] at this
  exact this

/-! ## Shared memory, and a barrier -/

/-- **A step of `ld` from shared memory**: the destination register has what the shared
memory of the CTA holds at the address. -/
theorem Ld.step_shared (f : Ld.Form) {r : RegRef} {acc : Access} {a : Nat} {mem : Mem}
    {v : BitVec (8 * (f.t.width / 8))}
    (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.ld f)
    (hdst : f.dst = .reg r none)
    (he : Addr.EvalsTo d id f.space f.entry f.addr s acc a)
    (hs : acc.space = some .shared) (hc : acc.cluster = false) (hv : acc.var = none)
    (hm : s.machine.shared? id.cta = some mem)
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hf : s.machine.mbarFree id .shared a (f.t.width / 8) = true)
    (hl : mem.load a (f.t.width / 8) = .ok v) (hw : Interp.Writes d id f.t f.dst s .wide) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id ((fr.writeReg r (f.t.widen _ (v.setWidth f.t.width))).advance) rest ∧
      Step.Kept id s s' :=
  Ld.step f h hat hg hform hdst he (h.loads_shared hs hc hv hm hlt hf hl) hw

/-- **A step of `st` to shared memory**: the shared memory of the CTA is the memory with
the value stored, and the rest of what `Step.Kept` lists is as it was. -/
theorem St.step_shared (f : St.Form) {acc : Access} {a : Nat} {v : BitVec f.t.width}
    {mem mem' : Mem} (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.st f)
    (hr : Interp.Reads d id f.t f.src s v .wide)
    (he : Addr.EvalsTo d id f.space false f.addr s acc a)
    (hs : acc.space = some .shared) (hc : acc.cluster = false) (hv : acc.var = none)
    (hm : s.machine.shared? id.cta = some mem)
    (hlt : a < 2 ^ s.machine.launch.layout.windows.spaceBits)
    (hf : s.machine.mbarFree id .shared a (f.t.width / 8) = true)
    (hst : mem.store a (f.t.width / 8) (v.setWidth _) = .ok mem') :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧ Step.InCall s' id fr.advance rest ∧
      s'.machine.shared? id.cta = some mem' ∧ Step.Kept id (Step.withShared id mem' s) s' := by
  refine h.step_store_shared hat hs hc hv hm hlt hf hst ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  exact St.behaves_exec (s := Step.enter id s) f hr.enter he.enter
    ((h.enter (id' := id)).stores_shared hs hc hv (by rw [Step.shared?_enter]; exact hm) hlt
      (by simp only [Step.enter, Machine.mbarFree_markStarted]; exact hf) hst)

/-- **A step of `bar.sync`: the thread arrives at the barrier and waits.** The barrier
reads as `a` and the count is `count`, and the arrival has a meaning (`Interp.arrived_ok`
says when). Then the thread is in the same call at the same instruction, in phase 1; it
has the arrival besides those it had; and what `Step.Kept` lists is as it was in the
state with the arrival recorded. The step that later moves it on is the one that
completes the barrier (`Step.takes_release`). -/
theorem Bar.step_arrive (f : Bar.Form) {a : BitVec DataType.u32.width} {count : Option Nat}
    {x : Arrival} {l : List Arrival} (h : Step.InCall s id fr rest) (hat : Step.At m id s st d)
    (hg : Step.GuardHolds d id st.guard s) (hform : st.form = Instructions.Form.bar f)
    (ha : Interp.Reads d id .u32 f.a s a) (hb : Bar.CountIs f d id s count)
    (harr : Step.Arrivals s id l)
    (hok : ∀ th, s.machine.thread? id = some th →
      Interp.arrived id a.toNat count f.aligned true th s.machine =
        .ok { th with arrivals := x :: th.arrivals }) :
    ∃ s', Step.Behaves semantics m id s (.ok s') ∧
      Step.InCall s' id { fr with phase := 1 } rest ∧ Step.Arrivals s' id (x :: l) ∧
      Step.Kept id (Step.arrivedAt id x s) s' := by
  refine h.step_park hat harr ?_
  rw [Step.behaves_program_iff hg.enter, hform]
  refine Bar.behaves_exec f h.enter ha.enter hb.enter fun th hth => ?_
  rw [Step.thread?_enter] at hth
  exact (Step.arrived_markStarted _ _ _ _ _ _ _ _).trans (hok th hth)

end Instructions

end PTX
