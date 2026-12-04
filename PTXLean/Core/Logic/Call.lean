module

public import PTXLean.Core.Logic.Step

/-!
# Logic: calls and returns

A `call` instruction only asks the kernel for a call, and a `ret` for a return; the
kernel makes both (`Step/Call.lean`). So the law of the instruction is short
(`Instructions/Call.lean`, `Instructions/Ret.lean`), and what a step of one of them does
is said here, once for every instruction set.

* `Step.behaves_call` and `Step.behaves_ret`: the step has exactly one outcome, the
  thread as the kernel's call or return leaves it. For a call the answers of the oracle
  that are left are part of the outcome: the kernel asks it where the frame variables of
  the callee are and what they hold.
* `Step.call_eq` and `Step.call_ok`: a call is made exactly if the thread is in a call,
  the function has a body, the call matches it (`Call.fits`), the arguments can be read,
  the oracle's answer is the regions of the frame variables, those regions can be
  allocated, and the parameters can be written. `Step.ret_eq` and `Step.ret_ok` say the
  same for a return to a caller. The conditions are run equations of the parts of the
  kernel (`argValues`, `askFrame`, `Thread.push`, `setParams`; `paramValue`, `setDests`),
  so on a concrete program they are evaluated, and in general each has its own lemmas.
* Where the thread is afterwards. After a call: in a new frame for the function, at its
  first instruction, above the frame of the caller, which is as it was except that it
  remembers where the results go (`Step.call_frames`); so the thread is about to execute
  the first instruction of the function (`Step.at_callee`). After a return: the frame of
  the callee is gone and the caller is at the instruction after its `call`
  (`Step.ret_frames`, `Step.at_return`).
* Values in registers. After a call a register parameter holds the value passed for it,
  if no later parameter is a register with the same number (`Step.call_readReg`; for a
  register that is passed, `Step.call_readReg_reg`: it holds the bits that register
  held). The parameters of a linked function are different registers, but the kernel
  takes any list, and with the same register twice the last value stays; so the
  condition is part of the law. Underneath: the kernel writes the parameters in order
  (`Step.setParams_cons_reg`), and what a register holds at the end is
  `Step.readReg_setParams`. For the two returns a valid module has with registers the
  thread afterwards is written out: `Step.ret_none` for a function that returns nothing,
  `Step.ret_reg` for one that returns a register into a register.
* `Step.SameCall`: passing values changes registers and local memory and nothing else of
  a thread; it stays in the same call at the same position, and a thread that has ended
  is in the same call only as one that has ended.

Not here: what a `.param` variable of the callee holds after the call, and what one of
the caller holds after the return, as loads see it (the kernel copies the bytes, and
`argValues` and `setParams` say so, but there is no law yet that joins them to `Loads`);
what holds from a call to its return, which is a statement about several steps (`Run`).
-/

@[expose] public section

namespace PTX

universe u

namespace Step

variable {Form : Type u} {sem : Semantics Form} {m : LModule Form} {id : ThreadId} {d : Decls}

/-! ## The same call -/

/-- `t'` is in the same call as `t`, at the same position: the callers are the same, and
the current call is of the same function, at the same instruction and in the same phase,
with its variables in the same places and the same destinations for the results of a call
it waits for. Registers, local memory and the carry flag can differ. A thread that has
ended is in the same call only as one that has ended (`done`): without that, the other two
conditions would hold between an ended thread and any thread with one call. -/
structure SameCall (t t' : Thread) : Prop where
  done : t'.done = t.done
  tail : t'.frames.tail = t.frames.tail
  top  : ∀ fr, t.top? = some fr → ∃ fr', t'.top? = some fr' ∧ fr'.func = fr.func ∧
    fr'.pc = fr.pc ∧ fr'.phase = fr.phase ∧ fr'.places = fr.places ∧ fr'.rets = fr.rets

theorem SameCall.refl (t : Thread) : SameCall t t :=
  ⟨rfl, rfl, fun fr h => ⟨fr, h, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- An ended thread is in the same call as no running one. -/
theorem SameCall.frames_eq_nil {t t' : Thread} (h : SameCall t t') (ht : t.frames = []) :
    t'.frames = [] := by
  have hd := h.done
  simp only [Thread.done, ht, List.isEmpty_nil, List.isEmpty_iff] at hd
  exact hd

theorem SameCall.trans {t t' t'' : Thread} (h : SameCall t t') (h' : SameCall t' t'') :
    SameCall t t'' := by
  refine ⟨h'.done.trans h.done, h'.tail.trans h.tail, fun fr hfr => ?_⟩
  obtain ⟨fr1, h1, a1, a2, a3, a4, a5⟩ := h.top fr hfr
  obtain ⟨fr2, h2, b1, b2, b3, b4, b5⟩ := h'.top fr1 h1
  exact ⟨fr2, h2, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem SameCall.writeReg (t : Thread) (r : RegRef) (v : BitVec r.type.width) :
    SameCall t (t.writeReg r v) := by
  refine ⟨Thread.done_modifyTop _ _, Thread.tail_modifyTop _ _, fun fr hfr => ?_⟩
  exact ⟨fr.writeReg r v, by rw [Thread.writeReg, Thread.top?_modifyTop, hfr]; rfl,
    Frame.func_writeReg _ _ _, Frame.pc_writeReg _ _ _, Frame.phase_writeReg _ _ _,
    Frame.places_writeReg _ _ _, Frame.rets_writeReg _ _ _⟩

theorem SameCall.withLocal (t : Thread) (mem : Mem) : SameCall t { t with «local» := mem } :=
  ⟨rfl, rfl, fun fr h => ⟨fr, h, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem setVar_sameCall {t t' : Thread} {fr : Frame} {v : VarRef} {x : Nat}
    (h : setVar t fr v x = .ok t') : SameCall t t' := by
  unfold setVar at h
  split at h
  · cases h
  · split at h
    · cases h; exact SameCall.withLocal _ _
    · cases h

theorem setParam_sameCall {t t' : Thread} {p : ParamRef} {x : Nat}
    (h : setParam t p x = .ok t') : SameCall t t' := by
  unfold setParam at h
  split at h
  · cases h; exact SameCall.writeReg _ _ _
  · exact setVar_sameCall h
  · cases h

theorem setDest_sameCall {t t' : Thread} {dst : RetDest} {x : Nat}
    (h : setDest t dst x = .ok t') : SameCall t t' := by
  unfold setDest at h
  split at h
  · cases h; exact SameCall.writeReg _ _ _
  · exact setVar_sameCall h
  · cases h

theorem setParams_sameCall : ∀ (ps : List ParamRef) (vals : List Nat) {t t' : Thread},
    setParams t ps vals = .ok t' → SameCall t t'
  | [], _, t, t', h => by cases h; exact SameCall.refl _
  | _ :: _, [], t, t', h => by cases h; exact SameCall.refl _
  | p :: ps, x :: vals, t, t', h => by
    simp only [setParams, List.zip_cons_cons, List.foldlM_cons] at h
    cases h1 : setParam t p x with
    | error e => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      exact (setParam_sameCall h1).trans (setParams_sameCall ps vals h)

theorem setDests_sameCall : ∀ (ds : List RetDest) (vals : List Nat) {t t' : Thread},
    setDests t ds vals = .ok t' → SameCall t t'
  | [], _, t, t', h => by cases h; exact SameCall.refl _
  | _ :: _, [], t, t', h => by cases h; exact SameCall.refl _
  | p :: ps, x :: vals, t, t', h => by
    simp only [setDests, List.zip_cons_cons, List.foldlM_cons] at h
    cases h1 : setDest t p x with
    | error e => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      exact (setDest_sameCall h1).trans (setDests_sameCall ps vals h)

/-! ## What a call needs, and what it gives -/

/-- **A call is made** if the thread is in a call, the function has a body, the call
matches it, the arguments can be read, the oracle answers with regions for the frame
variables that can be allocated, and the parameters can be written. The thread is then as
writing the parameters left it, and the oracle has the answers that the question about the
frame left. -/
theorem call_eq {w : Windows} {t t1 t2 : Thread} {c : Call} {o o' : List Nat} {fr : Frame}
    {f : LFunction Form} {vals : List Nat} {rs : List (Option Region)}
    (htop : t.top? = some fr) (hf : m.funcs[c.func]? = some f) (hbody : f.body.isSome = true)
    (hfits : c.fits m fr.func = true)
    (hargs : argValues f t fr c.args = .ok vals)
    (hask : askFrame f w f.vars.zipIdx o = .ok (rs, o'))
    (hpush : (t.modifyTop fun fr => { fr with rets := c.rets }).push m c.func w rs = some t1)
    (hset : setParams t1 f.params vals = .ok t2) :
    call m w t c o = .ok (t2, o') := by
  have hb : f.body.isNone = false := by cases hfb : f.body <;> simp_all
  unfold call
  simp only [htop, hf, hb, hfits, hargs, hask, hpush, hset, Except.bind, Except.map,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true]

/-- What a call that is made needed. -/
theorem call_ok {w : Windows} {t t' : Thread} {c : Call} {o o' : List Nat}
    (h : call m w t c o = .ok (t', o')) :
    ∃ fr f vals rs t1, t.top? = some fr ∧ m.funcs[c.func]? = some f ∧ f.body.isSome = true ∧
      c.fits m fr.func = true ∧ argValues f t fr c.args = .ok vals ∧
      askFrame f w f.vars.zipIdx o = .ok (rs, o') ∧
      (t.modifyTop fun fr => { fr with rets := c.rets }).push m c.func w rs = some t1 ∧
      setParams t1 f.params vals = .ok t' := by
  unfold call at h
  split at h
  · cases h
  · cases h
  · next fr f htop hf =>
    split at h
    · cases h
    · next hb =>
      split at h
      · cases h
      · next hfit =>
        simp only [Except.bind] at h
        split at h
        · cases h
        · next vals hv =>
          cases ha : askFrame f w f.vars.zipIdx o with
          | error e => rw [ha] at h; cases h
          | ok r =>
            obtain ⟨rs, o1⟩ := r
            rw [ha] at h
            simp only at h
            split at h
            · cases h
            · next t1 hp =>
              cases hs : setParams t1 f.params vals with
              | error e => rw [hs] at h; cases h
              | ok t2 =>
                rw [hs] at h
                simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨fr, f, vals, rs, t1, htop, hf, by cases hfb : f.body <;> simp_all,
                  by simpa using hfit, hv, ha, hp, hs⟩

/-- **Where a thread is after a call.** -/
theorem call_frames {w : Windows} {t t' : Thread} {c : Call} {o o' : List Nat}
    (h : call m w t c o = .ok (t', o')) :
    ∃ fr rest callee, t.frames = fr :: rest ∧
      t'.frames = callee :: { fr with rets := c.rets } :: rest ∧
      callee.func = c.func ∧ callee.pc = 0 ∧ callee.phase = 0 := by
  obtain ⟨fr, f, vals, rs, t1, htop, hf, hb, hfit, hv, ha, hp, hs⟩ := call_ok h
  obtain ⟨rest, hfr⟩ : ∃ rest, t.frames = fr :: rest := ⟨_, Thread.frames_of_top? htop⟩
  have h1 := (Thread.push_eq hp).1
  have hsc := setParams_sameCall _ _ hs
  obtain ⟨callee, hc, e1, e2, e3, -, -⟩ := hsc.top (Frame.new c.func rs) (by simp [Thread.top?, h1])
  refine ⟨fr, rest, callee, hfr, ?_, e1, e2, e3⟩
  rw [Thread.frames_of_top? hc, hsc.tail, h1, List.tail_cons]
  unfold Thread.modifyTop
  rw [hfr]

/-! ## What a return needs, and what it gives -/

/-- The thread with its current call ended: the frame gone, its variables freed, no
carry. -/
def popped (t : Thread) (callee caller : Frame) (rest : List Frame) : Thread :=
  { t with frames := caller :: rest, «local» := Thread.freeAll t.local callee.bases,
           carry := none }

/-- **A return to a caller is made** if the function of the callee is one of the module
that does not say `.noreturn`,
with as many return values as the call wanted, the return values can be read in the
callee, and they can be written where the call wanted them once the frame of the callee is
gone. The caller then goes on after its `call`. -/
theorem ret_eq {t t2 : Thread} {callee caller : Frame} {rest : List Frame}
    {f : LFunction Form} {vals : List Nat}
    (hfr : t.frames = callee :: caller :: rest) (hf : m.funcs[callee.func]? = some f)
    (hnr : f.tuning.any (·.name == "noreturn") = false)
    (hlen : f.ret.length = caller.rets.length)
    (hvals : f.ret.mapM (paramValue t callee) = .ok vals)
    (hset : setDests (popped t callee caller rest) caller.rets vals = .ok t2) :
    ret m t = .ok (t2.modifyTop fun fr => { fr.advance with rets := [] }) := by
  unfold popped at hset
  unfold ret
  simp only [hfr, hf, hnr, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvals,
    Except.bind, Thread.pop, hset, Except.map]

/-- What a return to a caller needed. -/
theorem ret_ok {t t' : Thread} {callee caller : Frame} {rest : List Frame}
    (hfr : t.frames = callee :: caller :: rest) (h : ret m t = .ok t') :
    ∃ f vals t2, m.funcs[callee.func]? = some f ∧ f.ret.length = caller.rets.length ∧
      f.ret.mapM (paramValue t callee) = .ok vals ∧
      setDests (popped t callee caller rest) caller.rets vals = .ok t2 ∧
      t' = t2.modifyTop fun fr => { fr.advance with rets := [] } := by
  unfold ret at h
  rw [hfr] at h
  simp only at h
  cases hf : m.funcs[callee.func]? with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      next hlen =>
      simp only [Except.bind] at h
      cases hv : f.ret.mapM (paramValue t callee) with
      | error e => rw [hv] at h; cases h
      | ok vals =>
        rw [hv] at h
        simp only [Thread.pop, hfr] at h
        cases hs : setDests (popped t callee caller rest) caller.rets vals with
        | error e => unfold popped at hs; rw [hs] at h; cases h
        | ok t2 =>
          have hs0 := hs
          unfold popped at hs
          rw [hs] at h
          simp only [Except.map, Except.ok.injEq] at h
          exact ⟨f, vals, t2, rfl, by simpa using hlen, hv, hs0, h.symm⟩

/-- **Where a thread is after a return**: at the instruction after the `call`. -/
theorem ret_frames {t t' : Thread} {callee caller : Frame} {rest : List Frame}
    (hfr : t.frames = callee :: caller :: rest) (h : ret m t = .ok t') :
    ∃ fr, t'.frames = fr :: rest ∧ fr.func = caller.func ∧ fr.pc = caller.pc + 1 ∧
      fr.phase = 0 ∧ fr.places = caller.places ∧ fr.rets = [] := by
  obtain ⟨f, vals, t2, hf, hlen, hv, hs, rfl⟩ := ret_ok hfr h
  have hsc := setDests_sameCall _ _ hs
  obtain ⟨fr2, h2, e1, e2, e3, e4, e5⟩ := hsc.top caller rfl
  have ht2 : t2.frames = fr2 :: rest := by rw [Thread.frames_of_top? h2, hsc.tail]; rfl
  refine ⟨{ fr2.advance with rets := [] }, ?_, e1, ?_, rfl, e4, rfl⟩
  · unfold Thread.modifyTop; rw [ht2]
  · show fr2.pc + 1 = caller.pc + 1
    rw [e2]

/-! ## Values in registers -/

@[simp] theorem setParams_nil (t : Thread) (vals : List Nat) : setParams t [] vals = .ok t := rfl

/-- A register parameter is written with the value passed for it, and then the others
are written. What the register holds at the end is `readReg_setParams`. -/
@[simp] theorem setParams_cons_reg (t : Thread) (r : RegRef) (ps : List ParamRef) (x : Nat)
    (vals : List Nat) :
    setParams t (.reg r :: ps) (x :: vals) = setParams (t.writeReg r (BitVec.ofNat _ x)) ps vals :=
  rfl

/-- Writing a parameter leaves a register as it was, unless the parameter is a register
with the same number. -/
theorem readReg_setParam {t t' : Thread} {p : ParamRef} {x : Nat} (h : setParam t p x = .ok t')
    {r : RegRef} (hne : ∀ r', p = .reg r' → r'.id ≠ r.id) : t'.readReg r = t.readReg r := by
  cases p with
  | reg r' =>
    have e : t' = t.writeReg r' (BitVec.ofNat _ x) := by cases h; rfl
    rw [e]
    exact Thread.readReg_writeReg_of_ne _ _ _ _ (hne r' rfl)
  | var v =>
    cases htop : t.top? with
    | none => simp only [setParam, htop] at h; cases h
    | some fr =>
      simp only [setParam, htop] at h
      unfold setVar at h
      split at h
      · cases h
      · split at h
        · cases h; rfl
        · cases h

/-- Writing parameters leaves a register as it was, if none of them is a register with the
same number. -/
theorem readReg_setParams_of_ne : ∀ (ps : List ParamRef) (vals : List Nat) {t t' : Thread},
    setParams t ps vals = .ok t' → ∀ {r : RegRef}, (∀ r', .reg r' ∈ ps → r'.id ≠ r.id) →
    t'.readReg r = t.readReg r
  | [], _, t, t', h, r, _ => by cases h; rfl
  | _ :: _, [], t, t', h, r, _ => by cases h; rfl
  | p :: ps, x :: vals, t, t', h, r, hne => by
    simp only [setParams, List.zip_cons_cons, List.foldlM_cons] at h
    cases h1 : setParam t p x with
    | error e => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      rw [readReg_setParams_of_ne ps vals h (fun r' hr' => hne r' (List.mem_cons_of_mem _ hr')),
        readReg_setParam h1 (fun r' e => hne r' (e ▸ List.mem_cons_self))]

/-- **A register parameter holds the value passed for it once all parameters are
written**, if no later parameter is a register with the same number. The condition is
needed: the values 21 and 42 written to the parameters `[r, r]` leave 42 in `r`. The
parameters of a linked function are different registers. -/
theorem readReg_setParams : ∀ (ps : List ParamRef) (vals : List Nat) {t t' : Thread},
    setParams t ps vals = .ok t' → t.done = false → ∀ {i : Nat} {r : RegRef} {x : Nat},
    ps[i]? = some (.reg r) → vals[i]? = some x →
    (∀ j r', i < j → ps[j]? = some (.reg r') → r'.id ≠ r.id) → 0 < r.type.base.width →
    t'.readReg r = some (BitVec.ofNat _ x)
  | [], _, _, _, _, _, i, _, _, hi, _, _, _ => by simp at hi
  | _ :: _, [], _, _, _, _, i, _, _, _, hx, _, _ => by simp at hx
  | p :: ps, x0 :: vals, t, t', h, hd, i, r, x, hi, hx, hl, hw => by
    simp only [setParams, List.zip_cons_cons, List.foldlM_cons] at h
    cases h1 : setParam t p x0 with
    | error e => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
        subst hi; subst hx
        have e1 : t1 = t.writeReg r (BitVec.ofNat _ x0) := by cases h1; rfl
        rw [readReg_setParams_of_ne ps vals h (r := r) (fun r' hr' => by
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hr'
          exact hl (k + 1) r' (Nat.succ_pos k) (by simpa using hk)), e1]
        exact Thread.readReg_writeReg_same _ _ _ hw hd
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi hx
        exact readReg_setParams ps vals h ((setParam_sameCall h1).done.trans hd) hi hx
          (fun j r' hj hr' => hl (j + 1) r' (Nat.succ_lt_succ hj) (by simpa using hr')) hw

/-- What `mapM` gives at a position is what the function gives for the element there. -/
theorem mapM_getElem? {α β : Type} {g : α → Except Stop β} : ∀ {l : List α} {out : List β},
    l.mapM g = .ok out → ∀ {i : Nat} {a : α}, l[i]? = some a →
    ∃ b, out[i]? = some b ∧ g a = .ok b
  | [], _, _, i, _, hi => by simp at hi
  | a0 :: l, out, h, i, a, hi => by
    rw [List.mapM_cons] at h
    cases h0 : g a0 with
    | error e => simp [h0, bind, Except.bind] at h
    | ok b0 =>
      cases hl : l.mapM g with
      | error e => simp [h0, hl, bind, Except.bind] at h
      | ok bs =>
        simp only [h0, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨b0, rfl, h0⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact mapM_getElem? hl hi

/-- The value a call passes at a position is the argument there, read for the parameter
there. -/
theorem argValues_getElem? {f : LFunction Form} {t : Thread} {fr : Frame} {args : List Arg}
    {vals : List Nat} (h : argValues f t fr args = .ok vals) {i : Nat} {p : ParamRef} {a : Arg}
    (hp : f.params[i]? = some p) (ha : args[i]? = some a) :
    ∃ sh x, f.shape? p = some sh ∧ argValue t fr sh a = .ok x ∧ vals[i]? = some x := by
  obtain ⟨x, hx, hg⟩ := mapM_getElem? (i := i) (a := (p, a)) h
    (by simp [List.getElem?_zip_eq_some, hp, ha])
  cases hs : f.shape? p with
  | none => simp [hs] at hg; cases hg
  | some sh => exact ⟨sh, x, rfl, by simpa [hs] using hg, hx⟩

@[simp] theorem setDests_nil (t : Thread) (vals : List Nat) : setDests t [] vals = .ok t := rfl

/-- A register that takes a return value is written with it. -/
@[simp] theorem setDests_cons_reg (t : Thread) (r : RegRef) (ds : List RetDest) (x : Nat)
    (vals : List Nat) :
    setDests t (.reg r :: ds) (x :: vals) = setDests (t.writeReg r (BitVec.ofNat _ x)) ds vals :=
  rfl

/-- **A return that brings nothing back.** -/
theorem ret_none {t : Thread} {callee caller : Frame} {rest : List Frame} {f : LFunction Form}
    (hfr : t.frames = callee :: caller :: rest) (hf : m.funcs[callee.func]? = some f)
    (hnr : f.tuning.any (·.name == "noreturn") = false)
    (hret : f.ret = []) (hdst : caller.rets = []) :
    ret m t = .ok (popped t callee { caller.advance with rets := [] } rest) := by
  rw [ret_eq hfr hf hnr (by simp [hret, hdst]) (vals := []) (by rw [hret]; rfl)
    (t2 := popped t callee caller rest) (by rw [hdst]; rfl)]
  rfl

/-- **A return that brings back one value in a register**, to a register. The register of
the caller holds the bits the register of the callee held. -/
theorem ret_reg {t : Thread} {callee caller : Frame} {rest : List Frame} {f : LFunction Form}
    {p dst : RegRef} {v : BitVec p.type.width}
    (hfr : t.frames = callee :: caller :: rest) (hf : m.funcs[callee.func]? = some f)
    (hnr : f.tuning.any (·.name == "noreturn") = false)
    (hret : f.ret = [.reg p]) (hdst : caller.rets = [.reg dst])
    (hv : callee.readReg p = some v) :
    ret m t = .ok (popped t callee
      { (caller.writeReg dst (BitVec.ofNat _ v.toNat)).advance with rets := [] } rest) := by
  rw [ret_eq hfr hf hnr (by simp [hret, hdst]) (vals := [v.toNat])
    (by rw [hret]; simp [List.mapM_cons, paramValue, regValue, hv, pure, Except.pure, bind, Except.bind])
    (t2 := popped t callee (caller.writeReg dst (BitVec.ofNat _ v.toNat)) rest)
    (by rw [hdst]; rfl)]
  rfl

/-- **After a call, a register parameter holds the value passed for it**, if no later
parameter is a register with the same number. -/
theorem call_readReg {w : Windows} {t t' : Thread} {c : Call} {o o' : List Nat}
    (h : call m w t c o = .ok (t', o')) {f : LFunction Form} (hf : m.funcs[c.func]? = some f)
    {fr : Frame} (htop : t.top? = some fr) {vals : List Nat}
    (hargs : argValues f t fr c.args = .ok vals) {i : Nat} {r : RegRef} {x : Nat}
    (hi : f.params[i]? = some (.reg r)) (hx : vals[i]? = some x)
    (hl : ∀ j r', i < j → f.params[j]? = some (.reg r') → r'.id ≠ r.id)
    (hw : 0 < r.type.base.width) : t'.readReg r = some (BitVec.ofNat _ x) := by
  obtain ⟨fr', f', vals', rs, t1, htop', hf', -, -, hv', -, hp, hs⟩ := call_ok h
  obtain rfl : f' = f := Option.some.inj (hf'.symm.trans hf)
  obtain rfl : fr' = fr := Option.some.inj (htop'.symm.trans htop)
  obtain rfl : vals' = vals := Except.ok.inj (hv'.symm.trans hargs)
  have hd : t1.done = false := by simp [Thread.done, (Thread.push_eq hp).1]
  exact readReg_setParams _ _ hs hd hi hx hl hw

/-- **After a call, a register parameter holds the bits of the register passed for it.** -/
theorem call_readReg_reg {w : Windows} {t t' : Thread} {c : Call} {o o' : List Nat}
    (h : call m w t c o = .ok (t', o')) {f : LFunction Form} (hf : m.funcs[c.func]? = some f)
    {fr : Frame} (htop : t.top? = some fr) {i : Nat} {r a : RegRef} {v : BitVec a.type.width}
    (hi : f.params[i]? = some (.reg r)) (ha : c.args[i]? = some (.reg a))
    (hv : fr.readReg a = some v)
    (hl : ∀ j r', i < j → f.params[j]? = some (.reg r') → r'.id ≠ r.id)
    (hw : 0 < r.type.base.width) : t'.readReg r = some (BitVec.ofNat _ v.toNat) := by
  obtain ⟨fr', f', vals, rs, t1, htop', hf', -, -, hargs, -, -, -⟩ := call_ok h
  obtain rfl : f' = f := Option.some.inj (hf'.symm.trans hf)
  obtain rfl : fr' = fr := Option.some.inj (htop'.symm.trans htop)
  obtain ⟨sh, x, -, hx, hvx⟩ := argValues_getElem? hargs hi ha
  have e : x = v.toNat := by
    simp only [argValue, regValue, hv, Except.ok.injEq] at hx
    exact hx.symm
  subst e
  exact call_readReg h hf htop hargs hi hvx hl hw

/-! ## The steps -/

/-- A thread whose current call is at an instruction is about to execute it. -/
theorem at_of_frames {s : Exec} {t : Thread} {fr : Frame} {rest : List Frame}
    (ht : s.machine.thread? id = some t) (hfr : t.frames = fr :: rest) (hph : fr.phase = 0)
    {f : LFunction Form} (hf : m.funcs[fr.func]? = some f) {body : List (LStmt Form)}
    (hb : f.body = some body) {st : LStmt Form} (hst : body[fr.pc]? = some st) :
    At m id s st (Decls.of m f st.config) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stmt?, ht, Thread.stmt?, Thread.top?, hfr, hf, hb, hst]
  · simp [phase, ht, Thread.top?, hfr, hph]
  · simp [Interp.decls?, ht, Thread.top?, hfr, hf, hb, hst]

theorem thread?_setThread {s : Exec} {t t' : Thread} (ht : Interp.thread id s = .ok t)
    (o : List Nat) :
    ({ Interp.setThread id t' s with oracle := o } : Exec).machine.thread? id = some t' :=
  Machine.thread?_setThread_same _ _ _ (by rw [(Interp.thread?_of_thread ht).1]; rfl)

/-- **A step of a call.** If the program of the instruction asks for the call `c`, and the
kernel makes it for the thread with the answers the oracle has, the step ends with the
thread in the callee and the answers that are left. -/
theorem behaves_call {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {c : Call} {s1 : Exec} {t t' : Thread} {o' : List Nat}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.call c, s1)))
    (ht : Interp.thread id s1 = .ok t)
    (hc : call m s1.machine.launch.layout.windows t c s1.oracle = .ok (t', o'))
    (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok { Interp.setThread id t' s1 with oracle := o' } :=
  behaves_iff hat hp ht hc out

/-- **After the step of a call the thread is about to execute the first instruction of
the function.** -/
theorem at_callee {s1 : Exec} {t t' : Thread} {c : Call} {w : Windows} {o o' : List Nat}
    (ht : Interp.thread id s1 = .ok t) (hc : call m w t c o = .ok (t', o'))
    {f : LFunction Form} (hf : m.funcs[c.func]? = some f) {body : List (LStmt Form)}
    (hb : f.body = some body) {st0 : LStmt Form} (h0 : body[0]? = some st0) :
    At m id { Interp.setThread id t' s1 with oracle := o' } st0
      (Decls.of m f st0.config) := by
  obtain ⟨fr, rest, callee, -, hfr', e1, e2, e3⟩ := call_frames hc
  exact at_of_frames (thread?_setThread ht o') hfr' e3 (by rw [e1]; exact hf) hb
    (by rw [e2]; exact h0)

/-- **A step of a `ret` in a function that was called.** -/
theorem behaves_ret {s : Exec} {st : LStmt Form} {d : Decls} (hat : At m id s st d)
    {s1 : Exec} {t t' : Thread}
    (hp : Interp.Behaves d id (program sem st) (enter id s) (.ok (.ret, s1)))
    (ht : Interp.thread id s1 = .ok t) (hr : ret m t = .ok t') (out : Except Failure Exec) :
    Behaves sem m id s out ↔ out = .ok (Interp.setThread id t' s1) :=
  behaves_iff hat hp ht (by simp [control, hr, Except.map]) out

/-- **After the step of a `ret` the thread is about to execute the instruction after the
`call`.** -/
theorem at_return {s1 : Exec} {t t' : Thread} {callee caller : Frame} {rest : List Frame}
    (ht : Interp.thread id s1 = .ok t) (hfr : t.frames = callee :: caller :: rest)
    (hr : ret m t = .ok t') {f : LFunction Form} (hf : m.funcs[caller.func]? = some f)
    {body : List (LStmt Form)} (hb : f.body = some body) {st : LStmt Form}
    (hst : body[caller.pc + 1]? = some st) :
    At m id (Interp.setThread id t' s1) st (Decls.of m f st.config) := by
  obtain ⟨fr, hfr', e1, e2, e3, -, -⟩ := ret_frames hfr hr
  exact at_of_frames (thread?_setThread ht s1.oracle) hfr' e3 (by rw [e1]; exact hf) hb
    (by rw [e2]; exact hst)

end Step

end PTX
