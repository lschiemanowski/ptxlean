module

public import PTXLean.Core.Thread.Basic
public import PTXLean.Core.Types
public import PTXLean.Core.Memory

/-!
# Threads: laws

What clients may assume about registers:

* `Frame.readComp_writeComp_same`, `Frame.readComp_writeComp_of_ne`: a component that was
  written holds that value, and no other component changes.
* `Frame.readReg_writeReg_same`, `Frame.readReg_writeReg_of_ne`: the same for whole
  registers.
* `Frame.readComp_writeReg`, `Frame.readComp_of_readReg`: a register is its components.
* `Frame.readComp_new`: in a call that has just begun, no register has a value.
* `Frame.readReg_jump`, `Frame.readReg_advance` and the others on `jump` and `advance`:
  going to another instruction changes the position and nothing else.

About frame variables:

* `Frame.isSome_addr?_of_placesNamed`: a variable the function names has an address, if
  the regions of the call give storage to the named variables.
* `Frame.addr?_new_none`: a variable without a region has no address.
* `Frame.none_of_fits`: a variable that does not live in the frame is given no region.
* `Frame.addr?_writeReg`, `Frame.addr?_advance`: writing a register and going on move no
  variable.

The same hold for the registers of the call a thread is executing (`Thread.readReg` and
the others), as long as the thread has not exited.

And about calls:

* `Thread.top?_push`: a call begins with a new frame.
* `Thread.fits_of_push`: it begins only with regions that fit the function.
* `Thread.frames_push`, `Thread.readBytes_push`: it leaves the frames of the callers as
  they are, and what their local memory holds.
* `Thread.pop_push`: a call that returns at once leaves the thread as it was, except that
  the carry flag has no value.
* `Thread.regions_pop`: a return frees the variables of the frame and nothing else.
* `Thread.carry_push`, `Thread.carry_pop`: the carry flag has no value after a call begins
  or returns (9.7.2).
* `Thread.wellFormed_push`, `Thread.wellFormed_pop`: local memory stays well formed.
-/

@[expose] public section

namespace PTX

universe u

namespace RegFile

theorem lookup_put_same (k : Nat × Nat) (v : Nat) (l : List ((Nat × Nat) × Nat)) :
    (put k v l).lookup k = some v := by
  induction l with
  | nil => simp [put]
  | cons e l ih =>
    obtain ⟨k', v'⟩ := e
    by_cases h : k = k'
    · subst h; simp [put]
    · have hb : (k == k') = false := by simpa using h
      simp [put, List.lookup, hb, ih]

theorem lookup_put_of_ne (k k' : Nat × Nat) (v : Nat) (l : List ((Nat × Nat) × Nat))
    (h : k ≠ k') : (put k v l).lookup k' = l.lookup k' := by
  have hb : (k' == k) = false := by simpa using Ne.symm h
  induction l with
  | nil => simp [put, List.lookup, hb]
  | cons e l ih =>
    obtain ⟨k'', v''⟩ := e
    by_cases h1 : k = k''
    · subst h1; simp [put, List.lookup, hb]
    · have hb1 : (k == k'') = false := by simpa using h1
      by_cases h2 : k' = k''
      · subst h2; simp [put, List.lookup, hb1]
      · have hb2 : (k' == k'') = false := by simpa using h2
        simp [put, List.lookup, hb1, hb2, ih]

theorem get_set_same (f : RegFile) (reg comp v : Nat) : (f.set reg comp v).get reg comp = some v :=
  lookup_put_same _ _ _

theorem get_set_of_ne (f : RegFile) (reg comp reg' comp' v : Nat)
    (h : reg ≠ reg' ∨ comp ≠ comp') : (f.set reg comp v).get reg' comp' = f.get reg' comp' :=
  lookup_put_of_ne _ _ _ _ (by intro e; cases e; omega)

end RegFile

namespace Frame

/-! ## Registers of a frame -/

@[simp] theorem func_writeComp (f : Frame) (r : RegRef) (i : Nat) (v : BitVec r.type.base.width) :
    (f.writeComp r i v).func = f.func := rfl

@[simp] theorem pc_writeComp (f : Frame) (r : RegRef) (i : Nat) (v : BitVec r.type.base.width) :
    (f.writeComp r i v).pc = f.pc := rfl

@[simp] theorem phase_writeComp (f : Frame) (r : RegRef) (i : Nat) (v : BitVec r.type.base.width) :
    (f.writeComp r i v).phase = f.phase := rfl

@[simp] theorem places_writeComp (f : Frame) (r : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) : (f.writeComp r i v).places = f.places := rfl

theorem readComp_writeComp_same (f : Frame) (r : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) : (f.writeComp r i v).readComp r i = some v := by
  simp [readComp, writeComp, RegFile.get_set_same]

theorem readComp_writeComp_of_ne (f : Frame) (r s : RegRef) (i j : Nat)
    (v : BitVec r.type.base.width) (h : r.id ≠ s.id ∨ i ≠ j) :
    (f.writeComp r i v).readComp s j = f.readComp s j := by
  simp [readComp, writeComp, RegFile.get_set_of_ne _ _ _ _ _ _ h]

/-- What a run of component writes leaves in the register file. -/
private theorem get_foldl (r : RegRef) (g : Nat → BitVec r.type.base.width) (l : List Nat) :
    ∀ (f : Frame) (id j : Nat),
      (l.foldl (fun f i => f.writeComp r i (g i)) f).regs.get id j =
        if id = r.id ∧ j ∈ l then some (g j).toNat else f.regs.get id j := by
  induction l with
  | nil => intro f id j; simp
  | cons a l ih =>
    intro f id j
    rw [List.foldl_cons, ih]
    by_cases h1 : id = r.id ∧ j ∈ l
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : id = r.id ∧ j = a
      · obtain ⟨rfl, rfl⟩ := h2
        simp [writeComp, RegFile.get_set_same]
      · have h3 : ¬ (id = r.id ∧ j ∈ a :: l) := by
          intro ⟨e, hm⟩
          rcases List.mem_cons.mp hm with hm | hm
          · exact h2 ⟨e, hm⟩
          · exact h1 ⟨e, hm⟩
        simp only [h3, ↓reduceIte]
        exact RegFile.get_set_of_ne _ _ _ _ _ _ (by omega)

private theorem get_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) (id j : Nat) :
    (f.writeReg r v).regs.get id j =
      if id = r.id ∧ j < r.type.len then some (r.type.component v j).toNat
      else f.regs.get id j := by
  simp [writeReg, get_foldl]

@[simp] theorem func_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) :
    (f.writeReg r v).func = f.func := by
  unfold writeReg
  generalize List.range r.type.len = l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

@[simp] theorem pc_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) :
    (f.writeReg r v).pc = f.pc := by
  unfold writeReg
  generalize List.range r.type.len = l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

@[simp] theorem phase_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) :
    (f.writeReg r v).phase = f.phase := by
  unfold writeReg
  generalize List.range r.type.len = l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

@[simp] theorem places_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) :
    (f.writeReg r v).places = f.places := by
  unfold writeReg
  generalize List.range r.type.len = l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

@[simp] theorem rets_writeComp (f : Frame) (r : RegRef) (i : Nat) (v : BitVec r.type.base.width) :
    (f.writeComp r i v).rets = f.rets := rfl

@[simp] theorem rets_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) :
    (f.writeReg r v).rets = f.rets := by
  unfold writeReg
  generalize List.range r.type.len = l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; rfl

/-- After a register is written, each of its components holds its part of the value. -/
theorem readComp_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) (i : Nat)
    (hi : i < r.type.len) : (f.writeReg r v).readComp r i = some (r.type.component v i) := by
  simp [readComp, get_writeReg, hi]

theorem readComp_writeReg_of_ne (f : Frame) (r s : RegRef) (v : BitVec r.type.width) (j : Nat)
    (h : r.id ≠ s.id) : (f.writeReg r v).readComp s j = f.readComp s j := by
  simp [readComp, get_writeReg, Ne.symm h]

/-- A register that was written holds that value. -/
theorem readReg_writeReg_same (f : Frame) (r : RegRef) (v : BitVec r.type.width)
    (hw : 0 < r.type.base.width) : (f.writeReg r v).readReg r = some v := by
  have hall : ((List.range r.type.len).all fun i => ((f.writeReg r v).regs.get r.id i).isSome)
      = true := by
    rw [List.all_eq_true]
    intro i hi
    simp [get_writeReg, List.mem_range.mp hi]
  simp only [readReg, hall, ↓reduceIte]
  congr 1
  have h1 : (r.type.ofComponents fun i => ((f.writeReg r v).readComp r i).getD 0)
      = r.type.ofComponents (r.type.component v) := by
    apply Bits.pack_congr
    intro i hi
    have hlt : i < r.type.len := by
      apply Nat.lt_of_mul_lt_mul_right (a := r.type.base.width)
      exact hi
    simp [readComp_writeReg f r v i hlt]
  rw [h1]
  exact Bits.pack_lane v hw

/-- Writing a register does not change another one. -/
theorem readReg_writeReg_of_ne (f : Frame) (r s : RegRef) (v : BitVec r.type.width)
    (h : r.id ≠ s.id) : (f.writeReg r v).readReg s = f.readReg s := by
  simp [readReg, readComp, get_writeReg, Ne.symm h]

theorem readReg_writeComp_of_ne (f : Frame) (r s : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) (h : r.id ≠ s.id) :
    (f.writeComp r i v).readReg s = f.readReg s := by
  have hg : ∀ j, (f.writeComp r i v).regs.get s.id j = f.regs.get s.id j := fun j =>
    RegFile.get_set_of_ne _ _ _ _ _ _ (Or.inl h)
  simp [readReg, readComp, hg]

/-- A register that has a value has it in its components. -/
theorem readComp_of_readReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) (i : Nat)
    (h : f.readReg r = some v) (hi : i < r.type.len) :
    f.readComp r i = some (r.type.component v i) := by
  unfold readReg at h
  split at h
  · rename_i hall
    have hs := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
    simp only [Option.some.injEq] at h
    subst h
    rw [VarType.component_ofComponents _ _ _ hi]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    simp [readComp, hn]
  · cases h

/-! ### Going to another instruction

A jump changes where the call is and nothing else. -/

@[simp] theorem func_jump (f : Frame) (pc : Nat) : (f.jump pc).func = f.func := rfl
@[simp] theorem pc_jump (f : Frame) (pc : Nat) : (f.jump pc).pc = pc := rfl
@[simp] theorem phase_jump (f : Frame) (pc : Nat) : (f.jump pc).phase = 0 := rfl
@[simp] theorem places_jump (f : Frame) (pc : Nat) : (f.jump pc).places = f.places := rfl
@[simp] theorem readComp_jump (f : Frame) (pc : Nat) (r : RegRef) (i : Nat) :
    (f.jump pc).readComp r i = f.readComp r i := rfl
@[simp] theorem readReg_jump (f : Frame) (pc : Nat) (r : RegRef) :
    (f.jump pc).readReg r = f.readReg r := rfl
@[simp] theorem exactAt_jump (f : Frame) (pc : Nat) (r : RegRef) (i : Nat) :
    (f.jump pc).exactAt r i = f.exactAt r i := rfl

@[simp] theorem addr?_jump (f : Frame) (pc : Nat) (i : Nat) : (f.jump pc).addr? i = f.addr? i :=
  rfl

/-- Writing a register moves no variable. -/
@[simp] theorem addr?_writeReg (f : Frame) (r : RegRef) (v : BitVec r.type.width) (i : Nat) :
    (f.writeReg r v).addr? i = f.addr? i := by
  simp [addr?]

@[simp] theorem addr?_advance (f : Frame) (i : Nat) : f.advance.addr? i = f.addr? i := rfl

@[simp] theorem func_advance (f : Frame) : f.advance.func = f.func := rfl
@[simp] theorem pc_advance (f : Frame) : f.advance.pc = f.pc + 1 := rfl
@[simp] theorem phase_advance (f : Frame) : f.advance.phase = 0 := rfl
@[simp] theorem places_advance (f : Frame) : f.advance.places = f.places := rfl
@[simp] theorem readComp_advance (f : Frame) (r : RegRef) (i : Nat) :
    f.advance.readComp r i = f.readComp r i := rfl
@[simp] theorem readReg_advance (f : Frame) (r : RegRef) : f.advance.readReg r = f.readReg r := rfl
@[simp] theorem exactAt_advance (f : Frame) (r : RegRef) (i : Nat) :
    f.advance.exactAt r i = f.exactAt r i := rfl

/-- In a call that has just begun, no register has a value. -/
theorem readComp_new (func : Nat) (rs : List (Option Region)) (r : RegRef) (i : Nat) :
    (Frame.new func rs).readComp r i = none := rfl

theorem readReg_new (func : Nat) (rs : List (Option Region)) (r : RegRef)
    (h : 0 < r.type.len) : (Frame.new func rs).readReg r = none := by
  have : (List.range r.type.len).all (fun i => ((Frame.new func rs).regs.get r.id i).isSome)
      = false := by
    rw [List.all_eq_false]
    exact ⟨0, List.mem_range.mpr h, by simp [Frame.new, RegFile.get]⟩
  simp [readReg, this]

/-- A frame variable the function names has an address in a call whose regions give
storage to the named variables. -/
theorem isSome_addr?_of_placesNamed {Form : Type u} (f : LFunction Form) (fn : Nat)
    (rs : List (Option Region)) (h : placesNamed f rs = true) {s : LStmt Form}
    (hs : s ∈ f.body.getD []) {i : Nat} (hi : i ∈ named f s) :
    ((Frame.new fn rs).addr? i).isSome = true := by
  simp only [placesNamed, List.all_eq_true] at h
  have := h s hs i hi
  unfold addr? Frame.new
  simp only [List.getElem?_map]
  cases hr : rs[i]? with
  | none => simp [hr] at this
  | some o =>
    cases o with
    | none => simp [hr] at this
    | some r => simp

/-- A variable without a region has no address. -/
theorem addr?_new_none (fn : Nat) (rs : List (Option Region)) (i : Nat)
    (h : rs[i]?.bind id = none) : (Frame.new fn rs).addr? i = none := by
  unfold addr? Frame.new
  simp only [List.getElem?_map]
  cases hr : rs[i]? with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some r => simp [hr] at h

/-- A variable that does not live in the frame is given no region: in a kernel, its
parameters. -/
theorem none_of_fits {Form : Type u} {f : LFunction Form} {w : Windows}
    {rs : List (Option Region)} (h : Frame.fits f w rs = true) {i : Nat} {v : LVar}
    (hv : f.vars[i]? = some v) (hn : f.inFrame i v = false) : rs[i]?.bind id = none := by
  cases hr : rs[i]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some r =>
      exfalso
      simp only [Frame.fits, Bool.and_eq_true, List.all_eq_true] at h
      have hmem : ((v, i), some r) ∈ f.vars.zipIdx.zip rs := by
        apply List.mem_of_getElem? (i := i)
        rw [List.getElem?_zip_eq_some]
        exact ⟨by simp [List.getElem?_zipIdx, hv], hr⟩
      have := h.2 _ hmem
      simp [hn] at this

/-! ## The exact value a component holds -/

/-- A list from which the entries of a key were removed has none for it. -/
private theorem lookup_filter_ne {β : Type} (k : Nat × Nat) :
    ∀ l : List ((Nat × Nat) × β), (l.filter fun e => e.1 != k).lookup k = none
  | [] => rfl
  | (a, b) :: rest => by
    by_cases h : a = k
    · subst h
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact lookup_filter_ne _ rest
    · have h1 : (a != k) = true := by simpa using h
      have h2 : (k == a) = false := by simpa using Ne.symm h
      simp only [List.filter_cons, h1, ↓reduceIte, List.lookup_cons, h2]
      exact lookup_filter_ne k rest

/-- A write drops what the component held. -/
theorem exactAt_writeComp_same (f : Frame) (r : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) : (f.writeComp r i v).exactAt r i = none :=
  lookup_filter_ne _ _

/-- A write of a register with one component drops what it held. -/
theorem exactAt_writeReg_same (f : Frame) (r : RegRef) (v : BitVec r.type.width)
    (h : r.type.len = 1) : (f.writeReg r v).exactAt r 0 = none := by
  simp only [writeReg, h, List.range_one, List.foldl_cons, List.foldl_nil]
  exact exactAt_writeComp_same _ _ _ _

/-- A component holds the value it was made to hold. -/
theorem exactAt_keepExact_same (f : Frame) (r : RegRef) (i : Nat) (c : Exact) :
    (f.keepExact r i c).exactAt r i = some c := by
  simp [exactAt, keepExact]

@[simp] theorem regs_keepExact (f : Frame) (r : RegRef) (i : Nat) (c : Exact) :
    (f.keepExact r i c).regs = f.regs := rfl

@[simp] theorem readComp_keepExact (f : Frame) (r s : RegRef) (i j : Nat) (c : Exact) :
    (f.keepExact r i c).readComp s j = f.readComp s j := rfl

@[simp] theorem readReg_keepExact (f : Frame) (r s : RegRef) (i : Nat) (c : Exact) :
    (f.keepExact r i c).readReg s = f.readReg s := rfl

end Frame

namespace Thread

variable {Form : Type u}

/-! ## Registers of the current call -/

@[simp] theorem local_modifyTop (t : Thread) (g : Frame → Frame) :
    (t.modifyTop g).local = t.local := by
  unfold modifyTop; split <;> rfl

@[simp] theorem carry_modifyTop (t : Thread) (g : Frame → Frame) :
    (t.modifyTop g).carry = t.carry := by
  unfold modifyTop; split <;> rfl

@[simp] theorem top?_modifyTop (t : Thread) (g : Frame → Frame) :
    (t.modifyTop g).top? = t.top?.map g := by
  unfold modifyTop top?; split <;> simp_all

/-- A change to the current frame leaves the frames of the callers as they are. -/
@[simp] theorem tail_modifyTop (t : Thread) (g : Frame → Frame) :
    (t.modifyTop g).frames.tail = t.frames.tail := by
  unfold modifyTop; split <;> simp_all

/-- A thread in a call has that call first among its frames. -/
theorem frames_of_top? {t : Thread} {fr : Frame} (h : t.top? = some fr) :
    t.frames = fr :: t.frames.tail := by
  unfold top? at h
  cases hf : t.frames with
  | nil => simp [hf] at h
  | cons a l => simp_all

@[simp] theorem done_modifyTop (t : Thread) (g : Frame → Frame) :
    (t.modifyTop g).done = t.done := by
  unfold modifyTop done; split <;> simp_all

private theorem top?_of_not_done (t : Thread) (h : t.done = false) : ∃ f, t.top? = some f := by
  unfold done at h
  cases hf : t.frames with
  | nil => simp [hf] at h
  | cons f rest => exact ⟨f, by simp [top?, hf]⟩

theorem readComp_writeComp_same (t : Thread) (r : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) (h : t.done = false) :
    (t.writeComp r i v).readComp r i = some v := by
  obtain ⟨f, hf⟩ := top?_of_not_done t h
  simp [readComp, writeComp, hf, Frame.readComp_writeComp_same]

theorem readComp_writeComp_of_ne (t : Thread) (r s : RegRef) (i j : Nat)
    (v : BitVec r.type.base.width) (h : r.id ≠ s.id ∨ i ≠ j) :
    (t.writeComp r i v).readComp s j = t.readComp s j := by
  cases hf : t.top? <;> simp [readComp, writeComp, hf, Frame.readComp_writeComp_of_ne _ _ _ _ _ _ h]

theorem readComp_writeReg (t : Thread) (r : RegRef) (v : BitVec r.type.width) (i : Nat)
    (hi : i < r.type.len) (h : t.done = false) :
    (t.writeReg r v).readComp r i = some (r.type.component v i) := by
  obtain ⟨f, hf⟩ := top?_of_not_done t h
  simp [readComp, writeReg, hf, Frame.readComp_writeReg _ _ _ _ hi]

theorem readReg_writeReg_same (t : Thread) (r : RegRef) (v : BitVec r.type.width)
    (hw : 0 < r.type.base.width) (h : t.done = false) : (t.writeReg r v).readReg r = some v := by
  obtain ⟨f, hf⟩ := top?_of_not_done t h
  simp [readReg, writeReg, hf, Frame.readReg_writeReg_same _ _ _ hw]

theorem readReg_writeReg_of_ne (t : Thread) (r s : RegRef) (v : BitVec r.type.width)
    (h : r.id ≠ s.id) : (t.writeReg r v).readReg s = t.readReg s := by
  cases hf : t.top? <;> simp [readReg, writeReg, hf, Frame.readReg_writeReg_of_ne _ _ _ _ h]

theorem readReg_writeComp_of_ne (t : Thread) (r s : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) (h : r.id ≠ s.id) :
    (t.writeComp r i v).readReg s = t.readReg s := by
  cases hf : t.top? <;> simp [readReg, writeComp, hf, Frame.readReg_writeComp_of_ne _ _ _ _ _ h]

/-! ## Calls -/

theorem regions_freeAll (bs : List Nat) : ∀ (m : Mem),
    (freeAll m bs).regions = m.regions.filter fun r => !bs.contains r.base := by
  induction bs with
  | nil =>
    intro m
    simp only [freeAll, List.foldl_nil]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons b bs ih =>
    intro m
    have := ih (m.free b)
    simp only [freeAll, List.foldl_cons] at this ⊢
    rw [this]
    simp only [Mem.free, List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases h : r.base = b <;> simp [h, Bool.and_comm]

/-- A call begins only with regions that fit the function. -/
theorem fits_of_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') :
    ∃ f, m.funcs[fn]? = some f ∧ Frame.fits f w rs = true := by
  unfold push at h
  split at h
  · cases h
  · rename_i f hf
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨f, hf, hc.1.2⟩
    · cases h

/-- What a call that begins leaves: the frame, no carry, and local memory with the new
regions. -/
theorem push_eq {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') :
    t'.frames = Frame.new fn rs :: t.frames ∧ t'.carry = none ∧
      t.local.allocAll (rs.filterMap id) = some t'.local ∧
      ∀ r ∈ rs.filterMap id, ∀ s ∈ t.local.regions, s.base ≠ r.base := by
  unfold push at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨mem, hm, rfl⟩ := h
      exact ⟨rfl, rfl, hm, hc.2⟩
    · cases h

/-- A call leaves what the thread has passed as it is. -/
theorem passed_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') : t'.passed = t.passed := by
  unfold push at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨mem, _, rfl⟩ := h
      rfl
    · cases h

/-- A call and a return leave the arrivals of the thread at barriers as they are. -/
theorem arrivals_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') : t'.arrivals = t.arrivals := by
  unfold push at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨mem, _, rfl⟩ := h
      rfl
    · cases h

/-- A call leaves the asynchronous copies of the thread as they are. -/
theorem copies_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') : t'.copies = t.copies := by
  unfold push at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨mem, _, rfl⟩ := h
      rfl
    · cases h

/-- A call leaves what the thread has done at the barrier of its cluster as it is. -/
theorem cluster_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') : t'.cluster = t.cluster := by
  unfold push at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨mem, _, rfl⟩ := h
      rfl
    · cases h

theorem arrivals_pop {t t' : Thread} (h : t.pop = some t') : t'.arrivals = t.arrivals := by
  unfold pop at h
  split at h
  · cases h
  · cases h; rfl

/-- A return leaves what the thread has passed as it is. -/
theorem passed_pop {t t' : Thread} (h : t.pop = some t') : t'.passed = t.passed := by
  unfold pop at h
  split at h
  · cases h
  · cases h; rfl

theorem vague_freeAll (bs : List Nat) : ∀ (m : Mem), (freeAll m bs).vague = m.vague := by
  induction bs with
  | nil => intro m; rfl
  | cons b bs ih =>
    intro m
    have := ih (m.free b)
    simp only [freeAll, List.foldl_cons] at this ⊢
    rw [this]
    rfl

/-- A call begins with a new frame. -/
theorem top?_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') :
    t'.top? = some (Frame.new fn rs) := by
  simp [top?, (push_eq h).1]

/-- The callee begins without a carry (9.7.2). -/
theorem carry_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') : t'.carry = none :=
  (push_eq h).2.1

/-- A call leaves the frames of the callers as they are. -/
theorem frames_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') :
    t'.frames.tail = t.frames := by
  simp [(push_eq h).1]

theorem regions_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') :
    t'.local.regions = t.local.regions ++ rs.filterMap id :=
  Mem.regions_allocAll (push_eq h).2.2.1

/-- A call does not change what the local memory of the callers holds. -/
theorem readBytes_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') (a n : Nat)
    (bs : List (BitVec 8)) (hr : t.local.readBytes a n = .ok bs) :
    t'.local.readBytes a n = .ok bs := by
  unfold Mem.readBytes Mem.region? at hr ⊢
  rw [regions_push h, List.find?_append]
  cases hf : t.local.regions.find? (·.covers a n) with
  | none => simp [hf] at hr
  | some r => simpa [hf] using hr

private theorem bases_new (fn : Nat) (rs : List (Option Region)) :
    (Frame.new fn rs).bases = (rs.filterMap id).map (·.base) := by
  simp only [Frame.bases, Frame.new, Option.map_none, Option.getD_none, List.append_nil]
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp_all

/-- A call that returns at once leaves the thread as it was, except that the carry flag
has no value (9.7.2). -/
theorem pop_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') :
    t'.pop = some { t with carry := none } := by
  obtain ⟨hf, hc, _, hfresh⟩ := push_eq h
  have hp := passed_push h
  have har := arrivals_push h
  have hcp := copies_push h
  have hcl := cluster_push h
  have hreg := regions_push h
  have hb := bases_new fn rs
  unfold pop
  rw [hf]
  simp only [Option.some.injEq]
  have hmem : freeAll t'.local (Frame.new fn rs).bases = t.local := by
    have hrs : (freeAll t'.local (Frame.new fn rs).bases).regions = t.local.regions := by
      rw [regions_freeAll, hreg, hb, List.filter_append]
      have h1 : (t.local.regions.filter fun r =>
          !((rs.filterMap id).map (·.base)).contains r.base) = t.local.regions := by
        rw [List.filter_eq_self]
        intro s hs
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
          List.mem_map, not_exists, not_and]
        intro r hr e
        exact hfresh r hr s hs e.symm
      have h2 : ((rs.filterMap id).filter fun r =>
          !((rs.filterMap id).map (·.base)).contains r.base) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        simp only [Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq,
          List.mem_map]
        exact ⟨r, hr, rfl⟩
      rw [h1, h2, List.append_nil]
    have hvg : (freeAll t'.local (Frame.new fn rs).bases).vague = t.local.vague := by
      rw [vague_freeAll]
      exact Mem.vague_allocAll (push_eq h).2.2.1
    cases hm : freeAll t'.local (Frame.new fn rs).bases
    cases hl : t.local
    simp_all
  cases t
  cases t'
  simp_all

/-- A return frees the variables of the frame and nothing else. -/
theorem regions_pop {t t' : Thread} (h : t.pop = some t') :
    ∃ f, t.top? = some f ∧ t'.frames = t.frames.tail ∧
      t'.local.regions = t.local.regions.filter fun r => !f.bases.contains r.base := by
  unfold pop at h
  split at h
  · cases h
  · rename_i f rest hf
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨f, by simp [top?, hf], by simp [hf], regions_freeAll _ _⟩

/-- The caller has no carry after a return (9.7.2). -/
theorem carry_pop {t t' : Thread} (h : t.pop = some t') : t'.carry = none := by
  unfold pop at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    rfl

theorem wellFormed_push {t t' : Thread} {m : LModule Form} {fn : Nat} {w : Windows}
    {rs : List (Option Region)} (h : t.push m fn w rs = some t') (ht : t.local.WellFormed) :
    t'.local.WellFormed :=
  Mem.wellFormed_allocAll ht (push_eq h).2.2.1

theorem wellFormed_pop {t t' : Thread} (h : t.pop = some t') (ht : t.local.WellFormed) :
    t'.local.WellFormed := by
  obtain ⟨f, _, _, hr⟩ := regions_pop h
  unfold Mem.WellFormed at ht ⊢
  rw [hr]
  exact ht.filter _

@[simp] theorem done_halt (t : Thread) : t.halt.done = true := rfl

/-! ## The exact value a register of the current call holds -/

/-- A write of a register with one component drops what it held. -/
theorem exactAt_writeReg_same (t : Thread) (r : RegRef) (v : BitVec r.type.width)
    (h : r.type.len = 1) : (t.writeReg r v).exactAt r 0 = none := by
  cases hf : t.top? <;> simp [exactAt, writeReg, hf, Frame.exactAt_writeReg_same _ _ _ h]

/-- A write of a component drops what it held. -/
theorem exactAt_writeComp_same (t : Thread) (r : RegRef) (i : Nat)
    (v : BitVec r.type.base.width) : (t.writeComp r i v).exactAt r i = none := by
  cases hf : t.top? <;> simp [exactAt, writeComp, hf, Frame.exactAt_writeComp_same]

/-- A component of a running thread holds the value it was made to hold. -/
theorem exactAt_keepExact_same (t : Thread) (r : RegRef) (i : Nat) (c : Exact)
    (h : t.done = false) : (t.keepExact r i c).exactAt r i = some c := by
  obtain ⟨f, hf⟩ := top?_of_not_done t h
  simp [exactAt, keepExact, hf, Frame.exactAt_keepExact_same]

@[simp] theorem readComp_keepExact (t : Thread) (r s : RegRef) (i j : Nat) (c : Exact) :
    (t.keepExact r i c).readComp s j = t.readComp s j := by
  cases hf : t.top? <;> simp [readComp, keepExact, hf]

@[simp] theorem readReg_keepExact (t : Thread) (r s : RegRef) (i : Nat) (c : Exact) :
    (t.keepExact r i c).readReg s = t.readReg s := by
  cases hf : t.top? <;> simp [readReg, keepExact, hf]

end Thread

end PTX
