module

public import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Effect`

The effects and the operand helpers, run against a small test handler: a table of register
values, one variable with storage, and special registers with fixed values. The kernel's
own handler comes with `Interp`; this one is only there to run the programs.

The two instruction bodies used here, a move and an addition, are examples of how a body
is written. They are not instruction definitions.
-/

@[expose] public section

namespace PTX.Tests.Effect

open DataType

/-! ### What the oracle supplies -/

/-- Whether a number stands for a value of a code, and the number that value is written as. -/
def coded (c : Code) (n : Nat) : Option Nat := (c.ofNat? n).map c.toNat

-- An oracle is written as numbers: 0 and 1 for a boolean, below `2^w` for `w` bits, below
-- the bound for a bounded number.
example : [0, 1, 2].map (coded .bool) = [some 0, some 1, none] := by decide +kernel
example : [255, 256].map (coded (.bits 8)) = [some 255, none] := by decide +kernel
example : [2, 3].map (coded (.below 3)) = [some 2, none] := by decide +kernel

/-! ### A test handler -/

/-- The whole registers that were written, by number, as numbers. -/
structure World where
  regs : List (Nat × Nat) := []
deriving DecidableEq, Repr

abbrev M := StateT World (Except Failure)

def ctx : Ctx := { config := { version := ⟨9, 2⟩, arch := ⟨120, .base⟩ },
                   windows := { const := ⟨0x10000, 0x100⟩, «local» := ⟨0x20000, 0x100⟩,
                                shared := ⟨0x30000, 0x100⟩, param := ⟨0x40000, 0x100⟩ } }

/-- What the special registers read here: `%ctaid` is (65541, 2, 3), `%gridid` is
`0x1_0000_0007`, and every other one is 5 in its first component. -/
def sregValue : SpecialReg → Nat
  | .ctaid  => 65541 + 2 * 2 ^ 32 + 3 * 2 ^ 64
  | .gridid => 0x1_0000_0007
  | _       => 5

/-- Registers come from the table; variable 0 is at `0x1000` of global memory and no other
has storage; the special registers read `sregValue`; the oracle answers with the least
value, whatever was asked for. -/
def handle {ι : Type} : Eff ι → M ι
  | .ctx => pure ctx
  | .readReg r => do
    match (← get).regs.lookup r.id with
    | some v => pure (BitVec.ofNat _ v)
    | none   => throw (.undefined (.unwritten r))
  | .writeReg r v =>
    modify fun w => { w with regs := (r.id, v.toNat) :: w.regs.filter (·.1 != r.id) }
  | .readComp r i => do
    match (← get).regs.lookup r.id with
    | some v => pure (r.type.component (BitVec.ofNat _ v) i.val)
    | none   => throw (.undefined (.unwritten r))
  | .writeComp r i v => do
    -- Only into a register that has a value: the other components are kept.
    match (← get).regs.lookup r.id with
    | some old =>
      let w := r.type.base.width
      let new := old - (old / 2 ^ (w * i.val) % 2 ^ w) * 2 ^ (w * i.val) + v.toNat * 2 ^ (w * i.val)
      modify fun s => { s with regs := (r.id, new) :: s.regs.filter (·.1 != r.id) }
    | none => throw (.unsupported "not in the test handler")
  -- No register holds an exact value here, and the assembler chose nothing.
  | .exactOf _ _ => pure none
  | .keepExact _ _ _ => pure ()
  | .choices => pure []
  | .accuracy _ => pure none
  | .carry _ => throw (.undefined .noCarry)
  | .setCarry _ _ => pure ()
  | .arrive _ _ _ _ => pure ()
  | .bring _ _ _ _ => pure ()
  | .cluster _ _ _ => pure ()
  | .activemask => pure 1
  | .initiate _ _ => pure 0
  | .commit => pure ()
  | .await _ => pure []
  | .mbar _ _ _ => throw (.unsupported "not in the test handler")
  | .pendingOf _ => pure 0
  | .issue => pure 0
  | .fence _ => pure ()
  | .discard _ _ _ => pure ()
  | .forget _ _ _ => pure ()
  | .stackptr => pure 0
  | .alloca _ _ => pure 0
  | .restore _ => pure ()
  | .track _ _ _ _ => throw (.unsupported "not in the test handler")
  | .arriveAsync _ _ _ => throw (.unsupported "not in the test handler")
  | .sreg r => pure (BitVec.ofNat _ (sregValue r))
  | .addrOf v => if v.idx == 0 then pure (.global, 0x1000) else throw (.undefined (.noStorage v))
  | .load _ _ _ => throw (.unsupported "not in the test handler")
  | .store _ _ _ _ => throw (.unsupported "not in the test handler")
  | .choose .bool _ => pure false
  | .choose (.bits w) _ => pure (0 : BitVec w)
  | .choose (.below n) _ =>
    if h : 0 < n then pure ⟨0, h⟩ else throw (.unsupported "nothing to choose from")
  | .fail f => throw f

/-- How a run ended: with a result, or stopped by a failure. -/
inductive Out (α : Type) where
  | ok (a : α)
  | stopped (f : Failure)
deriving DecidableEq, Repr

def Out.map {α β : Type} (g : α → β) : Out α → Out β
  | .ok a      => .ok (g a)
  | .stopped f => .stopped f

/-- The run stopped because the model has no semantics for something. -/
def Out.unsupported {α : Type} : Out α → Bool
  | .stopped (.unsupported _) => true
  | _                         => false

def Out.of {α : Type} : Except Failure (α × World) → Out (α × List (Nat × Nat))
  | .ok (a, w) => .ok (a, w.regs)
  | .error f   => .stopped f

/-- The result of a program and the registers afterwards, or why it stopped. -/
def exec {α : Type} (p : Prog Eff α) (regs : List (Nat × Nat) := []) :
    Out (α × List (Nat × Nat)) :=
  .of (p.run handle { regs })

/-- `.u32` registers 0, 1 and 2, a `.u64` register 3, a `.v2 .u32` register 4, a `.u16`
register 5 and a `.b128` register 6. -/
def r0 : RegRef := ⟨0, ⟨u32, 1⟩⟩
def r1 : RegRef := ⟨1, ⟨u32, 1⟩⟩
def r2 : RegRef := ⟨2, ⟨u32, 1⟩⟩
def wide : RegRef := ⟨3, ⟨u64, 1⟩⟩
def vec : RegRef := ⟨4, ⟨u32, 2⟩⟩
def half : RegRef := ⟨5, ⟨u16, 1⟩⟩
def quad : RegRef := ⟨6, ⟨b128, 1⟩⟩

/-! ### Two instruction bodies -/

/-- The body of a move of type `t`. -/
def move (t : DataType) (dst src : LAtom) : Prog Eff Control := do
  let v ← Sem.read t src
  Sem.write t dst v
  pure .next

/-- The body of an addition of type `t`. -/
def add (t : DataType) (dst a b : LAtom) : Prog Eff Control := do
  let x ← Sem.read t a
  let y ← Sem.read t b
  Sem.write t dst (x + y)
  pure .next

-- A constant into a register; a register into another.
example : exec (move u32 (.reg r0) (.imm (.s64 7))) = .ok (.next, [(0, 7)]) := by decide +kernel
example : exec (move u32 (.reg r0) (.reg r1)) [(1, 9)] = .ok (.next, [(0, 9), (1, 9)]) := by
  decide +kernel
-- The sum wraps around at 32 bits.
example : exec (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 0xffffffff), (1, 2)]
    = .ok (.next, [(2, 1), (0, 0xffffffff), (1, 2)]) := by decide +kernel
example : exec (add u32 (.reg r0) (.reg r0) (.imm (.s64 1))) [(0, 41)]
    = .ok (.next, [(0, 42)]) := by decide +kernel
-- Reading a register that was never written is undefined, and nothing is written after it.
example : exec (move u32 (.reg r0) (.reg r1)) = .stopped (.undefined (.unwritten r1)) := by
  decide +kernel
example : exec (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 1)]
    = .stopped (.undefined (.unwritten r1)) := by decide +kernel

/-! ### Operands -/

/-- What reading an operand gives, as a number. -/
def reads (t : DataType) (a : LAtom) (fit : Fit := .exact) (regs : List (Nat × Nat) := []) :
    Out Nat :=
  (exec (Sem.read t a fit) regs).map (·.1.toNat)

-- A special register, and a component of one (`%tid` is a vector).
example : reads u32 (.sreg .laneid) = .ok 5 := by decide +kernel
example : reads u32 (.sreg .tid (some 0)) = .ok 5 := by decide +kernel
example : reads u32 (.sreg .tid (some 1)) = .ok 0 := by decide +kernel
example : reads u32 (.sreg .ctaid (some 2)) = .ok 3 := by decide +kernel
-- A component of a vector register: the second `.u32` of register 4.
example : reads u32 (.reg vec (some 1)) (regs := [(4, 0x00000007_00000003)]) = .ok 7 := by
  decide +kernel

-- A selector needs a vector: `r0.x` and `%laneid.x` are not operands, and neither is a
-- component a vector does not have (`ptxas` rejects the first two and crashes on `.z` of
-- a vector of two; scripts/probes/linking.sh).
example : (reads u32 (.reg r0 (some 0)) (regs := [(0, 5)])).unsupported = true := by
  decide +kernel
example : (reads u32 (.sreg .laneid (some 0))).unsupported = true := by decide +kernel
example : (reads u64 (.sreg .gridid (some 0))).unsupported = true := by decide +kernel
example : (reads u32 (.reg vec (some 2)) (regs := [(4, 5)])).unsupported = true := by
  decide +kernel

-- The narrow reads the spec keeps for old code (10.1 to 10.4, 10.10) are part of the rule
-- of `mov`: 16 bits of a component of `%tid`, `%ntid`, `%ctaid` and `%nctaid`, and 16 or
-- 32 bits of `%gridid`. They give the low bits, as on the GPU
-- (scripts/probes/operands.ptx).
example : reads u16 (.sreg .ctaid (some 0)) .legacy = .ok 5 := by decide +kernel
example : reads s16 (.sreg .tid (some 0)) .legacy = .ok 5 := by decide +kernel
example : reads b16 (.sreg .nctaid (some 3)) .legacy = .ok 0 := by decide +kernel
example : reads u32 (.sreg .gridid) .legacy = .ok 7 := by decide +kernel
example : reads u16 (.sreg .gridid) .legacy = .ok 7 := by decide +kernel
example : reads u64 (.sreg .gridid) .legacy = .ok 0x1_0000_0007 := by decide +kernel
-- No other width, no other special register, and no ordinary register (`ptxas` agrees;
-- scripts/probes/operands.sh).
example : (reads u8 (.sreg .tid (some 0)) .legacy).unsupported = true := by decide +kernel
example : (reads u16 (.sreg .clusterid (some 0)) .legacy).unsupported = true := by
  decide +kernel
example : (reads u16 (.sreg .laneid) .legacy).unsupported = true := by decide +kernel
example : (reads u32 (.sreg .clock64) .legacy).unsupported = true := by decide +kernel
example : (reads u16 (.reg r0) .legacy (regs := [(0, 5)])).unsupported = true := by
  decide +kernel
-- They are not part of the ordinary rule: an instruction other than `mov` does not get
-- them. Under the relaxed rule of `cvt` any wider register is chopped, these too.
example : (reads u16 (.sreg .ctaid (some 0))).unsupported = true := by decide +kernel
example : (reads u32 (.sreg .gridid)).unsupported = true := by decide +kernel
example : reads u16 (.sreg .ctaid (some 0)) .wide = .ok 5 := by decide +kernel

-- An integer constant for `.b128`: its 64 bits are the low half and the high half is
-- zero, also for a negative constant (scripts/probes/operands.ptx).
example : reads b128 (.imm (.s64 1)) = .ok 1 := by decide +kernel
example : reads b128 (.imm (.s64 (-1))) = .ok 0xffffffff_ffffffff := by decide +kernel
example : reads b128 (.imm (.u64 0x8000000000000000)) = .ok 0x80000000_00000000 := by
  decide +kernel
example : (reads b128 (.imm (.f64 0))).unsupported = true := by decide +kernel
example : exec (move b128 (.reg quad) (.imm (.s64 (-1))))
    = .ok (.next, [(6, 0xffffffff_ffffffff)]) := by decide +kernel
-- A negative constant in a 32-bit instruction.
example : reads s32 (.imm (.s64 (-1))) = .ok 0xffffffff := by decide +kernel
-- A register that does not fit the instruction type: the decoder should not let this
-- through, and the program stops instead of computing with the wrong bits.
example : (reads u32 (.reg wide) (regs := [(3, 5)])).unsupported = true := by decide +kernel
example : (reads f32 (.reg r0) (regs := [(0, 5)])).unsupported = true := by decide +kernel
example : (reads u32 (.reg vec) (regs := [(4, 5)])).unsupported = true := by decide +kernel
-- Under the relaxed rule of `ld`, `st` and `cvt` a wider register is chopped.
example : reads u32 (.reg wide) .wide [(3, 0x11111111_22222222)] = .ok 0x22222222 := by
  decide +kernel
-- An operand that is not a value.
example : (reads u32 (.label 3)).unsupported = true := by decide +kernel
example : (reads u32 .bucket).unsupported = true := by decide +kernel

/-- The registers after a result is written. -/
def writes (t : DataType) (a : LAtom) (v : Nat) (fit : Fit := .exact)
    (regs : List (Nat × Nat) := []) : Out (List (Nat × Nat)) :=
  (exec (Sem.write t a (BitVec.ofNat _ v) fit) regs).map (·.2)

example : writes u32 (.reg r0) 7 = .ok [(0, 7)] := by decide +kernel
-- Under the relaxed rule a result in a wider register is sign-extended for a signed type
-- and zero-extended otherwise (9.4.1).
example : writes s32 (.reg wide) 0xfffffffe .wide = .ok [(3, 0xffffffff_fffffffe)] := by
  decide +kernel
example : writes u32 (.reg wide) 0xfffffffe .wide = .ok [(3, 0xfffffffe)] := by decide +kernel
example : (writes u32 (.reg wide) 7).unsupported = true := by decide +kernel
-- A component of a vector register; the other component is kept. A scalar has none.
example : writes u32 (.reg vec (some 1)) 9 (regs := [(4, 0x00000007_00000003)])
    = .ok [(4, 0x00000009_00000003)] := by decide +kernel
example : (writes u32 (.reg r0 (some 0)) 9 (regs := [(0, 5)])).unsupported = true := by
  decide +kernel
example : (writes u32 (.reg vec (some 2)) 9 (regs := [(4, 5)])).unsupported = true := by
  decide +kernel
-- The bit bucket takes a result and keeps nothing.
example : writes u32 .bucket 7 = .ok [] := by decide +kernel
-- A constant is not a destination.
example : (writes u32 (.imm (.s64 1)) 7).unsupported = true := by decide +kernel

/-! ### Asking the kernel -/

-- The address of a variable with storage, and of one without.
example : (exec (Sem.addrOf ⟨.module, 0, .global⟩)).map (·.1) = .ok (.global, 0x1000) := by
  decide +kernel
example : (exec (Sem.addrOf ⟨.module, 1, .global⟩)).map (·.1)
    = .stopped (.undefined (.noStorage ⟨.module, 1, .global⟩)) := by decide +kernel
-- A failure raised by an instruction, and a value from the oracle.
example : (exec (Sem.undefined (.violated "shift amount") : Prog Eff Nat)).map (·.1)
    = .stopped (.undefined (.violated "shift amount")) := by decide +kernel
example : (exec (Sem.choose (.bits 8))).map (·.1.toNat) = .ok 0 := by decide +kernel
example : (exec Sem.ctx).map (·.1.windows.slice) = .ok 0x100 := by decide +kernel

/-! ### What a body does, recorded

The effects a body performs in a run can be listed, with the answers they got. This is how
a body is checked for what it touches, and how a condition on the oracle is stated. -/

/-- An effect by name, with the register it concerns and the value it reads or writes. -/
def describe : Prog.Performed Eff → String × Nat × Nat
  | ⟨.readReg r, v⟩       => ("read", r.id, (v.map (·.toNat)).getD 0)
  | ⟨.writeReg r v, _⟩    => ("write", r.id, v.toNat)
  | ⟨.readComp r _, v⟩    => ("read component", r.id, (v.map (·.toNat)).getD 0)
  | ⟨.writeComp r _ v, _⟩ => ("write component", r.id, v.toNat)
  | ⟨.exactOf r _, _⟩     => ("exact value", r.id, 0)
  | ⟨.keepExact r _ _, _⟩ => ("keep exact value", r.id, 0)
  | ⟨.choices, _⟩         => ("choices", 0, 0)
  | ⟨.accuracy _, _⟩      => ("accuracy", 0, 0)
  | ⟨.carry _, _⟩         => ("carry", 0, 0)
  | ⟨.setCarry _ _, _⟩    => ("set carry", 0, 0)
  | ⟨.arrive a _ _ _, _⟩  => ("arrive", a, 0)
  | ⟨.bring a _ _ _, _⟩   => ("bring", a, 0)
  | ⟨.cluster _ _ _, _⟩   => ("cluster", 0, 0)
  | ⟨.activemask, v⟩      => ("activemask", (v.map (·.toNat)).getD 0, 0)
  | ⟨.initiate a _, _⟩    => ("initiate", a, 0)
  | ⟨.commit, _⟩          => ("commit", 0, 0)
  | ⟨.await k, _⟩         => ("await", k, 0)
  | ⟨.mbar _ a _, _⟩      => ("mbarrier", a, 0)
  | ⟨.pendingOf s, _⟩     => ("pending count", s.toNat, 0)
  | ⟨.issue, _⟩           => ("issue", 0, 0)
  | ⟨.fence _, _⟩         => ("fence", 0, 0)
  | ⟨.discard _ a _, _⟩   => ("discard", a, 0)
  | ⟨.forget _ a _, _⟩    => ("forget", a, 0)
  | ⟨.stackptr, _⟩        => ("stackptr", 0, 0)
  | ⟨.alloca k _, _⟩      => ("alloca", k, 0)
  | ⟨.restore p, _⟩       => ("restore", p, 0)
  | ⟨.track _ a k _, _⟩   => ("track", a, k)
  | ⟨.arriveAsync _ a _, _⟩ => ("arriveAsync", a, 0)
  | ⟨.sreg _, _⟩          => ("sreg", 0, 0)
  | ⟨.ctx, _⟩             => ("ctx", 0, 0)
  | ⟨.addrOf _, _⟩        => ("addrOf", 0, 0)
  | ⟨.load _ a _, _⟩      => ("load", a, 0)
  | ⟨.store _ a _ v, _⟩   => ("store", a, v.toNat)
  | ⟨.choose _ _, _⟩      => ("choose", 0, 0)
  | ⟨.fail _, _⟩          => ("fail", 0, 0)

/-- The record of a run of a program from a table of registers. -/
def record {α : Type} (p : Prog Eff α) (regs : List (Nat × Nat) := []) :
    List (Prog.Performed Eff) :=
  (p.log handle { regs }).1

def recorded {α : Type} (p : Prog Eff α) (regs : List (Nat × Nat) := []) :
    List (String × Nat × Nat) :=
  (record p regs).map describe

-- An addition reads its two sources and writes its destination, in that order, and nothing
-- else.
example : recorded (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 3), (1, 4)]
    = [("read", 0, 3), ("read", 1, 4), ("write", 2, 7)] := by decide +kernel
example : recorded (move u32 (.reg r0) (.imm (.s64 7))) = [("write", 0, 7)] := by
  decide +kernel
-- A body that fails performs nothing after the failure; an effect the handler fails on
-- is recorded without an answer and is the last.
example : recorded (move u32 (.reg r0) (.reg wide)) = [("fail", 0, 0)] := by decide +kernel
example : recorded (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 3)]
    = [("read", 0, 3), ("read", 1, 0)] := by decide +kernel
-- The record is that of the run: the second addition reads what the first wrote.
example : recorded (do let _ ← add u32 (.reg r0) (.reg r0) (.reg r0)
                       add u32 (.reg r1) (.reg r0) (.reg r0)) [(0, 3)]
    = [("read", 0, 3), ("read", 0, 3), ("write", 0, 6),
       ("read", 0, 6), ("read", 0, 6), ("write", 1, 12)] := by decide +kernel
-- Recording does not change the run (`Prog.log_run`).
example : Out.of ((add u32 (.reg r2) (.reg r0) (.reg r1)).log handle { regs := [(0, 3), (1, 4)] }).2
    = exec (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 3), (1, 4)] := by decide +kernel

/-! ### What the oracle must respect

A handler cannot test what was asked of the oracle, which is a proposition. This one
answers a boolean with `false` whatever was asked for. That the answers are permitted is a
condition on the record. -/

/-- What is asked of the oracle: the boolean `v`. -/
def mustBe (v : Bool) : Code.bool.type → Prop := fun (b : Bool) => b = v

/-- Ask for a boolean that is true. -/
def wantTrue : Prog Eff Code.bool.type := Sem.choose .bool (mustBe true)

/-- The record of asking for a boolean: one effect, answered with `false`. -/
theorem record_choose (ok : Code.bool.type → Prop) :
    record (Sem.choose .bool ok) = [⟨.choose .bool ok, some false⟩] := by
  unfold record Sem.choose
  rw [Prog.log_perform]
  rfl

-- The handler answers `false`, and the record shows that this answer was not permitted.
example : (exec wantTrue).map (fun r => Code.bool.toNat r.1) = .ok 0 := by decide +kernel
example : ¬ ∀ e ∈ record wantTrue, Eff.Admitted e := by
  unfold wantTrue
  rw [record_choose]
  simp [Eff.Admitted, Eff.admits, mustBe]
-- An answer that is permitted.
example : ∀ e ∈ record (Sem.choose .bool (mustBe false)), Eff.Admitted e := by
  rw [record_choose]
  simp [Eff.Admitted, Eff.admits, mustBe]
-- Only the oracle is bound: every answer in the record of an addition is permitted.
example : ∀ e ∈ record (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 3), (1, 4)],
    Eff.Admitted e := by
  intro e he
  have h : record (add u32 (.reg r2) (.reg r0) (.reg r1)) [(0, 3), (1, 4)]
      = [⟨.readReg r0, some 3⟩, ⟨.readReg r1, some 4⟩, ⟨.writeReg r2 7, some ()⟩] := by
    rfl
  rw [h] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [Eff.Admitted, Eff.admits]

end PTX.Tests.Effect
