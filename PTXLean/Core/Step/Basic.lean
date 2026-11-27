module

public import PTXLean.Core.InstrDef
public import PTXLean.Core.Interp
public import PTXLean.Core.Step.Call

/-!
# Steps: definitions

One step of one thread: it executes the instruction it is at, as one transition.

```
Step.thread
├─ find the instruction the thread is at
├─ record that its CTA has started
├─ run the program of the instruction     (the instruction set says what it is)
│    └─ under its guard                   (the kernel handles guards)
└─ apply the control result to the thread (next, jump, phase, call, ret, exit)
```

**Atomic.** A step gives the state after the whole instruction, or stops. If the program
stops anywhere, nothing of it is kept.

**Guards.** A guard is a predicate register or a special register that is a predicate,
possibly negated (`@p`, `@!p`). The kernel reads it, as any instruction reads an operand
of type `.pred`; if it is false the instruction is skipped and the thread goes to the next
one. A guard that was never written is undefined behaviour. A guard decides whether an
instruction is entered: it is read when the thread comes to the instruction, not again
while the instruction is in progress.

**Phases.** An instruction that waits stays where it is, in a later phase (`phase k`).
How a form says what it does in a later phase is not settled (`InstrDef.lean`), so a
thread that is in a later phase takes no step: it stops as `unsupported`. Running the
program of the instruction again would be wrong twice over: it is the program of the
first phase, and it would read the guard again.

**Behaviours.** `Step.thread` is the step as executed: it takes whatever the oracle says.
`Step.Behaves` is what a step can do: the oracle respected what the instruction asked of
it, and the step ended in this state or with this failure (of the instruction, or of
applying its control result). A step for which the oracle has no answer is no behaviour.
An instruction that is skipped asks nothing of the oracle.

**Control.** The program of an instruction ends with one control result
(`Effect/Basic.lean`), and the kernel applies it to the thread:

* `next`: to the next instruction;
* `jump pc`: to the instruction at `pc` of the current function, which must exist;
* `phase k`: stay at the instruction, in phase `k` (see below);
* `call c`: the kernel makes the call (`Step.call`, in `Step/Call.lean`): the callee
  gets a frame and its arguments, and the thread is at its first instruction. Where the
  frame variables of the callee are is asked of the oracle, so applying a control result
  can use up answers;
* `ret`: in the kernel function the thread ends (9.7.14.6: "a return instruction executed
  in a top-level entry routine will terminate thread execution"); from a call, the return
  values go to the caller, which goes on after its `call` (`Step.ret`);
* `exit`: the thread ends.

A thread that ends gives up its calls and its local memory.

**The end of a function body.** A thread that has gone past the last instruction of a body
is not at an instruction, and a step stops as `unsupported`. The spec does not say what
happens there. `ptxas` accepts a kernel without a final `ret`, and on an RTX 5090 it ends
like one with it; the core makes no rule of that.

Not here yet: steps of a group of threads, steps of the environment, waiting (a phase with
a condition), and the choice of which thread steps next, which comes with `Run`.
-/

@[expose] public section

namespace PTX

universe u

/-- The operand a guard reads. -/
def PredRef.atom : PredRef → LAtom
  | .reg r  => .reg r
  | .sreg r => .sreg r

namespace Step

variable {Form : Type u}

/-- A program under a guard: it runs if there is no guard or the guard holds; otherwise
the instruction is skipped. The pair is the predicate and whether it is negated. -/
def guarded (g : Option (PredRef × Bool)) (p : Prog Eff Control) : Prog Eff Control :=
  match g with
  | none => p
  | some (ref, negated) =>
    (Sem.read .pred ref.atom).bind fun v => if (v != 0) != negated then p else .pure .next

/-- What a thread does at an instruction: the program the instruction set gives its form,
under its guard. -/
def program (sem : Semantics Form) (st : LStmt Form) : Prog Eff Control :=
  guarded st.guard (sem.exec st.form)

/-- The number of instructions of the function the thread is in. -/
def bodyLength (m : LModule Form) (t : Thread) : Nat :=
  ((t.top?.bind fun f => m.funcs[f.func]?.bind (·.body)).map (·.length)).getD 0

/-- Apply the control result of an instruction to the thread that executed it, with the
answers the oracle has left: the thread afterwards, and the answers still left. Only a
call asks the oracle; `w` are the windows of the launch, which say where a frame can
be. -/
def control (m : LModule Form) (w : Windows) (t : Thread) (c : Control) (o : List Nat) :
    Except Stop (Thread × List Nat) :=
  match c with
  | .next    => .ok (t.modifyTop (·.advance), o)
  | .jump pc =>
    if pc < bodyLength m t then .ok (t.modifyTop (·.jump pc), o)
    else Interp.unsupported "a jump to a position the function does not have"
  | .phase k => .ok (t.modifyTop fun f => { f with phase := k }, o)
  | .call c  => call m w t c o
  | .ret     => (ret m t).map (·, o)
  | .exit    => .ok (t.halt, o)

/-- The instruction thread `id` is at. -/
def stmt? (m : LModule Form) (M : Machine) (id : ThreadId) : Option (LStmt Form) :=
  (M.thread? id).bind (·.stmt? m)

/-- The phase thread `id` is in at its instruction; 0 when it has just come to it. -/
def phase (M : Machine) (id : ThreadId) : Nat :=
  (((M.thread? id).bind (·.top?)).map (·.phase)).getD 0

/-- The state a step of thread `id` begins from: its CTA has started. -/
def enter (id : ThreadId) (s : Exec) : Exec :=
  { s with machine := s.machine.markStarted id.cta }

/-- One step of thread `id`: it executes the instruction it is at. -/
def thread (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) :
    Except Stop Exec :=
  match stmt? m s.machine id with
  | none    => Interp.unsupported "a thread that is not at an instruction"
  | some st =>
    if phase s.machine id = 0 then
      (Interp.exec m id (program sem st) (enter id s)).bind fun (c, s') =>
        (Interp.thread id s').bind fun t =>
          (control m s'.machine.launch.layout.windows t c s'.oracle).map fun (t', o) =>
            { Interp.setThread id t' s' with oracle := o }
    else Interp.unsupported "an instruction in a phase after the first"

/-- The oracle respected what the instruction of this step asked of it. -/
def Admitted (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec) : Prop :=
  ∀ st d, stmt? m s.machine id = some st → phase s.machine id = 0 →
    Interp.decls? m (enter id s).machine id = some d →
    Interp.Admitted d id (program sem st) (enter id s)

/-- What a step of thread `id` can do: the oracle respected what was asked of it, and the
step ended in this state, or with this failure. The failures are those of the instruction
and of applying its control result; that the oracle has no answer is not among them. -/
def Behaves (sem : Semantics Form) (m : LModule Form) (id : ThreadId) (s : Exec)
    (out : Except Failure Exec) : Prop :=
  Admitted sem m id s ∧ thread sem m id s = out.mapError .failed

end Step

end PTX
