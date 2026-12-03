module

public import PTXLean.Instructions.Common

/-!
# `activemask` (9.7.15.12)

```
activemask.b32 d;
```

**Status: pilot.** "`activemask` queries predicated-on active threads from the executing
warp and sets the destination `d` with 32-bit integer mask where bit position in the mask
corresponds to the thread's `laneid`. [...] An active thread will contribute 1 for its
entry in the result and exited or inactive or predicated-off thread will contribute 0."

## What it does

Which threads of a warp execute an instruction together is not in the model: a thread
takes its steps alone, and a schedule puts the steps of the threads in an order. So the
mask is an answer of the oracle (the effect `activemask`), and the kernel holds it to
what the model knows (`Interp.activeOk`):

* the bit of the executing thread is set: it is active, and its guard holds;
* no bit is set of a lane whose thread has exited, or that has no thread.

Nothing more is said. A thread that executes the instruction together with this one on
the device may, in a schedule of the model, be before the instruction or past it, so the
place of another thread says nothing about its bit; and a thread whose guard fails does
not execute the instruction, which only the device sees of the others. Each thread asks
by itself, so two threads that execute the instruction together, and get one mask on the
device, can get different masks here. A theorem about a kernel that uses the mask holds
for every mask of this kind.

On an RTX 5090 (`scripts/probes/activemask.py`): the threads of a warp get the mask of
the threads that are there (`0x000fffff` for twenty); threads that exited are not in it;
under a guard that holds for half the warp, that half gets the mask of that half; two
halves that go different ways to two instructions get the mask of their own half each;
and in a warp of which one half comes to the instruction later, after a loop, every
thread got the full mask.

## Forms

The type is `.b32`. The destination is a register of 32 bits (`ptxas` takes one of an
integer, bit or floating-point type, by the rules of 5.2.1), or a component of a vector
register of such a type; the bit bucket is none ("result discard mode is not allowed").
Not defined: a component of a vector register under a guard, which `ptxas` takes: on the
device such a write is not left out when the guard fails (`docs/deviations.md`, D1, seen
there for `mov` and `add`), and it is kept out of every instruction.

"Introduced in PTX ISA version 6.2", and it "requires `sm_30` or higher".

## Evidence

From the spec. The forms are compared with `ptxas` (`scripts/probes/instructions.sh`,
with an example for each probe in `Tests/Instructions/Activemask.lean`); the kernels of
`scripts/probes/activemask.py` are run in the model with the mask the device gave as the
answer of the oracle, as far as the instruction: the model's kernels read the register
and do not store it, and their loop is shorter.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Activemask

/-- `activemask.b32 d`. -/
structure Form where
  dst : LAtom
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 6.2", "requires `sm_30` or higher". -/
def feature : Feature := ⟨"activemask"⟩

/-- The destination can be written with the type. -/
def Form.typed (f : Form) : Bool := Sem.canWrite .b32 f.dst

def parse (i : LInstr) : Except DecodeError Form :=
  if i.mods != ["b32"] then invalid "activemask: the type is .b32"
  else
    match i.operands.mapM atom? with
    | some [d] =>
      if !(isRegister d && Sem.canWrite .b32 d) then
        invalid "activemask: the destination is a register of 32 bits"
      else if i.guarded && !Sem.guardSafe d then
        unsupported "activemask: a component of a vector register as destination, under a guard"
      else .ok ⟨d⟩
    | _ => invalid "activemask: one destination is expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

def features (_ : Form) : List Feature := [feature]

/-- The mask the oracle gives, held to what the model knows, goes to the destination. -/
def exec (f : Form) : Prog Eff Control :=
  Sem.activemask.bind fun m => (Sem.write .b32 f.dst m).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

end Activemask

end Instructions

end PTX
