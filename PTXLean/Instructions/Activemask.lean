module

public import PTXLean.Instructions.Common

/-!
# `activemask` (9.7.15.12)

```
activemask.b32 d;
```

"`activemask` queries predicated-on active threads from the executing warp and sets the
destination `d` with 32-bit integer mask where bit position in the mask corresponds to the
thread's `laneid`. Destination `d` is a 32-bit destination register. An active thread will
contribute 1 for its entry in the result and exited or inactive or predicated-off thread
will contribute 0 for its entry in the result."

"Introduced in PTX ISA version 6.2", "requires `sm_30` or higher".

| Form | | Checked |
|---|---|---|
| `activemask.b32 d` | defined: the mask is an answer of the oracle, held to the bit of the executing thread and to no bit of a lane whose thread has exited or that has no thread (`Interp.activeOk`); it is written to `d`, a register of 32 bits or a component of a vector register | the device: the probe (twelve kernels, below), and random programs, in which the model is run with the device's mask and refuses a mask it does not allow |

**What the model does not enforce.** The section's "predicated-off thread will contribute 0"
(and its 0 for an "inactive" thread) is not enforced: the model cannot tell which threads
execute the instruction together, so the oracle may set the bit of such a thread. The masks
the model allows are a superset of those the device gives, so a theorem proved for every
allowed mask holds of the device; a tighter rule would need a change to the core.
| the same under a guard, with a component of a vector register as destination | **refused** (`unsupported`), as for every instruction: a guarded write to a component is what the core does not trust (`Sem.guardSafe`; `docs/deviations.md`, D1) | from the decision for every instruction; not run with `activemask` |
| `activemask` without the type, with another type (`.u32`, `.b64`), the type twice, with another modifier (`.sync`) | invalid: not the syntax; `ptxas` agrees | `ptxas` (`scripts/probes/instructions.sh`) |
| a destination that is not a register of 32 bits: a register of 16 or 64 bits, a predicate, a whole vector register, a constant, a special register (`%tid`), the bit bucket `_`; none, or two operands | invalid; `ptxas` agrees | `ptxas` |

## What "active" is in the model

The model has no warp that executes an instruction together: a thread takes its steps
alone, and a schedule puts the steps of the threads in an order. Which threads are
"active" with the executing one is therefore not a fact of a state of the model, and the
mask is an answer of the oracle (the effect `activemask`). The core holds the answer to
what a state does fix, and to nothing more (`Interp.activeOk`, checked when the instruction
executes, in the state of the schedule at that step):

* **The executing thread** has its bit set. It executes the instruction, so it is active,
  and its guard holds (under a guard that fails the core skips the instruction).
* **A lane that has no thread** (a partial warp: a CTA whose size is not a multiple of 32)
  has its bit clear: there is no thread there that could be active. The section names no
  such lane; the bit follows from "the active threads" of the warp, of which there is none
  in that lane. The device agrees (`part of a warp`, `a warp and a part`, the cases of 48
  threads).
* **A thread that has exited** has its bit clear: "exited [...] thread will contribute 0".
  Exited is the state at the step of the schedule: a thread that the schedule has not yet
  brought to its `exit` is running, and its bit may be set (an example of the tests).

**What is open, and the model leaves to the oracle.** The section does not say when a
thread that has not exited is "active" or "inactive" with the executing one. Two such
cases:

* **A thread that took the other side of a branch**, or that is behind or ahead at
  another instruction. On the device such a thread contributed 0 where the two sides of a
  branch reach two `activemask` instructions (`two ways`), and 1 where it went round a loop
  first and came to the same `activemask` later (`one way, later`): the warp came together
  there. That depends on where `ptxas` makes the threads of a warp meet again, which the
  section does not fix. The model sets no rule: the bit is the oracle's, 0 or 1.
* **A thread whose guard does not hold** at the same instruction ("predicated-off").
  The section gives it 0, but which other threads execute the instruction together with
  this one is the question above, which the model cannot answer: in a schedule of the
  model that thread may be anywhere in its program. The model sets no rule here either:
  the bit is the oracle's. On the device such threads contributed 0 (`guard`).

So the model says less than the device shows, and nothing the section contradicts: each
mask the device gave in the probe is an answer the model allows, and so are masks the
device does not give (the mask of the thread alone, or of all the threads that are there,
under a guard that fails for half of them). Each thread asks by itself, so two threads that
get one mask on the device can get different masks in the model. A theorem about a kernel
that uses the mask holds for every mask of this kind.

## Forms

The type is `.b32` only. `d` is written with `.b32`, which takes a register of any
fundamental type of 32 bits (5.2.1: a bit-size type is compatible with every type of its
size): `.b32`, `.u32`, `.s32`, `.f32` and `.f16x2`, or a component of a vector register of
such a type (`%v.w` of `.v4 .u32`, `%vf.y` of `.v4 .f32`). `ptxas` agrees with each, and
refuses registers of 16 and 64 bits ("Arguments mismatch"). **Where this follows `ptxas`**:
the bit bucket `_`, which 9.2 allows as a destination of "some instructions" without naming
them, is not a destination here; `ptxas` refuses it ("Result discard mode is not allowed
for instruction 'activemask'"). Nothing is marked `STRICTER`: the sweep found no form that
`ptxas` takes and the decoder refuses.

## Evidence

**The probe** `scripts/probes/activemask.py` runs twelve kernels on an RTX 5090, each
assembled with `ptxas -O0` for `sm_120` from PTX 7.0, and compares the masks every thread
stored with the recorded ones: `all` (32 threads), `part of a warp` (20), `two warps` (64),
`a warp and a part` (40), `exited`, `guard`, `two ways` and `one way, later` with 32
threads, and these four again with 48 threads (a full warp, and a warp with the lanes 0 to
15 only). The gate runs it at `-O0`. Run by hand on 2026-12-11 as
`scripts/gpu.sh python3 scripts/probes/activemask.py -O3`, with the optimizer of `ptxas`
on, every kernel gave the recorded masks (exit status 0).

**The tests** (`Tests/Instructions/Activemask.lean`) run each of the twelve kernels of the
probe in the model, as far as the instruction, with the masks the device gave as the answers of the
oracle, and show that each is allowed; they also show masks that are not allowed (a bit of
a lane without a thread, a mask without the executing thread's bit, the bit of a thread
that has exited). The model's kernels read the register and do not store it, and their loop
goes round three times where the device's goes round 100,000.

**Random programs** (`lake exe instrfuzz`, `genActivemask`): `activemask.b32` with a
register of `.b32`, `.u32`, `.s32` or `.f32` or a component of the fuzzer's vector register
as `d`, and with a guard, plain or negated. The program runs in one thread on the device,
lane 13 of a warp of fifteen whose other threads have branched to the end, so it shows one
situation only: the device's mask is logged, the model is run with it, and the step is
refused if the model does not allow it. The programs show that every mask the device gave
there is one the model allows and that the rest of the program agrees; they do not show
other threads being active. Of a guard that does not hold they show what random programs
show of any guard (`docs/protocol.md`, 4).

**Versions and targets.** The form names the feature `activemask` (`feature`), which the
feature table has from PTX 6.2 on `sm_30` and higher (`Instructions/Features.lean`).
`scripts/probes/gating.py` has the form under eighteen versions and nine targets. The
`ptxas` at hand has no target below `sm_75`: `sm_30` to `sm_72` are from the text of the
spec only.

The definition holds for a module assembled with `ptxas -O0`, which is what the model is of
(`docs/design.md`, 9.1).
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
