module

public import PTXLean.Instructions.Common

/-!
# `griddepcontrol` (9.7.15.14)

```
griddepcontrol.action;

.action   = { .launch_dependents, .wait }
```

"The `griddepcontrol` instruction allows the dependent grids and prerequisite grids as
defined by the runtime, to control execution": `.launch_dependents` "signals that specific
dependents the runtime system designated to react to this instruction can be scheduled as
soon as all other CTAs in the grid issue the same instruction or have completed"; `.wait`
"causes the executing thread to wait until all prerequisite grids in flight have completed
and all the memory operations from the prerequisite grids are performed and made visible to
the current grid."

| Form | | Checked |
|---|---|---|
| `griddepcontrol.launch_dependents` | defined: does nothing to the state of the model, and goes on to the next instruction | the device, in a launch without dependencies: the probe, with a guard and without, and random programs |
| `griddepcontrol.wait` | defined: the same | the same |
| either with a guard | defined: the guard is the core's | the probe, with a guard that holds for some threads of a warp and not for others |

Every form of the section is defined; none is refused as `unsupported`.

**The assumption.** The model is of one launch of one kernel. In the words of
`docs/coverage.md`, decision 6 ("What happens outside the launch", confirmed on
2026-12-03): "The machine is one launch with the memory it starts with. Other grids that
write the same memory [...] are all outside it", and the assumption is "no other grid runs
while the launch does. Then `griddepcontrol` has no effect". So the launch has no
prerequisite grid and no dependent grid. Under that:

* `.wait` waits until "all prerequisite grids in flight have completed" and their memory
  operations are visible: there is none, so there is nothing to wait for, and the thread
  goes on. It is not a barrier among the threads of the launch, and it orders none of their
  memory operations: the section speaks of the operations "from the prerequisite grids"
  only. So no event is put into the trace.
* `.launch_dependents` signals that dependents "can be scheduled": there is none to
  schedule. "A release fence preceding a `griddepcontrol.launch_dependents` in
  program-order synchronizes with the start of a dependent grid": with no dependent grid
  there is nothing it synchronizes with, and the instruction puts no event into the trace
  either. A fence before it is the fence's own (`Fence.lean`).

The program of either form is `pure .next`: nothing is read, nothing is written, and the
thread goes on (`behaves_exec`). The form keeps which action it is, so that what was written
is not lost.

**What the model does not cover.** A launch with dependencies: one that has a prerequisite
grid or a dependent grid (the runtime's programmatic dependent launch). There `.wait` can
hold a thread until other grids have completed and makes their memory visible, and
`.launch_dependents` can let another grid start while this one runs; the core has neither
other grids nor their memory, and nothing is claimed of such a launch. The Note of the
section ("If the prerequisite grid is using `griddepcontrol.launch_dependents`, then the
dependent grid must use `griddepcontrol.wait` to ensure correct functional execution") is a
rule for a pair of grids, and so outside the model too.

**How often.** "Repeated invocations of this instruction by threads in the current CTA will
have no additional side effects past that of the first invocation." The section allows a
thread or a CTA to execute either form any number of times, and calls nothing undefined: no
count, no order of the two actions, no rule for a thread that executes `.wait` and not
`.launch_dependents` or the reverse, or that executes neither. The model invents none: each
execution does nothing, the first as the later ones, which is what "no additional side
effects past that of the first" asks when the first has none.

**The forms.** The action is one modifier, `.launch_dependents` or `.wait`, exactly once,
and the instruction has no operand. Not PTX: no action (`griddepcontrol;`), both
(`griddepcontrol.wait.launch_dependents`, in either order), one twice, a type (`.b32`) or
any other modifier (`.sync`, `.uni`) beside the action, and any operand (a register, a
predicate, a constant, the bit bucket). `ptxas` refuses each of these
(`scripts/probes/instructions.sh`). Here the spec and `ptxas` agree, and no form is marked.

**Versions and targets** (`Instructions/Features.lean`). "Introduced in PTX ISA version
7.8", "Requires `sm_90` or higher": the feature `griddepcontrol`, `since 7 8 (.atLeast 90)`,
for both actions. `ptxas` says the same at the edges (`scripts/probes/instructions.sh`, whose
saved log records only whether it takes each case): with PTX 7.8 and `sm_90` it takes both,
with PTX 7.7 or with `sm_89` it does not. Its messages there, "Modifier '.wait' requires PTX
ISA .version 7.8 or later" and "Modifier '.wait' requires .target sm_90 or higher" (the same
with '.launch_dependents'), were read by hand on 2026-12-11, from the cases of
`griddepcontrol` in that script run alone with `-v` (exit status 0); they are not in the
saved logs.

**What the probe ran.** `scripts/probes/griddepcontrol.py`, on an RTX 5090 (`sm_120`) with
the module assembled by `ptxas -O0`, in an ordinary launch of one grid, the case the model
covers (no dependent launch is built): two CTAs of 32 threads, one warp each, in which each
thread computes
values from its index and from memory, stores them, loads them back and computes on, with
`griddepcontrol` between those instructions, under no guard, a guard that holds for some
threads, and its complement; each action alone, and both mixed. The kernel without any
`griddepcontrol` is run once, and each case once; that run and every case are compared
with the same expected words, those the arithmetic gives (computed in Python), and are equal
to them. The probe also reads the machine code `ptxas` made: `.wait` is an `ACQBULK` and
`.launch_dependents` a `PREEXIT`, and the sequence of these is that of the sites in the
kernel, so the instruction is in the program that ran, once for each site. The gate runs the
probe with `-O0`; a run with `-O3`, by hand through `scripts/gpu.sh` on 2026-12-11, had every
case ok (exit status 0), and is not in the saved logs. Random programs
are those of `lake exe instrfuzz`, which has both actions, with and without a guard.

**A guard that does not hold** is the core's: the instruction does nothing whatever it is,
and here it does nothing either way, so the model cannot tell a guard that holds from one
that does not. The probe has threads of one warp on both sides of a guard.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Griddepcontrol

/-- A decoded instruction: the action. -/
inductive Form where
  | launchDependents
  | wait
deriving DecidableEq, Repr

/-- "Introduced in PTX ISA version 7.8", "Requires `sm_90` or higher". -/
def feature : Feature := ⟨"griddepcontrol"⟩

/-- There is no register to read or write. -/
def Form.typed (_ : Form) : Bool := true

/-- Which form an instruction is: one action, and no operand. -/
def parse (i : LInstr) : Except DecodeError Form :=
  if !i.operands.isEmpty then invalid "griddepcontrol: the instruction has no operand"
  else
    match i.mods with
    | ["launch_dependents"] => .ok .launchDependents
    | ["wait"]              => .ok .wait
    | _ => invalid "griddepcontrol: one action, .launch_dependents or .wait, is expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available. -/
def features (_ : Form) : List Feature := [feature]

/-- Nothing the model has changes: under decision 6 of `docs/coverage.md` the launch has no
prerequisite grid to wait for and no dependent grid to signal. -/
def exec (_ : Form) : Prog Eff Control := .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `griddepcontrol` does** in a launch that is alone: nothing to the state, and
control goes on to the next instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} (f : Form) (s : Exec) :
    Interp.Behaves d id (exec f) s (.ok (.next, s)) :=
  Interp.behaves_pure _ _

end Griddepcontrol

end Instructions

end PTX
