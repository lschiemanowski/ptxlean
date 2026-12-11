module

public import PTXLean.Instructions.Common

/-!
# `pmevent` (9.7.21.3)

```
pmevent       a;    // trigger a single performance monitor event
pmevent.mask  a;    // trigger one or more performance monitor events
```

"Triggers one or more of a fixed number of performance monitor events, with event index or
mask specified by immediate operand a. `pmevent` (without modifier `.mask`) triggers a
single performance monitor event indexed by immediate operand a, in the range 0..15.
`pmevent.mask` triggers one or more of the performance monitor events. Each bit in the
16-bit immediate operand a controls an event." The events go to the performance counters,
whose relation to the events "is programmed via API calls from the host".

| Form | | Checked |
|---|---|---|
| `pmevent a`, `a` a constant from 0 to 15 | defined: does nothing to the state of the model, and goes on to the next instruction | the device: the probe at each edge of the range, with a guard and without, and random programs |
| `pmevent.mask a`, `a` a constant of 16 bits, 0 among them | defined: the same | the same, at `0`, `1`, `0x8000`, `0xff` and `0xffff` |
| either with a guard | defined: the guard is the core's | the probe, with a guard that holds for some threads of a warp and not for others |

Every form of the section is defined; none is refused as `unsupported`.

**What it does.** The state of the model is the registers, the memory and what the threads
of a launch share; it has no profiler, and the performance counters are not a part of it.
So the program of either form is `pure .next`: nothing is read, nothing is written, and the
thread goes on (`behaves_exec`). The form keeps the event or the mask all the same, so that
what was written is not lost. The device shows that the registers and the memory are as
without the instruction (`scripts/probes/pmevent.py`); it shows nothing of the counters, and
nothing is claimed of them.

**The operand.** It is "immediate": a constant, whose value the decoder reads as an integer
(`Const.int?`); a constant expression is folded first, so `pmevent (16-1)` is `pmevent 15`
and `pmevent.mask WARP_SZ` is the mask `0x20`. For `pmevent` the value is in the range
0..15, which the section states; for `pmevent.mask` it fits in 16 bits. A value outside is
not the operand the section has, and is invalid: `pmevent 16`, `pmevent -1`, `pmevent
WARP_SZ` (32), `pmevent.mask 0x10000`, `pmevent.mask -1` (a negative constant is not a
value of 16 bits). `ptxas` refuses each of these ("value '16' out of range, expected to be in
range [0..15]"). A mask that selects no event, `pmevent.mask 0`, is a 16-bit constant like
any other: the section says nothing of it, `ptxas` takes it, and it does what every form
does here, nothing to the state. A register, a component of one, a predicate, its
complement, a floating-point constant, a variable with or without an offset, the name of a
function or of the kernel, an address in brackets and the bit bucket are not the operand:
`ptxas` refuses each ("Arguments mismatch for instruction 'pmevent'"; for `_`, "Result
discard mode is not allowed"). Here the spec and `ptxas` agree, and no form is marked.

**The modifiers.** None, or `.mask` once. A type (`.u32`, `.b16`, also after `.mask`),
`.mask` twice, and any other modifier (`.uni`, `.sync`) are not PTX; `ptxas` refuses them.

**Versions and targets** (`Instructions/Features.lean`). "`pmevent` introduced in PTX ISA
version 1.4", "supported on all target architectures": the feature `pmevent`, `since 1 4`.
"`pmevent.mask` introduced in PTX ISA version 3.0", "requires `sm_20` or higher": the
feature `pmevent.mask`, `since 3 0 (.atLeast 20)`. In the versions of the project, from 7.0
on, both rows hold on every target, so they decide only for older modules. `ptxas` says the
same at the edges (`scripts/probes/instructions.sh`): `pmevent` with PTX 1.4 and `sm_10`,
not with 1.3; `pmevent.mask` with 3.0 and `sm_20`, not with 2.3 nor with `sm_13`.

**What the probe ran.** `scripts/probes/pmevent.py`, on an RTX 5090 with the module
assembled by `ptxas -O0`: a warp of 32 threads in which each thread computes values from its
index and from memory, stores them, loads them back and computes on, with `pmevent` and
`pmevent.mask` between those instructions, under no guard, a guard that holds for some
threads, and its complement; the forms `pmevent 0`, `1`, `7`, `15`, `(16-1)`, and
`pmevent.mask 0`, `1`, `0x8000`, `0xff`, `0xffff`, `WARP_SZ`. The kernel without any
`pmevent` is run once, and each case once; that run and every case are compared with the same
expected words, those the section's arithmetic gives (computed in Python), and are equal to
them. The probe also reads the machine code `ptxas` made: the operands of its `PMTRIG`
instructions, in order, are those of the `pmevent` sites in the order of the kernel (`2^k`
for event `k`, the mask itself for `.mask`), so the instruction is in the program that ran,
once for each site; the guard of a site is not compared there. Random programs are those of `lake exe instrfuzz`, which has both forms with a
constant at an edge of its range or within it, and guards.

**A guard that does not hold** is the core's: the instruction does nothing whatever it is,
and here it does nothing either way, so the model cannot tell a guard that holds from one
that does not. The probe has threads of one warp on both sides of a guard.
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Pmevent

/-- A decoded instruction: `pmevent a` with the event `a`, or `pmevent.mask a` with the mask
`a`. -/
inductive Form where
  | event (k : Fin 16)
  | mask (m : BitVec 16)
deriving DecidableEq, Repr

/-- "`pmevent` introduced in PTX ISA version 1.4", "supported on all target
architectures". -/
def feature : Feature := ⟨"pmevent"⟩

/-- "`pmevent.mask` introduced in PTX ISA version 3.0", "requires `sm_20` or higher". -/
def maskFeature : Feature := ⟨"pmevent.mask"⟩

/-- There is no register to read or write. -/
def Form.typed (_ : Form) : Bool := true

/-- The value of the operand, if it is an integer constant. -/
def constant? : List LOperand → Option Nat
  | [.atom (.imm c)] => c.int?.map (·.1.toNat)
  | _                => none

/-- Which form an instruction is: no modifier or `.mask`, and one immediate operand in the
range of the form. -/
def parse (i : LInstr) : Except DecodeError Form :=
  match i.mods with
  | [] =>
    match constant? i.operands with
    | some k => if h : k < 16 then .ok (.event ⟨k, h⟩)
                else invalid "pmevent: the event is a constant in the range 0..15"
    | none => invalid "pmevent: one operand, an integer constant, is expected"
  | ["mask"] =>
    match constant? i.operands with
    | some m => if m < 2 ^ 16 then .ok (.mask (BitVec.ofNat 16 m))
                else invalid "pmevent.mask: the mask is a constant of 16 bits"
    | none => invalid "pmevent.mask: one operand, an integer constant, is expected"
  | _ => invalid "pmevent: no modifier or .mask is expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- What the form needs to be available. -/
def features : Form → List Feature
  | .event _ => [feature]
  | .mask _  => [maskFeature]

/-- Nothing the model has changes: the performance counters are not a part of its state. -/
def exec (_ : Form) : Prog Eff Control := .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-- **What `pmevent` does**: nothing to the state, and control goes on to the next
instruction. -/
theorem behaves_exec {d : Decls} {id : ThreadId} (f : Form) (s : Exec) :
    Interp.Behaves d id (exec f) s (.ok (.next, s)) :=
  Interp.behaves_pure _ _

end Pmevent

end Instructions

end PTX
