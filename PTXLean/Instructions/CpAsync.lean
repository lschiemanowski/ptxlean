module

public import PTXLean.Instructions.Address

/-!
# `cp.async`, `cp.async.commit_group`, `cp.async.wait_group`, `cp.async.wait_all` (9.7.10.28.3)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `cp.async.ca.shared{::cta}.global [dst], [src], n` with `n` 4, 8 or 16, and `.cg` with 16; `cp.async.commit_group`; `cp.async.wait_group N`; `cp.async.wait_all` | a source size or a predicate that the source is ignored; the cache hints `.L2::cache_hint`, `.L2::64B`, `.L2::128B`, `.L2::256B` and a cache policy; `cp.async.bulk` and `cp.reduce.async.bulk`; 32-bit addressing; what `Instructions/Address.lean` does not define of an address |

"`cp.async` is a non-blocking instruction which initiates an asynchronous copy operation
of data from the location specified by source address operand `src` to the location
specified by destination address operand `dst`. Operand `src` specifies a location in the
global state space and `dst` specifies a location in the shared state space." "Control
will return to the executing thread before the copy operation is complete."
`cp.async.commit_group` "creates a new `cp.async`-group per thread and batches all prior
`cp.async` instructions initiated by the executing thread but not committed to any
`cp.async`-group into the new" one. `cp.async.wait_group N` "will cause executing thread to
wait till only `N` or fewer of the most recent `cp.async`-groups are pending and all the
prior `cp.async`-groups committed by the executing threads are complete", and
`cp.async.wait_all` "is equivalent to" a commit and `cp.async.wait_group 0`.

## When the copy is performed

Here, in the step that initiates it: the source is read and the destination written at
once. The thread keeps which of its copies are in no group yet and which groups no wait
has seen complete (`Thread.copies`), and a wait takes no time.

That is one of the times a device may choose, and the others are not modelled. What makes
it enough is the trace (`Core/Trace/Basic.lean`). There the load and the store of a copy
are operations of an agent of its own, ordered after what its thread did before it
initiated the copy and before what the thread does after a wait that saw it complete, and
with nothing else. "Once an asynchronous copy operation is initiated, modifying the source
memory location [...] or reading from the destination memory location before the
asynchronous operation completes, exhibits undefined behavior" (9.7.10.28.1), and "writes
performed by `cp.async` operations are made visible to the executing thread only after"
its wait: every such access conflicts with an operation of the copy and is not ordered
with it, so the trace is not `Synchronized`. In a synchronized trace no operation of
another agent that conflicts with the copy lies between its initiation and the wait (a
load of the source may), and it makes no difference to what is loaded when in between the
copy is performed.

**So a statement about a kernel with `cp.async` holds of the device only together with
`Trace.Synchronized` of its traces, and only as a statement about what the threads load
and about the memory after the waits** (`docs/design.md`, 8.5 and 9.1). The step alone
gives a meaning to a load of the destination before the wait, which the spec does not. And
the state between the initiation and the wait already has the copied bytes, where a device
may still have the copy pending: a behaviour that ends just after a `cp.async` is
synchronized, and its shared memory is not what a device need have then. On an RTX 5090
such a load finds the copied bytes (`scripts/probes/cp.py`, `no wait`); nothing is taken
from that.

That a copy can be moved to the step that initiates it without changing what a
synchronized execution loads, and its memory after the waits, is argued, not proved; it
would be proved against a semantics in which a copy completes at a time of its own.

## What is undefined in the step

* "Two or more `cp.async` operations within a `cp.async`-group copying data to the same
  location results in undefined behavior" (`Copies.clashes`, at the second of them).
* An access that faults: a destination or a source that is not a multiple of the size
  (on the device the launch ends with a misaligned-address error), or outside what is
  allocated.

Follows `ptxas` where it is narrower than the text of the spec: `.cg` goes with a size of
16 only.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/CpAsync.lean`); kernels of one thread against an RTX
5090 (`scripts/probes/cp.py`, the same kernels in the model in the tests).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace CpAsync

/-- A decoded instruction of the family. -/
inductive Form where
  /-- `cp.async.{ca,cg}.shared.global [dst], [src], size` -/
  | copy (size : Nat) (dst src : Addr) (needs : List Feature)
  /-- `cp.async.commit_group` -/
  | commit
  /-- `cp.async.wait_group n` -/
  | wait (n : Nat)
  /-- `cp.async.wait_all` -/
  | waitAll
deriving DecidableEq, Repr

/-- The addresses can be computed. -/
def Form.typed : Form → Bool
  | .copy _ dst src _ => dst.typed && src.typed
  | _                 => true

/-- "Introduced in PTX ISA version 7.0", "requires `sm_80` or higher". -/
def feature : Feature := ⟨"cp.async"⟩

/-- "Support for sub-qualifier `::cta` introduced in PTX ISA version 7.8." -/
def ctaFeature : Feature := ⟨"cp.async with .shared::cta"⟩

/-- The instruction is one of these: `cp` is the opcode of the asynchronous copies. -/
def claims (i : LInstr) : Bool := i.opcode == "cp"

/-- The cache hints (9.7.10.28.3.1; PTX 7.4). -/
def hints : List String := ["L2::cache_hint", "L2::64B", "L2::128B", "L2::256B"]

/-- An operand that can follow the size: a register or a constant. -/
def isExtra : LOperand → Bool
  | .atom a => isValue a
  | _       => false

/-- Which form an instruction is, if it is one that is defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match i.mods with
  | "async" :: rest =>
    if rest.contains "bulk" then unsupported "cp.async.bulk: not defined yet"
    else
      match rest with
      | ["commit_group"] =>
        if i.operands.isEmpty then .ok .commit
        else invalid "cp.async.commit_group: no operand is expected"
      | ["wait_all"] =>
        if i.operands.isEmpty then .ok .waitAll
        else invalid "cp.async.wait_all: no operand is expected"
      | ["wait_group"] =>
        match i.operands with
        | [.atom (.imm c)] =>
          match c.int? with
          | some (x, signed) =>
            if signed && x.toInt < 0 then invalid "cp.async.wait_group: a negative number"
            else .ok (.wait x.toNat)
          | none => invalid "cp.async.wait_group: an integer constant is expected"
        | _ => invalid "cp.async.wait_group: one integer constant is expected"
      | cache :: space :: "global" :: more =>
        if !(cache == "ca" || cache == "cg") then invalid "cp.async: .ca or .cg is expected"
        else if !(space == "shared" || space == "shared::cta") then
          invalid "cp.async: the destination is .shared or .shared::cta"
        else if more.any (!hints.contains ·) || more.eraseDups.length != more.length then
          invalid "cp.async: a modifier the instruction does not have, or one twice"
        else
          match i.operands with
          | d :: s :: .atom (.imm c) :: extra =>
            (Addr.of d).bind fun pd => (Addr.of s).bind fun ps =>
              match c.int? with
              | none => invalid "cp.async: the size is an integer constant"
              | some (x, _) =>
                if !(x.toNat == 4 || x.toNat == 8 || x.toNat == 16) then
                  invalid "cp.async: the size is 4, 8 or 16"
                else if cache == "cg" && x.toNat != 16 then invalid "cp.async.cg: the size is 16"
                else if !(pd.goesWith (some .shared) && ps.goesWith (some .global)) then
                  invalid "cp.async: the state space does not go with the address"
                else if extra.length > 2 || !extra.all isExtra then
                  invalid "cp.async: after the size a source size or a predicate, and a cache \
                    policy, are expected"
                else if !more.isEmpty then unsupported "cp.async: the cache hints"
                else if !extra.isEmpty then
                  unsupported "cp.async: a source size, a predicate that the source is \
                    ignored, or a cache policy"
                else if cfg.addressSize != .a64 then unsupported "cp.async: 32-bit addressing"
                else
                  pd.get.bind fun dst => ps.get.map fun src =>
                    .copy x.toNat dst src (if space == "shared::cta" then [ctaFeature] else [])
          | _ => invalid "cp.async: a destination, a source and a size are expected"
      | _ => invalid "cp.async: not a form of the instruction"
  | "reduce" :: _ => unsupported "cp.reduce.async.bulk: not defined yet"
  | _ => invalid "cp: .async is expected"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

def features : Form → List Feature
  | .copy _ _ _ needs => feature :: needs
  | _                 => [feature]

/-- What the instructions do.

`cp.async`: the two addresses are computed, the copy is initiated and gets its number,
and the bytes are loaded from global memory and stored to the shared memory of the CTA,
as operations of that copy (`Access.copy`).

`cp.async.commit_group`: the copies of the thread that are in no group become one.
`cp.async.wait_group n`: the thread has seen all but its `n` most recent groups complete.
`cp.async.wait_all`: both, with 0. -/
def exec : Form → Prog Eff Control
  | .copy size dst src _ =>
    (dst.eval (some .shared)).bind fun d =>
      (src.eval (some .global)).bind fun a =>
        (Sem.initiate d.2 size).bind fun k =>
          (Prog.perform (.load { a.1 with copy := some k } a.2 size)).bind fun v =>
            (Prog.perform (.store { d.1 with copy := some k } d.2 size v)).bind fun _ =>
              .pure .next
  | .commit  => Sem.commit.bind fun _ => .pure .next
  | .wait n  => (Sem.await n).bind fun _ => .pure .next
  | .waitAll => Sem.commit.bind fun _ => (Sem.await 0).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end CpAsync

end Instructions

end PTX
