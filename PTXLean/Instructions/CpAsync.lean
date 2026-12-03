module

public import PTXLean.Instructions.Address

/-!
# `cp.async` with its groups (9.7.10.28.3), and `cp.async.bulk` to an `mbarrier` (9.7.10.28.4.1)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `cp.async.ca.shared{::cta}.global [dst], [src], n` with `n` 4, 8 or 16, and `.cg` with 16; `cp.async.commit_group`; `cp.async.wait_group N`; `cp.async.wait_all` | a source size or a predicate that the source is ignored; the cache hints `.L2::cache_hint`, `.L2::64B`, `.L2::128B`, `.L2::256B` and a cache policy; 32-bit addressing; what `Instructions/Address.lean` does not define of an address |
| `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [dst], [src], size, [mbar]` | every other form of `cp.async.bulk` (to `.shared::cluster`, from shared memory, with `.bulk_group`, `.ignore_oob`, a cache hint, `.sem`, a report mechanism, `.multicast`); `cp.reduce.async.bulk`; the tensor copies |
| `cp.async.mbarrier.arrive{.noinc}{.shared{::cta}}.b64 [addr]` | through an address register of 32 bits |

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

## `cp.async.bulk`, tracked by an `mbarrier`

"`cp.async.bulk` is a non-blocking instruction which initiates an asynchronous bulk-copy
operation", here from global memory to the shared memory of the CTA. "The 32-bit operand
`size` specifies the amount of memory to be copied, in terms of number of bytes. `size`
must be a multiple of 16. If the value is not a multiple of 16, then the behavior is
undefined", and "the addresses `dstMem` and `srcMem` must be aligned to 16 bytes". With
`.mbarrier::complete_tx::bytes`, "the complete-tx operation, with `completeCount`
argument equal to amount of data copied in bytes, will be performed on the `mbarrier`
object specified by the operand `mbar`".

The data is copied in the step that initiates the copy, as for `cp.async`, sixteen bytes
at a time, as operations of an agent of its own (`Access.copy`). The completion is not
performed then: the copy gets a number (`Sem.issue`) and the object tracks it
(`Sem.track`), and the kernel delivers the complete-tx before a later operation on the
object, when the oracle says so (`Core/Memory/Mbarrier.lean`). So a wait for a phase whose
count of transactions has the bytes of the copy (they were expected) answers no while the
copy is in flight, as on the device (`scripts/probes/mbarrier.py --timing`). A phase the
bytes were not expected in can complete before the copy does.

Both addresses are multiples of 16 and both ranges stay in their memory space, also for a
size of 0, or the behaviour is undefined.

What was said of `cp.async` holds of a bulk copy with a wait at the `mbarrier` in the
place of the wait for a group: a statement about such a kernel holds of the device only
with `Trace.Synchronized`, and there the copy is before what a thread does after a wait
with acquire semantics that was answered yes for the phase its completion landed in. The
bulk copy is in the asynchronous proxy, so what its thread did before is not before it by
the order of the program (`Core/Trace/Basic.lean`): an access to the source or the
destination before the copy that conflicts with it is ordered with it only by something
else, such as a `fence.proxy.async` between the two, and without that the kernel is not
synchronized here.

## `cp.async.mbarrier.arrive` (9.7.15.16.18)

"Causes an arrive-on operation to be triggered by the system on the `mbarrier` object upon
the completion of all prior `cp.async` operations initiated by the executing thread. [...]
The arrive-on operation is asynchronous to execution of `cp.async.mbarrier.arrive`." So a
thread need not wait for its copies itself: whoever waits at the object does.

The instruction leaves a signal with the object (`Eff.arriveAsync`, `Mbar.Signal`), as a
bulk copy does, and the kernel delivers the arrival before a later operation on the
object, when the oracle says so. "When `.noinc` modifier is not specified, the pending
count of the `mbarrier` object is incremented by 1 prior to the asynchronous arrive-on
operation", so the object is initialized for the arrivals of the threads alone; with
`.noinc` the system's arrival "must be accounted for in the initialization". A pending
count beyond its limit is undefined.

The arrival is for the copies the thread has initiated so far, also those a wait of its
own has seen complete (`Copies.all`). In the trace each of them is before what a thread
does after a wait with acquire semantics that is answered yes for the phase the arrival
landed in; a copy the thread initiates after the instruction is not. The delivery adds
these edges and no others: what else of the thread is before the waiter is by other
synchronization.

Without a state space the address is generic, and one outside the shared memory of the
CTA is undefined: "if the address specified by `addr` doesn't fall within the address
window of `.shared::cta` state space then the behavior is undefined". So a `.global` or
`.local` variable is an operand without a state space, as for `ptxas`, and the instruction
is undefined when it executes; with `.shared` the variable is a `.shared` one. Follows the spec where `ptxas` takes more (STRICTER): `.noinc` comes
before the state space. On an RTX 5090 (`scripts/probes/mbarrier.py`): the phase
completes with the thread's arrival and the system's; with `.noinc` when the object was
initialized for both; with the system's alone; and without any copy before it.

## What is undefined in the step

* "Two or more `cp.async` operations within a `cp.async`-group copying data to the same
  location results in undefined behavior" (`Copies.clashes`, at the second of them).
* An access that faults: a destination or a source that is not a multiple of the size
  (on the device the launch ends with a misaligned-address error), or outside what is
  allocated.

Follows `ptxas` where it is narrower than the text of the spec: `.cg` goes with a size of
16 only, and a constant size of `cp.async.bulk` is a multiple of 16 from 0 to `2^20 - 16`
(for a size in a register that is not a multiple of 16 the spec has undefined
behaviour).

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
  /-- `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [dst], [src], size,
  [mbar]` -/
  | bulk (size : LAtom) (dst src mbar : Addr)
  /-- `cp.async.mbarrier.arrive{.noinc}{.shared{::cta}}.b64 [addr]`: the state space the
  instruction names, if it names one, and the address of the object. -/
  | arrive (noinc : Bool) (space : Option StateSpace) (mbar : Addr) (needs : List Feature)
deriving DecidableEq, Repr

/-- The addresses can be computed. -/
def Form.typed : Form → Bool
  | .copy _ dst src _ => dst.typed && src.typed
  | .bulk size dst src mbar =>
    dst.typed && src.typed && mbar.typed && Sem.canRead .u32 size
  | .arrive _ _ mbar _ => mbar.typed
  | _                 => true

/-- "Introduced in PTX ISA version 7.0", "requires `sm_80` or higher". -/
def feature : Feature := ⟨"cp.async"⟩

/-- "Support for sub-qualifier `::cta` introduced in PTX ISA version 7.8." -/
def ctaFeature : Feature := ⟨"cp.async with .shared::cta"⟩

/-- `cp.async.bulk`: "introduced in PTX ISA version 8.0", "requires `sm_90` or higher". -/
def bulkFeature : Feature := ⟨"cp.async.bulk"⟩

/-- "Support for `.shared::cta` as destination state space is introduced in PTX ISA
version 8.6." -/
def bulkCtaFeature : Feature := ⟨"cp.async.bulk to .shared::cta"⟩

/-- A constant that is no size of a bulk copy: not a multiple of 16, negative, or more
than `2^20 - 16` (`ptxas`; the count of transactions of an `mbarrier` goes to
`2^20 - 1`). -/
def oddConstant : LAtom → Bool
  | .imm c =>
    ((c.int?.map fun x =>
      x.1.toNat % 16 != 0 || (x.2 && decide (x.1.toInt < 0)) || decide (2 ^ 20 - 16 < x.1.toNat))).getD
      false
  | _      => false

/-- The state spaces a bulk copy can name. -/
def bulkSpaces : List String := ["shared", "shared::cta", "shared::cluster", "global"]

/-- The directions of a bulk copy, each with its completion mechanism (9.7.10.28.4.1): a
destination, a source, and how the completion is observed. -/
def bulkWays : List (String × String × String) :=
  [("shared::cta", "global", "mbarrier::complete_tx::bytes"),
   ("shared::cluster", "global", "mbarrier::complete_tx::bytes"),
   ("shared::cluster", "shared::cta", "mbarrier::complete_tx::bytes"),
   ("global", "shared::cta", "bulk_group")]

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
    if rest.head? == some "mbarrier" then
      match rest with
      | "mbarrier" :: "arrive" :: more =>
        let noinc := more.head? == some "noinc"
        let m1 := if noinc then more.drop 1 else more
        let named := m1.head?.filter fun sp => sp == "shared" || sp == "shared::cta"
        let m2 := if named.isSome then m1.drop 1 else m1
        if m2 != ["b64"] then
          invalid "cp.async.mbarrier.arrive: .noinc, .shared or .shared::cta, and the type \
            .b64 are expected, in this order"
        else
          match i.operands with
          | [a] =>
            (Addr.of a).bind fun p =>
              -- Without a state space the address is a generic one, and a `.global` or
              -- `.local` variable is an operand too (`ptxas` takes it): the address it
              -- gives is not one of the shared memory, which is undefined behaviour when
              -- the instruction executes.
              if !p.goesWith (named.map fun _ => .shared) then
                invalid "cp.async.mbarrier.arrive: the address is a register or a variable, \
                  which with a state space is a .shared one and without is not a .const \
                  or .param one"
              else if cfg.addressSize != .a64 then
                unsupported "cp.async.mbarrier.arrive: 32-bit addressing"
              else
                p.get.map fun addr =>
                  .arrive noinc (named.map fun _ => .shared) addr
                    (if named == some "shared::cta" then [ctaFeature] else [])
          | _ => invalid "cp.async.mbarrier.arrive: the address of an object is expected"
      | _ => invalid "cp.async.mbarrier: .arrive is expected"
    else if rest == ["bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] then
      match i.operands with
      | [d, s, .atom size, mb] =>
        (Addr.of d).bind fun pd => (Addr.of s).bind fun ps => (Addr.of mb).bind fun pm =>
          if !(pd.goesWith (some .shared) && ps.goesWith (some .global) &&
              pm.goesWith (some .shared)) then
            invalid "cp.async.bulk: the state space does not go with the address"
          else if !(isValue size && Sem.canRead .u32 size) then
            invalid "cp.async.bulk: the size is a register of 32 bits or a constant"
          else if oddConstant size then
            invalid "cp.async.bulk: a constant size that is not a multiple of 16 from 0 to \
              2^20 - 16"
          else if cfg.addressSize != .a64 then unsupported "cp.async.bulk: 32-bit addressing"
          else
            pd.get.bind fun dst => ps.get.bind fun src => pm.get.map fun mbar =>
              .bulk size dst src mbar
      | _ =>
        invalid "cp.async.bulk: a destination, a source, a size and an mbarrier are expected"
    else if (match rest with
        | "bulk" :: dst :: src :: more =>
          bulkSpaces.contains dst && bulkSpaces.contains src &&
            !(bulkWays.any fun w => w.1 == dst && w.2.1 == src && more.head? == some w.2.2)
        | _ => false) then
      invalid "cp.async.bulk: not a direction with its completion mechanism"
    else if rest.contains "bulk" then
      unsupported "cp.async.bulk: only from global memory to .shared::cta with an mbarrier"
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
  | .bulk _ _ _ _     => [bulkFeature, bulkCtaFeature]
  | .arrive _ _ _ needs => feature :: needs
  | _                 => [feature]

/-- Copy `k` times sixteen bytes, from `a` on to `d` on. -/
def chunks (src dst : Access) : Nat → Nat → Nat → Prog Eff Unit
  | _, _, 0     => .pure ()
  | a, d, k + 1 =>
    (Prog.perform (.load src a 16)).bind fun v =>
      (Prog.perform (.store dst d 16 v)).bind fun _ => chunks src dst (a + 16) (d + 16) k

/-- What the instructions do.

`cp.async.bulk`: the three addresses and the size are computed, the copy gets its number,
the `mbarrier` object begins to track it, and the bytes are copied as operations of that
copy.

`cp.async`: the two addresses are computed, the copy is initiated and gets its number,
and the bytes are loaded from global memory and stored to the shared memory of the CTA,
as operations of that copy (`Access.copy`).

`cp.async.commit_group`: the copies of the thread that are in no group become one.
`cp.async.wait_group n`: the thread has seen all but its `n` most recent groups complete.
`cp.async.wait_all`: both, with 0.

`cp.async.mbarrier.arrive`: the address of the object is computed, and the system will
arrive at the object for the copies of the thread (`Eff.arriveAsync`). -/
def exec : Form → Prog Eff Control
  | .bulk size dst src mbar =>
    (dst.eval (some .shared)).bind fun d =>
      (src.eval (some .global)).bind fun a =>
        (mbar.eval (some .shared)).bind fun m =>
          (Sem.read .u32 size).bind fun n => Sem.ctx.bind fun c =>
            if n.toNat % 16 != 0 then
              Sem.undefined (.violated "cp.async.bulk: a size that is not a multiple of 16")
            else if d.2 % 16 != 0 || a.2 % 16 != 0 then
              Sem.undefined (.violated "cp.async.bulk: an address that is not a multiple of 16")
            -- "The memory range [...] must not overflow the destination memory space", nor
            -- the source's.
            else if 2 ^ c.windows.spaceBits < d.2 % 2 ^ c.windows.spaceBits + n.toNat ||
                2 ^ 64 < a.2 + n.toNat then
              Sem.undefined (.violated "cp.async.bulk: a range that leaves its memory space")
            else
              Sem.issue.bind fun k =>
                (Sem.track m.1.space m.2 k n.toNat).bind fun _ =>
                  (chunks { a.1 with copy := some k, proxy := .async }
                    { d.1 with copy := some k, proxy := .async } a.2 d.2
                    (n.toNat / 16)).bind fun _ => .pure .next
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
  | .arrive noinc space mbar _ =>
    (mbar.eval space).bind fun m =>
      (Sem.arriveAsync m.1.space m.2 noinc).bind fun _ => .pure .next

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

end CpAsync

end Instructions

end PTX
