module

public import PTXLean.Instructions.Common

/-!
# `shfl.sync` (9.7.10.6)

**Status: pilot, defined in part.**

| Defined | Not defined (decodes as `unsupported`) |
|---|---|
| `shfl.sync.mode.b32 d[\|p], a, b, c, membermask` with the modes `.up`, `.down`, `.bfly` and `.idx`; `a`, `b`, `c` and the mask are registers or integer constants | a component of a vector register as destination; `shfl` without `.sync`, which is deprecated |

"Exchange register data between threads of a warp. `shfl.sync` will cause executing
thread to wait until all non-exited threads corresponding to `membermask` have executed
`shfl.sync` with the same qualifiers and same `membermask` value before resuming
execution."

**It is a collective instruction** (`Semantics.collective`, `Step.step`): the threads the
mask names execute it together, in one step of the machine.

* On what **terms** a thread meets others (`meets`): the mode, which is the qualifier, and
  its mask. These are read first, and of them alone it depends whether threads meet.
* What a thread **offers** (`offer`): its `a`, and with it its `b` and its `c`.
  It is read only of a thread that takes part; if it cannot be read, as when `a` was
  never written, the step of the group is undefined.
* What a thread **does** when all have arrived (`accept`): it computes its source lane `j`
  and whether that lane is in range (`source`), takes the `a` of lane `j`, or its own if
  `j` is out of range, writes it to `d`, and writes whether it was in range to `p`.

So every `a` is read before any `d` is written: `shfl.sync.bfly.b32 r, r, 1, 31, m` swaps
the registers of neighbours.

**The source lane** is the spec's, with `lane` the `%laneid` of the thread, `bval` and
`cval` the low five bits of `b` and `c`, and `segmask` bits 8 to 12 of `c`:

```
maxLane = (lane & segmask) | (cval & ~segmask);   minLane = lane & segmask;
.up:    j = lane - bval;                       pval = (j >= maxLane)
.down:  j = lane + bval;                       pval = (j <= maxLane)
.bfly:  j = lane ^ bval;                       pval = (j <= maxLane)
.idx:   j = minLane | (bval & ~segmask);       pval = (j <= maxLane)
if (!pval) j = lane;   d = SourceA[j];   p = pval
```

**A lane that brings nothing.** "Results are undefined if a thread sources a register from
an inactive thread or a thread that is not in `membermask`", and the value of such a lane
"is unpredictable". That is said of the result, not of the behaviour: the thread gets
bits the oracle chooses, and `p` is still whether the lane was in range. On an RTX 5090
the bits are 0. A lane brings nothing if it is not named by the mask, has no thread, or
has exited.

**The thread itself not in its mask**: "the behavior of `shfl.sync` is undefined if the
executing thread is not in the `membermask`". That is undefined behaviour here
(`Step.meeting`).

**A guard that fails** skips the instruction for that thread alone, as everywhere. The
thread has then not executed it: the others go on waiting, until it executes a `shfl.sync`
that matches or exits. On the device two lanes exchange through two different
instructions, each under a guard that holds for one of them
(`scripts/probes/shfl.py`, `two-guards`).

**Which threads meet.** Those the mask names, by "the same qualifiers and same
`membermask` value": the mode and the mask, and not the position of the instruction. Two
`shfl.sync` in two branches meet (`two-sites`). Threads that name each other with
different modes or masks never meet, and wait.

**Targets.** What is defined is the rule for `sm_70` and higher. "For `.target sm_6x` or
below, all threads in `membermask` must execute the same `shfl.sync` instruction in
convergence, and only threads belonging to some `membermask` can be active when the
`shfl.sync` instruction is executed. Otherwise, the behavior is undefined." The form
names the feature `shfl.sync`, which the table has as the spec does, from PTX 6.0 on
`sm_30` and higher. That only the rule of `sm_70` is executed is the floor of a launch:
all the code of a module that is launched is for `sm_70` or higher (`LModule.inScope`).

Follows `ptxas` where the spec does not say: `d` and `a` are registers of 32 bits of any
type, `b` and `c` too, the mask is one of an integer or bit type; `a`, `b`, `c` and the
mask can be integer constants; a special register is not a source; the bit bucket is not
`d` but can be `p`; the modifiers come in any order.

A component of a vector register as destination is not defined, as for the other
instructions that are not a plain `mov` (`docs/deviations.md`, D1 and D2): it was not
compared with the device.

Checked: the decoder against `ptxas` (`scripts/probes/instructions.sh`, with an example
for each probe in `Tests/Instructions/Shfl.lean`); the source lane of every lane for
eight settings of mode, `b` and `c`, and kernels on a warp, against an RTX 5090 with the
module assembled by `ptxas -O0` (`scripts/probes/shfl.py`, the same file).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Shfl

/-- How the source lane is computed. -/
inductive Mode where
  | up | down | bfly | idx
deriving DecidableEq, Repr

def modes : List (String × Mode) :=
  [("up", .up), ("down", .down), ("bfly", .bfly), ("idx", .idx)]

/-- The mode as a number, for the key the threads have to agree on. -/
def Mode.code : Mode → Nat
  | .up => 0 | .down => 1 | .bfly => 2 | .idx => 3

/-- `shfl.sync.mode.b32 dst|p, a, b, c, mask`; `p` is there if the instruction has a second
destination. -/
structure Form where
  mode : Mode
  dst  : LAtom
  p    : Option LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
  mask : LAtom
deriving DecidableEq, Repr

/-- A predicate register, or the bit bucket. -/
def isPredDest : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | .bucket     => true
  | _           => false

/-- The operands of the form can be read and written. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .b32 f.dst && f.p.all (Sem.canWrite .pred ·) && Sem.canRead .b32 f.a &&
    Sem.canRead .b32 f.b && Sem.canRead .b32 f.c && Sem.canRead .u32 f.mask

/-- The destinations of an operand `d` or `d|p`. -/
def dests : LOperand → Option (LAtom × Option LAtom)
  | .atom d  => some (d, none)
  | .alt d p => some (d, some p)
  | _        => none

/-- Which form an instruction is, if it is one that is defined. -/
def parse (i : LInstr) : Except DecodeError Form :=
  let ms := i.mods.filterMap (modes.lookup ·)
  let count (m : String) : Nat := (i.mods.filter (· == m)).length
  if i.mods.any fun m => (modes.lookup m).isNone && m != "sync" && m != "b32" then
    invalid "shfl: a modifier or a type the instruction does not have"
  else if count "sync" > 1 || count "b32" > 1 then invalid "shfl: a modifier twice"
  else if count "b32" = 0 then invalid "shfl: the type .b32 is expected"
  else
    match ms with
    | []          => invalid "shfl: a mode is expected"
    | _ :: _ :: _ => invalid "shfl: more than one mode"
    | [mode]      =>
      if count "sync" = 0 then
        -- The deprecated instruction has four operands and no mask.
        if i.operands.length == 4 then unsupported "shfl without .sync, which is deprecated"
        else invalid "shfl: .sync is expected"
      else
        match i.operands with
        | [d, .atom a, .atom b, .atom c, .atom mask] =>
          match dests d with
          | none          => invalid "shfl: the destination is not a register or a pair"
          | some (dst, p) =>
            if !(isRegister dst && Sem.canWrite .b32 dst) then
              invalid "shfl: the destination is not a register of 32 bits"
            else if !p.all isPredDest then
              invalid "shfl: the second destination is not a predicate register"
            else if !([a, b, c, mask].all isValue && Sem.canRead .b32 a && Sem.canRead .b32 b &&
                Sem.canRead .b32 c && Sem.canRead .u32 mask) then
              invalid "shfl: an operand does not fit"
            else if !Sem.guardSafe dst then
              unsupported "shfl: a component of a vector register as destination"
            else .ok ⟨mode, dst, p, a, b, c, mask⟩
        | _ => invalid "shfl: a destination and four sources are expected"

def decode (i : LInstr) : Except DecodeError Form := (parse i).bind (checked Form.typed)

/-- The feature of `shfl.sync` as it is defined here: with the rule of `sm_70` and
higher for which threads meet. -/
def feature : Feature := ⟨"shfl.sync"⟩

/-! ## `shfl` without `.sync`: a removed form

`shfl.mode.b32 d[|p], a, b, c` (9.7.10.5): "introduced in PTX ISA version 3.0", "requires
`sm_30` or higher", "deprecated in PTX ISA version 6.0 in favor of `shfl.sync`", and "not
supported on `sm_70` or higher starting PTX ISA version 6.4". As `vote` without `.sync`
(`Instructions/Vote.lean`), it is decoded, so that the check of a module can say where it
is PTX, and has no program. No machine comes to it: from PTX 7.0 on the targets that
have it are below `sm_70`, and a launch asks that the module is of 7.0 or later and all
of its code for `sm_70` or higher (`LModule.inScope`). The program stops as `unsupported`.

Follows `ptxas` (with PTX 6.3, the one version at hand that has the form): the mode and
the type come in either order, and a component of a vector register is a destination. -/

/-- `shfl.mode.b32 dst|p, a, b, c`, without `.sync` and without a mask. -/
structure Legacy where
  mode : Mode
  dst  : LAtom
  p    : Option LAtom
  a    : LAtom
  b    : LAtom
  c    : LAtom
deriving DecidableEq, Repr

def Legacy.typed (f : Legacy) : Bool :=
  Sem.canWrite .b32 f.dst && f.p.all (Sem.canWrite .pred ·) && Sem.canRead .b32 f.a &&
    Sem.canRead .b32 f.b && Sem.canRead .b32 f.c

/-- The instruction is `shfl` without `.sync`. -/
def claimsLegacy (i : LInstr) : Bool := i.opcode == "shfl" && !i.mods.contains "sync"

def parseLegacy (i : LInstr) : Except DecodeError Legacy :=
  -- The mode and the type come in either order, as for `shfl.sync`.
  match i.mods.filter (· != "b32"), i.operands with
  | [m], [d, .atom a, .atom b, .atom c] =>
    match modes.lookup m, dests d with
    | none, _ => invalid "shfl: a mode is expected"
    | _, none => invalid "shfl: the destination is not a register or a pair"
    | some mode, some (dst, p) =>
      if i.mods.length != 2 then invalid "shfl: a mode and the type .b32 are expected"
      else if !(isRegister dst && Sem.canWrite .b32 dst) then
        invalid "shfl: the destination is not a register of 32 bits"
      else if !p.all isPredDest then
        invalid "shfl: the second destination is not a predicate register"
      else if !([a, b, c].all isValue && Sem.canRead .b32 a && Sem.canRead .b32 b &&
          Sem.canRead .b32 c) then
        invalid "shfl: an operand does not fit"
      -- A component of a vector register is a destination here: the form has no program,
      -- and what is asked of it is where it is PTX.
      else .ok ⟨mode, dst, p, a, b, c⟩
  | _, _ => invalid "shfl: a mode, the type .b32, a destination and three sources are \
      expected; with a mask, .sync"

def decodeLegacy (i : LInstr) : Except DecodeError Legacy :=
  (parseLegacy i).bind (checked Legacy.typed)

/-- `shfl` without `.sync`: PTX 3.0 and `sm_30`, and from PTX 6.4 below `sm_70` only. -/
def removedFeature : Feature := ⟨"shfl without .sync"⟩

def featuresLegacy (_ : Legacy) : List Feature :=
  DataType.b32.feature?.toList ++ [removedFeature]

/-- The form has no program: no module the model is for has it (`LModule.inScope`). -/
def execLegacy (_ : Legacy) : Prog Eff Control :=
  Sem.unsupported "shfl without .sync: a form of the targets below sm_70"

theorem typed_of_decodeLegacy {i : LInstr} {f : Legacy} (h : decodeLegacy i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

def features (_ : Form) : List Feature := DataType.b32.feature?.toList ++ [feature]

/-- **The source lane of a thread**, and whether it is in range: for the lane of the
thread and its `b` and `c`. Out of range, the source is the thread's own lane. -/
def source (mode : Mode) (lane b c : Nat) : Nat × Bool :=
  let bval := b % 32
  let cval := c % 32
  let seg := c / 256 % 32
  -- `~segmask`, in five bits
  let rest := 31 - seg
  let maxLane := (lane &&& seg) ||| (cval &&& rest)
  let minLane := lane &&& seg
  match mode with
  | .up   => if maxLane + bval ≤ lane then (lane - bval, true) else (lane, false)
  | .down => if lane + bval ≤ maxLane then (lane + bval, true) else (lane, false)
  | .bfly => if lane ^^^ bval ≤ maxLane then (lane ^^^ bval, true) else (lane, false)
  | .idx  =>
    if minLane ||| (bval &&& rest) ≤ maxLane then (minLane ||| (bval &&& rest), true)
    else (lane, false)

/-- On what terms a thread meets others: the instruction and its mode, and the lanes its
mask names. The first number of the key is the instruction's (0 for `shfl.sync`, 1 for
`vote.sync`): the kernel compares keys and not instructions, so that two `shfl.sync` of
the same text at two places meet, and a thread at one collective instruction must not
meet a thread at another. -/
def meets (f : Form) : Prog Eff Meet :=
  (Sem.read .u32 f.mask).bind fun mask => .pure { key := [0, f.mode.code], mask := mask.toNat }

/-- What a thread offers: its `a`, and with it its `b` and its `c`, which are for itself. -/
def offer (f : Form) : Prog Eff (List Nat) :=
  (Sem.read .b32 f.a).bind fun a => (Sem.read .b32 f.b).bind fun b =>
    (Sem.read .b32 f.c).bind fun c => .pure [a.toNat, b.toNat, c.toNat]

/-- The `a` a thread at `lane` gets from lane `j`: its own if `j` is its lane; what that
lane brought; or, if the lane brought nothing, bits the oracle chooses. -/
def taken (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) (j : Nat) :
    Prog Eff (BitVec 32) :=
  if j == lane then .pure (BitVec.ofNat 32 (own.getD 0 0))
  else
    match table j with
    | some d => .pure (BitVec.ofNat 32 (d.getD 0 0))
    | none   => Sem.choose (.bits 32)

/-- What a thread does when all have arrived: it takes the `a` of its source lane and
writes it to `d`, and whether the lane was in range to `p`. -/
def accept (f : Form) (lane : Nat) (own : List Nat) (table : Nat → Option (List Nat)) :
    Prog Eff Control :=
  let src := source f.mode lane (own.getD 1 0) (own.getD 2 0)
  (taken lane own table src.1).bind fun v =>
    (Sem.write .b32 f.dst v).bind fun _ =>
      match f.p with
      | some p =>
        (Sem.write .pred p (BitVec.ofNat _ src.2.toNat)).bind fun _ => Prog.pure Control.next
      | none => Prog.pure Control.next

/-- The form as the threads execute it together. -/
def collective (f : Form) : Collective :=
  { meets := meets f, offer := offer f, accept := accept f }

/-- The form is not executed by one thread. -/
def exec (_ : Form) : Prog Eff Control :=
  Sem.unsupported "shfl.sync: the threads it names execute it together"

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {i : LInstr} {f : Form} (h : decode i = .ok f) : f.typed = true :=
  typed_of_bind_checked h

/-! ## What the three programs do

For the laws of a step of the group (`Instructions/Steps.lean`). -/

section Laws

variable {d : Decls} {id : ThreadId}

/-- The terms of a form whose mask reads as `mk`: its mode, and the lanes of `mk`. -/
theorem run_meets {s : Exec} (f : Form) {mk : BitVec DataType.u32.width}
    (hm : Interp.Reads d id .u32 f.mask s mk) :
    Interp.run d id (meets f) s = .ok (⟨[0, f.mode.code], mk.toNat⟩, s) := by
  unfold meets
  rw [Interp.run_bind_of_ok _ _ hm]
  rfl

/-- What a form offers whose sources read as `a`, `b` and `c`. -/
theorem run_offer {s : Exec} (f : Form) {a b c : BitVec DataType.b32.width}
    (ha : Interp.Reads d id .b32 f.a s a) (hb : Interp.Reads d id .b32 f.b s b)
    (hc : Interp.Reads d id .b32 f.c s c) :
    Interp.run d id (offer f) s = .ok ([a.toNat, b.toNat, c.toNat], s) := by
  unfold offer
  rw [Interp.run_bind_of_ok _ _ ha, Interp.run_bind_of_ok _ _ hb, Interp.run_bind_of_ok _ _ hc]
  rfl

/-- A thread takes what its source lane brought, if that lane brought something; the
oracle is not asked. For its own lane that is its own `a`. -/
theorem taken_of_table {lane : Nat} {own : List Nat} {table : Nat → Option (List Nat)} {j : Nat}
    {dj : List Nat} (h : table j = some dj) (hown : j = lane → dj.getD 0 0 = own.getD 0 0) :
    taken lane own table j = .pure (BitVec.ofNat 32 (dj.getD 0 0)) := by
  unfold taken
  by_cases e : j = lane
  · rw [if_pos (by simp [e]), hown e]
  · rw [if_neg (by simp [e]), h]

/-- **What the accept of a form without a second destination does**, when its source
lane brought something: the destination is set to what was taken, nothing else changes,
and control goes on. -/
theorem behaves_accept {s : Exec} (f : Form) {lane : Nat} {own : List Nat}
    {table : Nat → Option (List Nat)} {v : BitVec 32} (hp : f.p = none)
    (ht : taken lane own table (source f.mode lane (own.getD 1 0) (own.getD 2 0)).1 = .pure v)
    (hw : Interp.Writes d id .b32 f.dst s) :
    Interp.Behaves d id (accept f lane own table) s
      (.ok (.next, Interp.setDest id .b32 f.dst v s)) := by
  have e : accept f lane own table =
      (Sem.write .b32 f.dst v).bind fun _ => Prog.pure Control.next := by
    unfold accept
    simp only [ht, Prog.pure_bind, hp]
  rw [e]
  exact (hw.behaves_bind v _ _).mpr (Interp.behaves_pure _ _)

/-- A thread whose source lane is another one that brought nothing asks the oracle. -/
theorem taken_of_none {lane : Nat} {own : List Nat} {table : Nat → Option (List Nat)} {j : Nat}
    (h : table j = none) (hne : j ≠ lane) : taken lane own table j = Sem.choose (.bits 32) := by
  unfold taken
  rw [if_neg (by simp [hne]), h]

/-- **What the accept of a form without a second destination does, when its source lane
brought nothing.** The oracle is asked for 32 bits; any answer is permitted. The
destination is set to the answer, the answer is used up, and control goes on. -/
theorem behaves_accept_asked {s s' : Exec} (f : Form) {lane : Nat} {own : List Nat}
    {table : Nat → Option (List Nat)} {bits : BitVec 32} (hp : f.p = none)
    (ht : taken lane own table (source f.mode lane (own.getD 1 0) (own.getD 2 0)).1 =
      Sem.choose (.bits 32))
    (hask : Interp.ask (.bits 32) s = .ok (bits, s')) (hw : Interp.Writes d id .b32 f.dst s) :
    Interp.Behaves d id (accept f lane own table) s
      (.ok (.next, Interp.setDest id .b32 f.dst bits s')) := by
  have e : accept f lane own table =
      (Sem.choose (.bits 32)).bind fun v =>
        (Sem.write .b32 f.dst v).bind fun _ => Prog.pure Control.next := by
    unfold accept
    simp only [ht, hp]
    rfl
  rw [e, Interp.behaves_choose_bind hask trivial]
  exact ((hw.of_ask hask).behaves_bind bits _ _).mpr (Interp.behaves_pure _ _)

/-- Thirty-two bits, as a number, are an answer the oracle can give for them. -/
theorem ofNat?_toNat (v : BitVec 32) : (Code.bits 32).ofNat? v.toNat = some v := by
  show (if v.toNat < 2 ^ 32 then some (BitVec.ofNat 32 v.toNat) else none) = some v
  rw [if_pos v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Laws

/-! ## The source lane -/

/-- Out of range, the source is the thread's own lane. -/
theorem source_of_not_inRange {mode : Mode} {lane b c : Nat}
    (h : (source mode lane b c).2 = false) : (source mode lane b c).1 = lane := by
  unfold source at h ⊢
  cases mode <;> simp only at h ⊢ <;> split <;> simp_all

/-- `.bfly` with the whole warp as one segment and no clamp exchanges a lane with the one
whose number differs in the bits of `b`. -/
theorem source_bfly (lane b : Nat) (hl : lane < 32) :
    source .bfly lane b 31 = (lane ^^^ (b % 32), true) := by
  have h : lane ^^^ (b % 32) < 32 :=
    Nat.xor_lt_two_pow (n := 5) hl (Nat.mod_lt _ (by decide))
  simp [source]
  omega

end Shfl

end Instructions

end PTX
