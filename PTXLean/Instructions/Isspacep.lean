module

public import PTXLean.Instructions.Cvta

/-!
# `isspacep` (9.7.10.22)

```
isspacep.space  p, a;    // result is .pred
.space = { .const, .global, .local, .shared{::cta, ::cluster}, .param{::entry} };
```

"Write predicate register `p` with 1 if generic address `a` falls within the specified
state space window and with 0 otherwise. Destination `p` has type `.pred`; the source
address operand must be of type `.u32` or `.u64`."

| Form | | Checked |
|---|---|---|
| `isspacep.space p, a`, `a` a 64-bit register or a component of one (`.u64`, `.s64`, `.b64`), for each of the eight spellings | defined: 1 where the generic address is in the window of the space (`holds`), else 0 | the device: the probe, for each spelling, at the first and last byte of each window and one byte outside on both sides, in a variable of each space, at 0 and at the pointer the host passed; two CTAs in a cluster; guards; beside `cvta.to`; random programs, for each spelling, of the addresses of the arrays, of `pbuf` and of the host pointer, and under a guard |
| the same with `a` an integer constant, read as a generic address of 64 bits | defined, as for a 64-bit register (D32 applies, D33 does not) | the device: the probe, 0 and 4096 (in no window) with each spelling; other constants by the model only |
| the same with `a` a register of 32 bits (`.u32`, `.s32`, `.b32`) for `.local`, `.shared`, `.shared::cta` and `.shared::cluster` | defined: the address zero-extended (6.4.1) | the device: the probe, seven values and a `.s32` register; not in the random programs (below) |
| the same for `.const`, `.global`, `.param` and `.param::entry` | **refused** (`unsupported`; `docs/deviations.md`, D33) | the probe checks what the device does |
| `isspacep.shared::cluster` of an address of the shared window outside the shared memory of the CTAs of the cluster | **refused** (`unsupported`; D32) | the probe checks what the device does |
| a register or a name with an offset as `a` | **invalid** where `ptxas` takes it (`STRICTER`) | `ptxas` |
| a floating-point constant, a 16- or 8-bit register, a floating-point, predicate or 128-bit register, a vector, a special register, a name as `a` | **invalid**, as for `ptxas` | `ptxas` |
| every form in a module with `.address_size 32` | **refused** (`unsupported`): 32-bit addressing, as for `cvta`, `ld` and `st` | the spec only |

**The meaning is the core's** (`Memory/Address.lean`; `docs/design.md`, 7.2), read as
`cvta` reads each space (`Cvta.lean`, `Cvta.Space`): `Windows.inSpace` for a space with a
window, with the rank of the CTA for `.shared` and `.shared::cta` (from `%cluster_ctarank`,
`Cvta.place`), so that of the shared window only the CTA's own slice counts;
`Windows.inCluster` for `.shared::cluster`, the slices of the CTAs of the cluster
(`%cluster_nctarank`). `.param` is `.param::entry`, the window of the kernel parameters;
`.shared` is `.shared::cta`.

**Two readings of `.shared::cta`.** The Description says "1 if generic address `a` falls
within the specified state space window"; the Note says "`isspacep.shared::cta` will return
1 only if the address is of a variable declared in the executing CTA". They differ for an
address of the CTA's slice that belongs to no declared variable: on the layout of the tests,
`0x700200ffffff`, the last byte of the slice of rank 0, with `s` at `0x400` to `0x43f` of
the slice. The model follows the Description, the window: 1 there. The device answers 1 too
(the probe, `model: windows`, the last byte of the CTA's shared memory, and the next byte
after `s`, `s+64`): the shared window of a CTA is its 16 MB slice, whatever it declares.

**`.global`.** Global memory has no window in the core: "a generic address maps to global
memory unless it falls within the window for const, local, or shared memory. The Kernel
Function Parameters (`.param`) window is contained within the `.global` window" (6.4.1.1),
and the section: "`isspacep.global` returns 1 for Kernel Function Parameters". So
`isspacep.global` is 0 for an address in the window of `.const`, of `.local` or of shared
memory (the whole shared window, also the slice of another CTA), 1 in the window of the
kernel parameters (`global_of_param`), and 1 outside every window, `0` and the pointer the
host passed among them. The device agrees in each class (the probe, `model: windows` and
`model: cluster`).

**`isspacep` and `cvta.to`.** `isspacep.space` of a generic address is 1 exactly where
`cvta.to.space` converts it (`holds_eq_isSome_fromGeneric`: the test is the domain of
`Cvta.fromGeneric`), and there `cvta.space` gives the address back (`toGeneric_of_holds`).
Where it is 0 `cvta.to` is undefined, as its section says. The instruction `cvta.to.param`
refuses more: an address in the window of the kernel parameters but outside the first
element of every kernel parameter (`Cvta.paramReason`), since a program cannot tell it from
an address of a later element of an array parameter. `isspacep.param` still answers 1 there:
it is about the window, and the section says so ("returns 1 if the generic address falls
within the window of Kernel Function Parameters"). On the device the two agree on every
address of the probe where `isspacep` is true (`model: beside cvta.to`).

**`.shared::cluster`.** "`isspacep.shared::cluster` will return 1 for every shared memory
address that is accessible to the threads in the cluster" (`cluster_iff`: the union of
`.shared::cta` over the ranks of the cluster). An address of the shared window in the slice
of a rank outside the cluster is no CTA's of the cluster (5.1.7); the device answers 1 there
(D32), so that case is refused, by the program, which knows the size of the cluster.

**The source.** "The source address operand must be of type `.u32` or `.u64`": a register,
or a component of a vector register, of 64 or 32 bits that goes with those types (5.2.1:
also `.s64`, `.b64`, `.s32`, `.b32`); not a special register (`ptxas`: "Special register
argument not allowed"), and not a 16- or 8-bit register, which `ptxas` rejects and the
section does not allow (for `ld` and `st` such registers are D31). An integer constant is
an operand (4.5) of a type compatible with `.u64` (6.1), and the section has no rule that
asks for a register: it is defined, read as a generic address of 64 bits
(`isspacep.global p, 4096`; `ptxas` takes it); a floating-point constant is not
(`ptxas`: "Arguments mismatch"). `ptxas` takes more than the section, and the decoder
follows the spec: a register with an offset (`%d+4`) and a name with an offset (`g+4`; a
name alone `ptxas` rejects) are address expressions, for which the section has no
production; such expressions are operands of the memory instructions, `mov` and `cvta`
only (`STRICTER`).

**A source of 32 bits.** In a module with `.address_size 64`, `ptxas` takes `.u32` for
`isspacep` (not for `cvta`). The address is zero-extended (6.4.1): on the device, whose
windows lie above `2^32`, such an address is in no window, and for `.local` and the shared
spellings that is what the device answers. For `.const` and `.param` the device compares the
32 bits with the low 32 bits of the bounds of the window, and `.global` takes that `.const`
test out (D33); these four spellings with a source of 32 bits are refused. The random
programs have no source of 32 bits: the windows of their model lie below `2^32`, so the low
32 bits of an address of a window are an address of the window there and not on the device.

**The destination and the guard.** `p` is a predicate register; not a component, the bit
bucket or `!p` (`ptxas`: "Result register required"), nor `p|q` ("Predicate output not
allowed"). A guard is the core's. On the device a guard that does not hold leaves the
predicate as it was (the probe, `model: guards`: every spelling, an address inside and one
outside its window; where the guard is another predicate the destination is first set to
the complement of the answer; a self-guarded destination is its own guard and starts as the
guard needs it, so `@%p isspacep %p` with `%p` false and the answer 0, and `@!%p` with `%p`
true and the answer 1, cannot show a write. 128 cases, 64 of them under a guard that does
not hold, 48 of those showing a write if there were one). The disassembly selects between the old and
the new predicate with the guard (`PLOP3.LUT`).

**The windows of the device** (`scripts/probes/isspacep.py`; observations, which the
kernels of the tests take as their layout). The windows are an input of a launch in the
core, which does not fix their size; a launch that is to be the device's must give them so:

* the `.const` window is exactly the bytes the module declares in `.const` (`c[64]`: its
  first to last byte are in, the byte after it is global). The disassembly compares with a
  base and the declared size: `ISETP.GE.U64.AND P0, PT, R4, R6` with `R6 = c[0x0][0x120]`,
  then `IADD.64 R6, R8, R6` with `R6 = 0x40` and `ISETP.LT.U64.AND P1, PT, R4, R6`;
* the `.local` window is 16 MB from the generic address of the local address 0 (`QSPC.E.L`);
* the shared window is 4 GB in slices of 16 MB, one for each rank (`QSPC.E.S`, `QSPC.E.D`);
* the window of the kernel parameters starts at the first parameter and, with one parameter
  of 8 bytes, holds 9 bytes: `pbuf+8` is in it, `pbuf+9` not. The disassembly compares with
  `<=` the end: `ISETP.GE.U64.AND P0, PT, R4, R8` with `R8 = c[0x0][0x348]`, then
  `ISETP.LE.U64.AND P1, PT, R4, R8` with `R8 = c[0x0][0x350]`. "A window size that is equal
  to the size of the corresponding state space" (6.4.1.1) would have 8 bytes; the kernels of
  the tests have 8 and do not ask `pbuf+8`. The probe checks that the device answers 1
  there (`device: the end of the parameter window`); `docs/deviations.md` records it among
  the observations that change nothing in the model.

**Versions and targets.** "Introduced in PTX ISA version 2.0", "requires `sm_20` or higher"
(`feature`); `.const` from PTX 3.1 (`constFeature`); `.param` from PTX 7.7 and `sm_70`
(`paramFeature`); `::cta` and `::cluster` from PTX 7.8, `::cta` on `sm_30` and `::cluster`
on `sm_90`, and `::entry` from PTX 8.3: the features `cvta` and the memory instructions have
for these spellings (`spaceFeature`).

Checked: the decoder against `ptxas` (`scripts/sweep.py`, and the cases of
`scripts/probes/instructions.sh`, each with an example in `Tests/Instructions/Isspacep.lean`);
the features against `ptxas` (`scripts/probes/gating.py`, from PTX 6.3 on); the program
against an RTX 5090 by `scripts/probes/isspacep.py`, whose kernels named `model:` the model
runs in `Tests/Instructions/Isspacep.lean` too, and by random programs (`lake exe
instrfuzz`).
-/

@[expose] public section

namespace PTX

namespace Instructions

namespace Isspacep

open Cvta (Space)

/-- `isspacep.space p, a`. The space is that of `cvta` (`Cvta.Space`, `Cvta.names`):
`.shared` and `.shared::cta` are the shared memory of the CTA, `.shared::cluster` that of
its cluster, `.param` and `.param::entry` the kernel parameters. `wide` is a source of 64
bits, else of 32. -/
structure Form where
  /-- The space as the instruction writes it. -/
  name  : String
  space : Space
  wide  : Bool
  p     : LAtom
  a     : LAtom
deriving DecidableEq, Repr

/-- The type the source is read with. -/
def Form.srcType (f : Form) : DataType := if f.wide then .u64 else .u32

/-- The destination can be written as a predicate, the source read as `.u64` or `.u32`. -/
def Form.typed (f : Form) : Bool :=
  Sem.canWrite .pred f.p && Sem.canRead f.srcType f.a

/-! ## The test -/

/-- **Whether the generic address `g` is in the window of the space**, for a CTA of rank
`rank` in a cluster of `n` CTAs: `Windows.inCluster` for `.shared::cluster`, otherwise
`Windows.inSpace` (for `.shared` the CTA's own slice; for `.global` an address in no other
window, or in that of the kernel parameters). -/
def holds (w : Windows) (s : Space) (rank n g : Nat) : Bool :=
  match s with
  | .cluster => w.inCluster n g
  | s        => w.inSpace s.state g rank

/-- **`isspacep.space` is true exactly where `cvta.to.space` converts**: the test is the
domain of `Cvta.fromGeneric`, for every space, rank and size of the cluster. -/
theorem holds_eq_isSome_fromGeneric (w : Windows) (s : Space) (rank n g : Nat) :
    holds w s rank n g = (Cvta.fromGeneric w s rank n g).isSome := by
  cases s with
  | cluster =>
    simp only [holds, Cvta.fromGeneric]
    split <;> simp_all
  | _ => exact (Windows.isSome_toSpace? w _ g rank).symm

/-- And so `cvta.space` after `cvta.to.space` gives the generic address back wherever
`isspacep.space` is true (`Cvta.toGeneric_fromGeneric`). -/
theorem toGeneric_of_holds {w : Windows} {s : Space} {rank n g : Nat}
    (h : holds w s rank n g = true) :
    ∃ x, Cvta.fromGeneric w s rank n g = some x ∧ Cvta.toGeneric w s rank n x = some g := by
  rw [holds_eq_isSome_fromGeneric, Option.isSome_iff_exists] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, Cvta.toGeneric_fromGeneric hx⟩

/-- **`.shared::cluster` is the union of `.shared::cta` over the CTAs of the cluster**
("`isspacep.shared::cluster` will return 1 for every shared memory address that is
accessible to the threads in the cluster", `Windows.inCluster_iff`), over well-formed
windows. -/
theorem cluster_iff {w : Windows} {bits : Nat} (hw : w.wellFormed bits = true) (n g : Nat) :
    holds w .cluster 0 n g = true ↔ ∃ rank, rank < n ∧ holds w .shared rank 0 g = true :=
  Windows.inCluster_iff w bits hw n g

/-- `.global` holds for an address in the window of the kernel parameters: "`isspacep.global`
returns 1 for Kernel Function Parameters as `.param` window is contained within the
`.global` window". -/
theorem global_of_param {w : Windows} {rank n rank' n' g : Nat}
    (h : holds w .param rank n g = true) : holds w .global rank' n' g = true := by
  simp only [holds, Space.state, Windows.inSpace] at h ⊢
  cases hr : (w.resolve g).1 <;> simp_all

/-! ## The decoder -/

/-- "Introduced in PTX ISA version 2.0", "`isspacep` requires `sm_20` or higher". -/
def feature : Feature := ⟨"isspacep"⟩

/-- "`isspacep.const` introduced in PTX ISA version 3.1." -/
def constFeature : Feature := ⟨"isspacep.const"⟩

/-- "`isspacep.param` introduced in PTX ISA version 7.7", "`isspacep.param{::entry}` requires
`sm_70` or higher". -/
def paramFeature : Feature := ⟨"isspacep.param"⟩

/-- The destination: a predicate register. -/
def isDest : LAtom → Bool
  | .reg r none => r.type == ⟨.pred, 1⟩
  | _           => false

/-- Why a source of 32 bits is not defined for `.const`, `.global` and `.param`. -/
def u32Reason : String :=
  "isspacep: a .u32 source with .const, .global or .param; the device compares its 32 bits with the low 32 bits of the window of .const and .param, and the section has the address zero-extended (D33)"

/-- An integer constant, which is read as a generic address of 64 bits (4.5, 6.1). A
floating-point constant is not one (`ptxas`: "Arguments mismatch"). -/
def isInteger : LAtom → Bool
  | .imm c => c.int?.isSome
  | _      => false

/-- Which form an instruction is. Everything that makes it invalid is tested before what
makes it not defined. -/
def parse (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  match i.mods, i.operands with
  | [name], [.atom p, .atom a] =>
    match Cvta.names.lookup name with
    | none =>
      invalid "isspacep: a state space is expected: .const, .global, .local, .shared{::cta, ::cluster} or .param{::entry}"
    | some s =>
      if !isDest p then invalid "isspacep: the destination is a predicate register"
      else if !(isRegister a || isInteger a) then
        invalid "isspacep: the source is a register or an integer constant"
      else
        let wide := isInteger a || Sem.canRead .u64 a
        if !(wide || Sem.canRead .u32 a) then
          invalid "isspacep: the source is a register of type .u32 or .u64"
        else if cfg.addressSize != .a64 then unsupported "isspacep: 32-bit addressing"
        else if !wide && (s == .const || s == .global || s == .param) then
          unsupported u32Reason
        else .ok ⟨name, s, wide, p, a⟩
  | [], _ => invalid "isspacep: a state space is required"
  | _ :: _ :: _, _ => invalid "isspacep: one state space is expected"
  | [_], _ => invalid "isspacep: a destination and one source are expected"

def decode (cfg : Config) (i : LInstr) : Except DecodeError Form :=
  (parse cfg i).bind (checked Form.typed)

/-- What a form needs to be available: the instruction, `.const` and `.param`, and the
sub-qualifiers `::cta`, `::cluster` and `::entry` (`spaceFeature`, as for `cvta` and the
memory instructions). -/
def features (f : Form) : List Feature :=
  [feature] ++ (if f.space == .const then [constFeature] else []) ++
    (if f.space == .param then [paramFeature] else []) ++ spaceFeature f.name

/-- What the decoder accepts is well typed. -/
theorem typed_of_decode {cfg : Config} {i : LInstr} {f : Form} (h : decode cfg i = .ok f) :
    f.typed = true :=
  typed_of_bind_checked h

/-! ## The program -/

/-- The generic address in the source: 64 bits, or 32 zero-extended (6.4.1). -/
def source (f : Form) : Prog Eff Nat :=
  if f.wide then (Sem.read .u64 f.a).bind fun x => Prog.pure x.toNat
  else (Sem.read .u32 f.a).bind fun x => Prog.pure x.toNat

/-- An address of the shared window that is not in the shared memory of the cluster: the
slice of a CTA whose rank is not below the size of the cluster. -/
def beyond (w : Windows) (n g : Nat) : Bool :=
  (w.resolve g).1 == .shared && !w.inCluster n g

/-- Why `.shared::cluster` of such an address is not defined. -/
def clusterReason : String :=
  "isspacep.shared::cluster: an address of the shared window outside the shared memory of the CTAs of the cluster; the device answers 1 there, the section 0 (D32)"

/-- Write 1 if the generic address is in the window of the space, 0 otherwise. The rank of
the CTA and the size of the cluster are read as `cvta` reads them (`Cvta.place`). -/
def exec (f : Form) : Prog Eff Control :=
  (source f).bind fun g => Sem.ctx.bind fun c => (Cvta.place f.space).bind fun rn =>
    if f.space == .cluster && beyond c.windows rn.2 g then Sem.unsupported clusterReason
    else (Sem.write .pred f.p (BitVec.ofBool (holds c.windows f.space rn.1 rn.2 g))).bind fun _ =>
      Prog.pure Control.next

end Isspacep

end Instructions

end PTX
