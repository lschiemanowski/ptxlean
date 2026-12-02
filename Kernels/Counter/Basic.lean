module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels.Syntax

/-!
# A counter that every thread of a launch adds to: the kernel

```
.version 7.0
.target sm_80
.address_size 64
.visible .entry count (.param .u64 w)
{
      .reg .u64 %p;  .reg .u32 %t;  .reg .u32 %b;  .reg .u32 %old;
   0  ld.param.u64 %p, [w];
   1  mov.u32 %t, %tid.x;
   2  add.u32 %b, %t, 1;
   3  atom.global.add.u32 %old, [%p], %b;
   4  ret;
}
```

Every thread loads the address of one word of global memory, takes its number in its
block, and adds that number plus one to the word with one `atom.add`. The threads of a
launch do this in any order, and a thread may still be loading the address while another
has added already.

This is the kernel of `scripts/probes/atom.py` (`counter`) without the part that stores
what each thread got back.
-/

@[expose] public section

namespace PTX.Kernels.Counter

open PTX.Kernels.Syntax
open DataType

/-- The kernel as a module. -/
def module : Module where
  version := ⟨7, 0⟩
  target := { arch := ⟨80, .base⟩ }
  addressSize := some .a64
  items :=
    [entry "count" [par u64 "w"]
      [reg u64 "%p", reg u32 "%t", reg u32 "%b", reg u32 "%old",
       ins "ld" ["param", "u64"] [r "%p", at_ "w"],
       ins "mov" ["u32"] [r "%t", .atom (.ident "%tid" (some 0))],
       ins "add" ["u32"] [r "%b", r "%t", n 1],
       ins "atom" ["global", "add", "u32"] [r "%old", at_ "%p", r "%b"],
       ins "ret" [] []]]

/-- The kernel linked, with its instructions decoded; nothing if it did not link. -/
def linked? : Option (LModule Instructions.Form) :=
  (link Instructions.decoder module).toOption

/-- The kernel linked. -/
def linked : LModule Instructions.Form := linked?.get (by decide +kernel)

/-- The module is valid PTX of this instruction set under its version and target: every
instruction decodes, every feature it uses is there, and the rules around calls hold. -/
theorem valid : (Instructions.checkModule module).toOption.isSome = true := by decide +kernel

/-- The module that is proved about is the checked module. Linking alone asks nothing of
versions and targets; this is what says that the kernel is PTX its version has. -/
theorem checked : Instructions.checkModule module = .ok linked := by
  cases h : Instructions.checkModule module with
  | error e => have := valid; rw [h] at this; cases this
  | ok lm =>
    have : linked? = some lm := by
      simp [linked?, Instructions.link_of_checkModule h, Except.toOption]
    simp [linked, this]

/-- A value as an argument of a kernel: its bytes, least significant first. -/
def arg (k : Nat) (v : BitVec (8 * k)) : Array (BitVec 8) := (Mem.toBytes k v).toArray

/-- The threads of a launch: every thread of the block in every CTA of the grid. -/
def threads (l : Launch) : List ThreadId :=
  (List.range l.grid.count).flatMap fun c => (List.range l.block.count).map fun t => ⟨c, t⟩

/-- What `%tid.x` is for thread `j`: its place along the first dimension of its block. -/
def tidx (l : Launch) (j : ThreadId) : BitVec 32 := BitVec.ofNat 32 (l.tid j.thread).x

/-- What thread `j` adds to the word: `%tid.x + 1`, in 32 bits. -/
def addend (l : Launch) (j : ThreadId) : BitVec 32 := tidx l j + 1

/-- The sum of the numbers of the threads of a list, in 32 bits. -/
def total (b : ThreadId → BitVec 32) : List ThreadId → BitVec 32
  | []     => 0
  | j :: l => b j + total b l

end PTX.Kernels.Counter
