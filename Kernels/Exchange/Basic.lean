module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels.Syntax

/-!
# Threads that read what their neighbours wrote before a barrier: the kernel

```
.version 7.0
.target sm_80
.address_size 64
.visible .entry exchange (.param .u64 buf)
{
      .reg .u64 %p;  .reg .u64 %a;  .reg .u64 %q;  .reg .u32 %v;
   0  ld.param.u64 %p, [buf];
   1  cvt.u64.u32 %a, %tid.x;
   2  add.u64 %a, %a, %a;
   3  add.u64 %a, %a, %a;
   4  add.u64 %a, %a, %a;         // 8 * %tid.x
   5  add.u64 %q, %p, %a;         // the record of this thread
   6  st.global.u32 [%q], %a;     // its first word: what this thread gives
   7  bar.sync 0;
   8  ld.global.u32 %v, [%q+8];   // the first word of the next record
   9  st.global.u32 [%q+4], %v;   // its second word: what this thread got
  10  ret;
}
```

The buffer is a row of records of two words, one for each thread of the block and one
more. Thread `t` writes `8 * t` to the first word of record `t`, waits at the barrier,
reads the first word of record `t + 1`, which thread `t + 1` wrote before it came to the
barrier, and writes what it read to the second word of its own record. The last thread
reads the first word of the record no thread has, which is as the launch found it.

No two threads write the same word, and the only word one thread writes and another
reads is written before the barrier and read after it. Without the barrier a thread
could read the first word of its neighbour before the neighbour has written it.

This is the kernel `neighbours` of `scripts/probes/bar.py`.
-/

@[expose] public section

namespace PTX.Kernels.Exchange

open PTX.Kernels.Syntax
open DataType

/-- The kernel as a module. -/
def module : Module where
  version := ⟨7, 0⟩
  target := { arch := ⟨80, .base⟩ }
  addressSize := some .a64
  items :=
    [entry "exchange" [par u64 "buf"]
      [reg u64 "%p", reg u64 "%a", reg u64 "%q", reg u32 "%v",
       ins "ld" ["param", "u64"] [r "%p", at_ "buf"],
       ins "cvt" ["u64", "u32"] [r "%a", .atom (.ident "%tid" (some 0))],
       ins "add" ["u64"] [r "%a", r "%a", r "%a"],
       ins "add" ["u64"] [r "%a", r "%a", r "%a"],
       ins "add" ["u64"] [r "%a", r "%a", r "%a"],
       ins "add" ["u64"] [r "%q", r "%p", r "%a"],
       ins "st" ["global", "u32"] [at_ "%q", r "%a"],
       ins "bar" ["sync"] [n 0],
       ins "ld" ["global", "u32"] [r "%v", atOff "%q" 8],
       ins "st" ["global", "u32"] [atOff "%q" 4, r "%v"],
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

/-- The address of word `i` of the buffer at `buf`: the first word of record `t` is word
`2 * t`, its second word is word `2 * t + 1`. -/
def word (buf : BitVec 64) (i : Nat) : Nat := buf.toNat + 4 * i

/-- What thread `t` gives: `8 * t`, in 32 bits. -/
def gives (t : Nat) : BitVec 32 := BitVec.ofNat 32 (8 * t)

/-- What thread `t` of `n` gets: what the next thread gives, and for the last thread the
word `x` that the buffer held behind the records of the threads. -/
def gets (n : Nat) (x : BitVec 32) (t : Nat) : BitVec 32 := if t + 1 < n then gives (t + 1) else x

end PTX.Kernels.Exchange
