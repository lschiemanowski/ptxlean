module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels.Syntax

/-!
# The dot product, one thread: the kernel and what it is compared with

**The kernel** (`module`). One thread goes over two arrays of `n` single-precision numbers
and adds up the products with `fma.rn.f32`, starting from `+0`; the sum is kept in a
register and stored once, at the end.

```
.version 7.0
.target sm_80
.address_size 64
.visible .entry dot (.param .u64 x, .param .u64 y, .param .u64 out, .param .u32 n)
{
      .reg .u64 %px;  .reg .u64 %py;  .reg .u64 %po;
      .reg .u32 %n;   .reg .u32 %i;
      .reg .f32 %a;   .reg .f32 %b;   .reg .f32 %s;
      .reg .pred %p;
   0  ld.param.u64 %px, [x];
   1  ld.param.u64 %py, [y];
   2  ld.param.u64 %po, [out];
   3  ld.param.u32 %n, [n];
   4  mov.u32 %i, 0;
   5  mov.f32 %s, 0f00000000;
head:
   6  setp.ge.u32 %p, %i, %n;
   7  @%p bra done;
   8  ld.global.f32 %a, [%px];
   9  ld.global.f32 %b, [%py];
  10  fma.rn.f32 %s, %a, %b, %s;
  11  add.u64 %px, %px, 4;
  12  add.u64 %py, %py, 4;
  13  add.u32 %i, %i, 1;
  14  bra head;
done:
  15  st.global.f32 [%po], %s;
  16  ret;
}
```

It is defined once, as a syntax tree. That value is linked for the theorems (`linked`) and
printed for the assembler and the device (`PTX.Print.module`, `lake exe dotcheck`), so
what is proved and what is run are the same module. The version and the target are the
lowest that have everything the kernel uses.

A launch with `n` elements takes `9 * n + 10` steps (`steps`).

**What it is compared with** (`ref`). The sum as a function of the two lists of bits, with
no mention of the kernel: `fma` with one rounding to nearest for each pair, from the left,
the first with `+0` as the sum so far. It has no value if a sum on the way is a NaN: which
NaN an `fma` gives is not fixed by the spec, and the model asks the oracle for it.

`ref` is also without a value if a sum that is not a NaN had no encoding. That does not
happen, since the result of `fma` is a NaN or a number of the format; the proof of that
needs the reals (`PTXLean/Reals/Fma.lean`) and is used where the bound against the exact
dot product is proved.
-/

@[expose] public section

namespace PTX.Kernels.Dot

open PTX.Kernels.Syntax
open DataType

/-- The kernel as a module. -/
def module : Module where
  version := ⟨7, 0⟩
  target := { arch := ⟨80, .base⟩ }
  addressSize := some .a64
  items :=
    [entry "dot" [par u64 "x", par u64 "y", par u64 "out", par u32 "n"]
      [reg u64 "%px", reg u64 "%py", reg u64 "%po", reg u32 "%n", reg u32 "%i",
       reg f32 "%a", reg f32 "%b", reg f32 "%s", reg pred "%p",
       ins "ld" ["param", "u64"] [r "%px", at_ "x"],
       ins "ld" ["param", "u64"] [r "%py", at_ "y"],
       ins "ld" ["param", "u64"] [r "%po", at_ "out"],
       ins "ld" ["param", "u32"] [r "%n", at_ "n"],
       ins "mov" ["u32"] [r "%i", n 0],
       ins "mov" ["f32"] [r "%s", fbits 0],
       .label "head",
       ins "setp" ["ge", "u32"] [r "%p", r "%i", r "%n"],
       ins "bra" [] [r "done"] (guard := some "%p"),
       ins "ld" ["global", "f32"] [r "%a", at_ "%px"],
       ins "ld" ["global", "f32"] [r "%b", at_ "%py"],
       ins "fma" ["rn", "f32"] [r "%s", r "%a", r "%b", r "%s"],
       ins "add" ["u64"] [r "%px", r "%px", n 4],
       ins "add" ["u64"] [r "%py", r "%py", n 4],
       ins "add" ["u32"] [r "%i", r "%i", n 1],
       ins "bra" [] [r "head"],
       .label "done",
       ins "st" ["global", "f32"] [at_ "%po", r "%s"],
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

/-- The steps a launch with `n` elements takes: six before the loop, nine for each
element, two to leave the loop, and the store and the return. -/
def steps (n : Nat) : Nat := 9 * n + 10

/-! ## What the kernel is compared with -/

/-- The sum after one more pair: `a * b + s`, rounded once to the nearest single-precision
number, as bits. Nothing if it is a NaN. -/
def step (s a b : BitVec 32) : Option (BitVec 32) :=
  (FloatFormat.binary32.encode?
    (Instructions.Fma.valueOf .binary32 .rn false false (FloatFormat.binary32.decode a)
      (FloatFormat.binary32.decode b) (FloatFormat.binary32.decode s))).map (BitVec.ofNat 32)

/-- The sum after the pairs, from the left, starting with the sum `s`. -/
def fold (s : BitVec 32) : List (BitVec 32 × BitVec 32) → Option (BitVec 32)
  | []             => some s
  | (a, b) :: rest => (step s a b).bind fun s' => fold s' rest

/-- **The dot product as the kernel is to compute it**: for the bits of two arrays, the
bits of `fma(x[n-1], y[n-1], ... fma(x[1], y[1], fma(x[0], y[0], +0)))`, each `fma`
rounded to nearest. Nothing if one of the sums is a NaN. -/
def ref (xs ys : List (BitVec 32)) : Option (BitVec 32) := fold 0 (xs.zip ys)

@[simp] theorem fold_nil (s : BitVec 32) : fold s [] = some s := rfl

@[simp] theorem fold_cons (s a b : BitVec 32) (rest : List (BitVec 32 × BitVec 32)) :
    fold s ((a, b) :: rest) = (step s a b).bind fun s' => fold s' rest := rfl

/-- No elements: the sum is `+0`. -/
@[simp] theorem ref_nil (ys : List (BitVec 32)) : ref [] ys = some 0 := rfl

end PTX.Kernels.Dot
