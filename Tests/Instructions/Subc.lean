module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `sub.cc` and `subc`

What the decoder of `PTXLean/Instructions/Subc.lean` says, with one example for each probe
on `sub.cc` and `subc` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and kernels of one thread with
what an RTX 5090 gave for them (`scripts/probes/carry.py`).
-/

namespace PTX.Tests.Instructions.Subc

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- sub-cc
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- sub-cc-u16
example : verdict (ins "sub" ["cc", "u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- sub-cc-sat
example : verdict (ins "sub" ["cc", "sat", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- sub-cc-float
example : verdict (ins "sub" ["cc", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- sub-cc-constant
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- sub-cc-constants
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 1)), .atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- sub-cc-single-register
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- sub-cc-single-destination
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%f"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-wide-register
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-signed
example : verdict (ins "sub" ["cc", "s32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- sub-cc-bits
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%br"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- sub-cc-component
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- sub-cc-bucket
example : verdict (ins "sub" ["cc", "u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-special-register
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- sub-cc-u64
example : verdict (ins "sub" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- sub-cc-u64-narrow
example : verdict (ins "sub" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-guard
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- sub-cc-twice: STRICTER: the syntax of the spec has `.cc` once (9.7.2.3)
example : verdict (ins "sub" ["cc", "cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .undefined := by decide +kernel
-- sub-cc-after-type: STRICTER: the syntax of the spec is `sub.cc.type` (9.7.2.3)
example : verdict (ins "sub" ["u32", "cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- sub-cc-after-type-u64: STRICTER
example : verdict (ins "sub" ["u64", "cc"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- sub-cc-s64-negative
example : verdict (ins "sub" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- sub-cc-u64-constant
example : verdict (ins "sub" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.int 0xffffffffffffffff))])
    = .accepted := by decide +kernel
-- sub-cc-no-type
example : verdict (ins "sub" ["cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-two-types
example : verdict (ins "sub" ["cc", "u32", "s32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-two-operands
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-four-operands
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-rounding
example : verdict (ins "sub" ["cc", "rn", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-float-constant
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- sub-cc-pred
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-variable
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- sub-cc-b32
example : verdict (ins "sub" ["cc", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- sub-cc-pred-modifier: STRICTER: the syntax of 9.7.2.3 has no modifier but `.cc` and the type
example : verdict (ins "sub" ["cc", "pred", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-cc-variable-offset: STRICTER
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- sub-cc-function: STRICTER
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "inc")])
    = .invalid := by decide +kernel
-- sub-cc-kernel: STRICTER
example : verdict (ins "sub" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "k"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-u32
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- subc-cc
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- subc-cc-after-type: STRICTER: the syntax of the spec is `subc{.cc}.type` (9.7.2.4)
example : verdict (ins "subc" ["u32", "cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- subc-s32
example : verdict (ins "subc" ["s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- subc-u64
example : verdict (ins "subc" ["u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- subc-cc-s64
example : verdict (ins "subc" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- subc-u16: STRICTER: the types of `subc` are `.u32`, `.s32`, `.u64` and `.s64` (9.7.2.4)
example : verdict (ins "subc" ["u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- subc-b32
example : verdict (ins "subc" ["b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- subc-f32
example : verdict (ins "subc" ["f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- subc-sat: STRICTER: the spec has no saturation for `subc` (9.7.2.4)
example : verdict (ins "subc" ["sat", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- subc-cc-twice: STRICTER: the syntax of the spec has `.cc` once (9.7.2.4)
example : verdict (ins "subc" ["cc", "cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-no-type
example : verdict (ins "subc" [] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-two-types
example : verdict (ins "subc" ["u32", "s32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-constant
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- subc-constants
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 1)), .atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- subc-negative
example : verdict (ins "subc" ["s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- subc-float-constant
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- subc-bits
example : verdict (ins "subc" ["u32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- subc-float-register
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%f"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-wide-register
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-narrow-register
example : verdict (ins "subc" ["u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-component
example : verdict (ins "subc" ["u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- subc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "subc" ["u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .undefined := by decide +kernel
-- subc-bucket
example : verdict (ins "subc" ["u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-special-register
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- subc-guard
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- subc-two-operands
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-four-operands
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-rounding
example : verdict (ins "subc" ["rn", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-pred
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- sub-plain: `sub` without `.cc` is integer `sub` (9.7.1.2; `Tests/Instructions/Sub.lean`)
example : verdict (ins "sub" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- sub-plain-s64: integer `sub`
example : verdict (ins "sub" ["s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel

/-! ### The instruction is a feature

"64-bit `sub.cc` introduced in PTX ISA version 4.3", and it requires "`sm_20` or higher";
the 32-bit forms are in every version and on every target. -/

def tableWide : FeatureTable := fun f =>
  if f == PTX.Instructions.Subc.wideFeature then some [{ since := ⟨4, 3⟩, rule := .atLeast 20 }]
  else table f

def wideOn (version : Version) (sm : Nat) (opcode : String) (mods : List String) : Bool :=
  (check tableWide PTX.Instructions.decoder
    (modOf [kernel [reg u64 "%d", ins opcode mods [r "%d", r "%d", r "%d"], ret]] version
      sm)).toOption.isSome

example : (wideOn ⟨7, 0⟩ 70 "sub" ["cc", "u64"], wideOn ⟨9, 2⟩ 120 "subc" ["cc", "u64"])
    = (true, true) := by decide +kernel

/-! ### Kernels

One thread. The registers are `%a`, `%b`, `%c`, `%d`, `%e`, `%f`, `%one`, `%zero` and
`%max` (`.u32`, in this order), `%x`, `%y` and `%z` (`.u64`) and `%p` and `%q` (`.pred`).
Every kernel begins with

```
0  mov.u32 %one, 1
1  mov.u32 %zero, 0
2  mov.u32 %max, 0xffffffff
3  setp.eq.u32 %p, %one, 1         // true
4  setp.eq.u32 %q, %one, 0         // false
5  mov.u32 %a, 0xdead              // and %b, %c, %d the same
```

as the kernels of `scripts/probes/carry.py` and `scripts/probes/borrow.py` do: a register of
`%a` to `%d` that the body does not write holds `0xdead` at the end.

`setB1` is `sub.cc.u32 %e, %zero, %one`, which borrows, and `setB0` is
`sub.cc.u32 %e, %one, %zero`, which does not. `borrowTo d` is `subc.u32 d, %zero, %zero`:
it puts the borrow in a register, as `0xffffffff` or 0. `set1` and `carryTo` are their
counterparts with `add.cc` and `addc`. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  ["%a", "%b", "%c", "%d", "%e", "%f", "%one", "%zero", "%max"].map (reg u32) ++
    [reg u64 "%x", reg u64 "%y", reg u64 "%z", reg pred "%p", reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%one", n 1], ins "mov" ["u32"] [r "%zero", n 0],
   ins "mov" ["u32"] [r "%max", n 0xffffffff],
   ins "setp" ["eq", "u32"] [r "%p", r "%one", n 1], ins "setp" ["eq", "u32"] [r "%q", r "%one", n 0]] ++
  ["%a", "%b", "%c", "%d"].map fun x => ins "mov" ["u32"] [r x, n 0xdead]

def set1 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%max", r "%one"]
def carryTo (d : String) : Stmt := ins "addc" ["u32"] [r d, r "%zero", r "%zero"]
def setB1 : Stmt := ins "sub" ["cc", "u32"] [r "%e", r "%zero", r "%one"]
def setB0 : Stmt := ins "sub" ["cc", "u32"] [r "%e", r "%one", r "%zero"]
def borrowTo (d : String) : Stmt := ins "subc" ["u32"] [r d, r "%zero", r "%zero"]

/-- The instructions among statements. -/
def instructions (body : List Stmt) : Nat :=
  (body.filter fun st => match st with | .instr _ => true | _ => false).length

/-- The kernel with this body after the prologue, run by one thread up to its `ret`: the
state, or why it stopped. `skipped` is how many instructions of the body a branch passes
over, and `extra` how many steps the functions `fns` take that the kernel calls. -/
def run (body : List Stmt) (skipped : Nat := 0) (fns : List Item := []) (extra : Nat := 0) :
    Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf (fns ++ [kernel (regs ++ prologue ++ body ++ [ret])]))).toOption.bind
    fun m => (Machine.init m
      { entry := fns.length, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := List.replicate (fns.length + 1) [],
                    funcs := (List.range (fns.length + 1)).map (0x80000000 + 0x100 * ·) } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m
      (List.replicate (prologue.length + instructions body - skipped + extra) ⟨0, 0⟩) ⟨M, []⟩

/-- The registers `%a` to `%d` (0 to 3) at the end, where they were written (the prologue
writes them). -/
def results (body : List Stmt) (skipped : Nat := 0) : Option (List (Option Nat)) :=
  (run body skipped).bind fun r => r.toOption.map fun s =>
    (List.range 4).map fun k =>
      (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat

def stop (body : List Stmt) (fns : List Item := []) (extra : Nat := 0) : Option Stop :=
  (run body 0 fns extra).bind fun r => match r with | .error e => some e | .ok _ => none

-- `borrow in`: `subc` takes away the borrow `sub.cc` left.
example : results [setB1, borrowTo "%a", setB0, borrowTo "%b"]
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `subc.cc chain`: `0 - 1` over three words of 32 bits is all ones.
example : results [ins "sub" ["cc", "u32"] [r "%a", r "%zero", r "%one"],
      ins "subc" ["cc", "u32"] [r "%b", r "%zero", r "%zero"],
      ins "subc" ["u32"] [r "%c", r "%zero", r "%zero"]]
    = some [some 0xffffffff, some 0xffffffff, some 0xffffffff, some 0xdead] := by decide +kernel
-- `sub.cc then subc`: `5 - 0` after a borrow is 4, and without one 5.
example : results [ins "mov" ["u32"] [r "%f", n 5], setB1,
      ins "subc" ["u32"] [r "%a", r "%f", r "%zero"], setB0,
      ins "subc" ["u32"] [r "%b", r "%f", r "%zero"]]
    = some [some 4, some 5, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: values`: `5 - 7` borrows; `max - max - 1` is all ones and borrows; `5 - 0 - 1`.
example : results [ins "mov" ["u32"] [r "%f", n 5],
      ins "sub" ["cc", "u32"] [r "%a", r "%f", n 7],
      ins "subc" ["cc", "u32"] [r "%b", r "%max", r "%max"],
      ins "subc" ["u32"] [r "%c", r "%f", r "%zero"]]
    = some [some 0xfffffffe, some 0xffffffff, some 4, some 0xdead] := by decide +kernel
-- `sub: other instructions between`: "No other instructions access the condition code".
example : results [setB1, ins "mov" ["u32"] [r "%f", r "%max"],
      ins "add" ["u32"] [r "%f", r "%f", r "%one"], borrowTo "%a"]
    = some [some 0xffffffff, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: guard false keeps`: an instruction whose guard fails is not executed.
example : results [setB1, ins "sub" ["cc", "u32"] [r "%e", r "%one", r "%zero"] (gd "%q"),
      borrowTo "%a", setB0, ins "sub" ["cc", "u32"] [r "%e", r "%zero", r "%one"] (gd "%q"),
      borrowTo "%b"]
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `subc without .cc keeps`: it reads the flag and leaves it, also where its own
-- difference has a borrow out.
example : results [setB1, borrowTo "%a", borrowTo "%b", setB0,
      ins "subc" ["u32"] [r "%c", r "%zero", r "%max"], borrowTo "%d"]
    = some [some 0xffffffff, some 0xffffffff, some 1, some 0] := by decide +kernel
-- `sub: across a branch`
example : results [setB1, ins "bra" [] [r "l"] (gd "%p"), ins "mov" ["u32"] [r "%f", n 1],
      L "l", borrowTo "%a"] (skipped := 1)
    = some [some 0xffffffff, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: u64`: the borrow out of 64 bits.
example : results [ins "mov" ["u64"] [r "%x", n 0], ins "mov" ["u64"] [r "%y", n 1],
      ins "sub" ["cc", "u64"] [r "%z", r "%x", r "%y"], borrowTo "%a"]
    = some [some 0xffffffff, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: signed`: "Behavior is the same for unsigned and signed integers."
example : results [ins "sub" ["cc", "s32"] [r "%e", r "%zero", r "%one"],
      ins "subc" ["s32"] [r "%a", r "%zero", r "%zero"]]
    = some [some 0xffffffff, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel

/-! #### Instructions that do not belong to 9.7.2

"No other instructions access the condition code": in the model no other instruction
reads or writes the flag, and on the device these leave the flag of a subtraction
(`scripts/probes/borrow.py`, under the same names). The flag is read after each group, not
after each instruction of it. -/

def ones64 : List Stmt :=
  [ins "mov" ["u64"] [r "%x", n 0xffffffffffffffff], ins "mov" ["u64"] [r "%y", n 1]]
def mix : List Stmt :=
  [ins "sub" ["u64"] [r "%z", r "%y", r "%x"], ins "mul" ["wide", "u32"] [r "%z", r "%max", r "%max"],
   ins "mad" ["lo", "u32"] [r "%f", r "%max", r "%max", r "%max"],
   ins "mul" ["hi", "u32"] [r "%f", r "%max", r "%max"], ins "sub" ["u32"] [r "%f", r "%zero", r "%one"]]
def cmp : List Stmt :=
  [ins "setp" ["lt", "u32"] [r "%q", r "%one", r "%max"], ins "selp" ["u32"] [r "%f", r "%max", r "%one", r "%q"],
   ins "setp" ["eq", "u32"] [r "%q", r "%one", n 0]]
def shift : List Stmt :=
  [ins "shl" ["b64"] [r "%z", r "%x", n 1], ins "shr" ["u64"] [r "%z", r "%x", n 63],
   ins "cvt" ["u64", "u32"] [r "%z", r "%max"], ins "cvt" ["u32", "u64"] [r "%f", r "%x"]]

-- `sub: 64-bit sub between`: one that borrows, and one that does not.
example : results (ones64 ++ [setB1, ins "sub" ["u64"] [r "%z", r "%y", r "%x"], borrowTo "%a", setB0,
      ins "sub" ["u64"] [r "%z", r "%x", r "%y"], borrowTo "%b"])
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: sub, mul and mad between`
example : results (ones64 ++ [setB1] ++ mix ++ [borrowTo "%a", setB0] ++ mix ++ [borrowTo "%b"])
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: setp and selp between`
example : results ([setB1] ++ cmp ++ [borrowTo "%a", setB0] ++ cmp ++ [borrowTo "%b"])
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: shifts and cvt between`
example : results (ones64 ++ [setB1] ++ shift ++ [borrowTo "%a", setB0] ++ shift ++ [borrowTo "%b"])
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `sub: branch not taken`: a branch whose guard fails.
example : results [setB1, ins "bra" [] [r "l"] (gd "%q"), ins "mov" ["u32"] [r "%f", n 1], L "l",
      borrowTo "%a", setB0, ins "bra" [] [r "m"] (gd "%q"), ins "mov" ["u32"] [r "%f", n 2], L "m",
      borrowTo "%b"]
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `subc.cc guard false keeps`: a `subc.cc` whose guard fails neither takes the borrow away
-- nor writes the flag.
example : results [setB1, ins "subc" ["cc", "u32"] [r "%e", r "%max", r "%zero"] (gd "%q"),
      borrowTo "%a", setB0, ins "subc" ["cc", "u32"] [r "%e", r "%zero", r "%max"] (gd "%q"), borrowTo "%b"]
    = some [some 0xffffffff, some 0, some 0xdead, some 0xdead] := by decide +kernel

/-! #### The example of the section

```
@p  sub.cc.u32   x1,y1,z1;   // extended-precision subtraction
@p  subc.cc.u32  x2,y2,z2;   // of two 128-bit values
@p  subc.cc.u32  x3,y3,z3;
@p  subc.u32     x4,y4,z4;
```

with `0x00000002_00000000_00000000_00000000 - 1` (`y4` = 2, the other words of `y` 0, `z1`
= 1, the other words of `z` 0), which is `0x00000001_ffffffff_ffffffff_ffffffff` in `%d` to
`%a` (`sub.cc section example` in `scripts/probes/borrow.py`); under a guard that fails
nothing of it is executed, and no flag is read. -/

def sectionExample (g : String) : List Stmt :=
  [ins "mov" ["u32"] [r "%f", n 2],
   ins "sub" ["cc", "u32"] [r "%a", r "%zero", r "%one"] (gd g),
   ins "subc" ["cc", "u32"] [r "%b", r "%zero", r "%zero"] (gd g),
   ins "subc" ["cc", "u32"] [r "%c", r "%zero", r "%zero"] (gd g),
   ins "subc" ["u32"] [r "%d", r "%f", r "%zero"] (gd g)]

-- `sub.cc section example`
example : results (sectionExample "%p")
    = some [some 0xffffffff, some 0xffffffff, some 0xffffffff, some 1] := by decide +kernel
-- `sub.cc section example, guard false`
example : results (sectionExample "%q")
    = some [some 0xdead, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel

/-! #### An addition and a subtraction do not share the flag

The spec has one flag for both. On the device the flag of a subtraction is kept the
other way round, so `addc` after `sub.cc` and `subc` after `add.cc` do not give what the
formulas of the spec give (`sub.cc then addc`, `add.cc then subc` in `carry.py`;
`docs/deviations.md`, D15). The model gives such a read no meaning. -/

-- `subc` after `add.cc`, and `addc` after `sub.cc`
example : (stop [set1, borrowTo "%a"], stop [setB1, carryTo "%a"])
    = (some (.failed (.unsupported
        "a carry flag that an addition wrote and a subtraction reads, or the other way round")),
       some (.failed (.unsupported
        "a carry flag that an addition wrote and a subtraction reads, or the other way round"))) := by
  decide +kernel
-- Each kind writes over the flag of the other: after `sub.cc`, an `add.cc` and its `addc`.
example : results [setB1, set1, carryTo "%a", setB0, borrowTo "%b"]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel

/-! #### Where the flag has no value

As for the additions, the model is stricter than the device: a flag that was never
written reads as a borrow for `subc` there, and a flag survives a call (`sub: never
written`, `sub: after a call`). -/

-- Before any instruction wrote it.
example : stop [borrowTo "%a"] = some (.failed (.undefined .noCarry)) := by decide +kernel
-- After a call.
example : stop [setB1, ins "call" [] [r "nop"], borrowTo "%a"] [func "nop" [] (some [ret])] 1
    = some (.failed (.undefined .noCarry)) := by decide +kernel
-- A `subc` whose guard fails does not read it.
example : results [ins "subc" ["u32"] [r "%a", r "%zero", r "%zero"] (gd "%q")]
    = some [some 0xdead, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel

end PTX.Tests.Instructions.Subc
