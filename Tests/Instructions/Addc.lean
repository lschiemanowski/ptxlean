module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `add.cc` and `addc`

What the decoder of `PTXLean/Instructions/Addc.lean` says, with one example for each probe
on `add.cc` and `addc` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and kernels of one thread with
what an RTX 5090 gave for them (`scripts/probes/carry.py`).
-/

namespace PTX.Tests.Instructions.Addc

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- add-cc
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- add-cc-u16
example : verdict (ins "add" ["cc", "u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- add-cc-sat
example : verdict (ins "add" ["cc", "sat", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- add-cc-float
example : verdict (ins "add" ["cc", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- add-cc-constant
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- add-cc-constants
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 1)), .atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- add-cc-single-register
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- add-cc-single-destination
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%f"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-wide-register
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-signed
example : verdict (ins "add" ["cc", "s32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- add-cc-bits
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%br"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- add-cc-component
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- add-cc-bucket
example : verdict (ins "add" ["cc", "u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-special-register
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- add-cc-u64
example : verdict (ins "add" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- add-cc-u64-narrow
example : verdict (ins "add" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-guard
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- add-cc-twice: STRICTER: the syntax of the spec has `.cc` once (9.7.2.1)
example : verdict (ins "add" ["cc", "cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .undefined := by decide +kernel
-- add-cc-after-type: STRICTER: the syntax of the spec is `add.cc.type` (9.7.2.1)
example : verdict (ins "add" ["u32", "cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- add-cc-after-type-u64: STRICTER
example : verdict (ins "add" ["u64", "cc"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- add-cc-s64-negative
example : verdict (ins "add" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- add-cc-u64-constant
example : verdict (ins "add" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.int 0xffffffffffffffff))])
    = .accepted := by decide +kernel
-- add-cc-no-type
example : verdict (ins "add" ["cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-two-types
example : verdict (ins "add" ["cc", "u32", "s32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-two-operands
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-four-operands
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-rounding
example : verdict (ins "add" ["cc", "rn", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-float-constant
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- add-cc-pred
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-variable
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- add-cc-pred-modifier: STRICTER: the syntax of 9.7.2.1 has no modifier but `.cc` and the type
example : verdict (ins "add" ["cc", "pred", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- add-cc-variable-offset: STRICTER
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- add-cc-function: STRICTER
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "inc")])
    = .invalid := by decide +kernel
-- add-cc-kernel: STRICTER
example : verdict (ins "add" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "k"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-u32
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- addc-cc
example : verdict (ins "addc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- addc-cc-after-type: STRICTER: the syntax of the spec is `addc{.cc}.type` (9.7.2.2)
example : verdict (ins "addc" ["u32", "cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- addc-s32
example : verdict (ins "addc" ["s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- addc-u64
example : verdict (ins "addc" ["u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- addc-cc-s64
example : verdict (ins "addc" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- addc-u16: STRICTER: the types of `addc` are `.u32`, `.s32`, `.u64` and `.s64` (9.7.2.2)
example : verdict (ins "addc" ["u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- addc-b32
example : verdict (ins "addc" ["b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- addc-f32
example : verdict (ins "addc" ["f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- addc-sat: STRICTER: the spec has no saturation for `addc` (9.7.2.2)
example : verdict (ins "addc" ["sat", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- addc-cc-twice: STRICTER: the syntax of the spec has `.cc` once (9.7.2.2)
example : verdict (ins "addc" ["cc", "cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-no-type
example : verdict (ins "addc" [] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-two-types
example : verdict (ins "addc" ["u32", "s32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-constant
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- addc-constants
example : verdict (ins "addc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 1)), .atom (.imm (.int 2))])
    = .accepted := by decide +kernel
-- addc-negative
example : verdict (ins "addc" ["s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- addc-float-constant
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- addc-bits
example : verdict (ins "addc" ["u32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- addc-float-register
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%f"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-wide-register
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-narrow-register
example : verdict (ins "addc" ["u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-component
example : verdict (ins "addc" ["u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- addc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "addc" ["u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .undefined := by decide +kernel
-- addc-bucket
example : verdict (ins "addc" ["u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-special-register
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- addc-guard
example : verdict (ins "addc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- addc-two-operands
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-four-operands
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-rounding
example : verdict (ins "addc" ["rn", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-pred
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%p"), .atom (.ident "%r")])
    = .invalid := by decide +kernel

/-! ### The instruction is a feature

"64-bit `add.cc` introduced in PTX ISA version 4.3", and it requires "`sm_20` or higher";
the 32-bit forms are in every version and on every target. -/

def tableWide : FeatureTable := fun f =>
  if f == PTX.Instructions.Addc.wideFeature then some [{ since := ⟨4, 3⟩, rule := .atLeast 20 }]
  else table f

def wideOn (version : Version) (sm : Nat) (opcode : String) (mods : List String) : Bool :=
  (check tableWide PTX.Instructions.decoder
    (modOf [kernel [reg u64 "%d", ins opcode mods [r "%d", r "%d", r "%d"], ret]] version
      sm)).toOption.isSome

example : (wideOn ⟨7, 0⟩ 70 "add" ["cc", "u64"], wideOn ⟨9, 2⟩ 120 "addc" ["cc", "u64"])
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

as the kernels of `scripts/probes/carry.py` do: a register of `%a` to `%d` that the body
does not write holds `0xdead` at the end.

`set1` is `add.cc.u32 %e, %max, %one`, which leaves the carry 1, and `set0` is
`add.cc.u32 %e, %one, %one`, which leaves it 0. `carryTo d` is `addc.u32 d, %zero, %zero`:
it puts the carry in a register. -/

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
def set0 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%one", r "%one"]
def carryTo (d : String) : Stmt := ins "addc" ["u32"] [r d, r "%zero", r "%zero"]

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

-- `carry in`: `addc` adds the carry `add.cc` left.
example : results [set1, carryTo "%a", set0, carryTo "%b"]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `addc.cc chain`: `0xffffffff + 0 + 1` is 0 with a carry, which the next `addc.cc` adds
-- and clears.
example : results [set1, ins "addc" ["cc", "u32"] [r "%a", r "%max", r "%zero"],
      ins "addc" ["cc", "u32"] [r "%b", r "%zero", r "%zero"], carryTo "%c"]
    = some [some 0, some 1, some 0, some 0xdead] := by decide +kernel
-- `other instructions between`: "No other instructions access the condition code".
example : results [set1, ins "mov" ["u32"] [r "%f", r "%max"],
      ins "add" ["u32"] [r "%f", r "%f", r "%one"], carryTo "%a"]
    = some [some 1, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `guard false keeps carry`: an instruction whose guard fails is not executed.
example : results [set1, ins "add" ["cc", "u32"] [r "%e", r "%one", r "%one"] (gd "%q"),
      carryTo "%a", set0, ins "add" ["cc", "u32"] [r "%e", r "%max", r "%one"] (gd "%q"),
      carryTo "%b"]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `addc without .cc keeps`: it reads the carry and leaves it, also where its own sum has
-- a carry out.
example : results [set1, carryTo "%a", carryTo "%b", set0,
      ins "addc" ["u32"] [r "%c", r "%max", r "%max"], carryTo "%d"]
    = some [some 1, some 1, some 0xfffffffe, some 0] := by decide +kernel
-- `across a branch`
example : results [set1, ins "bra" [] [r "l"] (gd "%p"), ins "mov" ["u32"] [r "%f", n 1],
      L "l", carryTo "%a"] (skipped := 1)
    = some [some 1, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `u64`: the carry out of 64 bits, and the low bits of the sum.
example : results [ins "mov" ["u64"] [r "%x", n 0xffffffffffffffff], ins "mov" ["u64"] [r "%y", n 1],
      ins "add" ["cc", "u64"] [r "%z", r "%x", r "%y"], carryTo "%a"]
    = some [some 1, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel
-- `signed`: "Behavior is the same for unsigned and signed integers."
example : results [ins "add" ["cc", "s32"] [r "%e", r "%max", r "%one"],
      ins "addc" ["s32"] [r "%a", r "%zero", r "%zero"]]
    = some [some 1, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel

/-! #### Instructions that do not belong to 9.7.2

"No other instructions access the condition code": in the model no other instruction
reads or writes the flag, and on the device these leave it (`scripts/probes/carry.py`,
under the same names). -/

def ones64 : Stmt := ins "mov" ["u64"] [r "%x", n 0xffffffffffffffff]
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

-- `64-bit add between`
example : results [ones64, ins "mov" ["u64"] [r "%y", n 1], set1, ins "add" ["u64"] [r "%z", r "%x", r "%y"],
      carryTo "%a", set0, ins "add" ["u64"] [r "%z", r "%x", r "%x"], carryTo "%b"]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `sub, mul and mad between`
example : results ([ones64, ins "mov" ["u64"] [r "%y", n 1], set1] ++ mix ++ [carryTo "%a", set0] ++ mix ++
      [carryTo "%b"])
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `setp and selp between`
example : results ([set1] ++ cmp ++ [carryTo "%a", set0] ++ cmp ++ [carryTo "%b"])
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `shifts and cvt between`
example : results ([ones64, set1] ++ shift ++ [carryTo "%a", set0] ++ shift ++ [carryTo "%b"])
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `branch not taken`: a branch whose guard fails.
example : results [set1, ins "bra" [] [r "l"] (gd "%q"), ins "mov" ["u32"] [r "%f", n 1], L "l",
      carryTo "%a", set0, ins "bra" [] [r "m"] (gd "%q"), ins "mov" ["u32"] [r "%f", n 2], L "m",
      carryTo "%b"]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel
-- `addc.cc guard false keeps`: an `addc.cc` whose guard fails neither adds nor writes it.
example : results [set1, ins "addc" ["cc", "u32"] [r "%e", r "%zero", r "%zero"] (gd "%q"),
      carryTo "%a", set0, ins "addc" ["cc", "u32"] [r "%e", r "%max", r "%max"] (gd "%q"), carryTo "%b"]
    = some [some 1, some 0, some 0xdead, some 0xdead] := by decide +kernel

/-! #### The example of the section

```
@p  add.cc.u32   x1,y1,z1;   // extended-precision addition of
@p  addc.cc.u32  x2,y2,z2;   // two 128-bit values
@p  addc.cc.u32  x3,y3,z3;
@p  addc.u32     x4,y4,z4;
```

with `%a` to `%d` as `x1` to `x4`: `0x00000001_ffffffff_ffffffff_ffffffff + 1`. -/

def example128 (g : String) : List Stmt :=
  [ins "add" ["cc", "u32"] [r "%a", r "%max", r "%one"] (gd g),
   ins "addc" ["cc", "u32"] [r "%b", r "%max", r "%zero"] (gd g),
   ins "addc" ["cc", "u32"] [r "%c", r "%max", r "%zero"] (gd g),
   ins "addc" ["u32"] [r "%d", r "%one", r "%zero"] (gd g)]

-- `section example`
example : results (example128 "%p") = some [some 0, some 0, some 0, some 2] := by decide +kernel
-- `section example, guard false`: nothing is executed, and no flag is read.
example : results (example128 "%q") = some [some 0xdead, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel

/-! #### Where the carry has no value

The model is stricter than the device here: a carry that was never written reads as 0 on
the RTX 5090, and a carry survives a call there (`never written`, `after a call`). -/

-- Before any instruction wrote it.
example : stop [carryTo "%a"] = some (.failed (.undefined .noCarry)) := by decide +kernel
-- After a call: "The condition code register is not preserved across calls". The function
-- `nop` is `.func nop () { ret; }`, and its `ret` is one step more.
example : stop [set1, ins "call" [] [r "nop"], carryTo "%a"] [func "nop" [] (some [ret])] 1
    = some (.failed (.undefined .noCarry)) := by decide +kernel
-- An `addc` whose guard fails does not read it.
example : results [ins "addc" ["u32"] [r "%a", r "%zero", r "%zero"] (gd "%q")]
    = some [some 0xdead, some 0xdead, some 0xdead, some 0xdead] := by decide +kernel

end PTX.Tests.Instructions.Addc
