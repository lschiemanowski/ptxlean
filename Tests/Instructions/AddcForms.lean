module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `addc` (9.7.2.2)

The forms of `addc{.cc}.type` beside those of `Tests/Instructions/Addc.lean`, which has the
first examples of `addc` (from the pilot) and the kernels of `scripts/probes/carry.py`: one
example for each probe on `addc` of `scripts/probes/instructions.sh` under
"addc (9.7.2.2), more", under the same name (`Tests/Instructions/Common.lean` says how to
read them), and kernels of one thread with the result of each of the eight forms as the
section gives it. What the device gives for the forms is in
`Tests/Instructions/AddcVectors.lean`.
-/

namespace PTX.Tests.Instructions.AddcForms

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- addc-s64
example : verdict (ins "addc" ["s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- addc-cc-s32
example : verdict (ins "addc" ["cc", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- addc-cc-u64
example : verdict (ins "addc" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- addc-cc-u64-constant
example : verdict (ins "addc" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.int 0xffffffffffffffff))])
    = .accepted := by decide +kernel
-- addc-s64-negative
example : verdict (ins "addc" ["s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- addc-cc-component
example : verdict (ins "addc" ["cc", "u32"] [.atom (.ident "%w" (some 1)), .atom (.ident "%r"), .atom (.ident "%w" (some 0))])
    = .accepted := by decide +kernel
-- addc-cc-bucket: `ptxas` refuses the bit bucket as destination, which 9.2 of the spec allows
example : verdict (ins "addc" ["cc", "u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-u64-bucket: `ptxas` refuses the bit bucket as destination of a 64-bit form too
example : verdict (ins "addc" ["u64"] [.atom (.bucket), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- addc-cc-u64-bucket
example : verdict (ins "addc" ["cc", "u64"] [.atom (.bucket), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- addc-cc-u16
example : verdict (ins "addc" ["cc", "u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- addc-cc-float
example : verdict (ins "addc" ["cc", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- addc-cc-narrow-register
example : verdict (ins "addc" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- addc-variable
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- addc-cc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "addc" ["cc", "u32"] [.atom (.ident "%v" (some 1)), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .undefined := by decide +kernel
-- addc-cc-after-type-u64: STRICTER: the syntax of 9.7.2.2 is `addc{.cc}.type`
example : verdict (ins "addc" ["u64", "cc"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- addc-sat-after-type: STRICTER: the syntax of 9.7.2.2 has no `.sat`
example : verdict (ins "addc" ["s32", "sat"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- addc-variable-offset: STRICTER
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- addc-function: STRICTER
example : verdict (ins "addc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "inc")])
    = .invalid := by decide +kernel
-- addc-kernel: STRICTER
example : verdict (ins "addc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "k"), .atom (.ident "%r")])
    = .invalid := by decide +kernel

/-! ### The forms are features

"64-bit addc introduced in PTX ISA version 4.3", and it "requires sm_20 or higher"; "32-bit
addc is supported on all target architectures", from PTX 1.2. Both are before the oldest
version of the project (7.0): a module of PTX 7.0 for `sm_50` with each of the eight forms
is accepted. -/

def on (version : Version) (sm : Nat) (mods : List String) (t : DataType) (x : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg t x, ins "addc" mods [r x, r x, r x], ret]] version sm)).toOption.isSome

example : ([["u32"], ["s32"], ["cc", "u32"], ["cc", "s32"]].all fun m => on ⟨7, 0⟩ 50 m u32 "%r")
    = true := by decide +kernel
example : ([["u64"], ["s64"], ["cc", "u64"], ["cc", "s64"]].all fun m => on ⟨7, 0⟩ 50 m u64 "%d")
    = true := by decide +kernel

/-! ### Kernels

One thread. The registers are `%a`, `%b`, `%c`, `%d` (`.u32`, the results), `%x0`, `%x1`,
`%x2`, `%x3` (`.u64`, the results), `%one`, `%zero`, `%max`, `%e` (`.u32`), `%one64`,
`%max64`, `%e64` (`.u64`) and `%p`, `%q` (`.pred`). Every kernel begins with

```
mov.u32 %one, 1;      mov.u32 %zero, 0;     mov.u32 %max, 0xffffffff
mov.u64 %one64, 1;    mov.u64 %max64, 0xffffffffffffffff
setp.eq.u32 %p, %one, 1;   setp.eq.u32 %q, %one, 0     // true, false
mov.u32 %a, 0xdead    // and %b, %c, %d the same, and %x0 to %x3 with 0xdead
```

so that a result register the body does not write holds `0xdead` at the end. `set1` is
`add.cc.u32 %e, %max, %one`, which leaves the flag 1, and `set0` is
`add.cc.u32 %e, %one, %one`, which leaves it 0; `carryTo d` is `addc.u32 d, %zero, %zero`,
which puts the flag in a register. -/

def regs : List Stmt :=
  ["%a", "%b", "%c", "%d"].map (reg u32) ++ ["%x0", "%x1", "%x2", "%x3"].map (reg u64) ++
    ["%one", "%zero", "%max", "%e"].map (reg u32) ++ ["%one64", "%max64", "%e64"].map (reg u64) ++
    [reg pred "%p", reg pred "%q"]

def prologue : List Stmt :=
  [ins "mov" ["u32"] [r "%one", n 1], ins "mov" ["u32"] [r "%zero", n 0],
   ins "mov" ["u32"] [r "%max", n 0xffffffff], ins "mov" ["u64"] [r "%one64", n 1],
   ins "mov" ["u64"] [r "%max64", n 0xffffffffffffffff],
   ins "setp" ["eq", "u32"] [r "%p", r "%one", n 1], ins "setp" ["eq", "u32"] [r "%q", r "%one", n 0]] ++
  ["%a", "%b", "%c", "%d"].map (fun x => ins "mov" ["u32"] [r x, n 0xdead]) ++
  ["%x0", "%x1", "%x2", "%x3"].map (fun x => ins "mov" ["u64"] [r x, n 0xdead])

def set1 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%max", r "%one"]
def set0 : Stmt := ins "add" ["cc", "u32"] [r "%e", r "%one", r "%one"]
def carryTo (d : String) : Stmt := ins "addc" ["u32"] [r d, r "%zero", r "%zero"]

/-- The kernel with this body after the prologue, run by one thread up to its `ret`, and
the registers `%a` to `%d` and `%x0` to `%x3` at the end. The body has no branch. -/
def results (body : List Stmt) : Option (List (Option Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m
      (List.replicate (prologue.length + body.length) ⟨0, 0⟩) ⟨M, []⟩).toOption.map fun s =>
      ((List.range 4).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat) ++
      ((List.range 4).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨4 + k, ⟨u64, 1⟩⟩).map BitVec.toNat)

/-- `0xdead`, for a register the body does not write. -/
def un : Option Nat := some 0xdead

/-! #### Each form adds the flag

`d = a + b + CC.CF`: with the flag 0 and with the flag 1, the sum in the bits of the type,
and for `.s32` and `.s64` the same bits as for the unsigned types ("Behavior is the same
for unsigned and signed integers"). -/

-- `addc.u32`, `addc.s32`, `addc.cc.u32`, `addc.cc.s32`: `5 + 7 + CC.CF`, and
-- `0xffffffff + 0xffffffff + CC.CF` in 32 bits.
example : results [set0, ins "addc" ["u32"] [r "%a", n 5, n 7],
      set1, ins "addc" ["s32"] [r "%b", n 5, n 7],
      set0, ins "addc" ["cc", "u32"] [r "%c", r "%max", r "%max"],
      set1, ins "addc" ["cc", "s32"] [r "%d", r "%max", r "%max"]]
    = some [some 12, some 13, some 0xfffffffe, some 0xffffffff, un, un, un, un] := by decide +kernel
-- `addc.u64`, `addc.s64`, `addc.cc.u64`, `addc.cc.s64`: the flag is the one of a 32-bit
-- `add.cc`, and it is added to the 64-bit sum.
example : results [set1, ins "addc" ["u64"] [r "%x0", r "%max64", r "%one64"],
      set1, ins "addc" ["s64"] [r "%x1", r "%max64", n 0],
      set0, ins "addc" ["cc", "u64"] [r "%x2", r "%max64", r "%max64"],
      set1, ins "addc" ["cc", "s64"] [r "%x3", r "%max64", r "%max64"]]
    = some [un, un, un, un, some 1, some 0, some 0xfffffffffffffffe, some 0xffffffffffffffff] := by
  decide +kernel
-- Signed operands: `-1 + -1 + 1` is `-1` with `.s32` and `.s64`; the bits are the
-- unsigned sum's.
example : results [set1, ins "addc" ["s32"] [r "%a", n 0xffffffff, neg 1],
      set1, ins "addc" ["s64"] [r "%x0", r "%max64", neg 1]]
    = some [some 0xffffffff, un, un, un, some 0xffffffffffffffff, un, un, un] := by decide +kernel

/-! #### The flag after

"if .cc specified, carry-out written to CC.CF": `addc.cc` writes the carry out of the sum
with the flag, also where only the flag makes it leave the type; `addc` leaves the flag as
it was, also where its own sum leaves the type. -/

-- `addc.cc.u32`: `0xffffffff + 0 + 1` carries, `0xffffffff + 0 + 0` does not, `0 + 0 + 1`
-- does not.
example : results [set1, ins "addc" ["cc", "u32"] [r "%e", r "%max", r "%zero"], carryTo "%a",
      set0, ins "addc" ["cc", "u32"] [r "%e", r "%max", r "%zero"], carryTo "%b",
      set1, ins "addc" ["cc", "u32"] [r "%e", r "%zero", r "%zero"], carryTo "%c",
      set0, ins "addc" ["cc", "s32"] [r "%e", r "%max", r "%max"], carryTo "%d"]
    = some [some 1, some 0, some 0, some 1, un, un, un, un] := by decide +kernel
-- `addc.cc.u64` and `addc.cc.s64`: the carry out of 64 bits, not of 32.
example : results [set1, ins "addc" ["cc", "u64"] [r "%e64", r "%max64", n 0], carryTo "%a",
      set1, ins "addc" ["cc", "u64"] [r "%e64", n 0xffffffff, n 0], carryTo "%b",
      set0, ins "addc" ["cc", "s64"] [r "%e64", r "%max64", r "%one64"], carryTo "%c",
      set0, ins "addc" ["cc", "s64"] [r "%e64", r "%max64", n 0], carryTo "%d"]
    = some [some 1, some 0, some 1, some 0, un, un, un, un] := by decide +kernel
-- `addc` keeps the flag: after `0xffffffff + 0xffffffff + 0` the flag is still 0, after
-- `0 + 0 + 1` still 1; the same with the 64-bit types.
example : results [set0, ins "addc" ["u32"] [r "%e", r "%max", r "%max"], carryTo "%a",
      set1, ins "addc" ["s32"] [r "%e", r "%zero", r "%zero"], carryTo "%b",
      set0, ins "addc" ["u64"] [r "%e64", r "%max64", r "%max64"], carryTo "%c",
      set1, ins "addc" ["s64"] [r "%e64", n 0, n 0], carryTo "%d"]
    = some [some 0, some 1, some 0, some 1, un, un, un, un] := by decide +kernel

/-! #### Chains

The section's example with 64-bit words: `0x1_ffffffffffffffff_ffffffffffffffff + 1` over
four words of 64 bits, `add.cc.u64`, two `addc.cc.u64` and an `addc.u64`; and a 64-bit
`addc.cc` after which a 32-bit `addc` reads the flag, which is one for every type. -/

-- `128-bit and more, with u64`
example : results [ins "add" ["cc", "u64"] [r "%x0", r "%max64", r "%one64"],
      ins "addc" ["cc", "u64"] [r "%x1", r "%max64", n 0],
      ins "addc" ["cc", "s64"] [r "%x2", r "%max64", n 0],
      ins "addc" ["u64"] [r "%x3", r "%one64", n 0]]
    = some [un, un, un, un, some 0, some 0, some 0, some 2] := by decide +kernel
-- `one flag for every type`: `addc.cc.u64` sets it, `addc.u32` reads it.
example : results [set0, ins "addc" ["cc", "u64"] [r "%e64", r "%max64", r "%one64"],
      ins "addc" ["u32"] [r "%a", r "%max", n 0], carryTo "%b"]
    = some [some 0, some 1, un, un, un, un, un, un] := by decide +kernel
-- `guard false`: an `addc.cc` whose guard fails neither writes the destination nor the flag.
example : results [set1, ins "addc" ["cc", "u64"] [r "%x0", r "%one64", n 0] (gd "%q"), carryTo "%a",
      set0, ins "addc" ["cc", "u64"] [r "%x1", r "%max64", r "%max64"] (gd "%q"), carryTo "%b",
      set1, ins "addc" ["u64"] [r "%x2", n 5, n 6] (gd "%p")]
    = some [some 1, some 0, un, un, un, un, some 12, un] := by decide +kernel

end PTX.Tests.Instructions.AddcForms
