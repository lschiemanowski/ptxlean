module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `subc` (9.7.2.4)

The forms of `subc{.cc}.type` beside those of `Tests/Instructions/Subc.lean`, which has the
first examples of `subc` (from the pilot) and the kernels of `scripts/probes/carry.py` and
`scripts/probes/borrow.py`: one example for each probe on `subc` of
`scripts/probes/instructions.sh` under "subc (9.7.2.4), more", under the same name
(`Tests/Instructions/Common.lean` says how to read them), and kernels of one thread with the
result of each of the eight forms as the section gives it, and what the model says of a
`subc` after each kind of writer of the flag (`scripts/probes/subc.py`, `WRITERS`). What
the device gives for the forms is in `Tests/Instructions/SubcVectors.lean`.
-/

namespace PTX.Tests.Instructions.SubcForms

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- subc-u32-signed-register
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- subc-s64
example : verdict (ins "subc" ["s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- subc-cc-s32
example : verdict (ins "subc" ["cc", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- subc-cc-u64
example : verdict (ins "subc" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%bd")])
    = .accepted := by decide +kernel
-- subc-cc-u64-constant
example : verdict (ins "subc" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.int 0xffffffffffffffff))])
    = .accepted := by decide +kernel
-- subc-s64-negative
example : verdict (ins "subc" ["s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- subc-warp-size
example : verdict (ins "subc" ["cc", "u32"] [r "%r", .const .warpSize, r "%r"])
    = .accepted := by decide +kernel
-- subc-cc-component
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%w" (some 1)), .atom (.ident "%r"), .atom (.ident "%w" (some 0))])
    = .accepted := by decide +kernel
-- subc-u64-component
example : verdict (ins "subc" ["u64"] [sel "%vd" 1, sel "%vd" 0, r "%d"])
    = .accepted := by decide +kernel
-- subc-cc-bucket: `ptxas` refuses the bit bucket as destination; 9.2 of the spec says only
-- that `_` may stand for the destination of "some instructions", and 9.7.2.4 gives `d`
example : verdict (ins "subc" ["cc", "u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-u64-bucket
example : verdict (ins "subc" ["u64"] [.atom (.bucket), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- subc-cc-u64-bucket
example : verdict (ins "subc" ["cc", "u64"] [.atom (.bucket), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- subc-cc-u16
example : verdict (ins "subc" ["cc", "u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- subc-cc-float
example : verdict (ins "subc" ["cc", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- subc-cc-b64
example : verdict (ins "subc" ["cc", "b64"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- subc-cc-narrow-register
example : verdict (ins "subc" ["cc", "s64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-cc-wide-destination
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%d"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-variable
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "g")])
    = .invalid := by decide +kernel
-- subc-cc-float-constant
example : verdict (ins "subc" ["cc", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- subc-cc-rounding
example : verdict (ins "subc" ["cc", "rn", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-cc-no-type
example : verdict (ins "subc" ["cc"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-cc-pred
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%p"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-cc-sat
example : verdict (ins "subc" ["cc", "sat", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- subc-pred-modifier
example : verdict (ins "subc" ["pred", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- subc-cc-guard-component: PART: a guarded write to a component of a vector register (`docs/deviations.md`)
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%v" (some 1)), .atom (.ident "%r"), .atom (.ident "%r")] (gd "%p"))
    = .undefined := by decide +kernel
-- subc-u64-guard-component: PART
example : verdict (ins "subc" ["u64"] [sel "%vd" 1, r "%d", r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- subc-cc-after-type-u64: STRICTER: the syntax of 9.7.2.4 is `subc{.cc}.type`
example : verdict (ins "subc" ["u64", "cc"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- subc-sat-after-type: STRICTER: the syntax of 9.7.2.4 has no `.sat`
example : verdict (ins "subc" ["s32", "sat"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- subc-variable-offset: STRICTER
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- subc-function: STRICTER
example : verdict (ins "subc" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "inc")])
    = .invalid := by decide +kernel
-- subc-kernel: STRICTER
example : verdict (ins "subc" ["cc", "u32"] [.atom (.ident "%r"), .atom (.ident "k"), .atom (.ident "%r")])
    = .invalid := by decide +kernel

/-! ### The forms are features

"64-bit subc introduced in PTX ISA version 4.3", and it "requires sm_20 or higher"; "32-bit
subc is supported on all target architectures", from PTX 1.2. Both are before the oldest
version of the project (7.0): a module of PTX 7.0 for `sm_50` with each of the eight forms
is accepted. -/

def on (version : Version) (sm : Nat) (mods : List String) (t : DataType) (x : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg t x, ins "subc" mods [r x, r x, r x], ret]] version sm)).toOption.isSome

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

so that a result register the body does not write holds `0xdead` at the end. `setB1` is
`sub.cc.u32 %e, %zero, %one`, which borrows, and `setB0` is `sub.cc.u32 %e, %one, %zero`,
which does not; `borrowTo d` is `subc.u32 d, %zero, %zero`, which puts the borrow in a
register, as `0xffffffff` or 0. -/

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

def setB1 : Stmt := ins "sub" ["cc", "u32"] [r "%e", r "%zero", r "%one"]
def setB0 : Stmt := ins "sub" ["cc", "u32"] [r "%e", r "%one", r "%zero"]
def borrowTo (d : String) : Stmt := ins "subc" ["u32"] [r d, r "%zero", r "%zero"]

/-- The kernel with this body after the prologue, run by one thread up to its `ret`: the
state, or why it stopped. The body has no branch. -/
def run (body : List Stmt) : Option (Except Stop Exec) :=
  ((link PTX.Instructions.decoder (modOf [kernel (regs ++ prologue ++ body ++ [ret])])).toOption.bind
    fun m => (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m
      (List.replicate (prologue.length + body.length) ⟨0, 0⟩) ⟨M, []⟩

/-- The registers `%a` to `%d` and `%x0` to `%x3` at the end. -/
def results (body : List Stmt) : Option (List (Option Nat)) :=
  (run body).bind fun r => r.toOption.map fun s =>
    ((List.range 4).map fun k =>
      (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨k, ⟨u32, 1⟩⟩).map BitVec.toNat) ++
    ((List.range 4).map fun k =>
      (s.machine.thread? ⟨0, 0⟩).bind fun th => (th.readReg ⟨4 + k, ⟨u64, 1⟩⟩).map BitVec.toNat)

/-- Why the kernel stopped before its `ret`, if it did. -/
def stop (body : List Stmt) : Option Stop :=
  (run body).bind fun r => match r with | .error e => some e | .ok _ => none

/-- `0xdead`, for a register the body does not write. -/
def un : Option Nat := some 0xdead

/-! #### Each form takes the flag away

`d = a - (b + CC.CF)`: with no borrow and with a borrow before, the difference in the bits
of the type, and for `.s32` and `.s64` the same bits as for the unsigned types ("Behavior is
the same for unsigned and signed integers"). -/

-- `subc.u32`, `subc.s32`, `subc.cc.u32`, `subc.cc.s32`: `7 - (5 + CC.CF)`, and
-- `0 - (0xffffffff + CC.CF)` in 32 bits.
example : results [setB0, ins "subc" ["u32"] [r "%a", n 7, n 5],
      setB1, ins "subc" ["s32"] [r "%b", n 7, n 5],
      setB0, ins "subc" ["cc", "u32"] [r "%c", r "%zero", r "%max"],
      setB1, ins "subc" ["cc", "s32"] [r "%d", r "%zero", r "%max"]]
    = some [some 2, some 1, some 1, some 0, un, un, un, un] := by decide +kernel
-- `subc.u64`, `subc.s64`, `subc.cc.u64`, `subc.cc.s64`: the flag is the one of a 32-bit
-- `sub.cc`, and it is taken away from the 64-bit difference.
example : results [setB1, ins "subc" ["u64"] [r "%x0", n 0, n 0],
      setB1, ins "subc" ["s64"] [r "%x1", r "%one64", n 0],
      setB0, ins "subc" ["cc", "u64"] [r "%x2", n 0, r "%max64"],
      setB1, ins "subc" ["cc", "s64"] [r "%x3", r "%max64", r "%max64"]]
    = some [un, un, un, un, some 0xffffffffffffffff, some 0, some 1, some 0xffffffffffffffff] := by
  decide +kernel
-- Signed operands: `-1 - (-1 + 1)` is `-1` with `.s32` and `.s64`; the bits are the
-- unsigned difference's.
example : results [setB1, ins "subc" ["s32"] [r "%a", n 0xffffffff, neg 1],
      setB1, ins "subc" ["s64"] [r "%x0", r "%max64", neg 1]]
    = some [some 0xffffffff, un, un, un, some 0xffffffffffffffff, un, un, un] := by decide +kernel

/-! #### The flag after

"if .cc specified, borrow-out written to CC.CF": `subc.cc` writes the borrow out of the
difference with the flag, also where only the flag makes it borrow (`a` equal to `b`);
`subc` leaves the flag as it was, also where its own difference borrows. -/

-- `subc.cc.u32`: `5 - (5 + 1)` borrows, `5 - (5 + 0)` does not, `0 - (0xffffffff + 0)`
-- borrows, `0xffffffff - (0xffffffff + 1)` borrows.
example : results [setB1, ins "subc" ["cc", "u32"] [r "%e", n 5, n 5], borrowTo "%a",
      setB0, ins "subc" ["cc", "u32"] [r "%e", n 5, n 5], borrowTo "%b",
      setB0, ins "subc" ["cc", "u32"] [r "%e", r "%zero", r "%max"], borrowTo "%c",
      setB1, ins "subc" ["cc", "s32"] [r "%e", r "%max", r "%max"], borrowTo "%d"]
    = some [some 0xffffffff, some 0, some 0xffffffff, some 0xffffffff, un, un, un, un] := by
  decide +kernel
-- `subc.cc.u64` and `subc.cc.s64`: the borrow out of 64 bits, not of 32.
example : results [setB1, ins "subc" ["cc", "u64"] [r "%e64", n 0x100000000, n 0], borrowTo "%a",
      setB1, ins "subc" ["cc", "u64"] [r "%e64", n 0, n 0], borrowTo "%b",
      setB0, ins "subc" ["cc", "s64"] [r "%e64", r "%max64", r "%max64"], borrowTo "%c",
      setB0, ins "subc" ["cc", "s64"] [r "%e64", r "%one64", r "%max64"], borrowTo "%d"]
    = some [some 0, some 0xffffffff, some 0, some 0xffffffff, un, un, un, un] := by decide +kernel
-- `subc` keeps the flag: after `0 - (0xffffffff + 0)` the flag is still 0, after
-- `5 - (0 + 1)` still 1; the same with the 64-bit types.
example : results [setB0, ins "subc" ["u32"] [r "%e", r "%zero", r "%max"], borrowTo "%a",
      setB1, ins "subc" ["s32"] [r "%e", n 5, r "%zero"], borrowTo "%b",
      setB0, ins "subc" ["u64"] [r "%e64", n 0, r "%max64"], borrowTo "%c",
      setB1, ins "subc" ["s64"] [r "%e64", r "%max64", n 0], borrowTo "%d"]
    = some [some 0, some 0xffffffff, some 0, some 0xffffffff, un, un, un, un] := by decide +kernel

/-! #### Chains

The section's example with 64-bit words: `2^192 - 1` over four words of 64 bits,
`sub.cc.u64`, two `subc.cc.u64` and a `subc.u64`; and a 64-bit `subc.cc` after which a
32-bit `subc` reads the flag, which is one for every type. -/

-- `256 bits, with u64`
example : results [ins "sub" ["cc", "u64"] [r "%x0", n 0, r "%one64"],
      ins "subc" ["cc", "u64"] [r "%x1", n 0, n 0],
      ins "subc" ["cc", "s64"] [r "%x2", n 0, n 0],
      ins "subc" ["u64"] [r "%x3", r "%one64", n 0]]
    = some [un, un, un, un, some 0xffffffffffffffff, some 0xffffffffffffffff,
        some 0xffffffffffffffff, some 0] := by decide +kernel
-- `one flag for every type`: `subc.cc.u64` sets it, `subc.u32` reads it.
example : results [setB0, ins "subc" ["cc", "u64"] [r "%e64", r "%one64", r "%max64"],
      ins "subc" ["u32"] [r "%a", r "%max", n 0], borrowTo "%b"]
    = some [some 0xfffffffe, some 0xffffffff, un, un, un, un, un, un] := by decide +kernel
-- `guard false`: a `subc.cc` whose guard fails neither writes the destination nor the flag.
example : results [setB1, ins "subc" ["cc", "u64"] [r "%x0", r "%max64", n 0] (gd "%q"), borrowTo "%a",
      setB0, ins "subc" ["cc", "u64"] [r "%x1", n 0, r "%max64"] (gd "%q"), borrowTo "%b",
      setB1, ins "subc" ["u64"] [r "%x2", n 6, n 5] (gd "%p")]
    = some [some 0xffffffff, some 0, un, un, un, un, some 0, un] := by decide +kernel

/-! #### Each kind of writer of the flag

The section's formula reads one flag, which `sub.cc`, `subc.cc`, `add.cc`, `addc.cc` and
`mad.cc` write (9.7.2). After a subtraction the device gives what the formula gives, and the
model with it (above, and `Tests/Instructions/Subc.lean`). After an addition the device
reads the flag as a borrow where it is 0 (`docs/deviations.md`, D15; `scripts/probes/subc.py`,
`WRITERS`), and the model gives such a read no meaning: `subc` and `subc.cc` after `add.cc`,
`addc.cc` and `mad.cc` are `unsupported`, as is `addc` after `subc.cc` (the flag after
`subc.cc` read by `addc`) and after `subc` that kept the flag of `sub.cc`. -/

def mixed : Option Stop :=
  some (.failed (.unsupported
    "a carry flag that an addition wrote and a subtraction reads, or the other way round"))

-- `subc` after `add.cc.u64`, `subc.cc` after `addc.cc.u32`, after `mad.lo.cc.u32`, and
-- `subc.s64` after `mad.hi.cc.u64`.
example : (stop [ins "add" ["cc", "u64"] [r "%e64", r "%max64", r "%one64"], borrowTo "%a"],
      stop [setB0, ins "add" ["cc", "u32"] [r "%e", r "%one", r "%one"],
        ins "addc" ["cc", "u32"] [r "%e", r "%max", r "%one"],
        ins "subc" ["cc", "u32"] [r "%a", n 7, n 5]],
      stop [ins "mad" ["lo", "cc", "u32"] [r "%e", r "%max", r "%one", r "%one"],
        ins "subc" ["cc", "u32"] [r "%a", n 7, n 5]],
      stop [ins "mad" ["hi", "cc", "u64"] [r "%e64", r "%max64", r "%max64", r "%max64"],
        ins "subc" ["s64"] [r "%x0", n 7, n 5]])
    = (mixed, mixed, mixed, mixed) := by decide +kernel
-- `addc` after `subc.cc`, and after a `subc` that kept the flag of `sub.cc`.
example : (stop [setB0, ins "subc" ["cc", "u32"] [r "%a", r "%zero", r "%one"],
        ins "addc" ["u32"] [r "%b", r "%zero", r "%zero"]],
      stop [setB1, ins "subc" ["u64"] [r "%x0", n 7, n 5],
        ins "addc" ["u32"] [r "%b", r "%zero", r "%zero"]])
    = (mixed, mixed) := by decide +kernel
-- `sub.cc` writes over the flag of an addition: after `add.cc` and `sub.cc`, `subc.cc` reads
-- the borrow, and `subc` the borrow `subc.cc` wrote.
example : results [ins "add" ["cc", "u32"] [r "%e", r "%max", r "%one"], setB1,
      ins "subc" ["cc", "u32"] [r "%a", n 7, n 7], borrowTo "%b"]
    = some [some 0xffffffff, some 0xffffffff, un, un, un, un, un, un] := by decide +kernel

end PTX.Tests.Instructions.SubcForms
