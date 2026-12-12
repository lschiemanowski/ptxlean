module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `vset` (9.7.20.1.4)

What the decoder of `PTXLean/Instructions/Vset.lean` says, with one example for each probe
on `vset` in `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
edges of the types; where the model stops (`Vset.outsideOf`, at the cases of `BOUNDARY` in
`scripts/probes/vset.py`); and a kernel, stepped.
-/

namespace PTX.Tests.Instructions.Vset

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.Video (SecOp Cmp)

/-! ### Types and modifiers -/

-- vset-u32-u32-eq
example : verdict (ins "vset" ["u32", "u32", "eq"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vset-u32-s32-ne
example : verdict (ins "vset" ["u32", "s32", "ne"] [r "%r", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- vset-section-example
example : verdict (ins "vset" ["s32", "u32", "lt"] [r "%r", r "%s", r "%r2"])
    = .accepted := by decide +kernel
-- vset-s32-s32-le
example : verdict (ins "vset" ["s32", "s32", "le"] [r "%r", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- vset-u32-u32-gt
example : verdict (ins "vset" ["u32", "u32", "gt"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vset-s32-u32-ge
example : verdict (ins "vset" ["s32", "u32", "ge"] [r "%r", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- vset-u32-u32-lt-add
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- vset-s32-s32-eq-min
example : verdict (ins "vset" ["s32", "s32", "eq", "min"] [r "%r", r "%s", r "%s", r "%r"])
    = .accepted := by decide +kernel
-- vset-u32-s32-ge-max
example : verdict (ins "vset" ["u32", "s32", "ge", "max"] [r "%r", r "%r", r "%s", r "%r2"])
    = .accepted := by decide +kernel
-- vset-merge-without-selector: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vset-merge-not-ptx
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "%r2", r "%f"])
    = .invalid := by decide +kernel
-- vset-cmp-before-types: STRICTER
example : verdict (ins "vset" ["lt", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-cmp-between-types: STRICTER
example : verdict (ins "vset" ["u32", "lt", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-add-before-cmp: STRICTER
example : verdict (ins "vset" ["u32", "u32", "add", "lt"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vset-add-before-types: STRICTER
example : verdict (ins "vset" ["add", "u32", "u32", "lt"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vset-sat
example : verdict (ins "vset" ["u32", "u32", "lt", "sat"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-sat-before-cmp
example : verdict (ins "vset" ["u32", "u32", "sat", "lt"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-sat-add
example : verdict (ins "vset" ["u32", "u32", "lt", "sat", "add"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vset-three-types
example : verdict (ins "vset" ["u32", "u32", "u32", "lt"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-one-type
example : verdict (ins "vset" ["u32", "lt"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-no-cmp
example : verdict (ins "vset" ["u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-cmp-twice
example : verdict (ins "vset" ["u32", "u32", "lt", "lt"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-lo
example : verdict (ins "vset" ["u32", "u32", "lo"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-hs
example : verdict (ins "vset" ["u32", "u32", "hs"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-ltu
example : verdict (ins "vset" ["u32", "u32", "ltu"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-two-secops
example : verdict (ins "vset" ["u32", "u32", "lt", "add", "min"] [r "%r", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- vset-ftz
example : verdict (ins "vset" ["u32", "u32", "eq", "ftz"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-b32
example : verdict (ins "vset" ["b32", "u32", "lt"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-s16
example : verdict (ins "vset" ["s16", "s16", "lt"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-u64
example : verdict (ins "vset" ["u64", "u64", "lt"] [r "%r", r "%d", r "%d"])
    = .invalid := by decide +kernel

/-! ### Operands -/

-- vset-secop-three-operands
example : verdict (ins "vset" ["u32", "u32", "lt", "min"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-five-operands
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vset-two-operands
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- vset-signed-destination
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%s", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- vset-bits-registers
example : verdict (ins "vset" ["s32", "s32", "lt", "max"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- vset-signed-c
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", r "%s"])
    = .accepted := by decide +kernel
-- vset-wide-destination
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%d", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-wide-source
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%d", r "%r2"])
    = .invalid := by decide +kernel
-- vset-wide-c
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", r "%bd"])
    = .invalid := by decide +kernel
-- vset-narrow-source
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%h", r "%r2"])
    = .invalid := by decide +kernel
-- vset-float-source
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%f", r "%r2"])
    = .invalid := by decide +kernel
-- vset-float-destination
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%f", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-predicate-destination
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-half-pair-register: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- vset-constant-a: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", n 1, r "%r2"])
    = .invalid := by decide +kernel
-- vset-constant-b: STRICTER
example : verdict (ins "vset" ["s32", "s32", "lt"] [r "%r", r "%s", neg 2])
    = .invalid := by decide +kernel
-- vset-constant-c: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", n 3])
    = .invalid := by decide +kernel
-- vset-warp-size: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", .const .warpSize])
    = .invalid := by decide +kernel
-- vset-constant-destination
example : verdict (ins "vset" ["u32", "u32", "lt"] [n 1, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-component-source
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", sel "%v" 1, r "%r2"])
    = .invalid := by decide +kernel
-- vset-component-destination
example : verdict (ins "vset" ["u32", "u32", "lt"] [sel "%v" 0, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-component-c
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", sel "%vb" 1])
    = .invalid := by decide +kernel
-- vset-bucket
example : verdict (ins "vset" ["u32", "u32", "lt"] [.atom .bucket, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- vset-special-register
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- vset-not-predicate
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", .atom (.not "%p"), r "%r2"])
    = .invalid := by decide +kernel
-- vset-address-operand
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", .brackets [.atom (.ident "%r")], r "%r2"])
    = .invalid := by decide +kernel
-- vset-variable
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "g"])
    = .invalid := by decide +kernel
-- vset-function: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "inc"])
    = .invalid := by decide +kernel
-- vset-kernel: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "k", r "%r2"])
    = .invalid := by decide +kernel
-- vset-variable-offset
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- vset-variable-offset-c: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt", "add"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- vset-merge-variable-offset: STRICTER
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel

/-! ### Guards -/

-- vset-guard
example : verdict (ins "vset" ["u32", "u32", "lt"] [r "%r", r "%r", r "%r2"] (gd "%p"))
    = .accepted := by decide +kernel
-- vset-guard-negated
example : verdict (ins "vset" ["s32", "u32", "ge", "min"] [r "%r", r "%s", r "%r", r "%r"] (gd "%p" true))
    = .accepted := by decide +kernel
-- vset-guard-component
example : verdict (ins "vset" ["u32", "u32", "lt"] [sel "%w" 1, r "%r", r "%r2"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

`ta` and `tb` the whole words, sign-extended for `.s32` and zero-extended for `.u32`, compared
as numbers; `tmp` 1 or 0; the secondary operation with `c` unsigned; the low 32 bits. -/

/-- `vset.ta.tb.cmp{.sec}` of `a`, `b`, `c`, as a number. -/
def v (ta tb : DataType) (cmp : Cmp) (sec : Option SecOp) (a b c : Nat) : Nat :=
  (PTX.Instructions.Vset.valueOf ta tb cmp sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)).toNat

/-- Whether the device differs from the section for these sources (`Vset.outsideOf`). -/
def stops (ta tb : DataType) (cmp : Cmp) (sec : Option SecOp) (a b c : Nat) : Bool :=
  PTX.Instructions.Vset.outsideOf ta tb cmp sec (BitVec.ofNat _ a) (BitVec.ofNat _ b)
    (BitVec.ofNat _ c)

-- Each comparison, 1 where it holds and 0 where it does not.
example : [v s32 s32 .eq none 5 5 0, v s32 s32 .ne none 5 5 0, v s32 s32 .lt none 5 5 0,
    v s32 s32 .le none 5 5 0, v s32 s32 .gt none 5 5 0, v s32 s32 .ge none 5 5 0,
    v u32 u32 .eq none 4 5 0, v u32 u32 .ne none 4 5 0, v u32 u32 .lt none 4 5 0,
    v u32 u32 .le none 4 5 0, v u32 u32 .gt none 4 5 0, v u32 u32 .ge none 4 5 0]
    = [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0] := by decide +kernel

-- The numbers, each source by its own type: 0xffffffff is 4294967295 as `.u32` and -1 as
-- `.s32`; 0x80000000 is 2^31 and -2^31.
example : [v u32 s32 .gt none 0xFFFFFFFF 0xFFFFFFFF 0, v s32 u32 .lt none 0xFFFFFFFF 0xFFFFFFFF 0,
    v u32 u32 .eq none 0xFFFFFFFF 0xFFFFFFFF 0, v s32 u32 .eq none 0xFFFFFFFF 0xFFFFFFFF 0,
    v s32 s32 .le none 0x80000000 0x7FFFFFFF 0, v u32 u32 .le none 0x80000000 0x7FFFFFFF 0,
    v u32 s32 .ge none 0x80000000 0x80000000 0, v s32 s32 .ne none 0x80000000 0x80000000 0,
    v s32 u32 .lt none 0xFFFFFFFF 0 0]
    = [1, 1, 1, 0, 1, 0, 1, 0, 1] := by decide +kernel

-- The secondary operation, `c` unsigned: `.add` of the low 32 bits; `.min` 0 only where
-- `c` is 0; `.max` `c` unless `c` is 0.
example : [v u32 u32 .ne (some .add) 0 1 0xFFFFFFFF, v u32 u32 .ne (some .add) 0 0 0xFFFFFFFF,
    v s32 u32 .eq (some .add) 0 0 0x7FFFFFFF, v u32 u32 .ge (some .min) 0x80000000 0x7FFFFFFF 0xFFFFFFFF,
    v u32 s32 .gt (some .min) 0xFFFFFFFF 0xFFFFFFFF 0, v u32 s32 .gt (some .max) 0xFFFFFFFF 0xFFFFFFFF 0x80000000,
    v s32 u32 .eq (some .max) 0 0 0x7FFFFFFF, v s32 s32 .lt (some .min) 0xFFFFFFFF 0 1,
    v s32 u32 .eq (some .max) 0 1 0]
    = [0, 0xFFFFFFFF, 0x80000000, 1, 0, 0x80000000, 0x7FFFFFFF, 1, 0] := by decide +kernel

-- The section's result where the model stops: `c` unsigned, as `valueOf` has it.
example : [v s32 u32 .eq (some .max) 0 0 0xFFFFFFFF, v s32 s32 .lt (some .min) 0xFFFFFFFF 0 0x80000000]
    = [0xFFFFFFFF, 1] := by decide +kernel

/-! ### Where the model stops

Where the device differs from the section (`Vset.outsideOf`; `Vset.deviceOf`): `.min` or
`.max` with `.atype = .s32` and `c` from `0x80000000` on. The cases of `BOUNDARY` in
`scripts/probes/vset.py`, in its order. -/

example : [stops s32 u32 .eq (some .max) 0x0 0x0 0x7fffffff,
    stops s32 u32 .eq (some .max) 0x0 0x0 0x80000000,
    stops s32 u32 .eq (some .max) 0x0 0x0 0xffffffff,
    stops s32 u32 .eq (some .max) 0x0 0x1 0xffffffff,
    stops s32 u32 .eq (some .max) 0x0 0x1 0x0,
    stops s32 s32 .lt (some .min) 0xffffffff 0x0 0x0,
    stops s32 s32 .lt (some .min) 0xffffffff 0x0 0x1,
    stops s32 s32 .lt (some .min) 0xffffffff 0x0 0x7fffffff,
    stops s32 s32 .lt (some .min) 0xffffffff 0x0 0x80000000,
    stops s32 s32 .lt (some .min) 0xffffffff 0x0 0xfffffff0]
    = [false, true, true, true, false, false, false, false, true, true] := by decide +kernel

example : [stops u32 u32 .lt (some .max) 0x0 0x1 0x7fffffff,
    stops u32 u32 .lt (some .max) 0x0 0x1 0x80000000,
    stops u32 s32 .lt (some .min) 0x0 0x1 0x7fffffff,
    stops u32 s32 .lt (some .min) 0x0 0x1 0x80000000]
    = [false, false, false, false] := by decide +kernel

-- The device's result is the section's there: `c` unsigned with `.atype = .u32`.
example : [v u32 u32 .lt (some .max) 0 1 0x7FFFFFFF, v u32 u32 .lt (some .max) 0 1 0x80000000,
    v u32 s32 .lt (some .min) 0 1 0x7FFFFFFF, v u32 s32 .lt (some .min) 0 1 0x80000000]
    = [0x7FFFFFFF, 0x80000000, 1, 1] := by decide +kernel

example : [stops u32 s32 .gt (some .max) 0xffffffff 0xffffffff 0x80000000,
    stops u32 s32 .gt (some .min) 0xffffffff 0xffffffff 0xffffffff,
    stops u32 u32 .ge (some .min) 0x80000000 0x7fffffff 0xffffffff,
    stops s32 u32 .ne (some .add) 0x0 0x1 0xffffffff,
    stops u32 u32 .ne (some .add) 0x0 0x0 0xffffffff,
    stops u32 s32 .gt none 0xffffffff 0xffffffff 0x0,
    stops s32 u32 .lt none 0xffffffff 0xffffffff 0x0,
    stops u32 u32 .eq none 0xffffffff 0xffffffff 0x0,
    stops s32 u32 .eq none 0xffffffff 0xffffffff 0x0,
    stops s32 s32 .le none 0x80000000 0x7fffffff 0x0,
    stops u32 u32 .le none 0x80000000 0x7fffffff 0x0,
    stops u32 s32 .ge none 0x80000000 0x80000000 0x0,
    stops s32 s32 .ne none 0x80000000 0x80000000 0x0]
    = [false, false, false, false, false, false, false, false, false, false, false, false,
       false] := by decide +kernel

-- What the device gives there (`Vset.deviceOf`), as the probe recorded it.
example : [(PTX.Instructions.Vset.deviceOf s32 u32 .eq (some .max) 0#32 0#32 0xFFFFFFFF#32).toNat,
    (PTX.Instructions.Vset.deviceOf s32 u32 .eq (some .max) 0#32 1#32 0xFFFFFFFF#32).toNat,
    (PTX.Instructions.Vset.deviceOf s32 s32 .lt (some .min) 0xFFFFFFFF#32 0#32 0x80000000#32).toNat,
    (PTX.Instructions.Vset.deviceOf s32 s32 .lt (some .min) 0xFFFFFFFF#32 0#32 0xFFFFFFF0#32).toNat]
    = [1, 0, 0x80000000, 0xFFFFFFF0] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0xffffffff
1  mov.s32 %b, 1
2  vset.u32.s32.gt %c, %a, %b              // 4294967295 > 1: 1
3  vset.s32.s32.gt %d, %a, %b              // -1 > 1: 0
4  vset.u32.u32.ge.add %e, %a, %b, %a      // 1 + 0xffffffff: 0
5  vset.s32.u32.lt.max %b, %a, %b, %c      // MAX(1, 1): 1
6  setp.eq.u32 %q, %b, 0                   // false
7  @%q vset.u32.u32.eq %a, %a, %a          // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg u32 "%c", reg s32 "%d", reg b32 "%e", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0xffffffff], ins "mov" ["s32"] [r "%b", n 1],
   ins "vset" ["u32", "s32", "gt"] [r "%c", r "%a", r "%b"],
   ins "vset" ["s32", "s32", "gt"] [r "%d", r "%a", r "%b"],
   ins "vset" ["u32", "u32", "ge", "add"] [r "%e", r "%a", r "%b", r "%a"],
   ins "vset" ["s32", "u32", "lt", "max"] [r "%b", r "%a", r "%b", r "%c"],
   ins "setp" ["eq", "u32"] [r "%q", r "%b", n 0],
   ins "vset" ["u32", "u32", "eq"] [r "%a", r "%a", r "%a"] (gd "%q")]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 4 (`%a` to `%e`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 5).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, s32, u32, s32, b32].getD k u32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0xffffffff, some 1, some 1, some 0, some 0] := by
  decide +kernel

end PTX.Tests.Instructions.Vset
