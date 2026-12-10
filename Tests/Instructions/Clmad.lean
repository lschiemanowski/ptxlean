module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `clmad` (9.7.1.5)

What the decoder of `PTXLean/Instructions/Clmad.lean` says, with one example for each case
on `clmad` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; from which
version and on which targets they are there; and a kernel, stepped.

All of it is from the spec only. `clmad` is from PTX 9.3, and the `ptxas` of CUDA 13.2,
which takes `.version 9.2` at most, refuses every case ("Not a name of any known
instruction: 'clmad.lo'"): the cases record that, and those the decoder accepts are marked
`NEWER`. The results below are checked against the block of the section read in Python
(`t ^= b << i` on integers without a bound) by `scripts/probes/clmad-reference.py`, a
reference computation that reads them from this file; nothing was run on the device.
-/

namespace PTX.Tests.Instructions.Clmad

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Modes and types

`clmad.mode.u64`, `.mode = { .hi, .lo }`: a mode and then `.u64`, once each. -/

-- clmad-lo: NEWER; the first example of the section, `clmad.lo.u64 Rd, Ra, Rb, Rc;`
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- clmad-hi: NEWER; the second example of the section
example : verdict (ins "clmad" ["hi", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- clmad-no-mode
example : verdict (ins "clmad" ["u64"] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-no-type
example : verdict (ins "clmad" ["lo"] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-nothing
example : verdict (ins "clmad" [] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-type-first
example : verdict (ins "clmad" ["u64", "lo"] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-wide
example : verdict (ins "clmad" ["wide", "u64"] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-two-modes
example : verdict (ins "clmad" ["hi", "lo", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-mode-twice
example : verdict (ins "clmad" ["lo", "lo", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-type-twice
example : verdict (ins "clmad" ["lo", "u64", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-b64
example : verdict (ins "clmad" ["lo", "b64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- clmad-s64
example : verdict (ins "clmad" ["lo", "s64"] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-u32
example : verdict (ins "clmad" ["lo", "u32"] [r "%r", r "%r", r "%r", r "%r"]) = .invalid := by
  decide +kernel
-- clmad-u128
example : verdict (ins "clmad" ["lo", "b128"] [r "%q", r "%q", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- clmad-sat
example : verdict (ins "clmad" ["lo", "sat", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-cc
example : verdict (ins "clmad" ["lo", "cc", "u64"] [r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-rn
example : verdict (ins "clmad" ["rn", "u64"] [r "%d", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel

/-! ### Operands

Every operand is an unsigned 64-bit value: a register of a 64-bit integer or bit-size type
(5.2.1), a component of a vector register of such a type, or, as a source, an integer
constant (`IntArith.operands`, the rule of the group). -/

-- clmad-b64-registers: NEWER
example : verdict (ins "clmad" ["lo", "u64"] [r "%bd", r "%bd", r "%d", r "%bd"])
    = .accepted := by decide +kernel
-- clmad-constants: NEWER; a constant as each source, its low 64 bits
example : verdict (ins "clmad" ["hi", "u64"] [r "%d", n 5, neg 1, n 0xffffffffffffffff])
    = .accepted := by decide +kernel
-- clmad-components: NEWER
example : verdict (ins "clmad" ["lo", "u64"] [sel "%vd" 0, sel "%vd" 1, r "%d", sel "%vd" 0])
    = .accepted := by decide +kernel
-- clmad-u32-source
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%r", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-u32-addend
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%r"]) = .invalid := by
  decide +kernel
-- clmad-u32-destination
example : verdict (ins "clmad" ["hi", "u64"] [r "%r", r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-double-source
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%fd", r "%d"])
    = .invalid := by decide +kernel
-- clmad-double-destination
example : verdict (ins "clmad" ["lo", "u64"] [r "%fd", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-b128-source
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%q", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-predicate
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%p"]) = .invalid := by
  decide +kernel
-- clmad-not-predicate
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- clmad-double-constant
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", dec 1.5])
    = .invalid := by decide +kernel
-- clmad-constant-destination
example : verdict (ins "clmad" ["lo", "u64"] [n 1, r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-bucket
example : verdict (ins "clmad" ["lo", "u64"] [.atom .bucket, r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel
-- clmad-special-register
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%laneid"])
    = .invalid := by decide +kernel
-- clmad-address-operand
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- clmad-vector-operand
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", .braces [.ident "%d", .ident "%bd"]])
    = .invalid := by decide +kernel
-- clmad-vector-register
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%vd", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-three-operands
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- clmad-five-operands
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d", r "%d"])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- clmad-guard: NEWER
example : verdict (ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d"] (gd "%p"))
    = .accepted := by decide +kernel
-- clmad-guard-negated: NEWER
example : verdict (ins "clmad" ["hi", "u64"] [r "%d", r "%d", r "%d", r "%d"] (gd "%p" true))
    = .accepted := by decide +kernel
-- clmad-guard-component-source: NEWER
example : verdict (ins "clmad" ["hi", "u64"] [r "%d", sel "%vd" 1, r "%d", r "%d"] (gd "%p"))
    = .accepted := by decide +kernel
-- clmad-guard-component: NEWER; under a guard a component is not defined (D1)
example : verdict (ins "clmad" ["lo", "u64"] [sel "%vd" 1, r "%d", r "%d", r "%d"] (gd "%p"))
    = .undefined := by decide +kernel
-- clmad-guard-first-component: NEWER; D1, the first component with the others
example : verdict (ins "clmad" ["hi", "u64"] [sel "%vd" 0, r "%d", r "%d", r "%d"] (gd "%p" true))
    = .undefined := by decide +kernel
-- clmad-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "clmad" ["lo", "u64"] [sel "%vd" 1, r "%r", r "%d", r "%d"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

`result hi a b c`; `scripts/probes/clmad-reference.py` computes each pair, and the results of
the stepped kernel below, by the block of the section in Python. -/

open PTX.Instructions.Clmad in
/-- `.lo` and `.hi` of the same operands. -/
def both (a b c : BitVec 64) : BitVec 64 × BitVec 64 := (result false a b c, result true a b c)

-- `x^63 · x^63 = x^126`: the high half has bit 62, the low half nothing
example : both 0x8000000000000000 0x8000000000000000 0 = (0, 0x4000000000000000) := by
  decide +kernel
-- all ones times all ones: bit `k` of the product is the parity of the number of pairs
-- `i + j = k`, which is odd for even `k` below 127
example : both 0xffffffffffffffff 0xffffffffffffffff 0
    = (0x5555555555555555, 0x5555555555555555) := by decide +kernel
-- `(x + 1)^2 = x^2 + 1` and `(x^2 + x + 1)^2 = x^4 + x^2 + 1`: no carries
example : (both 3 3 0, both 7 7 0) = ((5, 0), (0x15, 0)) := by decide +kernel
-- 1 is the unit: `b ^ c` and `c`
example : both 1 0xfedcba9876543210 0xffffffffffffffff
    = (0x0123456789abcdef, 0xffffffffffffffff) := by decide +kernel
-- `x` shifts one bit into the high half
example : both 2 0xffffffffffffffff 0 = (0xfffffffffffffffe, 1) := by decide +kernel
-- the addend is an exclusive-or, into both halves
example : both 0x8000000000000001 0xffffffffffffffff 0x1234
    = (0x7fffffffffffedcb, 0x7fffffffffffedcb) := by decide +kernel
example : both 0x0123456789abcdef 0xfedcba9876543210 0xdeadbeefcafef00d
    = (0x9e0dc677e236e0fd, 0xde4d8637a276a0bd) := by decide +kernel
-- the product is the same either way round
example : (both 0xdeadbeefcafef00d 0x0123456789abcdef 0,
    both 0x0123456789abcdef 0xdeadbeefcafef00d 0)
    = ((0xd9fa158ef8ffc52b, 0x00c42fde8b6b55d1), (0xd9fa158ef8ffc52b, 0x00c42fde8b6b55d1)) := by
  decide +kernel
-- a zero source gives `c`
example : (both 0 0xffffffffffffffff 0xabcd, both 0xffffffffffffffff 0 0xabcd)
    = ((0xabcd, 0xabcd), (0xabcd, 0xabcd)) := by decide +kernel

/-! ### What a form needs

"Introduced in PTX ISA version 9.3", "requires `sm_80` or higher" (`Clmad.feature`), checked
here with the feature table of the instruction set. (`ptxas` of CUDA 13.2 has no version
above 9.2, so there is no probe.) -/

def clmadOn (v : Nat) (sm : Nat) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg u64 "%d", ins "clmad" ["lo", "u64"] [r "%d", r "%d", r "%d", r "%d"], ret]]
      ⟨9, v⟩ sm)).toOption.isSome

example : (clmadOn 2 120, clmadOn 3 75, clmadOn 3 80, clmadOn 3 120, clmadOn 5 90, clmadOn 4 52)
    = (false, false, true, true, true, false) := by decide +kernel

-- clmad-version-9-3: NEWER; a module of PTX 9.3 for `sm_80`, which this ptxas refuses
-- ("Unsupported .version 9.3; current version is '9.2'")
example : clmadOn 3 80 = true := by decide +kernel

/-! ### A kernel, stepped

```
0  mov.u64 %a, 0x0123456789abcdef
1  mov.u64 %b, 0xfedcba9876543210
2  mov.u64 %e, 0
3  clmad.lo.u64 %c, %a, %b, 0xdeadbeefcafef00d   // 0x9e0dc677e236e0fd
4  clmad.hi.u64 %d, %a, %b, 0xdeadbeefcafef00d   // 0xde4d8637a276a0bd
5  clmad.hi.u64 %e, -1, %a, %e                   // the high half of (x^0 + ... + x^63) · a
6  clmad.lo.u64 %f, %b, 1, %a                    // b ^ a: 0xffffffffffffffff
7  setp.eq.u64 %q, %a, 0                         // false
8  @%q clmad.lo.u64 %c, %a, %a, %a               // not executed
```

The module is of PTX 9.3, for `sm_80`. -/

def regs : List Stmt :=
  [reg u64 "%a", reg u64 "%b", reg u64 "%c", reg b64 "%d", reg u64 "%e", reg s64 "%f",
   reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u64"] [r "%a", n 0x0123456789abcdef],
   ins "mov" ["u64"] [r "%b", n 0xfedcba9876543210],
   ins "mov" ["u64"] [r "%e", n 0],
   ins "clmad" ["lo", "u64"] [r "%c", r "%a", r "%b", n 0xdeadbeefcafef00d],
   ins "clmad" ["hi", "u64"] [r "%d", r "%a", r "%b", n 0xdeadbeefcafef00d],
   ins "clmad" ["hi", "u64"] [r "%e", neg 1, r "%a", r "%e"],
   ins "clmad" ["lo", "u64"] [r "%f", r "%b", n 1, r "%a"],
   ins "setp" ["eq", "u64"] [r "%q", r "%a", n 0],
   ins "clmad" ["lo", "u64"] [r "%c", r "%a", r "%a", r "%a"] (gd "%q")]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])] ⟨9, 3⟩ 80

/-- The registers 0 to 5 (`%a` to `%f`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 6).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u64, u64, u64, b64, u64, s64].getD k u64, 1⟩⟩).map
            BitVec.toNat

-- `%e`: the product of `x^0 + ... + x^63` and `a`, high half, which is the exclusive-or of
-- `a >> k` for k = 1 to 63 (`clmad-reference.py` gives the same)
example : results = some [some 0x0123456789abcdef, some 0xfedcba9876543210,
    some 0x9e0dc677e236e0fd, some 0xde4d8637a276a0bd, some 0x00e13cdd789944a5,
    some 0xffffffffffffffff] := by
  decide +kernel

end PTX.Tests.Instructions.Clmad
