module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `szext`

What the decoder of `PTXLean/Instructions/Szext.lean` says, with an example for each probe
on `szext` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them), and what the instruction
computes; when the instruction is there (more in `Tests/Instructions/Gating.lean`); and a
kernel, stepped. What the device gives for the four forms is in
`Tests/Instructions/SzextVectors.lean`, which `scripts/probes/szext-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Szext

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions
open PTX.Instructions.Szext (value)

/-! ### Forms -/

-- szext-clamp-u32
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- szext-wrap-u32
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- szext-clamp-s32
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- szext-wrap-s32
example : verdict (ins "szext" ["wrap", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- szext-constants
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 4294967295)), .atom (.imm (.int 0))])
    = .accepted := by decide +kernel
-- szext-constant-width
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.imm (.int 8))])
    = .accepted := by decide +kernel
-- szext-negative-constant
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.imm (.un .neg (.int 1))), .atom (.imm (.int 8))])
    = .accepted := by decide +kernel
-- szext-negative-width
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- szext-no-mode
example : verdict (ins "szext" ["u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-two-modes
example : verdict (ins "szext" ["clamp", "wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-mode-after-type: STRICTER: the syntax of the spec has the mode before the type
example : verdict (ins "szext" ["u32", "clamp"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-u64
example : verdict (ins "szext" ["clamp", "u64"] [.atom (.ident "%d"), .atom (.ident "%d"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-u16
example : verdict (ins "szext" ["clamp", "u16"] [.atom (.ident "%h"), .atom (.ident "%h"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-b32
example : verdict (ins "szext" ["clamp", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-f32
example : verdict (ins "szext" ["clamp", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-no-type
example : verdict (ins "szext" ["clamp"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-signed-register-unsigned-type
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")])
    = .accepted := by decide +kernel
-- szext-bits-registers
example : verdict (ins "szext" ["clamp", "s32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- szext-width-signed-register
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- szext-width-u64
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- szext-width-u16
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- szext-wide-source
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-wide-destination
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%d"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-float-source
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%f"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-pred-width
example : verdict (ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- szext-component
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%v" (some 1)), .atom (.ident "%v" (some 2))])
    = .accepted := by decide +kernel
-- szext-vector
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%v"), .atom (.ident "%v"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-bucket
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.bucket), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-special-register
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%laneid"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-special-register-width
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- szext-guard
example : verdict (ins "szext" ["wrap", "s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%r")] (gd "%p"))
    = .accepted := by decide +kernel
-- szext-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/szext.py`); the first component keeps its value on the device, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%v" (some 0)), .atom (.ident "%r"), .atom (.ident "%r2")] (gd "%p"))
    = .undefined := by decide +kernel
-- szext-two-operands
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- szext-four-operands
example : verdict (ins "szext" ["wrap", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-sat
example : verdict (ins "szext" ["wrap", "sat", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- szext-example-clamp: the example of the section, `szext.clamp.s32 rd, ra, rb;`
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- szext-modes-reversed: one mode: "Multiple clamp modifiers specified"
example : verdict (ins "szext" ["wrap", "clamp", "s32"] [r "%s", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- szext-mode-twice
example : verdict (ins "szext" ["clamp", "clamp", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- szext-mode-after-type-twice
example : verdict (ins "szext" ["wrap", "u32", "wrap"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- szext-mode-after-type-wrap: STRICTER: the same, with `.wrap` and `.s32`
example : verdict (ins "szext" ["s32", "wrap"] [r "%s", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- szext-nothing: one type, of the two: "Unexpected instruction types specified for 'szext'"
example : verdict (ins "szext" [] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- szext-type-twice
example : verdict (ins "szext" ["wrap", "u32", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- szext-two-types
example : verdict (ins "szext" ["wrap", "u32", "s32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- szext-s64
example : verdict (ins "szext" ["wrap", "s64"] [r "%d", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- szext-s16
example : verdict (ins "szext" ["wrap", "s16"] [r "%sh", r "%sh", r "%r"])
    = .invalid := by decide +kernel
-- szext-pred
example : verdict (ins "szext" ["wrap", "pred"] [r "%p", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- szext-direction
example : verdict (ins "szext" ["l", "clamp", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- szext-unsigned-register-signed-type: `d` and `a` of the instruction type and `b` of `.u32`: a register of `.b32`, `.u32` or `.s32` (5.2.1); "Arguments mismatch for instruction 'szext'" for the rest
example : verdict (ins "szext" ["wrap", "s32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- szext-bits-registers-unsigned
example : verdict (ins "szext" ["wrap", "u32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- szext-float-destination
example : verdict (ins "szext" ["clamp", "s32"] [r "%f", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- szext-float-width
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- szext-half-pair-destination: STRICTER: an `.f16x2` register is not of an integer type of 32 bits (5.2.1)
example : verdict (ins "szext" ["clamp", "u32"] [r "%hx", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- szext-half-pair-source: STRICTER: the same, as `a`
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- szext-half-pair-width
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- szext-narrow-destination
example : verdict (ins "szext" ["clamp", "s32"] [r "%sh", r "%s", r "%r"])
    = .invalid := by decide +kernel
-- szext-narrow-source
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", r "%sh", r "%r"])
    = .invalid := by decide +kernel
-- szext-byte-source
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%b", r "%r"])
    = .invalid := by decide +kernel
-- szext-b16-width
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", r "%r", r "%bh"])
    = .invalid := by decide +kernel
-- szext-b64-width
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", r "%r", r "%bd"])
    = .invalid := by decide +kernel
-- szext-predicate-destination
example : verdict (ins "szext" ["clamp", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- szext-predicate-source
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- szext-b128-source
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%q", r "%r"])
    = .invalid := by decide +kernel
-- szext-negative-constant-unsigned: Constants as `a` and `b`: an integer constant, of which the low 32 bits are read (4.5.1); `b >= 32` compares them as an unsigned number (`scripts/probes/szext.py`)
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", neg 1, n 8])
    = .accepted := by decide +kernel
-- szext-wide-constants
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", n 0x100000080, n 0x100000008])
    = .accepted := by decide +kernel
-- szext-largest-constant
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", n 18446744073709551615, n 4])
    = .accepted := by decide +kernel
-- szext-smallest-constant
example : verdict (ins "szext" ["wrap", "s32"] [r "%s", neg 9223372036854775808, n 1])
    = .accepted := by decide +kernel
-- szext-warp-size
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", .const .warpSize, .const .warpSize])
    = .accepted := by decide +kernel
-- szext-unsigned-shift
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", .const (.int 5 true), .const (.bin .shl (.int 1) (.int 3))])
    = .accepted := by decide +kernel
-- szext-negative-zero-complement
example : verdict (ins "szext" ["wrap", "s32"] [r "%s", neg 0, .const (.un .compl (.int 0))])
    = .accepted := by decide +kernel
-- szext-single-source: a floating-point constant: "Arguments mismatch for instruction 'szext'"
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r"])
    = .invalid := by decide +kernel
-- szext-single-width
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%r", .const (.f32Bits 0x00000005)])
    = .invalid := by decide +kernel
-- szext-double-source
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", .const (.f64Bits 0x3FF0000000000000), n 1])
    = .invalid := by decide +kernel
-- szext-decimal-width
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- szext-constant-destination: "Result register required for instruction 'szext'"
example : verdict (ins "szext" ["clamp", "u32"] [n 0, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- szext-components: components of vector registers, any of them, as `d`, `a` and `b`
example : verdict (ins "szext" ["clamp", "s32"] [sel "%v" 1, sel "%v" 2, sel "%v" 3])
    = .accepted := by decide +kernel
-- szext-component-sources
example : verdict (ins "szext" ["wrap", "u32"] [r "%r", sel "%vb" 1, sel "%w" 0])
    = .accepted := by decide +kernel
-- szext-component-destination
example : verdict (ins "szext" ["wrap", "s32"] [sel "%w" 1, n 1, n 2])
    = .accepted := by decide +kernel
-- szext-float-component
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", sel "%vf" 0, n 3])
    = .invalid := by decide +kernel
-- szext-64-component
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", sel "%vd" 0, n 3])
    = .invalid := by decide +kernel
-- szext-16-component
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", sel "%vh" 1, n 3])
    = .invalid := by decide +kernel
-- szext-same-registers
example : verdict (ins "szext" ["clamp", "s32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- szext-address-operand
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r2"])
    = .invalid := by decide +kernel
-- szext-vector-operand
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- szext-variable
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "g", n 3])
    = .invalid := by decide +kernel
-- szext-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", .atom (.sum "g" (.int 4)), n 3])
    = .invalid := by decide +kernel
-- szext-width-variable-offset: STRICTER: the same as `b`
example : verdict (ins "szext" ["wrap", "s32"] [r "%s", r "%s", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- szext-function: STRICTER: the name of a device function is an operand of `call` and `mov` (9.7.10.3)
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "inc", n 3])
    = .invalid := by decide +kernel
-- szext-kernel
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel
-- szext-kernel-source: STRICTER: the same, the name of the kernel as `a`
example : verdict (ins "szext" ["wrap", "s32"] [r "%s", r "k", r "%r"])
    = .invalid := by decide +kernel
-- szext-not-pred
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", .atom (.not "%p"), n 3])
    = .invalid := by decide +kernel
-- szext-guard-negated: Guards, and writes to a component of a vector register
example : verdict (ins "szext" ["clamp", "u32"] [r "%r", r "%r", r "%r2"] (gd "%p" true))
    = .accepted := by decide +kernel
-- szext-guard-first-component: DEVICE: D1
example : verdict (ins "szext" ["wrap", "s32"] [sel "%v" 0, r "%r", r "%r2"] (gd "%p"))
    = .undefined := by decide +kernel
-- szext-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "szext" ["wrap", "u32"] [sel "%v" 1, r "%d", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
/-! ### What it computes

`value clamp signed a b`: the low `b mod 32` bits of `a`, extended by the top one of them
for a signed type and by zeros otherwise. -/

-- "`szext.wrap.u32 rd, 0xffffffff, 0; // Result is 0.`", and in the other mode and type.
example : [value false false 0xffffffff 0, value true false 0xffffffff 0,
    value false true 0xffffffff 0, value true true 0xffffffff 0] = [0, 0, 0, 0] := by
  decide +kernel
-- Eight bits of `0x1280`: as an unsigned number `0x80`, as a signed one `-128`.
example : [value true false 0x1280 8, value true true 0x1280 8, value false true 0x1280 8,
    value true true 0x127f 8] = [0x80, 0xffffff80, 0xffffff80, 0x7f] := by decide +kernel
-- One bit, and thirty-one.
example : [value true true 1 1, value true false 1 1, value true true 0xc0000000 31,
    value true false 0xc0000000 31] = [0xffffffff, 1, 0xc0000000, 0x40000000] := by
  decide +kernel
-- Thirty-two bits or more. With `.clamp` "the result is the same as the source operand
-- `a`"; with `.wrap` it "is computed using the wrapped value of N": 32 is 0 bits, 33 is one
-- bit, 40 is eight.
example : [value true true 0x1280 32, value true false 0x1280 40, value true true 0x1280 0xffffffff]
    = [0x1280, 0x1280, 0x1280] := by decide +kernel
example : [value false true 0x1280 32, value false true 0x1281 33, value false true 0x1280 40,
    value false false 0x1280 40, value false true 0xffffffff 0xffffffff]
    = [0, 0xffffffff, 0xffffff80, 0x80, 0xffffffff] := by decide +kernel

-- "Operand b is an unsigned 32-bit value": the bits of a negative `.s32` are 32 or higher.
-- `0xffffffe8` (-24 as a signed number) is too large with `.clamp`, and is 8 bits with `.wrap`.
example : [value true true 0x1280 0xffffffe8, value true false 0x1280 0x80000008,
    value false true 0x1280 0xffffffe8, value false false 0x1280 0x80000008]
    = [0x1280, 0x1280, 0xffffff80, 0x80] := by decide +kernel
-- The sign bit at each end: one bit of `a` set at the top of the N bits, and the bit above
-- them set and the top one clear.
example : [value true true 0x8 4, value true true 0x17 4, value false true 0x40000000 31,
    value false true 0x80000000 31, value true false 0x8 4]
    = [0xfffffff8, 0x7, 0xc0000000, 0, 0x8] := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 7.6", "`szext` requires `sm_70` or higher": every form names
the feature `szext`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Szext.features ⟨true, u32, .bucket, .bucket, .bucket⟩,
    Szext.features ⟨false, s32, .bucket, .bucket, .bucket⟩)
    = ([⟨".u32"⟩, ⟨"szext"⟩], [⟨".s32"⟩, ⟨"szext"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75`: the `ptxas` at hand takes no such target.
example : ([(⟨7, 5⟩, ⟨75, .base⟩), (⟨7, 6⟩, ⟨61, .base⟩), (⟨7, 6⟩, ⟨70, .base⟩),
      (⟨7, 6⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map
      (there PTX.Instructions.Szext.feature))
    = [false, false, true, true, true, true] := by decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 0x1280
1  mov.s32 %b, -1                    // 0xffffffff
2  szext.wrap.u32 %c, 0xffffffff, 0  // the example: 0
3  szext.clamp.s32 %d, %a, 8         // 0x80, sign-extended: 0xffffff80
4  szext.clamp.u32 %e, %a, %b        // b >= 32 as an unsigned number: a, 0x1280
5  szext.wrap.s32 %f, %a, %b         // b & 0x1f = 31, bit 30 of a is 0: 0x1280
6  szext.wrap.s32 %g, 0x1281, 33     // one bit, set: 0xffffffff
7  setp.eq.u32 %q, %c, 0             // true
8  @!%q szext.clamp.u32 %c, 5, 3     // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg u32 "%c", reg s32 "%d", reg u32 "%e", reg s32 "%f",
   reg s32 "%g", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 0x1280], ins "mov" ["s32"] [r "%b", neg 1],
   ins "szext" ["wrap", "u32"] [r "%c", n 0xffffffff, n 0],
   ins "szext" ["clamp", "s32"] [r "%d", r "%a", n 8],
   ins "szext" ["clamp", "u32"] [r "%e", r "%a", r "%b"],
   ins "szext" ["wrap", "s32"] [r "%f", r "%a", r "%b"],
   ins "szext" ["wrap", "s32"] [r "%g", n 0x1281, n 33],
   ins "setp" ["eq", "u32"] [r "%q", r "%c", n 0],
   ins "szext" ["clamp", "u32"] [r "%c", n 5, n 3] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 6 (`%a` to `%g`) after the body, run by one thread; nothing if the
module is not valid or a step stops. -/
def results : Option (List (Option Nat)) :=
  ((PTX.Instructions.checkModule kernelModule).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }
      { shared := [[]], frames := [[[]]] }).map (m, ·)).bind fun (m, M) =>
    (Run.exec PTX.Instructions.semantics m (List.replicate body.length ⟨0, 0⟩)
      ⟨M, []⟩).toOption.map fun s =>
      (List.range 7).map fun k =>
        (s.machine.thread? ⟨0, 0⟩).bind fun th =>
          (th.readReg ⟨k, ⟨[u32, s32, u32, s32, u32, s32, s32].getD k u32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 0x1280, some 0xffffffff, some 0, some 0xffffff80, some 0x1280,
    some 0x1280, some 0xffffffff] := by
  decide +kernel

end PTX.Tests.Instructions.Szext
