module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `bmsk` (9.7.1.23)

What the decoder of `PTXLean/Instructions/Bmsk.lean` says, with one example for each probe on
`bmsk` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute, at the
cases the text of the section names; when the instruction is there; and a kernel, stepped.

What the device gives for both modes, at every pair of operands from 0 to 40, at the edges of
32-bit values and more, is in `Tests/Instructions/BmskVectors.lean`, which
`scripts/probes/bmsk-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Bmsk

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The mode and the type: `.mode = { .clamp, .wrap }`, then `.b32` -/

-- bmsk-clamp
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bmsk-wrap
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- bmsk-example-clamp: the examples of the section, `bmsk.clamp.b32 rd, ra, rb;` and `bmsk.wrap.b32 rd, 1, 2;`
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%br", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- bmsk-example-wrap
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", n 1, n 2])
    = .accepted := by decide +kernel
-- bmsk-no-mode: a mode is required: "Clamp modifier required for instruction 'bmsk'"
example : verdict (ins "bmsk" ["b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-two-modes: one mode: "Multiple clamp modifiers specified"
example : verdict (ins "bmsk" ["clamp", "wrap", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-modes-reversed
example : verdict (ins "bmsk" ["wrap", "clamp", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-mode-twice
example : verdict (ins "bmsk" ["clamp", "clamp", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-mode-after-type-twice
example : verdict (ins "bmsk" ["wrap", "b32", "wrap"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-type-first: STRICTER: the syntax has the mode before the type
example : verdict (ins "bmsk" ["b32", "clamp"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-type-first-wrap: STRICTER: the same
example : verdict (ins "bmsk" ["b32", "wrap"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-no-type: the type is required: "Unexpected instruction types specified for 'bmsk'"
example : verdict (ins "bmsk" ["clamp"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-nothing
example : verdict (ins "bmsk" [] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-u32: not the type of the syntax
example : verdict (ins "bmsk" ["clamp", "u32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-s32
example : verdict (ins "bmsk" ["wrap", "s32"] [r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- bmsk-b64
example : verdict (ins "bmsk" ["clamp", "b64"] [r "%bd", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-b16
example : verdict (ins "bmsk" ["clamp", "b16"] [r "%bh", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-f32
example : verdict (ins "bmsk" ["clamp", "f32"] [r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-pred
example : verdict (ins "bmsk" ["clamp", "pred"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-type-twice
example : verdict (ins "bmsk" ["wrap", "b32", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-sat
example : verdict (ins "bmsk" ["sat", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-clamp-sat
example : verdict (ins "bmsk" ["clamp", "sat", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-direction
example : verdict (ins "bmsk" ["l", "clamp", "b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### `d`, `a` and `b`: a register of `.b32`, `.u32` or `.s32`; `ptxas` refuses a floating-point register, which a `.b32` operand would take by 5.2.1: "Arguments mismatch for instruction 'bmsk'" -/

-- bmsk-unsigned-registers
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- bmsk-signed-registers
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- bmsk-bit-registers
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- bmsk-mixed-registers
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%s", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- bmsk-float-destination
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%f", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-float-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%f", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-float-width
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- bmsk-half-pair-destination
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%hx", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-half-pair-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%hx", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-half-pair-width
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%hx"])
    = .invalid := by decide +kernel
-- bmsk-wide-destination
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-wide-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-wide-width
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", r "%r", r "%bd"])
    = .invalid := by decide +kernel
-- bmsk-narrow-destination
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%sh", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-narrow-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-narrow-width
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", r "%r", r "%bh"])
    = .invalid := by decide +kernel
-- bmsk-byte-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%b", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-predicate-destination
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-predicate-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%p", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-predicate-width
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%p"])
    = .invalid := by decide +kernel
-- bmsk-b128-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%q", r "%r"])
    = .invalid := by decide +kernel

/-! ### Constants as `a` and `b`: an integer constant, of which the low 32 bits are read (4.5.1); `a >= 32` and `b >= 32` compare them as an unsigned number (`scripts/probes/bmsk.py`) -/

-- bmsk-constant-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", n 5, r "%r"])
    = .accepted := by decide +kernel
-- bmsk-constant-width
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", n 33])
    = .accepted := by decide +kernel
-- bmsk-negative-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", neg 1, r "%r"])
    = .accepted := by decide +kernel
-- bmsk-negative-width
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", r "%r", neg 33])
    = .accepted := by decide +kernel
-- bmsk-wide-constants
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", n 4294967301, n 0x100000020])
    = .accepted := by decide +kernel
-- bmsk-largest-constant
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", n 18446744073709551615, n 1])
    = .accepted := by decide +kernel
-- bmsk-smallest-constant
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", neg 9223372036854775808, n 1])
    = .accepted := by decide +kernel
-- bmsk-warp-size
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .const .warpSize, .const .warpSize])
    = .accepted := by decide +kernel
-- bmsk-unsigned-shift
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .const (.int 5 true), .const (.bin .shl (.int 1) (.int 3))])
    = .accepted := by decide +kernel
-- bmsk-negative-zero-complement
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", neg 0, .const (.un .compl (.int 0))])
    = .accepted := by decide +kernel
-- bmsk-single-position: a floating-point constant: "Arguments mismatch for instruction 'bmsk'"
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r"])
    = .invalid := by decide +kernel
-- bmsk-single-width
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", .const (.f32Bits 0x00000005)])
    = .invalid := by decide +kernel
-- bmsk-double-position
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .const (.f64Bits 0x3FF0000000000000), n 1])
    = .invalid := by decide +kernel
-- bmsk-decimal-position
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", dec 1.5, n 3])
    = .invalid := by decide +kernel
-- bmsk-constant-destination
example : verdict (ins "bmsk" ["clamp", "b32"] [n 0, r "%r", r "%r"])
    = .invalid := by decide +kernel

/-! ### Other operands -/

-- bmsk-components: components of vector registers, any of them, as `d`, `a` and `b`
example : verdict (ins "bmsk" ["clamp", "b32"] [sel "%v" 1, sel "%v" 2, sel "%v" 3])
    = .accepted := by decide +kernel
-- bmsk-component-sources
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", sel "%vb" 1, sel "%w" 0])
    = .accepted := by decide +kernel
-- bmsk-component-destination
example : verdict (ins "bmsk" ["wrap", "b32"] [sel "%w" 1, n 1, n 2])
    = .accepted := by decide +kernel
-- bmsk-float-component
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", sel "%vf" 0, n 3])
    = .invalid := by decide +kernel
-- bmsk-64-component
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", sel "%vd" 0, n 3])
    = .invalid := by decide +kernel
-- bmsk-16-component
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", sel "%vh" 1, n 3])
    = .invalid := by decide +kernel
-- bmsk-same-registers
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- bmsk-bucket: "Result discard mode is not allowed for instruction 'bmsk'"
example : verdict (ins "bmsk" ["clamp", "b32"] [.atom .bucket, r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-vector-register
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%w", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- bmsk-two-operands
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-four-operands
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- bmsk-address-operand
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r"])
    = .invalid := by decide +kernel
-- bmsk-vector-operand
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .braces [.ident "%r", .ident "%r2"], r "%r"])
    = .invalid := by decide +kernel
-- bmsk-variable
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "g", n 3])
    = .invalid := by decide +kernel
-- bmsk-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .atom (.sum "g" (.int 4)), n 3])
    = .invalid := by decide +kernel
-- bmsk-width-variable-offset: STRICTER: the same as `b`
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", n 3, .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- bmsk-function
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "inc", n 3])
    = .invalid := by decide +kernel
-- bmsk-kernel
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "k"])
    = .invalid := by decide +kernel
-- bmsk-special-register: "Special register argument not allowed for instruction 'bmsk'"
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%laneid", r "%r"])
    = .invalid := by decide +kernel
-- bmsk-not-pred
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", .atom (.not "%p"), n 3])
    = .invalid := by decide +kernel

/-! ### Guards, and writes to a component of a vector register -/

-- bmsk-guard
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", r "%r", r "%r2"] (gd "%p"))
    = .accepted := by decide +kernel
-- bmsk-guard-negated
example : verdict (ins "bmsk" ["wrap", "b32"] [r "%r", n 1, n 2] (gd "%p" true))
    = .accepted := by decide +kernel
-- bmsk-guard-component-source
example : verdict (ins "bmsk" ["clamp", "b32"] [r "%r", sel "%v" 0, sel "%v" 1] (gd "%p"))
    = .accepted := by decide +kernel
-- bmsk-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/bmsk.py`).
example : verdict (ins "bmsk" ["clamp", "b32"] [sel "%v" 1, r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- bmsk-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "bmsk" ["wrap", "b32"] [sel "%w" 0, r "%r", r "%r"] (gd "%p" true))
    = .undefined := by decide +kernel
-- bmsk-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "bmsk" ["clamp", "b32"] [sel "%v" 1, r "%f", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- bmsk-guard-no-mode
example : verdict (ins "bmsk" ["b32"] [sel "%v" 1, r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

The semantics block (`Bmsk.block`, line by line), with `a` and `b` read as the 32 bits of
the operand, and `a >= 32` and `b >= 32` comparing them as an unsigned number. -/

open PTX.Instructions.Bmsk in
/-- The mask of `bmsk.mode.b32` for `a` and `b`. -/
def mask (m : Mode) (a b : BitVec 32) : BitVec 32 := block m a b

-- The example of the section: `bmsk.wrap.b32 rd, 1, 2; // Creates a bitmask of 0x00000006.`
example : mask .wrap 1 2 = 0x00000006 := by decide +kernel

-- A mask within the word: `b` bits from bit `a`, in either mode.
example : (mask .clamp 0 1, mask .clamp 4 8, mask .wrap 4 8, mask .clamp 0 31, mask .wrap 0 31,
    mask .clamp 31 1, mask .wrap 31 1)
    = (0x1, 0xff0, 0xff0, 0x7fffffff, 0x7fffffff, 0x80000000, 0x80000000) := by decide +kernel

-- "The resulting bitmask is 0 [...] When the value of a is 32 or higher and .mode is .clamp",
-- also for `a` whose bits are those of a negative `.s32` (unsigned, 32 or higher); with
-- `.wrap` `a` is `a & 0x1f`.
example : (mask .clamp 32 5, mask .clamp 33 2, mask .clamp 0x80000000 8, mask .clamp 0xffffffff 3,
    mask .wrap 32 5, mask .wrap 33 2, mask .wrap 0xffffffff 1)
    = (0, 0, 0, 0, 0x1f, 0x6, 0x80000000) := by decide +kernel

-- "When either the specified value of b or the wrapped value of b (when .mode is specified as
-- .wrap) is 0": `b` = 0 in either mode, and with `.wrap` a `b` whose low five bits are 0; also
-- with `a` of 32 or more.
example : (mask .clamp 5 0, mask .wrap 5 0, mask .clamp 40 0, mask .wrap 40 0, mask .wrap 5 32,
    mask .wrap 5 64, mask .wrap 5 0xffffffe0)
    = (0, 0, 0, 0, 0, 0, 0) := by decide +kernel

-- With `.clamp` a `b` of 32 or more is the width 32 (bit-width-overflow): the mask runs from `a`
-- to bit 31, also where the low five bits of `b` are 0 (`b` = 32, 64) or where `b` is the bits
-- of a negative `.s32` (`0xffffffe1`, which read as a signed number would be the width 1).
example : (mask .clamp 4 32, mask .clamp 4 64, mask .clamp 4 33, mask .clamp 0 32,
    mask .clamp 0 0xffffffe1, mask .clamp 8 0xffffffff)
    = (0xfffffff0, 0xfffffff0, 0xfffffff0, 0xffffffff, 0xffffffff, 0xffffff00) := by decide +kernel

-- With `.wrap` `b` is `b & 0x1f`: "limited [...] to range 0..31 in .wrap mode".
example : (mask .wrap 4 33, mask .wrap 0 0xffffffff, mask .wrap 0 0xffffffe1)
    = (0x10, 0x7fffffff, 0x1) := by decide +kernel

-- Where `a1 + b1` is 32 or more (sum-overflow) the mask is cut at bit 31, in either mode.
example : (mask .clamp 28 8, mask .wrap 28 8, mask .clamp 31 31, mask .wrap 31 31, mask .clamp 1 31,
    mask .wrap 1 31)
    = (0xf0000000, 0xf0000000, 0x80000000, 0x80000000, 0xfffffffe, 0xfffffffe) := by decide +kernel

-- The closed form gives the same (`Bmsk.block_eq_closed`).
open PTX.Instructions in
example : (Bmsk.closed .wrap 1 2, Bmsk.closed .clamp 28 8, Bmsk.closed .clamp 40 3,
    Bmsk.closed .clamp 4 0xffffffe1, Bmsk.closed .wrap 4 33, Bmsk.closed .wrap 5 64)
    = (0x6, 0xf0000000, 0, 0xfffffff0, 0x10, 0) := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 7.6", "`bmsk` requires `sm_70` or higher": every form names the
feature `bmsk`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Bmsk.features ⟨.clamp, .bucket, .bucket, .bucket⟩,
    Bmsk.features ⟨.wrap, .bucket, .bucket, .bucket⟩)
    = ([⟨".b32"⟩, ⟨"bmsk"⟩], [⟨".b32"⟩, ⟨"bmsk"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75`: the `ptxas` at hand takes no such target.
example : ([(⟨7, 5⟩, ⟨75, .base⟩), (⟨7, 6⟩, ⟨61, .base⟩), (⟨7, 6⟩, ⟨70, .base⟩),
      (⟨7, 6⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map
      (there PTX.Instructions.Bmsk.feature))
    = [false, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `bmsk` of this mode and these operands is valid for the version and the
target. -/
def validOn (version : Version) (arch : Arch) (m : String) (ops : List Operand) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg u32 "%z", ins "bmsk" [m, "b32"] ops, ret]] version
      with target := { arch } }).toOption.isSome

example : ([("clamp", [r "%x", r "%x", r "%z"]), ("wrap", [r "%z", n 1, n 2])].all
      fun (m, ops) =>
      !validOn ⟨7, 5⟩ ⟨75, .base⟩ m ops && validOn ⟨7, 6⟩ ⟨75, .base⟩ m ops &&
      validOn ⟨8, 3⟩ ⟨90, .a⟩ m ops && validOn ⟨9, 2⟩ ⟨120, .base⟩ m ops &&
      validOn ⟨9, 5⟩ ⟨121, .a⟩ m ops) = true := by
  decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.u32 %a, 33
1  mov.s32 %b, -1                    // 0xffffffff
2  bmsk.wrap.b32 %c, 1, 2            // the example: 0x00000006
3  bmsk.clamp.b32 %d, %a, 5          // a >= 32: 0
4  bmsk.wrap.b32 %e, %a, 5           // a & 0x1f = 1: 0x0000003e
5  bmsk.clamp.b32 %f, 28, %b         // b >= 32 as an unsigned number: 0xf0000000
6  bmsk.wrap.b32 %g, 4, %b           // b & 0x1f = 31, cut at bit 31: 0xfffffff0
7  setp.eq.b32 %q, %c, 6             // true
8  @!%q bmsk.clamp.b32 %c, 0, 32     // not executed
```
-/

def regs : List Stmt :=
  [reg u32 "%a", reg s32 "%b", reg b32 "%c", reg b32 "%d", reg u32 "%e", reg s32 "%f",
   reg b32 "%g", reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["u32"] [r "%a", n 33], ins "mov" ["s32"] [r "%b", neg 1],
   ins "bmsk" ["wrap", "b32"] [r "%c", n 1, n 2],
   ins "bmsk" ["clamp", "b32"] [r "%d", r "%a", n 5],
   ins "bmsk" ["wrap", "b32"] [r "%e", r "%a", n 5],
   ins "bmsk" ["clamp", "b32"] [r "%f", n 28, r "%b"],
   ins "bmsk" ["wrap", "b32"] [r "%g", n 4, r "%b"],
   ins "setp" ["eq", "b32"] [r "%q", r "%c", n 6],
   ins "bmsk" ["clamp", "b32"] [r "%c", n 0, n 32] (gd "%q" true)]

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
          (th.readReg ⟨k, ⟨[u32, s32, b32, b32, u32, s32, b32].getD k b32, 1⟩⟩).map
            BitVec.toNat

example : results = some [some 33, some 0xffffffff, some 0x6, some 0, some 0x3e,
    some 0xf0000000, some 0xfffffff0] := by
  decide +kernel

end PTX.Tests.Instructions.Bmsk
