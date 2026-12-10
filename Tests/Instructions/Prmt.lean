module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `prmt` (9.7.10.7)

What the decoder of `PTXLean/Instructions/Prmt.lean` says, with one example for each probe on
`prmt` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); what the forms compute; the
tables against the semantics block; when the instruction is there; and a kernel, stepped.

What the device gives, for every value of `c[15:0]` on one pair of sources and more, is in
`Tests/Instructions/PrmtVectors.lean`, which `scripts/probes/prmt-vectors.py` writes.
-/

namespace PTX.Tests.Instructions.Prmt

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### The type and the mode: `prmt.b32{.mode}`, the type first -/

-- prmt-generic
example : verdict (ins "prmt" ["b32"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- prmt-example: the examples of the section, `prmt.b32 r1, r2, r3, r4;` and `prmt.b32.f4e r1, r2, r3, r4;`
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- prmt-example-f4e
example : verdict (ins "prmt" ["b32", "f4e"] [r "%r", r "%r", r "%r2", r "%r"])
    = .accepted := by decide +kernel
-- prmt-b4e
example : verdict (ins "prmt" ["b32", "b4e"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- prmt-rc8
example : verdict (ins "prmt" ["b32", "rc8"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- prmt-ecl
example : verdict (ins "prmt" ["b32", "ecl"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- prmt-ecr
example : verdict (ins "prmt" ["b32", "ecr"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- prmt-rc16
example : verdict (ins "prmt" ["b32", "rc16"] [r "%br", r "%br", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- prmt-f4e-first: STRICTER: the syntax is `prmt.b32{.mode}`, the type first, and no example of the section has the mode first
example : verdict (ins "prmt" ["f4e", "b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-rc16-first: STRICTER: the same
example : verdict (ins "prmt" ["rc16", "b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-two-modes: "Multiple permute modifiers specified"
example : verdict (ins "prmt" ["b32", "f4e", "b4e"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-mode-twice
example : verdict (ins "prmt" ["b32", "f4e", "f4e"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-mode-around-type
example : verdict (ins "prmt" ["f4e", "b32", "b4e"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-unknown-mode: "Unknown modifier '.rc4'"
example : verdict (ins "prmt" ["b32", "rc4"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-mode-capitals
example : verdict (ins "prmt" ["b32", "F4E"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-u32: not the type of the syntax: "Unexpected instruction types specified for 'prmt'"
example : verdict (ins "prmt" ["u32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-s32
example : verdict (ins "prmt" ["s32"] [r "%s", r "%s", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- prmt-b64
example : verdict (ins "prmt" ["b64"] [r "%bd", r "%bd", r "%bd", r "%bd"])
    = .invalid := by decide +kernel
-- prmt-b16
example : verdict (ins "prmt" ["b16"] [r "%bh", r "%bh", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- prmt-f32
example : verdict (ins "prmt" ["f32"] [r "%f", r "%f", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- prmt-no-type
example : verdict (ins "prmt" [] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-mode-no-type
example : verdict (ins "prmt" ["f4e"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-type-twice
example : verdict (ins "prmt" ["b32", "b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-u32-mode
example : verdict (ins "prmt" ["u32", "f4e"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-sat
example : verdict (ins "prmt" ["sat", "b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-ftz
example : verdict (ins "prmt" ["b32", "ftz"] [r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-vector-modifier
example : verdict (ins "prmt" ["v2", "b32"] [r "%vb", r "%vb", r "%vb", r "%vb"])
    = .invalid := by decide +kernel
/-! ### `d`, `a`, `b` and `c`: a register of 32 bits (5.2.1), a component, a constant -/

-- prmt-unsigned-registers: a register of any fundamental type of 32 bits (5.2.1)
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- prmt-signed-registers
example : verdict (ins "prmt" ["b32"] [r "%s", r "%s", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- prmt-float-registers
example : verdict (ins "prmt" ["b32"] [r "%f", r "%f", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- prmt-half-pair-registers
example : verdict (ins "prmt" ["b32"] [r "%hx", r "%hx", r "%hx", r "%hx"])
    = .accepted := by decide +kernel
-- prmt-mixed-registers
example : verdict (ins "prmt" ["b32", "ecr"] [r "%s", r "%f", r "%hx", r "%r"])
    = .accepted := by decide +kernel
-- prmt-components
example : verdict (ins "prmt" ["b32"] [sel "%v" 1, sel "%v" 0, sel "%vb" 1, sel "%vf" 0])
    = .accepted := by decide +kernel
-- prmt-selector-component
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", sel "%v" 3])
    = .accepted := by decide +kernel
-- prmt-float-component-destination
example : verdict (ins "prmt" ["b32"] [sel "%vf" 2, r "%r", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- prmt-half-component-destination
example : verdict (ins "prmt" ["b32"] [sel "%vh" 0, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-half-component-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", sel "%vh" 0, r "%r"])
    = .invalid := by decide +kernel
-- prmt-64-component-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", sel "%vd" 0, r "%r"])
    = .invalid := by decide +kernel
-- prmt-64-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%d", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-64-destination
example : verdict (ins "prmt" ["b32"] [r "%d", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-double-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%fd", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-16-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%h"])
    = .invalid := by decide +kernel
-- prmt-8-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%b"])
    = .invalid := by decide +kernel
-- prmt-64-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%d"])
    = .invalid := by decide +kernel
-- prmt-b64-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%bd"])
    = .invalid := by decide +kernel
-- prmt-128-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%q", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-predicate-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-not-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", .atom (.not "%p")])
    = .invalid := by decide +kernel
-- prmt-special-register: "Special register argument not allowed for instruction 'prmt'"
example : verdict (ins "prmt" ["b32"] [r "%r", r "%laneid", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-selector-special-register
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%laneid"])
    = .invalid := by decide +kernel
-- prmt-vector-register
example : verdict (ins "prmt" ["b32"] [r "%v", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-vector-source
example : verdict (ins "prmt" ["b32"] [r "%r", r "%v", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-vector-operand
example : verdict (ins "prmt" ["b32"] [.braces [.ident "%r"], r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-address-operand
example : verdict (ins "prmt" ["b32"] [r "%r", .brackets [.atom (.ident "%r")], r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-bucket: "Result discard mode is not allowed for instruction 'prmt'"
example : verdict (ins "prmt" ["b32"] [.atom .bucket, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-constant-destination
example : verdict (ins "prmt" ["b32"] [n 1, r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-three-operands
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-five-operands
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%r", r "%r"])
    = .invalid := by decide +kernel
/-! ### Constants -/

-- prmt-constants: integer constants, of which the low 32 bits are read (4.5.1)
example : verdict (ins "prmt" ["b32"] [r "%r", n 1, n 2, n 3])
    = .accepted := by decide +kernel
-- prmt-wide-constants
example : verdict (ins "prmt" ["b32"] [r "%r", neg 1, n 0x100000000, n 0x3210])
    = .accepted := by decide +kernel
-- prmt-single-constant
example : verdict (ins "prmt" ["b32"] [r "%r", .const (.f32Bits 0x3F800000), r "%r", r "%r"])
    = .accepted := by decide +kernel
-- prmt-single-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", .const (.f32Bits 0x3F800000)])
    = .accepted := by decide +kernel
-- prmt-double-constant
example : verdict (ins "prmt" ["b32"] [r "%r", .const (.f64Bits 0x3FF0000000000000), r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-decimal-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- prmt-warp-size
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", .const .warpSize])
    = .accepted := by decide +kernel
-- prmt-selector-expression
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", .const (.bin .add (.bin .shl (.int 1) (.int 4)) (.int 3))])
    = .accepted := by decide +kernel
-- prmt-negative-selector
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", neg 0x7fff])
    = .accepted := by decide +kernel
-- prmt-f4e-constant
example : verdict (ins "prmt" ["b32", "f4e"] [r "%r", r "%r", r "%r", n 7])
    = .accepted := by decide +kernel
-- prmt-rc16-constants
example : verdict (ins "prmt" ["b32", "rc16"] [r "%r", n 1, n 2, n 3])
    = .accepted := by decide +kernel
-- prmt-ecl-wide-selector
example : verdict (ins "prmt" ["b32", "ecl"] [r "%r", r "%r", r "%r", n 0x1ffffffff])
    = .accepted := by decide +kernel
/-! ### Names: `ptxas` takes more than the spec -/

-- prmt-variable
example : verdict (ins "prmt" ["b32"] [r "%r", r "g", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-selector-variable
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "g"])
    = .invalid := by decide +kernel
-- prmt-variable-offset: STRICTER: the address of a variable is an operand of `mov` (6.4.1, 9.7.10.3)
example : verdict (ins "prmt" ["b32"] [r "%r", .atom (.sum "g" (.int 4)), r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-selector-variable-offset: STRICTER: the same as `c`
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- prmt-function: STRICTER: the address of a function is an operand of `mov` (9.7.10.3)
example : verdict (ins "prmt" ["b32"] [r "%r", r "inc", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- prmt-selector-function: STRICTER: the same as `c`
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "inc"])
    = .invalid := by decide +kernel
-- prmt-kernel: STRICTER: the address of the entry function is an operand of `mov` (9.7.10.3)
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "k", r "%r"])
    = .invalid := by decide +kernel
/-! ### Guards, and writes to a component of a vector register -/

-- prmt-guard
example : verdict (ins "prmt" ["b32"] [r "%r", r "%r", r "%r", r "%r"] (gd "%p"))
    = .accepted := by decide +kernel
-- prmt-guard-negated
example : verdict (ins "prmt" ["b32", "ecl"] [r "%r", r "%r", r "%r", n 2] (gd "%p" true))
    = .accepted := by decide +kernel
-- prmt-guard-component-source
example : verdict (ins "prmt" ["b32"] [r "%r", sel "%v" 0, sel "%v" 1, sel "%v" 2] (gd "%p"))
    = .accepted := by decide +kernel
-- prmt-guard-component: DEVICE: D1. Where the guard is false the second component gets the value of the first (`scripts/probes/prmt.py`).
example : verdict (ins "prmt" ["b32"] [sel "%v" 1, r "%r", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- prmt-guard-first-component: DEVICE: D1. The first component keeps its value on the device, as the spec says, and is refused with the others (`Sem.guardSafe`).
example : verdict (ins "prmt" ["b32", "f4e"] [sel "%v" 0, r "%r", r "%r", r "%r"] (gd "%p"))
    = .undefined := by decide +kernel
-- prmt-guard-pair-component: DEVICE: D1
example : verdict (ins "prmt" ["b32", "b4e"] [sel "%vb" 1, r "%r", r "%r", n 1] (gd "%p" true))
    = .undefined := by decide +kernel
-- prmt-guard-not-ptx: the operands are checked before the guard
example : verdict (ins "prmt" ["b32"] [sel "%v" 1, r "%d", r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel
-- prmt-guard-two-modes-not-ptx
example : verdict (ins "prmt" ["b32", "f4e", "ecl"] [sel "%v" 1, r "%r", r "%r", r "%r"] (gd "%p"))
    = .invalid := by decide +kernel

/-! ### What the forms compute

The sources of these examples are `a = 0x83221100` and `b = 0xf7665544`: byte `k` of
`{b, a}` is `k`, but for `b3 = 0x83` and `b7 = 0xf7`, whose sign is set. -/

open PTX.Instructions.Prmt in
/-- The value of `prmt.b32{.mode}` on those sources. -/
def v (mode : Option Mode) (c : BitVec 32) : BitVec 32 := value mode 0x83221100 0xf7665544 c

open PTX.Instructions.Prmt in
-- The generic form: `c[3:0]` selects `d.b0`, ..., `c[15:12]` selects `d.b3`; the identity
-- `0x3210` gives `a`, `0x7654` gives `b`, `0x0123` reverses `a`; with the msb of a selection
-- value set, the sign of the byte is replicated: of `b3` (`0x83`) and `b7` (`0xf7`) all
-- ones, of the others zero.
example : [v none 0x3210, v none 0x7654, v none 0x0123, v none 0x4567, v none 0xbbbb,
    v none 0xffff, v none 0x8888, v none 0x8b3f, v none 0xf3b7]
    = [0x83221100, 0xf7665544, 0x00112283, 0x445566f7, 0xffffffff, 0xffffffff, 0, 0x00ff83ff,
       0xff83fff7] := by decide +kernel

open PTX.Instructions.Prmt in
-- The generic form reads `c[15:0]` only (`value_generic_low`).
example : [v none 0xffff3210, v none 0x12348b3f, v none 0x80007654]
    = [0x83221100, 0x00ff83ff, 0xf7665544] := by decide +kernel

open PTX.Instructions.Prmt in
-- The modes, `c[1:0]` = 0 to 3: the rows of the tables of the section. No sign is
-- replicated ("the sign extension is only performed as part of generic form").
example : ([Mode.f4e, .b4e, .rc8, .ecl, .ecr, .rc16].map fun m =>
      [0, 1, 2, 3].map fun s => v (some m) (BitVec.ofNat 32 s))
    = [[0x83221100, 0x44832211, 0x55448322, 0x66554483],
       [0x5566f700, 0x66f70011, 0xf7001122, 0x00112283],
       [0x00000000, 0x11111111, 0x22222222, 0x83838383],
       [0x83221100, 0x83221111, 0x83222222, 0x83838383],
       [0x00000000, 0x11111100, 0x22221100, 0x83221100],
       [0x11001100, 0x83228322, 0x11001100, 0x83228322]] := by decide +kernel

open PTX.Instructions.Prmt in
-- A mode reads `c[1:0]` only (`value_mode_low`).
example : [v (some .f4e) 0xfffffffd, v (some .b4e) 0x80000002, v (some .rc16) 0x12345679,
    v (some .ecr) 0xfffffff8]
    = [0x44832211, 0xf7001122, 0x83228322, 0x00000000] := by decide +kernel

/-! ### The tables and the semantics block

The tables are the closed forms of `Prmt.Mode.closed` (`Prmt.source_eq_closed`). The block
gives the four bytes of a mode the same arguments (`Prmt.blockByte_mode`); only in the six
rows of `Prmt.constantRows` do the four bytes of the table have one source
(`Prmt.constantRows_eq`), and in the other 18 the block contradicts the table
(`Prmt.block_contradicts_table`). For the generic form the block is the Description
(`Prmt.block_generic`). Here, for the sources above: in a row whose bytes have different
sources, those bytes differ, so no `ReadByte` gives them. -/

open PTX.Instructions.Prmt in
example : ([Mode.f4e, .b4e, .rc8, .ecl, .ecr, .rc16].flatMap fun m =>
      ([0, 1, 2, 3].filter fun s =>
        let t := tmp64 0x83221100 0xf7665544
        ([0, 1, 2, 3].map fun i => readByte (some m) (BitVec.ofNat 32 s) t i).eraseDups.length
          == 1).map (m, ·))
    = constantRows := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "`prmt` requires `sm_20` or higher": every form names
the feature `prmt`, with its type. Here with the feature table of the instruction set
(`PTXLean/Instructions/Features.lean`). -/

open PTX.Instructions in
example : (Prmt.features ⟨none, .bucket, .bucket, .bucket, .bucket⟩,
    Prmt.features ⟨some .rc16, .bucket, .bucket, .bucket, .bucket⟩)
    = ([⟨".b32"⟩, ⟨"prmt"⟩], [⟨".b32"⟩, ⟨"prmt"⟩]) := by decide +kernel

/-- Whether a feature is there for a version and a target. -/
def there (f : Feature) (c : Version × Arch) : Bool :=
  PTX.Instructions.table.available
    { version := c.1, arch := c.2, addressSize := .a64, options := {} } f

-- From the text of the spec only below `sm_75` and PTX 6.3: the `ptxas` at hand takes none.
example : ([(⟨1, 4⟩, ⟨20, .base⟩), (⟨2, 0⟩, ⟨13, .base⟩), (⟨2, 0⟩, ⟨20, .base⟩),
      (⟨7, 0⟩, ⟨75, .base⟩), (⟨9, 2⟩, ⟨120, .base⟩), (⟨9, 5⟩, ⟨121, .a⟩)].map
      (there PTX.Instructions.Prmt.feature))
    = [false, false, true, true, true, true] := by decide +kernel

/-- A kernel with one `prmt` with these modifiers and operands is valid for the version and
the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) (ops : List Operand) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg b32 "%x", reg u32 "%z", ins "prmt" mods ops, ret]] version
      with target := { arch } }).toOption.isSome

example : ([(["b32"], [r "%x", r "%x", r "%x", r "%z"]), (["b32", "f4e"], [r "%x", n 1, r "%x", n 2]),
      (["b32", "rc16"], [r "%z", r "%x", r "%z", r "%z"])].all fun (mods, ops) =>
      validOn ⟨7, 0⟩ ⟨75, .base⟩ mods ops && validOn ⟨8, 3⟩ ⟨90, .a⟩ mods ops &&
      validOn ⟨9, 2⟩ ⟨120, .base⟩ mods ops && validOn ⟨9, 5⟩ ⟨121, .a⟩ mods ops &&
      !validOn ⟨1, 4⟩ ⟨20, .base⟩ mods ops && !validOn ⟨2, 0⟩ ⟨13, .base⟩ mods ops) = true := by
  decide +kernel

/-! ### A kernel, stepped

The decoded forms, executed by `Step.thread` for one thread:

```
0  mov.b32 %a, 0x83221100
1  mov.b32 %b, 0xf7665544
2  mov.u32 %c, 0xffff8b3f            // bits above c[15:0]
3  prmt.b32 %e, %a, %b, %c           // 0x00ff83ff
4  prmt.b32.b4e %g, %a, %b, 1        // 0x66f70011
5  prmt.b32.ecl %h, %a, %b, %c       // c[1:0] = 3: 0x83838383
6  prmt.b32 %a, %a, %b, 0x0123       // the destination a source: 0x00112283
7  setp.eq.b32 %q, %e, 0x00ff83ff    // true
8  @!%q prmt.b32 %e, %a, %b, 0       // not executed
```
-/

def regs : List Stmt :=
  [reg b32 "%a", reg b32 "%b", reg u32 "%c", reg b32 "%e", reg b32 "%g", reg b32 "%h",
   reg pred "%q"]

def body : List Stmt :=
  [ins "mov" ["b32"] [r "%a", n 0x83221100], ins "mov" ["b32"] [r "%b", n 0xf7665544],
   ins "mov" ["u32"] [r "%c", n 0xffff8b3f],
   ins "prmt" ["b32"] [r "%e", r "%a", r "%b", r "%c"],
   ins "prmt" ["b32", "b4e"] [r "%g", r "%a", r "%b", n 1],
   ins "prmt" ["b32", "ecl"] [r "%h", r "%a", r "%b", r "%c"],
   ins "prmt" ["b32"] [r "%a", r "%a", r "%b", n 0x0123],
   ins "setp" ["eq", "b32"] [r "%q", r "%e", n 0x00ff83ff],
   ins "prmt" ["b32"] [r "%e", r "%a", r "%b", n 0] (gd "%q" true)]

def kernelModule : Module := modOf [kernel (regs ++ body ++ [ret])]

/-- The registers 0 to 5 (`%a` to `%h`) after the body, run by one thread; nothing if the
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
          (th.readReg ⟨k, ⟨[b32, b32, u32, b32, b32, b32].getD k b32, 1⟩⟩).map BitVec.toNat

example : results = some [some 0x00112283, some 0xf7665544, some 0xffff8b3f, some 0x00ff83ff,
    some 0x66f70011, some 0x83838383] := by
  decide +kernel

end PTX.Tests.Instructions.Prmt
