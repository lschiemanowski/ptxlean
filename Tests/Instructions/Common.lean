module

public import PTXLean.Core
public import PTXLean.Instructions
public import Tests.Core.Syntax
public import Tests.Core.Linked
public import Tests.Core.Variables

/-!
# What the examples for the instructions share

A kernel with a fixed set of registers, and the verdict of the decoder on one instruction
in it. The examples in `Tests/Instructions/` have the names of the probes of
`scripts/probes/instructions.sh`. The decoder accepts what `ptxas` accepts and calls
invalid what `ptxas` rejects, except where an example is marked:

* PART: valid PTX that is not defined (`unsupported`);
* DEVICE: valid PTX for which the device does not do what the spec says
  (`docs/deviations.md`), so it is not defined;
* STRICTER: `ptxas` accepts what the syntax of the spec does not have; the decoder says
  invalid;
* COARSE: `ptxas` rejects the case for a reason the decoder does not see; the decoder
  says not defined.

What the programs of the forms do is compared with an RTX 5090 by `lake exe instrfuzz`.
-/

@[expose] public section

namespace PTX.Tests.Instructions

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables

/-- What the decoder says about an instruction. -/
inductive Verdict where
  | accepted
  /-- Not a valid instruction. -/
  | invalid
  /-- Valid PTX that is not defined. -/
  | undefined
  /-- Not an opcode of PTX. -/
  | unknown
  /-- Rejected by linking, before the decoder sees it. -/
  | unlinked
deriving DecidableEq, Repr

/-- The `.param` variables the kernel of the probes declares to pass arguments and receive
results: `pa`, `pr1` `.u32`; `pf` `.f32`; `ps` `.s32`; `big` 12 bytes and `bigr` 8 bytes,
aligned to 8; `mis` 12 bytes aligned to 4; `small8` 8 bytes; `ua` two `.u32`, `ua4` the
same with `.align 4`, `ua8` with `.align 8`. -/
def callVars : List VarDecl :=
  [var .param u32 "pa", var .param u32 "pr1", var .param f32 "pf", var .param s32 "ps",
   { var .param b8 "big" [some 12] with align := some 8 },
   { var .param b8 "bigr" [some 8] with align := some 8 },
   { var .param b8 "mis" [some 12] with align := some 4 },
   var .param b8 "small8" [some 8], var .param u32 "ua" [some 2],
   { var .param u32 "ua4" [some 2] with align := some 4 },
   { var .param u32 "ua8" [some 2] with align := some 8 }]

/-- The registers of the probes: `%b` `.u8`, `%h` `.u16`, `%r` and `%r2` `.u32`, `%d`
`.u64`, `%q` `.b128`, `%sh` `.s16`, `%s` `.s32`, `%bh` `.b16`, `%br` `.b32`, `%bd` `.b64`,
`%fh` `.f16`, `%f` `.f32`, `%fd` `.f64`, `%p` and `%p2` `.pred`, `%v` `.v4 .u32`, `%w`
`.v2 .u32`, `%vb` `.v2 .b32`, `%vd` `.v2 .b64`, `%vh` `.v2 .b16`, `%hx` `.f16x2`, `%vf` `.v4 .f32`; a `.local` array `l` of 64 bytes; and the `.param` variables `callVars`. -/
def decls : List Stmt :=
  [.decl (var .local b8 "l" [some 64]),
   reg u8 "%b", reg u16 "%h", reg u32 "%r", reg u32 "%r2", reg u64 "%d", reg b128 "%q",
   reg s16 "%sh", reg s32 "%s", reg b16 "%bh", reg b32 "%br", reg b64 "%bd", reg f16 "%fh",
   reg f32 "%f", reg f64 "%fd", reg pred "%p", reg pred "%p2", vreg 4 "%v", vreg 2 "%w",
   .decl { decl .reg b32 "%vb" with type := .data ⟨b32, 2⟩ }] ++
  callVars.map .decl ++
  [.decl { decl .reg b64 "%vd" with type := .data ⟨b64, 2⟩ },
   .decl { decl .reg b16 "%vh" with type := .data ⟨b16, 2⟩ }, reg f16x2 "%hx",
   .decl { decl .reg f32 "%vf" with type := .data ⟨f32, 4⟩ }]

/-- A register as a formal parameter. -/
def preg (t : DataType) (name : String) (len : Nat := 1) : VarDecl :=
  { decl .reg t name with type := .data ⟨t, len⟩ }

/-- The device functions of the probes on `call`:

```
.func (.reg .u32 %res) inc (.reg .u32 %a, .reg .u32 %b)   { add.u32 %res, %a, %b; ret; }
.func (.param .u32 res) pinc (.param .u32 a)
    { .reg .u32 %x; ld.param.u32 %x, [a]; st.param.u32 [res], %x; ret; }
.func (.reg .f32 %res) finc (.reg .f32 %a)                { mov.f32 %res, %a; ret; }
.func (.param .align 8 .b8 res[8]) arr (.param .align 8 .b8 a[12])   { ret; }
.func (.param .u32 res) uarr (.param .u32 a[2])           { ret; }
.func nop ()                                              { ret; }
.func noret (.reg .u32 %a)                                { ret; }
.func noret64 (.reg .u64 %a)                              { ret; }
.func (.reg .u64 %res) wide (.reg .u64 %a)                { mov.u64 %res, %a; ret; }
.func (.reg .v2 .u32 %res) vec (.reg .v2 .u32 %a)         { ret; }
``` -/
def helpers : List Item :=
  [func "inc" [preg u32 "%a", preg u32 "%b"]
     (some [ins "add" ["u32"] [r "%res", r "%a", r "%b"], ret]) (ret := [preg u32 "%res"]),
   func "pinc" [var .param u32 "a"]
     (some [reg u32 "%x", ins "ld" ["param", "u32"] [r "%x", mem "a"],
            ins "st" ["param", "u32"] [mem "res", r "%x"], ret]) (ret := [var .param u32 "res"]),
   func "finc" [preg f32 "%a"] (some [ins "mov" ["f32"] [r "%res", r "%a"], ret])
     (ret := [preg f32 "%res"]),
   func "arr" [{ var .param b8 "a" [some 12] with align := some 8 }] (some [ret])
     (ret := [{ var .param b8 "res" [some 8] with align := some 8 }]),
   func "uarr" [var .param u32 "a" [some 2]] (some [ret]) (ret := [var .param u32 "res"]),
   func "nop" [] (some [ret]),
   func "noret" [preg u32 "%a"] (some [ret]),
   func "noret64" [preg u64 "%a"] (some [ret]),
   func "wide" [preg u64 "%a"] (some [ins "mov" ["u64"] [r "%res", r "%a"], ret])
     (ret := [preg u64 "%res"]),
   func "vec" [preg u32 "%a" 2] (some [ret]) (ret := [preg u32 "%res" 2])]

/-- The module of the probes around one instruction: arrays of 64 bytes `g` (`.global`),
`c` (`.const`) and `s` (`.shared`), and a kernel `k(pbuf, n)` with the registers above. -/
def moduleOfBody (body : List Stmt) : Module :=
  modOf ([.var (var .global b8 "g" [some 64]),
          .var (var .const b8 "c" [some 64] (init := [.open, val (.int 1), .close])),
          .var (var .shared b8 "s" [some 64])] ++ helpers ++
         [.func { kind := .entry, name := "k", params := [par u64 "pbuf", par u32 "n"],
                  body := some (decls ++ body ++ [ret]) }])

/-- The same module with the statements in a device function instead:
`.func (.param .u32 res) f (.param .u32 a)`, with the registers `%x` `.u32` and `%p`
`.pred`. -/
def moduleOfCallee (body : List Stmt) : Module :=
  modOf [func "f" [var .param u32 "a"] (some ([reg u32 "%x", reg pred "%p"] ++ body ++ [ret]))
           (ret := [var .param u32 "res"]),
         kernel [ret]]

def moduleOf (i : Stmt) : Module := moduleOfBody [i]

/-- What linking, the decoder and the rules around calls say about a module. A module
that breaks one of those rules is invalid. -/
def verdictOn (m : Module) : Verdict :=
  match link PTX.Instructions.decoder m with
  | .ok lm => if (PTX.Instructions.Calls.firstError lm).isSome then .invalid else .accepted
  | .error (.decode _ _ (.invalid _))     => .invalid
  | .error (.decode _ _ (.unsupported _)) => .undefined
  | .error (.decode _ _ (.unknownOpcode _)) => .unknown
  | .error _ => .unlinked

/-- The verdict on one instruction in that kernel. -/
def verdict (i : Stmt) : Verdict := verdictOn (moduleOf i)

/-- The verdict on several statements in that kernel, for an instruction that needs a
label. -/
def verdictOf (body : List Stmt) : Verdict := verdictOn (moduleOfBody body)

/-- The verdict on a module of its own: these functions, and a kernel with the statements
and the registers of the probes. -/
def verdictWith (fns : List Item) (body : List Stmt) : Verdict :=
  verdictOn (modOf (fns ++ [kernel (decls ++ body ++ [ret])]))

/-- The verdict on statements in the device function `f`. -/
def verdictInCallee (body : List Stmt) : Verdict := verdictOn (moduleOfCallee body)

def gd (name : String) (negated : Bool := false) : Option Guard := some { pred := name, negated }
def neg (k : Nat) : Operand := .const (.un .neg (.int k))
def dec (q : Rat) : Operand := .const (.float q)

end PTX.Tests.Instructions
