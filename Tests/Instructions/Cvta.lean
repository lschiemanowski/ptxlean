module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `cvta` (9.7.10.23)

What the decoder says, with an example for each case of `scripts/probes/instructions.sh`
under the same name; when each form is there; and kernels run by the model, which
`scripts/probes/cvta.py` runs on the device under the same names (`model: ...`), and the
cases the model gives no result, which the probe only observes (`observed: ...`).
-/

namespace PTX.Tests.Instructions.Cvta

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- `var+k`, also for a negative `k`. -/
def off (name : String) (k : Int) : Operand :=
  if 0 ≤ k then .atom (.sum name (.int k.toNat)) else .atom (.sum name (.un .neg (.int (-k).toNat)))

def cvta (mods : List String) (d a : Operand) (g : Option Guard := none) : Stmt :=
  ins "cvta" mods [d, a] g

/-! ### Forms -/

-- cvta-global
example : verdict (cvta ["global", "u64"] (r "%d") (r "%d")) = .accepted := by decide +kernel
-- cvta-const
example : verdict (cvta ["const", "u64"] (r "%d") (r "%d")) = .accepted := by decide +kernel
-- cvta-local
example : verdict (cvta ["local", "u64"] (r "%d") (r "%d")) = .accepted := by decide +kernel
-- cvta-shared
example : verdict (cvta ["shared", "u64"] (r "%d") (r "%d")) = .accepted := by decide +kernel
-- cvta-shared-cta
example : verdict (cvta ["shared::cta", "u64"] (r "%d") (r "%d")) = .accepted := by decide +kernel
-- cvta-shared-cluster
example : verdict (cvta ["shared::cluster", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-param
example : verdict (cvta ["param", "u64"] (r "%d") (r "%d")) = .accepted := by decide +kernel
-- cvta-param-entry
example : verdict (cvta ["param::entry", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-global
example : verdict (cvta ["to", "global", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-const
example : verdict (cvta ["to", "const", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-local
example : verdict (cvta ["to", "local", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-shared
example : verdict (cvta ["to", "shared", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-shared-cta
example : verdict (cvta ["to", "shared::cta", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-shared-cluster
example : verdict (cvta ["to", "shared::cluster", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-param
example : verdict (cvta ["to", "param", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-to-param-entry
example : verdict (cvta ["to", "param::entry", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-global-u32: `.u32` with `.address_size 64` is 32-bit addressing for `ptxas`
example : verdict (cvta ["global", "u32"] (r "%r") (r "%r2")) = .invalid := by decide +kernel
-- cvta-to-shared-u32
example : verdict (cvta ["to", "shared", "u32"] (r "%r") (r "%r2")) = .invalid := by
  decide +kernel
-- cvta-shared-u32-variable
example : verdict (cvta ["shared", "u32"] (r "%r") (r "s")) = .invalid := by decide +kernel
-- cvta-u32-wide-source
example : verdict (cvta ["to", "shared", "u32"] (r "%r") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-u64-narrow-source
example : verdict (cvta ["shared", "u64"] (r "%d") (r "%r")) = .invalid := by decide +kernel
-- cvta-example-param
example : verdict (cvta ["param", "u64"] (r "%d") (r "pbuf")) = .accepted := by decide +kernel
-- cvta-example-to-param-entry
example : verdict (cvta ["to", "param::entry", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-example-const-u32
example : verdict (cvta ["const", "u32"] (r "%r") (r "c")) = .invalid := by decide +kernel
-- cvta-example-shared-cta-u32
example : verdict (cvta ["shared::cta", "u32"] (r "%r") (off "s" 4)) = .invalid := by
  decide +kernel

/-! In a module with `.address_size 32` every form is 32-bit addressing, which is not
defined, `.u32` and `.u64` alike. -/

def in32 (i : Stmt) : Verdict :=
  verdictOn { modOf [.var (var .global b8 "g" [some 64]),
                     kernel [reg u32 "%r", reg u32 "%r2", reg u64 "%d", i, ret]] with
              addressSize := some .a32 }

example : in32 (cvta ["shared", "u32"] (r "%r") (r "%r2")) = .undefined := by decide +kernel
example : in32 (cvta ["to", "global", "u32"] (r "%r") (r "%r2")) = .undefined := by
  decide +kernel
example : in32 (cvta ["shared", "u64"] (r "%d") (r "%d")) = .undefined := by decide +kernel
-- what is invalid stays invalid
example : in32 (cvta ["shared", "u32"] (r "%r") (r "g")) = .invalid := by decide +kernel

/-! ### Variables -/

-- cvta-global-variable
example : verdict (cvta ["global", "u64"] (r "%d") (r "g")) = .accepted := by decide +kernel
-- cvta-global-variable-offset
example : verdict (cvta ["global", "u64"] (r "%d") (off "g" 8)) = .accepted := by
  decide +kernel
-- cvta-const-variable
example : verdict (cvta ["const", "u64"] (r "%d") (r "c")) = .accepted := by decide +kernel
-- cvta-const-variable-offset
example : verdict (cvta ["const", "u64"] (r "%d") (off "c" 8)) = .accepted := by
  decide +kernel
-- cvta-local-variable
example : verdict (cvta ["local", "u64"] (r "%d") (r "l")) = .accepted := by decide +kernel
-- cvta-local-variable-negative
example : verdict (cvta ["local", "u64"] (r "%d") (off "l" (-8))) = .accepted := by
  decide +kernel
-- cvta-local-variable-past
example : verdict (cvta ["local", "u64"] (r "%d") (off "l" 64)) = .accepted := by
  decide +kernel
-- cvta-shared-variable
example : verdict (cvta ["shared", "u64"] (r "%d") (r "s")) = .accepted := by decide +kernel
-- cvta-shared-variable-offset
example : verdict (cvta ["shared", "u64"] (r "%d") (off "s" 4)) = .accepted := by
  decide +kernel
-- cvta-shared-cta-variable
example : verdict (cvta ["shared::cta", "u64"] (r "%d") (off "s" 4)) = .accepted := by
  decide +kernel
-- cvta-shared-cluster-variable
example : verdict (cvta ["shared::cluster", "u64"] (r "%d") (r "s")) = .accepted := by
  decide +kernel
-- cvta-param-variable
example : verdict (cvta ["param", "u64"] (r "%d") (r "n")) = .accepted := by decide +kernel
-- cvta-param-variable-offset
example : verdict (cvta ["param", "u64"] (r "%d") (off "pbuf" 4)) = .accepted := by
  decide +kernel
-- cvta-param-entry-variable
example : verdict (cvta ["param::entry", "u64"] (r "%d") (r "pbuf")) = .accepted := by
  decide +kernel
-- cvta-param-body-variable: `pa` is declared in the body of the kernel to pass an argument,
-- and the rules around calls refuse its use outside a call (`Calls`); `ptxas` says "Illegal
-- to take address of parameter". The program of the form says undefined (below).
example : verdict (cvta ["param", "u64"] (r "%d") (r "pa")) = .invalid := by decide +kernel
-- cvta-param-function-parameter: the program says undefined
example : verdictWith [func "fp" [var .param u64 "a"]
      (some [reg u64 "%e", cvta ["param", "u64"] (r "%e") (r "a"), ret])] [] = .accepted := by
  decide +kernel
-- cvta-variable-of-global
example : verdict (cvta ["shared", "u64"] (r "%d") (r "g")) = .invalid := by decide +kernel
-- cvta-variable-of-shared
example : verdict (cvta ["global", "u64"] (r "%d") (r "s")) = .invalid := by decide +kernel
-- cvta-variable-of-local
example : verdict (cvta ["const", "u64"] (r "%d") (r "l")) = .invalid := by decide +kernel
-- cvta-variable-of-const
example : verdict (cvta ["local", "u64"] (r "%d") (r "c")) = .invalid := by decide +kernel
-- cvta-variable-of-param
example : verdict (cvta ["global", "u64"] (r "%d") (r "pbuf")) = .invalid := by decide +kernel
-- cvta-to-variable
example : verdict (cvta ["to", "global", "u64"] (r "%d") (r "g")) = .invalid := by
  decide +kernel
-- cvta-to-shared-variable
example : verdict (cvta ["to", "shared", "u64"] (r "%d") (r "s")) = .invalid := by
  decide +kernel
-- cvta-to-variable-offset: STRICTER: `ptxas` takes a name with an offset as the source of
-- `cvta.to`; the syntax has a register
example : verdict (cvta ["to", "global", "u64"] (r "%d") (off "s" 4)) = .invalid := by
  decide +kernel
-- cvta-to-function: STRICTER: the same with the name of a function
example : verdict (cvta ["to", "global", "u64"] (r "%d") (r "inc")) = .invalid := by
  decide +kernel
-- cvta-function
example : verdict (cvta ["global", "u64"] (r "%d") (r "inc")) = .invalid := by decide +kernel
-- cvta-kernel
example : verdict (cvta ["global", "u64"] (r "%d") (r "k")) = .invalid := by decide +kernel
-- cvta-offset-negative
example : verdict (cvta ["shared", "u64"] (r "%d") (off "s" (-4))) = .accepted := by
  decide +kernel
-- cvta-offset-largest
example : verdict (cvta ["shared", "u64"] (r "%d") (off "s" 2147483647)) = .accepted := by
  decide +kernel
-- cvta-offset-2-31: any integer offset; the limit of 6.4.1 is that of an address operand
example : verdict (cvta ["shared", "u64"] (r "%d") (off "s" 2147483648)) = .accepted := by
  decide +kernel
-- cvta-offset-2-32
example : verdict (cvta ["global", "u64"] (r "%d") (off "g" 4294967296)) = .accepted := by
  decide +kernel
-- cvta-offset-minus-2-32
example : verdict (cvta ["global", "u64"] (r "%d") (off "g" (-4294967296))) = .accepted := by
  decide +kernel

/-! ### Rules of the module

What `Instructions.checkModule` says: the decoder does not see the declarations, and these
rules are the module's (`Cvta.moduleError`). The cases of `probem` in
`scripts/probes/instructions.sh`: other functions, and the kernel `k` with the registers
of the probes and the statements. -/

/-- What `Instructions.checkModule` says about a module. -/
def checked (m : Module) : Verdict :=
  match PTX.Instructions.checkModule m with
  | .ok _ => .accepted
  | .error (.core (.link (.decode _ _ (.invalid _))))     => .invalid
  | .error (.core (.link (.decode _ _ (.unsupported _)))) => .undefined
  | .error _ => .unlinked

def checkedWith (fns : List Item) (body : List Stmt) : Verdict :=
  checked (modOf (fns ++ [kernel (decls ++ body ++ [ret])]))

/-- A kernel `k0` with a parameter `buf`, a pointer into `space`. -/
def k0 (space : Option StateSpace) : Item :=
  func "k0" (kind := .entry) (body := some [ret])
    (params := [{ par u64 "buf" with ptr := some { space, align := some 4 } }])

def cv : Item := .var (var .const u32 "cv")

-- cvta-ptr-const
example : checkedWith [cv, k0 (some .const)] [cvta ["const", "u64"] (r "%d") (r "cv")] =
    .invalid := by decide +kernel
-- cvta-ptr-const-register
example : checkedWith [k0 (some .const)] [cvta ["const", "u64"] (r "%d") (r "%d")] =
    .invalid := by decide +kernel
-- cvta-to-ptr-const
example : checkedWith [k0 (some .const)] [cvta ["to", "const", "u64"] (r "%d") (r "%d")] =
    .invalid := by decide +kernel
-- cvta-ptr-const-later: the kernel with the parameter comes after the one with `cvta`
example : checked (modOf [kernel (decls ++ [cvta ["const", "u64"] (r "%d") (r "%d"), ret]),
    k0 (some .const)]) = .invalid := by decide +kernel
-- cvta-ptr-const-global
example : checkedWith [k0 (some .const)] [cvta ["global", "u64"] (r "%d") (r "%d")] =
    .accepted := by decide +kernel
-- cvta-ptr-const-local
example : checkedWith [k0 (some .const)] [cvta ["to", "local", "u64"] (r "%d") (r "%d")] =
    .accepted := by decide +kernel
-- cvta-ptr-global-const
example : checkedWith [k0 (some .global)] [cvta ["const", "u64"] (r "%d") (r "%d")] =
    .accepted := by decide +kernel
-- cvta-ptr-generic-const
example : checkedWith [k0 none] [cvta ["const", "u64"] (r "%d") (r "%d")] = .accepted := by
  decide +kernel
-- the same module without the parameter
example : checkedWith [cv] [cvta ["const", "u64"] (r "%d") (r "cv")] = .accepted := by
  decide +kernel

def opaqueVar (t : DeclType) (name : String) : Item := .var { space := .global, type := t, name }

-- cvta-texref: STRICTER: 5.3 limits the uses of an opaque variable
example : checkedWith [opaqueVar .texref "tex_a"]
    [cvta ["global", "u64"] (r "%d") (r "tex_a")] = .invalid := by decide +kernel
-- cvta-texref-offset: STRICTER: the same with an offset
example : checkedWith [opaqueVar .texref "tex_a"]
    [cvta ["global", "u64"] (r "%d") (off "tex_a" 8)] = .invalid := by decide +kernel
-- cvta-surfref: STRICTER: the same with a `.surfref`
example : checkedWith [opaqueVar .surfref "surf_a"]
    [cvta ["global", "u64"] (r "%d") (r "surf_a")] = .invalid := by decide +kernel
-- cvta-surfref-offset: STRICTER: the same with an offset
example : checkedWith [opaqueVar .surfref "surf_a"]
    [cvta ["global", "u64"] (r "%d") (off "surf_a" 8)] = .invalid := by decide +kernel

/-- A module with `texmode_independent`, as a `.samplerref` needs. -/
def independent (items : List Item) : Module :=
  { modOf items with
    target := { arch := ⟨120, .base⟩, options := { texMode := some .independent } } }

-- cvta-samplerref: STRICTER: the same with a `.samplerref`
example : checked (independent [opaqueVar .samplerref "smp_a",
    kernel (decls ++ [cvta ["global", "u64"] (r "%d") (r "smp_a"), ret])]) = .invalid := by
  decide +kernel
-- cvta-samplerref-offset: STRICTER: the same with an offset
example : checked (independent [opaqueVar .samplerref "smp_a",
    kernel (decls ++ [cvta ["global", "u64"] (r "%d") (off "smp_a" 8), ret])]) = .invalid := by
  decide +kernel
-- the same module with a `.b64` variable is valid
example : checked (independent [.var (var .global b64 "smp_a"),
    kernel (decls ++ [cvta ["global", "u64"] (r "%d") (r "smp_a"), ret])]) = .accepted := by
  decide +kernel
-- cvta-param-samplerref: STRICTER: a `.samplerref` kernel parameter as the source of
-- `cvta.param`
example : checked (independent [func "k0" (kind := .entry)
      (params := [{ space := .param, type := .samplerref, name := "smp" }])
      (body := some [reg u64 "%e", cvta ["param", "u64"] (r "%e") (r "smp"), ret]),
    kernel (decls ++ [ret])]) = .invalid := by decide +kernel

/-! ### Operands -/

-- cvta-bits-registers
example : verdict (cvta ["global", "u64"] (r "%bd") (r "%bd")) = .accepted := by
  decide +kernel
-- cvta-to-bits-registers
example : verdict (cvta ["to", "shared", "u64"] (r "%bd") (r "%d")) = .accepted := by
  decide +kernel
-- cvta-component-destination
example : verdict (cvta ["global", "u64"] (sel "%vd" 0) (r "%d")) = .accepted := by
  decide +kernel
-- cvta-component-source
example : verdict (cvta ["to", "global", "u64"] (r "%d") (sel "%vd" 1)) = .accepted := by
  decide +kernel
-- cvta-guard
example : verdict (cvta ["to", "global", "u64"] (r "%d") (r "%d") (gd "%p")) = .accepted := by
  decide +kernel
-- cvta-guard-negated
example : verdict (cvta ["shared", "u64"] (r "%d") (r "s") (gd "%p" true)) = .accepted := by
  decide +kernel
-- cvta-guard-component-source
example : verdict (cvta ["global", "u64"] (r "%d") (sel "%vd" 0) (gd "%p")) = .accepted := by
  decide +kernel
-- cvta-guard-component: DEVICE: D1
example : verdict (cvta ["to", "global", "u64"] (sel "%vd" 1) (r "%d") (gd "%p")) = .undefined := by
  decide +kernel
-- cvta-guard-first-component: DEVICE: D1
example : verdict (cvta ["global", "u64"] (sel "%vd" 0) (r "%d") (gd "%p")) = .undefined := by
  decide +kernel
-- cvta-float-register
example : verdict (cvta ["global", "u64"] (r "%d") (r "%fd")) = .invalid := by decide +kernel
-- cvta-narrow-destination
example : verdict (cvta ["global", "u64"] (r "%r") (r "%d")) = .invalid := by decide +kernel
-- cvta-wide-register
example : verdict (cvta ["global", "u64"] (r "%d") (r "%q")) = .invalid := by decide +kernel
-- cvta-vector
example : verdict (cvta ["global", "u64"] (r "%vd") (r "%vd")) = .invalid := by decide +kernel
-- cvta-special-register
example : verdict (cvta ["global", "u64"] (r "%d") (r "%clock64")) = .invalid := by
  decide +kernel
-- cvta-predicate
example : verdict (cvta ["global", "u64"] (r "%d") (r "%p")) = .invalid := by decide +kernel
-- cvta-bucket-destination
example : verdict (cvta ["global", "u64"] (.atom .bucket) (r "%d")) = .invalid := by
  decide +kernel
-- cvta-bucket-source
example : verdict (cvta ["global", "u64"] (r "%d") (.atom .bucket)) = .invalid := by
  decide +kernel
-- cvta-address-operand
example : verdict (cvta ["shared", "u64"] (r "%d") (mem "s")) = .invalid := by decide +kernel
-- cvta-three-operands
example : verdict (ins "cvta" ["global", "u64"] [r "%d", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- cvta-one-operand
example : verdict (ins "cvta" ["global", "u64"] [r "%d"]) = .invalid := by decide +kernel
-- cvta-constant: STRICTER: `a` is a register
example : verdict (cvta ["global", "u64"] (r "%d") (n 4096)) = .invalid := by decide +kernel
-- cvta-to-constant: STRICTER
example : verdict (cvta ["to", "global", "u64"] (r "%d") (n 4096)) = .invalid := by
  decide +kernel
-- cvta-register-offset: STRICTER: a register with an offset is no operand of the syntax
example : verdict (cvta ["shared", "u64"] (r "%d") (off "%d" 4)) = .invalid := by
  decide +kernel
-- cvta-to-register-offset: STRICTER
example : verdict (cvta ["to", "shared", "u64"] (r "%d") (off "%d" 4)) = .invalid := by
  decide +kernel
-- cvta-array-element: STRICTER: an array element is no operand of the syntax
example : verdict (cvta ["shared", "u64"] (r "%d") (.index (.ident "s") (.imm (.int 2))))
    = .invalid := by decide +kernel

/-! ### Modifiers -/

-- cvta-no-space
example : verdict (cvta ["u64"] (r "%d") (r "%d")) = .invalid := by decide +kernel
-- cvta-to-no-space
example : verdict (cvta ["to", "u64"] (r "%d") (r "%d")) = .invalid := by decide +kernel
-- cvta-no-size
example : verdict (cvta ["global"] (r "%d") (r "%d")) = .invalid := by decide +kernel
-- cvta-size-first: STRICTER: the syntax has the state space before the size
example : verdict (cvta ["u64", "global"] (r "%d") (r "%d")) = .invalid := by decide +kernel
-- cvta-to-size-first: STRICTER
example : verdict (cvta ["to", "u64", "global"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-to-after-space
example : verdict (cvta ["global", "to", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-to-twice
example : verdict (cvta ["to", "to", "global", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-two-spaces
example : verdict (cvta ["global", "shared", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-space-twice
example : verdict (cvta ["global", "global", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-size-twice
example : verdict (cvta ["global", "u64", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-s64
example : verdict (cvta ["global", "s64"] (r "%d") (r "%d")) = .invalid := by decide +kernel
-- cvta-b64
example : verdict (cvta ["global", "b64"] (r "%d") (r "%d")) = .invalid := by decide +kernel
-- cvta-param-func
example : verdict (cvta ["param::func", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-to-param-func
example : verdict (cvta ["to", "param::func", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-global-cta
example : verdict (cvta ["global::cta", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-shared-cta-cluster
example : verdict (cvta ["shared::cta::cluster", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-ftz
example : verdict (cvta ["global", "ftz", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-volatile
example : verdict (cvta ["to", "global", "volatile", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-vector-size
example : verdict (cvta ["global", "v2", "u64"] (r "%d") (r "%d")) = .invalid := by
  decide +kernel
-- cvta-shared-cluster-sm80: TARGET: the decoder accepts it and names a feature, which the
-- feature table decides (below); cvta-shared-cluster-sm90, cvta-param-sm80
example : verdict (cvta ["shared::cluster", "u64"] (r "%d") (r "%d")) = .accepted := by
  decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "`cvta.const` and `cvta.to.const` introduced in PTX
ISA version 3.1", "`cvta.param` and `cvta.to.param` introduced in PTX ISA version 7.7",
"support for `::cta` and `::cluster` sub-qualifiers introduced in PTX ISA version 7.8",
"support for sub-qualifier `::entry` on `.param` space introduced in PTX ISA version 8.3";
"`cvta` requires `sm_20` or higher", "`cvta.param{::entry}` and `cvta.to.param{::entry}`
requires `sm_70` or higher", "sub-qualifier `::cta` requires `sm_30` or higher",
"sub-qualifier `::cluster` requires `sm_90` or higher". With the feature table of the
instruction set. -/

/-- A kernel with one `cvta` of the space, with or without `.to`, is valid for the version
and the target. -/
def validOn (version : Version) (sm : Nat) (mods : List String) : Bool :=
  (PTX.Instructions.checkModule
    (modOf [.func { kind := .entry, name := "k", params := [par u64 "n"],
                    body := some [reg u64 "%d", cvta (mods ++ ["u64"]) (r "%d") (r "%d"), ret] }]
      version sm)).toOption.isSome

example : (validOn ⟨3, 0⟩ 20 ["global"], validOn ⟨3, 0⟩ 13 ["global"],
    validOn ⟨3, 0⟩ 20 ["const"], validOn ⟨3, 1⟩ 20 ["const"],
    validOn ⟨3, 1⟩ 20 ["to", "const"]) = (true, false, false, true, true) := by decide +kernel
example : (validOn ⟨7, 6⟩ 80 ["param"], validOn ⟨7, 7⟩ 80 ["param"],
    validOn ⟨7, 7⟩ 70 ["to", "param"], validOn ⟨7, 7⟩ 61 ["param"]) =
    (false, true, true, false) := by decide +kernel
example : (validOn ⟨7, 7⟩ 80 ["shared::cta"], validOn ⟨7, 8⟩ 80 ["shared::cta"],
    validOn ⟨7, 8⟩ 80 ["shared::cluster"], validOn ⟨7, 8⟩ 90 ["shared::cluster"],
    validOn ⟨7, 7⟩ 90 ["to", "shared::cluster"]) = (false, true, false, true, false) := by
  decide +kernel
example : (validOn ⟨8, 2⟩ 80 ["param::entry"], validOn ⟨8, 3⟩ 80 ["param::entry"],
    validOn ⟨8, 3⟩ 61 ["to", "param::entry"]) = (false, true, false) := by decide +kernel
example : ([["global"], ["const"], ["local"], ["shared"], ["shared::cta"], ["shared::cluster"],
    ["param"], ["param::entry"]].all fun m => validOn ⟨9, 2⟩ 120 m && validOn ⟨9, 2⟩ 120 ("to" :: m))
    = true := by decide +kernel

/-! ### Kernels

The kernels of `scripts/probes/cvta.py`, under the same names, run by the model: a module
with arrays of 64 bytes `g` (`.global`), `c` (`.const`, the bytes 1, 8, 15, ...) and `s`
(`.shared`), and a kernel `k(pbuf)` with a `.local` array `l`; `pbuf` holds the address of
a host buffer whose first eight words are 0x1000 to 0x1007. A kernel begins with

```
ld.param.u64 %buf, [pbuf]
mov.u32 %rk, %cluster_ctarank
cvt.u64.u32 %res, %rk
mul.lo.u64 %res, %res, 256
add.u64 %res, %res, %buf
add.u64 %res, %res, 64                // the results of the CTA, in the host buffer
```

and stores its results with `st.global.u64 [%res+8i]`. The addresses are those of the
layout of the model, which are not the device's: the windows are those of
`Tests/Instructions/Cluster.lean` (a shared window of two slices of 16 MB from 0x4000000;
`.const` from 0x10000, `.local` from 0x20000, the kernel parameters from 0x40000); `g` is
at 0x100000, `c` at 0, `s` at 0x400 of its CTA's slice, `l` at 0x100 and the host buffer
at 0x200000. The device's checks are relations between these values, which hold here. -/

abbrev IForm := PTX.Instructions.Form

def cwindows : Windows where
  const   := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared  := ⟨0x4000000, 0x2000000⟩
  param   := ⟨0x40000, 0x1000⟩
  slice   := 0x1000000

def bufferAt : Nat := 0x200000
def slots : Nat := 32
def bufferBytes : Nat := 64 + 8 * slots * 2

/-- The bytes of `c`. -/
def constBytes : List Nat := (List.range 64).map fun k => (7 * k + 1) % 256

def regs : List Stmt :=
  ["%buf", "%a", "%b", "%o", "%m", "%x", "%y", "%z", "%t", "%u", "%c1", "%c2", "%c3", "%oo",
   "%res"].map (reg u64 ·) ++
  [.decl { decl .reg u64 "%vd" with type := .data ⟨u64, 2⟩ }, reg u32 "%rk", reg pred "%p",
   reg pred "%q"]

def prologue : List Stmt :=
  [ins "ld" ["param", "u64"] [r "%buf", mem "pbuf"],
   ins "mov" ["u32"] [r "%rk", r "%cluster_ctarank"],
   ins "cvt" ["u64", "u32"] [r "%res", r "%rk"],
   ins "mul" ["lo", "u64"] [r "%res", r "%res", n 256],
   ins "add" ["u64"] [r "%res", r "%res", r "%buf"],
   ins "add" ["u64"] [r "%res", r "%res", n 64]]

/-- `[name+k]`. -/
def at_ (name : String) (k : Nat) : Operand := .brackets [.atom (.sum name (.int k))]

/-- Store a register to result slot `i` of the CTA. -/
def out (i : Nat) (reg : String) : Stmt := ins "st" ["global", "u64"] [at_ "%res" (8 * i), r reg]

def outs (rs : List String) : List Stmt := rs.zipIdx.map fun (x, i) => out i x

def g16 : VarDecl := { var .global b8 "g" [some 64] with align := some 16 }
def c16 : VarDecl :=
  { var .const b8 "c" [some 64] (init := ints constBytes) with align := some 16 }
def s16 : VarDecl := { var .shared b8 "s" [some 64] with align := some 16 }

def moduleFor (body : List Stmt) : Module :=
  modOf [.var g16, .var c16, .var s16,
         .func { kind := .entry, name := "k", params := [par u64 "pbuf"],
                 body := some ([.decl { var .local b8 "l" [some 64] with align := some 16 }] ++
                   regs ++ prologue ++ body ++ [ret]) }]

def kernelVars (m : LModule IForm) : List LVar := (m.funcs.getLast?.map (·.vars)).getD []

def launch (m : LModule IForm) (ctas : Nat) (clustered : Bool) : Launch :=
  { entry := 0, grid := ⟨ctas, 1, 1⟩, block := ⟨1, 1, 1⟩,
    cluster := if clustered then some ⟨ctas, 1, 1⟩ else none,
    layout := { windows := cwindows,
                vars := [some ⟨0x100000, 64⟩, some ⟨0, 64⟩, some ⟨0x400, 64⟩],
                funcVars := m.funcs.map fun f => f.vars.map fun _ => none,
                funcs := [0x80000000] },
    params := (kernelVars m).map fun v => if v.name == "pbuf" then some ⟨0, 8⟩ else none }

/-- The first eight words of the host buffer are 0x1000 to 0x1007. -/
def hostBytes : List (BitVec 8) :=
  (List.range 8).flatMap fun k => (List.range 8).map fun i => BitVec.ofNat 8 ((0x1000 + k) / 2 ^ (8 * i))

def start (m : LModule IForm) (ctas : Nat) (clustered : Bool) : Option Start :=
  ((launch m ctas clustered).layout.image m).bind fun img =>
    (img.global.alloc (Region.mk bufferAt
        (hostBytes ++ List.replicate (bufferBytes - 64) 0).toArray true)).map fun global =>
      { args := [((List.range 8).map fun i => BitVec.ofNat 8 (bufferAt / 2 ^ (8 * i))).toArray],
        global, const := img.const,
        shared := (List.range ctas).map fun c =>
          [Region.zeros ((if clustered then c else 0) * 0x1000000 + 0x400) 64],
        frames := List.replicate ctas
          [(kernelVars m).map fun v =>
            if v.name == "l" then some (Region.zeros 0x100 64) else none] }

def world (body : List Stmt) (ctas : Nat := 1) (clustered : Bool := false) :
    Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (moduleFor body)).toOption.bind fun m =>
    ((start m ctas clustered).bind (Machine.init m (launch m ctas clustered))).map (m, ·)

/-- A run: at each step the first thread of `order`, from the `k`-th on, that can step. -/
def drive (m : LModule IForm) (order : List ThreadId) :
    Nat → Nat → Exec → Except Stop Exec
  | 0, _, s => .ok s
  | fuel + 1, k, s =>
    let ready (j : ThreadId) : Bool :=
      s.machine.running j && Step.ready PTX.Instructions.semantics m j s
    match (order.drop (k % order.length) ++ order.take (k % order.length)).find? ready with
    | none   => .ok s
    | some j =>
      match Step.step PTX.Instructions.semantics m j s with
      | .error e => .error e
      | .ok s'   => drive m order fuel (k + 1) s'

/-- The first `k` results of each CTA, or why the run stopped. -/
def run (body : List Stmt) (k : Nat) (ctas : Nat := 1) (clustered : Bool := false) :
    Option (Stop ⊕ List (List Nat)) :=
  (world body ctas clustered).map fun (m, M) =>
    match drive m ((List.range ctas).map (⟨·, 0⟩)) 300 0 ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s =>
      .inr ((List.range ctas).map fun c => (List.range k).map fun i =>
        ((s.machine.global.load (bufferAt + 64 + 256 * c + 8 * i) 8).toOption.map
          BitVec.toNat).getD 0)

/-- Why a run stopped, if it did. -/
def stops (body : List Stmt) (ctas : Nat := 1) (clustered : Bool := false) : Option Stop :=
  (run body 0 ctas clustered).bind fun
    | .inl e => some e
    | .inr _ => none

/-! #### Round trips, bytes and offsets, for each space

```
st.SPACE.u64 [var+8], VALUE         // not for `c`
cvta.NAME.u64 %a, var               // the generic address
cvta.to.NAME.u64 %o, %a             // the address in the space
cvta.NAME.u64 %b, %o                // the generic address again
ld.SPACE.u64 %x, [var+8]
ld.u64 %y, [%a+8]                   // through the generic address
ld.SPACE.u64 %z, [%o+8]             // through the converted address
cvta.NAME.u64 %c1, var+16
cvta.NAME.u64 %c2, var+-8           // `c+8` for `c`
cvta.NAME.u64 %c3, var+64           // just past the variable
``` -/

def gValue : Nat := 0x1122334455667788
def sValue : Nat := 0x0102030405060708
def lValue : Nat := 0x7766554433221100

/-- The kernel of a space: its name, the variable, the space `ld` and `st` name, the value
stored to the word at 8 (none for `c`), and the offsets. -/
def spaceKernel (name var space : String) (value : Option Nat) (offs : List Int) : List Stmt :=
  (match value with
   | some v => [ins "st" [space, "u64"] [at_ var 8, n v]]
   | none   => []) ++
  [cvta [name, "u64"] (r "%a") (r var), cvta ["to", name, "u64"] (r "%o") (r "%a"),
   cvta [name, "u64"] (r "%b") (r "%o"),
   ins "ld" [space, "u64"] [r "%x", at_ var 8], ins "ld" ["u64"] [r "%y", at_ "%a" 8],
   ins "ld" [space, "u64"] [r "%z", at_ "%o" 8]] ++
  (offs.zip ["%c1", "%c2", "%c3"]).map (fun (k, c) => cvta [name, "u64"] (r c) (off var k)) ++
  outs ["%a", "%o", "%b", "%x", "%y", "%z", "%c1", "%c2", "%c3"]

/-- The word at 8 of `c`. -/
def cWord : Nat := (List.range 8).foldl (fun acc i => acc + constBytes.getD (8 + i) 0 * 2 ^ (8 * i)) 0

/-- What the kernel of a space gives: its generic address and its address in the space,
the word, and the offsets. -/
def spaceResults (gen addr word : Nat) (offs : List Nat) : List Nat :=
  [gen, addr, gen, word, word, word] ++ offs

-- `model: global`: a global address is its generic address
example : run (spaceKernel "global" "g" "global" (some gValue) [16, -8, 64]) 9 =
    some (.inr [spaceResults 0x100000 0x100000 gValue [0x100000 + 16, 0x100000 - 8, 0x100000 + 64]]) := by decide +kernel
-- `model: const`
example : run (spaceKernel "const" "c" "const" none [16, 8, 64]) 9 =
    some (.inr [spaceResults 0x10000 0 cWord [0x10000 + 16, 0x10000 + 8, 0x10000 + 64]]) := by decide +kernel
-- `model: local`
example : run (spaceKernel "local" "l" "local" (some lValue) [16, -8, 64]) 9 =
    some (.inr [spaceResults 0x20100 0x100 lValue [0x20100 + 16, 0x20100 - 8, 0x20100 + 64]]) := by decide +kernel
-- `model: shared`
example : run (spaceKernel "shared" "s" "shared" (some sValue) [16, -8, 64]) 9 =
    some (.inr [spaceResults 0x4000400 0x400 sValue [0x4000400 + 16, 0x4000400 - 8, 0x4000400 + 64]]) := by decide +kernel
-- `model: shared::cta`
example : run (spaceKernel "shared::cta" "s" "shared" (some sValue) [16, -8, 64]) 9 =
    some (.inr [spaceResults 0x4000400 0x400 sValue [0x4000400 + 16, 0x4000400 - 8, 0x4000400 + 64]]) := by decide +kernel
-- `model: shared::cluster`, in a cluster of two CTAs: for the CTA of rank 1 the
-- `.shared::cluster` address of its `s` is in the second slice
example : run (spaceKernel "shared::cluster" "s" "shared" (some sValue) [16, -8, 64]) 9 2 true =
    some (.inr [spaceResults 0x4000400 0x400 sValue [0x4000400 + 16, 0x4000400 - 8, 0x4000400 + 64],
               spaceResults 0x5000400 0x1000400 sValue [0x5000400 + 16, 0x5000400 - 8, 0x5000400 + 64]]) := by
  decide +kernel

/-! #### The kernel parameter

```
cvta.NAME.u64 %a, pbuf
cvta.to.NAME.u64 %o, %a
cvta.NAME.u64 %b, %o
ld.param.u64 %x, [pbuf]
ld.u64 %y, [%a]
cvta.to.global.u64 %t, %a           // the parameter window is in the global one
ld.global.u64 %u, [%t]
cvta.NAME.u64 %c1, pbuf+4
cvta.NAME.u64 %c2, pbuf+7
```

For `.param` the model converts only what a program can show to be a kernel parameter
address: an address in the first element of a kernel parameter (`Cvta.inParam`), here in
the 8 bytes of `pbuf`. The probe also loads with `ld.param` through the address
`cvta.to.param` gives, which the model does not define (`ld.param` through a register), in
a kernel of the device alone. -/

def paramKernel (name : String) : List Stmt :=
  [cvta [name, "u64"] (r "%a") (r "pbuf"), cvta ["to", name, "u64"] (r "%o") (r "%a"),
   cvta [name, "u64"] (r "%b") (r "%o"),
   ins "ld" ["param", "u64"] [r "%x", mem "pbuf"], ins "ld" ["u64"] [r "%y", mem "%a"],
   cvta ["to", "global", "u64"] (r "%t") (r "%a"), ins "ld" ["global", "u64"] [r "%u", mem "%t"],
   cvta [name, "u64"] (r "%c1") (off "pbuf" 4), cvta [name, "u64"] (r "%c2") (off "pbuf" 7)] ++
  outs ["%a", "%o", "%b", "%x", "%y", "%t", "%u", "%c1", "%c2", "%buf"]

def paramResults : List Nat :=
  [0x40000, 0, 0x40000, bufferAt, bufferAt, 0x40000, bufferAt, 0x40004, 0x40007, bufferAt]

-- `model: param`
example : run (paramKernel "param") 10 = some (.inr [paramResults]) := by decide +kernel
-- `model: param::entry`
example : run (paramKernel "param::entry") 10 = some (.inr [paramResults]) := by decide +kernel

/-! From a register, inside `pbuf` in both directions (`cvta.to.param` of the generic
address of `pbuf+7` is 7); outside the window of the kernel parameters undefined; in the
window but outside the first element of every kernel parameter not defined, since a program
cannot tell such an address from one in a later element of an array parameter; the same
for `pbuf+imm` with another offset (`observed: beyond the parameters`). -/

def paramOutside : Stop :=
  .failed (.unsupported
    "cvta.param: an address outside the first element of every kernel parameter, which a program cannot tell from one in a later element of an array parameter")

def notParam : Stop :=
  .failed (.undefined (.violated "cvta.param: an address that is not a kernel parameter address"))

example : run ([cvta ["param", "u64"] (r "%a") (off "pbuf" 7),
    cvta ["to", "param", "u64"] (r "%o") (r "%a"), ins "mov" ["u64"] [r "%t", n 3],
    cvta ["param::entry", "u64"] (r "%b") (r "%t")] ++ outs ["%o", "%b"]) 2 =
    some (.inr [[7, 0x40003]]) := by decide +kernel
-- the address 8, just past `pbuf`, both ways
example : stops [ins "mov" ["u64"] [r "%t", n 8], cvta ["param", "u64"] (r "%a") (r "%t")] =
    some paramOutside := by decide +kernel
example : stops [ins "mov" ["u64"] [r "%t", n 8],
    cvta ["param::entry", "u64"] (r "%a") (r "%t")] = some paramOutside := by decide +kernel
example : stops [cvta ["param", "u64"] (r "%a") (r "pbuf"), ins "add" ["u64"] [r "%a", r "%a", n 8],
    cvta ["to", "param", "u64"] (r "%o") (r "%a")] = some paramOutside := by decide +kernel
example : stops [cvta ["param::entry", "u64"] (r "%a") (r "pbuf"),
    ins "add" ["u64"] [r "%a", r "%a", n 256],
    cvta ["to", "param::entry", "u64"] (r "%o") (r "%a")] = some paramOutside := by
  decide +kernel
-- the pointer the host passed is outside the window of the kernel parameters
example : stops [cvta ["param", "u64"] (r "%a") (r "%buf")] = some notParam := by
  decide +kernel
example : stops [cvta ["param", "u64"] (r "%c1") (off "pbuf" 8)] = some paramOutside := by
  decide +kernel
example : stops [cvta ["param::entry", "u64"] (r "%c1") (off "pbuf" 8)] = some paramOutside := by
  decide +kernel
example : stops [cvta ["param", "u64"] (r "%c2") (off "pbuf" (-1))] = some paramOutside := by
  decide +kernel
example : stops [cvta ["param::entry", "u64"] (r "%c2") (off "pbuf" (-1))] =
    some paramOutside := by decide +kernel

/-! #### The pointer the host passed, the frame, guards and components

```
cvta.to.global.u64 %a, %buf         // what every compiled kernel does with a pointer
ld.global.u64 %x, [%a+8]
ld.u64 %y, [%buf+8]
cvta.global.u64 %b, %a
cvta.global.u64 %c1, %buf
``` -/

def globalPtr : List Stmt :=
  [cvta ["to", "global", "u64"] (r "%a") (r "%buf"),
   ins "ld" ["global", "u64"] [r "%x", at_ "%a" 8], ins "ld" ["u64"] [r "%y", at_ "%buf" 8],
   cvta ["global", "u64"] (r "%b") (r "%a"), cvta ["global", "u64"] (r "%c1") (r "%buf")] ++
  outs ["%a", "%x", "%y", "%b", "%c1", "%buf"]

-- `model: the pointer the host passed`
example : run globalPtr 6 =
    some (.inr [[bufferAt, 0x1001, 0x1001, bufferAt, bufferAt, bufferAt]]) := by decide +kernel

/-- The frame of unoptimized code converts the address of its local depot with
`cvta.local.u64 %SP, %SPL`; here the local address comes from `cvta.to.local`, since `mov`
of the address of a variable is not defined.

```
st.local.u64 [l+8], 99
cvta.local.u64 %b, l
cvta.to.local.u64 %o, %b
cvta.local.u64 %a, %o
ld.u64 %x, [%a+8]
st.u64 [%a+16], %x
ld.local.u64 %y, [l+16]
``` -/
def depot : List Stmt :=
  [ins "st" ["local", "u64"] [at_ "l" 8, n 99], cvta ["local", "u64"] (r "%b") (r "l"),
   cvta ["to", "local", "u64"] (r "%o") (r "%b"), cvta ["local", "u64"] (r "%a") (r "%o"),
   ins "ld" ["u64"] [r "%x", at_ "%a" 8], ins "st" ["u64"] [at_ "%a" 16, r "%x"],
   ins "ld" ["local", "u64"] [r "%y", at_ "l" 16]] ++
  outs ["%a", "%b", "%x", "%y"]

-- `model: the local depot`
example : run depot 4 = some (.inr [[0x20100, 0x20100, 99, 99]]) := by decide +kernel

/-- ```
setp.eq.u64 %p, %buf, 0             // false
mov.u64 %b, 7
@%p cvta.to.global.u64 %b, %buf     // not executed
mov.u64 %t, 7
@!%p cvta.to.global.u64 %t, %buf
mov.u64 %vd.x, 5
mov.u64 %vd.y, 6
cvta.to.global.u64 %vd.y, %buf      // a component as destination
cvta.global.u64 %u, %vd.y           // and as source
mov.u64 %x, %vd.x
mov.u64 %y, %vd.y
``` -/
def guards : List Stmt :=
  [ins "setp" ["eq", "u64"] [r "%p", r "%buf", n 0], ins "mov" ["u64"] [r "%b", n 7],
   cvta ["to", "global", "u64"] (r "%b") (r "%buf") (gd "%p"), ins "mov" ["u64"] [r "%t", n 7],
   cvta ["to", "global", "u64"] (r "%t") (r "%buf") (gd "%p" true),
   ins "mov" ["u64"] [sel "%vd" 0, n 5], ins "mov" ["u64"] [sel "%vd" 1, n 6],
   cvta ["to", "global", "u64"] (sel "%vd" 1) (r "%buf"),
   cvta ["global", "u64"] (r "%u") (sel "%vd" 1),
   ins "mov" ["u64"] [r "%x", sel "%vd" 0], ins "mov" ["u64"] [r "%y", sel "%vd" 1]] ++
  outs ["%b", "%t", "%x", "%y", "%u", "%buf"]

-- `model: guards and components`
example : run guards 6 = some (.inr [[7, bufferAt, 5, bufferAt, bufferAt, bufferAt]]) := by
  decide +kernel

/-! #### Two CTAs in a cluster

Each CTA stores 100 plus its rank to its `s`, and after the meeting converts the
`.shared::cluster` address of the other's `s`:

```
cvt.u64.u32 %x, %rk
add.u64 %x, %x, 100
st.shared.u64 [s], %x
barrier.cluster.arrive
barrier.cluster.wait
cvta.shared.u64 %a, s
cvta.to.shared::cluster.u64 %m, %a   // the .shared::cluster address of its own s
setp.eq.u32 %p, %rk, 0
add.u64 %oo, %m, -16777216
@%p add.u64 %oo, %m, 16777216        // that of the other's
cvta.shared::cluster.u64 %b, %oo
ld.u64 %y, [%b]
cvta.to.shared::cluster.u64 %o, %b
ld.shared::cluster.u64 %z, [%o]
cvta.to.shared.u64 %t, %a
cvta.shared::cluster.u64 %c1, s
@%p cvta.shared::cluster.u64 %c2, s+16777216
@!%p cvta.shared::cluster.u64 %c2, s+-16777216
barrier.cluster.arrive
barrier.cluster.wait
``` -/

def meet : List Stmt := [ins "barrier" ["cluster", "arrive"] [], ins "barrier" ["cluster", "wait"] []]

def clusterKernel : List Stmt :=
  [ins "cvt" ["u64", "u32"] [r "%x", r "%rk"], ins "add" ["u64"] [r "%x", r "%x", n 100],
   ins "st" ["shared", "u64"] [mem "s", r "%x"]] ++ meet ++
  [cvta ["shared", "u64"] (r "%a") (r "s"),
   cvta ["to", "shared::cluster", "u64"] (r "%m") (r "%a"),
   ins "setp" ["eq", "u32"] [r "%p", r "%rk", n 0],
   ins "add" ["u64"] [r "%oo", r "%m", neg 16777216],
   ins "add" ["u64"] [r "%oo", r "%m", n 16777216] (gd "%p"),
   cvta ["shared::cluster", "u64"] (r "%b") (r "%oo"), ins "ld" ["u64"] [r "%y", mem "%b"],
   cvta ["to", "shared::cluster", "u64"] (r "%o") (r "%b"),
   ins "ld" ["shared::cluster", "u64"] [r "%z", mem "%o"],
   cvta ["to", "shared", "u64"] (r "%t") (r "%a"), cvta ["shared::cluster", "u64"] (r "%c1") (r "s"),
   cvta ["shared::cluster", "u64"] (r "%c2") (off "s" 16777216) (gd "%p"),
   cvta ["shared::cluster", "u64"] (r "%c2") (off "s" (-16777216)) (gd "%p" true)] ++ meet ++
  outs ["%x", "%m", "%oo", "%a", "%b", "%y", "%o", "%z", "%t", "%c1", "%c2"]

-- `model: cluster`
example : run clusterKernel 11 2 true =
    some (.inr [[100, 0x400, 0x1000400, 0x4000400, 0x5000400, 101, 0x1000400, 101, 0x400,
                0x4000400, 0x5000400],
               [101, 0x1000400, 0x400, 0x5000400, 0x4000400, 100, 0x400, 100, 0x1000400,
                0x5000400, 0x4000400]]) := by decide +kernel

/-! #### What the model gives no result

The probe records what the device gives for these (`observed: ...`). -/

def undefinedTo : Stop :=
  .failed (.undefined (.violated "cvta.to: a generic address outside the window of the state space"))

-- `observed: outside the window`: `cvta.to.shared` of a global address
example : stops [cvta ["to", "shared", "u64"] (r "%o") (r "%buf")] = some undefinedTo := by
  decide +kernel
-- `cvta.to.global` of a shared generic address
example : stops [cvta ["shared", "u64"] (r "%a") (r "s"),
    cvta ["to", "global", "u64"] (r "%t") (r "%a")] = some undefinedTo := by decide +kernel
-- `cvta.to.local` of a shared generic address
example : stops [cvta ["shared", "u64"] (r "%a") (r "s"),
    cvta ["to", "local", "u64"] (r "%u") (r "%a")] = some undefinedTo := by decide +kernel
-- `cvta.to.const` of a local generic address
example : stops [cvta ["local", "u64"] (r "%c2") (r "l"),
    cvta ["to", "const", "u64"] (r "%x") (r "%c2")] = some undefinedTo := by decide +kernel
-- `cvta.to.param` of a global address
example : stops [cvta ["to", "param", "u64"] (r "%y") (r "%buf")] = some undefinedTo := by
  decide +kernel

/-- `observed: beyond the window`: an address of the space plus `2^32`. -/
def beyond (name var : String) : List Stmt :=
  [cvta [name, "u64"] (r "%a") (r var), cvta ["to", name, "u64"] (r "%o") (r "%a"),
   ins "add" ["u64"] [r "%t", r "%o", n 4294967296], cvta [name, "u64"] (r "%u") (r "%t")]

example : stops (beyond "const" "c") =
    some (.failed (.unsupported "cvta: an address outside the window of the state space")) := by
  decide +kernel
example : stops (beyond "local" "l") =
    some (.failed (.unsupported "cvta: an address outside the window of the state space")) := by
  decide +kernel
example : stops (beyond "shared" "s") =
    some (.failed (.undefined (.violated "cvta.shared: an address that does not belong to the space"))) := by
  decide +kernel
example : stops (beyond "param" "pbuf") = some notParam := by decide +kernel
/-! `observed: offsets beyond 32 bits`: for `.global` the offset is added in 64 bits, as on
the device; for the other spaces the sum is outside the window, where the model gives no
result (the device cuts the offset to 32 bits). -/

example : run ([cvta ["global", "u64"] (r "%a") (off "g" 4294967296),
    cvta ["global", "u64"] (r "%b") (off "g" (-4294967296))] ++ outs ["%a", "%b"]) 2 =
    some (.inr [[0x100000 + 4294967296, (0x100000 + 2 ^ 64 - 4294967296) % 2 ^ 64]]) := by
  decide +kernel
example : stops [cvta ["const", "u64"] (r "%b") (off "c" 4294967296)] =
    some (.failed (.unsupported "cvta: an address outside the window of the state space")) := by
  decide +kernel
example : stops [cvta ["local", "u64"] (r "%b") (off "l" 4294967296)] =
    some (.failed (.unsupported "cvta: an address outside the window of the state space")) := by
  decide +kernel
example : stops [cvta ["shared", "u64"] (r "%b") (off "s" 4294967296)] =
    some (.failed (.undefined (.violated "cvta.shared: an address that does not belong to the space"))) := by
  decide +kernel
example : stops [cvta ["param", "u64"] (r "%b") (off "pbuf" 4294967296)] = some paramOutside := by
  decide +kernel

-- `c+-8`, before the constant bank
example : stops [cvta ["const", "u64"] (r "%u") (off "c" (-8))] =
    some (.failed (.unsupported "cvta: an address outside the window of the state space")) := by
  decide +kernel

/-! `observed: the other CTA with ::cta`: the `.shared::cluster` address of the other's
`s` belongs to the `.shared::cluster` space and not to the `.shared::cta` space. -/

def otherPrologue : List Stmt :=
  [cvta ["shared", "u64"] (r "%a") (r "s"),
   cvta ["to", "shared::cluster", "u64"] (r "%m") (r "%a"),
   ins "setp" ["eq", "u32"] [r "%p", r "%rk", n 0],
   ins "add" ["u64"] [r "%oo", r "%m", neg 16777216],
   ins "add" ["u64"] [r "%oo", r "%m", n 16777216] (gd "%p"),
   cvta ["shared::cluster", "u64"] (r "%b") (r "%oo")]

example : stops (otherPrologue ++ [cvta ["to", "shared::cta", "u64"] (r "%o") (r "%b")]) 2 true =
    some undefinedTo := by decide +kernel
example : stops (otherPrologue ++ [cvta ["to", "shared", "u64"] (r "%t") (r "%b")]) 2 true =
    some undefinedTo := by decide +kernel
example : stops (otherPrologue ++ [cvta ["shared::cta", "u64"] (r "%u") (r "%oo")]) 2 true =
    some (.failed (.undefined (.violated "cvta.shared: an address that does not belong to the space"))) := by
  decide +kernel
example : stops [ins "setp" ["eq", "u32"] [r "%p", r "%rk", n 0],
    cvta ["shared::cta", "u64"] (r "%c1") (off "s" 16777216) (gd "%p"),
    cvta ["shared::cta", "u64"] (r "%c1") (off "s" (-16777216)) (gd "%p" true)] 2 true =
    some (.failed (.undefined (.violated "cvta.shared: an address that does not belong to the space"))) := by
  decide +kernel

/-! A `.param` variable the kernel declares in its body lives in its frame; it is no kernel
parameter (`cvta-param-body-variable`). The rules around calls refuse such a module
(`Calls`), so this is linked only, as `Tests/Instructions/Ld.lean` does for `ld.param::entry`:
what is shown is what the program does. -/

def bodyParam : Module :=
  modOf [.func { kind := .entry, name := "k", params := [par u64 "n"],
                 body := some [.decl (par u64 "arg"), reg u64 "%d",
                   cvta ["param", "u64"] (r "%d") (r "n"), cvta ["param", "u64"] (r "%d") (r "arg"),
                   ret] }]

def bodyParamRun : Option (Option Stop) :=
  (link PTX.Instructions.decoder bodyParam).toOption.bind fun m =>
    (Machine.init m
      { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
        layout := { windows := cwindows, funcVars := [[none, none]], funcs := [0x80000000] },
        params := [some ⟨0, 8⟩, none] }
      { args := [#[6, 0, 0, 0, 0, 0, 0, 0]], shared := [[]],
        frames := [[[none, some (Region.zeros 0x100 8)]]] }).map fun M =>
      match (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ ⟨M, []⟩).bind
          (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩) with
      | .error e => some e
      | .ok _    => none

example : bodyParamRun =
    some (some (.failed (.undefined (.violated "cvta.param of a variable that is not a kernel parameter")))) := by
  decide +kernel

/-! ### Laws, on the windows of the kernels

`Cvta.toGeneric_fromGeneric`, `Cvta.fromGeneric_toGeneric` and `Cvta.load_fromGeneric`
hold for all well-formed windows; here the windows of the kernels are well formed, and a
few values. -/

open PTX.Instructions.Cvta in
example : cwindows.wellFormed 64 = true := by decide +kernel
open PTX.Instructions.Cvta in
example : (toGeneric cwindows .shared 1 2 0x1000400, fromGeneric cwindows .shared 1 2 0x5000400,
    toGeneric cwindows .shared 0 2 0x1000400) = (some 0x5000400, some 0x1000400, none) := by
  decide +kernel
open PTX.Instructions.Cvta in
example : (toGeneric cwindows .cluster 0 2 0x1000400, fromGeneric cwindows .cluster 0 2 0x5000400,
    fromGeneric cwindows .cluster 0 1 0x5000400) = (some 0x5000400, some 0x1000400, none) := by
  decide +kernel
open PTX.Instructions.Cvta in
-- an address in the window of the kernel parameters is global too
example : (fromGeneric cwindows .global 0 0 0x40008, fromGeneric cwindows .param 0 0 0x40008)
    = (some 0x40008, some 8) := by decide +kernel

end PTX.Tests.Instructions.Cvta
