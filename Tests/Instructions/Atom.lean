module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `atom`

What the decoder of `PTXLean/Instructions/Atom.lean` says, with one example for each probe
on `atom` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and kernels of one thread and of
several, under several schedules, with what an RTX 5090 gave for kernels of their kind
(`scripts/probes/atom.py`). That every schedule gives the same word is proved in
`Tests/Instructions/AtomLaw.lean`.
-/

namespace PTX.Tests.Instructions.Atom

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- atom-global-u32
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-generic: PART: `.shared` memory, or a generic address
example : verdict (ins "atom" ["add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-shared: PART: `.shared` memory, or a generic address
example : verdict (ins "atom" ["shared", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-shared-cluster: PART: `.shared` memory, or a generic address
example : verdict (ins "atom" ["shared::cluster", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-shared-variable: PART: `.shared` memory, or a generic address
example : verdict (ins "atom" ["shared", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-generic-variable: PART: `.shared` memory, or a generic address
example : verdict (ins "atom" ["add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-local
example : verdict (ins "atom" ["local", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-param
example : verdict (ins "atom" ["param", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-const
example : verdict (ins "atom" ["const", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-s32
example : verdict (ins "atom" ["global", "add", "s32"] [.atom (.ident "%s"), .brackets [.atom (.ident "%d")], .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- atom-u64
example : verdict (ins "atom" ["global", "add", "u64"] [.atom (.ident "%d"), .brackets [.atom (.ident "%d")], .atom (.ident "%d")])
    = .accepted := by decide +kernel
-- atom-s64
example : verdict (ins "atom" ["global", "add", "s64"] [.atom (.ident "%d"), .brackets [.atom (.ident "%d")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- atom-u16
example : verdict (ins "atom" ["global", "add", "u16"] [.atom (.ident "%h"), .brackets [.atom (.ident "%d")], .atom (.ident "%h")])
    = .invalid := by decide +kernel
-- atom-b32
example : verdict (ins "atom" ["global", "add", "b32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .invalid := by decide +kernel
-- atom-b64
example : verdict (ins "atom" ["global", "add", "b64"] [.atom (.ident "%bd"), .brackets [.atom (.ident "%d")], .atom (.ident "%bd")])
    = .invalid := by decide +kernel
-- atom-u8
example : verdict (ins "atom" ["global", "add", "u8"] [.atom (.ident "%b"), .brackets [.atom (.ident "%d")], .atom (.ident "%b")])
    = .invalid := by decide +kernel
-- atom-f32: PART: a floating-point type
example : verdict (ins "atom" ["global", "add", "f32"] [.atom (.ident "%f"), .brackets [.atom (.ident "%d")], .atom (.ident "%f")])
    = .undefined := by decide +kernel
-- atom-f64: PART: a floating-point type
example : verdict (ins "atom" ["global", "add", "f64"] [.atom (.ident "%fd"), .brackets [.atom (.ident "%d")], .atom (.ident "%fd")])
    = .undefined := by decide +kernel
-- atom-variable
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-variable-offset
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.sum "g" (.int 4))], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-variable-other-space
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-variable-const
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "c")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-register-offset
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.sum "%d" (.int 8))], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-constant
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.imm (.int 1))])
    = .accepted := by decide +kernel
-- atom-negative-constant
example : verdict (ins "atom" ["global", "add", "s32"] [.atom (.ident "%s"), .brackets [.atom (.ident "%d")], .atom (.imm (.un .neg (.int 1)))])
    = .accepted := by decide +kernel
-- atom-float-constant
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.imm (.float 1.0))])
    = .invalid := by decide +kernel
-- atom-constant-address
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.imm (.int 16))], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-relaxed
example : verdict (ins "atom" ["relaxed", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-acquire
example : verdict (ins "atom" ["acquire", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-release
example : verdict (ins "atom" ["release", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-acq_rel-gpu
example : verdict (ins "atom" ["acq_rel", "gpu", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-scope-only
example : verdict (ins "atom" ["sys", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-cta: PART: a scope that does not include every thread of the launch
example : verdict (ins "atom" ["relaxed", "cta", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-cluster: PART: a scope that does not include every thread of the launch
example : verdict (ins "atom" ["relaxed", "cluster", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-sem-after-space
example : verdict (ins "atom" ["global", "acquire", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-two-sems
example : verdict (ins "atom" ["relaxed", "acquire", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-two-scopes
example : verdict (ins "atom" ["gpu", "sys", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-two-spaces
example : verdict (ins "atom" ["global", "shared", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-volatile
example : verdict (ins "atom" ["volatile", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-weak
example : verdict (ins "atom" ["weak", "global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-op-first
example : verdict (ins "atom" ["add", "global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-type-first
example : verdict (ins "atom" ["u32", "global", "add"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-no-op
example : verdict (ins "atom" ["global", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-no-type
example : verdict (ins "atom" ["global", "add"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-two-ops
example : verdict (ins "atom" ["global", "add", "inc", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-two-types
example : verdict (ins "atom" ["global", "add", "u32", "s32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-bucket: PART: the bit bucket as destination
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.bucket), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-component-destination: PART: a component of a vector register as destination
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%v" (some 0)), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-component-source
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%v" (some 1))])
    = .accepted := by decide +kernel
-- atom-bits-register
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .accepted := by decide +kernel
-- atom-signed-register
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%s"), .brackets [.atom (.ident "%d")], .atom (.ident "%s")])
    = .accepted := by decide +kernel
-- atom-wide-destination
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%d"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-wide-source
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%d")])
    = .invalid := by decide +kernel
-- atom-narrow-source
example : verdict (ins "atom" ["global", "add", "u64"] [.atom (.ident "%d"), .brackets [.atom (.ident "%d")], .atom (.ident "%r")])
    = .invalid := by decide +kernel
-- atom-float-register
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%f"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-float-source
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- atom-pred-source
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%p")])
    = .invalid := by decide +kernel
-- atom-constant-destination
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.imm (.int 1)), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-narrow-address: PART: valid with 32-bit addressing, which the target of the probe does not have
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%r")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-guard
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")] (gd "%p"))
    = .accepted := by decide +kernel
-- atom-guard-component: PART: a component of a vector register as destination
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%v" (some 0)), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")] (gd "%p"))
    = .undefined := by decide +kernel
-- atom-two-operands
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]])
    = .invalid := by decide +kernel
-- atom-four-operands
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-inc: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "inc", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-dec: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "dec", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-cas: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "cas", "b32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br"), .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- atom-exch: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "exch", "b32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- atom-min: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "min", "s32"] [.atom (.ident "%s"), .brackets [.atom (.ident "%d")], .atom (.ident "%s")])
    = .undefined := by decide +kernel
-- atom-max: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "max", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r")])
    = .undefined := by decide +kernel
-- atom-and: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "and", "b32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- atom-or: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "or", "b32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- atom-xor: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "xor", "b32"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- atom-noftz
example : verdict (ins "atom" ["global", "add", "noftz", "f32"] [.atom (.ident "%f"), .brackets [.atom (.ident "%d")], .atom (.ident "%f")])
    = .invalid := by decide +kernel
-- atom-noftz-f16: PART: a floating-point type
example : verdict (ins "atom" ["global", "add", "noftz", "f16"] [.atom (.ident "%fh"), .brackets [.atom (.ident "%d")], .atom (.ident "%fh")])
    = .undefined := by decide +kernel
-- atom-cache-hint: PART: `.L2::cache_hint`
example : verdict (ins "atom" ["global", "add", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2"), .atom (.ident "%d")])
    = .undefined := by decide +kernel
-- atom-cache-hint-no-policy
example : verdict (ins "atom" ["global", "add", "L2::cache_hint", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-vector: PART: a floating-point type
example : verdict (ins "atom" ["global", "add", "noftz", "v2", "f16x2"] [.braces [.ident "%br", .ident "%br"], .brackets [.atom (.ident "%d")], .braces [.ident "%br", .ident "%br"]])
    = .undefined := by decide +kernel
-- atom-special-register
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%laneid")])
    = .invalid := by decide +kernel
-- atom-no-brackets
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .atom (.ident "%d"), .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-rounding
example : verdict (ins "atom" ["global", "add", "rn", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-sat
example : verdict (ins "atom" ["global", "add", "sat", "s32"] [.atom (.ident "%s"), .brackets [.atom (.ident "%d")], .atom (.ident "%s")])
    = .invalid := by decide +kernel
-- atom-half-without-noftz
example : verdict (ins "atom" ["global", "add", "f16"] [.atom (.ident "%fh"), .brackets [.atom (.ident "%d")], .atom (.ident "%fh")])
    = .invalid := by decide +kernel
-- atom-noftz-integer
example : verdict (ins "atom" ["global", "add", "noftz", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-noftz-f16x2: PART: a floating-point type
example : verdict (ins "atom" ["global", "add", "noftz", "f16x2"] [.atom (.ident "%br"), .brackets [.atom (.ident "%d")], .atom (.ident "%br")])
    = .undefined := by decide +kernel
-- atom-noftz-f64
example : verdict (ins "atom" ["global", "add", "noftz", "f64"] [.atom (.ident "%fd"), .brackets [.atom (.ident "%d")], .atom (.ident "%fd")])
    = .invalid := by decide +kernel
-- atom-vector-integer
example : verdict (ins "atom" ["global", "add", "v2", "u32"] [.braces [.ident "%r", .ident "%r"], .brackets [.atom (.ident "%d")], .braces [.ident "%r", .ident "%r"]])
    = .invalid := by decide +kernel
-- atom-noftz-inc: COARSE: a form with another operation than `.add` is not looked at further
example : verdict (ins "atom" ["global", "inc", "noftz", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-b128
example : verdict (ins "atom" ["global", "add", "b128"] [.atom (.ident "%q"), .brackets [.atom (.ident "%d")], .atom (.ident "%q")])
    = .invalid := by decide +kernel
-- atom-exch-b128: PART: an operation other than `.add`
example : verdict (ins "atom" ["global", "exch", "b128"] [.atom (.ident "%q"), .brackets [.atom (.ident "%d")], .atom (.ident "%q")])
    = .undefined := by decide +kernel
-- atom-address-u16: PART: an address register of less than 64 bits
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%h")], .atom (.ident "%r2")])
    = .undefined := by decide +kernel
-- atom-address-bits
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%bd")], .atom (.ident "%r2")])
    = .accepted := by decide +kernel
-- atom-address-float
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%fd")], .atom (.ident "%r2")])
    = .invalid := by decide +kernel
-- atom-address-negative-offset
example : verdict (ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.sum "%d" (.un .neg (.int 4)))], .atom (.ident "%r2")])
    = .accepted := by decide +kernel

/-! ### The instruction is a feature

"32-bit `atom.global` introduced in PTX ISA version 1.1" and "requires `sm_11` or higher";
the 64-bit form with PTX 1.2 and `sm_12`; the "`.scope` qualifier" with PTX 5.0 and
`sm_60`; the "`.sem` qualifier" with PTX 6.0 and `sm_70`. -/

def tableAtom : FeatureTable := fun f =>
  if f == PTX.Instructions.Atom.feature then some [{ since := ⟨1, 1⟩, rule := .atLeast 11 }]
  else if f == PTX.Instructions.Atom.wideFeature then
    some [{ since := ⟨1, 2⟩, rule := .atLeast 12 }]
  else if f == PTX.Instructions.Atom.scopeFeature then
    some [{ since := ⟨5, 0⟩, rule := .atLeast 60 }]
  else if f == PTX.Instructions.Atom.semFeature then
    some [{ since := ⟨6, 0⟩, rule := .atLeast 70 }]
  else table f

def on (version : Version) (sm : Nat) (mods : List String) (t : DataType := u32) : Bool :=
  (check tableAtom PTX.Instructions.decoder
    (modOf [kernel [reg u64 "%d", reg t "%x",
      ins "atom" mods [r "%x", .brackets [.atom (.ident "%d")], r "%x"], ret]] version
      sm)).toOption.isSome

example : (on ⟨7, 0⟩ 75 ["global", "add", "u32"], on ⟨7, 0⟩ 75 ["global", "add", "u64"] u64,
    on ⟨7, 0⟩ 75 ["acq_rel", "sys", "global", "add", "u32"]) = (true, true, true) := by
  decide +kernel
/-- The features the form of `atom` with these modifiers names. -/
def featuresOf (mods : List String) : Option (List Feature) :=
  ((link PTX.Instructions.decoder (modOf [kernel [reg u64 "%d", reg u64 "%x",
      ins "atom" mods [r "%x", .brackets [.atom (.ident "%d")], r "%x"], ret]])).toOption.bind
    fun m => m.funcs[0]?.bind (·.body)).bind fun b =>
      b[0]?.map fun st => PTX.Instructions.features st.form

-- `.sem` and `.scope` are features only where they are written
example : (featuresOf ["global", "add", "u64"], featuresOf ["acquire", "global", "add", "u64"],
    featuresOf ["sys", "global", "add", "u64"])
    = (some [⟨".u64"⟩, PTX.Instructions.Atom.feature, PTX.Instructions.Atom.wideFeature],
       some [⟨".u64"⟩, PTX.Instructions.Atom.feature, PTX.Instructions.Atom.wideFeature,
             PTX.Instructions.Atom.semFeature],
       some [⟨".u64"⟩, PTX.Instructions.Atom.feature, PTX.Instructions.Atom.wideFeature,
             PTX.Instructions.Atom.scopeFeature]) := by decide +kernel

/-! ### Kernels

The module has `.global .u32 w[4]` at `0x100000`, with the first words as an example says,
and a kernel with the registers `%old`, `%b` and `%t` (`.u32`, registers 0 to 2), `%so`
and `%sb` (`.s32`), `%x`, `%y` and `%ptr` (`.u64`) and `%p` (`.pred`). The launch has one
CTA of as many threads as an example says, and a schedule names the threads by their
number in it. -/

abbrev IForm := PTX.Instructions.Form

def regs : List Stmt :=
  [reg u32 "%old", reg u32 "%b", reg u32 "%t", reg s32 "%so", reg s32 "%sb", reg u64 "%x",
   reg u64 "%y", reg u64 "%ptr", reg pred "%p"]

def layout : Layout :=
  { windows, vars := [some ⟨0x100000, 16⟩], funcVars := [[]], funcs := [0x80000000] }

def world (init : List Nat) (body : List Stmt) (threads : Nat) :
    Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (modOf
    [.var { var .global u32 "w" [some 4] with
              init := [.open] ++ init.map (fun k => val (.int k)) ++ [.close] },
     kernel (regs ++ body ++ [ret])])).toOption.bind fun m =>
    (Machine.init m { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨threads, 1, 1⟩, layout }
      { global := ((layout.image m).map (·.global)).getD {}, shared := [[]],
        frames := [List.replicate threads []] }).map (m, ·)

/-- The run of the kernel under a schedule: the state, or why it stopped. -/
def after (init : List Nat) (body : List Stmt) (threads : Nat) (schedule : List Nat) :
    Option (Except Stop Exec) :=
  (world init body threads).map fun (m, M) =>
    Run.exec PTX.Instructions.semantics m (schedule.map fun t => ⟨0, t⟩) ⟨M, []⟩

/-- The first `k` words of `w`. -/
def words (k : Nat) (s : Exec) : List (Option Nat) :=
  (List.range k).map fun i =>
    (s.machine.global.load (0x100000 + 4 * i) 4).toOption.map BitVec.toNat

/-- Register `k` of thread `t`, of type `ty`, if the thread is in the kernel and the
register was written. -/
def regOf (ty : DataType) (s : Exec) (t k : Nat) : Option Nat :=
  (s.machine.thread? ⟨0, t⟩).bind fun th => (th.readReg ⟨k, ⟨ty, 1⟩⟩).map BitVec.toNat

/-- The words of `w`, what the threads have in `%old`, and whether all have exited. -/
def outcome (k threads : Nat) (r : Option (Except Stop Exec)) :
    Option (List (Option Nat) × List (Option Nat) × Bool) :=
  r.bind fun x => x.toOption.map fun s =>
    (words k s, (List.range threads).map fun t => regOf u32 s t 0, s.machine.done)

def stop (r : Option (Except Stop Exec)) : Option Stop :=
  r.bind fun x => match x with | .error e => some e | .ok _ => none

/-- `atom.global.add.u32 %old, [w], %b`, or with other modifiers, another source, another
address, or a guard. -/
def atomW (mods : List String := ["global", "add", "u32"]) (src : Operand := r "%b")
    (addr : Atom := .ident "w") (g : Option Guard := none) : Stmt :=
  ins "atom" mods [r "%old", .brackets [.atom addr], src] g

/-- Thread `t` adds `t + 1`:

```
0  mov.u32 %t, %tid.x
1  add.u32 %b, %t, 1
2  atom.global.add.u32 %old, [w], %b
3  ret
``` -/
def each : List Stmt :=
  [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "add" ["u32"] [r "%b", r "%t", n 1], atomW]

/-- A schedule `k` times over. -/
def times (k : Nat) (l : List Nat) : List Nat := (List.replicate k l).flatten

-- single: one thread adds 35 to 7, and gets 7 back (`scripts/probes/atom.py`)
example : outcome 1 1 (after [7] [ins "mov" ["u32"] [r "%b", n 35], atomW] 1 [0, 0])
    = some ([some 42], [some 7], false) := by decide +kernel
-- and after its `ret` the thread has exited
example : outcome 1 1 (after [7] [ins "mov" ["u32"] [r "%b", n 35], atomW] 1 [0, 0, 0])
    = some ([some 42], [none], true) := by decide +kernel

/-! #### Three threads, in several orders

Thread `t` adds `t + 1` to 7. Each gets back what the word held before its step: the
values are those of the order in which the additions were made, as on the device
(`counter` in `scripts/probes/atom.py`). The word ends as 13 in every order
(`Tests/Instructions/AtomLaw.lean`). -/

-- one thread after the other, up to the `ret`s
example : outcome 1 3 (after [7] each 3 [0, 0, 0, 1, 1, 1, 2, 2, 2])
    = some ([some 13], [some 7, some 8, some 10], false) := by decide +kernel
-- thread 2 adds first, then 0, then 1
example : outcome 1 3 (after [7] each 3 [0, 0, 1, 1, 2, 2, 2, 0, 1])
    = some ([some 13], [some 10, some 11, some 7], false) := by decide +kernel
-- to the end: one after the other, in turns, and in turns the other way round
example : outcome 1 3 (after [7] each 3 (times 4 [0] ++ times 4 [1] ++ times 4 [2]))
    = some ([some 13], [none, none, none], true) := by decide +kernel
example : outcome 1 3 (after [7] each 3 (times 4 [0, 1, 2]))
    = some ([some 13], [none, none, none], true) := by decide +kernel
example : outcome 1 3 (after [7] each 3 (times 4 [2, 1, 0]))
    = some ([some 13], [none, none, none], true) := by decide +kernel

/-! #### The other forms -/

-- wrap: the sum is taken in 32 bits
example : outcome 1 1 (after [0xfffffff0] [atomW (src := n 0x20)] 1 [0])
    = some ([some 0x10], [some 0xfffffff0], false) := by decide +kernel
-- s32: a negative number
example : (after [5000] [ins "mov" ["s32"] [r "%sb", neg 3],
      ins "atom" ["global", "add", "s32"] [r "%so", .brackets [.atom (.ident "w")], r "%sb"]]
      1 [0, 0]).bind (fun x => x.toOption.map fun s => (words 1 s, regOf s32 s 0 3))
    = some ([some 4997], some 5000) := by decide +kernel
-- u64: the word is of 64 bits, and the carry goes from its low half to its high half
example : (after [0xffffffff, 2] [ins "mov" ["u64"] [r "%y", n 0x100000001],
      ins "atom" ["global", "add", "u64"] [r "%x", .brackets [.atom (.ident "w")], r "%y"]]
      1 [0, 0]).bind (fun x => x.toOption.map fun s => (words 2 s, regOf u64 s 0 5))
    = some ([some 0, some 4], some 0x2ffffffff) := by decide +kernel
-- guard: thread 1, whose guard fails, adds nothing and gets nothing back
example : outcome 1 2 (after [7]
      [ins "mov" ["u32"] [r "%t", sel "%tid" 0], ins "mov" ["u32"] [r "%old", n 0xdead],
       ins "setp" ["eq", "u32"] [r "%p", r "%t", n 0], atomW (src := n 1) (g := gd "%p")]
      2 [0, 0, 0, 0, 1, 1, 1, 1])
    = some ([some 8], [some 7, some 0xdead], false) := by decide +kernel
-- an offset: the second word
example : outcome 2 1 (after [7, 9] [atomW (src := n 5) (addr := .sum "w" (.int 4))] 1 [0])
    = some ([some 7, some 14], [some 9], false) := by decide +kernel
-- through a register, with an offset: the third word
example : outcome 3 1 (after [7, 9, 11] [ins "mov" ["u64"] [r "%ptr", n 0x100004],
      atomW (src := n 5) (addr := .sum "%ptr" (.int 4))] 1 [0, 0])
    = some ([some 7, some 9, some 16], [some 11], false) := by decide +kernel
-- `.sem` and `.scope` change nothing of what is computed
example : outcome 1 1 (after [7]
      [atomW (mods := ["acq_rel", "sys", "global", "add", "u32"]) (src := n 5)] 1 [0])
    = some ([some 12], [some 7], false) := by decide +kernel

/-! #### Where the instruction is not defined -/

-- an address that is not a multiple of the size
example : stop (after [7] [atomW (src := n 5) (addr := .sum "w" (.int 2))] 1 [0])
    = some (.failed (.undefined (.fault .global (.misaligned 0x100002 4)))) := by decide +kernel
example : stop (after [7] [ins "atom" ["global", "add", "u64"]
      [r "%x", .brackets [.atom (.sum "w" (.int 12))], n 1]] 1 [0])
    = some (.failed (.undefined (.fault .global (.misaligned 0x10000c 8)))) := by decide +kernel
-- past the end of the variable
example : stop (after [7] [atomW (src := n 5) (addr := .sum "w" (.int 16))] 1 [0])
    = some (.failed (.undefined (.fault .global (.unmapped 0x100010 4)))) := by decide +kernel
-- an address that is not in global memory: where the window of constant memory is
example : stop (after [7] [ins "mov" ["u64"] [r "%ptr", n 0x10000],
      atomW (src := n 5) (addr := .ident "%ptr")] 1 [0, 0])
    = some (.failed (.undefined (.fault .global (.unmapped 0x10000 4)))) := by decide +kernel
-- an address register that was never written
example : stop (after [7] [atomW (src := n 5) (addr := .ident "%ptr")] 1 [0])
    = some (.failed (.undefined (.unwritten ⟨7, ⟨u64, 1⟩⟩))) := by decide +kernel
-- a thread that has exited does not step: the schedule is no behaviour (`Run.Behaves`),
-- and executing it stops
example : (stop (after [7] each 3 [0, 0, 0, 0, 0])).isSome = true := by decide +kernel

end PTX.Tests.Instructions.Atom
