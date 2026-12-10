module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `isspacep` (9.7.10.22)

What the decoder says, with an example for each case of `scripts/probes/instructions.sh`
under the same name; when each form is there; the test beside `cvta.to`; and kernels run by
the model, which `scripts/probes/isspacep.py` runs on the device under the same names
(`model: ...`), and the cases the model refuses, which the probe checks as deviations. The
kernels `model: windows`, `model: guards` and `model: beside cvta.to` are run an address or
a case at a time: each address or case of the kernel is formed and asked on its own, and a
run of the whole kernel in one `decide +kernel` took about 10 GB.
-/

namespace PTX.Tests.Instructions.Isspacep

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- `var+k`, also for a negative `k`. -/
def off (name : String) (k : Int) : Operand :=
  if 0 ≤ k then .atom (.sum name (.int k.toNat)) else .atom (.sum name (.un .neg (.int (-k).toNat)))

def isp (space : String) (p a : Operand) (g : Option Guard := none) : Stmt :=
  ins "isspacep" [space] [p, a] g

/-! ### Forms -/

-- isspacep-const
example : verdict (isp "const" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-global
example : verdict (isp "global" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-local
example : verdict (isp "local" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-shared
example : verdict (isp "shared" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-shared-cta
example : verdict (isp "shared::cta" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-shared-cluster
example : verdict (isp "shared::cluster" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-param
example : verdict (isp "param" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-param-entry
example : verdict (isp "param::entry" (r "%p") (r "%d")) = .accepted := by decide +kernel
-- isspacep-bits-register
example : verdict (isp "shared" (r "%p") (r "%bd")) = .accepted := by decide +kernel
-- isspacep-component
example : verdict (isp "global" (r "%p") (sel "%vd" 1)) = .accepted := by decide +kernel
-- isspacep-u32-local
example : verdict (isp "local" (r "%p") (r "%r")) = .accepted := by decide +kernel
-- isspacep-u32-shared
example : verdict (isp "shared" (r "%p") (r "%r")) = .accepted := by decide +kernel
-- isspacep-u32-shared-cta
example : verdict (isp "shared::cta" (r "%p") (r "%r")) = .accepted := by decide +kernel
-- isspacep-u32-shared-cluster
example : verdict (isp "shared::cluster" (r "%p") (r "%r")) = .accepted := by decide +kernel
-- isspacep-b32
example : verdict (isp "shared" (r "%p") (r "%br")) = .accepted := by decide +kernel
-- isspacep-s32
example : verdict (isp "local" (r "%p") (r "%s")) = .accepted := by decide +kernel
-- isspacep-u32-const: DEVICE: D33
example : verdict (isp "const" (r "%p") (r "%r")) = .undefined := by decide +kernel
-- isspacep-u32-global: DEVICE: D33
example : verdict (isp "global" (r "%p") (r "%r")) = .undefined := by decide +kernel
-- isspacep-u32-param: DEVICE: D33
example : verdict (isp "param" (r "%p") (r "%r")) = .undefined := by decide +kernel
-- isspacep-u32-param-entry: DEVICE: D33
example : verdict (isp "param::entry" (r "%p") (r "%br")) = .undefined := by decide +kernel
-- isspacep-guard
example : verdict (isp "global" (r "%p") (r "%d") (gd "%p2")) = .accepted := by decide +kernel
-- isspacep-guard-negated
example : verdict (isp "shared::cluster" (r "%p") (r "%d") (gd "%p2" true)) = .accepted := by
  decide +kernel
-- isspacep-guard-self
example : verdict (isp "param" (r "%p") (r "%d") (gd "%p")) = .accepted := by decide +kernel
-- isspacep-u16
example : verdict (isp "global" (r "%p") (r "%h")) = .invalid := by decide +kernel
-- isspacep-u8
example : verdict (isp "local" (r "%p") (r "%b")) = .invalid := by decide +kernel
-- isspacep-b128
example : verdict (isp "global" (r "%p") (r "%q")) = .invalid := by decide +kernel
-- isspacep-float-register
example : verdict (isp "global" (r "%p") (r "%fd")) = .invalid := by decide +kernel
-- isspacep-f32-register
example : verdict (isp "shared" (r "%p") (r "%f")) = .invalid := by decide +kernel
-- isspacep-predicate-source
example : verdict (isp "global" (r "%p") (r "%p2")) = .invalid := by decide +kernel
-- isspacep-negated-source
example : verdict (isp "global" (r "%p") (.atom (.not "%p2"))) = .invalid := by
  decide +kernel
-- isspacep-vector
example : verdict (isp "global" (r "%p") (r "%vd")) = .invalid := by decide +kernel
-- isspacep-special-register
example : verdict (isp "global" (r "%p") (r "%clock64")) = .invalid := by decide +kernel
-- isspacep-variable
example : verdict (isp "global" (r "%p") (r "g")) = .invalid := by decide +kernel
-- isspacep-shared-variable
example : verdict (isp "shared" (r "%p") (r "s")) = .invalid := by decide +kernel
-- isspacep-param-variable
example : verdict (isp "param" (r "%p") (r "pbuf")) = .invalid := by decide +kernel
-- isspacep-function
example : verdict (isp "global" (r "%p") (r "inc")) = .invalid := by decide +kernel
-- isspacep-kernel
example : verdict (isp "global" (r "%p") (r "k")) = .invalid := by decide +kernel
-- isspacep-address-operand
example : verdict (isp "global" (r "%p") (mem "%d")) = .invalid := by decide +kernel
-- isspacep-constant: an integer constant, read as a generic address of 64 bits
example : verdict (isp "global" (r "%p") (n 4096)) = .accepted := by decide +kernel
-- isspacep-constant-negative
example : verdict (isp "const" (r "%p") (neg 1)) = .accepted := by decide +kernel
-- isspacep-float-constant
example : verdict (isp "global" (r "%p") (.const (.f32Bits 0x3f800000))) = .invalid := by
  decide +kernel
-- isspacep-register-offset: STRICTER
example : verdict (isp "global" (r "%p") (off "%d" 4)) = .invalid := by decide +kernel
-- isspacep-variable-offset: STRICTER
example : verdict (isp "global" (r "%p") (off "g" 4)) = .invalid := by decide +kernel
-- isspacep-const-variable-offset: STRICTER
example : verdict (isp "const" (r "%p") (off "c" 4)) = .invalid := by decide +kernel
-- isspacep-array-element
example : verdict (isp "shared" (r "%p") (.index (.ident "s") (.imm (.int 2)))) = .invalid := by
  decide +kernel
-- isspacep-destination-u64
example : verdict (isp "global" (r "%d") (r "%d")) = .invalid := by decide +kernel
-- isspacep-destination-u32
example : verdict (isp "global" (r "%r") (r "%d")) = .invalid := by decide +kernel
-- isspacep-destination-component
example : verdict (isp "global" (sel "%vd" 0) (r "%d")) = .invalid := by decide +kernel
-- isspacep-destination-bucket
example : verdict (isp "global" (.atom .bucket) (r "%d")) = .invalid := by decide +kernel
-- isspacep-destination-negated
example : verdict (isp "global" (.atom (.not "%p2")) (r "%d")) = .invalid := by
  decide +kernel
-- isspacep-destination-pair
example : verdict (isp "global" (.alt (.ident "%p") (.ident "%p2")) (r "%d")) = .invalid := by
  decide +kernel
-- isspacep-three-operands
example : verdict (ins "isspacep" ["global"] [r "%p", r "%d", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-one-operand
example : verdict (ins "isspacep" ["global"] [r "%p"]) = .invalid := by decide +kernel

/-! ### Modifiers -/

-- isspacep-no-space
example : verdict (ins "isspacep" [] [r "%p", r "%d"]) = .invalid := by decide +kernel
-- isspacep-two-spaces
example : verdict (ins "isspacep" ["global", "shared"] [r "%p", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-space-twice
example : verdict (ins "isspacep" ["global", "global"] [r "%p", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-type
example : verdict (ins "isspacep" ["global", "u64"] [r "%p", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-type-first
example : verdict (ins "isspacep" ["u64", "global"] [r "%p", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-param-func
example : verdict (isp "param::func" (r "%p") (r "%d")) = .invalid := by decide +kernel
-- isspacep-global-cta
example : verdict (isp "global::cta" (r "%p") (r "%d")) = .invalid := by decide +kernel
-- isspacep-shared-cta-cluster
example : verdict (isp "shared::cta::cluster" (r "%p") (r "%d")) = .invalid := by
  decide +kernel
-- isspacep-generic
example : verdict (isp "generic" (r "%p") (r "%d")) = .invalid := by decide +kernel
-- isspacep-to
example : verdict (ins "isspacep" ["to", "global"] [r "%p", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-ftz
example : verdict (ins "isspacep" ["global", "ftz"] [r "%p", r "%d"]) = .invalid := by
  decide +kernel
-- isspacep-shared-cluster-sm80: TARGET: the decoder accepts it and names a feature, which
-- the feature table decides (below); isspacep-param-sm80 the same
example : verdict (isp "shared::cluster" (r "%p") (r "%d")) = .accepted := by decide +kernel

/-! In a module with `.address_size 32` every form is 32-bit addressing, which is not
defined; what is invalid stays invalid. -/

def in32 (i : Stmt) : Verdict :=
  verdictOn { modOf [kernel [reg u32 "%r", reg u64 "%d", reg pred "%p", i, ret]] with
              addressSize := some .a32 }

example : in32 (isp "shared" (r "%p") (r "%r")) = .undefined := by decide +kernel
example : in32 (isp "global" (r "%p") (r "%d")) = .undefined := by decide +kernel
example : in32 (isp "global" (r "%d") (r "%d")) = .invalid := by decide +kernel

/-! ### Availability

"Introduced in PTX ISA version 2.0", "`isspacep.const` introduced in PTX ISA version 3.1",
"`isspacep.param` introduced in PTX ISA version 7.7", "support for `::cta` and `::cluster`
sub-qualifiers introduced in PTX ISA version 7.8", "support for sub-qualifier `::entry` on
`.param` space introduced in PTX ISA version 8.3"; "`isspacep` requires `sm_20` or higher",
"`isspacep.param{::entry}` requires `sm_70` or higher", "sub-qualifier `::cta` requires
`sm_30` or higher", "sub-qualifier `::cluster` requires `sm_90` or higher". With the
feature table of the instruction set. -/

def validOn (version : Version) (sm : Nat) (space : String) : Bool :=
  (PTX.Instructions.checkModule
    (modOf [.func { kind := .entry, name := "k", params := [par u64 "n"],
                    body := some [reg u64 "%d", reg pred "%p", isp space (r "%p") (r "%d"), ret] }]
      version sm)).toOption.isSome

example : (validOn ⟨2, 0⟩ 20 "global", validOn ⟨1, 4⟩ 20 "global", validOn ⟨2, 0⟩ 13 "local",
    validOn ⟨3, 0⟩ 20 "const", validOn ⟨3, 1⟩ 20 "const") = (true, false, false, false, true) := by
  decide +kernel
example : (validOn ⟨7, 6⟩ 80 "param", validOn ⟨7, 7⟩ 70 "param", validOn ⟨7, 7⟩ 61 "param",
    validOn ⟨8, 2⟩ 80 "param::entry", validOn ⟨8, 3⟩ 80 "param::entry",
    validOn ⟨8, 3⟩ 61 "param::entry") = (false, true, false, false, true, false) := by decide +kernel
example : (validOn ⟨7, 7⟩ 80 "shared::cta", validOn ⟨7, 8⟩ 30 "shared::cta",
    validOn ⟨7, 8⟩ 20 "shared::cta", validOn ⟨7, 8⟩ 80 "shared::cluster",
    validOn ⟨7, 8⟩ 90 "shared::cluster", validOn ⟨7, 7⟩ 90 "shared::cluster",
    validOn ⟨2, 0⟩ 20 "shared") = (false, true, false, false, true, false, true) := by
  decide +kernel
example : (["const", "global", "local", "shared", "shared::cta", "shared::cluster", "param",
    "param::entry"].all fun s => validOn ⟨9, 2⟩ 120 s) = true := by decide +kernel

/-! ### The test and `cvta.to`

`Isspacep.holds_eq_isSome_fromGeneric`: `isspacep.space` is true exactly where
`Cvta.fromGeneric`, the conversion of `cvta.to.space`, has a result. A few values, on the
windows of the kernels below. -/

/-- The windows of the kernels, those of the device (`scripts/probes/isspacep.py`): the
`.const` window is the 64 bytes of `c`; the `.local` window 16 MB; the shared window 4 GB in
slices of 16 MB; the window of the kernel parameters the 8 bytes of `pbuf`; all above
`2^32`. -/
def iwindows : Windows where
  const   := ⟨0x700000000000, 64⟩
  «local» := ⟨0x700100000000, 0x1000000⟩
  shared  := ⟨0x700200000000, 0x100000000⟩
  param   := ⟨0x10000000000, 8⟩
  slice   := 0x1000000

example : iwindows.wellFormed 64 = true := by decide +kernel

open PTX.Instructions.Isspacep PTX.Instructions.Cvta in
example : ([Space.const, .global, .local, .shared, .cluster, .param].all fun s =>
    [0, 0x100000, 0x700000000000, 0x70000000003f, 0x700000000040, 0x700100000000,
     0x700100ffffff, 0x700200000000, 0x700201000000, 0x700300000000, 0x10000000000,
     0x10000000007, 0x10000000008].all fun g =>
      [0, 1].all fun rank => [1, 2].all fun n =>
        holds iwindows s rank n g == (fromGeneric iwindows s rank n g).isSome) = true := by
  decide +kernel

/-! ### Kernels

The kernels of `scripts/probes/isspacep.py`, under the same names, run by the model: a
module with arrays of 64 bytes `g` (`.global`), `c` (`.const`) and `s` (`.shared`), and a
kernel `k(pbuf)` with a `.local` array `l`; `pbuf` holds the address of a host buffer. A
kernel begins with

```
ld.param.u64 %buf, [pbuf]
mov.u32 %rk, %cluster_ctarank
cvt.u64.u32 %res, %rk
mul.lo.u64 %res, %res, 1024
add.u64 %res, %res, %buf
add.u64 %res, %res, 64                // the results of the CTA, in the host buffer
setp.ne.u64 %t, %buf, 0               // true
setp.eq.u64 %f, %buf, 0               // false
mov.u64 %z, 0
```

and stores its results with `st.global.u64 [%res+8i]`. The windows are `iwindows`; `g` is
at 0x100000, `c` at 0, `s` at 0x400 of its CTA's slice, `l` at 0x100 and the host buffer at
0x200000. The device's checks are relations between addresses, which hold here.

**The answer of one address** is a word, bit `i` for the spelling `i` of `spaces`, each
asked in turn:

```
mov.u64 %m, 0
isspacep.SPACE %p, SRC
selp.u64 %x, 2^i, 0, %p
or.b64 %m, %m, %x
``` -/

abbrev IForm := PTX.Instructions.Form

def spaces : List String :=
  ["const", "global", "local", "shared", "shared::cta", "shared::cluster", "param",
   "param::entry"]

def all8 : List Nat := List.range 8

def bufferAt : Nat := 0x200000
def slots : Nat := 128
def bufferBytes : Nat := 64 + 8 * slots * 2

def regs : List Stmt :=
  ["%buf", "%a", "%b", "%o", "%m", "%x", "%z", "%res"].map (reg u64 ·) ++
  [reg b64 "%bd", reg s64 "%sd", .decl { decl .reg u64 "%vd" with type := .data ⟨u64, 2⟩ },
   reg u32 "%rk", reg u32 "%r", reg s32 "%sr", reg pred "%p", reg pred "%t", reg pred "%f"]

def prologue : List Stmt :=
  [ins "ld" ["param", "u64"] [r "%buf", mem "pbuf"],
   ins "mov" ["u32"] [r "%rk", r "%cluster_ctarank"],
   ins "cvt" ["u64", "u32"] [r "%res", r "%rk"],
   ins "mul" ["lo", "u64"] [r "%res", r "%res", n (8 * slots)],
   ins "add" ["u64"] [r "%res", r "%res", r "%buf"],
   ins "add" ["u64"] [r "%res", r "%res", n 64],
   ins "setp" ["ne", "u64"] [r "%t", r "%buf", n 0],
   ins "setp" ["eq", "u64"] [r "%f", r "%buf", n 0],
   ins "mov" ["u64"] [r "%z", n 0]]

def at_ (name : String) (k : Nat) : Operand := .brackets [.atom (.sum name (.int k))]

/-- Store a register to result slot `i` of the CTA. -/
def out (i : Nat) (reg : String) : Stmt := ins "st" ["global", "u64"] [at_ "%res" (8 * i), r reg]

def g16 : VarDecl := { var .global b8 "g" [some 64] with align := some 16 }
def c16 : VarDecl := { var .const b8 "c" [some 64] (init := ints [1, 2, 3]) with align := some 16 }
def s16 : VarDecl := { var .shared b8 "s" [some 64] with align := some 16 }

def moduleFor (body : List Stmt) : Module :=
  modOf [.var g16, .var c16, .var s16,
         .func { kind := .entry, name := "k", params := [par u64 "pbuf"],
                 body := some ([.decl { var .local b8 "l" [some 64] with align := some 16 }] ++
                   regs ++ prologue ++ body ++ [ret]) }]

def kernelVars (m : LModule IForm) : List LVar := (m.funcs.getLast?.map (·.vars)).getD []

def launch (w : Windows) (m : LModule IForm) (ctas : Nat) (clustered : Bool) : Launch :=
  { entry := 0, grid := ⟨ctas, 1, 1⟩, block := ⟨1, 1, 1⟩,
    cluster := if clustered then some ⟨ctas, 1, 1⟩ else none,
    layout := { windows := w,
                vars := [some ⟨0x100000, 64⟩, some ⟨0, 64⟩, some ⟨0x400, 64⟩],
                funcVars := m.funcs.map fun f => f.vars.map fun _ => none,
                funcs := [0x80000000] },
    params := (kernelVars m).map fun v => if v.name == "pbuf" then some ⟨0, 8⟩ else none }

def start (w : Windows) (m : LModule IForm) (ctas : Nat) (clustered : Bool) : Option Start :=
  ((launch w m ctas clustered).layout.image m).bind fun img =>
    (img.global.alloc (Region.zeros bufferAt bufferBytes)).map fun global =>
      { args := [((List.range 8).map fun i => BitVec.ofNat 8 (bufferAt / 2 ^ (8 * i))).toArray],
        global, const := img.const,
        shared := (List.range ctas).map fun c =>
          [Region.zeros ((if clustered then c else 0) * 0x1000000 + 0x400) 64],
        frames := List.replicate ctas
          [(kernelVars m).map fun v =>
            if v.name == "l" then some (Region.zeros 0x100 64) else none] }

def world (w : Windows) (body : List Stmt) (ctas : Nat) (clustered : Bool) :
    Option (LModule IForm × Machine) :=
  (link PTX.Instructions.decoder (moduleFor body)).toOption.bind fun m =>
    ((start w m ctas clustered).bind (Machine.init m (launch w m ctas clustered))).map (m, ·)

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
def runOn (w : Windows) (body : List Stmt) (k : Nat) (ctas : Nat := 1) (clustered : Bool := false) :
    Option (Stop ⊕ List (List Nat)) :=
  (world w body ctas clustered).map fun (m, M) =>
    match drive m ((List.range ctas).map (⟨·, 0⟩)) 2000 0 ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s =>
      .inr ((List.range ctas).map fun c => (List.range k).map fun i =>
        ((s.machine.global.load (bufferAt + 64 + 8 * slots * c + 8 * i) 8).toOption.map
          BitVec.toNat).getD 0)

def run (body : List Stmt) (k : Nat) (ctas : Nat := 1) (clustered : Bool := false) :
    Option (Stop ⊕ List (List Nat)) :=
  runOn iwindows body k ctas clustered

/-- Why a run stopped, if it did. -/
def stopsOn (w : Windows) (body : List Stmt) (ctas : Nat := 1) (clustered : Bool := false) :
    Option Stop :=
  (runOn w body 0 ctas clustered).bind fun
    | .inl e => some e
    | .inr _ => none

def stops (body : List Stmt) (ctas : Nat := 1) (clustered : Bool := false) : Option Stop :=
  stopsOn iwindows body ctas clustered

/-- The answers of the spellings `spells` for the address in `src`, packed into `%m`. -/
def mask (src : Operand) (spells : List Nat := all8) : List Stmt :=
  [ins "mov" ["u64"] [r "%m", n 0]] ++ spells.flatMap fun i =>
    [isp (spaces.getD i "") (r "%p") src, ins "selp" ["u64"] [r "%x", n (2 ^ i), n 0, r "%p"],
     ins "or" ["b64"] [r "%m", r "%m", r "%x"]]

/-- The answers by the class of the address, as the section has them. -/
def CONST : Nat := 1
def GLOBAL : Nat := 2
def LOCAL : Nat := 4
def OWN : Nat := 8 + 16 + 32
def OTHER : Nat := 32
def PARAM : Nat := 2 + 64 + 128

/-- The bits of `m` of the spellings `spells`. -/
def only (m : Nat) (spells : List Nat) : Nat :=
  spells.foldl (fun acc i => acc + (m / 2 ^ i % 2) * 2 ^ i) 0

def addU (k : Nat) : Stmt := ins "add" ["u64"] [r "%a", r "%a", n k]
def subU (k : Nat) : Stmt := ins "add" ["u64"] [r "%a", r "%a", neg k]
def cvta (space : String) (d a : Operand) : Stmt := ins "cvta" [space, "u64"] [d, a]

/-- The first byte of the CTA's shared memory: the generic address of `s` with the low 24
bits cleared. -/
def slice0 : List Stmt :=
  [cvta "shared" (r "%a") (r "s"), ins "and" ["b64"] [r "%a", r "%a", neg 16777216]]
def local0 : List Stmt := [cvta "local" (r "%a") (r "%z")]

/-! #### The windows

Each address, as the kernel forms it in `%a`, with the spellings asked and its class. -/

def addresses : List (List Stmt × List Nat × Nat) :=
  [([ins "mov" ["u64"] [r "%a", n 0]], all8, GLOBAL),                    -- 0
   ([cvta "const" (r "%a") (r "c")], all8, CONST),                        -- c
   ([cvta "const" (r "%a") (off "c" 63)], all8, CONST),                   -- c+63
   ([cvta "const" (r "%a") (r "c"), subU 1], all8, GLOBAL),               -- c-1
   ([cvta "const" (r "%a") (r "c"), addU 64], all8, GLOBAL),              -- c+64
   ([cvta "global" (r "%a") (r "g")], all8, GLOBAL),                      -- g
   ([cvta "global" (r "%a") (off "g" 63)], all8, GLOBAL),                 -- g+63
   ([ins "mov" ["u64"] [r "%a", r "%buf"]], all8, GLOBAL),                -- the host pointer
   (local0, all8, LOCAL),                                                 -- the local window
   (local0 ++ [addU 16777215], all8, LOCAL),
   (local0 ++ [subU 1], all8, GLOBAL),
   (local0 ++ [addU 16777216], all8, GLOBAL),
   ([cvta "local" (r "%a") (r "l")], all8, LOCAL),                        -- l
   ([cvta "local" (r "%a") (off "l" 63)], all8, LOCAL),                   -- l+63
   (slice0, all8, OWN),                                                   -- the CTA's shared memory
   (slice0 ++ [addU 16777215], all8, OWN),
   (slice0 ++ [subU 1], all8, GLOBAL),
   (slice0 ++ [addU 16777216], [0, 1, 2, 3, 4, 6, 7], 0),                 -- the next slice
   (slice0 ++ [addU 4294967296], all8, GLOBAL),                           -- past the shared window
   ([cvta "shared" (r "%a") (r "s")], all8, OWN),                         -- s
   ([cvta "shared" (r "%a") (off "s" 63)], all8, OWN),                    -- s+63
   ([cvta "param" (r "%a") (r "pbuf")], all8, PARAM),                     -- pbuf
   ([cvta "param" (r "%a") (off "pbuf" 7)], all8, PARAM),                 -- pbuf+7
   ([cvta "param" (r "%a") (r "pbuf"), subU 1], all8, GLOBAL),            -- pbuf-1
   ([cvta "param" (r "%a") (r "pbuf"), addU 9], all8, GLOBAL),            -- pbuf+9
   ([cvta "shared" (r "%a") (r "s"), addU 64], all8, OWN)]                -- s+64, in no variable

def windowsKernel : List Stmt :=
  addresses.zipIdx.flatMap fun ((code, spells, _), i) => code ++ mask (r "%a") spells ++ [out i "%m"]


/-- Address `i` of the kernel, run on its own: what it stores to its slot, as the first. -/
def windowsAt (i : Nat) : Bool :=
  match addresses[i]? with
  | some (code, spells, want) =>
    run (code ++ mask (r "%a") spells ++ [out 0 "%m"]) 1 == some (.inr [[only want spells]])
  | none => false

/-! `model: windows`, an address at a time (each address of the kernel is formed and asked
on its own, so a run of the whole kernel is these runs one after the other): -/

example : windowsAt 0 = true := by decide +kernel
example : windowsAt 1 = true := by decide +kernel
example : windowsAt 2 = true := by decide +kernel
example : windowsAt 3 = true := by decide +kernel
example : windowsAt 4 = true := by decide +kernel
example : windowsAt 5 = true := by decide +kernel
example : windowsAt 6 = true := by decide +kernel
example : windowsAt 7 = true := by decide +kernel
example : windowsAt 8 = true := by decide +kernel
example : windowsAt 9 = true := by decide +kernel
example : windowsAt 10 = true := by decide +kernel
example : windowsAt 11 = true := by decide +kernel
example : windowsAt 12 = true := by decide +kernel
example : windowsAt 13 = true := by decide +kernel
example : windowsAt 14 = true := by decide +kernel
example : windowsAt 15 = true := by decide +kernel
example : windowsAt 16 = true := by decide +kernel
example : windowsAt 17 = true := by decide +kernel
example : windowsAt 18 = true := by decide +kernel
example : windowsAt 19 = true := by decide +kernel
example : windowsAt 20 = true := by decide +kernel
example : windowsAt 21 = true := by decide +kernel
example : windowsAt 22 = true := by decide +kernel
example : windowsAt 23 = true := by decide +kernel
example : windowsAt 24 = true := by decide +kernel
example : windowsAt 25 = true := by decide +kernel

/-! #### Other source registers

```
cvta.shared.u64 %bd, s          // .b64
cvta.param.u64 %sd, pbuf        // .s64
cvta.local.u64 %a, l
mov.u64 %vd.x, 0
mov.u64 %vd.y, %a               // a component, and the other one
``` -/

def operandsKernel : List Stmt :=
  [cvta "shared" (r "%bd") (r "s")] ++ mask (r "%bd") ++ [out 0 "%m"] ++
  [cvta "param" (r "%sd") (r "pbuf")] ++ mask (r "%sd") ++ [out 1 "%m"] ++
  [cvta "local" (r "%a") (r "l"), ins "mov" ["u64"] [sel "%vd" 0, n 0],
   ins "mov" ["u64"] [sel "%vd" 1, r "%a"]] ++
  mask (sel "%vd" 1) ++ [out 2 "%m"] ++ mask (sel "%vd" 0) ++ [out 3 "%m"]

-- `model: operands`
example : run operandsKernel 4 = some (.inr [[OWN, PARAM, LOCAL, GLOBAL]]) := by decide +kernel

/-! #### An integer constant as the source

`0` and `4096`, in no window: `.global` only. -/

-- `model: constants`
example : run (mask (n 0) ++ [out 0 "%m"] ++ mask (n 4096) ++ [out 1 "%m"]) 2 =
    some (.inr [[GLOBAL, GLOBAL]]) := by decide +kernel
-- other constants, by the model only: the first byte of the `.const` window, and the last
-- byte of the CTA's shared memory (rank 0)
example : run (mask (n 0x700000000000) ++ [out 0 "%m"] ++ mask (n 0x700200ffffff) ++
    [out 1 "%m"]) 2 = some (.inr [[CONST, OWN]]) := by decide +kernel

/-! #### A `.u32` source

For `.local` and the shared spellings (bits 2 to 5): the low 32 bits of the generic
addresses of `l`, `s`, `c` and `pbuf`, and 0, 1 and `2^32 - 1`, then a `.s32` register with
the low 32 bits of that of `s`. Zero-extended (6.4.1), none is in a window, which all lie
above `2^32`. -/

def u32Sources : List (List Stmt) :=
  [[cvta "local" (r "%a") (r "l"), ins "cvt" ["u32", "u64"] [r "%r", r "%a"]],
   [cvta "shared" (r "%a") (r "s"), ins "cvt" ["u32", "u64"] [r "%r", r "%a"]],
   [cvta "const" (r "%a") (r "c"), ins "cvt" ["u32", "u64"] [r "%r", r "%a"]],
   [cvta "param" (r "%a") (r "pbuf"), ins "cvt" ["u32", "u64"] [r "%r", r "%a"]],
   [ins "mov" ["u32"] [r "%r", n 0]], [ins "mov" ["u32"] [r "%r", n 1]],
   [ins "mov" ["u32"] [r "%r", n 4294967295]]]

def u32Kernel : List Stmt :=
  u32Sources.zipIdx.flatMap (fun (code, i) => code ++ mask (r "%r") [2, 3, 4, 5] ++ [out i "%m"]) ++
  [cvta "shared" (r "%a") (r "s"), ins "cvt" ["u32", "u64"] [r "%r", r "%a"],
   ins "mov" ["b32"] [r "%sr", r "%r"]] ++ mask (r "%sr") [2, 3, 4, 5] ++ [out 7 "%m"]

-- `model: u32`
example : run u32Kernel 8 = some (.inr [List.replicate 8 0]) := by decide +kernel

/-! #### Guards

For each spelling an address inside its window and one outside, each case with the
destination first set to the complement of the answer; the bits of a word: `@%t`, `@%f`,
`@!%f`, `@!%t`, then `@%p isspacep %p` with `%p` false and with it true, and `@!%p isspacep
%p` with `%p` true and with it false. -/

def inside (sp : String) : Stmt :=
  if sp == "const" then cvta "const" (r "%a") (r "c")
  else if sp == "global" then cvta "global" (r "%a") (r "g")
  else if sp == "local" then cvta "local" (r "%a") (r "l")
  else if sp == "param" || sp == "param::entry" then cvta "param" (r "%a") (r "pbuf")
  else cvta "shared" (r "%a") (r "s")

def outside (sp : String) : Stmt :=
  if sp == "global" then cvta "const" (r "%a") (r "c") else cvta "global" (r "%a") (r "g")

def setpTo (v : Bool) : Stmt :=
  ins "setp" [if v then "ne" else "eq", "u64"] [r "%p", r "%buf", n 0]

def bitOf (k : Nat) : List Stmt :=
  [ins "selp" ["u64"] [r "%x", n (2 ^ k), n 0, r "%p"], ins "or" ["b64"] [r "%m", r "%m", r "%x"]]

def guardCase (sp : String) (inWindow : Bool) : List Stmt :=
  [if inWindow then inside sp else outside sp, ins "mov" ["u64"] [r "%m", n 0]] ++
  ([gd "%t", gd "%f", gd "%f" true, gd "%t" true].zipIdx.flatMap fun (g, k) =>
    [setpTo !inWindow, isp sp (r "%p") (r "%a") g] ++ bitOf k) ++
  ([(gd "%p", false), (gd "%p", true), (gd "%p" true, true), (gd "%p" true, false)].zipIdx.flatMap
    fun ((g, s), k) => [setpTo s, isp sp (r "%p") (r "%a") g] ++ bitOf (4 + k))

def guardCases : List (String × Bool) := spaces.flatMap fun sp => [(sp, true), (sp, false)]

def guardsKernel : List Stmt :=
  guardCases.zipIdx.flatMap fun ((sp, b), i) => guardCase sp b ++ [out i "%m"]

def guardWant (inWindow : Bool) : Nat :=
  let e := if inWindow then 1 else 0
  e + (1 - e) * 2 + e * 4 + (1 - e) * 8 + e * 32 + 64 + e * 128

/-- Case `i` of the kernel, run on its own. -/
def guardsAt (i : Nat) : Bool :=
  match guardCases[i]? with
  | some (sp, b) => run (guardCase sp b ++ [out 0 "%m"]) 1 == some (.inr [[guardWant b]])
  | none => false

/-! `model: guards`, a case at a time: -/

example : guardsAt 0 = true := by decide +kernel
example : guardsAt 1 = true := by decide +kernel
example : guardsAt 2 = true := by decide +kernel
example : guardsAt 3 = true := by decide +kernel
example : guardsAt 4 = true := by decide +kernel
example : guardsAt 5 = true := by decide +kernel
example : guardsAt 6 = true := by decide +kernel
example : guardsAt 7 = true := by decide +kernel
example : guardsAt 8 = true := by decide +kernel
example : guardsAt 9 = true := by decide +kernel
example : guardsAt 10 = true := by decide +kernel
example : guardsAt 11 = true := by decide +kernel
example : guardsAt 12 = true := by decide +kernel
example : guardsAt 13 = true := by decide +kernel
example : guardsAt 14 = true := by decide +kernel
example : guardsAt 15 = true := by decide +kernel

/-! #### Beside `cvta.to`

For each spelling, at the first and last byte of its window (for `.global`: `g`, the host
pointer and `pbuf`), `isspacep` is true, and `cvta.to` and back gives the address again:

```
isspacep.SPACE %p, %a
selp.u64 %m, 1, 0, %p
cvta.to.SPACE.u64 %o, %a
cvta.SPACE.u64 %b, %o
sub.u64 %b, %b, %a                  // 0
``` -/

def sides : List (String × List Stmt) :=
  [("const", [cvta "const" (r "%a") (r "c")]), ("const", [cvta "const" (r "%a") (off "c" 63)]),
   ("global", [cvta "global" (r "%a") (r "g")]), ("global", [ins "mov" ["u64"] [r "%a", r "%buf"]]),
   ("global", [cvta "param" (r "%a") (r "pbuf")]),
   ("local", local0), ("local", local0 ++ [addU 16777215]),
   ("shared", slice0), ("shared", slice0 ++ [addU 16777215]),
   ("shared::cta", slice0), ("shared::cta", slice0 ++ [addU 16777215]),
   ("shared::cluster", slice0), ("shared::cluster", slice0 ++ [addU 16777215]),
   ("param", [cvta "param" (r "%a") (r "pbuf")]), ("param", [cvta "param" (r "%a") (off "pbuf" 7)]),
   ("param::entry", [cvta "param" (r "%a") (r "pbuf")]),
   ("param::entry", [cvta "param" (r "%a") (off "pbuf" 7)])]

def sideKernel : List Stmt :=
  sides.zipIdx.flatMap fun ((sp, code), i) =>
    code ++ [isp sp (r "%p") (r "%a"), ins "selp" ["u64"] [r "%m", n 1, n 0, r "%p"],
             ins "cvta" ["to", sp, "u64"] [r "%o", r "%a"], cvta sp (r "%b") (r "%o"),
             ins "sub" ["u64"] [r "%b", r "%b", r "%a"], out (2 * i) "%m", out (2 * i + 1) "%b"]

/-- Case `i` of the kernel, run on its own: the answer, and the address after the round
trip minus the address. -/
def sideAt (i : Nat) : Bool :=
  match sides[i]? with
  | some (sp, code) =>
    run (code ++ [isp sp (r "%p") (r "%a"), ins "selp" ["u64"] [r "%m", n 1, n 0, r "%p"],
         ins "cvta" ["to", sp, "u64"] [r "%o", r "%a"], cvta sp (r "%b") (r "%o"),
         ins "sub" ["u64"] [r "%b", r "%b", r "%a"], out 0 "%m", out 1 "%b"]) 2 ==
      some (.inr [[1, 0]])
  | none => false

/-! `model: beside cvta.to`, a case at a time: -/

example : sideAt 0 = true := by decide +kernel
example : sideAt 1 = true := by decide +kernel
example : sideAt 2 = true := by decide +kernel
example : sideAt 3 = true := by decide +kernel
example : sideAt 4 = true := by decide +kernel
example : sideAt 5 = true := by decide +kernel
example : sideAt 6 = true := by decide +kernel
example : sideAt 7 = true := by decide +kernel
example : sideAt 8 = true := by decide +kernel
example : sideAt 9 = true := by decide +kernel
example : sideAt 10 = true := by decide +kernel
example : sideAt 11 = true := by decide +kernel
example : sideAt 12 = true := by decide +kernel
example : sideAt 13 = true := by decide +kernel
example : sideAt 14 = true := by decide +kernel
example : sideAt 15 = true := by decide +kernel
example : sideAt 16 = true := by decide +kernel

/-! Where `isspacep` is false, `cvta.to` has no result (the section: undefined), as
`holds_eq_isSome_fromGeneric` says: -/

def undefinedTo : Stop :=
  .failed (.undefined (.violated "cvta.to: a generic address outside the window of the state space"))

example : stops [cvta "const" (r "%a") (r "c"), addU 64,
    ins "cvta" ["to", "const", "u64"] [r "%o", r "%a"]] = some undefinedTo := by decide +kernel
example : stops (slice0 ++ [addU 16777216, ins "cvta" ["to", "shared::cta", "u64"] [r "%o", r "%a"]]) =
    some undefinedTo := by decide +kernel
example : stops [cvta "param" (r "%a") (r "pbuf"), addU 9,
    ins "cvta" ["to", "param", "u64"] [r "%o", r "%a"]] = some undefinedTo := by decide +kernel

/-! **Where `cvta` refuses and `isspacep` answers.** `cvta.to.param` of an address in the
window of the kernel parameters but outside the first element of every kernel parameter is
refused (`Cvta.paramReason`: a program cannot tell such an address from one in a later
element of an array parameter), while `isspacep.param` is about the window and answers 1.
On the windows of `cvta`'s kernels, whose parameter window is 4 KB with `pbuf` at its
start: -/

def bigParam : Windows := { iwindows with param := ⟨0x10000000000, 0x1000⟩ }

example : runOn bigParam ([cvta "param" (r "%a") (r "pbuf"), addU 8] ++ mask (r "%a") [1, 6, 7] ++
    [out 0 "%m"]) 1 = some (.inr [[PARAM]]) := by decide +kernel
example : stopsOn bigParam [cvta "param" (r "%a") (r "pbuf"), addU 8,
    ins "cvta" ["to", "param", "u64"] [r "%o", r "%a"]] =
    some (.failed (.unsupported PTX.Instructions.Cvta.paramReason)) := by decide +kernel

/-! #### Two CTAs in a cluster

For each CTA: the first and last byte of its own shared memory, `s`, and the same of the
other's (16 MB after for rank 0, before for rank 1), asked with `.global` and the three
shared spellings (bits 1, 3, 4, 5). -/

def otherSlice : List Stmt :=
  [ins "setp" ["eq", "u32"] [r "%p", r "%rk", n 0], ins "mov" ["u64"] [r "%o", neg 16777216],
   ins "mov" ["u64"] [r "%o", n 16777216] (gd "%p")]

def clusterAddresses : List (List Stmt × Nat) :=
  [(slice0, OWN), (slice0 ++ [addU 16777215], OWN), ([cvta "shared" (r "%a") (r "s")], OWN),
   (slice0 ++ otherSlice ++ [ins "add" ["u64"] [r "%a", r "%a", r "%o"]], OTHER),
   (slice0 ++ otherSlice ++ [ins "add" ["u64"] [r "%a", r "%a", r "%o"], addU 16777215], OTHER),
   ([cvta "shared" (r "%a") (r "s")] ++ otherSlice ++ [ins "add" ["u64"] [r "%a", r "%a", r "%o"]],
    OTHER)]

def clusterKernel : List Stmt :=
  clusterAddresses.zipIdx.flatMap fun ((code, _), i) =>
    code ++ mask (r "%a") [1, 3, 4, 5] ++ [out i "%m"]

-- `model: cluster`
example : run clusterKernel 6 2 true =
    some (.inr [clusterAddresses.map fun (_, w) => only w [1, 3, 4, 5],
               clusterAddresses.map fun (_, w) => only w [1, 3, 4, 5]]) := by decide +kernel

/-! #### What the model refuses (`docs/deviations.md`)

D32: `.shared::cluster` of an address of the shared window outside the shared memory of
the CTAs of the cluster: the next slice without a cluster, the last byte of the shared
window, and the slice of rank 2 in a cluster of two (`device: D32 ...`). -/

def clusterRefused : Stop := .failed (.unsupported PTX.Instructions.Isspacep.clusterReason)

example : stops (slice0 ++ [addU 16777216] ++ mask (r "%a") [5]) = some clusterRefused := by
  decide +kernel
example : stops (slice0 ++ [addU 4294967295] ++ mask (r "%a") [5]) = some clusterRefused := by
  decide +kernel
example : stops (slice0 ++ [ins "setp" ["eq", "u32"] [r "%p", r "%rk", n 0],
    ins "mov" ["u64"] [r "%o", n 16777216], ins "mov" ["u64"] [r "%o", n 33554432] (gd "%p"),
    ins "add" ["u64"] [r "%a", r "%a", r "%o"]] ++ mask (r "%a") [5]) 2 true =
    some clusterRefused := by decide +kernel
-- the other spellings of those addresses are defined (`model: windows`, the next slice)
example : run (slice0 ++ [addU 4294967295] ++ mask (r "%a") [1, 3, 4] ++ [out 0 "%m"]) 1 =
    some (.inr [[0]]) := by decide +kernel

/-! D33: a `.u32` source with `.const`, `.global` and `.param` is refused by the decoder
(`isspacep-u32-const` and the others above). -/

end PTX.Tests.Instructions.Isspacep
