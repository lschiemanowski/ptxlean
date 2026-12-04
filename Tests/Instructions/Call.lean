module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `call`

What the decoder of `PTXLean/Instructions/Call.lean` and the rules of
`PTXLean/Instructions/Calls.lean` say, with one example for each probe on `call` of
`scripts/probes/instructions.sh`, under the same name (`Tests/Instructions/Common.lean`
says how to read them, and has the functions that are called); and kernels with calls,
stepped with the instruction set.
-/

namespace PTX.Tests.Instructions.Call

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions


/-! ### Call: forms -/

-- call-reg
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-uni: without a guard `.uni` promises nothing
example : verdictOf
    [ins "call" ["uni"] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-guarded
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"]] (gd "%p")]
    = .accepted := by decide +kernel
-- call-guarded-uni: PART
example : verdictOf
    [ins "call" ["uni"] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"]] (gd "%p")]
    = .undefined := by decide +kernel
-- call-guarded-uni-return-type: COARSE: a call that is not defined is not held against the
-- signature of its function; the rules around calls look at the calls that are decoded
example : verdictOf
    [ins "call" ["uni"] [.parens [.ident "%f"], r "inc", .parens [.ident "%r", .ident "%r2"]] (gd "%p")]
    = .undefined := by decide +kernel
-- call-guarded-uni-arguments: COARSE
example : verdictOf
    [ins "call" ["uni"] [.parens [.ident "%r"], r "inc", .parens [.ident "%r"]] (gd "%p")]
    = .undefined := by decide +kernel
-- call-uni-twice: STRICTER
example : verdictOf
    [ins "call" ["uni", "uni"] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-type
example : verdictOf
    [ins "call" ["u32"] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-no-args
example : verdictOf [ins "call" [] [r "nop"]] = .accepted := by decide +kernel
-- call-empty-parens
example : verdictOf [ins "call" [] [r "nop", .parens []]] = .accepted := by decide +kernel
-- call-empty-ret-parens
example : verdictOf
    [ins "call" [] [.parens [], r "nop", .parens []]]
    = .accepted := by decide +kernel
-- call-no-ret
example : verdictOf
    [ins "call" [] [r "noret", .parens [.ident "%r"]]]
    = .accepted := by decide +kernel
-- call-no-parens
example : verdictOf
    [ins "call" [] [r "%r", r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-three-lists
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r2"], .parens [.ident "%r"]]]
    = .invalid := by decide +kernel
-- call-label
example : verdictOf [L "L", ins "call" [] [r "L"]] = .invalid := by decide +kernel
-- call-register-target
example : verdictOf [ins "call" [] [r "%d"]] = .invalid := by decide +kernel
-- call-unknown: rejected in linking
example : verdictOf [ins "call" [] [r "zzz"]] = .unlinked := by decide +kernel
/-! ### Indirect calls -/

/-- `call (%r), reg, (%r, %r2), what`, after the statements `pre`. -/
def icall (reg what : String) (pre : List Stmt := [.callTargets "T" ["inc"]])
    (args : List Atom := [.ident "%r", .ident "%r2"]) (rets : List Atom := [.ident "%r"])
    (mods : List String := []) (guard : Option Guard := none) : List Stmt :=
  pre ++ [ins "call" mods [.parens rets, r reg, .parens args, r what] guard]

/-- A `.callprototype` with the signature of `inc`, with `.param` or `.reg` parameters. -/
def protoP : Stmt := .callPrototype "P" [par u32 "_"] [par u32 "_", par u32 "_"]
def protoR : Stmt := .callPrototype "P" [preg u32 "_"] [preg u32 "_", preg u32 "_"]

/-- A call table `tb` in the given state space, with these elements. -/
def callTable (space : StateSpace) (items : List InitItem) : Stmt :=
  .decl { var space u64 "tb" [some 2] with init := [.open] ++ items ++ [.close] }

def fref (name : String) : InitItem := .value (.addr name (.int 0))

-- call-indirect-targets
example : verdictOf (icall "%d" "T") = .accepted := by decide +kernel
-- call-indirect-b64
example : verdictOf (icall "%bd" "T") = .accepted := by decide +kernel
-- call-indirect-u32-register: PART: `ptxas` takes a 32-bit register under 64-bit addressing
example : verdictOf (icall "%r2" "T") = .undefined := by decide +kernel
-- call-indirect-float-register
example : verdictOf (icall "%fd" "T") = .invalid := by decide +kernel
-- call-indirect-pred-register
example : verdictOf (icall "%p" "T") = .invalid := by decide +kernel
-- call-indirect-no-list
example : verdictOf [ins "call" [] [.parens [.ident "%r"], r "%d", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-indirect-function-with-list
example : verdictOf (icall "inc" "T") = .invalid := by decide +kernel
-- call-indirect-mixed-list: every function of the list must match the call
example : verdictOf (icall "%d" "T" [.callTargets "T" ["inc", "wide"]]) = .invalid := by
  decide +kernel
-- call-indirect-args-mismatch
example : verdictOf (icall "%d" "T" (args := [.ident "%r"])) = .invalid := by decide +kernel
-- call-indirect-type-mismatch
example : verdictOf (icall "%d" "T" (rets := [.ident "%d"])) = .invalid := by decide +kernel
-- call-indirect-no-args
example : verdictOf [.callTargets "T" ["nop"], ins "call" [] [r "%d", r "T"]] = .accepted := by
  decide +kernel
-- call-indirect-empty-args
example : verdictOf [.callTargets "T" ["nop"], ins "call" [] [r "%d", .parens [], r "T"]]
    = .accepted := by decide +kernel
-- call-indirect-uni: PART. `.uni` promises that every thread has the same target, and
-- the register of each thread says what it calls.
example : verdictOf (icall "%d" "T" (mods := ["uni"])) = .undefined := by decide +kernel
-- call-indirect-guarded
example : verdictOf (icall "%d" "T" (guard := gd "%p")) = .accepted := by decide +kernel
-- call-indirect-guarded-uni: PART
example : verdictOf (icall "%d" "T" (mods := ["uni"]) (guard := gd "%p")) = .undefined := by
  decide +kernel
-- call-indirect-prototype
example : verdictOf (icall "%d" "P" [protoP]) = .accepted := by decide +kernel
-- call-indirect-prototype-reg
example : verdictOf (icall "%d" "P" [protoR]) = .accepted := by decide +kernel
-- call-indirect-prototype-args-mismatch
example : verdictOf (icall "%d" "P" [protoP] (args := [.ident "%r"])) = .invalid := by
  decide +kernel
-- call-indirect-prototype-type-mismatch
example : verdictOf (icall "%d" "P" [protoP] (rets := [.ident "%d"])) = .invalid := by
  decide +kernel
-- call-indirect-table
example : verdictOf (icall "%d" "tb" [callTable .global [fref "inc", fref "inc"]]) = .accepted := by
  decide +kernel
-- call-indirect-table-const
example : verdictOf (icall "%d" "tb" [callTable .const [fref "inc", fref "inc"]]) = .accepted := by
  decide +kernel
-- call-indirect-table-short: fewer names than elements, as in the example of the spec
example : verdictOf (icall "%d" "tb" [callTable .global [fref "inc"]]) = .accepted := by
  decide +kernel
-- call-indirect-table-plain: an array of numbers is no call table
example : verdictOf (icall "%d" "tb" [callTable .global [val (.int 1), val (.int 2)]]) = .invalid := by
  decide +kernel
-- call-indirect-table-mixed
example : verdictOf (icall "%d" "tb" [callTable .global [fref "inc", val (.int 7)]]) = .invalid := by
  decide +kernel
-- call-indirect-table-args-mismatch
example : verdictOf (icall "%d" "tb" [callTable .global [fref "inc", fref "inc"]] (args := [.ident "%r"]))
    = .invalid := by decide +kernel
-- call-indirect-table-mixed-functions
example : verdictOf (icall "%d" "tb" [callTable .global [fref "inc", fref "wide"]]) = .invalid := by
  decide +kernel
-- call-indirect-table-one
example : verdictOf
    [.decl { var .global u64 "tb" [some 1] with init := [.open, fref "nop", .close] },
     ins "call" [] [r "%d", r "tb"]] = .accepted := by decide +kernel
-- call-indirect-table-unsized
example : verdictOf
    [.decl { var .global u64 "tb" [none] with init := [.open, fref "nop", fref "nop", .close] },
     ins "call" [] [r "%d", r "tb"]] = .accepted := by decide +kernel
-- call-indirect-table-scalar: a variable that is not an array is no call table
example : verdictOf
    [.decl { var .global u64 "tb" [] with init := [fref "nop"] },
     ins "call" [] [r "%d", r "tb"]] = .invalid := by decide +kernel
-- call-indirect-table-2d: nor is an array of arrays
example : verdictOf
    [.decl { var .global u64 "tb" [some 2, some 2] with
               init := [.open, .open, fref "nop", fref "nop", .close,
                        .open, fref "nop", fref "nop", .close, .close] },
     ins "call" [] [r "%d", r "tb"]] = .invalid := by decide +kernel

/-! The functions of a list have one signature. The constant `1` is an argument for the
`.u32` parameter of `noret` and for the `.u64` parameter of `noret64`, so that every
function matches the call does not say it. -/

-- call-indirect-list-signatures: STRICTER
example : verdictOf
    [.callTargets "T" ["noret", "noret64"],
     ins "call" [] [r "%d", .parens [.imm (.int 1)], r "T"]] = .invalid := by decide +kernel
-- call-indirect-list-signatures-unused: STRICTER. The rule is on the directive.
example : verdictOf [.callTargets "T" ["noret", "noret64"]] = .invalid := by decide +kernel
-- call-indirect-list-constant
example : verdictOf
    [.callTargets "T" ["noret", "noret"],
     ins "call" [] [r "%d", .parens [.imm (.int 1)], r "T"]] = .accepted := by decide +kernel
-- call-indirect-table-signatures: STRICTER
example : verdictOf
    [.decl { var .global u64 "tb" [some 2] with
               init := [.open, fref "noret", fref "noret64", .close] },
     ins "call" [] [r "%d", .parens [.imm (.int 1)], r "tb"]] = .invalid := by decide +kernel
-- call-indirect-prototype-constant: which function is called is found when it runs
example : verdictOf
    [.callPrototype "P" [] [preg u64 "_"],
     ins "call" [] [r "%d", .parens [.imm (.int 1)], r "P"]] = .accepted := by decide +kernel

/-! ### Call: what can be an argument or take a return value -/

-- call-const
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .imm (.int 4)]]]
    = .accepted := by decide +kernel
-- call-ret-bucket: STRICTER: the spec has no bit bucket for a return value
example : verdictOf
    [ins "call" [] [.parens [.bucket], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-bucket
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.bucket, .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-component
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%v" (some 0), .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-ret-component
example : verdictOf
    [ins "call" [] [.parens [.ident "%v" (some 0)], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-special-register
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%laneid", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-const-ret: `ptxas` crashes
example : verdictOf
    [ins "call" [] [.parens [.imm (.int 5)], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-global
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "g", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-local
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "l", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-offset
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.sum "pa" (.int 4), .ident "%r2"]]]
    = .invalid := by decide +kernel

/-! ### Call: the call matches the function -/

-- call-too-few
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r"]]]
    = .invalid := by decide +kernel
-- call-too-many
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .ident "%r", .ident "%r"]]]
    = .invalid := by decide +kernel
-- call-ret-missing
example : verdictOf
    [ins "call" [] [r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-ret-extra
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "noret", .parens [.ident "%r"]]]
    = .invalid := by decide +kernel
-- call-two-rets
example : verdictOf
    [ins "call" [] [.parens [.ident "%r", .ident "%r2"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-signed: compatible types (5.2.1)
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%s", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-arg-bits
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%br", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-arg-float
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%f", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-wide
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%d", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-arg-narrow
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%h", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-ret-signed
example : verdictOf
    [ins "call" [] [.parens [.ident "%s"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-ret-float
example : verdictOf
    [ins "call" [] [.parens [.ident "%f"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-ret-wide
example : verdictOf
    [ins "call" [] [.parens [.ident "%d"], r "inc", .parens [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-bits-for-f32
example : verdictOf
    [ins "call" [] [.parens [.ident "%f"], r "finc", .parens [.ident "%br"]]]
    = .accepted := by decide +kernel
-- call-vector
example : verdictOf
    [ins "call" [] [.parens [.ident "%w"], r "vec", .parens [.ident "%w"]]]
    = .accepted := by decide +kernel
-- call-vector-size
example : verdictOf
    [ins "call" [] [.parens [.ident "%w"], r "vec", .parens [.ident "%v"]]]
    = .invalid := by decide +kernel
-- call-wide
example : verdictOf
    [ins "call" [] [.parens [.ident "%d"], r "wide", .parens [.ident "%d"]]]
    = .accepted := by decide +kernel
-- call-wide-const
example : verdictOf
    [ins "call" [] [.parens [.ident "%d"], r "wide", .parens [.imm (.int 4886718345)]]]
    = .accepted := by decide +kernel
-- call-const-negative: PART: `ptxas` takes it. The parameter is unsigned, and `-1` is no
-- number of its type (`Const.represented`)
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .imm (.un .neg (.int 1))]]]
    = .invalid := by decide +kernel
-- call-const-too-big: PART: `ptxas` takes it and cuts it to the type. An argument is "a
-- constant that can be represented in the type of the formal parameter" (7.1), and this
-- one is another number when cut (`Const.represented`; found in a review)
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.imm (.int 4886718345), .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-const-float-for-u32
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "%r", .imm (.float 1.5)]]]
    = .invalid := by decide +kernel
-- call-const-float
example : verdictOf
    [ins "call" [] [.parens [.ident "%f"], r "finc", .parens [.imm (.float 2.5)]]]
    = .accepted := by decide +kernel
-- call-const-int-for-f32
example : verdictOf
    [ins "call" [] [.parens [.ident "%f"], r "finc", .parens [.imm (.int 2)]]]
    = .invalid := by decide +kernel
-- call-const-hexfloat
example : verdictOf
    [ins "call" [] [.parens [.ident "%f"], r "finc", .parens [.imm (.f32Bits 0x3f800000)]]]
    = .accepted := by decide +kernel
-- call-kernel: a kernel is not called
example : verdictOf
    [ins "call" [] [r "k", .parens [.ident "%d", .ident "%r"]]]
    = .invalid := by decide +kernel
-- call-arg-kernel-param: a parameter of the caller is not passed on as it is
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "n", .ident "%r2"]]]
    = .invalid := by decide +kernel

/-! ### Call: `.param` variables as arguments and results -/

-- call-param-arg
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "pa", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-param-ret
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "inc", .parens [.ident "%r", .ident "%r2"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .accepted := by decide +kernel
-- call-reg-for-param
example : verdictOf
    [ins "call" [] [.parens [.ident "%r"], r "pinc", .parens [.ident "%r"]]]
    = .accepted := by decide +kernel
-- call-param-for-param
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .accepted := by decide +kernel
-- call-const-for-param
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.imm (.int 7)]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .accepted := by decide +kernel
-- call-param-wrong-type
example : verdictOf
    [ins "st" ["param", "f32"] [mem "pf", r "%f"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pf"]]]
    = .invalid := by decide +kernel
-- call-param-signed
example : verdictOf
    [ins "st" ["param", "s32"] [mem "ps", r "%s"], ins "call" [] [.parens [.ident "%r"], r "inc", .parens [.ident "ps", .ident "%r2"]]]
    = .accepted := by decide +kernel
-- call-array
example : verdictOf
    [ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "big"]]]
    = .accepted := by decide +kernel
-- call-array-misaligned
example : verdictOf
    [ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "mis"]]]
    = .invalid := by decide +kernel
-- call-array-small
example : verdictOf
    [ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "small8"]]]
    = .invalid := by decide +kernel
-- call-array-reg
example : verdictOf
    [ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "%d"]]]
    = .invalid := by decide +kernel
-- call-array-for-scalar
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "ua"]]]
    = .invalid := by decide +kernel
-- call-u32-array
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "uarr", .parens [.ident "ua"]]]
    = .accepted := by decide +kernel
-- call-u32-array-align: the alignment written is the default one
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "uarr", .parens [.ident "ua4"]]]
    = .accepted := by decide +kernel
-- call-u32-array-align8
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "uarr", .parens [.ident "ua8"]]]
    = .invalid := by decide +kernel
-- call-scalar-for-array
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "uarr", .parens [.ident "pa"]]]
    = .invalid := by decide +kernel
-- call-same-var: one variable as argument and for the result
example : verdictOf
    [ins "call" [] [.parens [.ident "pa"], r "pinc", .parens [.ident "pa"]]]
    = .accepted := by decide +kernel

/-! ### Call: where the stores and loads of `.param` variables stand (7.1) -/

-- call-st-twice
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "st" ["param", "u32"] [mem "pa", r "%r2"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]]]
    = .accepted := by decide +kernel
-- call-ld-twice
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"], ins "ld" ["param", "u32"] [r "%r2", mem "pr1"]]
    = .accepted := by decide +kernel
-- call-st-bytes
example : verdictOf
    [ins "st" ["param", "u8"] [.brackets [.atom (.sum "big" (.int 3))], r "%b"], ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "big"]], ins "ld" ["param", "u8"] [r "%r", .brackets [.atom (.sum "bigr" (.int 2))]]]
    = .accepted := by decide +kernel
-- call-st-vector: a vector store passes an argument like a scalar one
example : verdictOf
    [ins "st" ["param", "v2", "u32"] [mem "big", .braces [.ident "%r", .ident "%r2"]],
     ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "big"]]]
    = .accepted := by decide +kernel
-- A vector store to such a variable that no call follows is misplaced.
example : verdictOf
    [ins "st" ["param", "v2", "u32"] [mem "big", .braces [.ident "%r", .ident "%r2"]]]
    = .invalid := by decide +kernel
-- call-ld-vector: a vector load collects a result like a scalar one
example : verdictOf
    [ins "call" [] [.parens [.ident "bigr"], r "arr", .parens [.ident "big"]],
     ins "ld" ["param", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], mem "bigr"]]
    = .accepted := by decide +kernel
-- A vector load from such a variable that no call comes before is misplaced.
example : verdictOf
    [ins "ld" ["param", "v2", "u32"] [.braces [.ident "%r", .ident "%r2"], mem "bigr"]]
    = .invalid := by decide +kernel
-- call-st-wider-register: DEVICE: the low bits by the spec; the device converts a floating-point
--   constant it knows (`docs/deviations.md`, D6)
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%d"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]]]
    = .undefined := by decide +kernel
-- call-guarded-with-param
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]] (gd "%p"), ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .accepted := by decide +kernel
-- call-st-guarded
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"] (gd "%p"), ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]]]
    = .invalid := by decide +kernel
-- call-ld-guarded
example : verdictOf
    [ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"] (gd "%p")]
    = .invalid := by decide +kernel
-- call-st-too-wide: accepted; when executed, the store runs over the end of the variable
example : verdictOf
    [ins "st" ["param", "u64"] [mem "pa", r "%d"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]]]
    = .accepted := by decide +kernel
-- call-st-apart: STRICTER: an instruction between the store and the call
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "add" ["u32"] [r "%r", r "%r", n 1], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .invalid := by decide +kernel
-- call-ld-apart: STRICTER: an instruction between the call and the load
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "add" ["u32"] [r "%r2", r "%r2", n 1], ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .invalid := by decide +kernel
-- call-st-label-between: STRICTER: a branch goes to the call
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], L "L", ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"], ins "bra" [] [r "L"]]
    = .invalid := by decide +kernel
-- call-label-not-a-target: a label no branch goes to changes nothing
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], L "L", ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pr1"]]
    = .accepted := by decide +kernel
-- call-st-without-call: STRICTER
example : verdictOf [ins "st" ["param", "u32"] [mem "pa", r "%r"]] = .invalid := by decide +kernel
-- call-st-to-result: STRICTER: a store to a variable that receives a result
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pr1", r "%r"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]]]
    = .invalid := by decide +kernel
-- call-ld-from-argument: `ptxas` crashes
example : verdictOf
    [ins "st" ["param", "u32"] [mem "pa", r "%r"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]], ins "ld" ["param", "u32"] [r "%r", mem "pa"]]
    = .invalid := by decide +kernel
-- call-ld-before: `ptxas` crashes
example : verdictOf
    [ins "ld" ["param", "u32"] [r "%r", mem "pr1"], ins "call" [] [.parens [.ident "pr1"], r "pinc", .parens [.ident "pa"]]]
    = .invalid := by decide +kernel

/-! ### Call: the parameters of a function, in its body -/

-- callee-st-result
example : verdictInCallee
    [ins "st" ["param", "u32"] [mem "res", r "%x"]]
    = .accepted := by decide +kernel
-- callee-st-result-guarded: the rule against guards is for the call site
example : verdictInCallee
    [ins "st" ["param", "u32"] [mem "res", r "%x"] (gd "%p")]
    = .accepted := by decide +kernel
-- callee-ld-input-guarded
example : verdictInCallee
    [ins "ld" ["param", "u32"] [r "%x", mem "a"] (gd "%p")]
    = .accepted := by decide +kernel
-- callee-st-input: a parameter is not written
example : verdictInCallee
    [ins "st" ["param", "u32"] [mem "a", r "%x"]]
    = .invalid := by decide +kernel
-- callee-ld-result: a return value is not read
example : verdictInCallee
    [ins "st" ["param", "u32"] [mem "res", r "%x"], ins "ld" ["param", "u32"] [r "%x", mem "res"]]
    = .invalid := by decide +kernel

/-! ### Call: the alignment of a value in parameter memory -/

-- call-aligned-both
example : verdictWith [func "f" [{ var .param u32 "a" with align := some 8 }] (some [ret]) (ret := [])]
    [.decl { var .param u32 "x" with align := some 8 }, ins "call" [] [r "f", .parens [.ident "x"]]]
    = .accepted := by decide +kernel
-- call-aligned-formal
example : verdictWith [func "f" [{ var .param u32 "a" with align := some 8 }] (some [ret]) (ret := [])]
    [.decl (var .param u32 "x"), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-aligned-formal-register: a register has the alignment of its type
example : verdictWith [func "f" [{ var .param u32 "a" with align := some 8 }] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.ident "%r"]]]
    = .invalid := by decide +kernel
-- call-aligned-formal-const: a constant has no alignment
example : verdictWith [func "f" [{ var .param u32 "a" with align := some 8 }] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.int 5)]]]
    = .accepted := by decide +kernel
-- call-aligned-argument
example : verdictWith [func "f" [var .param u32 "a"] (some [ret]) (ret := [])]
    [.decl { var .param u32 "x" with align := some 8 }, ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-aligned-argument-register-formal
example : verdictWith [func "f" [preg u32 "%a"] (some [ret]) (ret := [])]
    [.decl { var .param u32 "x" with align := some 8 }, ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-aligned-default: the alignment written is the default one
example : verdictWith [func "f" [{ var .param u32 "a" with align := some 4 }] (some [ret]) (ret := [])]
    [.decl (var .param u32 "x"), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .accepted := by decide +kernel

/-! ### Call: arrays -/

-- call-array-dimensions: the same size, other dimensions
example : verdictWith [func "f" [var .param u32 "a" [some 4]] (some [ret]) (ret := [])]
    [.decl (var .param u32 "x" [some 2, some 2]), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-array-one-element: an array of one element is not a value
example : verdictWith [func "f" [var .param u32 "a" [some 1]] (some [ret]) (ret := [])]
    [.decl (var .param u32 "x"), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-array-signed
example : verdictWith [func "f" [var .param u32 "a" [some 2]] (some [ret]) (ret := [])]
    [.decl (var .param s32 "x" [some 2]), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-array-bits: STRICTER: "matching type" (7.1); `ptxas` takes an array of a bit type
example : verdictWith [func "f" [var .param u32 "a" [some 2]] (some [ret]) (ret := [])]
    [.decl (var .param b32 "x" [some 2]), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-array-bytes-for-words: STRICTER
example : verdictWith [func "f" [{ var .param b8 "a" [some 8] with align := some 4 }] (some [ret]) (ret := [])]
    [.decl (var .param u32 "x" [some 2]), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel
-- call-array-unsized: accepted; the kernel has no semantics yet for a parameter without a size
example : verdictWith [func "f" [var .param u32 "a" [none]] (some [ret]) (ret := [])]
    [.decl (var .param u32 "x" [some 4]), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .accepted := by decide +kernel

/-! ### Call: values of less than 32 bits -/

-- call-param-u8: `ptxas`: "passing predicate, 8-bit and 16-bit parameters to device functions is not supported"
example : verdictWith [func "f" [var .param u8 "a"] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.int 300)]]]
    = .invalid := by decide +kernel
-- call-param-u16-var
example : verdictWith [func "f" [var .param u16 "a"] (some [ret]) (ret := [])]
    [.decl (var .param u16 "x"), ins "call" [] [r "f", .parens [.ident "x"]]]
    = .invalid := by decide +kernel

/-! ### Call: vectors and constants -/

-- call-vector-const: STRICTER: a constant is not a vector
example : verdictWith [func "f" [preg u32 "%a" 2] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.int 5)]]]
    = .invalid := by decide +kernel
-- call-scalar-for-vector: `ptxas` crashes
example : verdictWith [func "f" [preg u32 "%a" 2] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.ident "%d"]]]
    = .invalid := by decide +kernel
-- call-const-float-for-b32: STRICTER: the device passes 0 (call-const.ptx in run.sh)
example : verdictWith [func "f" [preg b32 "%a"] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.float 2.5)]]]
    = .invalid := by decide +kernel
-- call-const-single-for-f64: STRICTER: the device passes the 32 bits, zero-extended
example : verdictWith [func "f" [preg f64 "%a"] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.f32Bits 0x40200000)]]]
    = .invalid := by decide +kernel
-- call-const-double-for-f32
example : verdictWith [func "f" [preg f32 "%a"] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.f64Bits 0x4004000000000000)]]]
    = .accepted := by decide +kernel
-- call-const-for-b64
example : verdictWith [func "f" [preg b64 "%a"] (some [ret]) (ret := [])]
    [ins "call" [] [r "f", .parens [.imm (.int 7)]]]
    = .accepted := by decide +kernel

/-! ### Register parameters of less than 32 bits

"Parameters in the `.reg` state space must be at least 32-bits in size" (7.1). The core's
check of a module has this rule, for a function that is called or not. -/

/-- Whether the check accepts a module of this function and an empty kernel. -/
def checks (f : Item) : Bool :=
  match PTX.Instructions.check table (modOf [f, kernel [ret]]) with
  | .ok _    => true
  | .error _ => false

-- sig-reg-u16-defined: STRICTER
example : checks (func "f" [preg u16 "%a"] (some [ret])) = false := by decide +kernel
-- sig-reg-pred-called
example : checks (func "f" [preg pred "%a"] (some [ret])) = false := by decide +kernel
-- sig-ret-u16-defined: STRICTER
example : checks (func "f" [] (some [ret]) (ret := [preg u16 "%res"])) = false := by
  decide +kernel
example : checks (func "f" [preg u32 "%a"] (some [ret])) = true := by decide +kernel
-- A vector of two `.u16` has 32 bits.
example : checks (func "f" [preg u16 "%a" 2] (some [ret])) = true := by decide +kernel
-- A variable in parameter memory can be declared with any size; it cannot be passed.
example : checks (func "f" [var .param u16 "a"] (some [ret])) = true := by decide +kernel

/-! ### The kernel takes no register or variable of a call site on trust

A call site is data an instruction set hands over. `Call.fits` also says that what it
names is declared by the caller, as it says: the kernel reads and writes those registers
and variables. The linker only makes references that are declared, so these are call
sites written by hand, for the kernel of the probes (function 10; its register 2 is `%r`,
3 is `%r2`, both `.u32`, and 4 is `%d`, `.u64`; its variable 0 is the `.local` array). -/

def fitsKernel (c : PTX.Call) : Option Bool :=
  (link PTX.Instructions.decoder (moduleOfBody [])).toOption.map fun m => c.fits m 10

def u32Reg (i : Nat) : RegRef := ⟨i, ⟨u32, 1⟩⟩

-- `call (%r), inc, (%r, %r2)`.
example : fitsKernel { func := 0, args := [.reg (u32Reg 2), .reg (u32Reg 3)], rets := [.reg (u32Reg 2)] }
    = some true := by decide +kernel
-- Register 4 is declared `.u64`; the call site says `.u32`.
example : fitsKernel { func := 0, args := [.reg (u32Reg 4), .reg (u32Reg 3)], rets := [.reg (u32Reg 2)] }
    = some false := by decide +kernel
example : fitsKernel { func := 0, args := [.reg (u32Reg 2), .reg (u32Reg 3)], rets := [.reg (u32Reg 4)] }
    = some false := by decide +kernel
-- A register the kernel does not have.
example : fitsKernel { func := 0, args := [.reg (u32Reg 99), .reg (u32Reg 3)], rets := [.reg (u32Reg 2)] }
    = some false := by decide +kernel
-- Variable 0 is the `.local` array; the call site says it is a `.param` variable.
example : fitsKernel { func := 1, args := [.var ⟨.function, 0, .param⟩], rets := [.reg (u32Reg 2)] }
    = some false := by decide +kernel

/-! ### Calls, stepped with the instruction set

The oracle says where the frame of a callee is. Here each call is given the answers of
`Step.frameAnswers`: the frame above everything the thread has allocated, holding zeros.

```
.func (.reg .u32 %res) sum (.reg .u32 %n)        // 0 + 1 + ... + n, by recursion
{
  .local .u32 keep;
  .reg .pred %p; .reg .u32 %m, %s, %t;
0  setp.eq.u32 %p, %n, 0
1  @%p bra Z
2  st.local.u32 [keep], %n         // each call has its own `keep`
3  add.u32 %m, %n, -1
4  call (%s), sum, (%m)
5  ld.local.u32 %t, [keep]
6  add.u32 %res, %s, %t
7  ret
Z:
8  mov.u32 %res, 0
9  ret
}
.entry k { 0 mov.u32 %x, 4;  1 mov.u32 %z, 7;  2 call (%y), sum, (%x);  3 ret }
``` -/

def sum : Item :=
  func "sum" [preg u32 "%n"]
    (some [.decl (var .local u32 "keep"), reg pred "%p", reg u32 "%m", reg u32 "%s", reg u32 "%t",
           ins "setp" ["eq", "u32"] [r "%p", r "%n", n 0], ins "bra" [] [r "Z"] (gd "%p"),
           ins "st" ["local", "u32"] [mem "keep", r "%n"],
           ins "add" ["u32"] [r "%m", r "%n", neg 1],
           ins "call" [] [.parens [.ident "%s"], r "sum", .parens [.ident "%m"]],
           ins "ld" ["local", "u32"] [r "%t", mem "keep"],
           ins "add" ["u32"] [r "%res", r "%s", r "%t"], ret,
           L "Z", ins "mov" ["u32"] [r "%res", n 0], ret])
    (ret := [preg u32 "%res"])

def launch : Launch :=
  { entry := 1, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[none], []],
                funcs := [0x80000000, 0x80000100] } }

/-- A module of `sum` and a kernel with this body, linked, and its machine at the start.
`frame` has the regions of the frame variables of the kernel. -/
def world (body : List Stmt) (frame : List (Option Region) := []) :
    Option (LModule PTX.Instructions.Form × Machine) :=
  (link PTX.Instructions.decoder (modOf [sum, kernel body])).toOption.bind fun m =>
    (Machine.init m { launch with layout := { launch.layout with funcVars := [[none], frame.map fun _ => none] } }
      { shared := [[]], frames := [[frame]] }).map (m, ·)

def me : ThreadId := ⟨0, 0⟩

/-- One step, with the answers of `Step.frameAnswers` if the thread is at a call, and
with no answers otherwise. -/
def step (m : LModule PTX.Instructions.Form) (s : Exec) : Except Stop Exec :=
  let answers : List Nat :=
    match Step.stmt? m s.machine me, s.machine.thread? me with
    | some st, some t =>
      match st.form with
      | .call f =>
        -- The function called: the one named, or the one whose address the register holds.
        match Interp.exec m me (PTX.Instructions.Call.target f) s with
        | .ok (fn, _) => Step.frameAnswers m t fn
        | .error _    => []
      | _       => []
    | _, _ => []
  Step.thread PTX.Instructions.semantics m me { s with oracle := answers }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (step m s).bind (steps m k)

/-- What is seen of the thread: how many calls are in progress, the position in the
innermost, how many regions of local memory are allocated, and the registers 0, 1 and 2
of the kernel as `.u32`. -/
structure Seen where
  calls   : Nat
  pc      : Option Nat
  regions : Nat
  regs    : List (Option Nat)
deriving DecidableEq, Repr

def seen (s : Exec) : Option Seen :=
  (s.machine.thread? me).map fun t =>
    { calls := t.frames.length, pc := t.top?.map (·.pc), regions := t.local.regions.length,
      regs := [0, 1, 2].map fun i =>
        (t.frames.getLast?.bind fun fr => fr.readReg ⟨i, ⟨u32, 1⟩⟩).map BitVec.toNat }

/-- After `k` steps of the kernel with this body; or why a step stopped. -/
def after (body : List Stmt) (k : Nat) (frame : List (Option Region) := []) :
    Option (Stop ⊕ Option Seen) :=
  (world body frame).map fun (m, M) =>
    match steps m k ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    => .inr (seen s)

def main4 : List Stmt :=
  [reg u32 "%x", reg u32 "%y", reg u32 "%z",
   ins "mov" ["u32"] [r "%x", n 4], ins "mov" ["u32"] [r "%z", n 7],
   ins "call" [] [.parens [.ident "%y"], r "sum", .parens [.ident "%x"]], ret]

-- After the two `mov`s and the call: two calls in progress, the callee at its first
-- instruction with one region for its `keep`; `%y` has no value yet.
example : after main4 3 = some (.inr (some ⟨2, some 0, 1, [some 4, none, some 7]⟩)) := by
  decide +kernel
-- At the deepest point, `sum(0)`: six calls in progress, each `sum` with its own `keep`.
example : after main4 23 = some (.inr (some ⟨6, some 0, 5, [some 4, none, some 7]⟩)) := by
  decide +kernel
-- `sum(0)` has returned to `sum(1)`, which goes on after its call; one frame is gone.
example : after main4 27 = some (.inr (some ⟨5, some 5, 4, [some 4, none, some 7]⟩)) := by
  decide +kernel
-- Back in the kernel: `%y` is 0 + 1 + 2 + 3 + 4, the other registers are as they were,
-- and local memory is as before the call.
example : after main4 39 = some (.inr (some ⟨1, some 3, 0, [some 4, some 10, some 7]⟩)) := by
  decide +kernel
-- `ret` in the kernel ends the thread.
example : after main4 40 = some (.inr (some ⟨0, none, 0, [none, none, none]⟩)) := by
  decide +kernel

/-! A call under a guard that is false is skipped: no frame, and nothing asked of the
oracle. -/

def skipped : List Stmt :=
  [reg u32 "%x", reg u32 "%y", reg pred "%p",
   ins "mov" ["u32"] [r "%x", n 4], ins "mov" ["pred"] [r "%p", n 0],
   ins "call" [] [.parens [.ident "%y"], r "sum", .parens [.ident "%x"]] (gd "%p"), ret]

example : after skipped 3 = some (.inr (some ⟨1, some 3, 0, [some 4, none, some 0]⟩)) := by
  decide +kernel

/-! A constant as argument is converted to the type of the parameter. -/

def constant : List Stmt :=
  [reg u32 "%x", reg u32 "%y",
   ins "call" [] [.parens [.ident "%y"], r "sum", .parens [.imm (.int 3)]], ret]

example : after constant 29 = some (.inr (some ⟨1, some 1, 0, [none, some 6, none]⟩)) := by
  decide +kernel

/-! ### What is undefined, and what is refused -/

-- An argument register that was never written: reading it is undefined.
def noArgument : List Stmt :=
  [reg u32 "%x", reg u32 "%y",
   ins "call" [] [.parens [.ident "%y"], r "sum", .parens [.ident "%x"]], ret]

example : after noArgument 1 = some (.inl (.failed (.undefined (.unwritten ⟨0, ⟨u32, 1⟩⟩)))) := by
  decide +kernel

-- A call that does not match the function is refused by the kernel, also in a module
-- that was not checked. (`Instructions.check` rejects this module.)
def mismatch : List Stmt :=
  [reg u32 "%x", reg u64 "%y", ins "mov" ["u32"] [r "%x", n 4],
   ins "call" [] [.parens [.ident "%y"], r "sum", .parens [.ident "%x"]], ret]

example : after mismatch 2 =
    some (.inl (.failed (.undefined (.violated "a call that does not match the function")))) := by
  decide +kernel
example : ((link PTX.Instructions.decoder (modOf [sum, kernel mismatch])).toOption.bind
    PTX.Instructions.Calls.firstError) = some (.mismatch "k" 1) := by decide +kernel

/-! The oracle and the frame. Without an answer there is no step; nor with an answer that
cannot be: a frame outside the local window, or on top of memory that is allocated. With
an answer that fits, the callee has its variable where the oracle says. -/

/-- The first step of `sum(4)` from the kernel, at its call, with these answers. -/
def callWith (answers : List Nat) : Option (Stop ⊕ Option Seen) :=
  (world main4).map fun (m, M) =>
    match steps m 2 ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      match Step.thread PTX.Instructions.semantics m me { s with oracle := answers } with
      | .error e => .inl e
      | .ok s'   => .inr (seen s')

example : callWith [] = some (.inl .noAnswer) := by decide +kernel
-- One answer is not enough: the offset, and what the variable holds.
example : callWith [0x100] = some (.inl .noAnswer) := by decide +kernel
example : callWith [0x100, 0xdeadbeef] =
    some (.inr (some ⟨2, some 0, 1, [some 4, none, some 7]⟩)) := by decide +kernel
-- Outside the local window (0x10000 bytes), or running over its end.
example : callWith [0x10000, 0] = some (.inl .noAnswer) := by decide +kernel
example : callWith [0xfffe, 0] = some (.inl .noAnswer) := by decide +kernel
-- Not aligned: `keep` is a `.u32`.
example : callWith [0x102, 0] = some (.inl .noAnswer) := by decide +kernel
-- Contents that are not four bytes.
example : callWith [0x100, 0x100000000] = some (.inl .noAnswer) := by decide +kernel

/-! ### Parameters in memory

```
.func (.param .u32 res) twice (.param .u32 a)
{
  .reg .u32 %v;
0  ld.param.u32 %v, [a]
1  add.u32 %v, %v, %v
2  st.param.u32 [res], %v
3  ret
}
.entry k {
  .param .u32 pa; .param .u32 pr;
0  mov.u32 %x, 21
1  st.param.u32 [pa], %x
2  call (pr), twice, (pa)
3  ld.param.u32 %y, [pr]
4  call (%z), twice, (%y)         // a register for a parameter in memory, and back
5  ret
}
``` -/

def twice : Item :=
  func "twice" [var .param u32 "a"]
    (some [reg u32 "%v", ins "ld" ["param", "u32"] [r "%v", mem "a"],
           ins "add" ["u32"] [r "%v", r "%v", r "%v"],
           ins "st" ["param", "u32"] [mem "res", r "%v"], ret])
    (ret := [var .param u32 "res"])

def viaMemory : List Stmt :=
  [reg u32 "%x", reg u32 "%y", reg u32 "%z",
   .decl (var .param u32 "pa"), .decl (var .param u32 "pr"),
   ins "mov" ["u32"] [r "%x", n 21], ins "st" ["param", "u32"] [mem "pa", r "%x"],
   ins "call" [] [.parens [.ident "pr"], r "twice", .parens [.ident "pa"]],
   ins "ld" ["param", "u32"] [r "%y", mem "pr"],
   ins "call" [] [.parens [.ident "%z"], r "twice", .parens [.ident "%y"]], ret]

/-- The same as `after`, for a module of `twice` and a kernel that has the two `.param`
variables at offsets 0 and 4 of local memory. -/
def afterTwice (k : Nat) : Option (Stop ⊕ Option Seen) :=
  ((link PTX.Instructions.decoder (modOf [twice, kernel viaMemory])).toOption.bind fun m =>
    (Machine.init m
      { launch with layout := { launch.layout with funcVars := [[none, none], [none, none]] },
                    params := [none, none] }
      { shared := [[]],
        frames := [[[some (Region.zeros 0 4), some (Region.zeros 4 4)]]] }).map (m, ·)).map
    fun (m, M) =>
      match steps m k ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    => .inr (seen s)

example : (link PTX.Instructions.decoder (modOf [twice, kernel viaMemory])).toOption.bind
    PTX.Instructions.Calls.firstError = none := by decide +kernel
-- In `twice`: the two variables of the kernel and the two of the callee are allocated.
example : afterTwice 3 = some (.inr (some ⟨2, some 0, 4, [some 21, none, none]⟩)) := by
  decide +kernel
-- After the first call and the load: `%y` is 42.
example : afterTwice 8 = some (.inr (some ⟨1, some 4, 2, [some 21, some 42, none]⟩)) := by
  decide +kernel
-- After the second call, with registers on the caller's side: `%z` is 84.
example : afterTwice 13 = some (.inr (some ⟨1, some 5, 2, [some 21, some 42, some 84]⟩)) := by
  decide +kernel

/-! An access to a `.param` variable by its name stays inside the variable. Here `pa` is at
offset 0 of local memory and `pr` right after it at offset 4, so `[pa+4]` is the address
of `pr`; the store is undefined all the same, and so is a store of eight bytes at `pa`.
(`ptxas` accepts both.) -/

def afterStore (st : Stmt) : Option (Stop ⊕ Option Seen) :=
  ((link PTX.Instructions.decoder (modOf [twice, kernel
      [reg u32 "%x", reg u64 "%d", .decl (var .param u32 "pa"), .decl (var .param u32 "pr"),
       ins "mov" ["u32"] [r "%x", n 21], ins "mov" ["u64"] [r "%d", n 21], st,
       ins "call" [] [.parens [.ident "pr"], r "twice", .parens [.ident "pa"]], ret]])).toOption.bind
    fun m => (Machine.init m
      { launch with layout := { launch.layout with funcVars := [[none, none], [none, none]] },
                    params := [none, none] }
      { shared := [[]],
        frames := [[[some (Region.zeros 0 4), some (Region.zeros 4 4)]]] }).map (m, ·)).map
    fun (m, M) =>
      match steps m 3 ⟨M, []⟩ with
      | .error e => .inl e
      | .ok s    => .inr (seen s)

example : afterStore (ins "st" ["param", "u32"] [mem "pa", r "%x"])
    = some (.inr (some ⟨1, some 3, 2, [some 21, some 21, none]⟩)) := by decide +kernel
example : afterStore (ins "st" ["param", "u32"] [.brackets [.atom (.sum "pa" (.int 4))], r "%x"])
    = some (.inl (.failed (.undefined (.fault .local (.unmapped 4 4))))) := by decide +kernel
example : afterStore (ins "st" ["param", "u64"] [mem "pa", r "%d"])
    = some (.inl (.failed (.undefined (.fault .local (.unmapped 0 8))))) := by decide +kernel
-- A byte of it is inside.
example : afterStore (ins "st" ["param", "u8"] [.brackets [.atom (.sum "pa" (.int 3))], n 7])
    = some (.inr (some ⟨1, some 3, 2, [some 21, some 21, none]⟩)) := by decide +kernel

/-! ### Constants as arguments

A constant arrives converted to the type of the parameter (`Const.toBits?`). These are
the values of `scripts/probes/call-const.ptx` on an RTX 5090. -/

/-- The bits a constant passes for a register parameter of type `t`. -/
def passed (t : DataType) (c : ConstExpr) : Option Nat :=
  c.eval.bind fun k =>
    (Step.argValue {} { func := 0 } (.value ⟨t, 1⟩ (t.width / 8)) (.const k)).toOption

example : passed f32 (.float 2.5) = some 0x40200000 := by decide +kernel
example : passed f32 (.f64Bits 0x4004000000000000) = some 0x40200000 := by decide +kernel
example : passed f32 (.f64Bits 0x7ff8000020000000) = some 0x7fc00001 := by decide +kernel
example : passed f32 (.float (1 / 10)) = some 0x3dcccccd := by decide +kernel
example : passed f64 (.float 2.5) = some 0x4004000000000000 := by decide +kernel
example : passed u32 (.int 0x123456789) = some 0x23456789 := by decide +kernel
example : passed s32 (.un .neg (.int 7)) = some 0xfffffff9 := by decide +kernel
example : passed u64 (.un .neg (.int 1)) = some 0xffffffffffffffff := by decide +kernel
example : passed b64 (.f64Bits 0x4004000000000000) = some 0x4004000000000000 := by decide +kernel
example : passed b32 (.f32Bits 0x40200000) = some 0x40200000 := by decide +kernel
-- Not passed: a decimal constant for a bit type, and a single for a double.
example : passed b32 (.float 2.5) = none := by decide +kernel
example : passed f64 (.f32Bits 0x40200000) = none := by decide +kernel

/-! A return register that was never written: the return reads it, which is undefined. -/

def forgets : Item := func "forgets" [] (some [ret]) (ret := [preg u32 "%res"])

example : ((link PTX.Instructions.decoder (modOf [forgets, kernel [reg u32 "%y",
      ins "call" [] [.parens [.ident "%y"], r "forgets", .parens []], ret]])).toOption.bind
    fun m => (Machine.init m { launch with layout := { launch.layout with funcVars := [[], []] } }
      { shared := [[]], frames := [[[]]] }).map fun M =>
        match steps m 2 ⟨M, []⟩ with
        | .error e => some e
        | .ok _    => none) =
    some (some (.failed (.undefined (.unwritten ⟨0, ⟨u32, 1⟩⟩)))) := by decide +kernel

/-! ## Indirect calls, stepped

```
.func (.reg .u32 %res) first (.reg .u32 %a, .reg .u32 %b)   { mov.u32 %res, %a; ret; }
.func (.reg .u32 %res) second (.reg .u32 %a, .reg .u32 %b)  { mov.u32 %res, %b; ret; }
.func (.reg .u32 %res) one (.reg .u32 %a)                   { mov.u32 %res, %a; ret; }
.global .u64 tbl[2] = { first, second };
.entry k { .reg .u64 %f;  .reg .u32 %x, %y, %r;  mov.u32 %x, 9;  mov.u32 %y, 4;  ... }
```

The kernel puts an address into `%f` and calls through it with `%x` and `%y`; `%r` shows
which function ran. The call is the fourth step, and the kernel is back after the sixth.
The same three ways run on an RTX 5090 (`scripts/probes/indirect-call.ptx`). -/

def first : Item :=
  func "first" [preg u32 "%a", preg u32 "%b"] (some [ins "mov" ["u32"] [r "%res", r "%a"], ret])
    (ret := [preg u32 "%res"])
def second : Item :=
  func "second" [preg u32 "%a", preg u32 "%b"] (some [ins "mov" ["u32"] [r "%res", r "%b"], ret])
    (ret := [preg u32 "%res"])
def one : Item :=
  func "one" [preg u32 "%a"] (some [ins "mov" ["u32"] [r "%res", r "%a"], ret])
    (ret := [preg u32 "%res"])
def tbl : Item :=
  .var { var .global u64 "tbl" [some 2] with init := [.open, fref "first", fref "second", .close] }

def ilayout : Layout :=
  { windows, vars := [some ⟨0x100000, 16⟩], funcVars := [[], [], [], []],
    funcs := [0x80000000, 0x80000100, 0x80000200, 0x80000300] }

def iworld (body : List Stmt) : Option (LModule PTX.Instructions.Form × Machine) :=
  (link PTX.Instructions.decoder (modOf [first, second, one, tbl, kernel body])).toOption.bind
    fun m =>
      (Machine.init m
        { entry := 3, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩, layout := ilayout }
        { global := ((ilayout.image m).map (·.global)).getD {}, shared := [[]],
          frames := [[[]]] }).map (m, ·)

/-- Register `%r` of the kernel after `k` steps, or why a step stopped. -/
def iafter (body : List Stmt) (k : Nat) : Option (Stop ⊕ Option Nat) :=
  (iworld body).map fun (m, M) =>
    match steps m k ⟨M, []⟩ with
    | .error e => .inl e
    | .ok s    =>
      .inr ((s.machine.thread? me).bind fun t =>
        (t.frames.getLast?.bind fun fr => fr.readReg ⟨3, ⟨u32, 1⟩⟩).map BitVec.toNat)

def ipre : List Stmt :=
  [reg u64 "%f", reg u32 "%x", reg u32 "%y", reg u32 "%r",
   ins "mov" ["u32"] [r "%x", n 9], ins "mov" ["u32"] [r "%y", n 4]]

def through (what : String) : Stmt :=
  ins "call" [] [.parens [.ident "%r"], r "%f", .parens [.ident "%x", .ident "%y"], r what]

/-- The address of function `f` from `mov`, and a call through a `.calltargets` list. -/
def viaList (f : String) (listed : List String := ["first", "second"]) : List Stmt :=
  ipre ++ [ins "mov" ["u64"] [r "%f", r f], .callTargets "T" listed, through "T", ret]

/-- The address from element `i` of the call table, and a call through the table. -/
def viaTable (i : Nat) : List Stmt :=
  ipre ++ [ins "ld" ["global", "u64"] [r "%f", .brackets [.atom (.sum "tbl" (.int (8 * i)))]],
           through "tbl", ret]

/-- The address of function `f` from `mov`, and a call through the table. -/
def viaTableOf (f : String) : List Stmt :=
  ipre ++ [ins "mov" ["u64"] [r "%f", r f], through "tbl", ret]

/-- The address of function `f` from `mov`, and a call through a prototype. -/
def viaProto (f : String) : List Stmt :=
  ipre ++ [protoP, ins "mov" ["u64"] [r "%f", r f], through "P", ret]

example : (iworld (viaList "first")).isSome = true := by decide +kernel
-- Through a list: the function whose address the register holds is called.
example : iafter (viaList "first") 6 = some (.inr (some 9)) := by decide +kernel
example : iafter (viaList "second") 6 = some (.inr (some 4)) := by decide +kernel
-- Through a call table, with the address loaded from the table, or from `mov`.
example : iafter (viaTable 0) 6 = some (.inr (some 9)) := by decide +kernel
example : iafter (viaTable 1) 6 = some (.inr (some 4)) := by decide +kernel
example : iafter (viaTableOf "second") 6 = some (.inr (some 4)) := by decide +kernel
-- Through a prototype.
example : iafter (viaProto "second") 6 = some (.inr (some 4)) := by decide +kernel

-- A function that is not listed: undefined behaviour, with a list and with a table.
example : iafter (viaList "second" ["first"]) 4 = some (.inl (.failed (.undefined
    (.violated "an indirect call of a function that is not among its targets")))) := by
  decide +kernel
example : iafter (viaTableOf "one") 4 = some (.inl (.failed (.undefined
    (.violated "an indirect call of a function that is not among its targets")))) := by
  decide +kernel
-- An address that is not that of a function.
example : iafter (ipre ++ [ins "mov" ["u64"] [r "%f", n 5], .callTargets "T" ["first"],
    through "T", ret]) 4 = some (.inl (.failed (.undefined
    (.violated "an indirect call of an address that is not a function")))) := by decide +kernel
-- Through a prototype, a function that does not match the call: the kernel finds it.
example : iafter (viaProto "one") 4 = some (.inl (.failed (.undefined
    (.violated "a call that does not match the function")))) := by decide +kernel

/-- A prototype `(.reg .u32 _) _ (.reg t _)`, and a call of `one` through it that passes
the constant `1`. -/
def viaProtoConst (t : DataType) : List Stmt :=
  ipre ++ [.callPrototype "Q" [preg u32 "_"] [preg t "_"], ins "mov" ["u64"] [r "%f", r "one"],
           ins "call" [] [.parens [.ident "%r"], r "%f", .parens [.imm (.int 1)], r "Q"], ret]

-- With the prototype of `one`, `one` is called.
example : iafter (viaProtoConst u32) 6 = some (.inr (some 1)) := by decide +kernel
-- With a prototype that has a `.u64` parameter, `one` does not match the prototype. The
-- operands fit both, since `1` is a `.u32` and a `.u64`; it is the signatures that differ.
example : iafter (viaProtoConst u64) 4 = some (.inl (.failed (.undefined
    (.violated "a call that does not match the function")))) := by decide +kernel
-- Matching is the same shapes, one for one: `.s32` is not `.u32`.
example : iafter (viaProtoConst s32) 4 = some (.inl (.failed (.undefined
    (.violated "a call that does not match the function")))) := by decide +kernel

/-! The rules on modules see the three ways too: every listed function must match, and
`one` does not. Through a prototype nothing is listed, so the module is valid, and the
mismatch above is undefined behaviour of a valid module. -/

def irules (body : List Stmt) : Option (Option PTX.Instructions.Calls.Error) :=
  (link PTX.Instructions.decoder (modOf [first, second, one, tbl, kernel body])).toOption.map
    PTX.Instructions.Calls.firstError

example : irules (viaList "first") = some none := by decide +kernel
example : irules (viaTable 1) = some none := by decide +kernel
example : irules (viaProto "one") = some none := by decide +kernel
example : irules (viaProtoConst u64) = some none := by decide +kernel
example : irules (viaList "first" ["one"]) = some (some (.mismatch "k" 3)) := by decide +kernel
-- A list of functions with different signatures: the directive is wrong, used or not.
example : irules (viaList "first" ["first", "one"]) = some (some (.targets "k" 0)) := by
  decide +kernel
example : irules (ipre ++ [.callTargets "T" ["first", "second"], .callTargets "U" ["first", "one"],
    ret]) = some (some (.targets "k" 1)) := by decide +kernel

/-! ### Availability

"Indirect call introduced in PTX ISA version 2.1" and "requires `sm_20` or higher"
(9.7.14.5). An indirect call names the feature `indirect call`, and `check` asks the
feature table for it. In the table here it needs `sm_80`, to have two targets that are in
scope; the real rule is for the feature table of the instruction library, which is not
written yet. A direct call needs nothing. -/

def tableCall : FeatureTable := fun f =>
  if f == PTX.Instructions.Call.indirectFeature then
    some [{ since := ⟨7, 0⟩, rule := .atLeast 80 }]
  else table f

def callOn (sm : Nat) (body : List Stmt) : Option CheckError :=
  match check tableCall PTX.Instructions.decoder
      (modOf [func "nop" [] (some [ret]), kernel (body ++ [ret])] ⟨9, 2⟩ sm) with
  | .ok _    => none
  | .error e => some e

def throughList : List Stmt :=
  [reg u64 "%d", .callTargets "T" ["nop"], ins "call" [] [r "%d", r "T"]]

example : callOn 75 throughList = some (.unavailable "k" 0 ⟨"indirect call"⟩) := by
  decide +kernel
example : callOn 80 throughList = none := by decide +kernel
example : callOn 75 [ins "call" [] [r "nop"]] = none := by decide +kernel

end PTX.Tests.Instructions.Call
