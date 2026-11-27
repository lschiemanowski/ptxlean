module

public import PTXLean.Core
public import Tests.Core.Syntax

/-!
# Checked examples for `PTXLean.Core.Linked` and `PTXLean.Core.Check`

The module written out in `Tests/Core/Syntax.lean` is linked and checked here, with a toy
instruction set standing in for the real one: it accepts a fixed list of opcodes, decodes an
instruction to itself, and says that `mul.wide` needs a feature. This exercises everything
the core does around an instruction set without defining any instruction.

The last part, "Cases checked against the assembler", has one example for each probe of
`scripts/probes/linking.sh`, under the same name (but for `target-between-items`, a syntax
error that the tree cannot hold). There the verdict of `check` is the one
`ptxas` gives, except where an example is marked STRICTER.
-/

@[expose] public section

namespace PTX.Tests.Linked

open PTX.Tests.Syntax

/-- A toy instruction set: known opcodes decode to the resolved instruction itself. -/
def toy : Decoder LInstr where
  decode _ i :=
    if ["ld", "st", "mov", "add", "mul", "setp", "bra", "brx", "call", "ret"].contains i.opcode then
      .ok i
    else .error (.unknownOpcode i.opcode)
  features i := if i.opcode == "mul" && i.mods.contains "wide" then [⟨"mul.wide"⟩] else []

/-- The features the core names itself: one for each type and each special register. -/
def coreFeatures : List String :=
  DataType.named.map (fun p => "." ++ p.1) ++ SpecialReg.named.map (·.1)

/-- A feature table for the tests. `mul.wide`, the types and the special registers exist
from PTX 7.0 on every target, except, as in the spec, `.b128` (from 8.3), the two cluster
registers used below (from 7.8, on `sm_90` and higher) and the `mask()` operator (from 7.1,
on a constant from 7.3). -/
def table : FeatureTable := fun f =>
  if f.name == ".b128" then some [{ since := ⟨8, 3⟩, rule := .all }]
  else if f == Init.maskFeature then some [{ since := ⟨7, 1⟩, rule := .all }]
  else if f == Init.maskConstFeature then some [{ since := ⟨7, 3⟩, rule := .all }]
  else if f.name == "%is_explicit_cluster" || f.name == "%clusterid" then
    some [{ since := ⟨7, 8⟩, rule := .atLeast 90 }]
  else if f.name == "mul.wide" || coreFeatures.contains f.name then
    some [{ since := ⟨7, 0⟩, rule := .all }]
  else none

/-- The linked sample module, or nothing if linking fails. -/
def linked : Option (LModule LInstr) := (link toy sample).toOption

/-- A function of the linked sample module. -/
def fn (name : String) : Option (LFunction LInstr) := linked.bind (·.func? name)

/-- The resolved operands of instruction `pc` of a function. -/
def ops (name : String) (pc : Nat) : Option (List LOperand) :=
  (fn name).bind fun f => ((f.body.getD [])[pc]?).map (·.instr.operands)

/-- The guard of instruction `pc` of a function. -/
def guardOf (name : String) (pc : Nat) : Option (Option (PredRef × Bool)) :=
  (fn name).bind fun f => ((f.body.getD [])[pc]?).map (·.guard)

open DataType

/-! ## The sample module links -/

example : linked.isSome = true := by decide +kernel
example : (linked.map fun m => m.funcs.map (·.name)) = some ["fact", "scale"] := by decide +kernel
example : (linked.map fun m => m.entries.map (·.name)) = some ["scale"] := by decide +kernel
example : (linked.map fun m => m.vars.map (·.name)) = some ["bias"] := by decide +kernel

/-! ## Registers and variables are numbered

`fact` declares `%p<3>` and `%r<4>`: seven registers, the predicates first. Its return value
and its parameter are in `.param` space, so they are variables, not registers. -/

example : (fn "fact").map (·.regs)
    = some [⟨pred, 1⟩, ⟨pred, 1⟩, ⟨pred, 1⟩, ⟨b32, 1⟩, ⟨b32, 1⟩, ⟨b32, 1⟩, ⟨b32, 1⟩] := by
  decide +kernel
example : (fn "fact").map (·.vars.map (·.name)) = some ["func_retval0", "n"] := by decide +kernel
example : (fn "fact").map (·.ret) = some [.var ⟨.function, 0, .param⟩] := by decide +kernel
example : (fn "fact").map (·.params) = some [.var ⟨.function, 1, .param⟩] := by decide +kernel

-- `ld.param.b32 %r2, [n]`: `%r2` is register 5, and `n` is variable 1.
example : ops "fact" 0
    = some [.atom (.reg ⟨5, ⟨b32, 1⟩⟩), .brackets [.atom (.var ⟨.function, 1, .param⟩)]] := by
  decide +kernel

-- `scale` has the two kernel parameters and, from the call block, `param0` and `retval0`.
example : (fn "scale").map (·.vars.map (·.name)) = some ["out", "n", "param0", "retval0"] := by
  decide +kernel
example : (fn "scale").map (·.regs.length) = some 7 := by decide +kernel

/-! ## Labels become positions

`fact` has eleven instructions; `$L_loop` is before the fifth and `$L_done` before the tenth. -/

example : (fn "fact").map (fun f => (f.body.getD []).length) = some 11 := by decide +kernel
-- `@%p1 bra $L_done`
example : ops "fact" 3 = some [.atom (.label 9)] := by decide +kernel
example : guardOf "fact" 3 = some (some (.reg ⟨1, ⟨pred, 1⟩⟩, false)) := by decide +kernel
-- `@%p2 bra $L_loop`
example : ops "fact" 8 = some [.atom (.label 4)] := by decide +kernel
example : guardOf "fact" 8 = some (some (.reg ⟨2, ⟨pred, 1⟩⟩, false)) := by decide +kernel
-- An instruction without a guard.
example : guardOf "fact" 0 = some none := by decide +kernel

/-! ## Other names -/

-- `call.uni (retval0), fact, (param0)`: `fact` is function 0.
example : ops "scale" 3
    = some [.parens [.var ⟨.function, 3, .param⟩], .atom (.func 0),
            .parens [.var ⟨.function, 2, .param⟩]] := by decide +kernel
-- `mov.u32 %r3, %tid.x`: a special register with a component.
example : ops "scale" 5 = some [.atom (.reg ⟨3, ⟨b32, 1⟩⟩), .atom (.sreg .tid (some 0))] := by
  decide +kernel
-- `add.s32 %r1, %r2, -1`: the constant is evaluated.
example : ops "fact" 4
    = some [.atom (.reg ⟨4, ⟨b32, 1⟩⟩), .atom (.reg ⟨5, ⟨b32, 1⟩⟩),
            .atom (.imm (.s64 0xFFFFFFFFFFFFFFFF))] := by decide +kernel
-- `st.global.v2.b32 [%rd1], {%r2, 0}`
example : ops "scale" 8
    = some [.brackets [.atom (.reg ⟨5, ⟨b64, 1⟩⟩)],
            .braces [.reg ⟨2, ⟨b32, 1⟩⟩, .imm (.s64 0)]] := by decide +kernel

/-! ## Special registers -/

example : SpecialReg.named.length = 89 := by decide +kernel
example : SpecialReg.ofName? "%tid" = some .tid := by decide +kernel
example : SpecialReg.ofName? "%envreg31" = some (.envreg 31) := by decide +kernel
example : SpecialReg.ofName? "%pm3_64" = some (.pm64 3) := by decide +kernel
example : SpecialReg.ofName? "%envreg32" = none := by decide +kernel
example : SpecialReg.tid.type = ⟨u32, 4⟩ := by decide +kernel
example : SpecialReg.gridid.type = ⟨u64, 1⟩ := by decide +kernel
example : SpecialReg.isExplicitCluster.type = ⟨pred, 1⟩ := by decide +kernel
example : SpecialReg.named.all (fun p => p.2.type.valid) = true := by decide +kernel
-- Every special register has its name, and the feature of using it is that name.
example : SpecialReg.named.all (fun p => p.2.name == p.1) = true := by decide +kernel
example : SpecialReg.clusterid.feature = ⟨"%clusterid"⟩ := by decide +kernel
example : (SpecialReg.pm64 3).feature = ⟨"%pm3_64"⟩ := by decide +kernel
example : b128.feature? = some ⟨".b128"⟩ := by decide +kernel

/-! ## Linking errors

Each example changes the body of a small function in one way. -/

/-- A module with one function `f` with the given body. -/
def one (body : List Stmt) : Module where
  version := ⟨9, 2⟩
  target := { arch := ⟨120, .base⟩ }
  items := [.func { kind := .func, name := "f", body := some body }]

/-- The error from linking `one body`, if any. -/
def linkError (body : List Stmt) : Option LinkError :=
  match link toy (one body) with
  | .ok _ => none
  | .error e => some e

def regB32 (name : String) : Stmt := .decl (decl .reg b32 name)

-- A well-formed body.
example : linkError [regB32 "%a", ins "mov" ["b32"] [r "%a", n 1], ins "ret" [] []] = none := by
  decide +kernel
-- A register that is not declared.
example : linkError [ins "mov" ["b32"] [r "%a", n 1]] = some (.unknownName "f" "%a") := by
  decide +kernel
-- The same name twice in one scope.
example : linkError [regB32 "%a", regB32 "%a"] = some (.duplicateName "f" "%a") := by
  decide +kernel
-- An inner block may reuse a name, and the name is gone when the block ends.
example : linkError [regB32 "%a", .blockOpen, regB32 "%a", .blockClose] = none := by
  decide +kernel
example : linkError [.blockOpen, regB32 "%a", .blockClose, ins "mov" ["b32"] [r "%a", n 1]]
    = some (.unknownName "f" "%a") := by decide +kernel
-- Blocks that do not match.
example : linkError [.blockOpen] = some (.unbalancedBlocks "f") := by decide +kernel
example : linkError [.blockClose] = some (.unbalancedBlocks "f") := by decide +kernel
-- Two labels with one name.
example : linkError [.label "L", ins "ret" [] [], .label "L"] = some (.duplicateName "f" "L") := by
  decide +kernel
-- A label may be used before it appears.
example : linkError [ins "bra" [] [r "L"], .label "L", ins "ret" [] []] = none := by
  decide +kernel
-- A guard must be a predicate register.
example : linkError [regB32 "%a", ins "ret" [] [] (guard := some { pred := "%a" })]
    = some (.badGuard "f" "%a") := by decide +kernel
-- A constant expression without a value.
example : linkError [regB32 "%a", ins "mov" ["b32"] [r "%a", .const (.bin .div (.int 1) (.int 0))]]
    = some (.badConstant "f") := by decide +kernel
-- A vector component of something that is not a register.
example : linkError [.label "L", ins "bra" [] [.atom (.ident "L" (some 0))]]
    = some (.badUse "f" "L") := by decide +kernel
-- An opcode the instruction set does not have; the report carries the position.
example : linkError [regB32 "%a", ins "mov" ["b32"] [r "%a", n 1], ins "frobnicate" [] []]
    = some (.decode "f" 1 (.unknownOpcode "frobnicate")) := by decide +kernel

-- A branch table: the label of `.branchtargets` resolves to the positions of its labels.
example : (link toy (one [.decl (decl .reg u32 "%i"), .branchTargets "ts" ["A", "B"],
      ins "bra" [] [r "%i", r "ts"], .label "A", ins "ret" [] [], .label "B", ins "ret" [] []])
    |>.toOption.bind fun m => (m.func? "f").bind fun f =>
      ((f.body.getD [])[0]?).map (·.instr.operands))
    = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.branchTargets [1, 2])] := by decide +kernel

/-! ## Validity -/

example : sample.Valid table toy := by decide +kernel

/-- The error from checking a module, if any. -/
def checkError (t : FeatureTable) (m : Module) : Option CheckError :=
  match check t toy m with
  | .ok _ => none
  | .error e => some e

example : checkError table sample = none := by decide +kernel

-- Gating: with a table in which `mul.wide` only exists from PTX 9.3, the kernel's
-- `mul.wide.u32` (its seventh instruction) makes the 9.2 module invalid.
def lateTable : FeatureTable := fun f =>
  if f.name == "mul.wide" then some [{ since := ⟨9, 3⟩, rule := .all }] else table f

example : checkError lateTable sample = some (.unavailable "scale" 6 ⟨"mul.wide"⟩) := by
  decide +kernel
-- A feature the table does not list is available nowhere.
def withoutMulWide : FeatureTable := fun f => if f.name == "mul.wide" then none else table f

example : checkError withoutMulWide sample = some (.unavailable "scale" 6 ⟨"mul.wide"⟩) := by
  decide +kernel
-- That holds for the types of declarations too: with an empty table nothing can be declared.
example : (checkError (fun _ => none) sample).isSome = true := by decide +kernel

-- A target that does not exist in the module's version: `sm_110` appeared in PTX 9.0.
def earlyVersion : Module :=
  { sample with version := ⟨8, 8⟩, target := { arch := ⟨110, .base⟩ } }

example : checkError table earlyVersion = some (.badTarget ⟨110, .base⟩ ⟨8, 8⟩) := by
  decide +kernel
-- The same for a second `.target` directive in the header.
def laterTarget : Module := { sample with moreTargets := [{ arch := ⟨107, .base⟩ }] }

example : checkError table laterTarget = some (.badTarget ⟨107, .base⟩ ⟨9, 2⟩) := by
  decide +kernel

-- Illegal declarations: a vector of four doubles, a predicate in memory, an alignment of 3.
example : checkError table (one [.decl { space := .reg, type := .data ⟨f64, 4⟩, name := "%v" }])
    = some (.badType "f" "%v") := by decide +kernel
example : checkError table (one [.decl (decl .local pred "flag")])
    = some (.badType "f" "flag") := by decide +kernel
def badAlign : VarDecl := { decl .local b8 "buf" with align := some 3, dims := [some 16] }

example : checkError table (one [.decl badAlign]) = some (.badType "f" "buf") := by
  decide +kernel
-- A linking error is reported as such.
example : checkError table (one [.blockClose]) = some (.link (.unbalancedBlocks "f")) := by
  decide +kernel

/-! ## Cases checked against the assembler

One example per probe of `scripts/probes/linking.sh`. -/

/-- A module with the given items. -/
def modOf (items : List Item) (version : Version := ⟨9, 2⟩) (sm : Nat := 120) : Module where
  version
  target := { arch := ⟨sm, .base⟩ }
  addressSize := some .a64
  items

/-- A function item. -/
def func (name : String) (params : List VarDecl := []) (body : Option (List Stmt) := none)
    (linkage : Linkage := .none) (ret : List VarDecl := []) (kind : FuncKind := .func) : Item :=
  .func { kind, linkage, name, ret, params, body }

/-- The kernel `k` with the given body. -/
def kernel (body : List Stmt) : Item := func "k" (body := some body) (kind := .entry)

/-- The verdict on a module: nothing if it is valid, otherwise why not. -/
def verdict (items : List Item) (version : Version := ⟨9, 2⟩) (sm : Nat := 120) :
    Option CheckError :=
  checkError table (modOf items version sm)

/-- The resolved operands of instruction `pc` of the kernel `k`. -/
def kOps (items : List Item) (pc : Nat) : Option (List LOperand) :=
  (link toy (modOf items)).toOption.bind fun m => (m.func? "k").bind fun f =>
    ((f.body.getD [])[pc]?).map (·.instr.operands)

def L (name : String) : Stmt := .label name
def bra (name : String) : Stmt := ins "bra" [] [r name]
def ret : Stmt := ins "ret" [] []
def reg (t : DataType) (name : String) : Stmt := .decl (decl .reg t name)
def brx : Stmt := ins "brx" ["idx"] [r "i", r "ts"]
def par (t : DataType) (name : String) : VarDecl := decl .param t name
def body : Option (List Stmt) := some [ret]

/-! ### Labels belong to the block they stand in -/

-- label-into-block
example : verdict [kernel [bra "L", .blockOpen, L "L", ret, .blockClose, ret]]
    = some (.link (.unknownName "k" "L")) := by decide +kernel
-- label-out-of-block
example : verdict [kernel [.blockOpen, bra "L", .blockClose, L "L", ret]] = none := by
  decide +kernel
example : kOps [kernel [.blockOpen, bra "L", .blockClose, L "L", ret]] 0
    = some [.atom (.label 1)] := by decide +kernel
-- label-forward-in-block
example : verdict [kernel [.blockOpen, bra "L", L "L", ret, .blockClose]] = none := by
  decide +kernel
-- label-twice-in-separate-blocks: each `bra` goes to the label of its own block.
def twoBlocks : List Item :=
  [kernel [.blockOpen, L "L", bra "L", .blockClose, .blockOpen, L "L", bra "L", .blockClose, ret]]

example : verdict twoBlocks = none := by decide +kernel
example : kOps twoBlocks 0 = some [.atom (.label 0)] := by decide +kernel
example : kOps twoBlocks 1 = some [.atom (.label 1)] := by decide +kernel
-- label-shadows-outer: inside the block `L` is the inner label, after it the outer one.
def shadow : List Item :=
  [kernel [L "L", ret, .blockOpen, L "L", bra "L", .blockClose, bra "L"]]

example : verdict shadow = none := by decide +kernel
example : kOps shadow 1 = some [.atom (.label 1)] := by decide +kernel
example : kOps shadow 2 = some [.atom (.label 0)] := by decide +kernel
-- label-twice-in-one-block
example : verdict [kernel [L "L", ret, L "L", ret]]
    = some (.link (.duplicateName "k" "L")) := by decide +kernel
-- label-and-register-share-name
example : verdict [kernel [reg u32 "L", L "L", ret]]
    = some (.link (.duplicateName "k" "L")) := by decide +kernel
-- label-and-inner-register-share-name: in the block, `L` is the register.
def innerReg : List Item :=
  [kernel [L "L", .blockOpen, reg u32 "L", ins "mov" ["u32"] [r "L", n 1], .blockClose, ret]]

example : verdict innerReg = none := by decide +kernel
example : kOps innerReg 0 = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.imm (.s64 1))] := by
  decide +kernel

-- label-inner-wins: `bra L` in the block goes to the block's own label (position 4), not
-- to the earlier label outside (position 1).
def innerWins : List Item :=
  [kernel [reg u32 "v", bra "start", L "L", ins "mov" ["u32"] [r "v", n 2], bra "done", L "start",
     .blockOpen, bra "L", L "L", ins "mov" ["u32"] [r "v", n 3], bra "done", .blockClose,
     L "done", ret]]

example : verdict innerWins = none := by decide +kernel
example : kOps innerWins 3 = some [.atom (.label 4)] := by decide +kernel

/-! ### A name that is declared when it is used wins over a label that comes later -/

def callF : Stmt := ins "call" [] [r "f", .parens []]
def movTo (name : String) : Stmt := ins "mov" ["u32"] [r name, n 1]

-- call-before-label-of-same-name: `f` is still the function.
def callThenLabel : List Item := [func "f" (body := body), kernel [callF, L "f", ret]]

example : verdict callThenLabel = none := by decide +kernel
example : kOps callThenLabel 0 = some [.atom (.func 0), .parens []] := by decide +kernel
-- call-after-label-of-same-name: now `f` is the label. The toy instruction set takes any
-- operand, so the difference shows in what the name resolves to.
example : kOps [func "f" (body := body), kernel [L "f", callF, ret]] 0
    = some [.atom (.label 0), .parens []] := by decide +kernel
-- branch-to-label-named-like-function: likewise, `f` is the function here.
example : kOps [func "f" (body := body), kernel [bra "f", L "f", ret]] 0
    = some [.atom (.func 0)] := by decide +kernel
-- register-then-inner-label-later: `L` is the register.
def regThenLabel : List Item :=
  [kernel [reg u32 "L", .blockOpen, movTo "L", L "L", ret, .blockClose, ret]]

example : verdict regThenLabel = none := by decide +kernel
example : kOps regThenLabel 0 = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.imm (.s64 1))] := by
  decide +kernel
-- branch-to-outer-register: and so it is for `bra`.
example : kOps [kernel [reg u32 "L", .blockOpen, bra "L", L "L", ret, .blockClose, ret]] 0
    = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩)] := by decide +kernel
-- special-register-then-label
example : kOps [kernel [reg u32 "r", ins "mov" ["u32"] [r "r", r "%laneid"], L "%laneid", ret]] 0
    = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.sreg .laneid)] := by decide +kernel

/-! ### A reference to a label is settled by the innermost block that declares the name -/

-- forward-branch-then-register
example : verdict [kernel [.blockOpen, bra "M", reg u32 "M", .blockClose, L "M", ret]]
    = some (.link (.badUse "k" "M")) := by decide +kernel
-- branch-to-earlier-label-then-register
example : verdict [kernel [L "M", ret, .blockOpen, bra "M", reg u32 "M", .blockClose, ret]]
    = some (.link (.badUse "k" "M")) := by decide +kernel
-- forward-branch-to-table
example : verdict [kernel [bra "M", .branchTargets "M" ["N"], L "N", ret]]
    = some (.link (.badUse "k" "M")) := by decide +kernel
-- table-entry-then-register
example : verdict [kernel [.blockOpen, .branchTargets "ts" ["M"], reg u32 "M", .blockClose,
      L "M", ret]]
    = some (.link (.badUse "k" "M")) := by decide +kernel

/-! ### Branch and call tables -/

-- table-unused-unknown-label
example : verdict [kernel [.branchTargets "ts" ["missing"], ret]]
    = some (.link (.unknownName "k" "missing")) := by decide +kernel
-- table-unused
example : verdict [kernel [.branchTargets "ts" ["done"], L "done", ret]] = none := by
  decide +kernel
-- table-used
def tableUsed : List Item :=
  [kernel [reg u32 "i", .branchTargets "ts" ["a", "b"], brx, L "a", ret, L "b", ret]]

example : verdict tableUsed = none := by decide +kernel
example : kOps tableUsed 0 = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.branchTargets [1, 2])] := by
  decide +kernel
-- table-used-before-directive: the name is declared further down, so it is not unknown.
example : verdict [kernel [reg u32 "i", brx, .branchTargets "ts" ["a", "b"], L "a", ret,
      L "b", ret]]
    = some (.link (.badUse "k" "ts")) := by decide +kernel
-- table-label-in-inner-block
example : verdict [kernel [reg u32 "i", .branchTargets "ts" ["a"], brx, .blockOpen, L "a",
      ret, .blockClose, ret]]
    = some (.link (.unknownName "k" "a")) := by decide +kernel
-- table-used-from-inner-block
example : verdict [kernel [reg u32 "i", .branchTargets "ts" ["a"], .blockOpen, brx,
      .blockClose, L "a", ret]] = none := by decide +kernel
-- calltargets-unused-unknown-function
example : verdict [kernel [.callTargets "fs" ["missing"], ret]]
    = some (.link (.unknownName "k" "missing")) := by decide +kernel
-- calltargets-unused
example : verdict [func "f" (body := body), kernel [.callTargets "fs" ["f"], ret]] = none := by
  decide +kernel

-- calltargets-named-like-its-entry: the directive's name is declared before its entries.
example : verdict [func "h" (body := body), kernel [.callTargets "h" ["h"], ret]]
    = some (.link (.badUse "k" "h")) := by decide +kernel
-- branchtargets-names-itself. STRICTER: `ptxas` accepts a table that lists itself.
example : verdict [kernel [.branchTargets "M" ["M"], ret]]
    = some (.link (.badUse "k" "M")) := by decide +kernel
-- directive-without-label has no example: a directive carries its name in the syntax tree.

/-- A kernel that calls through a register, with the directive `dir` labelled `name` before
or after the call. -/
def indirect (name : String) (dir : String → Stmt) (before : Bool) : List Item :=
  let call := ins "call" [] [r "p", .parens [], r name]
  [func "f" (body := body),
   kernel ([reg u64 "p", ins "mov" ["u64"] [r "p", r "f"]] ++
     (if before then [dir name, call] else [call, dir name]) ++ [ret])]

-- calltargets-used-before-directive
example : verdict (indirect "fs" (.callTargets · ["f"]) false)
    = some (.link (.badUse "k" "fs")) := by decide +kernel
example : kOps (indirect "fs" (.callTargets · ["f"]) true) 1
    = some [.atom (.reg ⟨0, ⟨u64, 1⟩⟩), .parens [], .atom (.callTargets [0])] := by decide +kernel
-- prototype-used
example : verdict (indirect "pr" (.callPrototype · [] []) true) = none := by decide +kernel
example : kOps (indirect "pr" (.callPrototype · [] []) true) 1
    = some [.atom (.reg ⟨0, ⟨u64, 1⟩⟩), .parens [], .atom (.prototype 0)] := by decide +kernel
-- prototype-used-before-directive
example : verdict (indirect "pr" (.callPrototype · [] []) false)
    = some (.link (.badUse "k" "pr")) := by decide +kernel

/-! ### Aliases -/

def callBar : Item := kernel [ins "call" [] [r "bar", .parens []], ret]

/-- `bar` declared, `foo` defined, and `bar` an alias of `foo`. -/
def aliased : List Item :=
  [func "bar" (linkage := .visible), func "foo" (body := body) (linkage := .visible),
   .alias "bar" "foo", callBar]

-- alias: the call goes to `foo`, which has a body, and `bar` is not a function of its own.
example : verdict aliased = none := by decide +kernel
example : kOps aliased 0 = some [.atom (.func 0), .parens []] := by decide +kernel
example : ((link toy (modOf aliased)).toOption.map fun m => m.funcs.map (·.name))
    = some ["foo", "k"] := by decide +kernel
example : ((link toy (modOf aliased)).toOption.map fun m =>
      ((m.func? "bar").map fun f => (f.name, f.body.isSome)))
    = some (some ("foo", true)) := by decide +kernel
-- alias-without-declaration
example : verdict [func "foo" (body := body), .alias "bar" "foo", callBar]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-before-definition
example : verdict [func "bar", func "foo", .alias "bar" "foo", func "foo" (body := body),
      kernel [ret]] = none := by decide +kernel
-- alias-of-declaration
example : verdict [func "bar", func "foo" (linkage := .extern), .alias "bar" "foo", kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-with-body
example : verdict [func "bar" (body := body), func "foo" (body := body), .alias "bar" "foo",
      kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-of-entry
example : verdict [func "bar", func "foo" (body := body) (kind := .entry), .alias "bar" "foo",
      kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-of-weak
example : verdict [func "bar", func "foo" (body := body) (linkage := .weak), .alias "bar" "foo",
      kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-prototype-differs
example : verdict [func "bar" [par u32 "a"], func "foo" [par u64 "a"] body, .alias "bar" "foo",
      kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-twice
example : verdict [func "bar", func "foo" (body := body), func "foo2" (body := body),
      .alias "bar" "foo", .alias "bar" "foo2", kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-of-alias. STRICTER: `ptxas` accepts it; the spec wants the aliasee defined.
example : verdict [func "baz", func "bar", func "foo" (body := body), .alias "bar" "foo",
      .alias "baz" "bar", kernel [ret]]
    = some (.link (.badAlias "baz")) := by decide +kernel
-- Not probed (see the script): the alias is defined with a body later.
example : verdict [func "bar", func "foo" (body := body), .alias "bar" "foo",
      func "bar" (body := body), kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel

/-! ### A declaration and a definition of one function must agree -/

/-- `g` declared with one parameter list and defined with another. -/
def declDef (ds es : List VarDecl) : List Item := [func "g" ds, func "g" es body, kernel [ret]]

def mismatch : Option CheckError := some (.link (.inconsistentPrototypes "g"))

-- signature-type-differs
example : verdict (declDef [par u32 "a"] [par u64 "a"]) = mismatch := by decide +kernel
-- signature-names-differ
example : verdict (declDef [par u32 "a"] [par u32 "b"]) = none := by decide +kernel
-- signature-space-differs
example : verdict (declDef [decl .reg u32 "a"] [par u32 "a"]) = mismatch := by decide +kernel
-- signature-linkage-differs
example : verdict [func "g" [par u32 "a"] (linkage := .visible), func "g" [par u32 "a"] body,
      kernel [ret]] = none := by decide +kernel
-- signature-count-differs
example : verdict (declDef [par u32 "a"] [par u32 "a", par u32 "b"]) = mismatch := by
  decide +kernel
-- signature-return-differs
example : verdict [func "g" (ret := [par u32 "r"]), func "g" (ret := [par u64 "r"]) (body := body),
      kernel [ret]] = mismatch := by decide +kernel
-- signature-return-missing
example : verdict [func "g", func "g" (ret := [par u32 "r"]) (body := body), kernel [ret]]
    = mismatch := by decide +kernel
-- signature-natural-alignment: four bytes is what a `.u32` has anyway.
def aligned (a : Nat) : VarDecl := { par u32 "a" with align := some a }

example : verdict (declDef [aligned 4] [par u32 "a"]) = none := by decide +kernel
-- signature-alignment-differs
example : verdict (declDef [aligned 8] [par u32 "a"]) = mismatch := by decide +kernel
-- signature-array-size-differs
def bytes (k : Nat) : VarDecl := { par b8 "a" with dims := [some k] }

example : verdict (declDef [bytes 8] [bytes 16]) = mismatch := by decide +kernel
-- signature-array-same-bytes
example : verdict (declDef [bytes 8] [par b64 "a"]) = mismatch := by decide +kernel
-- signature-signedness-differs
example : verdict (declDef [par u32 "a"] [par s32 "a"]) = mismatch := by decide +kernel
-- signature-two-declarations-differ
example : verdict [func "g" [par u32 "a"] (linkage := .extern),
      func "g" [par u64 "a"] (linkage := .extern), kernel [ret]] = mismatch := by decide +kernel
-- declaration-after-definition
example : verdict [func "g" [par u32 "a"] body, func "g" [par u32 "a"], kernel [ret]]
    = some (.link (.duplicateName "" "g")) := by decide +kernel
-- signature-kind-differs
example : verdict [func "g", func "g" (body := body) (kind := .entry)] = mismatch := by
  decide +kernel
-- function-defined-twice
example : verdict [func "g" (body := body), func "g" (body := body), kernel [ret]]
    = some (.link (.duplicateName "" "g")) := by decide +kernel
-- extern-function-defined
example : verdict [func "g" (linkage := .extern), func "g" (body := body), kernel [ret]]
    = some (.link (.externDefined "g")) := by decide +kernel
-- extern-function-with-body
example : verdict [func "g" (body := body) (linkage := .extern), kernel [ret]]
    = some (.link (.externDefined "g")) := by decide +kernel
-- extern-declared-again-without-linkage
example : verdict [func "g" (linkage := .extern), func "g", kernel [ret]]
    = some (.link (.inconsistentPrototypes "g")) := by decide +kernel
-- extern-declared-twice
example : verdict [func "g" (linkage := .extern), func "g" (linkage := .extern), kernel [ret]]
    = none := by decide +kernel
-- function-never-defined
example : verdict [func "g", kernel [ret]] = some (.link (.undefinedFunction "g")) := by
  decide +kernel
-- extern-function-never-defined: it can be called, and has no body.
example : verdict [func "g" (linkage := .extern), kernel [ins "call" [] [r "g", .parens []], ret]]
    = none := by decide +kernel

/-! ### The first declaration of a function fixes its linkage -/

/-- The linkage of a function of the linked module. -/
def linkageIn (items : List Item) (name : String) : Option Linkage :=
  (link toy (modOf items)).toOption.bind fun m => (m.func? name).map (·.linkage)

-- linkage-from-declaration: the function is weak, as its declaration says.
def weakDeclared : List Item :=
  [func "f" (linkage := .weak), func "f" (body := body), kernel [ret]]

example : verdict weakDeclared = none := by decide +kernel
example : linkageIn weakDeclared "f" = some .weak := by decide +kernel
-- linkage-added-by-definition
example : verdict [func "f", func "f" (body := body) (linkage := .weak), kernel [ret]]
    = some (.link (.inconsistentPrototypes "f")) := by decide +kernel
-- linkage-changed-by-definition
example : verdict [func "f" (linkage := .weak), func "f" (body := body) (linkage := .visible),
      kernel [ret]]
    = some (.link (.inconsistentPrototypes "f")) := by decide +kernel
-- alias-of-weak-declaration
example : verdict [func "bar" (linkage := .visible), func "foo" (linkage := .weak),
      func "foo" (body := body), .alias "bar" "foo", kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel

/-! ### At module level a name is known from its declaration on -/

def callG : Stmt := ins "call" [] [r "g", .parens []]

-- call-before-declaration
example : verdict [kernel [callG, ret], func "g" (body := body)]
    = some (.link (.unknownName "k" "g")) := by decide +kernel
-- call-declared-defined-later
example : verdict [func "g", kernel [callG, ret], func "g" (body := body)] = none := by
  decide +kernel
-- call-self
example : verdict [func "g" (body := some [callG, ret]), kernel [ret]] = none := by
  decide +kernel
-- calltargets-before-declaration
example : verdict [kernel [.callTargets "fs" ["g"], ret], func "g" (body := body)]
    = some (.link (.unknownName "k" "g")) := by decide +kernel
-- calltargets-shadowed-by-register
example : verdict [func "f" (body := body), kernel [reg b32 "f", .callTargets "fs" ["f"], ret]]
    = some (.link (.badUse "k" "f")) := by decide +kernel

def storeX : List Stmt :=
  [reg u32 "r", ins "mov" ["u32"] [r "r", n 1], ins "st" ["global", "u32"] [mem "x", r "r"], ret]

-- global-used
example : verdict [.var (decl .global u32 "x"), kernel storeX] = none := by decide +kernel
-- global-before-declaration
example : verdict [kernel storeX, .var (decl .global u32 "x")]
    = some (.link (.unknownName "k" "x")) := by decide +kernel
-- alias-before-declarations
example : verdict [.alias "bar" "foo", func "bar", func "foo" (body := body), kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-before-alias-declaration
example : verdict [func "foo" (body := body), .alias "bar" "foo", func "bar", kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- alias-before-aliasee-declaration
example : verdict [func "bar", .alias "bar" "foo", func "foo" (body := body), kernel [ret]]
    = some (.link (.badAlias "bar")) := by decide +kernel
-- call-alias-before-directive: the alias is resolved wherever it is used.
def aliasLater : List Item :=
  [func "bar", func "foo" (body := body), callBar, .alias "bar" "foo"]

example : verdict aliasLater = none := by decide +kernel
example : kOps aliasLater 0 = some [.atom (.func 0), .parens []] := by decide +kernel
-- global-and-function-share-name
example : verdict [.var (decl .global u32 "f"), func "f" (body := body), kernel [ret]]
    = some (.link (.duplicateName "" "f")) := by decide +kernel
-- function-and-global-share-name
example : verdict [func "f" (body := body), .var (decl .global u32 "f"), kernel [ret]]
    = some (.link (.duplicateName "" "f")) := by decide +kernel
-- global-declared-twice
example : verdict [.var (decl .global u32 "x"), .var (decl .global u32 "x"), kernel [ret]]
    = some (.link (.duplicateName "" "x")) := by decide +kernel
-- function-named-like-special-register
example : verdict [func "%tid" (body := body), kernel [ret]]
    = some (.link (.duplicateName "" "%tid")) := by decide +kernel
-- global-named-like-special-register
example : verdict [.var (decl .global u32 "%tid"), kernel [ret]]
    = some (.link (.duplicateName "" "%tid")) := by decide +kernel
-- parameter-and-label-named-like-special-registers
example : verdict [func "k" [par u32 "%tid"] (some [L "%laneid", ret]) (kind := .entry)] = none := by
  decide +kernel
-- parameter-hides-global
example : verdict [.var (decl .global u32 "x"),
      func "k" [par u32 "x"] body (kind := .entry)] = none := by decide +kernel
-- register-named-like-special-register: the declaration hides `%tid`.
def ownTid : List Item := [kernel [reg u32 "%tid", ins "mov" ["u32"] [r "%tid", n 1], ret]]

example : verdict ownTid = none := by decide +kernel
example : kOps ownTid 0 = some [.atom (.reg ⟨0, ⟨u32, 1⟩⟩), .atom (.imm (.s64 1))] := by
  decide +kernel

/-! ### Guards -/

def guarded (negated : Bool) (pred : String) : List Item :=
  [kernel [ins "bra" [] [r "done"] (guard := some { pred, negated }), L "done", ret]]

/-- The guard of the first instruction of the kernel `k`. -/
def kGuard (items : List Item) : Option (Option (PredRef × Bool)) :=
  (link toy (modOf items)).toOption.bind fun m => (m.func? "k").bind fun f =>
    ((f.body.getD [])[0]?).map (·.guard)

-- guard-special-register
example : verdict (guarded false "%is_explicit_cluster") ⟨8, 0⟩ 90 = none := by decide +kernel
example : kGuard (guarded false "%is_explicit_cluster")
    = some (some (.sreg .isExplicitCluster, false)) := by decide +kernel
-- guard-special-register-negated
example : verdict (guarded true "%is_explicit_cluster") = none := by decide +kernel
example : kGuard (guarded true "%is_explicit_cluster")
    = some (some (.sreg .isExplicitCluster, true)) := by decide +kernel
-- guard-special-register-not-predicate
example : verdict (guarded false "%laneid") = some (.link (.badGuard "k" "%laneid")) := by
  decide +kernel
-- guard-special-register-too-early
example : verdict (guarded false "%is_explicit_cluster") ⟨7, 7⟩ 80
    = some (.unavailable "k" 0 ⟨"%is_explicit_cluster"⟩) := by decide +kernel

/-! ### Declarations -/

-- b128-register-before-8.3
example : verdict [kernel [reg b128 "r", ret]] ⟨8, 0⟩ 90
    = some (.unavailableType "k" "r" ⟨".b128"⟩) := by decide +kernel
-- b128-global-before-8.3
example : verdict [.var (decl .global b128 "g"), kernel [ret]] ⟨8, 0⟩ 90
    = some (.unavailableType "" "g" ⟨".b128"⟩) := by decide +kernel
-- b128-parameter-before-8.3
example : verdict [func "g" [par b128 "a"] body, kernel [ret]] ⟨8, 0⟩ 90
    = some (.unavailableType "g" "a" ⟨".b128"⟩) := by decide +kernel
-- b128-extern-parameter-before-8.3. STRICTER: `ptxas` lets the declaration pass.
example : verdict [func "g" [par b128 "a"] (linkage := .extern), kernel [ret]] ⟨8, 0⟩ 90
    = some (.unavailableType "g" "a" ⟨".b128"⟩) := by decide +kernel
-- b128-register-from-8.3
example : verdict [kernel [reg b128 "r", ret]] ⟨8, 3⟩ 90 = none := by decide +kernel
-- register-alignment-not-power-of-two
def regAligned (a : Nat) : Stmt := .decl { decl .reg u32 "r" with align := some a }

example : verdict [kernel [regAligned 3, ret]] = some (.badType "k" "r") := by decide +kernel
-- register-alignment
example : verdict [kernel [regAligned 4, ret]] = none := by decide +kernel
-- pointer-alignment-not-power-of-two
def pointer (a : Nat) : Item :=
  func "k" [{ par u64 "x" with ptr := some { space := some .global, align := some a } }] body
    (kind := .entry)

example : verdict [pointer 3] = some (.badType "k" "x") := by decide +kernel
-- pointer-alignment
example : verdict [pointer 4] = none := by decide +kernel
-- prototype-alignment-not-power-of-two
example : verdict [kernel [.callPrototype "p" [] [{ par u32 "_" with align := some 3 }], ret]]
    = some (.badType "k" "_") := by decide +kernel
-- prototype-b128-before-8.3. STRICTER: `ptxas` lets the prototype pass.
example : verdict [kernel [.callPrototype "p" [] [par b128 "_"], ret]] ⟨8, 0⟩ 90
    = some (.unavailableType "k" "_" ⟨".b128"⟩) := by decide +kernel

/-! ### Special registers have versions too -/

def readsCluster : List Item :=
  [kernel [reg u32 "r", ins "mov" ["u32"] [r "r", .atom (.ident "%clusterid" (some 0))], ret]]

-- special-register-too-early
example : verdict readsCluster ⟨7, 7⟩ 80 = some (.unavailable "k" 0 ⟨"%clusterid"⟩) := by
  decide +kernel
-- special-register
example : verdict readsCluster ⟨7, 8⟩ 90 = none := by decide +kernel

/-! ### A `.target` after the first -/

/-- A `.target` directive in a function body. -/
def tgt (sm : Nat) (texMode : Option TexMode := none) : Stmt :=
  .target { arch := ⟨sm, .base⟩, options := { texMode } }

/-- `mov.u32 r, %clusterid.x`, which needs `sm_90`. -/
def cluster : Stmt := ins "mov" ["u32"] [r "r", .atom (.ident "%clusterid" (some 0))]

/-- A module whose header names the given targets, each with its texturing mode. -/
def headed (first : Nat × Option TexMode) (more : List (Nat × Option TexMode))
    (items : List Item) : Module :=
  let target (t : Nat × Option TexMode) : Target :=
    { arch := ⟨t.1, .base⟩, options := { texMode := t.2 } }
  { modOf items with target := target first, moreTargets := more.map target }

/-- The architecture each instruction of the kernel `k` is linked under. -/
def kArchs (m : Module) : Option (List Nat) :=
  (link toy m).toOption.bind fun m => (m.func? "k").map fun f =>
    (f.body.getD []).map (·.config.arch.num)

-- target-too-low
example : verdict [kernel [reg u32 "r", cluster, ret]] ⟨9, 2⟩ 80
    = some (.unavailable "k" 0 ⟨"%clusterid"⟩) := by decide +kernel
-- target-in-body: the directive counts from where it stands.
def raised : List Item := [kernel [reg u32 "r", ins "mov" ["u32"] [r "r", n 1], tgt 90, cluster, ret]]

example : verdict raised ⟨9, 2⟩ 80 = none := by decide +kernel
example : kArchs (modOf raised ⟨9, 2⟩ 80) = some [80, 90, 90] := by decide +kernel
-- The function keeps the configuration it begins under, and the module lists both targets.
example : ((link toy (modOf raised ⟨9, 2⟩ 80)).toOption.bind (·.func? "k")).map (·.config.arch.num)
    = some 80 := by decide +kernel
example : ((link toy (modOf raised ⟨9, 2⟩ 80)).toOption.map fun m => m.archs.map (·.num))
    = some [80, 90] := by decide +kernel
-- target-in-body-after-use
example : verdict [kernel [reg u32 "r", cluster, tgt 90, ret]] ⟨9, 2⟩ 80
    = some (.unavailable "k" 0 ⟨"%clusterid"⟩) := by decide +kernel
-- target-in-body-holds-for-next-function
example : verdict [kernel [tgt 90, ret],
      func "j" (body := some [reg u32 "r", cluster, ret]) (kind := .entry)] ⟨9, 2⟩ 80
    = none := by decide +kernel
-- target-in-block-holds-after-block
example : verdict [kernel [reg u32 "r", .blockOpen, tgt 90, .blockClose, cluster, ret]] ⟨9, 2⟩ 80
    = none := by decide +kernel
-- target-in-body-lowers: the last directive counts, not the highest.
example : verdict [kernel [reg u32 "r", tgt 80, cluster, ret]] ⟨9, 2⟩ 90
    = some (.unavailable "k" 0 ⟨"%clusterid"⟩) := by decide +kernel
-- target-in-body-unknown-in-version
example : verdict [kernel [tgt 90, ret]] ⟨7, 0⟩ 80 = some (.badTarget ⟨90, .base⟩ ⟨7, 0⟩) := by
  decide +kernel
-- target-second-in-header
def twoTargets : Module := headed (80, none) [(90, none)] [kernel [reg u32 "r", cluster, ret]]

example : checkError table twoTargets = none := by decide +kernel
example : kArchs twoTargets = some [90, 90] := by decide +kernel
-- target-map-f64-to-f32
example : checkError table
      { modOf [kernel [ret]] with target := { arch := ⟨80, .base⟩, options := { mapF64ToF32 := true } } }
    = some (.badTargetOptions ⟨80, .base⟩) := by decide +kernel

/-! ### A module has one texturing mode -/

def sampler : Item := .var { space := .global, type := .samplerref, name := "s" }

-- samplerref-in-unified-mode
example : verdict [sampler] = some (.badType "" "s") := by decide +kernel
-- samplerref-in-independent-mode
example : checkError table (headed (80, some .independent) [] [sampler]) = none := by
  decide +kernel
-- texmode-from-second-header-target
example : checkError table (headed (80, none) [(90, some .independent)] [sampler]) = none := by
  decide +kernel
-- texmode-two-in-header
example : checkError table (headed (80, some .unified) [(90, some .independent)] [])
    = some (.badTargetOptions ⟨90, .base⟩) := by decide +kernel
-- texmode-in-body-is-the-default
example : verdict [kernel [tgt 90 (some .unified), ret]] ⟨9, 2⟩ 80 = none := by decide +kernel
-- texmode-in-body-differs
example : verdict [kernel [tgt 90 (some .independent), ret]] ⟨9, 2⟩ 80
    = some (.badTargetOptions ⟨90, .base⟩) := by decide +kernel
-- texmode-in-body-repeats-header
example : checkError table
      (headed (80, some .independent) [] [kernel [tgt 90 (some .independent), ret]])
    = none := by decide +kernel

/-! ### A module variable can be declared `.extern` several times and defined once -/

/-- A declaration of the global `x`. -/
def gx (linkage : Linkage) (t : DataType := u32) (dims : List (Option Nat) := []) : VarDecl :=
  { decl .global t "x" with linkage, dims }

/-- A kernel that stores to `x`. -/
def store : Item := kernel [reg u32 "r", ins "st" ["global", "u32"] [mem "x", r "r"], ret]

/-- The variables of the linked module, with their linking directives. -/
def gvars (items : List Item) : Option (List (String × Linkage)) :=
  (link toy (modOf items)).toOption.map fun m => m.vars.map fun d => (d.name, d.decl.linkage)

-- extern-variable-twice: one variable.
example : verdict [.var (gx .extern), .var (gx .extern), store] = none := by decide +kernel
example : gvars [.var (gx .extern), .var (gx .extern), store] = some [("x", .extern)] := by
  decide +kernel
example : kOps [.var (gx .extern), .var (gx .extern), store] 0
    = some [.brackets [.atom (.var ⟨.module, 0, .global⟩)], .atom (.reg ⟨0, ⟨u32, 1⟩⟩)] := by
  decide +kernel
-- extern-variable-then-visible-definition: the definition is kept.
example : verdict [.var (gx .extern), .var (gx .visible)] = none := by decide +kernel
example : gvars [.var (gx .extern), .var (gx .visible)] = some [("x", .visible)] := by
  decide +kernel
-- variable-known-from-first-declaration
example : verdict [.var (gx .extern), store, .var (gx .visible)] = none := by decide +kernel
-- variable-defined-twice
example : verdict [.var (gx .visible), .var (gx .weak)]
    = some (.link (.duplicateName "" "x")) := by decide +kernel
-- extern-variable-then-plain-definition
example : verdict [.var (gx .extern), .var (gx .none)]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- plain-definition-then-extern-variable. STRICTER: `ptxas` accepts this order.
example : verdict [.var (gx .none), .var (gx .extern)]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- extern-variable-type-differs
example : verdict [.var (gx .extern), .var (gx .extern s32)]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- extern-variable-size-differs
example : verdict [.var (gx .extern u32 [some 4]), .var (gx .extern u32 [some 8])]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- extern-variable-scalar-and-array
example : verdict [.var (gx .extern), .var (gx .extern u32 [some 1])]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- extern-variable-open-size
example : verdict [.var (gx .extern u32 [none]), .var (gx .extern u32 [some 8])] = none := by
  decide +kernel
-- extern-variable-space-differs. STRICTER: `ptxas` does not compare the state space.
example : verdict [.var (gx .extern), .var { gx .extern with space := .const }]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- extern-variable-alignment-differs. STRICTER: `ptxas` does not compare the alignment.
example : verdict [.var (gx .extern), .var { gx .extern with align := some 8 }]
    = some (.link (.inconsistentVariable "x")) := by decide +kernel
-- An alignment that is the default written out is the same alignment.
example : verdict [.var (gx .extern), .var { gx .extern with align := some 4 }] = none := by
  decide +kernel
-- extern-variable-with-initializer
def initOne : List InitItem := [.value (.const (.int 1))]

example : verdict [.var { gx .extern with init := initOne }] = some (.badLinkage "" "x") := by
  decide +kernel

/-! ### Linking directives only where they are allowed -/

-- common-function
example : verdict [func "f" (body := body) (linkage := .common)]
    = some (.badLinkage "" "f") := by decide +kernel
-- common-kernel
example : verdict [func "k" (body := body) (linkage := .common) (kind := .entry)]
    = some (.badLinkage "" "k") := by decide +kernel
-- common-global
example : verdict [.var (gx .common)] = none := by decide +kernel
-- common-const
example : verdict [.var { gx .common with space := .const, init := initOne }]
    = some (.badLinkage "" "x") := by decide +kernel
-- common-shared
example : verdict [.var { gx .common with space := .shared }]
    = some (.badLinkage "" "x") := by decide +kernel
-- common-texref
example : verdict [.var { linkage := .common, space := .global, type := .texref, name := "t" }]
    = some (.badLinkage "" "t") := by decide +kernel
-- weak-const
example : verdict [.var { gx .weak with space := .const, init := initOne }] = none := by
  decide +kernel
-- linkage-on-register
example : verdict [kernel [.decl { decl .reg u32 "a" with linkage := .visible }, ret]]
    = some (.badLinkage "k" "a") := by decide +kernel
-- linkage-on-local
example : verdict [kernel [.decl { decl .local u32 "a" with linkage := .visible }, ret]]
    = some (.badLinkage "k" "a") := by decide +kernel
-- linkage-on-parameter
example : verdict [func "k" [{ par u32 "a" with linkage := .weak }] body (kind := .entry)]
    = some (.badLinkage "k" "a") := by decide +kernel

/-! ### A decoder sees whether an instruction is guarded

The kernel evaluates guards, but PTX forbids a guard on some instructions: `ptxas`
rejects `@p st.param.b32 [arg], x` where `arg` is passed to a function (7.1;
`scripts/probes/operands.sh`). That is a rule of the instruction, so the decoder is told
whether there is a guard. -/

/-- The toy decoder, except that it rejects a guarded `st`. -/
def noGuardedStore : Decoder LInstr :=
  { toy with decode := fun cfg i =>
      if i.guarded && i.opcode == "st" then .error (.invalid "a guard on st")
      else toy.decode cfg i }

def storeUnder (guard : Option Guard) : List Stmt :=
  [regB32 "%a", .decl (decl .reg pred "%p"), ins "st" ["b32"] [r "%a", r "%a"] guard]

example : (link noGuardedStore (one (storeUnder none))).toOption.isSome = true := by decide +kernel
example : (match link noGuardedStore (one (storeUnder (some { pred := "%p" }))) with
      | .ok _ => none
      | .error e => some e)
    = some (.decode "f" 0 (.invalid "a guard on st")) := by decide +kernel
-- The flag says that there is a guard, and nothing about it.
example : (link toy (one (storeUnder (some { pred := "%p", negated := true })))).toOption.map
      (fun m => m.funcs.map fun f => (f.body.getD []).map fun st => st.instr.guarded)
    = some [[true]] := by decide +kernel

/-! ### A component selector needs a vector -/

/-- A register of two or four `.u32`. -/
def vreg (len : Nat) (name : String) : Stmt := .decl { decl .reg u32 name with type := .data ⟨u32, len⟩ }
def sel (name : String) (i : Fin 4) : Operand := .atom (.ident name (some i))
def movU32 (dst src : Operand) : Stmt := ins "mov" ["u32"] [dst, src]

-- selector-on-vector
example : verdict [kernel [vreg 4 "v", reg u32 "r", movU32 (r "r") (sel "v" 3),
    movU32 (sel "v" 0) (r "r"), movU32 (r "r") (sel "%tid" 3), ret]] = none := by
  decide +kernel
-- selector-on-scalar-register
example : verdict [kernel [reg u32 "r", reg u32 "a", movU32 (r "r") (sel "a" 0), ret]]
    = some (.link (.badUse "k" "a")) := by decide +kernel
-- selector-on-scalar-destination
example : verdict [kernel [reg u32 "r", reg u32 "a", movU32 (sel "a" 0) (r "r"), ret]]
    = some (.link (.badUse "k" "a")) := by decide +kernel
-- selector-on-scalar-special-register
example : verdict [kernel [reg u32 "r", movU32 (r "r") (sel "%laneid" 0), ret]]
    = some (.link (.badUse "k" "%laneid")) := by decide +kernel
-- selector-beyond-vector: `ptxas` crashes.
example : verdict [kernel [vreg 2 "v", reg u32 "r", movU32 (r "r") (sel "v" 2), ret]]
    = some (.link (.badUse "k" "v")) := by decide +kernel
-- selector-beyond-vector-destination: STRICTER, `ptxas` accepts the write.
example : verdict [kernel [vreg 2 "v", reg u32 "r", movU32 (sel "v" 2) (r "r"), ret]]
    = some (.link (.badUse "k" "v")) := by decide +kernel

end PTX.Tests.Linked
