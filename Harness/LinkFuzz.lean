module

public import PTXLean.Core
public import Harness.Print

/-!
# Comparing `check` with the assembler on random modules

`lake exe linkfuzz [COUNT] [SEED] [DIR]` generates `COUNT` small modules, asks the core
(`PTX.check`) and `ptxas -c` whether each is valid, and reports every module on which they
disagree. Module `i` is determined by `SEED + i`, so a report can be reproduced. With `DIR`
the modules are written there and kept.

What is compared is the part of validity the core decides without an instruction set: names,
scopes, labels, tables, functions, aliases, linkage, repeated declarations of variables, the
target in force, and declarations: where a state space may be declared, array shapes and
initializers. The modules use six instructions, for which a small decoder stands in
for the real one, and one feature that depends on the target, the special register
`%clusterid`.

How a module is made: first one that is valid by construction, then up to three random
changes to it (move or delete something, rename one use of a name, change a linkage, a
type, a shape or an initializer, add a `.target`, and so on). About half of the changed modules are invalid, each in one small way.

Limits:

* Only the verdict is compared, accept or reject. Two sides that accept a module may still
  resolve a name differently; that needs the generated code or a run, and is covered by
  hand in `scripts/probes/linking.sh` where it came up.
* A module is left out (`skipped`) when its verdict depends on a rule the core does not
  have yet: the typing of a call against the callee's signature, or an operand shape the
  small decoder does not know.
* A module on which the assembler crashes or reports an internal error gives no verdict.
* Where the core is stricter than the assembler on purpose, the module is counted apart.
  It counts as such only if the core's error is of the expected kind and the module is
  valid for the core once exactly those causes are taken out (`explained`).
-/

public section

namespace PTX.LinkFuzz

/-! ## A small instruction set -/

def u32 : VarType := ⟨.u32, 1⟩
def u64 : VarType := ⟨.u64, 1⟩

/-- The six instructions the generated modules use. `invalid` is for what the assembler is
known to reject, `unsupported` for shapes whose verdict has not been pinned down. -/
def decode (_ : Config) (i : LInstr) : Except DecodeError LInstr :=
  match i.opcode, i.mods, i.operands with
  | "ret", [], [] => .ok i
  | "bra", [], [.atom (.label _)] => .ok i
  | "bra", [], [.atom _] => .error (.invalid "bra needs a label")
  | "mov", ["u32"], [.atom (.reg r none), .atom (.imm _)] =>
    if r.type = u32 then .ok i else .error (.invalid "mov.u32 needs a 32-bit register")
  | "mov", ["u32"], [.atom _, .atom (.imm _)] => .error (.invalid "mov needs a register")
  | "mov", ["u32"], [.atom (.reg r none), .atom (.sreg _ (some _))] =>
    if r.type = u32 then .ok i else .error (.invalid "mov.u32 needs a 32-bit register")
  | "mov", ["u32"], _ => .error (.unsupported "a move of this operand")
  | "call", [], [.atom (.func _), .parens []] => .ok i
  | "call", [], [.atom _, .parens []] => .error (.invalid "call needs a function")
  | "call", [], [.atom (.reg r none), .parens [], .atom (.callTargets _)] =>
    -- The assembler takes a 32-bit register here too.
    if r.type = u64 ∨ r.type = u32 then .ok i
    else .error (.unsupported "an indirect call through this register")
  | "call", [], [.atom (.func _), .parens [], .atom (.callTargets _)] =>
    .error (.unsupported "a direct call with a target list")
  | "call", [], [.atom _, .parens [], .atom _] => .error (.invalid "not an indirect call")
  | "brx", ["idx"], [.atom (.reg r none), .atom (.branchTargets _)] =>
    if r.type = u32 then .ok i else .error (.invalid "brx.idx needs a 32-bit index")
  | "brx", ["idx"], [.atom _, .atom _] => .error (.invalid "brx.idx needs an index and a table")
  | "st", ["global", "u32"], [.brackets [.atom (.var v _)], .atom (.reg r none)] =>
    if v.space = .global ∧ r.type = u32 then .ok i
    else .error (.unsupported "a store through this operand")
  | "st", ["global", "u32"], [.brackets [.atom (.reg a none)], .atom (.reg r none)] =>
    if a.type = u64 ∧ r.type = u32 then .ok i
    else .error (.unsupported "a store through this operand")
  | "st", ["global", "u32"], _ => .error (.unsupported "a store through this operand")
  | _, _, _ => .error (.unknownOpcode i.opcode)

def decoder : Decoder LInstr := { decode, features := fun _ => [] }

/-- Every feature is available on every target, except `%clusterid`, which needs `sm_90`. -/
def table : FeatureTable := fun f =>
  if f.name == "%clusterid" then some [{ since := ⟨7, 8⟩, rule := .atLeast 90 }]
  else some [{ since := ⟨7, 0⟩, rule := .all }]

/-! ## Random choices -/

abbrev Gen := StateM StdGen

instance : Inhabited Linkage := ⟨.none⟩
instance : Inhabited DataType := ⟨.u32⟩
instance : Inhabited StateSpace := ⟨.global⟩

/-- A number below `n` (0 if `n` is 0). -/
def rand (n : Nat) : Gen Nat :=
  if n = 0 then pure 0 else modifyGet fun g => randNat g 0 (n - 1)

def chance (num den : Nat) : Gen Bool := do return (← rand den) < num

def pick {α : Type} [Inhabited α] (l : List α) : Gen α := do return l[(← rand l.length)]!

/-- Each element with probability `num / den`. -/
def subset {α : Type} (num den : Nat) (l : List α) : Gen (List α) :=
  l.filterM fun _ => chance num den

/-! ## A module that is valid by construction -/

def name (n : String) : Operand := .atom (.ident n)
def ins (opcode : String) (mods : List String) (operands : List Operand)
    (guard : Option Guard := none) : Stmt :=
  .instr { guard, opcode, mods, operands }

def mov : Stmt := ins "mov" ["u32"] [name "r", .const (.int 1)]
def cluster : Stmt := ins "mov" ["u32"] [name "r", .atom (.ident "%clusterid" (some 0))]
def targetOf (sm : Nat) (texMode : Option TexMode := none) : Target :=
  { arch := ⟨sm, .base⟩, options := { texMode } }
def ret : Stmt := ins "ret" [] []
def reg (t : DataType) (n : String) : Stmt := .decl { space := .reg, type := .data ⟨t, 1⟩, name := n }

/-- What a statement may refer to where it stands. -/
structure Ctx where
  labels  : List String := []
  funcs   : List String := []
  globals : List String := []

/-- One statement, or a few that belong together. `depth` bounds the nesting of blocks. -/
def genStmt : (depth : Nat) → Ctx → Gen (List Stmt)
  | depth, ctx => do
    match ← rand 9 with
    | 2 =>
      if ctx.labels.isEmpty then return [mov]
      let guard ← if ← chance 1 3 then pure (some { pred := "p", negated := ← chance 1 2 : Guard })
                  else pure none
      return [ins "bra" [] [name (← pick ctx.labels)] guard]
    | 3 =>
      if ctx.funcs.isEmpty then return [mov]
      return [ins "call" [] [name (← pick ctx.funcs), .parens []]]
    | 4 =>
      if ctx.globals.isEmpty then return [mov]
      return [ins "st" ["global", "u32"] [.brackets [.atom (.ident (← pick ctx.globals))], name "r"]]
    | 5 =>
      match depth with
      | 0 => return [mov]
      | depth + 1 =>
        let own ← subset 1 3 ["L", "M", "N"]
        let ctx := { ctx with labels := own ++ ctx.labels }
        let groups ← (List.range ((← rand 3) + 1)).mapM fun _ => genStmt depth ctx
        -- Each label of the block goes in front of one of its statements.
        let groups ← own.foldlM (init := groups ++ [[mov]]) fun gs l => do
          let at_ ← rand gs.length
          return gs.take at_ ++ [[.label l]] ++ gs.drop at_
        return [.blockOpen] ++ groups.flatten ++ [.blockClose]
    | 6 =>
      if ctx.labels.isEmpty then return [mov]
      let t := "t" ++ toString (← rand 1000)
      let entries ← (List.range ((← rand 2) + 1)).mapM fun _ => pick ctx.labels
      let use := if ← chance 2 3 then [ins "brx" ["idx"] [name "r", name t]] else []
      return [.branchTargets t entries] ++ use
    | 7 =>
      if ctx.funcs.isEmpty then return [mov]
      let t := "t" ++ toString (← rand 1000)
      let use := if ← chance 2 3 then [ins "call" [] [name "q", .parens [], name t]] else []
      return [.callTargets t [← pick ctx.funcs]] ++ use
    | 8 => return [cluster]
    | 0 =>
      -- The module starts on `sm_120`; these keep `%clusterid` available.
      if ← chance 1 4 then return [.target (targetOf (← pick [90, 100, 120]))] else return [mov]
    | _ => return [mov]

/-- A function body: three registers, a block of statements with labels, and `ret`. -/
def genBody (ctx : Ctx) : Gen (List Stmt) := do
  let own ← subset 1 2 ["L", "M", "N"]
  let ctx := { ctx with labels := own }
  let groups ← (List.range ((← rand 5) + 1)).mapM fun _ => genStmt 2 ctx
  let groups ← own.foldlM (init := groups ++ [[ret]]) fun gs l => do
    let at_ ← rand gs.length
    return gs.take at_ ++ [[.label l]] ++ gs.drop at_
  return [reg .u32 "r", reg .pred "p", reg .u64 "q"] ++ groups.flatten

/-- `{ ... }` in an initializer. -/
def br (items : List InitItem) : List InitItem := [.open] ++ items ++ [.close]

instance : Inhabited InitItem := ⟨.close⟩

/-- A `.global` variable that is valid by construction: a type, perhaps an array shape, and
perhaps an initializer that fits both. -/
def genVar (n : String) : Gen VarDecl := do
  let t ← pick [DataType.u32, .u32, .u32, .u64, .u8, .f32, .b32, .s16]
  let v (k : Nat) : InitItem := .value (.const (if t == .f32 then .float k else .int k))
  let (dims, init) ← pick
    [([], []), ([], []), ([], []), ([], [v 1]), ([some 2], []), ([some 3], br [v 1, v 2]),
     ([none], br [v 1, v 2]), ([some 2, some 2], br (br [v 1, v 2] ++ br [v 3])),
     ([none, some 2], br (br [v 1, v 2] ++ br [v 3, v 4]))]
  return { space := .global, type := .data ⟨t, 1⟩, name := n, dims, init }

def func (n : String) (linkage : Linkage) (body : Option (List Stmt))
    (kind : FuncKind := .func) : Item :=
  .func { kind, linkage, name := n, body }

/-- A valid module: some globals, some functions (declared, defined, or both), perhaps an
alias, and a kernel. Everything is declared before it is used. -/
def genModule : Gen Module := do
  let globals ← subset 1 2 ["x", "y"]
  let mut items : List Item := []
  for g in globals do
    -- A definition, `.extern` declarations, or both; with both the definition is not hidden.
    let d ← genVar g
    let decl (linkage : Linkage) : Item :=
      .var (if linkage == .extern then { d with linkage, init := [] } else { d with linkage })
    let externs := List.replicate (← rand 3) (decl .extern)
    if externs.isEmpty then items := items ++ [decl (← pick [.none, .none, .visible, .weak, .common])]
    else if ← chance 1 2 then items := items ++ externs
    else
      let def_ := decl (← pick [.visible, .weak, .common])
      let at_ ← rand (externs.length + 1)
      items := items ++ externs.take at_ ++ [def_] ++ externs.drop at_
  -- A variable that holds the address of an earlier one.
  if !globals.isEmpty && (← chance 1 3) then
    let value : InitValue := .addr (← pick globals) (.int (← pick [0, 0, 4])) (← chance 1 3)
    let (t, mask) ← pick [(DataType.u64, none), (.u64, none), (.u32, none), (.u8, some 0xFF00)]
    items := items ++ [.var { space := ← pick [.global, .global, .const], type := .data ⟨t, 1⟩,
                              name := "w", init := [.value value mask] }]
  let mut callable : List String := []
  let mut later : List Item := []
  let mut aliasable : List String := []
  for f in ["f", "g", "h"] do
    if ← chance 1 3 then continue
    let ctx : Ctx := { funcs := f :: callable, globals }
    let first ← pick [Linkage.none, .visible, .weak]
    let again ← pick [Linkage.none, first]
    match ← rand 4 with
    | 0 =>
      items := items ++ [func f first (some (← genBody ctx))]
    | 1 =>
      items := items ++ [func f first none, func f again (some (← genBody ctx))]
    | 2 =>
      -- Declared now, defined after the kernel.
      items := items ++ [func f first none]
      later := later ++ [func f again (some (← genBody ctx))]
    | _ =>
      items := items ++ [func f .extern none]
    callable := f :: callable
    if first != .weak && !(items.getLast?.map fun
        | .func g => g.linkage == .extern
        | _ => false).getD false then
      aliasable := f :: aliasable
  if !aliasable.isEmpty && (← chance 1 3) then
    items := items ++ [func "b" .visible none, .alias "b" (← pick aliasable)]
    callable := "b" :: callable
  let kernel := func "k" .none (some (← genBody { funcs := callable, globals })) (kind := .entry)
  return {
    version := ⟨9, 2⟩
    target := { arch := ⟨120, .base⟩ }
    addressSize := some .a64
    items := items ++ [kernel] ++ later }

/-! ## Random changes -/

/-- The names a change may put somewhere: every kind of name the generator uses. -/
def pool : List String :=
  ["f", "g", "h", "b", "k", "x", "y", "w", "r", "p", "q", "L", "M", "N", "%tid"]

/-- Apply `f` to every place in a module where a name is written, in order. -/
def mapNames {m : Type → Type} [Monad m] (f : String → m String) (md : Module) : m Module := do
  let atom : Atom → m Atom
    | .ident n c => return .ident (← f n) c
    | .sum n off => return .sum (← f n) off
    | a          => pure a
  let operand : Operand → m Operand
    | .atom a => return .atom (← atom a)
    | .braces as => return .braces (← as.mapM atom)
    | .parens as => return .parens (← as.mapM atom)
    | .index a b => return .index (← atom a) (← atom b)
    | .alt a b => return .alt (← atom a) (← atom b)
    | .brackets items => return .brackets (← items.mapM fun
        | .atom a => return .atom (← atom a)
        | .braces as => return .braces (← as.mapM atom))
  let decl (d : VarDecl) : m VarDecl := do
    let name ← f d.name
    let init ← d.init.mapM fun
      | .value (.addr n off generic) mask => return .value (.addr (← f n) off generic) mask
      | it => pure it
    return { d with name, init }
  let stmt : Stmt → m Stmt
    | .label n => return .label (← f n)
    | .decl d => return .decl (← decl d)
    | .branchTargets n ls => return .branchTargets (← f n) (← ls.mapM f)
    | .callTargets n fs => return .callTargets (← f n) (← fs.mapM f)
    | .instr i => do
      let guard ← match i.guard with
        | some g => pure (some { g with pred := ← f g.pred })
        | none   => pure none
      return .instr { i with guard, operands := ← i.operands.mapM operand }
    | s => pure s
  let item : Item → m Item
    | .var d => return .var (← decl d)
    | .alias a b => return .alias (← f a) (← f b)
    | .func fn => do
      let n ← f fn.name
      let body ← match fn.body with
        | some b => pure (some (← b.mapM stmt))
        | none   => pure none
      return .func { fn with name := n, body }
    | i => pure i
  return { md with items := ← md.items.mapM item }

/-- The number of places where a name is written. -/
def nameCount (md : Module) : Nat :=
  ((mapNames (m := StateM Nat) (fun n => modifyGet fun k => (n, k + 1)) md).run 0).2

/-- Write `new` in the `k`-th place where a name is written. -/
def renameAt (k : Nat) (new : String) (md : Module) : Module :=
  ((mapNames (m := StateM Nat) (fun n => modifyGet fun i => (if i = k then new else n, i + 1))
    md).run 0).1

/-- Move the element at `i` to position `j`. -/
def move {α : Type} (l : List α) (i j : Nat) : List α :=
  match l[i]? with
  | none => l
  | some a => let rest := l.eraseIdx i; rest.take j ++ [a] ++ rest.drop j

/-- Change the body of one randomly chosen function that has one. -/
def changeBody (md : Module) (f : List Stmt → Gen (List Stmt)) : Gen Module := do
  let withBody := md.items.zipIdx.filterMap fun
    | (.func fn, i) => if fn.body.isSome then some i else none
    | _ => none
  if withBody.isEmpty then return md
  let target ← pick withBody
  let items ← md.items.zipIdx.mapM fun
    | (.func fn, i) => do
      if i == target then return Item.func { fn with body := some (← f (fn.body.getD [])) }
      else return .func fn
    | (it, _) => pure it
  return { md with items }

/-- Change one randomly chosen function item. -/
def changeFunction (md : Module) (f : Function → Gen Function) : Gen Module := do
  let funcs := md.items.zipIdx.filterMap fun
    | (.func _, i) => some i
    | _ => none
  if funcs.isEmpty then return md
  let target ← pick funcs
  let items ← md.items.zipIdx.mapM fun
    | (.func fn, i) => do if i == target then return Item.func (← f fn) else return .func fn
    | (it, _) => pure it
  return { md with items }

/-- Change one randomly chosen variable of the module. -/
def changeVariable (md : Module) (f : VarDecl → Gen VarDecl) : Gen Module := do
  let vars := md.items.zipIdx.filterMap fun
    | (.var _, i) => some i
    | _ => none
  if vars.isEmpty then return md
  let target ← pick vars
  let items ← md.items.zipIdx.mapM fun
    | (.var d, i) => do if i == target then return Item.var (← f d) else return .var d
    | (it, _) => pure it
  return { md with items }

/-- A `.target` for a later place in the module. -/
def genTarget : Gen Target := do
  return targetOf (← pick [80, 90, 120])
    (← pick [none, none, none, none, some .unified, some .independent])

/-- An initializer for a change: a value of some kind in some arrangement of braces. It may
or may not fit the declaration it lands on. -/
def genInit : Gen (List InitItem) := do
  let v : InitItem ← pick
    [.value (.const (.int 1)), .value (.const (.int 1)), .value (.const (.float 1.5)),
     .value (.const (.f32Bits 0x3f800000)), .value (.const (.f64Bits 0x3ff0000000000000)),
     .value (.const (.f64Bits 0x7ff8000000000001)),
     .value (.addr "x" (.int 0)), .value (.addr "x" (.int 4)), .value (.addr "x" (.int 0) true),
     .value (.addr "f" (.int 0)), .value (.addr "x" (.int 0)) (some 0xFF),
     .value (.const (.int 0x1234)) (some 0xFF00), .value (.addr "x" (.int 0)) (some 0xFFFF)]
  match ← rand 9 with
  | 0 | 1 | 2 => return [v]
  | 3 => return br [v, v]
  | 4 => return br [v]
  | 5 => return br []
  | 6 => return br (br [v, v] ++ br [v])
  | 7 => return br (br [v] ++ br [v])
  | _ => return br [v, v, v]

/-- One random change. -/
def mutate (md : Module) : Gen Module := do
  let n := md.items.length
  match ← rand 17 with
  | 0 => return { md with items := move md.items (← rand n) (← rand n) }
  | 1 => return { md with items := md.items.eraseIdx (← rand n) }
  | 2 =>
    let i ← rand n
    return { md with items := md.items.take i ++ (md.items[i]?).toList ++ md.items.drop i }
  | 3 | 4 | 5 => return renameAt (← rand (nameCount md)) (← pick pool) md
  | 6 => changeBody md fun b => do return move b (← rand b.length) (← rand b.length)
  | 7 => changeBody md fun b => do return b.eraseIdx (← rand b.length)
  | 8 => changeBody md fun b => do
    let i ← rand (b.length + 1)
    let linkage ← pick [Linkage.none, .none, .none, .none, .none, .visible, .extern]
    let space ← pick [StateSpace.reg, .reg, .reg, .reg, .local, .param, .global, .const, .shared]
    let d : VarDecl :=
      { linkage, space, type := .data ⟨← pick [.u32, .pred, .u64], 1⟩, name := ← pick pool,
        dims := ← pick [[], [], [], [], [some 2], [none]],
        init := ← pick [[], [], [], [], [.value (.const (.int 1))]] }
    return b.take i ++ [.decl d] ++ b.drop i
  | 9 => changeFunction md fun fn => do
    return { fn with linkage := ← pick [.none, .visible, .weak, .extern, .common] }
  | 10 => changeFunction md fun fn => do
    if ← chance 1 2 then return { fn with body := none }
    else return { fn with kind := if fn.kind == .func then .entry else .func }
  | 11 => changeFunction md fun fn => do
    let par (n : String) : Gen VarDecl := do
      return { space := ← pick [StateSpace.param, .param, .param, .reg, .global, .local],
               type := .data ⟨.u32, 1⟩, name := n, dims := ← pick [[], [], [], [some 2], [none]] }
    match ← rand 4 with
    | 0 => return { fn with ret := [← par "o"] }
    | 1 => return { fn with ret := [← par "o", ← par "u"] }
    | _ => return { fn with params := [← par "a"] }
  | 12 | 13 =>
    let t ← genTarget
    changeBody md fun b => do
      let i ← rand (b.length + 1)
      return b.take i ++ [.target t] ++ b.drop i
  | 14 =>
    -- The header: another first target, or a second one.
    let t ← genTarget
    if ← chance 1 2 then return { md with target := { t with options := md.target.options } }
    else return { md with moreTargets := md.moreTargets ++ [t] }
  | 15 => changeVariable md fun d => do
    return { d with linkage := ← pick [.none, .visible, .weak, .common, .extern] }
  | _ => changeVariable md fun d => do
    match ← rand 9 with
    | 0 =>
      return { d with type := .data ⟨← pick [.u64, .b32, .s32, .f32, .f64, .f16, .b128, .u8, .b16],
                                     ← pick [1, 1, 1, 2]⟩ }
    | 1 =>
      return { d with dims := ← pick [[], [some 2], [some 4], [none], [some 0], [some 2, none],
                                      [some 2, some 2], [none, some 2], [some 2, some 0]] }
    | 2 => return { d with align := some (← pick [4, 8]) }
    | 3 => return { d with space := ← pick [.const, .const, .shared, .shared, .local, .param, .tex] }
    | 4 => return { d with count := some 2 }
    | _ => return { d with init := ← genInit }

/-- Module number `seed`: a valid module with up to three changes. -/
def generate (seed : Nat) : Module :=
  (do
    let mut md ← genModule
    for _ in List.range (← rand 4) do
      md ← mutate md
    return md : Gen Module).run' (mkStdGen seed)

/-! ## The two verdicts -/

inductive Verdict where
  | accept
  | reject (why : String)
  /-- Not comparable; see the file header. -/
  | skip (why : String)
  /-- The assembler crashed. -/
  | crash

/-- Whether a call in a linked module needs the typing rules the core lacks: its callee is
a kernel or has parameters or a return value. -/
def needsCallTyping (m : LModule LInstr) : Bool :=
  let plain (i : Nat) : Bool :=
    match m.funcs[i]? with
    | some f => f.kind == .func && f.params.isEmpty && f.ret.isEmpty
    | none   => false
  m.funcs.any fun f => (f.body.getD []).any fun s =>
    s.instr.opcode == "call" && (s.instr.operands.flatMap (·.atoms)).any fun
      | .func i         => !plain i
      | .callTargets is => !is.all plain
      | _               => false

/-- What the core says. -/
def core (md : Module) : Verdict :=
  match check table decoder md with
  | .ok lm => if needsCallTyping lm then .skip "call typing" else .accept
  | .error (.link (.decode _ _ (.unsupported why))) => .skip why
  | .error e => .reject (reprStr e)

def hasText (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- What the assembler says about the module in `file`. -/
def assembler (ptxas : String) (file : System.FilePath) : IO Verdict := do
  -- A message that is not valid text is a crash too: the assembler printed memory.
  let out? ← (some <$> IO.Process.output
    { cmd := ptxas, args := #["-c", "-arch=sm_120", "-o", "/dev/null", file.toString] }).tryCatch
      fun _ => pure none
  let some out := out? | return .crash
  let text := out.stdout ++ out.stderr
  if out.exitCode == 0 then return .accept
  else if hasText text "Internal compiler error" then return .crash
  else if hasText text "error" || hasText text "fatal" then
    let line := (text.splitOn "\n").find? fun l => hasText l "error" || hasText l "fatal"
    return .reject (line.getD "")
  else return .crash

/-! ## Where the core is stricter on purpose

The core follows the spec and rejects these things the assembler accepts:

* an alias of an alias;
* a `.branchtargets` list that names a directive and not a position;
* declarations of one module variable that differ in state space or alignment;
* a variable that is defined without a linking directive and also declared `.extern`
  (the assembler rejects this only when the `.extern` declaration comes first);
* an array dimension of zero, which the assembler reads as a dimension left open;
* a register declared as an array in a parameter list of a function without a body, where
  the assembler does not look;
* an initializer with an inner list that is incomplete and followed by something;
* an initializer value the assembler converts and the core does not: a decimal constant for
  a `.b` type other than `.b64`, an `0f` constant for `.f64` or a `.b` type other than
  `.b32`, a NaN for `.f32`;
* a value for a `.b128` variable, and an empty initializer for an `.f16` one;
* a whole address in a `.u32` variable, where addresses have 64 bits.

For each there is a repair that takes exactly this cause out of a module and leaves the
rest as it is. A rejection is explained when its error is of the kind that goes with one of
the cases, and a repaired module is valid or is rejected for another of them. -/

/-- Point every alias of an alias at the function behind it. -/
def flattenAliases (md : Module) : Module :=
  let aliases := md.items.filterMap fun
    | .alias a b => some (a, b)
    | _ => none
  let rec final (fuel : Nat) (b : String) : String :=
    match fuel, aliases.lookup b with
    | fuel + 1, some c => final fuel c
    | _, _ => b
  { md with items := md.items.map fun
      | .alias a b => .alias a (final aliases.length b)
      | it => it }

/-- Remove from every `.branchtargets` list of a body the entries that name a directive
where the list stands. `scopes` holds the names declared so far in the enclosing blocks,
innermost first, each with whether it is the name of a directive. This follows the rule of
`PTX.Link` for a name that is declared at the point of use, written out independently. -/
def dropDirectiveEntries : List Stmt → (scopes : List (List (String × Bool))) → List Stmt
  | [], _ => []
  | s :: rest, scopes =>
    let declare (names : List String) (directive : Bool) : List (List (String × Bool)) :=
      match scopes with
      | [] => [names.map fun n => (n, directive)]
      | sc :: outer => (names.map (fun n => (n, directive)) ++ sc) :: outer
    match s with
    | .blockOpen => s :: dropDirectiveEntries rest ([] :: scopes)
    | .blockClose => s :: dropDirectiveEntries rest (scopes.drop 1)
    | .label n => s :: dropDirectiveEntries rest (declare [n] false)
    | .decl d => s :: dropDirectiveEntries rest (declare (Link.declNames d) false)
    | .callTargets n _ => s :: dropDirectiveEntries rest (declare [n] true)
    | .callPrototype n _ _ _ => s :: dropDirectiveEntries rest (declare [n] true)
    | .branchTargets n ls =>
      let scopes := declare [n] true
      let isDirective (l : String) : Bool := (scopes.findSome? fun sc => sc.lookup l) == some true
      .branchTargets n (ls.filter fun l => !isDirective l) :: dropDirectiveEntries rest scopes
    | _ => s :: dropDirectiveEntries rest scopes

/-- `dropDirectiveEntries` in every function of a module. -/
def dropDirectives (md : Module) : Module :=
  { md with items := md.items.map fun
      | .func f =>
        let params := (f.ret ++ f.params).flatMap Link.declNames
        .func { f with body := f.body.map fun b =>
          dropDirectiveEntries b [params.map fun n => (n, false)] }
      | it => it }

/-- Give every declaration of the variable `n` the state space and alignment of `model`,
and make a definition without a linking directive `.visible` if there is an `.extern`
declaration too. -/
def alignVariable (n : String) (model : VarDecl) (md : Module) : Module :=
  let declared := md.variables.any fun d => d.name == n && d.linkage == .extern
  { md with items := md.items.map fun
      | .var d =>
        if d.name != n then .var d else
        .var { d with space := model.space, align := model.align,
                      linkage := if d.linkage == .none && declared then .visible else d.linkage }
      | it => it }

/-- Apply `f` to every declaration of the name `n`: in the module, in function bodies and in
parameter lists. -/
def mapDecls (n : String) (f : VarDecl → VarDecl) (md : Module) : Module :=
  let g (d : VarDecl) : VarDecl := if d.name == n then f d else d
  { md with items := md.items.map fun
      | .var d => .var (g d)
      | .func fn =>
        .func { fn with ret := fn.ret.map g, params := fn.params.map g,
                        body := fn.body.map fun b => b.map fun
                          | .decl d => .decl (g d)
                          | s => s }
      | it => it }

/-- A first dimension of zero becomes one that is left open, and a register is no array. -/
def openZeroDims (d : VarDecl) : VarDecl :=
  if d.space == .reg then { d with dims := [] } else
  match d.dims with
  | some 0 :: rest => { d with dims := none :: rest }
  | _ => d

/-- A complete list of zeros for the brace levels given. -/
def zeroTree (zero : InitItem) : List (Option Nat × Bool) → List InitItem
  | [] => [zero]
  | (some e, _) :: rest => [.open] ++ (List.replicate e (zeroTree zero rest)).flatten ++ [.close]
  | (none, _) :: _ => [.open, .close]

/-- Fill every incomplete list of an initializer with zeros, apart from vectors. `stack`
holds, for the lists that are open, what they may hold and how much they hold so far. -/
def padInit (levels : List (Option Nat × Bool)) (zero : InitItem) :
    List InitItem → (stack : List (Option Nat × Bool × Nat)) → List InitItem
  | [], _ => []
  | it :: rest, stack =>
    let bump : List (Option Nat × Bool × Nat) → List (Option Nat × Bool × Nat)
      | (e, x, c) :: outer => (e, x, c + 1) :: outer
      | [] => []
    match it with
    | .value v m => .value v m :: padInit levels zero rest (bump stack)
    | .open =>
      let (e, x) := (levels[stack.length]?).getD (none, false)
      .open :: padInit levels zero rest ((e, x, 0) :: bump stack)
    | .close =>
      match stack with
      | (some e, false, c) :: outer =>
        (List.replicate (e - c) (zeroTree zero (levels.drop stack.length))).flatten ++
          [.close] ++ padInit levels zero rest outer
      | _ :: outer => .close :: padInit levels zero rest outer
      | [] => .close :: padInit levels zero rest []

/-- Whether a declaration holds floating-point numbers, and the zero that goes with it. -/
def zeroOf (d : VarDecl) : InitItem :=
  match d.type with
  | .data t => .value (.const (if t.base == .f32 || t.base == .f64 then .float 0 else .int 0))
  | _       => .value (.const (.int 0))

def padDecl (d : VarDecl) : VarDecl := { d with init := padInit d.levels (zeroOf d) d.init [] }

/-- Replace by zero the values the assembler converts and the core does not. -/
def zeroConverted (d : VarDecl) : VarDecl :=
  match d.type with
  | .data vt =>
    let t := vt.base
    let converted (e : ConstExpr) : Bool :=
      match e.eval with
      | some (.f64 v) =>
        (t.elem.isBits && t != .b64) || (t == .f32 && ((Const.f64 v).toBits? t).isNone)
      | some (.f32 _) => t == .f64 || (t.elem.isBits && t != .b32)
      | _ => false
    { d with init := d.init.map fun
        | .value (.const e) none => if converted e then zeroOf d else .value (.const e) none
        | it => it }
  | _ => d

/-- A `.b128` variable becomes a `.b64` one. -/
def narrow128 (d : VarDecl) : VarDecl :=
  match d.type with
  | .data ⟨t, len⟩ => if t == .b128 then { d with type := .data ⟨.b64, len⟩ } else d
  | _ => d

/-- An initializer without values on an `.f16` variable goes. -/
def dropEmptyF16 (d : VarDecl) : VarDecl :=
  match d.type with
  | .data ⟨t, _⟩ =>
    if (t == .f16 || t == .f16x2) && d.init.all (fun | .value _ _ => false | _ => true) then
      { d with init := [] }
    else d
  | _ => d

/-- A `.u32` variable that is given a whole address becomes a `.u64` one. -/
def widenAddress (d : VarDecl) : VarDecl :=
  match d.type with
  | .data ⟨t, len⟩ =>
    if t == .u32 && d.init.any (fun | .value (.addr ..) none => true | _ => false) then
      { d with type := .data ⟨.u64, len⟩ }
    else d
  | _ => d

/-- The repairs that go with an error, if the error is of a kind the cases above give. For a
variable there is one for each of its declarations, taken as the model for the others:
which of them fits the rest of the module depends on how the variable is used. -/
def repairs (md : Module) : CheckError → List Module
  | .link (.badAlias _) => [flattenAliases md]
  | .link (.badUse _ _) => [dropDirectives md]
  | .link (.inconsistentVariable n) =>
    ((md.variables.filter (·.name == n)).map fun model => alignVariable n model md).eraseDups
  | .badShape _ n => [mapDecls n openZeroDims md]
  | .badInit _ n =>
    [mapDecls n padDecl md, mapDecls n zeroConverted md, mapDecls n narrow128 md,
     mapDecls n dropEmptyF16 md, mapDecls n widenAddress md]
  | _ => []

/-- Whether the core's rejection of a module comes only from the cases above: `some true`
if the repairs lead to a module the core accepts, `some false` if they do not, and `none`
if they lead to one the core cannot judge because the toy instruction set does not cover an
instruction form in it. -/
def explained : (fuel : Nat) → Module → Option Bool
  | 0, _ => some false
  | fuel + 1, md =>
    match check table decoder md with
    | .ok _ => some true
    | .error (.link (.decode _ _ (.unsupported _))) => none
    | .error e =>
      let results := ((repairs md e).filter (· != md)).map (explained fuel)
      if results.contains (some true) then some true
      else if results.contains none then none
      else some false

end PTX.LinkFuzz

open PTX PTX.LinkFuzz in
def main (args : List String) : IO UInt32 := do
  let count := (args[0]? >>= String.toNat?).getD 1000
  let seed := (args[1]? >>= String.toNat?).getD 0
  let keep : Option String := args[2]?
  let dir : System.FilePath ← match keep with
    | some d => do IO.FS.createDirAll d; pure (System.FilePath.mk d)
    | none   => IO.FS.createTempDir
  let cuda := (← IO.getEnv "CUDA_HOME").getD "/usr/local/cuda"
  let ptxas := cuda ++ "/bin/ptxas"
  let mut accepted := 0
  let mut rejected := 0
  let mut skipped := 0
  let mut crashed := 0
  let mut stricter := 0
  let mut differing := 0
  for i in List.range count do
    let md := generate (seed + i)
    let file := dir / s!"m{seed + i}.ptx"
    IO.FS.writeFile file (Print.module md)
    let report (lean asm : String) : IO Unit := do
      IO.println s!"--- module {seed + i}: core {lean}, ptxas {asm}"
      IO.println (Print.module md)
    match core md, ← assembler ptxas file with
    | .skip _, _ => skipped := skipped + 1
    | _, .crash =>
      crashed := crashed + 1
      IO.println s!"--- module {seed + i}: the assembler crashed"
    | .accept, .accept => accepted := accepted + 1
    | .reject _, .reject _ => rejected := rejected + 1
    | .reject why, .accept =>
      match explained 6 md with
      | some true => stricter := stricter + 1
      | none => skipped := skipped + 1
      | some false =>
        differing := differing + 1
        report s!"rejects ({why})" "accepts"
    | .accept, .reject why =>
      differing := differing + 1
      report "accepts" s!"rejects ({why})"
    | _, _ => skipped := skipped + 1
  if keep.isNone then IO.FS.removeDirAll dir
  IO.println s!"{count} modules from seed {seed}: both accept {accepted}, both reject {rejected}, \
    skipped {skipped}, assembler crashed {crashed}, core stricter on purpose {stricter}, \
    DISAGREE {differing}"
  return if differing == 0 then 0 else 1
