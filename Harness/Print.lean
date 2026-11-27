module

public import PTXLean.Core

/-!
# Printing a module as PTX text

The inverse of the parser to come: a syntax tree (`PTX.Module`) as text that `ptxas` reads.
It is used to compare what the core says about a module with what the assembler says.

It is not part of the core and nothing is proved about it. What it cannot print is written
as text that makes the assembler fail, so that a gap cannot pass unnoticed: `.attribute(...)`,
and a decimal floating-point literal whose value has no finite decimal expansion (the parser
cannot produce one).

A literal is printed in the form it has in the tree: a decimal one as a decimal, not as the
bits of the double nearest to it. The assembler rejects some decimal literals that it takes
in the exact `0d` form, so the two are not interchangeable.
-/

public section

namespace PTX.Print

/-- Join strings with a separator. -/
def join (sep : String) (parts : List String) : String := sep.intercalate parts

/-- `n` in hexadecimal with at least `digits` digits. -/
def hex (n digits : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (digits - ds.length) '0' ++ ds)

def unsupported (what : String) : String := "<cannot print " ++ what ++ ">"

def unOp : UnOp → String
  | .plus => "+" | .neg => "-" | .lnot => "!" | .compl => "~"
  | .toS64 => "(.s64)" | .toU64 => "(.u64)"

def binOp : BinOp → String
  | .mul => "*" | .div => "/" | .rem => "%" | .add => "+" | .sub => "-"
  | .shl => "<<" | .shr => ">>"
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .band => "&" | .bxor => "^" | .bor => "|" | .land => "&&" | .lor => "||"

/-- How often `p` divides `n`, and what is left of `n`. -/
def factorOut (p : Nat) (n : Nat) : Nat × Nat := Id.run do
  let mut k := 0
  let mut m := n
  for _ in List.range n.log2.succ do
    if m % p == 0 && m != 0 then
      k := k + 1
      m := m / p
  return (k, m)

/-- A rational number in decimal notation, exactly: `3/8` is `0.375`. Nothing if it has no
finite decimal expansion. -/
def decimal? (q : Rat) : Option String :=
  let (twos, rest) := factorOut 2 q.den
  let (fives, rest) := factorOut 5 rest
  if rest != 1 then none else
  let places := max twos fives
  let digits := toString (q.num.natAbs * 10 ^ places / q.den)
  let digits := String.ofList (List.replicate (places + 1 - digits.length) '0') ++ digits
  let whole := digits.take (digits.length - places)
  let frac := digits.drop (digits.length - places)
  some ((if q < 0 then "-" else "") ++ whole.toString ++ "." ++
    (if places == 0 then "0" else frac.toString))

/-- A constant expression, fully parenthesized. -/
def constExpr : ConstExpr → String
  | .int n u => toString n ++ (if u then "U" else "")
  | .float q => (decimal? q).getD (unsupported "a floating-point literal")
  | .f32Bits v => "0f" ++ hex v.toNat 8
  | .f64Bits v => "0d" ++ hex v.toNat 16
  | .warpSize => "WARP_SZ"
  | .un op e => unOp op ++ "(" ++ constExpr e ++ ")"
  | .bin op a b => "(" ++ constExpr a ++ ") " ++ binOp op ++ " (" ++ constExpr b ++ ")"
  | .cond c a b => "(" ++ constExpr c ++ ") ? (" ++ constExpr a ++ ") : (" ++ constExpr b ++ ")"

/-- A constant in operand position: a plain literal as it is, anything else in parentheses. -/
def constOperand : ConstExpr → String
  | e@(.un _ _) | e@(.bin _ _ _) | e@(.cond _ _ _) => "(" ++ constExpr e ++ ")"
  | e => constExpr e

def component : Fin 4 → String
  | 0 => ".x" | 1 => ".y" | 2 => ".z" | 3 => ".w"

def atom : Atom → String
  | .ident name comp => name ++ (comp.map component).getD ""
  | .imm e => constOperand e
  | .sum name off =>
    -- A subtraction is a negative offset; print it as written in PTX.
    match off with
    | .un .neg e => name ++ "-" ++ constOperand e
    | e          => name ++ "+" ++ constOperand e
  | .bucket => "_"
  | .not name => "!" ++ name

def atoms (as : List Atom) : String := join ", " (as.map atom)

def operand : Operand → String
  | .atom a => atom a
  | .braces items => "{" ++ atoms items ++ "}"
  | .brackets items =>
    "[" ++ join ", " (items.map fun
      | .atom a => atom a
      | .braces as => "{" ++ atoms as ++ "}") ++ "]"
  | .parens items => "(" ++ atoms items ++ ")"
  | .index base idx => atom base ++ "[" ++ atom idx ++ "]"
  | .alt a b => atom a ++ "|" ++ atom b

def instr (i : Instr) : String :=
  (match i.guard with
    | some g => "@" ++ (if g.negated then "!" else "") ++ g.pred ++ " "
    | none   => "") ++
  join "." (i.opcode :: i.mods) ++
  (if i.operands.isEmpty then "" else " " ++ join ", " (i.operands.map operand)) ++ ";"

def linkage : Linkage → String
  | .none => "" | .extern => ".extern " | .visible => ".visible "
  | .weak => ".weak " | .common => ".common "

def stateSpace : StateSpace → String
  | .reg => ".reg" | .sreg => ".sreg" | .const => ".const" | .global => ".global"
  | .local => ".local" | .param => ".param" | .shared => ".shared" | .tex => ".tex"

def dataType (t : DataType) : String :=
  match t.name? with
  | some n => "." ++ n
  | none   => unsupported "a type without a name"

def declType : DeclType → String
  | .data t => (if t.len == 1 then "" else ".v" ++ toString t.len ++ " ") ++ dataType t.base
  | .texref => ".texref" | .samplerref => ".samplerref" | .surfref => ".surfref"

def initValue : InitValue → String
  | .const e => constOperand e
  | .addr name off generic =>
    (if generic then "generic(" ++ name ++ ")" else name) ++
      (match off with
        | .int 0 _ => ""
        | e        => "+" ++ constOperand e)

/-- An initializer: values and braces, with commas between neighbours. -/
def initItems : List InitItem → (needComma : Bool) → String
  | [], _ => ""
  | .open :: rest, c => (if c then ", " else "") ++ "{" ++ initItems rest false
  | .close :: rest, _ => "}" ++ initItems rest true
  | .value v mask :: rest, c =>
    (if c then ", " else "") ++
      (match mask with
        | none   => initValue v
        | some m => toString m ++ "(" ++ initValue v ++ ")") ++ initItems rest true

/-- A declaration without its final semicolon, as it stands in a parameter list too. -/
def varDecl (d : VarDecl) : String :=
  linkage d.linkage ++ stateSpace d.space ++
  (match d.align with
    | some a => " .align " ++ toString a
    | none   => "") ++
  (if d.attrs.isEmpty then "" else " " ++ unsupported ".attribute") ++
  " " ++ declType d.type ++
  (match d.ptr with
    | some p =>
      " .ptr" ++ ((p.space.map fun s => " " ++ stateSpace s).getD "") ++
        ((p.align.map fun a => " .align " ++ toString a).getD "")
    | none => "") ++
  " " ++ d.name ++
  ((d.count.map fun n => "<" ++ toString n ++ ">").getD "") ++
  String.join (d.dims.map fun
    | some n => "[" ++ toString n ++ "]"
    | none   => "[]") ++
  (if d.init.isEmpty then "" else " = " ++ initItems d.init false)

def params (ds : List VarDecl) : String := "(" ++ join ", " (ds.map varDecl) ++ ")"

def tuning (t : Tuning) : String :=
  "." ++ t.name ++ (if t.args.isEmpty then "" else " " ++ join ", " (t.args.map toString))

def arch (a : Arch) : String :=
  "sm_" ++ toString a.num ++
    (match a.suffix with
      | .base => "" | .a => "a" | .f => "f")

def target (t : Target) : String :=
  ".target " ++ arch t.arch ++
  (match t.options.texMode with
    | some .unified     => ", texmode_unified"
    | some .independent => ", texmode_independent"
    | none              => "") ++
  (if t.options.mapF64ToF32 then ", map_f64_to_f32" else "") ++
  (if t.options.debug then ", debug" else "")

def stmt : Stmt → String
  | .label name => name ++ ":"
  | .instr i => instr i
  | .decl d => varDecl d ++ ";"
  | .blockOpen => "{"
  | .blockClose => "}"
  | .branchTargets n ls => n ++ ": .branchtargets " ++ join ", " ls ++ ";"
  | .callTargets n fs => n ++ ": .calltargets " ++ join ", " fs ++ ";"
  | .callPrototype n ret ps ts =>
    n ++ ": .callprototype " ++ (if ret.isEmpty then "" else params ret ++ " ") ++ "_ " ++ params ps ++
      String.join (ts.map fun t => " " ++ tuning t) ++ ";"
  | .pragma text => ".pragma \"" ++ text ++ "\";"
  | .target t => target t

def function (f : Function) : String :=
  linkage f.linkage ++
  (match f.kind with
    | .entry => ".entry "
    | .func  => ".func ") ++
  (if f.attrs.isEmpty then "" else unsupported ".attribute" ++ " ") ++
  (if f.ret.isEmpty then "" else params f.ret ++ " ") ++ f.name ++ " " ++ params f.params ++
  String.join (f.tuning.map fun t => "\n" ++ tuning t) ++
  (match f.body with
    | none   => ";"
    | some b => "\n{\n" ++ String.join (b.map fun s => "  " ++ stmt s ++ "\n") ++ "}")

def item : Item → String
  | .var d => varDecl d ++ ";"
  | .func f => function f
  | .alias a b => ".alias " ++ a ++ ", " ++ b ++ ";"
  | .pragma text => ".pragma \"" ++ text ++ "\";"

/-- A module as PTX text. -/
def module (m : Module) : String :=
  ".version " ++ toString m.version.major ++ "." ++ toString m.version.minor ++ "\n" ++
  String.join ((m.target :: m.moreTargets).map fun t => target t ++ "\n") ++
  (match m.addressSize with
    | some .a32 => ".address_size 32\n"
    | some .a64 => ".address_size 64\n"
    | none      => "") ++
  String.join (m.items.map fun i => item i ++ "\n")

end PTX.Print
