module

public import PTXLean.Core.Linked

/-!
# Validity of a module: definitions

`check` decides whether a module is valid under an instruction set, and returns its linked
form if it is. A module is valid when

* every `.target` names a target that exists in the module's PTX version, and its options
  are allowed: no `map_f64_to_f32` from `sm_13` on, and no texturing mode other than the
  module's (5.3: a module declares one texturing mode; it is unified if the header names
  none);
* every declaration is legal: a variable type of 5.4.2, predicates only as registers,
  `.samplerref` only in the independent texturing mode, alignments that are powers of two,
  a state space that is allowed where the declaration stands (`Check.spaceOk`), a linking
  directive only where one is allowed (11.7): on the variables and functions of the module,
  `.common` only on a `.global` variable of a data type, and no initializer on an `.extern`
  variable; a legal array shape (`Check.shapeOk`); an initializer only on `.global` and
  `.const` variables, fitting the shape and the type (`Check.initOk`); and a type and
  initializer whose features are available under the configuration in force;
* a kernel returns nothing, and a device function or `.callprototype` at most one value;
* it links: every name resolves, every constant expression has a value, blocks are
  balanced, variables, functions and aliases are declared consistently, and every
  instruction decodes, which includes the typing of its operands;
* every feature an instruction uses is available under the configuration in force where the
  instruction stands. That is the features its decoder reports and, added by the core, the
  special registers among its guard and operands.

Declarations are checked on the module as written, so that all of them are seen with all
they say: registers, parameters of functions that are only declared, the parameters of a
`.callprototype`, alignments, linking directives.

The configuration in force changes with each `.target` directive in a function body, for
the rest of the module.

`Module.Valid` is the same as a proposition. The dynamic semantics is defined on linked
modules, so everything it says about a module is conditional on validity.

Not checked: the restrictions around `call` (7.1), which need the instruction set, and
the capacity of the state spaces (`.const` holds 64 KB, 5.1.3; `.shared` 48 KB or more per
CTA, 5.1.7). How much fits is a matter of the device and of how the module is compiled:
`ptxas` counts, for each kernel, the `.shared` variables its code uses, against the
capacity of the target it is told to compile for, and the driver compiles a module for
`sm_120` with the capacity of `sm_120a` (`scripts/probes/limits.sh`,
`scripts/probes/shared-64k.ptx`). A rule on the module as written would reject kernels
that run.
-/

@[expose] public section

namespace PTX

universe u

/-- Why a module is not valid. -/
inductive CheckError where
  /-- A `.target` that does not exist in this PTX version. -/
  | badTarget (arch : Arch) (version : Version)
  /-- A version above the one this check knows (PTX 9.5). -/
  | badVersion (version : Version)
  /-- A `.target` with an option that is not allowed with it. -/
  | badTargetOptions (arch : Arch)
  | link (e : LinkError)
  /-- A declaration with an illegal type or alignment; `where_` is the function, or empty. -/
  | badType (where_ name : String)
  /-- A linking directive where none, or not this one, is allowed, or an `.extern` variable
  with an initializer. -/
  | badLinkage (where_ name : String)
  /-- A declaration in a state space that is not allowed where it stands. -/
  | badSpace (where_ name : String)
  /-- An array or a parameterized name that is not allowed, a dimension of zero, or a size
  left open where nothing else gives it. -/
  | badShape (where_ name : String)
  /-- An initializer where none is allowed, or one that does not fit the declaration. -/
  | badInit (where_ name : String)
  /-- A kernel with a return value, or a function or prototype with more than one; a
  parameter with an open size that is not the last, or not an array of `.b8`; or a kernel
  whose parameters take more bytes than PTX allows. -/
  | badSignature (where_ : String)
  /-- Directives of a function that do not go together, or one that lacks another it
  needs. -/
  | badDirectives (where_ : String)
  /-- A declaration whose type is not available. -/
  | unavailableType (where_ name : String) (feature : Feature)
  /-- Instruction `pc` of a function uses a feature that is not available. -/
  | unavailable (where_ : String) (pc : Nat) (feature : Feature)
deriving DecidableEq, Repr

namespace Check

/-- A positive power of two. -/
def isPowerOfTwo (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- An alignment, if given, is a power of two. -/
def alignOk : Option Nat → Bool
  | some a => isPowerOfTwo a
  | none   => true

/-- The `.target` directives after the first: the further ones of the header, then those in
function bodies. -/
def laterTargets (m : Module) : List Target :=
  m.moreTargets ++ m.functions.flatMap fun f =>
    (f.body.getD []).filterMap fun
      | .target t => some t
      | _         => none

/-- The targets named by a module. -/
def targets (m : Module) : List Arch := (m.target :: laterTargets m).map (·.arch)

/-- The texturing mode of a configuration: unified unless it says otherwise (5.3). -/
def texMode (cfg : Config) : TexMode := cfg.options.texMode.getD .unified

/-- The first `.target` with an option that is not allowed: `map_f64_to_f32` on `sm_13` or
later, or a texturing mode that is not the module's. The module's mode is the one its
header declares, or unified. -/
def badOptions (m : Module) : Option Arch :=
  let all := m.target :: laterTargets m
  let noMap (t : Target) : Bool := t.options.mapF64ToF32 && 13 ≤ t.arch.canonNum
  let otherMode (t : Target) : Bool :=
    match t.options.texMode with
    | some mode => mode != texMode m.config
    | none      => false
  ((all.find? noMap).or (all.find? otherMode)).map (·.arch)

/-- A declaration has a legal type and legal alignments, and a `.ptr` attribute names a
state space a pointer can point into. A predicate must be a register. -/
def declOk (d : VarDecl) : Bool :=
  (match d.type with
    | .data t => t.valid && (d.space == .reg || t.base != .pred)
    | _       => true) &&
  alignOk d.align &&
  (match d.ptr with
    | some p =>
      alignOk p.align &&
      -- ".space = { .const, .global, .local, .shared }" (5.1.6.3)
      (match p.space with
        | none    => true
        | some sp => sp == .const || sp == .global || sp == .local || sp == .shared)
    | none   => true)

/-- The linking directive of a declaration is allowed where it stands: none inside a
function; at module level `.common` only on a `.global` variable of a data type, and
`.extern` only without an initializer. -/
def linkageOk (atModule : Bool) (d : VarDecl) : Bool :=
  match d.linkage with
  | .none   => true
  | .extern => atModule && d.init.isEmpty
  | .common =>
    atModule && d.space == .global &&
      (match d.type with
        | .data _ => true
        | _       => false)
  | _       => atModule

/-- Where a declaration stands. The parameters of a `.callprototype` count as those of a
device function. -/
inductive Site where
  | module
  /-- in a function body -/
  | body
  /-- a parameter of a kernel -/
  | entryParam
  /-- an input parameter of a device function -/
  | funcParam
  /-- a return parameter of a device function -/
  | funcRet
deriving DecidableEq, Repr

/-- The state space of a declaration is allowed where it stands (5.1).

* The module holds `.global`, `.const` and `.shared` variables. Registers and `.local`
  variables at module scope are a pre-3.0 feature that switches the ABI off; `.tex` is
  gone since PTX 1.5; `.sreg` variables cannot be declared at all.
* A function body can also declare registers, `.local` variables and, for the arguments of
  a call, `.param` variables.
* A parameter of a kernel is in `.param` space, one of a device function in `.param` space
  or a register.
* A texture, sampler or surface is a `.global` variable of the module or a parameter of a
  kernel. -/
def spaceOk (site : Site) (d : VarDecl) : Bool :=
  let s := d.space
  match d.type with
  | .data _ =>
    (match site with
      | .module     => s == .global || s == .const || s == .shared
      | .body       =>
        s == .reg || s == .global || s == .const || s == .shared || s == .local || s == .param
      | .entryParam => s == .param
      | .funcParam  => s == .reg || s == .param
      | .funcRet    => s == .reg || s == .param)
  | _ => (site == .module && s == .global) || (site == .entryParam && s == .param)

/-- The array shape of a declaration is allowed (5.4.3, 5.4.6).

* Dimensions are not zero, and only the first may be left open.
* A register is not an array.
* A parameterized name `x<N>` is not an array, has no initializer and is not a parameter.
* The shape is complete. A first dimension that is left open is given by the initializer;
  whether the initializer does so is its own rule (`initOk`). Without an initializer it
  may stay open in an `.extern` declaration and in an input parameter of a device function
  in `.param` space. -/
def shapeOk (site : Site) (d : VarDecl) : Bool :=
  d.dimsOk &&
  (d.space != .reg || d.dims.isEmpty) &&
  (d.count.isNone || (d.dims.isEmpty && d.init.isEmpty && (site == .module || site == .body))) &&
  (d.shape?.isSome || !d.init.isEmpty || d.linkage == .extern ||
    (site == .funcParam && d.space == .param))

/-- The initializer of a declaration, if it has one, is allowed (5.4.4): the variable is in
`.global` or `.const` space and not a parameter, its type is not `.f16` or `.f16x2`, and the
initializer fits its shape and type (`VarDecl.elems?`).

An address that is stored whole, without `mask()`, needs a variable as wide as an address.
The spec names `.u32` and `.u64` without saying so. `ptxas` accepts a `.u32` variable for a
64-bit address, and the loaded module then has the upper half of the address in the four
bytes after it (`scripts/probes/address-width.ptx`). -/
def initOk (cfg : Config) (site : Site) (d : VarDecl) : Bool :=
  d.init.isEmpty ||
    ((site == .module || site == .body) && (d.space == .global || d.space == .const) &&
      (match d.type, d.elems? with
        | .data t, some es =>
          t.base != .f16 && t.base != .f16x2 &&
          es.all fun
            | .addr _ _ _ none => decide (cfg.addressSize.bits ≤ t.base.width)
            | _ => true
        | _, _ => false))

/-- The features a declaration uses: its type, and the `mask()` operator in its
initializer. -/
def declFeatures (d : VarDecl) : List Feature :=
  (match d.type with
    | .data t => t.base.feature?.toList
    | _       => []) ++ Init.features d.init

/-- What is wrong with one declaration, if anything. `fn` is the function it stands in, or
empty for a declaration of the module. -/
def declError (table : FeatureTable) (cfg : Config) (site : Site) (fn : String) (d : VarDecl) :
    Option CheckError :=
  if !declOk d || (d.type == .samplerref && texMode cfg != .independent) then
    some (.badType fn d.name)
  else if !spaceOk site d then some (.badSpace fn d.name)
  else if !linkageOk (site == .module) d then some (.badLinkage fn d.name)
  else if !shapeOk site d then some (.badShape fn d.name)
  else if !initOk cfg site d then some (.badInit fn d.name)
  else ((declFeatures d).find? fun ft => !table.available cfg ft).map (.unavailableType fn d.name)

/-- A register as a formal parameter has at least 32 bits: "Parameters in the `.reg` state
space must be at least 32-bits in size" (7.1, for the ABI, which is the only convention on
the targets in scope). `ptxas` accepts a narrower one in a declaration and fails when such
a function is called. -/
def regParamOk (d : VarDecl) : Bool :=
  match d.space, d.type with
  | .reg, .data t => decide (32 ≤ t.width)
  | _, _          => true

/-- A size is left open in the last parameter only, and that one is an array of `.b8`: "the
last parameter in the parameter list may be a `.param` array of type `.b8` with no size
specified" (11.3.2). `ptxas` accepts other element types. -/
def openParamsOk : List VarDecl → Bool
  | []      => true
  | [d]     =>
    d.shape?.isSome ||
      (match d.type with
        | .data t => t.base == .b8 && t.len == 1
        | _       => false)
  | d :: ds => d.shape?.isSome && openParamsOk ds

/-- The most bytes the parameters of a kernel can take: "the maximum memory size supported
by PTX for normal (non-opaque type) parameters is 32764 bytes", from PTX 8.1 on, and 4352
bytes before (11.3.1). -/
def paramLimit (v : Version) : Nat := v.paramLimit

/-- The bytes the parameters of data types take, without what a layout puts between them
for their alignment: how they are laid out is the implementation's, so this is the least
they take. A list that fails is too large in every layout; one that passes may still be
too large in the layout of a device, and the launch is asked again
(`Launch.paramsOk`). -/
def paramBytes (params : List VarDecl) : Nat :=
  (params.map fun d => (d.size?.getD 0)).foldl (· + ·) 0

/-- What is wrong with a list of return parameters and one of input parameters, if
anything. There is at most one return value (the ABI), and a kernel has none; a register
among them has at least 32 bits; only the last input parameter may have an open size; and
the parameters of a kernel fit the limit of the version. -/
def signatureError (table : FeatureTable) (cfg : Config) (kind : FuncKind) (fn : String)
    (ret params : List VarDecl) : Option CheckError :=
  if ret.length > 1 || (kind == .entry && !ret.isEmpty) ||
      !(ret ++ params).all regParamOk || (kind == .func && !openParamsOk params) ||
      (kind == .entry && decide (paramLimit cfg.version < paramBytes params)) then
    some (.badSignature fn) else
  (ret.findSome? (declError table cfg .funcRet fn)).or
    (params.findSome?
      (declError table cfg (if kind == .entry then .entryParam else .funcParam) fn))

/-- The directives of a function go together.

* "The `.reqntid` directive cannot be used in conjunction with the `.maxntid` directive"
  (11.5.3), and "the `.maxclusterrank` directive cannot be used in conjunction with the
  `.reqnctapercluster` directive" (11.5.10).
* "`.blocksareclusters` directive is only allowed for `.entry` functions and also needs
  `.reqntid` and `.reqnctapercluster` directives to be specified" (11.9.1).
* "`.noreturn` directive cannot be specified on functions which have return parameters"
  (11.3.2).
* Where a directive may stand: `.noreturn`, `.abi_preserve` and `.abi_preserve_control`
  "can only be specified on device functions" (11.5.6, 11.5.8, 11.5.9); `.maxnreg`,
  `.maxntid`, `.reqntid` and `.minnctapersm` "may be applied per-entry" (11.5), and
  `.minperctamemory` "is only allowed on `.entry` functions" (11.5.10), as
  `.blocksareclusters` is.

Not asked: that only a kernel with `.minperctamemory` reads `%perctamemoryoffset` or
`%perctamemorysize` (11.5.10). -/
def directivesOk (kind : FuncKind) (ret : List VarDecl) (tuning : List Tuning) : Bool :=
  let has (n : String) : Bool := tuning.any (·.name == n)
  -- where a directive may stand
  (kind == .func || !(has "noreturn" || has "abi_preserve" || has "abi_preserve_control")) &&
  (kind == .entry ||
    !(has "maxnreg" || has "maxntid" || has "reqntid" || has "minnctapersm" ||
      has "minperctamemory" || has "blocksareclusters")) &&
  !(has "reqntid" && has "maxntid") &&
  !(has "maxclusterrank" && has "reqnctapercluster") &&
  (!has "blocksareclusters" || (has "reqntid" && has "reqnctapercluster")) &&
  !(has "noreturn" && !ret.isEmpty)

/-- Check the declarations in a function body in order, those of its `.callprototype`
directives included, following its `.target` directives. The result is the configuration in
force after the body. -/
def body (table : FeatureTable) (fn : String) : List Stmt → Config → Except CheckError Config
  | [], cfg => .ok cfg
  | .target t :: rest, cfg => body table fn rest { cfg with arch := t.arch }
  | .decl d :: rest, cfg =>
    match declError table cfg .body fn d with
    | some e => .error e
    | none   => body table fn rest cfg
  | .callPrototype _ ret params tuning :: rest, cfg =>
    if !directivesOk .func ret tuning then .error (.badDirectives fn) else
    match signatureError table cfg .func fn ret params with
    | some e => .error e
    | none   => body table fn rest cfg
  | _ :: rest, cfg => body table fn rest cfg

/-- The first illegal declaration of a module. A function cannot be `.common`. -/
def declarations (table : FeatureTable) : List Item → Config → Option CheckError
  | [], _ => none
  | .var d :: rest, cfg =>
    match declError table cfg .module "" d with
    | some e => some e
    | none   => declarations table rest cfg
  | .func f :: rest, cfg =>
    if f.linkage == .common then some (.badLinkage "" f.name) else
    if !directivesOk f.kind f.ret f.tuning then some (.badDirectives f.name) else
    match signatureError table cfg f.kind f.name f.ret f.params with
    | some e => some e
    | none   =>
      match body table f.name (f.body.getD []) cfg with
      | .error e => some e
      | .ok cfg  => declarations table rest cfg
  | _ :: rest, cfg => declarations table rest cfg

/-- The first element of a list that fails a test. -/
def firstBad {α : Type} (p : α → Bool) (l : List α) : Option α := l.find? fun a => !p a

variable {Form : Type u}

/-- The features of the special registers an instruction reads, in its guard and operands. -/
def specialRegFeatures (s : LStmt Form) : List Feature :=
  (match s.guard with
    | some (.sreg r, _) => [r.feature]
    | _                 => []) ++
  (s.instr.operands.flatMap (·.atoms)).filterMap fun
    | .sreg r _ => some r.feature
    | _         => none

/-- Every feature an instruction uses: those of its special registers and those its decoder
reports. -/
def features (d : Decoder Form) (s : LStmt Form) : List Feature :=
  specialRegFeatures s ++ d.features s.form

/-- The first instruction of a function that uses an unavailable feature. -/
def firstUnavailable (table : FeatureTable) (d : Decoder Form) (f : LFunction Form) :
    Option (Nat × Feature) :=
  ((f.body.getD []).zipIdx).findSome? fun (s, pc) =>
    ((features d s).find? fun ft => !table.available s.config ft).map fun ft => (pc, ft)

/-- A variable whose initializer names an opaque variable of the module: "opaque variables
may not appear in initializers, e.g., to initialize a pointer to an opaque variable"
(5.3). -/
def opaqueInit (lm : LModule Form) : Option String :=
  let isOpaque (r : VarRef) : Bool :=
    r.scope == .module && (lm.vars[r.idx]?).any fun w =>
      match w.decl.type with
      | .data _ => false
      | _       => true
  ((lm.vars ++ lm.funcs.flatMap (·.vars)).find? fun v =>
    v.init.any fun
      | .var r _ _ _ => isOpaque r
      | _            => false).map (·.name)

/-- The features of one linked function. -/
def function (table : FeatureTable) (d : Decoder Form) (f : LFunction Form) :
    Except CheckError Unit :=
  match firstUnavailable table d f with
  | some (pc, ft) => .error (.unavailable f.name pc ft)
  | none => .ok ()

end Check

/-- Check a module against an instruction set (`d`) and a feature table, and link it. -/
def check {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) :
    Except CheckError (LModule Form) :=
  -- a version above 9.5 is none the spec this follows describes (11.1.1)
  if decide ((⟨9, 5⟩ : Version) < m.version) then .error (.badVersion m.version) else
  match Check.firstBad (·.validAt m.version) (Check.targets m) with
  | some a => .error (.badTarget a m.version)
  | none =>
    match Check.badOptions m with
    | some a => .error (.badTargetOptions a)
    | none =>
    match Check.declarations table m.items m.config with
    | some e => .error e
    | none =>
      match link d m with
      | .error e => .error (.link e)
      | .ok lm =>
        match Check.opaqueInit lm with
        | some name => .error (.badInit "" name)
        | none      => (lm.funcs.forM (Check.function table d)).map fun _ => lm

/-- A module that passes the check is the module linked: the check adds conditions, and
does not change what is run. So a statement about the linked module of a text that passes
the check is a statement about the checked module. -/
theorem link_of_check {Form : Type u} {table : FeatureTable} {d : Decoder Form} {m : Module}
    {lm : LModule Form} (h : check table d m = .ok lm) : link d m = .ok lm := by
  unfold check at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i lm' hl
            split at h
            · cases h
            · cases hf : lm'.funcs.forM (Check.function table d) with
              | error e => rw [hf] at h; cases h
              | ok u => rw [hf] at h; cases h; exact hl

/-- The module is valid under the instruction set and feature table. -/
def Module.Valid {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) : Prop :=
  (check table d m).isOk = true

instance {Form : Type u} (table : FeatureTable) (d : Decoder Form) (m : Module) :
    Decidable (m.Valid table d) :=
  inferInstanceAs (Decidable (_ = _))

end PTX
