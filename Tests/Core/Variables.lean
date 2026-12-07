module

public import PTXLean.Core
public import Tests.Core.Syntax
public import Tests.Core.Linked

/-!
# Checked examples for declarations: state spaces, array shapes, initializers

One example for each probe of `scripts/probes/variables.sh`, under the same name. The
verdict of `check` is the one `ptxas` gives, except where an example is marked STRICTER.
Where the probe compares the bytes `ptxas` stores, the example compares the bytes of
`Layout.image`.

The toy instruction set and the feature table are those of `Tests/Core/Linked.lean`.
-/

@[expose] public section

namespace PTX.Tests.Variables

open PTX.Tests.Syntax PTX.Tests.Linked DataType

/-- A declaration with an array shape and an initializer. -/
def var (space : StateSpace) (t : DataType) (name : String := "x") (dims : List (Option Nat) := [])
    (init : List InitItem := []) (len : Nat := 1) : VarDecl :=
  { space, type := .data ⟨t, len⟩, name, dims, init }

/-- A module-scope `.global` variable. -/
def gl (t : DataType) (name : String := "x") (dims : List (Option Nat) := [])
    (init : List InitItem := []) (len : Nat := 1) : Item :=
  .var (var .global t name dims init len)

/-- A constant-expression value. -/
def val (e : ConstExpr) : InitItem := .value (.const e)
/-- `{ ... }` -/
def br (items : List InitItem) : List InitItem := [.open] ++ items ++ [.close]
/-- `{k1, k2, ...}` -/
def ints (ks : List Nat) : List InitItem := br (ks.map fun k => val (.int k))
/-- `{{...}, {...}}` -/
def rows (rs : List (List Nat)) : List InitItem := br (rs.flatMap ints)
/-- The address of a name. -/
def adr (name : String) (off : Nat := 0) (generic : Bool := false) (mask : Option Nat := none) :
    InitItem :=
  .value (.addr name (.int off) generic) mask

def tex (space : StateSpace) (name : String := "t") : VarDecl :=
  { space, type := .texref, name }

/-! ### A layout for the examples

The variables of each state space one after the other in the order of declaration, each at
the next multiple of its alignment. Any admissible layout would do. -/

def windows : Windows where
  const  := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared := ⟨0x30000, 0x10000⟩
  param  := ⟨0x40000, 0x1000⟩

/-- The next free offset of each static state space. -/
structure Cursor where
  global : Nat := 0x100000
  const  : Nat := 0
  shared : Nat := 0

def place (cur : Cursor) (v : LVar) : Cursor × Placement :=
  let size := v.size?.getD 16
  let align := v.decl.alignment.getD 1
  let up (x : Nat) : Nat := (x + align - 1) / align * align
  match v.space with
  | .const  => ({ cur with const := up cur.const + size }, ⟨up cur.const, size⟩)
  | .shared => ({ cur with shared := up cur.shared + size }, ⟨up cur.shared, size⟩)
  | _       => ({ cur with global := up cur.global + size }, ⟨up cur.global, size⟩)

def placeAll (cur : Cursor) : List LVar → Cursor × List (Option Placement)
  | [] => (cur, [])
  | v :: rest =>
    if v.isStatic then
      let (cur, p) := place cur v
      let (cur, ps) := placeAll cur rest
      (cur, some p :: ps)
    else
      let (cur, ps) := placeAll cur rest
      (cur, none :: ps)

def placeFuncs (cur : Cursor) : List (LFunction LInstr) → List (List (Option Placement))
  | [] => []
  | f :: rest => let (cur, ps) := placeAll cur f.vars; ps :: placeFuncs cur rest

def layoutOf (m : LModule LInstr) : Layout :=
  let (cur, vars) := placeAll {} m.vars
  { windows, vars, funcVars := placeFuncs cur m.funcs,
    funcs := (List.range m.funcs.length).map fun i => 0x80000000 + 16 * i }

/-- The linked module, if the items are valid. -/
def checked (items : List Item) : Option (LModule LInstr) := (check table toy (modOf items)).toOption

/-- The initial bytes of the regions of global or constant memory, in the order of
declaration, under `layoutOf`. -/
def stored (items : List Item) (space : StateSpace := .global) : Option (List (List Nat)) :=
  (checked items).bind fun m =>
    ((layoutOf m).image m).map fun im =>
      (if space == .const then im.const else im.global).regions.map fun r =>
        r.bytes.toList.map (·.toNat)

/-- The layout of the examples is admissible for the module. -/
def fits (items : List Item) : Option Bool :=
  (checked items).map fun m => (layoutOf m).admissible m

/-! ### Where a state space may be declared -/

-- global-at-module
example : verdict [gl u32] = none := by decide +kernel
-- const-at-module
example : verdict [.var (var .const u32)] = none := by decide +kernel
-- shared-at-module
example : verdict [.var (var .shared u32)] = none := by decide +kernel
-- local-at-module
example : verdict [.var (var .local u32)] = some (.badSpace "" "x") := by decide +kernel
-- param-at-module
example : verdict [.var (var .param u32)] = some (.badSpace "" "x") := by decide +kernel
-- tex-at-module
example : verdict [.var (var .tex u32)] = some (.badSpace "" "x") := by decide +kernel
-- statics-in-body
example : verdict [kernel [.decl (var .global u32), .decl (var .const u32 "y"),
    .decl (var .shared u32 "z"), ret]] = none := by decide +kernel
-- local-and-param-in-body
example : verdict [kernel [.decl (var .local u32), .decl (var .param u32 "y"), ret]] = none := by
  decide +kernel
-- tex-in-body
example : verdict [kernel [.decl (var .tex u32), ret]] = some (.badSpace "k" "x") := by
  decide +kernel
-- texref-at-module
example : verdict [.var (tex .global)] = none := by decide +kernel
-- texref-const
example : verdict [.var (tex .const)] = some (.badSpace "" "t") := by decide +kernel
-- texref-in-body
example : verdict [kernel [.decl (tex .global), ret]] = some (.badSpace "k" "t") := by
  decide +kernel
-- texref-kernel-parameter
example : verdict [func "k" [tex .param] body (kind := .entry)] = none := by decide +kernel
-- texref-function-parameter
example : verdict [func "f" [tex .param] body] = some (.badSpace "f" "t") := by decide +kernel
-- kernel-parameter-register
example : verdict [func "k" [var .reg u32] body (kind := .entry)] = some (.badSpace "k" "x") := by
  decide +kernel
-- kernel-parameter-global
example : verdict [func "k" [var .global u32] body (kind := .entry)]
    = some (.badSpace "k" "x") := by decide +kernel
-- function-parameter-register
example : verdict [func "f" [var .reg u32] body] = none := by decide +kernel
-- function-parameter-param
example : verdict [func "f" [var .param u32] body] = none := by decide +kernel
-- function-parameter-local
example : verdict [func "f" [var .local u32] body] = some (.badSpace "f" "x") := by decide +kernel
-- function-return-global
example : verdict [func "f" [] body (ret := [var .global u32])] = some (.badSpace "f" "x") := by
  decide +kernel
-- prototype-parameter-global
example : verdict [kernel [.callPrototype "P" [] [var .global u32 "_"], ret]]
    = some (.badSpace "k" "_") := by decide +kernel
-- kernel-return-value
example : verdict [func "k" [] body (ret := [var .param u32 "r"]) (kind := .entry)]
    = some (.badSignature "k") := by decide +kernel
-- two-return-values
example : verdict [func "f" [] none (linkage := .extern) (ret := [var .reg u32 "a", var .reg u32 "b"])]
    = some (.badSignature "f") := by decide +kernel

/-! ### Array shapes and parameterized names -/

-- array
example : verdict [gl u32 "a" [some 4]] = none := by decide +kernel
example : (checked [gl u32 "a" [some 4]]).map (·.vars.map (·.size?)) = some [some 16] := by
  decide +kernel
-- array-of-vectors
example : (checked [gl f32 "a" [some 3] (len := 4)]).map (·.vars.map (·.size?))
    = some [some 48] := by decide +kernel
-- dimension-zero
example : verdict [gl u32 "a" [some 0]] = some (.badShape "" "a") := by decide +kernel
-- dimension-zero-extern: STRICTER, `ptxas` reads `a[0]` as `a[]`.
example : verdict [.var { var .global u32 "a" [some 0] with linkage := .extern }]
    = some (.badShape "" "a") := by decide +kernel
-- dimension-zero-with-initializer: STRICTER
example : verdict [gl u32 "a" [some 0] (ints [1, 2])] = some (.badShape "" "a") := by
  decide +kernel
-- inner-dimension-zero
example : verdict [gl u32 "a" [some 2, some 0]] = some (.badShape "" "a") := by decide +kernel
-- open-without-initializer
example : verdict [gl u32 "a" [none]] = some (.badShape "" "a") := by decide +kernel
-- open-with-initializer
example : stored [gl u32 "a" [none] (ints [1, 2])] = some [[1, 0, 0, 0, 2, 0, 0, 0]] := by
  decide +kernel
example : (checked [gl u32 "a" [none] (ints [1, 2])]).map (·.vars.map (·.shape))
    = some [some [2]] := by decide +kernel
-- open-with-empty-initializer
example : verdict [gl u32 "a" [none] (br [])] = some (.badInit "" "a") := by decide +kernel
-- open-second-dimension
example : verdict [gl u32 "a" [some 2, none] (rows [[1, 2], [3, 4]])]
    = some (.badShape "" "a") := by decide +kernel
-- open-extern
example : verdict [.var { var .global u32 "a" [none] with linkage := .extern }] = none := by
  decide +kernel
example : (checked [.var { var .global u32 "a" [none] with linkage := .extern }]).map
    (·.vars.map (·.size?)) = some [none] := by decide +kernel
-- open-shared
example : verdict [.var (var .shared u32 "a" [none])] = some (.badShape "" "a") := by
  decide +kernel
-- open-local
example : verdict [kernel [.decl (var .local u32 "a" [none]), ret]]
    = some (.badShape "k" "a") := by decide +kernel
-- open-call-parameter
example : verdict [kernel [.decl (var .param u32 "a" [none]), ret]]
    = some (.badShape "k" "a") := by decide +kernel
-- open-kernel-parameter
example : verdict [func "k" [var .param u32 "a" [none]] body (kind := .entry)]
    = some (.badShape "k" "a") := by decide +kernel
-- open-function-parameter: "the last parameter in the parameter list may be a `.param`
-- array of type `.b8` with no size specified" (11.3.2). `ptxas` takes other element types;
-- the check follows the spec. (Found in a review.)
example : verdict [func "f" [var .param u32 "a" [none]] body] = some (.badSignature "f") := by
  decide +kernel
example : (verdict [func "f" [var .param b8 "a" [none]] body],
    verdict [func "f" [var .reg u32 "n", var .param b8 "a" [none]] body],
    verdict [func "f" [var .param b8 "a" [none], var .reg u32 "n"] body])
    = (none, none, some (.badSignature "f")) := by decide +kernel
-- open-function-return
example : verdict [func "f" [] body (ret := [var .param u32 "r" [none]])]
    = some (.badShape "f" "r") := by decide +kernel
-- register-array
example : verdict [kernel [.decl (var .reg u32 "r" [some 4]), ret]]
    = some (.badShape "k" "r") := by decide +kernel
-- register-array-parameter
example : verdict [func "f" [var .reg u32 "a" [some 2]] body] = some (.badShape "f" "a") := by
  decide +kernel
-- register-array-parameter-declared: STRICTER. `ptxas` looks at the shape of a register only
-- where it allocates one, so not in a declaration without a body or a `.callprototype`.
example : verdict [func "f" [var .reg u32 "a" [some 2]] none (linkage := .extern)]
    = some (.badShape "f" "a") := by decide +kernel
-- open-rows-inner-row-short: STRICTER, like inner-row-short further down
example : verdict [gl u32 "a" [none, some 2] (rows [[1], [3]])] = some (.badInit "" "a") := by
  decide +kernel
-- parameterized
example : (checked [.var (decl .global u32 "a" (some 4))]).map (·.vars.map (·.name))
    = some ["a0", "a1", "a2", "a3"] := by decide +kernel
-- parameterized-local
example : verdict [kernel [.decl (decl .local u32 "a" (some 3)), ret]] = none := by
  decide +kernel
-- parameterized-array
example : verdict [.var { decl .global u32 "a" (some 4) with dims := [some 2] }]
    = some (.badShape "" "a") := by decide +kernel
-- parameterized-initializer
example : verdict [.var { decl .global u32 "a" (some 2) with init := [val (.int 1)] }]
    = some (.badShape "" "a") := by decide +kernel
-- parameterized-parameter
example : verdict [func "k" [decl .param u32 "a" (some 3)] body (kind := .entry)]
    = some (.badShape "k" "a") := by decide +kernel
-- extern-shape-agrees-with-initializer
example : verdict [.var { var .global u32 "a" [some 2] with linkage := .extern },
    .var { var .global u32 "a" [none] (ints [1, 2]) with linkage := .visible }] = none := by
  decide +kernel
-- extern-shape-differs-from-initializer
example : verdict [.var { var .global u32 "a" [some 3] with linkage := .extern },
    .var { var .global u32 "a" [none] (ints [1, 2]) with linkage := .visible }]
    = some (.link (.inconsistentVariable "a")) := by decide +kernel

/-! ### Where an initializer is allowed -/

-- initializer-global
example : stored [gl u32 (init := [val (.int 0x11223344)])] = some [[0x44, 0x33, 0x22, 0x11]] := by
  decide +kernel
-- initializer-const
example : stored [.var (var .const u16 "c" [some 2] (ints [0xbeef, 0x6162]))] .const
    = some [[0xef, 0xbe, 0x62, 0x61]] := by decide +kernel
-- initializer-shared
example : verdict [.var (var .shared u32 (init := [val (.int 1)]))] = some (.badInit "" "x") := by
  decide +kernel
-- initializer-local
example : verdict [kernel [.decl (var .local u32 (init := [val (.int 1)])), ret]]
    = some (.badInit "k" "x") := by decide +kernel
-- initializer-register
example : verdict [kernel [.decl (var .reg u32 (init := [val (.int 1)])), ret]]
    = some (.badInit "k" "x") := by decide +kernel
-- initializer-call-parameter
example : verdict [kernel [.decl (var .param u32 (init := [val (.int 1)])), ret]]
    = some (.badInit "k" "x") := by decide +kernel
-- initializer-global-in-body
example : stored [kernel [.decl (var .global u32 (init := [val (.int 7)])), ret]]
    = some [[7, 0, 0, 0]] := by decide +kernel

/-! ### An initializer value converts to the type of the variable -/

def bad : Option CheckError := some (.badInit "" "x")
/-- A scalar `.global` variable `x` with one value. -/
def one (t : DataType) (e : ConstExpr) : List Item := [gl t (init := [val e])]

-- integer-for-f32
example : verdict (one f32 (.int 1)) = bad := by decide +kernel
-- decimal-for-u32
example : verdict (one u32 (.float 1.5)) = bad := by decide +kernel
-- initializer-f16
example : verdict (one f16 (.float 1.5)) = bad := by decide +kernel
-- initializer-f16x2
example : verdict (one f16x2 (.float 1.5)) = bad := by decide +kernel
-- decimal-for-f32
example : stored (one f32 (.float 1.5)) = some [[0, 0, 0xc0, 0x3f]] := by decide +kernel
-- decimal-for-f64
example : stored (one f64 (.float 1.5)) = some [[0, 0, 0, 0, 0, 0, 0xf8, 0x3f]] := by decide +kernel
-- decimal-for-b64
example : stored (one b64 (.float 1.5)) = some [[0, 0, 0, 0, 0, 0, 0xf8, 0x3f]] := by decide +kernel
-- decimal-rounds-for-f32
example : stored (one f32 (.float 0.1)) = some [[0xcd, 0xcc, 0xcc, 0x3d]] := by decide +kernel
-- decimal-overflows-f32
example : stored (one f32 (.float (10 ^ 39))) = some [[0, 0, 0x80, 0x7f]] := by decide +kernel
-- integer-wraps-u8
example : stored (one u8 (.bin .add (.int 256) (.int 7))) = some [[7]] := by decide +kernel
-- integer-255-for-s8
example : stored (one s8 (.int 255)) = some [[0xff]] := by decide +kernel
-- negative-for-s64
example : stored (one s64 (.un .neg (.int 2))) = some [[0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]] := by
  decide +kernel
-- single-for-b32
example : stored (one b32 (.f32Bits 0x3f800000)) = some [[0, 0, 0x80, 0x3f]] := by decide +kernel
-- single-for-u32
example : verdict (one u32 (.f32Bits 0x3f800000)) = bad := by decide +kernel
-- double-bits-for-u64
example : verdict (one u64 (.f64Bits 0x3ff0000000000000)) = bad := by decide +kernel
-- decimal-for-b32: STRICTER, `ptxas` stores the single-precision value.
example : verdict (one b32 (.float 1.5)) = bad := by decide +kernel
-- decimal-for-b16: STRICTER, `ptxas` stores the low bits of the single-precision value.
example : verdict (one b16 (.float 1.5)) = bad := by decide +kernel
-- single-for-f64: STRICTER, `ptxas` zero-extends the 32 bits.
example : verdict (one f64 (.f32Bits 0x3f800000)) = bad := by decide +kernel
-- nan-for-f32: STRICTER, `ptxas` stores the default NaN, whatever the payload; in an
-- instruction it keeps the payload, and the core follows it there (`Const.toBits?`).
example : verdict (one f32 (.f64Bits 0x7ff8000000000001)) = bad := by decide +kernel
-- initializer-b128: STRICTER, `ptxas` writes the low 64 bits and leaves the others unset.
example : verdict (one b128 (.int 1)) = bad := by decide +kernel
-- empty-initializer-f16: STRICTER, no initializer is allowed for `.f16`.
example : verdict [gl f16 "a" [some 2] (br [])] = some (.badInit "" "a") := by decide +kernel

/-! ### The braces of an initializer follow the shape -/

def badA : Option CheckError := some (.badInit "" "a")

-- scalar-in-braces
example : verdict [gl u32 (init := ints [1])] = bad := by decide +kernel
-- array-without-braces
example : verdict [gl u32 "a" [some 2] [val (.int 1)]] = badA := by decide +kernel
-- too-many-elements
example : verdict [gl u32 "a" [some 2] (ints [1, 2, 3])] = badA := by decide +kernel
-- fewer-elements
example : stored [gl u32 "a" [some 3] (ints [1])] = some [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel
-- empty-braces
example : stored [gl u32 "a" [some 3] (br [])] = some [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel
-- nested
example : stored [gl u8 "a" [some 2, some 3] (rows [[1, 2, 3], [4, 5, 6]])]
    = some [[1, 2, 3, 4, 5, 6]] := by decide +kernel
example : stored [gl u32 "a" [some 2, some 3] (rows [[1, 2, 3], [4, 5, 6]])]
    = some [[1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0]] := by
  decide +kernel
-- flat-for-two-dimensions
example : verdict [gl u32 "a" [some 2, some 2] (ints [1, 2, 3, 4])] = badA := by decide +kernel
-- too-deep
example : verdict [gl u32 "a" [some 2, some 2] (br (br (ints [1])))] = badA := by decide +kernel
-- mixed-depth
example : verdict [gl u32 "a" [some 2, some 2] (br (ints [1, 2] ++ [val (.int 3)]))] = badA := by
  decide +kernel
-- row-too-long
example : verdict [gl u32 "a" [some 2, some 2] (rows [[1, 2, 3]])] = badA := by decide +kernel
-- too-many-rows
example : verdict [gl u32 "a" [some 2, some 2] (rows [[1, 2], [3, 4], [5, 6]])] = badA := by
  decide +kernel
-- open-rows
example : stored [gl u8 "a" [none, some 2] (rows [[1, 2], [3, 4], [5, 6]])]
    = some [[1, 2, 3, 4, 5, 6]] := by decide +kernel
example : (checked [gl u32 "a" [none, some 2] (rows [[1, 2], [3, 4], [5, 6]])]).map
    (·.vars.map (·.shape)) = some [some [3, 2]] := by decide +kernel
-- last-row-short
example : stored [gl u8 "a" [some 2, some 2] (rows [[1, 2], [3]])] = some [[1, 2, 3, 0]] := by
  decide +kernel
-- inner-row-short: STRICTER. The spec puts 3 in `a[1][0]`; `ptxas` writes the values one
-- after the other and puts it in `a[0][1]`.
example : verdict [gl u32 "a" [some 2, some 2] (rows [[1], [3]])] = badA := by decide +kernel
-- vector
example : stored [gl u32 "v" (init := ints [1, 2]) (len := 2)]
    = some [[1, 0, 0, 0, 2, 0, 0, 0]] := by decide +kernel
-- vector-short
example : verdict [gl u32 "v" (init := ints [1]) (len := 2)] = some (.badInit "" "v") := by
  decide +kernel
-- vector-long
example : verdict [gl u32 "v" (init := ints [1, 2, 3]) (len := 2)] = some (.badInit "" "v") := by
  decide +kernel
-- vector-without-braces
example : verdict [gl u32 "v" (init := [val (.int 1)]) (len := 2)] = some (.badInit "" "v") := by
  decide +kernel
-- vector-array
example : stored [gl u8 "v" [some 2] (rows [[1, 2, 3, 4], [5, 6, 7, 8]]) (len := 4)]
    = some [[1, 2, 3, 4, 5, 6, 7, 8]] := by decide +kernel
-- vector-array-flat
example : verdict [gl u8 "v" [some 2] (ints [1, 2, 3, 4, 5, 6, 7, 8]) (len := 4)]
    = some (.badInit "" "v") := by decide +kernel
-- vector-array-short-vector
example : verdict [gl u8 "v" [some 2] (rows [[1, 2], [5]]) (len := 4)]
    = some (.badInit "" "v") := by decide +kernel

/-! ### Addresses in an initializer

`ptxas` leaves an address to the loader, so there are no bytes to compare. The examples
show the value under the layout of this file: globals from `0x100000` on, the `.const`
window at `0x10000`. -/

def badP : Option CheckError := some (.badInit "" "p")
def x4 : Item := gl u32 "x" [some 4]
/-- `p`, holding the address of `x`. -/
def ptr (t : DataType) (item : InitItem := adr "x") : Item := gl t "p" (init := [item])

-- address-u64: `x` is at `0x100000`
example : stored [gl u32, ptr u64] = some [[0, 0, 0, 0], [0, 0, 0x10, 0, 0, 0, 0, 0]] := by
  decide +kernel
-- address-u32: STRICTER. The address has 64 bits; loaded on the GPU, the four bytes after
-- `p` hold its upper half.
example : verdict [gl u32, ptr u32] = badP := by decide +kernel
-- With 32-bit addresses a `.u32` variable holds one. From the spec only: `ptxas` of CUDA 13.2
-- refuses `.address_size 32` on every target.
example : checkError table { modOf [gl u32, ptr u32] with addressSize := some .a32 } = none := by
  decide +kernel
example : checkError table { modOf [gl u32, ptr u64] with addressSize := some .a32 } = none := by
  decide +kernel
-- address-u16
example : verdict [gl u32, ptr u16] = badP := by decide +kernel
-- address-s64
example : verdict [gl u32, ptr s64] = badP := by decide +kernel
-- address-b64
example : verdict [gl u32, ptr b64] = badP := by decide +kernel
-- address-offset
example : (stored [x4, ptr u64 (adr "x" 4)]).map (·.drop 1)
    = some [[4, 0, 0x10, 0, 0, 0, 0, 0]] := by decide +kernel
-- address-generic: in global memory an offset is its own generic address
example : (stored [x4, gl u64 "p" [some 2] (br [adr "x" 0 true, adr "x" 8 true])]).map (·.drop 1)
    = some [[0, 0, 0x10, 0, 0, 0, 0, 0, 8, 0, 0x10, 0, 0, 0, 0, 0]] := by decide +kernel
-- address-of-const: the offset of `x` in `.const` is 0 and its generic address `0x10000`
example : stored [.var (var .const u32), ptr u64,
    .var (var .const u64 "q" (init := [adr "x" 0 true]))] = some [[0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide +kernel
example : stored [.var (var .const u32), ptr u64,
    .var (var .const u64 "q" (init := [adr "x" 0 true]))] .const
    = some [[0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]] := by decide +kernel
-- address-of-shared
example : verdict [.var (var .shared u32), ptr u64] = some (.link (.badUse "" "x")) := by
  decide +kernel
-- address-forward
example : verdict [ptr u64, gl u32] = some (.link (.unknownName "" "x")) := by decide +kernel
-- address-of-itself
example : verdict [ptr u64 (adr "p")] = some (.link (.unknownName "" "p")) := by decide +kernel
-- address-of-extern
example : verdict [.var { var .global u32 with linkage := .extern }, ptr u64] = none := by
  decide +kernel
-- address-unknown
example : verdict [ptr u64 (adr "nosuch")] = some (.link (.unknownName "" "nosuch")) := by
  decide +kernel
-- address-of-function: functions are at `0x80000000` and `0x80000010` in this layout
example : stored [func "f" [] body, kernel [ret], gl u64 "p" [some 2] (br [adr "f", adr "k"])]
    = some [[0, 0, 0, 0x80, 0, 0, 0, 0, 0x10, 0, 0, 0x80, 0, 0, 0, 0]] := by decide +kernel
-- address-of-function-u32: STRICTER, like address-u32
example : verdict [func "f" [] body, ptr u32 (adr "f")] = badP := by decide +kernel
-- address-of-function-offset
example : verdict [func "f" [] body, ptr u64 (adr "f" 4)] = some (.link (.badUse "" "f")) := by
  decide +kernel
-- address-of-function-generic
example : verdict [func "f" [] body, ptr u64 (adr "f" 0 true)]
    = some (.link (.badUse "" "f")) := by decide +kernel
-- address-of-function-forward
example : verdict [ptr u64 (adr "f"), func "f" [] body] = some (.link (.unknownName "" "f")) := by
  decide +kernel
-- address-of-label
example : verdict [kernel [L "L", ret, .decl (var .global u64 "p" (init := [adr "L"]))]]
    = some (.link (.badUse "k" "L")) := by decide +kernel
-- address-of-local
example : verdict [kernel [.decl (var .local u32), .decl (var .global u64 "p" (init := [adr "x"])),
    ret]] = some (.link (.badUse "k" "x")) := by decide +kernel
-- address-of-parameter
example : verdict [func "k" [par u32 "a"]
    (some [.decl (var .global u64 "p" (init := [adr "a"])), ret]) (kind := .entry)]
    = some (.link (.badUse "k" "a")) := by decide +kernel
-- address-of-body-global
example : stored [kernel [.decl (var .global u32), .decl (var .global u64 "p" (init := [adr "x"])),
    ret]] = some [[0, 0, 0, 0], [0, 0, 0x10, 0, 0, 0, 0, 0]] := by decide +kernel
-- address-of-special-register
example : verdict [ptr u64 (adr "%tid")] = some (.link (.badUse "" "%tid")) := by decide +kernel

/-! ### The `mask()` operator -/

/-- `x`, placed at `0x100000`, then eight bytes to keep `p` away from a round address. -/
def masked (t : DataType) (items : List InitItem) (dims : List (Option Nat) := []) : List Item :=
  [gl u32, gl t "p" dims items]

-- mask: byte 0 and byte 7 of `0x100000`; byte 2 is the `0x10`
example : (stored (masked u8 (br [adr "x" 0 false (some 0xff), adr "x" 0 false (some 0xff0000),
    adr "x" 0 false (some 0xff00000000000000)]) [some 3])).map (·.drop 1)
    = some [[0, 0x10, 0]] := by decide +kernel
-- mask-generic-offset
example : (stored [x4, gl u8 "p" (init := [adr "x" 4 true (some 0xff)])]).map (·.drop 1)
    = some [[4]] := by decide +kernel
-- mask-two-bytes
example : verdict (masked u8 [adr "x" 0 false (some 0xffff)]) = badP := by decide +kernel
-- mask-half-byte
example : verdict (masked u8 [adr "x" 0 false (some 0xf0)]) = badP := by decide +kernel
-- mask-u32
example : (stored (masked u32 [adr "x" 0 false (some 0xff0000)])).map (·.drop 1)
    = some [[0x10, 0, 0, 0]] := by decide +kernel
-- mask-u16
example : verdict (masked u16 [adr "x" 0 false (some 0xff)]) = badP := by decide +kernel
-- mask-constant
example : stored [gl u64 "p" (init := [.value (.const (.int 0x12345678)) (some 0xff0000)])]
    = some [[0x34, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel
-- mask-constant-bytes
example : stored [gl u8 "a" [some 2] (br [.value (.const (.int 0x1234)) (some 0xff),
    .value (.const (.int 0x1234)) (some 0xff00)])] = some [[0x34, 0x12]] := by decide +kernel
-- mask-constant-s16
example : stored [gl s16 "p" (init := [.value (.const (.int 0x1234)) (some 0xff00)])]
    = some [[0x12, 0]] := by decide +kernel
-- mask-constant-f32
example : verdict [gl f32 "p" (init := [.value (.const (.int 0x1234)) (some 0xff00)])] = badP := by
  decide +kernel
-- mask-address-s16
example : verdict (masked s16 [adr "x" 0 false (some 0xff)]) = badP := by decide +kernel
-- mask-decimal
example : verdict [gl u8 "p" (init := [.value (.const (.float 1.5)) (some 0xff)])] = badP := by
  decide +kernel
-- mask-version-7.0
example : verdict (masked u8 [adr "x" 0 false (some 0xff)]) ⟨7, 0⟩ 80
    = some (.unavailableType "" "p" Init.maskFeature) := by decide +kernel
-- mask-version-7.1
example : verdict (masked u8 [adr "x" 0 false (some 0xff)]) ⟨7, 1⟩ 80 = none := by decide +kernel

def maskedConst : List Item := [gl u8 "p" (init := [.value (.const (.int 1000)) (some 0xff)])]

-- mask-constant-version-7.1
example : verdict maskedConst ⟨7, 1⟩ 80
    = some (.unavailableType "" "p" Init.maskConstFeature) := by decide +kernel
-- mask-constant-version-7.2: STRICTER. The spec has it from 7.3; `ptxas` takes it from 7.2.
example : verdict maskedConst ⟨7, 2⟩ 80
    = some (.unavailableType "" "p" Init.maskConstFeature) := by decide +kernel
-- mask-constant-version-7.3
example : verdict maskedConst ⟨7, 3⟩ 80 = none := by decide +kernel

/-! ### The layout of the examples is admissible -/

example : fits [gl u32, ptr u64] = some true := by decide +kernel
example : fits [x4, .var (var .const u16 "c" [some 2] (ints [0xbeef, 0x6162])),
    .var (var .shared u8 "s" [some 100]),
    kernel [.decl (var .global u32 "y"), .decl (var .local u32 "l"), ret]] = some true := by
  decide +kernel
example : (checked sample.items).map (fun m => (layoutOf m).admissible m) = some true := by
  decide +kernel

/-! ### Rules found missing in the review of the whole core (2026-12-04)

Each is a rule of the spec the check did not have; `ptxas` enforces some of them and not
others, and the check follows the spec where `ptxas` takes more. -/

/-- A kernel `k` with these directives and parameters. -/
def entry (tuning : List Tuning) (params : List VarDecl := []) : Item :=
  .func { kind := .entry, name := "k", params, tuning, body := some [ret] }

/-- A device function `f` with these directives and return parameters; a declaration
if it has no body. -/
def fnWith (tuning : List Tuning) (rets : List VarDecl := []) (body : Option (List Stmt) := some [ret]) :
    Item :=
  .func { kind := .func, name := "f", ret := rets, tuning, body }

/-- A kernel parameter of 16382 bytes at a multiple of 16. -/
def alignedBytes (name : String) : VarDecl :=
  { var .param b8 name [some 16382] with align := some 16 }

/-- `.attribute(.unified(1, k))` -/
def uni (k : Nat) : Attribute := { name := "unified", args := [.int 1, .int k] }

/-- The function under another name. -/
def rename (name : String) : Item → Item
  | .func f => .func { f with name }
  | i       => i

/-- A kernel parameter that is a pointer into a state space. -/
def ptrTo (sp : StateSpace) : VarDecl :=
  { var .param u64 "p" with ptr := some { space := some sp } }

-- "The `.reqntid` directive cannot be used in conjunction with the `.maxntid` directive"
-- (11.5.3); `.maxclusterrank` not with `.reqnctapercluster`; `.blocksareclusters` "also
-- needs `.reqntid` and `.reqnctapercluster`" (11.9.1); each alone, or with what it needs,
-- passes.
example : (verdict [entry [⟨"reqntid", [32]⟩, ⟨"maxntid", [32]⟩]],
    verdict [entry [⟨"maxclusterrank", [2]⟩, ⟨"reqnctapercluster", [2]⟩]],
    verdict [entry [⟨"blocksareclusters", []⟩]],
    verdict [entry [⟨"blocksareclusters", []⟩, ⟨"reqntid", [32]⟩, ⟨"reqnctapercluster", [2]⟩]],
    verdict [entry [⟨"reqntid", [32]⟩]])
    = (some (.badDirectives "k"), some (.badDirectives "k"), some (.badDirectives "k"), none,
       none) := by decide +kernel
-- "`.noreturn` directive cannot be specified on functions which have return parameters"
-- (11.3.2), and a declaration and the definition say the same directives.
example : (verdict [fnWith [⟨"noreturn", []⟩] [var .reg u32 "r"]],
    verdict [fnWith [⟨"noreturn", []⟩] [] none, fnWith []],
    verdict [fnWith [⟨"noreturn", []⟩] [] none, fnWith [⟨"noreturn", []⟩]])
    = (some (.badDirectives "f"), some (.link (.inconsistentPrototypes "f")), none) := by
  decide +kernel
-- The parameters of a kernel take at most 32764 bytes from PTX 8.1 on, and 4352 before
-- (11.3.1).
example : (verdict [entry [] [var .param b8 "a" [some 32764]]] ⟨8, 1⟩ 80,
    verdict [entry [] [var .param b8 "a" [some 32765]]] ⟨8, 1⟩ 80,
    verdict [entry [] [var .param b8 "a" [some 4352]]] ⟨8, 0⟩ 80,
    verdict [entry [] [var .param b8 "a" [some 4353]]] ⟨8, 0⟩ 80,
    verdict [entry [] [var .param b8 "a" [some 4000], var .param u32 "b" [some 100]]] ⟨8, 0⟩ 80)
    = (none, some (.badSignature "k"), none, some (.badSignature "k"),
       some (.badSignature "k")) := by decide +kernel
-- A `.ptr` attribute names a state space a pointer can point into (5.1.6.3).
example : (verdict [entry [] [ptrTo .global]], verdict [entry [] [ptrTo .reg]],
    verdict [entry [] [ptrTo .param]])
    = (none, some (.badType "k" "p"), some (.badType "k" "p")) := by decide +kernel
-- "Opaque variables may not appear in initializers" (5.3).
example : verdict [.var (tex .global), gl u64 "p" (init := [adr "t"])]
    = some (.badInit "" "p") := by decide +kernel
/-- `.global .attribute(.unified(19, 95)) .u32 g` -/
def unifiedVar : VarDecl :=
  { var .global u32 "g" with attrs := [{ name := "unified", args := [.int 19, .int 95] }] }

-- The model is for PTX 7.0 to 9.5: a module of a later version does not pass the check
-- (and one that is only linked is not in scope, and so has no launch). A module with a
-- variable declared `.unified`, which is read-only and loaded with a qualifier that is not
-- defined, passes the check and is not in scope.
example : ((check table toy (modOf [kernel [ret]] ⟨9, 5⟩ 80)).toOption.map (·.inScope),
    (check table toy (modOf [kernel [ret]] ⟨10, 0⟩ 80)).toOption.map (·.inScope),
    (check table toy (modOf [.var unifiedVar, kernel [ret]] ⟨9, 2⟩ 90)).toOption.map
      (·.inScope))
    = (some true, none, some false) := by decide +kernel
example : (link toy (modOf [kernel [ret]] ⟨10, 0⟩ 80)).toOption.map (·.inScope) = some false := by
  decide +kernel
-- `.blocksareclusters` with one of the two it needs missing; `.noreturn` on a kernel,
-- which has no caller to return to (11.5.6).
example : (verdict [entry [⟨"blocksareclusters", []⟩, ⟨"reqntid", [32]⟩]],
    verdict [entry [⟨"blocksareclusters", []⟩, ⟨"reqnctapercluster", [2]⟩]],
    verdict [entry [⟨"noreturn", []⟩]])
    = (some (.badDirectives "k"), some (.badDirectives "k"), some (.badDirectives "k")) := by
  decide +kernel
-- A kernel's directives are about its launch and are not compared between a declaration
-- and the definition; those of a device function's prototype are.
example : verdict [.func { kind := .entry, name := "k" }, entry [⟨"maxntid", [32]⟩]] = none := by
  decide +kernel
-- An alias has the prototype of the function it stands for (11.3.3), `.noreturn` included:
-- else a call through the alias could return from a function declared not to.
example : (verdict [fnWith [⟨"noreturn", []⟩] [] none |> rename "a", fnWith [], .alias "a" "f"],
    verdict [fnWith [] [] none |> rename "a", fnWith [], .alias "a" "f"])
    = (some (.link (.badAlias "a")), none) := by decide +kernel
-- Two declarations of one variable agree in their attributes, so that which is kept does
-- not decide whether it is `.unified`.
example : (verdict [.var { unifiedVar with linkage := .extern },
      .var { (var .global u32 "g") with linkage := .extern }]).isSome = true := by
  decide +kernel
-- The parameters of a kernel are counted without what a layout puts between them: how
-- they are laid out is the implementation's, and a launch is asked again. So this passes
-- the check, though with 16 bytes of alignment each the two take more than the limit.
example : verdict [entry [] [alignedBytes "a", alignedBytes "b"]] ⟨8, 1⟩ 80 = none := by
  decide +kernel
-- Where a directive may stand: `.abi_preserve` on a device function and not on a kernel;
-- `.maxntid` and `.minperctamemory` on a kernel and not on a device function.
example : (verdict [fnWith [⟨"abi_preserve", [8]⟩]], verdict [entry [⟨"abi_preserve", [8]⟩]],
    verdict [fnWith [⟨"maxntid", [32]⟩]], verdict [fnWith [⟨"minperctamemory", [1024]⟩]])
    = (none, some (.badDirectives "k"), some (.badDirectives "f"), some (.badDirectives "f")) := by
  decide +kernel
-- A declaration and the definition of a function have the same attributes.
example : (verdict [.func { kind := .func, name := "f", attrs := [uni 2] },
      .func { kind := .func, name := "f", attrs := [uni 3], body := some [ret] }]).isSome
    = true := by decide +kernel
-- A version above 9.5 is named as what is wrong.
example : (check table toy (modOf [kernel [ret]] ⟨10, 0⟩ 80)).toOption.isNone = true := by
  decide +kernel
example : verdict [kernel [ret]] ⟨10, 0⟩ 80 = some (.badVersion ⟨10, 0⟩) := by decide +kernel

end PTX.Tests.Variables
