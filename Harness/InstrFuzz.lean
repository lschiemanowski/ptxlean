module

public import PTXLean.Core
public import PTXLean.Instructions
public import Harness.Print

/-!
# `lake exe instrfuzz`: the instructions against a GPU

Generates random programs of `mov` (also of the address of a variable), integer, floating-point, half-precision and
mixed-precision `add`, `add.cc` and `mad.cc` (each with `addc`, which reads its carry), `addc` (with `add.cc`, which sets the carry it reads), `sub.cc` (with `subc`, which reads its borrow), integer `sub`, `mul`, `div`, `rem`, `min` and `max`, `clz`, `bfind`, `brev`, `and`, `or`, `xor`, `not`, `cnot`, `lop3`, `shf`, `shl`, `shr`, `prmt`, `ld`, `st`, `cvta`, `isspacep`, `setp` (also half-precision), `selp`, `slct`, `nanosleep`, `bra`, `call`, `fma`, `rcp`, `sqrt`, `rsqrt`, floating-point `div`, floating-point
`abs`, floating-point `neg`, floating-point `min` and `max`,
and floating-point and half-precision `mul` (with guards,
special registers, components of a vector register, constants at the edges of the types,
NaNs, infinities and subnormal numbers, loads into wider registers, accesses in every
state space and through generic addresses, forward branches, counted loops, and calls of
device functions with parameters in registers and in memory), runs each
on the local GPU and in the model, and compares every register and every byte of memory
at the end.

```
lake exe instrfuzz [COUNT] [SEED] [DIR]
```

It needs the CUDA toolkit, `gcc` and an NVIDIA GPU, and is run from the root of the
repository (it compiles `scripts/probes/ptxrun.c`).

With `INSTRFUZZ_FOCUS=NAME,...` in the environment the generators of those names
(`simples`) are chosen about as often as all the others together. The gate of a unit runs
it so, with the unit's generator: the share of an instruction among the random programs
falls with every instruction the fuzzer gets, and a unit's forms would no longer be in
them.

**How a module is assembled.** By `ptxas -O0`, and the driver loads the result: the model
is of a module assembled without the optimizer (`docs/design.md`, 9.1), and there nothing
is fused, so the model must have the result of the device with the assembler's choice 0
everywhere. With `INSTRFUZZ_PTXAS=driver` in the environment the driver assembles the
module, with its optimizer on. Then the three choices are allowed at an `add` without a
rounding modifier, and the differences that are left are what the optimizer does beyond
fusing (`docs/deviations.md`, D9 to D13). Other options of `ptxas` can be given the same
way (`INSTRFUZZ_PTXAS="--fmad false"`). With `DIR` the generated modules are
kept there.

**What is compared.** One program gives two modules with the same registers, the same
variables and the same instructions. A program accesses five areas of 64 bytes: a
`.global`, a `.shared`, a `.local` and a `.const` array, and the start of a host buffer
whose address it loads from the kernel parameter. It first gives every byte of the four
writable areas and every register a value. The module for the model ends in `ret`. The
one for the GPU at the end stores every register and the three arrays into the host
buffer; the model does not run that part.
The model runs through `link`, `Machine.init` and `Step.thread`, step by step until the
thread is at the final `ret`, and its registers and memory are then compared with the
bytes of the buffer.

**Calls.** A program has three device functions with random bodies: one with registers
as parameters, one with a value in parameter memory, one with arrays. The kernel calls
them with registers, constants and `.param` variables, sometimes under a guard or with
`.uni`. A function works on its own registers and on the arrays of the module, so a call
shows in its result and in memory. In the model the oracle says where the frame of a
callee is (`Step.frameAnswers`); a function reads no variable before it has written it
and looks at no address, so the choice does not show.

**The oracle.** Where the model asks the oracle, the harness answers as the device
answers, and the comparison stays bit for bit. For an approximate instruction
(`rcp.approx`, `rcp.approx.ftz.f64`, `sqrt.approx`, `rsqrt`, `rsqrt.approx.ftz.f64`, `div.approx`, `div.full`, `ex2.approx` in single and half precision, `sin.approx`, `cos.approx`, `lg2.approx`, `tanh.approx`) the answer is what the device computed in this very
run: the module for the GPU logs each such result, and the model is run with the log; the
harness then tests that each logged result is one the model allows. The device's result is
not a function the model has, so this is how such a form is in random programs: what they
show of it is that the device's results are among those the model allows, and that the rest
of the program agrees whatever the result was. The same holds for an `add` without a rounding
modifier, which the assembler may have fused with a `mul`: its result is logged, and the
model must have that result for a choice of the assembler, which may be another each time
the instruction runs. A `createpolicy` is logged too: its result is any 64 bits in the
model, and the answer is the bits the device wrote. For the NaN an `fma` returns the answer is
`deviceNaN`. For a half-precision `add`, `sub` or `mul` with a NaN in an element the answer
is the whole value as the device has it, with `0x7fff` in that element (`halfWord`). A
half-precision `add` or `sub` without `.rn` is logged as the single-precision one is, and the
model must have its result for a choice of the assembler, one for both elements. The model itself says only that the result is a NaN. For `activemask` the answer
is the device's mask, logged in the same way: which threads are active together is not in
the model. For an integer `div` the
answer is what the device gives (`divAnswer`): all ones by zero, which `scripts/probes/div.py`
established for each of the six types and every dividend it ran, and where the two
roundings of the quotient differ, the quotient of C, rounded toward zero. For an integer `rem` the
answer is what the device gives (`remAnswer`): all ones by zero, and where the section
leaves the sign of the remainder to the machine, the remainder of C (`scripts/probes/rem.py`). For a double-precision
NaN the device has a second answer where the assembler evaluates the instruction itself,
which the harness cannot foresee. So a program replaces such a NaN at once by a fixed one
(`genFma`): the choice never shows, no program is set aside, and every difference is an
observation.

**Control flow.** A branch goes forward, over one to three instructions, with or without
a guard. A loop has a counter of its own (`%cnt`, with the predicate `%lp`) that nothing
else writes, and runs one to three times. So every program ends. The beginning of a
program is again a program: a label that a branch names and that was cut off is put at the
end.

The launch has 3 by 2 CTAs of 5 by 3 threads. On the GPU only thread (3, 2, 0) of CTA
(1, 1, 0) runs the program, so that no two threads write the same memory; it is the one
the model steps.

Where the arrays and the buffer are differs between the model and the GPU, so a program
never looks at an address: the address of the buffer, and the addresses of the arrays that
`mov` takes (`genMovAddr`, `genAddr32`, `genStAddr32`), stay in registers that are not compared, and are
used only to load and store through.

Not generated: accesses that are undefined (not aligned, or outside an area).

A program the driver rejects counts as a disagreement: the decoder accepted it. A program
that was not run at all (no device, no driver, a launch that failed) is not an observation:
it is counted apart as NOT RUN, nothing is cut down, and the exit code is 2 if that is all
that went wrong, 1 if a difference was observed.
-/

public section

namespace PTX.InstrFuzz

open DataType

/-! ## Random choices -/

/-- A random choice. It can read the *focus*: the names of the generators of `simples`
that are to be chosen more often than their weight says (`INSTRFUZZ_FOCUS`). -/
abbrev Gen := ReaderT (List String) (StateM StdGen)

/-- A number below `n` (0 if `n` is 0). -/
def rand (n : Nat) : Gen Nat :=
  if n = 0 then pure 0 else modifyGet fun g => randNat g 0 (n - 1)

def chance (num den : Nat) : Gen Bool := do return (← rand den) < num

/-- An operand that is a register or a component of one, with the type it is read as. -/
structure Place where
  atom : Atom
  type : DataType

instance : Inhabited Place := ⟨⟨.bucket, u32⟩⟩
instance : Inhabited DataType := ⟨u32⟩
instance : Inhabited Instructions.Setp.Cmp := ⟨.eq⟩
instance : Inhabited ConstExpr := ⟨.int 0⟩
instance : Inhabited Instructions.Cvt.Rounding := ⟨.none⟩

def pick {α : Type} [Inhabited α] (l : List α) : Gen α := do return l[(← rand l.length)]!

/-! ## Registers and memory -/

/-- Two registers of each of these types. -/
def scalarTypes : List DataType :=
  [u16, u32, u64, s16, s32, s64, b16, b32, b64, f32, f64, pred, b128]

def typeName (t : DataType) : String := t.name?.getD "?"

/-- The scalar registers, in the order they are declared: their number in the function. -/
def regs : List (String × DataType) :=
  scalarTypes.flatMap fun t => [("%" ++ typeName t ++ "a", t), ("%" ++ typeName t ++ "b", t)]

/-- A `.v4 .b32` register, declared after the scalars. Its components are operands of every
32-bit integer and bit-size type, as a `.u32` register's are, and of single-precision
`add` (9.7.3.3), which takes a `.b32` register and no `.u32` one. -/
def vec : String := "%v"

def comps : List (Fin 4) := [0, 1, 2, 3]

/-- Everything an instruction can read or write as a register. -/
def places : List Place :=
  regs.map (fun (n, t) => ⟨.ident n, t⟩) ++ comps.map fun i => ⟨.ident vec (some i), b32⟩

def preds : List Place := places.filter (·.type == pred)

/-- The special registers a `mov` reads here, with the type they are read as: those the
position gives, the legacy 16-bit reads among them. -/
def sregs : List Place :=
  let xyz (n : String) (t : DataType) : List Place := comps.map fun i => ⟨.ident n (some i), t⟩
  ["%tid", "%ntid", "%ctaid", "%nctaid"].flatMap (fun n => xyz n u32 ++ xyz n u16) ++
  ["%laneid", "%lanemask_eq", "%lanemask_lt", "%lanemask_le", "%lanemask_ge", "%lanemask_gt",
   "%cluster_ctarank", "%cluster_nctarank", "%dynamic_smem_size"].map (⟨.ident ·, u32⟩) ++
  [⟨.ident "%is_explicit_cluster", pred⟩]

/-- An area of memory the programs access: 64 bytes, aligned to 16. -/
structure Area where
  /-- The variable, or the register that holds the address of the host buffer. -/
  name     : String
  /-- The state space an instruction names for it. -/
  space    : String
  /-- An instruction may also name no state space. -/
  generic  : Bool := true
  writable : Bool := true

instance : Inhabited Area := ⟨⟨"g", "global", true, true⟩⟩

/-- A `.global`, a `.shared` and a `.local` array, the first 64 bytes of the host buffer
(through the register `%buf`), and a `.const` array. -/
def areas : List Area :=
  [⟨"g", "global", true, true⟩, ⟨"s", "shared", true, true⟩, ⟨"l", "local", true, true⟩,
   ⟨"%buf", "global", true, true⟩, ⟨"c", "const", false, false⟩]

def areaBytes : Nat := 64

/-- What the instructions of a function can use: its registers, the special registers,
and the areas of memory it can name. -/
structure Pool where
  places : List Place
  sregs  : List Place
  areas  : List Area

def Pool.preds (p : Pool) : List Place := p.places.filter (·.type == pred)

/-- What the kernel uses. -/
def kernelPool : Pool := ⟨places, sregs, areas⟩

/-- The registers of a device function: one or two of each kind, so that every instruction
type finds an operand. -/
def calleeRegs : List (String × DataType) :=
  [("%h0", b16), ("%x0", b32), ("%y0", b64), ("%t0", u32), ("%t1", u32), ("%w0", u64),
   ("%e0", f32), ("%g0", f64), ("%q0", pred), ("%q1", pred)]

/-- What a device function uses: its own registers, and the arrays of the module. The
`.local` array and the host buffer belong to the kernel. -/
def calleePool : Pool :=
  ⟨calleeRegs.map fun (n, t) => ⟨.ident n, t⟩, sregs,
   areas.filter fun a => a.name == "g" || a.name == "s" || a.name == "c"⟩

/-! ## Constants -/

def edges : List Nat :=
  [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7fffffff, 0x80000000,
   0xffffffff, 0x100000000, 0x7fffffffffffffff]

/-- An integer constant: an edge of a type or any 63-bit number, sometimes negated. -/
def genInt : Gen ConstExpr := do
  let n ← if ← chance 1 2 then pick edges else rand (2 ^ 63)
  if ← chance 1 3 then return .un .neg (.int n) else return .int n

/-- Encodings a comparison should see: zeros, ones, infinities, quiet and signalling NaNs,
the smallest and the largest subnormal number, the smallest normal and the largest
number. -/
def edges32 : List Nat :=
  [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000,
   0xffc00000, 0x7f800001, 0x00000001, 0x807fffff, 0x007fffff, 0x00800000, 0x7f7fffff]

def edges64 : List Nat :=
  [0x0000000000000000, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000,
   0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000,
   0x7ff0000000000001, 0x0000000000000001, 0x800fffffffffffff, 0x0010000000000000,
   0x7fefffffffffffff]

/-- Doubles for an `.f32` operand: the edges, NaNs with payloads, numbers between two
singles and at the ends of the range of a single. -/
def doubles : List Nat :=
  edges64 ++
  [0x7ff4000000000000, 0x7ff8000020000000, 0x7ff8000010000000, 0x7fffffffffffffff,
   0xfff0000000000001, 0x7ffaaaaaaaaaaaaa, 0x7ff7ffffe0000000,
   0x3ff0000010000000, 0x3ff0000030000000, 0x3ff0000010000001, 0xbff000002fffffff,
   0x47efffffe0000000, 0x47effffff0000000, 0x47f0000000000000, 0x36a0000000000000,
   0x3690000000000000, 0x3690000000000001, 0x380fffffffffffff, 0x3810000000000000]

/-- A constant an instruction of type `t` takes. -/
def genImm (t : DataType) : Gen ConstExpr := do
  if t == pred then
    return .int (← pick [0, 1, 2, 0x80000000, 0x100000000, 0x100000001, 0x8000000000000000])
  else if t == f32 then
    -- One in four is a double, which is converted: rounded, or a NaN with its payload cut.
    if ← chance 1 4 then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick doubles else rand (2 ^ 64)))
    else
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
  else if t == f64 then
    return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
  else genInt

/-! ## Instructions -/

def ins (opcode : String) (mods : List String) (operands : List Atom)
    (guard : Option Guard := none) : Stmt :=
  .instr { guard, opcode, mods, operands := operands.map .atom }

/-- An instruction with operands of any shape. -/
def op (opcode : String) (mods : List String) (operands : List Operand)
    (guard : Option Guard := none) : Stmt :=
  .instr { guard := guard, opcode := opcode, mods := mods, operands := operands }

def guardName (p : Place) : String :=
  match p.atom with
  | .ident n _ => n
  | _          => ""

def isComponent (p : Place) : Bool :=
  match p.atom with
  | .ident _ (some _) => true
  | _                 => false

/-- A guard, for one instruction in four. -/
def genAnyGuard (pool : Pool) : Gen (Option Guard) := do
  if ← chance 1 4 then
    return some { pred := guardName (← pick pool.preds), negated := ← chance 1 2 }
  else return none

/-- A guard for an instruction with destination `dst`. A component of a vector register
gets none: that form is not defined (`Sem.guardSafe`). -/
def genGuard (pool : Pool) (dst : Place) : Gen (Option Guard) := do
  if isComponent dst then return none else genAnyGuard pool

def genMov (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Mov.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let special := pool.sregs.filter fun p => t.accepts p.type
  let dst ← pick fits
  let k ← rand 10
  let src : Atom ←
    if k < 5 then (·.atom) <$> pick fits
    else if k < 8 || special.isEmpty then .imm <$> genImm t
    else (·.atom) <$> pick special
  return ins "mov" [typeName t] [dst.atom, src] (← genGuard pool dst)

/-- Integer `add` (9.7.1.1): the six scalar types, `.u16x2` and `.s16x2`, and `.sat` with
`.s32`, before the type or after it. With a scalar type the sources are registers of any
integer or bit-size type of the size of the instruction type, components of the vector
register among them (with `.u32` and `.s32`), and one time in three a constant: an edge of
a type or any integer, negated at times, of which the instruction reads the low bits; with
a packed type they are `.b32` registers, and no constant. `.sat` gets no component of a
vector register as destination, and not two constants (`docs/deviations.md`, D2 and D14).
`add.sat.u32`, `.sat` with a packed type, `.u8x4` and `.s8x4` are not generated: they need
a family-specific target, which the module does not have (`scripts/probes/add.py` runs
them). -/
def genAdd (pool : Pool) : Gen Stmt := do
  let t ← pick (Instructions.Add.types ++ [u16x2, s16x2])
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if !t.isScalar || (← chance 2 3) then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  -- `.sat` with a component as destination is not defined.
  let sat ← if t == s32 && !isComponent dst then chance 1 3 else pure false
  let mods ← if sat then (if ← chance 1 2 then pure ["sat", "s32"] else pure ["s32", "sat"])
             else pure [typeName t]
  let a ← operand
  let b ← operand
  -- `.sat` with two constants is not defined (`docs/deviations.md`, D14): the first
  -- source is then a register.
  let both := match a, b with
    | .imm _, .imm _ => true
    | _, _           => false
  let a ← if sat && both then (·.atom) <$> pick fits else pure a
  return ins "add" mods [dst.atom, a, b] (← genGuard pool dst)

/-- Integer `sub` (9.7.1.2) of a scalar type: registers, components of the vector register
and constants as sources, two constants among them, and `.sat` with `.s32`, before the type
or after it. The packed types are not generated: they need a family-specific target,
which the module does not have (`scripts/probes/sub.py` runs them). -/
def genSub (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Sub.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  -- `.sat` with a component as destination is not defined (`docs/deviations.md`, D2).
  let sat ← if t == s32 && !isComponent dst then chance 1 2 else pure false
  let mods ← if sat then (if ← chance 1 2 then pure ["sat", "s32"] else pure ["s32", "sat"])
             else pure [typeName t]
  let a ← operand
  let b ← operand
  return ins "sub" mods [dst.atom, a, b] (← genGuard pool dst)

/-- Integer `mul` (9.7.1.3): the three modes and the six types, `.wide` with the four
types of 16 and 32 bits. The sources are registers of any integer or bit-size type of the
size of the instruction type, components of the vector register among them (with `.u32`
and `.s32`), and one time in three a constant: an edge of a type or any integer, negated
at times, of which the instruction reads the low bits. The destination is such a register
of the type of the destination, twice as wide for `.wide`; one time in six both sources are
one operand. -/
def genMulInt (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.IntArith.types
  let mode ← pick (if Instructions.IntArith.wideTypes.contains t then ["hi", "lo", "wide"]
                   else ["hi", "lo"])
  let dt := if mode == "wide" then Instructions.IntArith.wideType t else t
  let fits := pool.places.filter fun p => t.accepts p.type
  let dsts := pool.places.filter fun p => dt.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick dsts
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  return ins "mul" [mode, typeName t] [dst.atom, a, b] (← genGuard pool dst)

/-- Integer `mad` (9.7.1.4): the three modes and the six types, `.wide` with the four types
of 16 and 32 bits, and `mad.hi.sat.s32`, which is chosen for one `mad.hi.s32` in two. `a`
and `b` are registers of any integer or bit-size type of the size of the instruction type,
and `c` and the destination such registers of the type of the destination, twice as wide
for `.wide`; components of the vector register among them (with the 32-bit types). A source
is one time in three a constant: an edge of a type or any integer, negated at times, of which
the instruction reads the low bits. One time in six `b` is `a`, and one time in six `c` is
the destination, as in the example of the section (`mad.lo.s32 r,p,q,r;`). `.sat` gets no
component of a vector register as destination: that form is not defined
(`docs/deviations.md`, D2). -/
def genMadInt (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.IntArith.types
  let mode ← pick (if Instructions.IntArith.wideTypes.contains t then ["hi", "lo", "wide"]
                   else ["hi", "lo"])
  let dt := if mode == "wide" then Instructions.IntArith.wideType t else t
  let fits := pool.places.filter fun p => t.accepts p.type
  let dsts := pool.places.filter fun p => dt.accepts p.type
  let operand (ps : List Place) : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick ps else .imm <$> genInt
  let sat ← if t == s32 && mode == "hi" then chance 1 2 else pure false
  let dst ← pick (if sat then dsts.filter (!isComponent ·) else dsts)
  let a ← operand fits
  let b ← if ← chance 1 6 then pure a else operand fits
  let c ← if ← chance 1 6 then pure dst.atom else operand dsts
  let mods := if sat then [mode, "sat", typeName t] else [mode, typeName t]
  return ins "mad" mods [dst.atom, a, b, c] (← genGuard pool dst)

/-- `mul24` (9.7.1.6): the two modes and the two types. The destination and the sources are
registers of any integer or bit-size type of 32 bits, components of the vector register among
them. The model defines `mul24` only where both sources are 24-bit values of the type
(`Instructions.Mul24.is24`), and a program that stops cannot be compared: so a register
source is made one just before the instruction, whatever value the register had, with
`.u32` by `and.b32 x, x, 16777215` and with `.s32` by `shl.b32 x, x, 8` and
`shr.s32 x, x, 8`, which copy the bit 23 into the bits 31..24. A source is one time in three
a constant: an edge of 24 bits (0, 1, 2^12, 2^23 - 1, 2^24 - 1 with `.u32`; 0, 1, -1,
2^23 - 1, -2^23 with `.s32`) one time in two, or any 24-bit value of the type. One time in
six both sources are one operand. -/
def genMul24 (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Mul24.types
  let mode ← pick ["hi", "lo"]
  let fits := pool.places.filter fun p => t.accepts p.type
  let signed := t == s32
  let constant : Gen Atom := do
    let edges : List Int := if signed then [0, 1, -1, 2 ^ 23 - 1, -(2 ^ 23)]
      else [0, 1, 2 ^ 12, 2 ^ 23 - 1, 2 ^ 24 - 1]
    let k : Int ← if ← chance 1 2 then pick edges
      else do
        let v := (← rand (2 ^ 24) : Nat)
        pure (if signed && v ≥ 2 ^ 23 then (v : Int) - 2 ^ 24 else v)
    return .imm (if k < 0 then .un .neg (.int k.natAbs) else .int k.toNat)
  let operand : Gen (List Stmt × Atom) := do
    if ← chance 2 3 then
      let x := (← pick fits).atom
      let fit := if signed then
          [ins "shl" ["b32"] [x, x, .imm (.int 8)], ins "shr" ["s32"] [x, x, .imm (.int 8)]]
        else [ins "and" ["b32"] [x, x, .imm (.int 16777215)]]
      return (fit, x)
    else return ([], ← constant)
  let dst ← pick fits
  let (ma, a) ← operand
  let (mb, b) ← if ← chance 1 6 then pure ([], a) else operand
  return ma ++ mb ++ [ins "mul24" [mode, typeName t] [dst.atom, a, b] (← genGuard pool dst)]

/-- `mad24` (9.7.1.7): the two modes and the two types, and `.hi.sat.s32`. `a` and `b` as for
`mul24` (`genMul24`): the model defines `mad24` only where both are 24-bit values of the type
(`Instructions.Mul24.is24`), so a register source is made one just before the instruction,
with `.u32` by `and.b32 x, x, 16777215` and with `.s32` by `shl.b32 x, x, 8` and
`shr.s32 x, x, 8`; one time in three a source is a constant, an edge of 24 bits one time in
two or any 24-bit value of the type; one time in six `b` is `a`. `c` is any register of the
size one time in two, the destination one time in six, and otherwise a constant: one of the
values that put the largest and the smallest high part of `.s32` (`2^30` and `-2^30 + 2^7`)
at the bounds of the range or one past them, or any integer constant (`genInt`). The
destination of `.sat` is no component of a vector register: the device does not limit the
sum there (`docs/deviations.md`, D2). -/
def genMad24 (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Mul24.types
  let mode ← pick ["hi", "lo"]
  let fits := pool.places.filter fun p => t.accepts p.type
  let signed := t == s32
  let sat ← if signed && mode == "hi" then chance 1 2 else pure false
  let constant : Gen Atom := do
    let edges : List Int := if signed then [0, 1, -1, 2 ^ 23 - 1, -(2 ^ 23)]
      else [0, 1, 2 ^ 12, 2 ^ 23 - 1, 2 ^ 24 - 1]
    let k : Int ← if ← chance 1 2 then pick edges
      else do
        let v := (← rand (2 ^ 24) : Nat)
        pure (if signed && v ≥ 2 ^ 23 then (v : Int) - 2 ^ 24 else v)
    return .imm (if k < 0 then .un .neg (.int k.natAbs) else .int k.toNat)
  let operand : Gen (List Stmt × Atom) := do
    if ← chance 2 3 then
      let x := (← pick fits).atom
      let fit := if signed then
          [ins "shl" ["b32"] [x, x, .imm (.int 8)], ins "shr" ["s32"] [x, x, .imm (.int 8)]]
        else [ins "and" ["b32"] [x, x, .imm (.int 16777215)]]
      return (fit, x)
    else return ([], ← constant)
  let dst ← pick (if sat then fits.filter (!isComponent ·) else fits)
  let (ma, a) ← operand
  let (mb, b) ← if ← chance 1 6 then pure ([], a) else operand
  let c ← if ← chance 1 2 then (·.atom) <$> pick fits
    else if ← chance 1 3 then pure dst.atom
    else if ← chance 1 2 then
      (fun (k : Int) => Atom.imm (if k < 0 then .un .neg (.int k.natAbs) else .int k.toNat)) <$>
        pick [2 ^ 31 - 1, -(2 ^ 31), 0x3fffffff, 0x40000000, -0x40000080, -0x40000081]
    else .imm <$> genInt
  let mods := if sat then [mode, "sat", typeName t] else [mode, typeName t]
  return ma ++ mb ++ [ins "mad24" mods [dst.atom, a, b, c] (← genGuard pool dst)]

/-- `sad` (9.7.1.8): the six types. The sources and the destination are registers of any
integer or bit-size type of the size of the instruction type, components of the vector
register among them (with the 32-bit types); a source is one time in three a constant: an edge
of a type or any integer, negated at times, of which the instruction reads the low bits. One
time in six `b` is `a`, and one time in six `c` is the destination, the running sum of the
section (`sad.u32 d,a,b,d;`). -/
def genSad (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.IntArith.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let c ← if ← chance 1 6 then pure dst.atom else operand
  return ins "sad" [typeName t] [dst.atom, a, b, c] (← genGuard pool dst)

/-- `dp4a` (9.7.1.24): the four forms, `.atype` and `.btype` each `.u32` or `.s32`. The
destination and the sources are registers of any integer or bit-size type of 32 bits, which
go with both types (5.2.1), components of the vector register among them. A source is one
time in three a constant: one time in two a pattern of bytes at the edges of `.u32` and
`.s32` bytes (0x7f, 0x80, 0xff in every lane, one byte set, a negative one), else any
integer, of which the instruction reads the low 32 bits. One time in six `b` is `a`, and one
time in six `c` is the destination. Every value of a source is defined, so nothing is made
of the register before. -/
def genDp4a (pool : Pool) : Gen Stmt := do
  let ta ← pick Instructions.DotProduct.types
  let tb ← pick Instructions.DotProduct.types
  let fits := pool.places.filter fun p => u32.accepts p.type
  let constant : Gen Atom := do
    if ← chance 1 2 then
      let k : Int ← pick [0, 1, 0x7f, 0x80, 0xff, 0x80808080, 0x7f7f7f7f, 0xffffffff,
        0x807f01ff, 0x01020304, -1, -128, -0x7f7f7f80]
      return .imm (if k < 0 then .un .neg (.int k.natAbs) else .int k.toNat)
    else return .imm (← genInt)
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else constant
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let c ← if ← chance 1 6 then pure dst.atom else operand
  return ins "dp4a" [typeName ta, typeName tb] [dst.atom, a, b, c] (← genGuard pool dst)

/-- `dp2a` (9.7.1.25): the eight forms, `.mode` `.lo` or `.hi` and `.atype` and `.btype` each
`.u32` or `.s32`. The destination and the sources are registers of any integer or bit-size
type of 32 bits, which go with both types (5.2.1), components of the vector register among
them. A source is one time in three a constant: one time in two a pattern at the edges of
`.u32` and `.s32` halves and bytes (0x7fff, 0x8000, 0xffff in each half, 0x7f, 0x80, 0xff in
every byte, one half or byte set, a negative one), else any integer, of which the instruction
reads the low 32 bits. One time in six `b` is `a`, and one time in six `c` is the destination.
Every value of a source is defined, so nothing is made of the register before. -/
def genDp2a (pool : Pool) : Gen Stmt := do
  let mode ← pick ["lo", "hi"]
  let ta ← pick Instructions.DotProduct.types
  let tb ← pick Instructions.DotProduct.types
  let fits := pool.places.filter fun p => u32.accepts p.type
  let constant : Gen Atom := do
    if ← chance 1 2 then
      let k : Int ← pick [0, 1, 0x7fff, 0x8000, 0xffff, 0x80008000, 0x7fff7fff, 0xffff0000,
        0x80808080, 0x7f7f7f7f, 0xffffffff, 0x807f01ff, 0x01020304, -1, -128, -0x7fff8000]
      return .imm (if k < 0 then .un .neg (.int k.natAbs) else .int k.toNat)
    else return .imm (← genInt)
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else constant
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let c ← if ← chance 1 6 then pure dst.atom else operand
  return ins "dp2a" [mode, typeName ta, typeName tb] [dst.atom, a, b, c] (← genGuard pool dst)

/-- `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax` (9.7.20.1.1): each of the five, `.dtype`,
`.atype` and `.btype` each `.u32` or `.s32`, `.sat` one time in two, and no secondary
operation or `.add`, `.min` or `.max`. The destination and the sources are registers of any
integer or bit-size type of 32 bits, which go with both types (5.2.1), and no component of
the vector register or constant, which `ptxas` and the section do not take. One time in six
`b` is `a`, and one time in six `c` is the destination. Where the model can stop at run time
(`Vadd.outsideOf`: `.sat` with `.dtype = .u32` and a sum or difference, or `.min` and
`.max` as the secondary operation; `docs/deviations.md`, D39), `a` and `b` are masked just
before the instruction to `0..0x3fffffff`, and with `vsub` `a` is then set to
`0x40000000..0x7fffffff`, so that `tmp` is a number from 0 to `2^31 - 1`, of either type,
whatever the registers held: a program that stops cannot be compared. Elsewhere the
registers have the values the program left in them. -/
def genVadd (pool : Pool) : Gen (List Stmt) := do
  let op ← pick ["vadd", "vsub", "vabsdiff", "vmin", "vmax"]
  let dt ← pick Instructions.Video.types
  let ta ← pick Instructions.Video.types
  let tb ← pick Instructions.Video.types
  let sat ← chance 1 2
  let sec ← pick [none, some "add", some "min", some "max"]
  let fits := pool.places.filter fun p => u32.accepts p.type && !isComponent p
  let dst ← pick fits
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  let c ← if ← chance 1 6 then pure dst else pick fits
  let risky := (sat && dt == u32 && op != "vmin" && op != "vmax") ||
    sec == some "min" || sec == some "max"
  let mask (x : Place) (k : Nat) : Stmt := ins "and" ["b32"] [x.atom, x.atom, .imm (.int k)]
  let pre : List Stmt :=
    if risky then
      [mask a 0x3fffffff, mask b 0x3fffffff] ++
        (if op == "vsub" then [ins "or" ["b32"] [a.atom, a.atom, .imm (.int 0x40000000)]] else [])
    else []
  let mods := [typeName dt, typeName ta, typeName tb] ++ (if sat then ["sat"] else []) ++ sec.toList
  let ops := [dst.atom, a.atom, b.atom] ++ (if sec.isSome then [c.atom] else [])
  return pre ++ [ins op mods ops (← genGuard pool dst)]

/-- `add.cc` (9.7.2.1): the four types. The destination and the sources are registers of
any integer or bit-size type of the width of the type, components of the vector register
among them (with the 32-bit types), and one time in three a source is a constant: an edge of
a type or any integer, negated at times, of which the instruction reads the low bits. One
time in six `b` is `a`. The carry the instruction writes is not compared at the end, so it
is put into a register of 32 bits at once, by `addc.u32 r, 0, 0` (9.7.2.2) under the same
guard. One time in three an integer `add`, `sub`, `mul` or `mad` comes between the two:
"No other instructions access the condition code", so it must leave the carry. Nothing else
comes between, no label and no branch, and the instruction between writes no predicate: the
`addc` reads the carry of this `add.cc`, or neither is executed. -/
def genAddCc (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Addc.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let guard ← genGuard pool dst
  let holders := pool.places.filter fun p => u32.accepts p.type && !isComponent p
  let cy ← pick holders
  let between : List Stmt ← if ← chance 1 3 then
      (match ← rand 4 with
       | 0 => do return [← genAdd pool]
       | 1 => do return [← genSub pool]
       | 2 => do return [← genMulInt pool]
       | _ => do return [← genMadInt pool])
    else pure []
  return [ins "add" ["cc", typeName t] [dst.atom, a, b] guard] ++ between ++
    [ins "addc" ["u32"] [cy.atom, .imm (.int 0), .imm (.int 0)] guard]

/-- `addc` (9.7.2.2): the four types, with `.cc` and without. The flag `addc` reads is set
just before it by an `add.cc.u32` (9.7.2.1) into the register `cy`, of two 32-bit sources:
one time in three all ones and a source, which carries unless the source is 0, else two
sources, each a register of 32 bits or one time in three a constant. One time in three an
integer `add`, `sub`, `mul` or `mad` comes between the two: "No other instructions access
the condition code". The destination and the sources of `addc` are those of `add.cc`
(`genAddCc`): registers of any integer or bit-size type of the width of the type,
components of the vector register among them (with the 32-bit types), one time in three a
constant, one time in six `b` is `a`. The flag after it, which `addc.cc` writes and `addc`
keeps, is not compared at the end, so it is put into `cy` at once by `addc.u32 cy, 0, 0`.
The three are under the same guard; nothing else comes between, no label and no branch,
and the instruction between writes no predicate: the `addc` reads the flag of this
`add.cc`, and the last `addc` the flag of the two before it, or none is executed. -/
def genAddc (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Addc.types
  let cc ← chance 1 2
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let guard ← genGuard pool dst
  let holders := pool.places.filter fun p => u32.accepts p.type && !isComponent p
  let cy ← pick holders
  let fits32 := pool.places.filter fun p => u32.accepts p.type
  let operand32 : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits32 else .imm <$> genInt
  let x ← if ← chance 1 3 then pure (.imm (.int 0xffffffff)) else operand32
  let y ← operand32
  let between : List Stmt ← if ← chance 1 3 then
      (match ← rand 4 with
       | 0 => do return [← genAdd pool]
       | 1 => do return [← genSub pool]
       | 2 => do return [← genMulInt pool]
       | _ => do return [← genMadInt pool])
    else pure []
  return [ins "add" ["cc", "u32"] [cy.atom, x, y] guard] ++ between ++
    [ins "addc" ((if cc then ["cc"] else []) ++ [typeName t]) [dst.atom, a, b] guard,
     ins "addc" ["u32"] [cy.atom, .imm (.int 0), .imm (.int 0)] guard]

/-- `sub.cc` (9.7.2.3): the four types, with operands as for `add.cc` (`genAddCc`). The
borrow the instruction writes is not compared at the end, so it is put into a register of 32
bits at once, by `subc.u32 r, 0, 0` (9.7.2.4: `0 - (0 + CC.CF)`, all ones for a borrow)
under the same guard: an addition does not read the flag of a subtraction on the device
(`docs/deviations.md`, D15). One time in three an integer `add`, `sub`, `mul` or `mad` comes
between the two: "No other instructions access the condition code", so it must leave the
flag. Nothing else comes between, no label and no branch, and the instruction between
writes no predicate: the `subc` reads the flag of this `sub.cc`, or neither is executed. -/
def genSubCc (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Subc.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let guard ← genGuard pool dst
  let holders := pool.places.filter fun p => u32.accepts p.type && !isComponent p
  let bo ← pick holders
  let between : List Stmt ← if ← chance 1 3 then
      (match ← rand 4 with
       | 0 => do return [← genAdd pool]
       | 1 => do return [← genSub pool]
       | 2 => do return [← genMulInt pool]
       | _ => do return [← genMadInt pool])
    else pure []
  return [ins "sub" ["cc", typeName t] [dst.atom, a, b] guard] ++ between ++
    [ins "subc" ["u32"] [bo.atom, .imm (.int 0), .imm (.int 0)] guard]

/-- `mad.cc` (9.7.2.5): `.hi` and `.lo` with the four types. The destination and the
sources are registers of any integer or bit-size type of the width of the type, components
of the vector register among them (with the 32-bit types), and one time in three a source is
a constant: an edge of a type or any integer, negated at times, of which the instruction
reads the low bits. One time in six `b` is `a`, and one time in six `c` is the destination,
as in the example of the section (`mad.lo.cc.u32 r,p,q,r;`). The carry the instruction
writes is not compared at the end, so it is put into a register of 32 bits at once, by
`addc.u32 r, 0, 0` (9.7.2.2) under the same guard, one time in three with an integer `add`,
`sub`, `mul` or `mad` between, as for `add.cc` (`genAddCc`). -/
def genMadCc (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Madc.types
  let mode ← pick ["hi", "lo"]
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let c ← if ← chance 1 6 then pure dst.atom else operand
  let guard ← genGuard pool dst
  let holders := pool.places.filter fun p => u32.accepts p.type && !isComponent p
  let cy ← pick holders
  let between : List Stmt ← if ← chance 1 3 then
      (match ← rand 4 with
       | 0 => do return [← genAdd pool]
       | 1 => do return [← genSub pool]
       | 2 => do return [← genMulInt pool]
       | _ => do return [← genMadInt pool])
    else pure []
  return [ins "mad" [mode, "cc", typeName t] [dst.atom, a, b, c] guard] ++ between ++
    [ins "addc" ["u32"] [cy.atom, .imm (.int 0), .imm (.int 0)] guard]

/-- The low bits of a constant an instruction of type `t` reads, as the core reads it. -/
def constBits (t : DataType) (e : ConstExpr) : Option Nat :=
  (e.eval.bind (·.toBits? t)).map (·.toNat)

/-- Integer `div` (9.7.1.9): the six types. The sources are registers of any integer or
bit-size type of the size of the instruction type, components of the vector register among
them (with `.u32` and `.s32`), and one time in three a constant: an edge of a type or any
integer, negated at times, of which the instruction reads the low bits; one time in six
both sources are one operand. The destination is such a register.

A divisor of zero, which the model leaves to the oracle, is made to happen often (the
harness answers as the device does, `divAnswer`): one time in ten the divisor is the
constant 0, and one time in ten a register that `and.bN b, b, 0` has just set to zero.

With a signed type, where the quotient rounded toward zero and the quotient rounded toward
negative infinity differ, the model asks the oracle which (the harness answers with the
first, as the device does, `divAnswer`). Random sources of opposite signs make it happen,
and one time in ten a branch for it is entered, with two arms of equal chance, as in
`genRemInt`. In the first, a register that `or.bN a, a, -(2^(n-1) - 1)` has just made
negative and odd is divided by the constant 2: the two quotients always differ. In the
second, the constant 5 is divided by a register made negative and odd so: the two
quotients differ unless the register is -1 or -5, where the division is exact.

The smallest signed number divided by -1 has no defined behaviour, and a program with it
cannot be compared; the generator never makes it, also with registers whose values it does
not know. With a signed type:
* a divisor in a register is first masked, `and.bN b, b, -3`: its bit 1 is then clear, so
  it is not -1 (it can still be 0 and negative); a divisor in the register of the dividend
  is masked too, and then the dividend is not the smallest number and -1 at once;
* a constant divisor whose low bits are all ones (-1) stays only where the dividend is a
  constant that is not the smallest number; elsewhere it is replaced by 7;
* one time in ten the divisor is the constant -1 on purpose, with a constant dividend
  that is not the smallest number one time in two, else with a register dividend that
  `or.bN a, a, 1` has just made odd (the smallest number is even);
* a register made negative and odd by `or.bN a, a, -(2^(n-1) - 1)` is not the smallest
  number either (it is odd), and is a dividend only with the divisor 2 and a divisor only
  with the dividend 5. -/
def genDivInt (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.IntArith.types
  let w := t.width
  let bits := "b" ++ toString w
  let signed := t.elem.isSignedInt
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let guard ← genGuard pool dst
  let mk (a b : Atom) : Stmt := ins "div" [typeName t] [dst.atom, a, b] guard
  let minus1 : Atom := .imm (.un .neg (.int 1))
  -- Sets the bits of the smallest signed number but one, 1 and the sign: negative and odd.
  let negOdd (x : Place) : Stmt :=
    ins "or" [bits] [x.atom, x.atom, .imm (.un .neg (.int (2 ^ (w - 1) - 1)))]
  -- A constant dividend that is not the smallest signed number.
  let notMin (e : ConstExpr) : ConstExpr :=
    if constBits t e == some (2 ^ (w - 1)) then .int 5 else e
  let k ← rand 10
  if k == 0 then
    return [mk (← operand) (.imm (.int 0))]
  else if k == 1 then
    let b ← pick fits
    return [ins "and" [bits] [b.atom, b.atom, .imm (.int 0)], mk (← operand) b.atom]
  else if k == 2 && signed then
    if ← chance 1 2 then
      return [mk (.imm (notMin (← genInt))) minus1]
    else
      let a ← pick fits
      return [ins "or" [bits] [a.atom, a.atom, .imm (.int 1)], mk a.atom minus1]
  else if k == 3 && signed then
    if ← chance 1 2 then
      let a ← pick fits
      return [negOdd a, mk a.atom (.imm (.int 2))]
    else
      let b ← pick fits
      return [negOdd b, mk (.imm (.int 5)) b.atom]
  else
    let a ← operand
    let b ← if ← chance 1 6 then pure a else operand
    if !signed then return [mk a b]
    match b with
    | .imm e =>
      let known := match a with
        | .imm e' => constBits t e' != some (2 ^ (w - 1))
        | _       => false
      if constBits t e == some (2 ^ w - 1) && !known then return [mk a (.imm (.int 7))]
      else return [mk a b]
    | _ => return [ins "and" [bits] [b, b, .imm (.un .neg (.int 3))], mk a b]

/-- Integer `rem` (9.7.1.10), as `genDivInt` makes `div`: the six types. The sources are
registers of any integer or bit-size type of the size of the instruction type, components
of the vector register among them (with `.u32` and `.s32`), and one time in three a
constant: an edge of a type or any integer, negated at times, of which the instruction
reads the low bits; one time in six both sources are one operand. The destination is such
a register.

A divisor of zero, which the model leaves to the oracle, is made to happen often (the
harness answers as the device does, `remAnswer`): one time in ten the divisor is the
constant 0, and one time in ten a register that `and.bN b, b, 0` has just set to zero.

With a signed type, where the remainder of the quotient rounded toward zero and that of the
quotient rounded toward negative infinity differ, the model asks the oracle which (the
harness answers with the first, as the device does, `remAnswer`). Random sources of opposite
signs make it happen, and one time in ten a branch for it is entered, with two arms of
equal chance. In the first, a register that `or.bN a, a, -(2^(n-1) - 1)` has just made
negative and odd is taken by the constant 2: the two remainders always differ (-1 and 1).
In the second, the constant 5 is taken by a register made negative and odd so: the two
remainders differ unless the register is -1 or -5, where both are 0.

The smallest signed number by -1 has no defined behaviour, and a program with it cannot be
compared; the generator never makes it, also with registers whose values it does not know,
as `genDivInt` does not. With a signed type:
* a divisor in a register is first masked, `and.bN b, b, -3`: its bit 1 is then clear, so
  it is not -1 (it can still be 0 and negative); a divisor in the register of the dividend
  is masked too, and then the dividend is not the smallest number and -1 at once;
* a constant divisor whose low bits are all ones (-1) stays only where the dividend is a
  constant that is not the smallest number; elsewhere it is replaced by 7;
* one time in ten the divisor is the constant -1 on purpose, with a constant dividend
  that is not the smallest number one time in two, else with a register dividend that
  `or.bN a, a, 1` has just made odd (the smallest number is even);
* a register made negative and odd by `or.bN a, a, -(2^(n-1) - 1)` is not the smallest
  number either (it is odd), and is a dividend only with the divisor 2 and a divisor only
  with the dividend 5. -/
def genRemInt (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.IntArith.types
  let w := t.width
  let bits := "b" ++ toString w
  let signed := t.elem.isSignedInt
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let dst ← pick fits
  let guard ← genGuard pool dst
  let mk (a b : Atom) : Stmt := ins "rem" [typeName t] [dst.atom, a, b] guard
  let minus1 : Atom := .imm (.un .neg (.int 1))
  -- Sets the bits of the smallest signed number but one, 1 and the sign: negative and odd.
  let negOdd (x : Place) : Stmt :=
    ins "or" [bits] [x.atom, x.atom, .imm (.un .neg (.int (2 ^ (w - 1) - 1)))]
  -- A constant dividend that is not the smallest signed number.
  let notMin (e : ConstExpr) : ConstExpr :=
    if constBits t e == some (2 ^ (w - 1)) then .int 5 else e
  let k ← rand 10
  if k == 0 then
    return [mk (← operand) (.imm (.int 0))]
  else if k == 1 then
    let b ← pick fits
    return [ins "and" [bits] [b.atom, b.atom, .imm (.int 0)], mk (← operand) b.atom]
  else if k == 2 && signed then
    if ← chance 1 2 then
      return [mk (.imm (notMin (← genInt))) minus1]
    else
      let a ← pick fits
      return [ins "or" [bits] [a.atom, a.atom, .imm (.int 1)], mk a.atom minus1]
  else if k == 3 && signed then
    if ← chance 1 2 then
      let a ← pick fits
      return [negOdd a, mk a.atom (.imm (.int 2))]
    else
      let b ← pick fits
      return [negOdd b, mk (.imm (.int 5)) b.atom]
  else
    let a ← operand
    let b ← if ← chance 1 6 then pure a else operand
    if !signed then return [mk a b]
    match b with
    | .imm e =>
      let known := match a with
        | .imm e' => constBits t e' != some (2 ^ (w - 1))
        | _       => false
      if constBits t e == some (2 ^ w - 1) && !known then return [mk a (.imm (.int 7))]
      else return [mk a b]
    | _ => return [ins "and" [bits] [b, b, .imm (.un .neg (.int 3))], mk a b]
/-- Integer `abs` (9.7.1.11): the three types. The source is a register of any integer or
bit-size type of the size of the instruction type, a component of the vector register
among them (with `.s32`), and one time in three a constant: one time in four of those the
smallest number of the type, whose absolute value is no number of the type, and otherwise
an edge of a type or any integer, negated at times, of which the instruction reads the low
bits. The destination is such a register; one time in six it is the source. -/
def genAbsInt (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.AbsInt.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let dst ← pick fits
  let a ← if ← chance 1 6 then pure dst.atom
    else if ← chance 1 3 then
      if ← chance 1 4 then pure (.imm (.un .neg (.int (2 ^ (t.width - 1)))))
      else .imm <$> genInt
    else (·.atom) <$> pick fits
  return ins "abs" [typeName t] [dst.atom, a] (← genGuard pool dst)

/-- Integer `neg` (9.7.1.12): `.s16`, `.s32` and `.s64`. The source is a register of any
integer or bit-size type of the size of the instruction type, components of the vector
register among them (with `.s32`), and one time in three a constant: an edge of a type or
any integer, negated at times, of which the instruction reads the low bits; one time in
eight it is the destination. The destination is such a register. `.s8x4` is not
generated: it needs a family-specific target, which the module does not have
(`scripts/probes/neg.py` runs it). -/
def genNeg (pool : Pool) : Gen Stmt := do
  let t ← pick [s16, s32, s64]
  let fits := pool.places.filter fun p => t.accepts p.type
  let dst ← pick fits
  let a ← if ← chance 1 8 then pure dst.atom
          else if ← chance 1 3 then .imm <$> genInt else (·.atom) <$> pick fits
  return ins "neg" [typeName t] [dst.atom, a] (← genGuard pool dst)

/-- Integer `min` (9.7.1.13): the six scalar types, `.u16x2` and `.s16x2`, and `.relu` with
`.s32` and `.s16x2`, before the type or after it. With a scalar type the sources are
registers of any integer or bit-size type of the size of the instruction type, components
of the vector register among them (with `.u32` and `.s32`), and one time in three a
constant: an edge of a type or any integer, negated at times, of which the instruction
reads the low bits; with a packed type they are `.b32` registers, and no constant. The
destination is such a register; one time in six both sources are one operand. `.u8x4` and
`.s8x4` are not generated: they need a family-specific target, which the module does not
have (`scripts/probes/min.py` runs them). -/
def genMinInt (pool : Pool) : Gen Stmt := do
  let t ← pick [u16, u32, u64, s16, s32, s64, u16x2, s16x2]
  let relu ← if Instructions.MinMax.types2.contains t then chance 1 2 else pure false
  let mods ← if relu then (if ← chance 1 2 then pure ["relu", typeName t]
                           else pure [typeName t, "relu"])
             else pure [typeName t]
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if t.isScalar && (← chance 1 3) then .imm <$> genInt else (·.atom) <$> pick fits
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  return ins "min" mods [dst.atom, a, b] (← genGuard pool dst)

/-- Integer `max` (9.7.1.14): the six scalar types, `.u16x2` and `.s16x2`, and `.relu` with
`.s32` and `.s16x2`, before the type only (the syntax and the example of the section; for
`max` `.relu` after the type is not PTX for the decoder). The operands as for `min`: with a
scalar type registers of any integer or bit-size type of the size, components of the
vector register among them (with `.u32` and `.s32`), and one time in three a constant as a
source; with a packed type `.b32` registers and no constant. One time in six both sources
are one operand. `.u8x4` and `.s8x4` are not generated: they need a family-specific
target, which the module does not have (`scripts/probes/max.py` runs them). -/
def genMaxInt (pool : Pool) : Gen Stmt := do
  let t ← pick [u16, u32, u64, s16, s32, s64, u16x2, s16x2]
  let relu ← if Instructions.MinMax.types2.contains t then chance 1 2 else pure false
  let mods := if relu then ["relu", typeName t] else [typeName t]
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if t.isScalar && (← chance 1 3) then .imm <$> genInt else (·.atom) <$> pick fits
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  return ins "max" mods [dst.atom, a, b] (← genGuard pool dst)

/-- `popc` (9.7.1.15): the two types. `a` is a register of any type of the size of the
instruction type (`.b32`, `.u32`, `.s32`, `.f32`; `.b64`, `.u64`, `.s64`, `.f64`), with
`.b32` a component of the vector register among them, or one time in three a constant: an
integer, of which the instruction reads the low bits, or one time in five the bits of a
floating-point constant of the size. The destination is a register of an integer or
bit-size type of 32 bits (`.u32`, `.s32`, `.b32`) or a component of the vector register,
with either type: "destination d has type .u32". With `.b32` one time in six `a` is the
destination. -/
def genPopc (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Popc.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let dsts := pool.places.filter fun p => Instructions.Popc.dstType.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genInt
  let dst ← pick dsts
  let a ← if t == b32 && (← chance 1 6) then pure dst.atom
          else if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  return ins "popc" [typeName t] [dst.atom, a] (← genGuard pool dst)

/-- `clz` (9.7.1.16): the two types. The source is a register of any type of the size of
the instruction type (`.u32`, `.s32`, `.b32`, `.f32`; `.u64`, `.s64`, `.b64`, `.f64`),
components of the vector register among them (with `.b32`), and one time in three a
constant: an edge of a type or any integer, negated at times, of which the instruction reads
the low bits, or one time in five the bits of a floating-point constant of the size. The
destination is a register of a type `.u32` takes (`.u32`, `.s32`, `.b32`), components of
the vector register among them, with both types; with `.b32` one time in eight it is the
source. A register of the pool seldom has leading zeros, so one time in three a second
`clz.b32` follows whose source is the destination of the first, which is then a count from
0 to 64 unless a guard kept the first from writing it: its count is 25 to 32. -/
def genClz (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Clz.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let dsts := pool.places.filter fun p => u32.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genInt
  let dst ← pick dsts
  let a ← if t == b32 && (← chance 1 8) then pure dst.atom
          else if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let first := ins "clz" [typeName t] [dst.atom, a] (← genGuard pool dst)
  if ← chance 1 3 then
    let dst2 ← pick dsts
    return [first, ins "clz" ["b32"] [dst2.atom, dst.atom] (← genGuard pool dst2)]
  else return [first]

/-- `bfind` (9.7.1.17): the eight forms, the four types with `.shiftamt` and without. The
source is a register of an integer or bit-size type of the size of the instruction type
(`.u32`, `.s32`, `.b32`; `.u64`, `.s64`, `.b64`), components of the vector register among
them (with the 32-bit types), and one time in three an integer constant: an edge of a type
or any integer, negated at times, of which the instruction reads the low bits. The
destination is a register of a type `.u32` takes (`.u32`, `.s32`, `.b32`), components of the
vector register among them, with each type; with a 32-bit type one time in eight it is the
source. One time in three a second `bfind` of a 32-bit type follows whose source is the
destination of the first, a position, a shift or `0xffffffff` unless a guard kept the first
from writing it: so a small number, and `-1`, which a signed type finds no bit in, are
sources too. -/
def genBfind (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Bfind.types
  let mods (t : DataType) : Gen (List String) := do
    if ← chance 1 2 then return ["shiftamt", typeName t] else return [typeName t]
  let fits := pool.places.filter fun p => t.accepts p.type
  let dsts := pool.places.filter fun p => Instructions.Bfind.dstType.accepts p.type
  let dst ← pick dsts
  let a ← if t.width == 32 && (← chance 1 8) then pure dst.atom
          else if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let first := ins "bfind" (← mods t) [dst.atom, a] (← genGuard pool dst)
  if ← chance 1 3 then
    let dst2 ← pick dsts
    let t2 ← pick [u32, s32]
    return [first, ins "bfind" (← mods t2) [dst2.atom, dst.atom] (← genGuard pool dst2)]
  else return [first]

/-- `brev` (9.7.1.19): the two types. The destination and `a` are registers of any type of
the size of the instruction type (`.b32`, `.u32`, `.s32`, `.f32`; `.b64`, `.u64`, `.s64`,
`.f64`), with `.b32` the components of the vector register among them; `a` is one time in
three a constant: an integer, of which the instruction reads the low bits, or one time in
five the bits of a floating-point constant of the size. With `.b32` one time in six `a` is
the destination. One time in three a second `brev` of the type follows whose source is the
destination of the first, which then gets its operand back unless a guard kept one of the
two from writing. -/
def genBrev (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Brev.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genInt
  let dst ← pick fits
  let a ← if t == b32 && (← chance 1 6) then pure dst.atom
          else if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let first := ins "brev" [typeName t] [dst.atom, a] (← genGuard pool dst)
  if ← chance 1 3 then
    let dst2 ← pick fits
    return [first, ins "brev" [typeName t] [dst2.atom, dst.atom] (← genGuard pool dst2)]
  else return [first]

/-- `fns` (9.7.1.18). Each operand is what the core's check for the type the section gives it
takes. The destination ("type .b32") is a register of any type of 32 bits (`.u32`, `.s32`,
`.b32`, `.f32`) or a component of the `.v4 .b32` register. `mask` ("a 32-bit type") is such
a register or component, or one time in three a constant of `.b32`: an integer, negated at
times, of which the instruction reads the low bits, or one time in five the bits of a
single-precision literal. `base` (read as `.b32`) is such a register or component, masked
just before the instruction (`and.b32 b, b, 31`) so that it is in 0..31, or one time in
three a constant in 0..31: a `base` above 31 has no defined behaviour, and a program in
which it happens cannot be compared. `offset` (".s32") is a register of `.s32`, `.u32` or
`.b32` or a component, brought to -32..31 one time in two (`and.b32 o, o, 63` and
`add.s32 o, o, -32`) and else kept from -2147483648 (`max.s32 o, o, -2147483647`), where
the model has no meaning for the instruction (`docs/deviations.md`, D35); or one time in
three an integer constant from -40 to 40 or an edge (±32, ±33, ±64, 2147483647,
-2147483647). One time in eight the destination is `mask` or `base`, where that is a
register. The instructions that bring `offset` to its range come before the mask of `base`,
which may be the same register. -/
def genFns (pool : Pool) : Gen (List Stmt) := do
  let masks := pool.places.filter fun p => b32.accepts p.type
  let bases := pool.places.filter fun p => b32.accepts p.type
  let offsets := pool.places.filter fun p => s32.accepts p.type
  let dsts := pool.places.filter fun p => b32.accepts p.type
  let (mm, mask, mplace) ← do
    if ← chance 1 3 then
      if ← chance 1 5 then
        let v ← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)
        pure ([], Atom.imm (.f32Bits (BitVec.ofNat 32 v)), none)
      else pure ([], Atom.imm (← genInt), none)
    else
      let x ← pick masks
      pure ([], x.atom, some x)
  let (mb, base, bplace) ← do
    if ← chance 1 3 then
      pure ([], Atom.imm (.int (← rand 32)), none)
    else
      let x ← pick bases
      pure ([ins "and" ["b32"] [x.atom, x.atom, .imm (.int 31)]], x.atom, some x)
  let (mo, offset) ← do
    if offsets.isEmpty || (← chance 1 3) then
      let k : Int ← if ← chance 1 2 then
          pure ((← rand 81 : Nat) - 40 : Int)
        else pick [32, -32, 33, -33, 64, -64, 2147483647, -2147483647]
      let e : ConstExpr := if k < 0 then .un .neg (.int k.natAbs) else .int k.natAbs
      pure ([], Atom.imm e)
    else
      let x ← pick offsets
      if ← chance 1 2 then
        pure ([ins "and" ["b32"] [x.atom, x.atom, .imm (.int 63)],
               ins "add" ["s32"] [x.atom, x.atom, .imm (.un .neg (.int 32))]], x.atom)
      else
        pure ([ins "max" ["s32"] [x.atom, x.atom, .imm (.un .neg (.int 2147483647))]], x.atom)
  let same := [mplace, bplace].filterMap id
  let dst ← if !same.isEmpty && (← chance 1 8) then pick same else pick dsts
  -- `offset` is brought to its range first: where it is the register of `base`, the mask
  -- of `base` must come last.
  return mm ++ mo ++ mb ++ [ins "fns" ["b32"] [dst.atom, mask, base, offset] (← genGuard pool dst)]

/-- `bfe` (9.7.1.20): the four types. The destination and `a` are registers of any integer or
bit-size type of the size of the instruction type, components of the vector register among
them (with the 32-bit types); `a` is a constant one time in three: an edge of a type or any
integer, negated at times, of which the instruction reads the low bits. `b` and `c` are one
time in two a register of a type compatible with `.u32` (`.u32`, `.s32`, `.b32`, a
component of the vector register); with the 32-bit types it is masked one time in two just
before the instruction (`and.b32 b, b, 63`), so that starts and lengths within the type are
run and not only those of the low 8 bits of a random register; with the 64-bit types it is
always masked just before, by 63 one time in two and else by 255 (`and.b32 b, b, 255`),
whatever value the register had: a `b` or `c` above 255 of `.u64` and `.s64` has no meaning
in the model (`docs/deviations.md`, D18), and a program that stops so cannot be compared.
Else `b` or `c` is a constant in 0..255: an edge (0, 1, the width less one, the width, the
width and one, twice the width, 31, 32, 33, 63, 64, 65, 100, 128, 255) one time in two, or
any number of 0..255. With the 32-bit types `b` is no component of the vector register
other than the first (D20), and a constant outside 0..255 is not PTX. -/
def genBfe (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Bfe.types
  let w := t.width
  let fits := pool.places.filter fun p => t.accepts p.type
  let fields := pool.places.filter fun p => Instructions.Bfe.fieldType.accepts p.type
  -- With the 32-bit types `b` in a component other than the first is read as 0 (D20).
  let starts := if w == 64 then fields else fields.filter fun p =>
    match p.atom with
    | .ident _ (some i) => i.val == 0
    | _ => true
  let dst ← pick fits
  let a ← if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let field (regs : List Place) : Gen (List Stmt × Atom) := do
    if ← chance 1 2 then
      let x ← pick regs
      let k : Option Nat ← if ← chance 1 2 then pure (some 63)
        else if w == 64 then pure (some 255) else pure none
      let mask := match k with
        | some k => [ins "and" ["b32"] [x.atom, x.atom, .imm (.int k)]]
        | none   => []
      return (mask, x.atom)
    else
      let edge := [0, 1, w - 1, w, w + 1, 2 * w, 31, 32, 33, 63, 64, 65, 100, 128, 255]
      let k ← if ← chance 1 2 then pick edge else rand 256
      return ([], .imm (.int k))
  let (mb, b) ← field starts
  let (mc, c) ← field fields
  return mb ++ mc ++ [ins "bfe" [typeName t] [dst.atom, a, b, c] (← genGuard pool dst)]

/-- `bfi` (9.7.1.21): the two types. The destination, `a` and `b` are registers of any type of
the size of the instruction type, components of the vector register among them (with
`.b32`); `a` and `b` are each a constant one time in three: an integer, negated at times, of
which the instruction reads the low bits, and one time in five the bits of a floating-point
constant of the size. `c` and `d` are one time in two a register of a type compatible with
`.u32` (`.u32`, `.s32`, `.b32`, a component of the vector register); with `.b32` it is
masked one time in two just before the instruction (`and.b32 c, c, 63`), so that starts and
lengths within the type are run and not only those of the low 8 bits of a random register;
with `.b64` it is always masked just before, by 63 one time in two and else by 255, whatever
value the register had: a `c` or `d` above 255 of `.b64` has no meaning in the model
(`docs/deviations.md`, D25), and a program that stops so cannot be compared. Else `c` or
`d` is a constant in 0..255: an edge (0, 1, the width less one, the width, the width and
one, twice the width, 31, 32, 33, 63, 64, 65, 100, 128, 255) one time in two, or any number
of 0..255. With `.b32` `c` is no component of the vector register other than the first
(D26), and a constant outside 0..255 is not PTX. -/
def genBfi (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Bfi.types
  let w := t.width
  let fits := pool.places.filter fun p => t.accepts p.type
  let fields := pool.places.filter fun p => Instructions.Bfi.fieldType.accepts p.type
  -- With `.b32` a `c` in a component other than the first gives `b` (D26).
  let starts := if w == 64 then fields else fields.filter fun p =>
    match p.atom with
    | .ident _ (some i) => i.val == 0
    | _ => true
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genInt
  let src : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let dst ← pick fits
  let a ← src
  let b ← src
  let field (regs : List Place) : Gen (List Stmt × Atom) := do
    if ← chance 1 2 then
      let x ← pick regs
      let k : Option Nat ← if ← chance 1 2 then pure (some 63)
        else if w == 64 then pure (some 255) else pure none
      let mask := match k with
        | some k => [ins "and" ["b32"] [x.atom, x.atom, .imm (.int k)]]
        | none   => []
      return (mask, x.atom)
    else
      let edge := [0, 1, w - 1, w, w + 1, 2 * w, 31, 32, 33, 63, 64, 65, 100, 128, 255]
      let k ← if ← chance 1 2 then pick edge else rand 256
      return ([], .imm (.int k))
  let (mc, c) ← field starts
  let (md, d) ← field fields
  return mc ++ md ++ [ins "bfi" [typeName t] [dst.atom, a, b, c, d] (← genGuard pool dst)]

/-- `bmsk` (9.7.1.23): the two modes. The destination and the sources are registers of a
type compatible with `.u32` (`.u32`, `.s32`, `.b32`, a component of the vector register),
which are the registers `ptxas` takes; `a` and `b` are each a constant one time in three:
one time in two an edge of the mask (0, 1, 15, 31, 32, 33, 63, 64), else an integer, negated
at times, of which the instruction reads the low 32 bits. A register source is masked one
time in two just before the instruction (`and.b32 x, x, 63`), so that positions and widths
around 32 are run and not only those of random registers, nearly all of which are 32 or
more. -/
def genBmsk (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => Instructions.Bmsk.opType.accepts p.type
  let src : Gen (List Stmt × Atom) := do
    if ← chance 2 3 then
      let x ← pick fits
      if ← chance 1 2 then
        return ([ins "and" ["b32"] [x.atom, x.atom, .imm (.int 63)]], x.atom)
      else return ([], x.atom)
    else if ← chance 1 2 then
      return ([], .imm (.int (← pick [0, 1, 15, 31, 32, 33, 63, 64])))
    else return ([], .imm (← genInt))
  let dst ← pick fits
  let (ma, a) ← src
  let (mb, b) ← src
  let mode ← pick ["clamp", "wrap"]
  return ma ++ mb ++ [ins "bmsk" [mode, "b32"] [dst.atom, a, b] (← genGuard pool dst)]

/-- `and` (9.7.9.1): the four types. The destination and the sources are registers of any
type of the size of the instruction type, components of the vector register among them
(with `.b32`), and for `.pred` the predicate registers; a source is a constant one time in
three, so both are at times: an integer, for `.pred` one that is read as true or false,
and one time in five the bits of a floating-point constant of the size (`.b32`, `.b64`). -/
def genAnd (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.And.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let dst ← pick fits
  let a ← operand
  let b ← operand
  return ins "and" [typeName t] [dst.atom, a, b] (← genGuard pool dst)

/-- `or` (9.7.9.2): the four types. As for `and`: the destination and the sources are
registers of any type of the size of the instruction type, components of the vector
register among them (with `.b32`), and for `.pred` the predicate registers; a source is a
constant one time in three, so both are at times: an integer, for `.pred` one that is read
as true or false, and one time in five the bits of a floating-point constant of the size
(`.b32`, `.b64`). One time in eight the destination is the first source, as in the example
of the section (`or.b32 mask,mask,0x00010001;`). -/
def genOr (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Or.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let dst ← pick fits
  let a ← if ← chance 1 8 then pure dst.atom else operand
  let b ← operand
  return ins "or" [typeName t] [dst.atom, a, b] (← genGuard pool dst)

/-- `xor` (9.7.9.3): the four types. The destination and the sources are the registers of
the pool whose type has the size of the instruction type (`.b16`, `.u16`, `.s16`; `.b32`,
`.u32`, `.s32`, `.f32`; `.b64`, `.u64`, `.s64`, `.f64`; a pool has no `.f16` and no
`.f16x2` register, which `scripts/probes/xor.py` runs), components of the vector register
among them (with `.b32`), and for `.pred` the predicate registers; a source is a constant
one time in three, so both are at times: an integer, for `.pred` one that is read as true
or false, and one time in five the bits of a floating-point constant of the size (`.b32`,
`.b64`). One time in eight the second source is the first, so that a register with itself
is there. -/
def genXor (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Xor.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let dst ← pick fits
  let a ← operand
  let b ← if ← chance 1 8 then pure a else operand
  return ins "xor" [typeName t] [dst.atom, a, b] (← genGuard pool dst)

/-- `not` (9.7.9.4): the four types. The destination and the source are registers of any
type of the size of the instruction type, components of the vector register among them
(with `.b32`), and for `.pred` the predicate registers; the source is a constant one time
in three: an integer, for `.pred` one that is read as true or false, and one time in five
the bits of a floating-point constant of the size (`.b32`, `.b64`). -/
def genNot (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Not.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let dst ← pick fits
  let a ← if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  return ins "not" [typeName t] [dst.atom, a] (← genGuard pool dst)

/-- `cnot` (9.7.9.5): the three types. The destination and the source are the registers of
the pool whose type has the size of the instruction type (a pool has no `.f16` and no
`.f16x2` register, which `scripts/probes/cnot.py` runs), components of the vector register
among them (with `.b32`); the source is a constant one time in three: zero, a constant whose bits
within the type are zero and whose bits above it are not (`.b16`, `.b32`), an integer, or
one time in five the bits of a floating-point constant of the size (`.b32`, `.b64`), whose
edges have a zero and a negative zero. A register of the pool is seldom zero, so one time
in three a second `cnot` follows whose source is the destination of the first, which is
then 0 or 1 unless a guard kept the first from writing it. -/
def genCnot (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Cnot.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    let k ← rand 10
    if k < 2 then return .int 0
    else if k < 3 && t != b64 then return .int ((1 + (← rand 255)) * 2 ^ t.width)
    else if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let dst ← pick fits
  let a ← if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let first := ins "cnot" [typeName t] [dst.atom, a] (← genGuard pool dst)
  if ← chance 1 3 then
    let dst2 ← pick fits
    return [first, ins "cnot" [typeName t] [dst2.atom, dst.atom] (← genGuard pool dst2)]
  else return [first]
/-- `lop3` (9.7.9.6): `immLut` any of the 256 tables. The destination and the three
sources are the registers of the pool of 32 bits (`.b32`, `.u32`, `.s32`, `.f32`) and the
components of the vector register; a source is a constant one time in four (an integer, or
one time in five the bits of a single). One time in three the form is `.BoolOp`, `.and` or
`.or`, before the type as the syntax has it, with the pair `d|p`: `d` a register, or one time in four
the bit bucket, and `p` a predicate register; `q` a predicate register, or one time in four a
constant read as a predicate. A guard one time in four, but not with a component as
destination. -/
def genLop3 (pool : Pool) : Gen Stmt := do
  let fits := pool.places.filter fun p => b32.accepts p.type
  let const : Gen ConstExpr := do
    if ← chance 1 5 then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else genInt
  let operand : Gen Atom := do
    if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> const
  let lut : Atom := .imm (.int (← rand 256))
  let a ← operand
  let b ← operand
  let c ← operand
  if ← chance 1 3 then
    let bop ← pick ["and", "or"]
    let p ← pick pool.preds
    let d : Atom ← if ← chance 1 4 then pure .bucket
      else (·.atom) <$> pick (fits.filter (!isComponent ·))
    let q : Atom ← if ← chance 3 4 then (·.atom) <$> pick pool.preds else .imm <$> genImm pred
    return op "lop3" [bop, "b32"] [.alt d p.atom, .atom a, .atom b, .atom c, .atom lut, .atom q]
      (← genAnyGuard pool)
  else
    let dst ← pick fits
    return ins "lop3" ["b32"] [dst.atom, a, b, c, lut] (← genGuard pool dst)

/-- `prmt` (9.7.10.7): the generic form one time in two, else one of the six modes. The
destination and the three sources are the registers of the pool of 32 bits (`.b32`, `.u32`,
`.s32`, `.f32`) and the components of the vector register; `a` and `b` are a constant one
time in four (an integer, or one time in five the bits of a single), `c` one time in three:
any value of `c[15:0]` one time in two, else an integer of `genInt`, with bits above
`c[15:0]` and negated at times. A register `c` holds what the program put there, so its
bits above `c[15:0]` and `c[1:0]` are set and not. A guard one time in four, but not with a
component as destination. -/
def genPrmt (pool : Pool) : Gen Stmt := do
  let fits := pool.places.filter fun p => b32.accepts p.type
  let const : Gen ConstExpr := do
    if ← chance 1 5 then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else genInt
  let src : Gen Atom := do
    if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> const
  let mods ← if ← chance 1 2 then pure ["b32"]
    else do pure ["b32", ← pick (Instructions.Prmt.modeNames.map (·.1))]
  let dst ← pick fits
  let a ← src
  let b ← src
  let c : Atom ← if ← chance 2 3 then (·.atom) <$> pick fits
    else if ← chance 1 2 then pure (.imm (.int (← rand (2 ^ 16))))
    else .imm <$> genInt
  return ins "prmt" mods [dst.atom, a, b, c] (← genGuard pool dst)

/-- Shift amounts for `shf` at the edges: 0, the ends of the range of each mode (31, 32),
just past them, and amounts whose low five bits are small but which are large, which
`.clamp` takes as 32 and `.wrap` modulo 32. -/
def shfAmounts : List Nat :=
  [0, 1, 2, 15, 16, 31, 32, 33, 48, 63, 64, 65, 0x7fffffff, 0x80000000, 0x80000020,
   0xffffffe0, 0xffffffff, 0x100000000, 0x100000021]

/-- `shf` (9.7.9.7): the four forms, `.l` and `.r` with `.clamp` and `.wrap`. The
destination, `a` and `b` are the registers of the pool of 32 bits (`.b32`, `.u32`, `.s32`,
`.f32`; a pool has no `.f16x2` register, which `scripts/probes/shf.py` runs), components of
the vector register among them; `a` and `b` are a constant one time in three: an integer,
or one time in five the bits of a single. One time in six `b` is `a`, a rotate. The shift
amount `c` is one time in two a register of `.b32`, `.u32` or `.s32`, components among
them, and otherwise a constant: one time in two an edge of `shfAmounts`, else any
integer. -/
def genShf (pool : Pool) : Gen Stmt := do
  let fits := pool.places.filter fun p => b32.accepts p.type
  let amounts := pool.places.filter fun p => u32.accepts p.type
  let source : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits
    else if ← chance 1 5 then
      return .imm (.f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32))))
    else .imm <$> genInt
  let dst ← pick fits
  let a ← source
  let b ← if ← chance 1 6 then pure a else source
  let c : Atom ←
    if ← chance 1 2 then (·.atom) <$> pick amounts
    else if ← chance 1 2 then (.imm ∘ .int) <$> pick shfAmounts
    else .imm <$> genInt
  let dir ← pick ["l", "r"]
  let mode ← pick ["clamp", "wrap"]
  return ins "shf" [dir, mode, "b32"] [dst.atom, a, b, c] (← genGuard pool dst)

/-- `shl` (9.7.9.8): the three types. The destination and the value are registers of any
type of the size of the instruction type, components of the vector register among them
(with `.b32`); the value is a constant one time in three: an integer, and one time in five
the bits of a floating-point constant of the size (`.b32`, `.b64`). The amount is, one time
in two, a register of a type compatible with `.u32` (`.u32`, `.s32`, `.b32`, a component of
the vector register), which is masked one time in two before the shift
(`and.b32 b, b, 127`), so that amounts below the width and around it are run and not only
the clamped ones of a random register; else a constant: an edge of the amount for the
width N (0, 1, N - 1, N, N + 1, 2N, 31, 32, 33, 63, 64, 65, and of 32 bits) one time in two,
or any integer. With `.b16` a constant amount is below 2^16: the larger ones are not
defined (`docs/deviations.md`, D16). With `.b64` the amount is no `.b32` register, which is
not defined either (D17). -/
def genShl (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Shl.types
  let w := t.width
  let fits := pool.places.filter fun p => t.accepts p.type
  -- A `.b32` register is no amount of `.b64` (D17).
  let amounts := pool.places.filter fun p =>
    Instructions.LogicShift.amountType.accepts p.type && !(t == b64 && p.type == b32)
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let dst ← pick fits
  let a ← if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let guard ← genGuard pool dst
  if ← chance 1 2 then
    let b ← pick amounts
    let mask ← if ← chance 1 2 then
        pure [ins "and" ["b32"] [b.atom, b.atom, .imm (.int 127)]] else pure []
    return mask ++ [ins "shl" [typeName t] [dst.atom, a, b.atom] guard]
  else
    let edge := [0, 1, w - 1, w, w + 1, 2 * w, 31, 32, 33, 63, 64, 65, 0x7fffffff, 0x80000000,
      0xffffffff, 0x100000001]
    let k : ConstExpr ←
      if ← chance 1 2 then
        pure (.int (← pick (if t == b16 then edge.filter (· < 0x10000) else edge)))
      else if t == b16 then pure (.int (← rand 0x10000))
      else genInt
    return [ins "shl" [typeName t] [dst.atom, a, .imm k] guard]

/-- `shr` (9.7.9.9): the nine types. The destination and the value are registers of a type
the instruction type takes (with an integer type its integer types and the bit-size type of
the size, with a bit-size type every type of the size), components of the vector register
among them (with the 32-bit types); the value is a constant one time in three: an integer,
and one time in five, with `.b32` and `.b64`, the bits of a floating-point constant of the
size. The amount is, one time in two, a register of a type compatible with `.u32` (`.u32`,
`.s32`, `.b32`, a component of the vector register), which is masked one time in two
before the shift (`and.b32 b, b, 127`), so that amounts below the width and around it are
run and not only the clamped ones of a random register; else a constant: an edge of the
amount for the width N (0, 1, N - 1, N, N + 1, 2N, 31, 32, 33, 63, 64, 65, and of 32 bits)
one time in two, or any integer. With a 16-bit type a constant amount is below 2^16: the
larger ones are not defined (`docs/deviations.md`, D16). With a 64-bit type the amount is
no `.b32` register, which is not defined either (D17). -/
def genShr (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Shr.types
  let w := t.width
  let fits := pool.places.filter fun p => t.accepts p.type
  -- A `.b32` register is no amount of a 64-bit type (D17).
  let amounts := pool.places.filter fun p =>
    Instructions.LogicShift.amountType.accepts p.type && !(w == 64 && p.type == b32)
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let dst ← pick fits
  let a ← if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let guard ← genGuard pool dst
  if ← chance 1 2 then
    let b ← pick amounts
    let mask ← if ← chance 1 2 then
        pure [ins "and" ["b32"] [b.atom, b.atom, .imm (.int 127)]] else pure []
    return mask ++ [ins "shr" [typeName t] [dst.atom, a, b.atom] guard]
  else
    let edge := [0, 1, w - 1, w, w + 1, 2 * w, 31, 32, 33, 63, 64, 65, 0x7fffffff, 0x80000000,
      0xffffffff, 0x100000001]
    let k : ConstExpr ←
      if ← chance 1 2 then
        pure (.int (← pick (if w == 16 then edge.filter (· < 0x10000) else edge)))
      else if w == 16 then pure (.int (← rand 0x10000))
      else genInt
    return [ins "shr" [typeName t] [dst.atom, a, .imm k] guard]

/-- `selp` (9.7.7.3): the eleven types. The destination and the sources `a` and `b` are
registers of a type the instruction type takes (with a bit-size type every type of its size,
with an integer type the integer types of its size and the bit-size one, with `.f32` and
`.f64` the bit-size one of the size), components of the vector register among them (with
the 32-bit integer and bit-size types); a source is a constant one time in three: an
integer, a single or a double with `.f32` (a double is converted), a double with `.f64`,
and one time in five, with `.b32` and `.b64`, the bits of a floating-point constant of the
size. `c` is a predicate register two times in three, and else a constant that is read as
true or false, among them ones whose low 32 bits are zero. -/
def genSelp (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Selp.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let dst ← pick fits
  let a ← operand
  let b ← operand
  let c : Atom ← if ← chance 2 3 then (·.atom) <$> pick pool.preds else .imm <$> genImm pred
  return ins "selp" [typeName t] [dst.atom, a, b, c] (← genGuard pool dst)

/-- `slct` (9.7.7.4): the eleven `.dtype` with `.s32`, `.f32` and `.ftz .f32`. The
destination and the sources `a` and `b` are registers of the pool of a type `.dtype` takes
by 5.2.1 (the pool has no `.f16` and no `.f16x2` register), components of the vector
register among them; a source is a constant one time in three, as with
`selp`. `c` is a register of a type the second type takes two times in three (components
among them), and else a constant: an integer with `.s32`, its edges among them; with
`.f32` the edges of single precision, the negative subnormal numbers nearest and farthest
from zero, and at times a double, which is rounded. -/
def genSlct (pool : Pool) : Gen Stmt := do
  let t ← pick Instructions.Slct.types
  let ct ← pick Instructions.Slct.ctypes
  let ftz ← if ct == f32 then chance 1 2 else pure false
  let fits := pool.places.filter fun p => t.accepts p.type
  let cfits := pool.places.filter fun p => ct.accepts p.type
  let const : Gen ConstExpr := do
    if t == b32 && (← chance 1 5) then
      return .f32Bits (BitVec.ofNat 32 (← if ← chance 1 2 then pick edges32 else rand (2 ^ 32)))
    else if t == b64 && (← chance 1 5) then
      return .f64Bits (BitVec.ofNat 64 (← if ← chance 1 2 then pick edges64 else rand (2 ^ 64)))
    else genImm t
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> const
  let dst ← pick fits
  let a ← operand
  let b ← operand
  let c : Atom ←
    if ← chance 2 3 then (·.atom) <$> pick cfits
    else if ct == f32 && (← chance 1 3) then
      pure (.imm (.f32Bits (BitVec.ofNat 32 (← pick [0x80000001, 0x807fffff, 0xff800001,
        0xffbfffff, 0x80000000, 0x7fbfffff]))))
    else .imm <$> genImm ct
  let mods := (if ftz then ["ftz"] else []) ++ [typeName t, typeName ct]
  return ins "slct" mods [dst.atom, a, b, c] (← genGuard pool dst)

/-- `cvt` between two integer types: the registers as wide as the types or wider, a
special register or a constant as the source at times, and `.sat` where it is allowed. -/
def genCvtInt (pool : Pool) : Gen Stmt := do
  let d ← pick Instructions.Cvt.ints
  let a ← pick Instructions.Cvt.ints
  -- A 128-bit register as destination is not defined (`docs/deviations.md`, D3).
  let dsts := pool.places.filter fun p => d.acceptsWide p.type && p.type != b128
  let srcs := pool.places.filter fun p => a.acceptsWide p.type
  let special := pool.sregs.filter fun p => a.acceptsWide p.type && p.type != pred
  let dst ← pick dsts
  let k ← rand 10
  let src : Atom ←
    if k < 6 then (·.atom) <$> pick srcs
    else if k < 8 || special.isEmpty then .imm <$> genImm a
    else (·.atom) <$> pick special
  -- `.sat` with a component as destination is not defined (D2).
  let sat ← if Instructions.Cvt.covers d a || isComponent dst then pure false else chance 1 2
  let types := [typeName d, typeName a]
  -- `.sat` before the types, as the syntax has it (`ptxas` takes it after them too).
  let mods := if sat then "sat" :: types else types
  return ins "cvt" mods [dst.atom, src] (← genGuard pool dst)

/-- The pairs of types of `cvt` with a floating-point type among them (the first two lines
of its syntax), destination first. -/
def cvtFloatPairs : List (DataType × DataType) :=
  let all := Instructions.Cvt.ints ++ Instructions.Cvt.floatTypes
  all.flatMap fun d => (all.filter fun a =>
    Instructions.Cvt.floatTypes.contains d || Instructions.Cvt.floatTypes.contains a).map (d, ·)

/-- The modifiers a pair of types of `cvt` takes, among those the model defines: the rounding
modifier, `.ftz`, `.sat`. -/
def cvtFloatModifiers (d a : DataType) : List (Instructions.Cvt.Rounding × Bool × Bool) :=
  let rnds : List Instructions.Cvt.Rounding :=
    [.none] ++ [IntRounding.rni, .rzi, .rmi, .rpi].map .int ++
      [RoundingMode.rn, .rz, .rm, .rp].map .float
  rnds.flatMap fun r => [false, true].flatMap fun ftz => [false, true].filterMap fun sat =>
    if (Instructions.Cvt.misfit d a r ftz sat).isNone && !Instructions.Cvt.unflushed d a r ftz sat
    then some (r, ftz, sat) else none

def cvtRoundingName : Instructions.Cvt.Rounding → List String
  | .none => []
  | .int m => [match m with | .rni => "rni" | .rzi => "rzi" | .rmi => "rmi" | .rpi => "rpi"]
  | .float m =>
    [match m with | .rn => "rn" | .rz => "rz" | .rm => "rm" | .rp => "rp" | .rna => "rna"]

/-- `cvt` with a floating-point type (the first two lines of its syntax): a pair of types,
then modifiers it takes, both at random; registers of the types, of the bit-size type of the
size or wider, as the decoder allows (none wider with `.bf16`, and none of 8 bits here, so
`.u8` and `.s8` do not go with `.bf16`), components of the vector register as destination and
as source, and a constant as the source one time in four (`0f` and `0d` for `.f32`, `0d` for
`.f64`, an integer for an integer type), a `.b128` register as destination. Not generated: a
`.b128` destination of a signed integer type of less than 64 bits (D3), `.sat` to a floating-point type with a component as destination (D2), a guard with a
component as destination (D1), and the three forms of D23, whose subnormal sources of one sign the
model refuses (`Cvt.refused`). A NaN result is answered as the device
gives it (`cvtNaN`). -/
def genCvtFloat (pool : Pool) : Gen Stmt := do
  let (d, a) ← pick cvtFloatPairs
  let fit := Instructions.Cvt.fitOf d a
  let dsts := pool.places.filter fun p =>
    fit.accepts d p.type && (p.type != b128 || !Instructions.Cvt.narrowSigned d)
  let srcs := pool.places.filter fun p => fit.accepts a p.type
  let mods := cvtFloatModifiers d a
  if dsts.isEmpty || srcs.isEmpty || mods.isEmpty then return (← genCvtInt pool)
  let (r, ftz, sat) ← pick mods
  -- Not `.sat` to a floating-point type with a component as destination (D2), and not the
  -- registers on which `ptxas` fails (`Cvt.assemblerFails`).
  let dsts := dsts.filter fun p =>
    !(sat && isComponent p && Instructions.Cvt.floatTypes.contains d) &&
      !Instructions.Cvt.assemblerFails d a r ftz p.type.width 0
  if dsts.isEmpty then return (← genCvtInt pool)
  let dst ← pick dsts
  let srcs := srcs.filter fun p =>
    !Instructions.Cvt.assemblerFails d a r ftz dst.type.width p.type.width
  if srcs.isEmpty then return (← genCvtInt pool)
  let constOk := a == f32 || a == f64 || Instructions.Cvt.ints.contains a
  let src : Atom ← if constOk && (← chance 1 4) then .imm <$> genImm a else (·.atom) <$> pick srcs
  let names := cvtRoundingName r ++ (if ftz then ["ftz"] else []) ++ (if sat then ["sat"] else []) ++
    [typeName d, typeName a]
  return ins "cvt" names [dst.atom, src] (← genGuard pool dst)

/-- `cvt`: between two integer types, or with a floating-point type, as often. -/
def genCvt (pool : Pool) : Gen Stmt := do
  if ← chance 1 2 then genCvtInt pool else genCvtFloat pool

/-- `cvt.pack` (9.7.10.25): the eight forms, `.u16` and `.s16` with three operands and the
types of fewer than 16 bits with `c`. The destination is a register of a 32-bit integer or
bit-size type, the components of the vector register among them (not a wider one, D37);
`a` and `b` are registers of the integer and bit-size types of 32 and 64 bits (not `.b128`,
D38; as `b` of `.u16` and `.s16` one time in six), of which the low 32 bits are read, or one time in three a constant: an edge of a
type or any integer (cut to 32 bits), or a small number around the limits of the types,
negated at times; `c` is a register of 32 bits or more of any type, `.f32`, `.f64` and `.b128` among
them, or a constant. One time in three a second `cvt.pack` follows that packs into its `c`
the result of the first, as the example of the section does. -/
def genCvtPack (pool : Pool) : Gen (List Stmt) := do
  let types := Instructions.CvtPack.halfTypes ++ Instructions.CvtPack.narrowTypes
  -- A destination of more than 32 bits is not extended where its old value is live (D37),
  -- and a `.b128` register as `a` or `b` is read shifted (D38).
  let dsts := pool.places.filter fun p =>
    Instructions.CvtPack.dType.acceptsWide p.type && p.type.width == 32
  let srcs := pool.places.filter fun p =>
    Instructions.CvtPack.abType.acceptsWide p.type && p.type.width ≤ 64
  let cs := pool.places.filter fun p => Instructions.CvtPack.cType.acceptsWide p.type
  -- As `b` of `.u16` and `.s16`, where no operand follows it, a `.b128` register is read
  -- as the section says.
  let wideBs := pool.places.filter fun p => p.type.width == 128
  let small : Gen ConstExpr := do
    let k ← rand 70000
    let n ← if ← chance 1 2 then rand 300 else pure k
    if ← chance 1 2 then return .un .neg (.int n) else return .int n
  let src : Gen Atom := do
    let k ← rand 6
    if k < 4 then (·.atom) <$> pick srcs
    else if k < 5 then .imm <$> genInt else .imm <$> small
  let one (c : Option Atom) : Gen (Place × Stmt) := do
    let t ← pick types
    let half := Instructions.CvtPack.halfTypes.contains t
    let dst ← pick dsts
    let a ← src
    let b ← if half && !wideBs.isEmpty && (← chance 1 6) then (·.atom) <$> pick wideBs else src
    let z ← match c with
      | some c => pure c
      | none => if ← chance 2 3 then (·.atom) <$> pick cs else .imm <$> genInt
    let mods := ["pack", "sat", typeName t, "s32"] ++ (if half then [] else ["b32"])
    let ops := [dst.atom, a, b] ++ (if half then [] else [z])
    return (dst, ins "cvt" mods ops (← genGuard pool dst))
  let (dst, first) ← one none
  if ← chance 1 3 then
    let (_, second) ← one (some dst.atom)
    return [first, second]
  else return [first]

/-- `szext`: both modes and both types; the number of bits from a register, masked to below
64 one time in two so that it is often below 32, or a constant that is often near 0, 32 or
beyond. -/
def genSzext (pool : Pool) : Gen (List Stmt) := do
  let t ← pick Instructions.Szext.types
  let fits := pool.places.filter fun p => t.accepts p.type
  let widths := pool.places.filter fun p => u32.accepts p.type
  let dst ← pick fits
  let a : Atom ← if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genInt
  let (mb, b) : List Stmt × Atom ←
    if ← chance 1 2 then do
      let x ← pick widths
      if ← chance 1 2 then
        pure ([ins "and" ["b32"] [x.atom, x.atom, .imm (.int 63)]], x.atom)
      else pure ([], x.atom)
    else pure ([], .imm (.int (← pick [0, 1, 2, 7, 8, 15, 16, 17, 31, 32, 33, 40, 63, 64, 65,
      255, 0x80000000, 0xffffffff])))
  let mode ← pick ["clamp", "wrap"]
  return mb ++ [ins "szext" [mode, typeName t] [dst.atom, a, b] (← genGuard pool dst)]

/-- `[name]` or `[name+off]`. -/
def at_ (name : String) (off : Nat) : Operand :=
  .brackets [.atom (if off == 0 then .ident name else .sum name (.int off))]

/-- The modifiers and the address of an access of type `t` somewhere in an area: aligned to
the size of the type, and inside the area. -/
def genAccess (area : Area) (t : DataType) : Gen (List String × Operand) := do
  let n := t.width / 8
  let off := (← rand ((areaBytes - n) / n + 1)) * n
  let named ← if area.generic then chance 2 3 else pure true
  return ((if named then [area.space] else []) ++ [typeName t], at_ area.name off)

/-- A vector load of at most 128 bits: two or four elements, at an address that is a
multiple of the size of the whole vector, into the vector register or into a list of
different registers whose types go together. The same register twice would be undefined behaviour,
and is not generated. -/
def genLdVec (pool : Pool) : Gen Stmt := do
  let n ← pick [2, 4]
  let t ← pick (Instructions.memTypes.filter fun t => n * t.width ≤ 128)
  let area ← pick pool.areas
  let bytes := n * (t.width / 8)
  let off := (← rand ((areaBytes - bytes) / bytes + 1)) * bytes
  let named ← if area.generic then chance 2 3 else pure true
  let mods := (if named then [area.space] else []) ++ ["v" ++ toString n, typeName t]
  -- Not defined, and so not generated: a 128-bit register in a list (docs/deviations.md,
  -- D7).
  let fits := pool.places.filter fun p =>
    t.acceptsWide p.type && !isComponent p && p.type != b128
  let whole := n == 4 && t.acceptsWide u32 && pool.places.any isComponent
  if whole && (← chance 1 2) then
    return op "ld" mods [.atom (.ident vec), at_ area.name off] (← genAnyGuard pool)
  if fits.isEmpty then return ← genMov pool
  -- The registers of a list have types that are compatible two by two.
  let start ← rand fits.length
  let chosen := ((fits.drop start) ++ (fits.take start)).foldl (init := ([] : List Place))
    fun acc p => if acc.length < n && acc.all (·.type.compatible p.type) then acc ++ [p] else acc
  if chosen.length < n then return ← genMov pool
  return op "ld" mods [.braces (chosen.map (·.atom)), at_ area.name off] (← genAnyGuard pool)

def genLd (pool : Pool) : Gen Stmt := do
  if ← chance 1 4 then return ← genLdVec pool
  let t ← pick Instructions.memTypes
  let (mods, addr) ← genAccess (← pick pool.areas) t
  -- Not defined, and so not generated: a component as destination, and a signed type of
  -- less than 64 bits into a 128-bit register (docs/deviations.md, A10 and D3).
  let fits := pool.places.filter fun p =>
    t.acceptsWide p.type && !isComponent p && !(Instructions.Ld.narrowSigned t && p.type == b128)
  -- A function without a register wide enough for the type gets another instruction.
  if fits.isEmpty then return ← genMov pool
  let dst ← pick fits
  return op "ld" mods [.atom dst.atom, addr] (← genGuard pool dst)

/-- The source of a vector store of `n` elements of type `t`: the vector register, or a
list of registers whose types go together and components; none where the pool has no
fitting registers. A constant is not an element of a source list (6.4.3; unit 9.7.10.11),
and is not generated there. -/
def genStVecSrc (pool : Pool) (t : DataType) (n : Nat) : Gen (Option Operand) := do
  let fits := pool.places.filter fun p => t.acceptsWide p.type
  -- The vector register is `.v4 .b32`: a store of a narrower integer or floating-point
  -- type from it is not defined (D8, below).
  let whole := n == 4 && t.acceptsWide b32 && (t.elem.isBits || t.width == 32) &&
    pool.places.any isComponent
  if whole && (← chance 1 3) then return some (.atom (.ident vec))
  -- Not defined, and so not generated: an integer or floating-point type from a wider
  -- register of a bit type (docs/deviations.md, D8). Not valid: an integer together with a
  -- floating-point number.
  let fits := fits.filter fun p =>
    !(!t.elem.isBits && p.type.elem.isBits && t.width < p.type.width)
  let mut items : List Atom := []
  let mut used : List Place := []
  for _ in List.range n do
    let ok := fits.filter fun p => used.all (·.type.compatible p.type)
    if ok.isEmpty then return none
    let p ← pick ok
    used := used ++ [p]
    items := items ++ [p.atom]
  return some (.braces items)

/-- A vector store of at most 128 bits: two or four elements, at an address that is a
multiple of the size of the whole vector, from the vector register or from a list of
registers whose types go together and components. -/
def genStVec (pool : Pool) : Gen Stmt := do
  let n ← pick [2, 4]
  let t ← pick (Instructions.memTypes.filter fun t => n * t.width ≤ 128)
  let area ← pick (pool.areas.filter (·.writable))
  let bytes := n * (t.width / 8)
  let off := (← rand ((areaBytes - bytes) / bytes + 1)) * bytes
  let named ← if area.generic then chance 2 3 else pure true
  let mods := (if named then [area.space] else []) ++ ["v" ++ toString n, typeName t]
  match ← genStVecSrc pool t n with
  | some src => return op "st" mods [at_ area.name off, src] (← genAnyGuard pool)
  | none     => genMov pool

def genSt (pool : Pool) : Gen Stmt := do
  if ← chance 1 4 then return ← genStVec pool
  let t ← pick Instructions.memTypes
  let (mods, addr) ← genAccess (← pick (pool.areas.filter (·.writable))) t
  let fits := pool.places.filter fun p => t.acceptsWide p.type
  if fits.isEmpty && t == b128 then return ← genMov pool
  let src : Atom ←
    if !fits.isEmpty && (← chance 2 3) then (·.atom) <$> pick fits else .imm <$> genImm t
  return op "st" mods [addr, .atom src] (← genAnyGuard pool)

/-- `set` (9.7.7.1): every source type with every comparison that goes with it (chosen as
for `setp`), each of the three destination types `.u32`, `.s32` and `.f32`, `.ftz` one time
in two with `.f32` sources, and a Boolean operator one time in three with a third source
that is a predicate register, its complement or a constant. The destination is a register
of a type the destination type takes or a component of the vector register; the sources
are registers of a type the source type takes, components, or constants. A guard one time
in four, but not with a component as destination (D1), with the destination type `.f32` or
with a 16-bit source type, where the device changes the destination also where the guard
does not hold (docs/deviations.md, D27); a constant third source has a bit among its low 32 (D4). Not generated, because not
defined: the packed types, which need PTX 9.4 and `sm_107f`. -/
def genSet (pool : Pool) : Gen Stmt := do
  let (st, cmp) ← if ← chance 1 2 then do
      let t ← pick Instructions.SetCompare.types
      pure (t, ← pick (Instructions.Setp.cmpsOf t))
    else do
      let cmp ← pick (Instructions.Setp.cmpNames.map (·.2))
      pure (← pick (Instructions.SetCompare.types.filter fun t => (Instructions.Setp.cmpsOf t).contains cmp), cmp)
  let cmpName := ((Instructions.Setp.cmpNames.find? (·.2 == cmp)).map (·.1)).getD "eq"
  let dt ← pick Instructions.SetCompare.dtypes
  let fits := pool.places.filter fun p => st.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genImm st
  let dst ← pick (pool.places.filter fun p => dt.accepts p.type)
  let ftz ← if st == f32 then chance 1 2 else pure false
  let bool ← if ← chance 1 3 then some <$> pick ["and", "or", "xor"] else pure none
  let third : List Operand ← match bool with
    | none   => pure []
    | some _ => do
      let j ← rand 5
      let c ← pick pool.preds
      let v ← pick [.int 0, .int 1, .int 2, .int 0x80000000, .int 0xffffffff, .int 0x100000001,
                    .int 0x8000000000000001, ConstExpr.un .neg (.int 1),
                    ConstExpr.un .neg (.int 0xffffffff)]
      pure [.atom (if j < 2 then c.atom else if j < 4 then .not (guardName c) else .imm v)]
  -- The modifiers in the order of the syntax: `set.CmpOp{.BoolOp}{.ftz}.dtype.stype`.
  let mods := [cmpName] ++ bool.toList ++ (if ftz then ["ftz"] else []) ++
    [typeName dt, typeName st]
  let guard ← if Instructions.SetCompare.guardAgrees dt st then genGuard pool dst else pure none
  return op "set" mods ([.atom dst.atom, .atom (← operand), .atom (← operand)] ++ third) guard

/-- The registers that hold an address `mov` took, 64 and 32 bits wide. They are not
compared: where the arrays are differs between the model and the GPU. -/
def addrReg : String := "%ma"
def addrReg32 : String := "%maw"

/-- **The address of an array with `mov`** (9.7.10.3), and an access through it. `mov` of
a 64-bit type (`.u64`, `.s64`, `.b64`) takes the address of the `.global`, `.shared`,
`.local` or `.const` array, plain or with an offset; for the three that are not global
memory, at times with a 32-bit type into `%maw`, which `cvt.u64.u32` widens. Half of the
time a second `mov` takes the address with another offset, one time in four of those
under a guard (`genAnyGuard`). Then a load or
a store of a random type goes through the register, at an offset that keeps the access
aligned and inside the array: with the state space named, and for the global array at
times without (its address is its generic address). In a device function, which has no
such register, another instruction. -/
def genMovAddr (pool : Pool) : Gen (List Stmt) := do
  if !pool.areas.any (·.name == "l") then return [← genMov pool]
  let area ← pick (areas.filter (·.name != "%buf"))
  let t ← pick Instructions.memTypes
  let store ← if area.writable then chance 1 2 else pure false
  let n := t.width / 8
  -- The offsets of the two `mov`s and of the access, each a multiple of the size, with
  -- the sum inside the array.
  let slots := areaBytes / n
  let first := (← rand slots) * n
  let second := (← rand slots) * n
  let room := areaBytes - n - max first second
  let access := (← rand (room / n + 1)) * n
  let narrow ← if area.space != "global" then chance 1 3 else pure false
  let name (off : Nat) : Atom := if off == 0 then .ident area.name else .sum area.name (.int off)
  let movOf (off : Nat) (guard : Option Guard) : Gen (List Stmt) := do
    if narrow then
      let ty ← pick ["u32", "s32", "b32"]
      return [ins "mov" [ty] [.ident addrReg32, name off] guard,
              ins "cvt" ["u64", "u32"] [.ident addrReg, .ident addrReg32] guard]
    else
      let ty ← pick ["u64", "s64", "b64"]
      return [ins "mov" [ty] [.ident addrReg, name off] guard]
  let mut out ← movOf first none
  if ← chance 1 2 then
    out := out ++ (← movOf second (← genAnyGuard pool))
  let named ← if area.space == "global" then chance 2 3 else pure true
  let mods := (if named then [area.space] else []) ++ [typeName t]
  let addr : Operand :=
    .brackets [.atom (if access == 0 then .ident addrReg else .sum addrReg (.int access))]
  if store then
    let fits := pool.places.filter fun p => t.acceptsWide p.type
    if fits.isEmpty && t == b128 then return out ++ [← genMov pool]
    let src : Atom ←
      if !fits.isEmpty && (← chance 2 3) then (·.atom) <$> pick fits else .imm <$> genImm t
    return out ++ [op "st" mods [addr, .atom src] (← genAnyGuard pool)]
  else
    let fits := pool.places.filter fun p =>
      t.acceptsWide p.type && !isComponent p && !(Instructions.Ld.narrowSigned t && p.type == b128)
    if fits.isEmpty then return out ++ [← genMov pool]
    let dst ← pick fits
    return out ++ [op "ld" mods [.atom dst.atom, addr] (← genGuard pool dst)]

/-- **A load through a 32-bit address register** (6.4.1; `ld`, 9.7.10.8). `%maw` gets the
address of the `.shared`, `.local` or `.const` array plus an offset, from `mov` of a 32-bit
type (`.u32`, `.s32`, `.b32`) or from `cvt.u32.u64` of the 64-bit address `mov.u64` gave in
`%ma`. Then a load of a random type goes through `[%maw]` or `[%maw+off]`, naming the state
space, at an offset that keeps the access aligned and inside the array, at times under a
guard. The register is extended with zeros (`Instructions/Address.lean`); `ptxas` takes no
32-bit register with global memory or a generic address, so none of these is generated;
the stores through `%maw` are `genStAddr32`'s. In a device function,
which has no such register, another instruction. -/
def genAddr32 (pool : Pool) : Gen (List Stmt) := do
  if !pool.areas.any (·.name == "l") then return [← genMov pool]
  let area ← pick (areas.filter (·.space != "global"))
  let t ← pick Instructions.memTypes
  let n := t.width / 8
  let first := (← rand (areaBytes / n)) * n
  let access := (← rand ((areaBytes - n - first) / n + 1)) * n
  let name : Atom := if first == 0 then .ident area.name else .sum area.name (.int first)
  let viaCvt ← chance 1 2
  let fill : List Stmt ←
    if viaCvt then
      pure [ins "mov" ["u64"] [.ident addrReg, name] none,
            ins "cvt" ["u32", "u64"] [.ident addrReg32, .ident addrReg] none]
    else
      pure [ins "mov" [← pick ["u32", "s32", "b32"]] [.ident addrReg32, name] none]
  let mods := [area.space, typeName t]
  let addr : Operand :=
    .brackets [.atom (if access == 0 then .ident addrReg32 else .sum addrReg32 (.int access))]
  let fits := pool.places.filter fun p =>
    t.acceptsWide p.type && !isComponent p && !(Instructions.Ld.narrowSigned t && p.type == b128)
  if fits.isEmpty then return fill ++ [← genMov pool]
  let dst ← pick fits
  return fill ++ [op "ld" mods [.atom dst.atom, addr] (← genGuard pool dst)]

/-- **A store through a 32-bit address register** (6.4.1; `st`, 9.7.10.11), as `genAddr32`
for loads. `%maw` gets the address of the `.shared` or `.local` array plus an offset, from
`mov` of a 32-bit type or from `cvt.u32.u64`; then a store of a random type, scalar or a
vector of two or four elements, goes through `[%maw]` or `[%maw+off]`, naming the state
space, at an offset that keeps the access aligned to its whole size and inside the array,
at times under a guard. The memory is compared at the end of the program. `ptxas` takes no
32-bit register with global memory or a generic address, and a store to constant memory
is not PTX, so none of these is generated. In a device function, which has no such
register, another instruction. -/
def genStAddr32 (pool : Pool) : Gen (List Stmt) := do
  if !pool.areas.any (·.name == "l") then return [← genMov pool]
  let area ← pick (areas.filter fun a => a.space == "shared" || a.space == "local")
  let n ← pick [1, 1, 2, 4]
  let t ← pick (Instructions.memTypes.filter fun t => n * t.width ≤ 128)
  let size := n * (t.width / 8)
  let first := (← rand (areaBytes / size)) * size
  let access := (← rand ((areaBytes - size - first) / size + 1)) * size
  let name : Atom := if first == 0 then .ident area.name else .sum area.name (.int first)
  let viaCvt ← chance 1 2
  let fill : List Stmt ←
    if viaCvt then
      pure [ins "mov" ["u64"] [.ident addrReg, name] none,
            ins "cvt" ["u32", "u64"] [.ident addrReg32, .ident addrReg] none]
    else
      pure [ins "mov" [← pick ["u32", "s32", "b32"]] [.ident addrReg32, name] none]
  let mods := [area.space] ++ (if n == 1 then [] else ["v" ++ toString n]) ++ [typeName t]
  let addr : Operand :=
    .brackets [.atom (if access == 0 then .ident addrReg32 else .sum addrReg32 (.int access))]
  if n == 1 then
    let fits := pool.places.filter fun p => t.acceptsWide p.type
    if fits.isEmpty && t == b128 then return fill ++ [← genMov pool]
    let src : Atom ←
      if !fits.isEmpty && (← chance 2 3) then (·.atom) <$> pick fits else .imm <$> genImm t
    return fill ++ [op "st" mods [addr, .atom src] (← genAnyGuard pool)]
  match ← genStVecSrc pool t n with
  | some src => return fill ++ [op "st" mods [addr, src] (← genAnyGuard pool)]
  | none     => return fill ++ [← genMov pool]

/-- A comparison: any type and any comparison that goes with it, registers, components and
constants as sources, one destination or a pair, the bit bucket, and a Boolean operator
with a predicate, its complement or a constant. Not generated, because not defined: the
same register as both destinations, and a guard with the bit bucket first. -/
def genSetp (pool : Pool) : Gen Stmt := do
  -- Half of the time a type and then a comparison that goes with it, half of the time a
  -- comparison and then a type it goes with, so that every type and every comparison is
  -- frequent: `num` goes with two of the eleven types, and `.b16` with two of the
  -- eighteen comparisons.
  let (t, cmp) ← if ← chance 1 2 then do
      let t ← pick Instructions.Setp.types
      pure (t, ← pick (Instructions.Setp.cmpsOf t))
    else do
      let cmp ← pick (Instructions.Setp.cmpNames.map (·.2))
      pure (← pick (Instructions.Setp.types.filter fun t => (Instructions.Setp.cmpsOf t).contains cmp), cmp)
  let cmpName := ((Instructions.Setp.cmpNames.find? (·.2 == cmp)).map (·.1)).getD "eq"
  let fits := pool.places.filter fun p => t.accepts p.type
  let operand : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick fits else .imm <$> genImm t
  let p ← pick pool.preds
  let others := pool.preds.filter (guardName · != guardName p)
  let k ← rand 8
  let dst : Operand ←
    if k < 4 then pure (.atom p.atom)
    else if k < 6 then (fun (q : Place) => (.alt p.atom q.atom : Operand)) <$> pick others
    else if k == 6 then pure (.alt p.atom .bucket)
    else pure (.alt .bucket p.atom)
  let ftz ← if t == f32 then chance 1 2 else pure false
  let bool ← if ← chance 1 3 then some <$> pick ["and", "or", "xor"] else pure none
  let third : List Operand ← match bool with
    | none   => pure []
    | some _ => do
      let j ← rand 5
      let c ← pick pool.preds
      -- A constant of more than 32 bits has some among its low 32: otherwise the device
      -- does not read it as the spec says, and the form is not defined (D4).
      let v ← pick [.int 0, .int 1, .int 2, .int 0x80000000, .int 0xffffffff, .int 0x100000001,
                    .int 0x8000000000000001, ConstExpr.un .neg (.int 1),
                    ConstExpr.un .neg (.int 0xffffffff)]
      pure [.atom (if j < 2 then c.atom else if j < 4 then .not (guardName c) else .imm v)]
  -- The modifiers in the order of the syntax: `setp.CmpOp{.BoolOp}{.ftz}.type`.
  let mods := [cmpName] ++ bool.toList ++ (if ftz then ["ftz"] else []) ++ [typeName t]
  -- Under a guard the bit bucket is not the first destination: that form crashes `ptxas`
  -- and is not defined (docs/deviations.md, A11).
  let guard ← if k == 7 then pure none else genAnyGuard pool
  return op "setp" mods ([dst, .atom (← operand), .atom (← operand)] ++ third) guard

/-- A half-precision comparison (9.7.8.2): `.f16` or `.bf16` on 16-bit registers, `.f16x2`
or `.bf16x2` on 32-bit ones and on the components of the vector register, any of the
fourteen comparisons, `.ftz` one time in two with the `.f16` types, one destination for a
scalar type and for a packed one the pair, the bit bucket first or second; a Boolean
operator one time in three with a predicate, its complement, or (the `.f16` types only,
which `ptxas` takes it with) a constant. One time in six the second source is the first.
Not generated, because not defined: the same register as both destinations, a guard with
the bit bucket first (A11), and the constants of D4. -/
def genSetpHalf (pool : Pool) : Gen Stmt := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return ← genMov pool
  let cmp ← pick (Instructions.Setp.cmpsOf t)
  let cmpName := ((Instructions.Setp.cmpNames.find? (·.2 == cmp)).map (·.1)).getD "eq"
  let brain := t == bf16 || t == bf16x2
  let pair := t == f16x2 || t == bf16x2
  let p ← pick pool.preds
  let others := pool.preds.filter (guardName · != guardName p)
  let k ← rand 4
  let dst : Operand ←
    if !pair then pure (.atom p.atom)
    else if k < 2 then (fun (q : Place) => (.alt p.atom q.atom : Operand)) <$> pick others
    else if k == 2 then pure (.alt p.atom .bucket)
    else pure (.alt .bucket p.atom)
  let ftz ← if brain then pure false else chance 1 2
  let bool ← if ← chance 1 3 then some <$> pick ["and", "or", "xor"] else pure none
  let third : List Operand ← match bool with
    | none   => pure []
    | some _ => do
      let j ← rand (if brain then 4 else 5)
      let c ← pick pool.preds
      let v ← pick [.int 0, .int 1, .int 0xffffffff, .int 0x100000001, ConstExpr.un .neg (.int 1)]
      pure [.atom (if j < 2 then c.atom else if j < 4 then .not (guardName c) else .imm v)]
  -- The modifiers in the order of the syntax: `setp.CmpOp{.BoolOp}{.ftz}.type`.
  let mods := [cmpName] ++ bool.toList ++ (if ftz then ["ftz"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  -- Under a guard the bit bucket is not the first destination (A11).
  let guard ← if pair && k == 3 then pure none else genAnyGuard pool
  return op "setp" mods ([dst, .atom a.atom, .atom b.atom] ++ third) guard

/-- Half-precision `set` (9.7.8.1): a source type, the half-precision ones two times in
three and otherwise one of `.f32`, `.f64`, `.u32`, `.s16`, `.b16`, any destination type the
syntax gives it, any comparison that goes with the source type, `.ftz` one time in two where
it goes (`.f16`, `.f16x2` and `.f32` sources, not with `.bf16`). The destination is a register
of a type the destination type takes or a component of the vector register (`.u32`, `.s32`,
`.f16x2`, `.bf16x2`); the sources are registers of a type the source type takes, components,
and for a source type that is not half precision constants one time in four. A Boolean
operator one time in three with a predicate register, its complement or (not with a `.bf16`
type, where `ptxas` takes none) a constant. A guard one time in four, but not with a
component as destination (D1), with the destination type `.f16` or `.bf16`, or with `.u32`
and `.s32` and a 16-bit source type, where the device changes the destination also where
the guard does not hold (docs/deviations.md, D27); a constant third source has a bit among
its low 32 (D4); with `.bf16` and `.f32` no double-precision constant is a source (D40). -/
def genSetHalf (pool : Pool) : Gen Stmt := do
  let st ← if ← chance 2 3 then pick [f16, f16x2, bf16, bf16x2] else pick [f32, f64, u32, s16, b16]
  let dt ← pick (Instructions.SetHalf.dtypesOf st)
  let half := [f16, f16x2, bf16, bf16x2].contains st
  let fits := pool.places.filter fun p => st.accepts p.type
  let dsts := pool.places.filter fun p => dt.accepts p.type
  if fits.isEmpty || dsts.isEmpty then return ← genMov pool
  let cmp ← pick (Instructions.SetHalf.cmps st)
  let cmpName := ((Instructions.Setp.cmpNames.find? (·.2 == cmp)).map (·.1)).getD "eq"
  let brain := Instructions.Half.brain dt || Instructions.Half.brain st
  -- With `.bf16` and `.f32` a double-precision constant beside a register is not defined
  -- (D40): the constants are then of single precision.
  let operand : Gen Atom := do
    if half || (← chance 3 4) then (·.atom) <$> pick fits
    else
      match ← genImm st with
      | .f64Bits v => if dt == bf16 && st == f32 then (·.atom) <$> pick fits else pure (.imm (.f64Bits v))
      | e          => pure (.imm e)
  let dst ← pick dsts
  let ftz ← if Instructions.SetHalf.ftzFits dt st then chance 1 2 else pure false
  let bool ← if ← chance 1 3 then some <$> pick ["and", "or", "xor"] else pure none
  let third : List Operand ← match bool with
    | none   => pure []
    | some _ => do
      let j ← rand (if brain then 4 else 5)
      let c ← pick pool.preds
      let v ← pick [.int 0, .int 1, .int 0xffffffff, .int 0x100000001, ConstExpr.un .neg (.int 1)]
      pure [.atom (if j < 2 then c.atom else if j < 4 then .not (guardName c) else .imm v)]
  -- The modifiers in the order of the syntax: `set.CmpOp{.BoolOp}{.ftz}.dtype.stype`.
  let mods := [cmpName] ++ bool.toList ++ (if ftz then ["ftz"] else []) ++
    [typeName dt, typeName st]
  let guard ← if Instructions.SetHalf.guardAgrees dt st then genGuard pool dst else pure none
  return op "set" mods ([.atom dst.atom, .atom (← operand), .atom (← operand)] ++ third) guard

/-- The predicate that says whether a double-precision result is a NaN; nothing else
uses it. -/
def nanPred : String := "%nanp"

/-- A fused multiply-add (9.7.3.6): `.f32` (one time in two), `.f64` and `.f32x2`, with each
rounding modifier, `.ftz` one time in two (single precision) and `.sat` one time in three
(`.f32`). The operands are registers of the type or of the bit-size type of its size; with
`.f32` also components of the vector register, as sources and as destination; with the
scalar types a source is a constant one time in four. A component as destination gets no
guard and no `.sat`: those forms are not defined (`docs/deviations.md`, D1 and D2).
`.f32x2` takes `.b64` registers and no constant. The operands are whatever bits the
registers hold, so NaNs, infinities and subnormal numbers come up through the constants at
the edges.

After a double-precision `fma` come two instructions that replace a NaN in the destination
by one fixed NaN (`setp.nan` and a guarded `mov`). Which NaN such an `fma` returns the
model leaves to the oracle, and the device has more than one answer: at run time the NaN
of one operand, another where the assembler evaluates the instruction itself
(`scripts/probes/fma-nan.ptx`). With the NaN replaced at once, that choice never shows,
and model and device are compared bit for bit as everywhere else; that the result is a
NaN is still compared. A single-precision NaN, also in a component and in each element of
`.f32x2`, is `0x7fffffff` on the device (`scripts/probes/fma.py`), and the harness answers
the oracle with it. -/
def genFma (pool : Pool) : Gen (List Stmt) := do
  -- `.f32` has sixteen of the twenty-eight forms, so it is chosen one time in two.
  let t ← pick [f32, f32, f64, f32x2]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if t != f32x2 && (← chance 1 4) then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let rnd ← pick ["rn", "rz", "rm", "rp"]
  let ftz ← if t != f64 then chance 1 2 else pure false
  let sat ← if t == f32 && !isComponent dst then chance 1 3 else pure false
  let mods := [rnd] ++ (if ftz then ["ftz"] else []) ++ (if sat then ["sat"] else []) ++ [typeName t]
  let fma := ins "fma" mods [dst.atom, ← operand, ← operand, ← operand] (← genGuard pool dst)
  if t == f64 then
    return [fma, ins "setp" ["nan", "f64"] [.ident nanPred, dst.atom, dst.atom],
            ins "mov" ["f64"] [dst.atom, .imm (.f64Bits 0x7ff8000000000000)]
              (some { pred := nanPred })]
  else return [fma]

/-- Floating-point `mad` (9.7.3.7): `.f32` (three times in four) and `.f64`, with each
rounding modifier, `.ftz` one time in two and `.sat` one time in three (`.f32`). A form
without a rounding modifier is not PTX for the target of the programs (`sm_120`). The
operands are registers of the type or of the bit-size type of its size; with `.f32` also
components of the vector register, as sources and as destination; a source is a constant
one time in four. A component as destination gets no guard and no `.sat`: those forms are
not defined (`docs/deviations.md`, D1 and D2). As after `fma`, a double-precision NaN result
is replaced at once by one fixed NaN, and a single-precision one is `0x7fffffff` on the device
(`scripts/probes/mad-float.py`), with which the harness answers the oracle. -/
def genMadFloat (pool : Pool) : Gen (List Stmt) := do
  -- `.f32` has sixteen of the twenty forms.
  let t ← pick [f32, f32, f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let rnd ← pick ["rn", "rz", "rm", "rp"]
  let ftz ← if t == f32 then chance 1 2 else pure false
  let sat ← if t == f32 && !isComponent dst then chance 1 3 else pure false
  let mods := [rnd] ++ (if ftz then ["ftz"] else []) ++ (if sat then ["sat"] else []) ++ [typeName t]
  let mad := ins "mad" mods [dst.atom, ← operand, ← operand, ← operand] (← genGuard pool dst)
  if t == f64 then
    return [mad, ins "setp" ["nan", "f64"] [.ident nanPred, dst.atom, dst.atom],
            ins "mov" ["f64"] [dst.atom, .imm (.f64Bits 0x7ff8000000000000)]
              (some { pred := nanPred })]
  else return [mad]

/-- Floating-point `add` (9.7.3.3): `.f32` (one time in two), `.f64` and `.f32x2`, with each
rounding modifier or none, `.ftz` one time in two (single precision) and `.sat` one time in
two (`.f32`). The operands are registers
of the type or of the bit-size type of its size; with `.f32` also components of the vector
register, as sources and as destination; with the scalar types a source is a constant one
time in four. A component as destination gets no guard and no `.sat`: those forms are not
defined (`docs/deviations.md`, D1 and D2). `.f32x2` takes `.b64` registers and no constant.

Without a rounding modifier (one time in three) the assembler may fuse the instruction with
a product; its result is read from the log of the device (`withLog`), and nothing is
replaced. With one, a scalar result that is a NaN is replaced at once by one fixed NaN
(`setp.nan` and a guarded `mov`), except in a component of the vector register, where a
guarded `mov` is not defined: there, and in each element of `.f32x2`, the harness answers
the oracle with the device's NaN, `0x7fffffff` (`scripts/probes/add-float.py`). -/
def genAddFloat (pool : Pool) : Gen (List Stmt) := do
  -- `.f32` has twenty of the thirty-five forms, so it is chosen one time in two.
  let t ← pick [f32, f32, f64, f32x2]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if t != f32x2 && (← chance 1 4) then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let rnd ← pick ["rn", "rz", "rm", "rp"]
  let ftz ← if t != f64 then chance 1 2 else pure false
  let sat ← if t == f32 && !isComponent dst then chance 1 2 else pure false
  let flags := (if ftz then ["ftz"] else []) ++ (if sat then ["sat"] else []) ++ [typeName t]
  if ← chance 1 3 then
    return [ins "add" flags [dst.atom, ← operand, ← operand] (← genGuard pool dst)]
  let instr := ins "add" ([rnd] ++ flags) [dst.atom, ← operand, ← operand] (← genGuard pool dst)
  if t == f32x2 || isComponent dst then return [instr]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [instr,
          ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- Floating-point `max` (9.7.3.12), and with `op` `min` floating-point `min` (9.7.3.11), whose
forms are the same: `.f32` (three times in four) and `.f64`. With `.f32`, three
sources one time in three (PTX 8.8, `sm_100`: the module is `sm_120`), `.ftz` and `.NaN` one
time in two each, and one time in two `.xorsign.abs` with two sources or `.abs` with three.
The operands are registers of the type or of the bit-size type of its size; with `.f32` also
components of the vector register, as sources and as destination; a source is a constant
one time in four. A component as destination gets no guard (D1). One time in six the
second source is the first.

Which NaN a NaN result is: the oracle's, with `.NaN` and without. The harness answers `0x7fffffff`, the device's single-precision NaN
(`scripts/probes/max-float.py`, `scripts/probes/min-float.py`); a double-precision NaN result,
which the device takes from a source, is replaced at once by one fixed NaN (`setp.nan` and a
guarded `mov`, as after `fma`). -/
def genMinMaxFloat (op : String) (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f32, f32, f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let three ← if t == f32 then chance 1 3 else pure false
  let ftz ← if t == f32 then chance 1 2 else pure false
  let nan ← if t == f32 then chance 1 2 else pure false
  let abs ← if t == f32 then chance 1 2 else pure false
  let mods := (if ftz then ["ftz"] else []) ++ (if nan then ["NaN"] else []) ++
    (if abs then (if three then ["abs"] else ["xorsign", "abs"]) else []) ++ [typeName t]
  let a ← operand
  let b ← if ← chance 1 6 then pure a else operand
  let c ← if three then (fun x => [x]) <$> operand else pure []
  let instr := ins op mods ([dst.atom, a, b] ++ c) (← genGuard pool dst)
  if t == f64 then
    return [instr, ins "setp" ["nan", "f64"] [.ident nanPred, dst.atom, dst.atom],
            ins "mov" ["f64"] [dst.atom, .imm (.f64Bits 0x7ff8000000000000)]
              (some { pred := nanPred })]
  else return [instr]

/-- `testp` (9.7.3.1): each of the six tests, with `.f32` and `.f64` one time in two each.
The source is a register of the type or of the bit-size type of its size (with `.f32` also a
component of the vector register), or one time in three a constant (`genImm`: for `.f32` a
`0f` constant, or one time in four a `0d` one, which is rounded; for `.f64` a `0d`
constant), half of them at the edges, so that zeros, subnormal numbers, infinities and NaNs
come up. A decimal constant is not generated. The destination is a predicate register, and
there is no guard: `ptxas` drops the guard of `testp`, and the form is not defined
(`docs/deviations.md`, D22). -/
def genTestp (pool : Pool) : Gen Stmt := do
  let t ← pick [f32, f64]
  let op ← pick ["finite", "infinite", "number", "notanumber", "normal", "subnormal"]
  let fits := pool.places.filter fun p => t.accepts p.type
  let a : Atom ← if ← chance 1 3 then .imm <$> genImm t else (·.atom) <$> pick fits
  let p ← pick pool.preds
  return ins "testp" [op, typeName t] [p.atom, a]

def genMaxFloat : Pool → Gen (List Stmt) := genMinMaxFloat "max"

def genMinFloat : Pool → Gen (List Stmt) := genMinMaxFloat "min"

/-- `copysign` (9.7.3.2): `.f32` (two times in three) and `.f64`. The destination and the
sources are registers of the type or of the bit-size type of its size; with `.f32` also
components of the vector register, as sources and as destination; a source is a constant one
time in four (`genImm`: `0f` and `0d` bits, NaNs among them; no decimal constant). A component
as destination gets no guard (D1). One time in six the second source is the first, and one
time in eight the first source is the destination. Nothing is replaced after it: the model
asks the oracle nothing, for a NaN neither, and the device gives its bits
(`scripts/probes/copysign.py`), so the harness answers nothing. -/
def genCopySign (pool : Pool) : Gen Stmt := do
  let t ← pick [f32, f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return ← genMov pool
  let operand : Gen Atom := do
    if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let a ← if ← chance 1 8 then pure dst.atom else operand
  let b ← if ← chance 1 6 then pure a else operand
  return ins "copysign" [typeName t] [dst.atom, a, b] (← genGuard pool dst)

/-- Floating-point `sub` (9.7.3.4), as `genAddFloat` makes floating-point `add`: `.f32` (one
time in two), `.f64` and `.f32x2`, with each rounding modifier or none, `.ftz` one time in
two (single precision) and `.sat` one time in two (`.f32`); registers of the type or of the
bit-size type of its size, with `.f32` also components of the vector register as sources
and as destination; with the scalar types a source is a constant one time in four. A
component as destination gets no guard and no `.sat` (`docs/deviations.md`, D1 and D2), and
`.f32x2` takes `.b64` registers and no constant. One time in four both sources are one
register, `x - x`. Without a rounding modifier (one time in three) the result is read from
the log of the device (`withLog`); with one, a scalar NaN is replaced at once, except in a
component, where the harness answers the oracle with the device's NaN, `0x7fffffff`, as in
each element of `.f32x2` (`scripts/probes/sub-float.py`, which checks that it is the one of
`sub` too). -/
def genSubFloat (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f32, f32, f64, f32x2]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if t != f32x2 && (← chance 1 4) then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let rnd ← pick ["rn", "rz", "rm", "rp"]
  let ftz ← if t != f64 then chance 1 2 else pure false
  let sat ← if t == f32 && !isComponent dst then chance 1 2 else pure false
  let flags := (if ftz then ["ftz"] else []) ++ (if sat then ["sat"] else []) ++ [typeName t]
  let a ← operand
  let b ← if ← chance 1 4 then pure a else operand
  if ← chance 1 3 then
    return [ins "sub" flags [dst.atom, a, b] (← genGuard pool dst)]
  let instr := ins "sub" ([rnd] ++ flags) [dst.atom, a, b] (← genGuard pool dst)
  if t == f32x2 || isComponent dst then return [instr]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [instr,
          ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- Floating-point `mul` (9.7.3.5): `.f32` (one time in two), `.f64` and `.f32x2`, with each
rounding modifier or none (one time in three), `.ftz` one time in two (single precision) and
`.sat` one time in three (`.f32`). The operands are registers of the type or of the
bit-size type of its size; with `.f32` also components of the vector register, as sources
and as destination; with the scalar types a source is a constant one time in four. A
component as destination gets no guard and no `.sat`: those forms are not defined
(`docs/deviations.md`, D1 and D2). `.f32x2` takes `.b64` registers and no constant.

After a scalar `mul` to a register come two instructions that replace a NaN in the
destination by one fixed NaN (`setp.nan` and a guarded `mov`), as for `genAddFloat`: which
NaN the device gives is not known where the assembler evaluates the instruction itself.
That other use of the product also keeps the assembler from fusing it; the pairs that are
fused come from `genMulAdd` and `genMulCancel`. In a component of the vector register, where
a guarded `mov` is not defined, and in each element of `.f32x2` the NaN is not replaced: the
harness answers the oracle with the device's NaN, `0x7fffffff`
(`scripts/probes/mul-float.py`). A product left in a component or in a `.b64` register may
meet a later `add` without a rounding modifier by chance; without the optimizer nothing is
fused. -/
def genMul (pool : Pool) : Gen (List Stmt) := do
  -- `.f32` has twenty of the thirty-five forms, so it is chosen one time in two.
  let t ← pick [f32, f32, f64, f32x2]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if t != f32x2 && (← chance 1 4) then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let ftz ← if t != f64 then chance 1 2 else pure false
  let sat ← if t == f32 && !isComponent dst then chance 1 3 else pure false
  let rnd ← pick ["rn", "rz", "rm", "rp"]
  let rounded ← (fun b => !b) <$> chance 1 3
  let mods := (if rounded then [rnd] else []) ++ (if ftz then ["ftz"] else []) ++
    (if sat then ["sat"] else []) ++ [typeName t]
  let instr := ins "mul" mods [dst.atom, ← operand, ← operand] (← genGuard pool dst)
  if t == f32x2 || isComponent dst then return [instr]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [instr,
          ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- A mixed-precision `add` (9.7.5.1, the forms on `.f32`): a 16-bit register or a
component read as `.f16` or as `.bf16`, a single-precision register, component or constant,
with each rounding modifier or none, sometimes `.sat`. A register destination gets a guard
at times, and after it the two instructions that replace a NaN in the destination, as for
`genAddFloat`. A component as destination gets no guard and no `.sat`: those forms are not
defined (`docs/deviations.md`, D1 and D2); its NaN is not replaced, and the harness answers
the oracle with the device's NaN, `0x7fffffff`. -/
def genAddMixed (pool : Pool) : Gen (List Stmt) := do
  let n ← pick [f16, bf16]
  let halves := pool.places.filter fun p => n.accepts p.type
  let fits := pool.places.filter fun p => f32.accepts p.type
  if halves.isEmpty || fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let comp := isComponent dst
  let c : Atom ← if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> genImm f32
  let rnd ← pick [[], ["rn"], ["rz"], ["rm"], ["rp"]]
  let sat ← if comp then pure false else chance 1 4
  let mods := rnd ++ (if sat then ["sat"] else []) ++ ["f32", typeName n]
  let instr := ins "add" mods [dst.atom, (← pick halves).atom, c] (← genGuard pool dst)
  if comp then return [instr]
  return [instr,
          ins "setp" ["nan", "f32"] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" ["f32"] [dst.atom, .imm (.f32Bits 0x7fc00000)] (some { pred := nanPred })]

/-- A mixed-precision `sub` (9.7.5.2, the forms on `.f32`), as `genAddMixed`: a 16-bit
register or a component read as `.f16` or as `.bf16`, minus a single-precision register,
component or constant, with each rounding modifier or none, sometimes `.sat`. A register
destination gets a guard at times, and after it the two instructions that replace a NaN in
the destination. A component as destination gets no guard and no `.sat`: those forms are
not defined (`docs/deviations.md`, D1 and D2); its NaN is not replaced, and the harness
answers the oracle with the device's NaN, `0x7fffffff`. -/
def genSubMixed (pool : Pool) : Gen (List Stmt) := do
  let n ← pick [f16, bf16]
  let halves := pool.places.filter fun p => n.accepts p.type
  let fits := pool.places.filter fun p => f32.accepts p.type
  if halves.isEmpty || fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let comp := isComponent dst
  let c : Atom ← if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> genImm f32
  let rnd ← pick [[], ["rn"], ["rz"], ["rm"], ["rp"]]
  let sat ← if comp then pure false else chance 1 4
  let mods := rnd ++ (if sat then ["sat"] else []) ++ ["f32", typeName n]
  let instr := ins "sub" mods [dst.atom, (← pick halves).atom, c] (← genGuard pool dst)
  if comp then return [instr]
  return [instr,
          ins "setp" ["nan", "f32"] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" ["f32"] [dst.atom, .imm (.f32Bits 0x7fc00000)] (some { pred := nanPred })]

/-- A mixed-precision `fma` (9.7.5.3, the forms on `.f32`): two 16-bit registers or
components read as `.f16` or as `.bf16`, a single-precision register, component or
constant, with each rounding modifier (one is required), sometimes `.sat`. A register
destination gets a guard at times, and after it the two instructions that replace a NaN in
the destination, as for `genAddMixed`. A component as destination gets no guard and no
`.sat`: those forms are not defined (`docs/deviations.md`, D1 and D2); its NaN is not
replaced, and the harness answers the oracle with the device's NaN, `0x7fffffff`. The
packed forms are not defined and not generated. -/
def genFmaMixed (pool : Pool) : Gen (List Stmt) := do
  let n ← pick [f16, bf16]
  let halves := pool.places.filter fun p => n.accepts p.type
  let fits := pool.places.filter fun p => f32.accepts p.type
  if halves.isEmpty || fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let comp := isComponent dst
  let c : Atom ← if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> genImm f32
  let rnd ← pick ["rn", "rz", "rm", "rp"]
  let sat ← if comp then pure false else chance 1 4
  let mods := [rnd] ++ (if sat then ["sat"] else []) ++ ["f32", typeName n]
  let instr := ins "fma" mods [dst.atom, (← pick halves).atom, (← pick halves).atom, c]
    (← genGuard pool dst)
  if comp then return [instr]
  return [instr,
          ins "setp" ["nan", "f32"] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" ["f32"] [dst.atom, .imm (.f32Bits 0x7fc00000)] (some { pred := nanPred })]

/-- A half-precision `add` (9.7.4.1): `.f16` or `.bf16` on 16-bit registers, `.f16x2` or
`.bf16x2` on 32-bit ones and on the components of the vector register, with `.rn` or
without, and for the `.f16` types `.ftz` one time in two and `.sat` one time in two. A
component as destination gets no guard and no `.sat`: those forms are not defined
(`docs/deviations.md`, D1 and D2). One time in six the second source is the first. The
operands are whatever bits the registers hold, so NaNs, infinities and subnormal numbers
come up in one element or in both. Nothing is replaced afterwards: where an element is a
NaN the harness answers the oracle with the NaN of the device (`halfWord`), and the
comparison is bit for bit. -/
def genAddHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let brain := t == bf16 || t == bf16x2
  let rn ← chance 1 2
  let ftz ← if brain then pure false else chance 1 2
  let sat ← if brain || isComponent dst then pure false else chance 1 2
  let mods := (if rn then ["rn"] else []) ++ (if ftz then ["ftz"] else []) ++
    (if sat then ["sat"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  return [ins "add" mods [dst.atom, a.atom, b.atom] (← genGuard pool dst)]

/-- A half-precision `min` (9.7.4.7): `.f16` or `.bf16` on 16-bit registers, `.f16x2` or
`.bf16x2` on 32-bit ones and on the components of the vector register, with `.NaN` one time
in two and `.xorsign.abs` one time in two, and for the `.f16` types `.ftz` one time in two.
A component as destination gets no guard (`docs/deviations.md`, D1). One time in six the
second source is the first. The operands are whatever bits the registers hold, so NaNs,
zeros of either sign and subnormal numbers come up in one element or in both. Nothing is
replaced afterwards: where an element is a NaN the harness answers the oracle with the NaN
of the device, `0x7fff` in each such element (`halfWord`; `scripts/probes/min-half.py`,
`min-half-exhaustive.c`), and the comparison is bit for bit. -/
def genMinHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let ftz ← if t == bf16 || t == bf16x2 then pure false else chance 1 2
  let nan ← chance 1 2
  let xs ← chance 1 2
  let mods := (if ftz then ["ftz"] else []) ++ (if nan then ["NaN"] else []) ++
    (if xs then ["xorsign", "abs"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  return [ins "min" mods [dst.atom, a.atom, b.atom] (← genGuard pool dst)]

/-- A half-precision `max` (9.7.4.8), as `genMinHalf`: the four types, `.NaN` and
`.xorsign.abs` one time in two each, `.ftz` one time in two for the `.f16` types, no guard on
a component as destination (D1), one time in six one register as both sources. Where an
element is a NaN the harness answers the oracle with the device's NaN, `0x7fff`
(`scripts/probes/max-half.py`, `max-half-exhaustive.c`). -/
def genMaxHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let ftz ← if t == bf16 || t == bf16x2 then pure false else chance 1 2
  let nan ← chance 1 2
  let xs ← chance 1 2
  let mods := (if ftz then ["ftz"] else []) ++ (if nan then ["NaN"] else []) ++
    (if xs then ["xorsign", "abs"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  return [ins "max" mods [dst.atom, a.atom, b.atom] (← genGuard pool dst)]

/-- A half-precision `mul` (9.7.4.3), as `genAddHalf`: `.f16` or `.bf16` on 16-bit registers,
`.f16x2` or `.bf16x2` on 32-bit ones and on the components of the vector register, with
`.rn` or without, and for the `.f16` types `.ftz` one time in two and `.sat` one time in two.
A component as destination gets no guard and no `.sat`: those forms are not defined
(`docs/deviations.md`, D1 and D2). One time in six the second source is the first. Without
`.rn` and `.sat` it leaves its exact products with the destination, which a later
half-precision `add` may meet by chance. An optimizing assembler fuses such a pair in some
executions of the `add` and not in others (`scripts/probes/fusion-packed.py`, `f16-loop`);
the model has a choice for each. -/
def genMulHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let brain := t == bf16 || t == bf16x2
  let rn ← chance 1 2
  let ftz ← if brain then pure false else chance 1 2
  let sat ← if brain || isComponent dst then pure false else chance 1 2
  let mods := (if rn then ["rn"] else []) ++ (if ftz then ["ftz"] else []) ++
    (if sat then ["sat"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  return [ins "mul" mods [dst.atom, a.atom, b.atom] (← genGuard pool dst)]

/-- A half-precision `fma` (9.7.4.4): `.f16` or `.bf16` on 16-bit registers, `.f16x2` or
`.bf16x2` on 32-bit ones and on the components of the vector register, always with `.rn`;
for the `.f16` types `.ftz` one time in two, and `.sat` or `.relu` one time in three each;
for the `.bf16` types `.relu` one time in two. A component as destination gets no guard and
no `.sat`: those forms are not defined (`docs/deviations.md`, D1 and D2). One time in six a
source is another source. The operands are whatever bits the registers hold; where an
element is a NaN the harness answers the oracle with the NaN of the device (`halfWord`).
`.oob` is not generated: the model refuses it. -/
def genFmaHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let brain := t == bf16 || t == bf16x2
  let ftz ← if brain then pure false else chance 1 2
  let k ← pick [0, 1, 2]
  let sat := !brain && k == 1 && !isComponent dst
  let relu := if brain then k != 0 else k == 2
  let mods := ["rn"] ++ (if ftz then ["ftz"] else []) ++ (if sat then ["sat"] else []) ++
    (if relu then ["relu"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  let c ← if ← chance 1 6 then pure b else pick fits
  return [ins "fma" mods [dst.atom, a.atom, b.atom, c.atom] (← genGuard pool dst)]

/-- A half-precision `mul` and `add` without `.rn`, of one type: what an assembler may
fuse, in both elements of a packed type. Sometimes the product goes through a `mov`,
sometimes only one of the two has `.ftz`, sometimes the `add` has `.sat`; the product is
the first or the second source. With operands of random bits a fused and an unfused sum
mostly agree; `genMulCancelHalf` is where they do not. -/
def genMulAddHalf (pool : Pool) : Gen (List Stmt) := do
  let ty ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => ty.accepts p.type && !isComponent p
  if fits.isEmpty then return [← genMov pool]
  let brain := ty == bf16 || ty == bf16x2
  let t ← pick fits
  let u ← pick fits
  let d ← pick fits
  let ftz ← if brain then pure false else chance 1 3
  let same ← if brain then pure true else chance 5 6
  let sat ← if brain then pure false else chance 1 8
  let flag (b : Bool) : List String := if b then ["ftz"] else []
  let mul := ins "mul" (flag ftz ++ [typeName ty]) [t.atom, (← pick fits).atom, (← pick fits).atom]
  let via ← chance 1 3
  let src := if via then u else t
  let c ← pick fits
  let guard ← genGuard pool d
  let add := ins "add" (flag (ftz == same) ++ (if sat then ["sat"] else []) ++ [typeName ty])
    (if ← chance 1 2 then [d.atom, src.atom, c.atom] else [d.atom, c.atom, src.atom]) guard
  let bits := if ty.width == 16 then "b16" else "b32"
  -- The registers that held the products are written again, unless the `add` has
  -- certainly written one of them, as in `genMulAdd`: a product is used by its `add` and
  -- by nothing else, so that it is fused every time the `add` runs, or never.
  let clear := ([t] ++ (if via then [u] else [])).filter (fun p => p.atom != d.atom || guard.isSome)
    |>.map fun p => ins "mov" [bits] [p.atom, .imm (.int 0x3c00)]
  return [mul] ++ (if via then [ins "mov" [bits] [u.atom, t.atom]] else []) ++ [add] ++ clear

/-- A half-precision product and the negated rounded product of the same two registers,
added without `.rn`: `t = a * b` without it, `n = a * (b * -1)` with `.rn` on both
multiplications, and `add d, t, n`. Not fused it is zero; fused it is what rounding the
product lost, in each element. -/
def genMulCancelHalf (pool : Pool) : Gen (List Stmt) := do
  let ty ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => ty.accepts p.type && !isComponent p
  let a ← pick fits
  let b ← pick fits
  let free := fits.filter fun p => p.atom != a.atom && p.atom != b.atom
  if free.isEmpty then return [← genMov pool]
  let n ← pick free
  let t ← pick (fits.filter fun p => p.atom != n.atom)
  let d ← pick fits
  let guard ← genGuard pool d
  let name := typeName ty
  -- `-1` in each element of the type.
  let minus : Nat := if ty == f16 then 0xbc00 else if ty == f16x2 then 0xbc00bc00
    else if ty == bf16 then 0xbf80 else 0xbf80bf80
  let bits := if ty.width == 16 then "b16" else "b32"
  return [ins "mov" [bits] [n.atom, .imm (.int minus)],
          ins "mul" ["rn", name] [n.atom, b.atom, n.atom],
          ins "mul" ["rn", name] [n.atom, a.atom, n.atom],
          ins "mul" [name] [t.atom, a.atom, b.atom],
          ins "add" [name]
            (if ← chance 1 2 then [d.atom, t.atom, n.atom] else [d.atom, n.atom, t.atom]) guard] ++
    (if t.atom != d.atom || guard.isSome then
       [ins "mov" [bits] [t.atom, .imm (.int 0x3c00)]] else [])

/-- A half-precision `sub` (9.7.4.2), as `genAddHalf`: `.f16` or `.bf16` on 16-bit
registers, `.f16x2` or `.bf16x2` on 32-bit ones and on the components of the vector
register, with `.rn` or without, and for the `.f16` types `.ftz` one time in two and `.sat`
one time in two. A component as destination gets no guard and no `.sat`: those forms are
not defined (`docs/deviations.md`, D1 and D2). One time in six the second source is the
first, `x - x`. Where an element is a NaN the harness answers the oracle with the NaN of
the device (`halfWord`); without `.rn` the result is logged, as for `add`. -/
def genSubHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let brain := t == bf16 || t == bf16x2
  let rn ← chance 1 2
  let ftz ← if brain then pure false else chance 1 2
  let sat ← if brain || isComponent dst then pure false else chance 1 2
  let mods := (if rn then ["rn"] else []) ++ (if ftz then ["ftz"] else []) ++
    (if sat then ["sat"] else []) ++ [typeName t]
  let a ← pick fits
  let b ← if ← chance 1 6 then pure a else pick fits
  return [ins "sub" mods [dst.atom, a.atom, b.atom] (← genGuard pool dst)]

/-- A half-precision product and the rounded product of the same two registers, subtracted
without `.rn`: `t = a * b` without it, `n = a * b` with it, and `sub d, t, n` or
`sub d, n, t`. Not fused it is zero; fused on the side of `t` it is what rounding the
product lost, or its negative, in each element (`scripts/probes/sub-half-fusion.py`). -/
def genMulSubHalf (pool : Pool) : Gen (List Stmt) := do
  let ty ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => ty.accepts p.type && !isComponent p
  let a ← pick fits
  let b ← pick fits
  let free := fits.filter fun p => p.atom != a.atom && p.atom != b.atom
  if free.isEmpty then return [← genMov pool]
  let n ← pick free
  let t ← pick (fits.filter fun p => p.atom != n.atom)
  let d ← pick fits
  let guard ← genGuard pool d
  let name := typeName ty
  let bits := if ty.width == 16 then "b16" else "b32"
  return [ins "mul" ["rn", name] [n.atom, a.atom, b.atom],
          ins "mul" [name] [t.atom, a.atom, b.atom],
          ins "sub" [name]
            (if ← chance 1 2 then [d.atom, t.atom, n.atom] else [d.atom, n.atom, t.atom]) guard] ++
    (if t.atom != d.atom || guard.isSome then
       [ins "mov" [bits] [t.atom, .imm (.int 0x3c00)]] else [])

/-- A reciprocal: `rcp.approx{.ftz}.f32`, `rcp.rnd{.ftz}.f32` or `rcp.rnd.f64`. The operands
are registers of the type or of the bit-size type of its size, with `.f32` also components of
the vector register, as the source and as the destination; a source is a constant one time in
four. A component as destination gets no guard: under a guard it is not defined
(`docs/deviations.md`, D1). `.f64` gets no component: `ptxas` takes none in
`rcp.{rz,rm,rp}.f64`, and the NaN of `rcp.rn.f64` depends on the operand. The approximate
form has a set of results in the model; which of them the device computed is read from its
log (`withLog`), so nothing is replaced. After a rounded form with a register as destination
come the two instructions that replace a NaN, as for `genAddFloat`; in a component the harness
answers the oracle with the device's NaN, `0x7fffffff` (`scripts/probes/rcp.py`). -/
def genRcp (pool : Pool) : Gen (List Stmt) := do
  let approx ← chance 1 2
  let t ← if approx then pure f32 else pick [f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ← if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let ftz ← if t == f32 then chance 1 2 else pure false
  let mode ← if approx then pure "approx" else pick ["rn", "rz", "rm", "rp"]
  let mods := [mode] ++ (if ftz then ["ftz"] else []) ++ [typeName t]
  let rcp := ins "rcp" mods [dst.atom, src] (← genGuard pool dst)
  if approx || isComponent dst then return [rcp]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [rcp, ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- A floating-point `div`: `div.approx{.ftz}.f32` or `div.full{.ftz}.f32` (one time in two),
or `div.rnd{.ftz}.f32` or `div.rnd.f64`. The approximate forms have a set of results in the
model; which of them the device computed is read from its log (`withLog`), so nothing is
replaced. The operands are registers of the type or of the bit-size type of its size; with
`.f32` also components of the vector register, as sources and as destination, but not with
`.rz`, `.rm` or `.rp`, where `ptxas` takes none; a source is a constant one time in four
(`genImm`: zeros, infinities, NaNs, subnormal numbers and the ends of the format among
them). A component as destination gets no guard (`docs/deviations.md`, D1). After a
rounded form with a register as destination come the two instructions that replace a NaN,
as for `genAddFloat`; for one written to a component the harness answers the oracle with
the device's single-precision NaN, `0x7fffffff` (`scripts/probes/div-float.py`). -/
def genDivFloat (pool : Pool) : Gen (List Stmt) := do
  let mode ← pick ["approx", "approx", "full", "full", "rn", "rz", "rm", "rp"]
  let approx := mode == "approx" || mode == "full"
  let t ← if approx then pure f32 else pick [f32, f32, f64]
  let directed := mode == "rz" || mode == "rm" || mode == "rp"
  let fits := pool.places.filter fun p =>
    t.accepts p.type && (!isComponent p || (t == f32 && !directed))
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let dst ← pick fits
  let ftz ← if t == f32 then chance 1 2 else pure false
  let mods := [mode] ++ (if ftz then ["ftz"] else []) ++ [typeName t]
  let instr := ins "div" mods [dst.atom, ← operand, ← operand] (← genGuard pool dst)
  if approx || isComponent dst then return [instr]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [instr, ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- A square root: `sqrt.approx{.ftz}.f32`, `sqrt.rnd{.ftz}.f32` or `sqrt.rnd.f64`. The
operands are registers of the type or of the bit-size type of its size, with `.f32` also
components of the vector register, as the source and as the destination; a source is a
constant one time in four. A component as destination gets no guard: under a guard it is not
defined (`docs/deviations.md`, D1). `.f64` gets no component: `ptxas` takes none in
`sqrt.{rz,rm,rp}.f64`. The approximate form has a set of results in the model; which of them
the device computed is read from its log (`withLog`), so nothing is replaced. After a
rounded form with a register as destination come the two instructions that replace a NaN,
as for `genAddFloat`; in a component the harness answers the oracle with the device's NaN,
`0x7fffffff` (`scripts/probes/sqrt.py`). -/
def genSqrt (pool : Pool) : Gen (List Stmt) := do
  let approx ← chance 1 3
  let t ← if approx then pure f32 else pick [f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ← if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let ftz ← if t == f32 then chance 1 2 else pure false
  let mode ← if approx then pure "approx" else pick ["rn", "rz", "rm", "rp"]
  let mods := [mode] ++ (if ftz then ["ftz"] else []) ++ [typeName t]
  let instr := ins "sqrt" mods [dst.atom, src] (← genGuard pool dst)
  if approx || isComponent dst then return [instr]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [instr, ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- Floating-point `abs` (9.7.3.9): `abs{.ftz}.f32` or `abs.f64`. The operands are registers
of the type or of the bit-size type of its size, with `.f32` also components of the vector
register, as the source and as the destination; one time in six the destination is the
source, and a source is a constant one time in four, but not with a component as
destination. A component as destination gets no guard: under a guard it is not defined
(`docs/deviations.md`, D1).

A single-precision NaN result in a register is replaced at once by a fixed NaN, as for
`genAddFloat`: where the operand is a constant the assembler computes another NaN than the
device, `0x7fffffff`, which is what the harness answers for the NaN in a component
(`scripts/probes/abs-float.py`). `abs.f64` gets no NaN: the model gives it no meaning there
(D21). So a NaN in its source register is replaced by `-1.5` just before (`setp.nan` and a
guarded `mov`), and a NaN constant by `-1.5`. -/
def genAbsFloat (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f32, f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type && (t == f32 || !isComponent p)
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let ftz ← if t == f32 then chance 1 2 else pure false
  let mods := (if ftz then ["ftz"] else []) ++ [typeName t]
  let minus : ConstExpr := .f64Bits 0xbff8000000000000
  let src : Atom ←
    if ← chance 1 6 then pure dst.atom
    else if !isComponent dst && (← chance 1 4) then
      match ← genImm t with
      | .f64Bits b =>
        pure (.imm (if t == f64 && FloatFormat.binary64.isNaNCode b.toNat then minus else .f64Bits b))
      | c => pure (.imm c)
    else (·.atom) <$> pick fits
  let instr := ins "abs" mods [dst.atom, src] (← genGuard pool dst)
  if t == f64 then
    match src with
    | .imm _ => return [instr]
    | _ =>
      return [ins "setp" ["nan", "f64"] [.ident nanPred, src, src],
              ins "mov" ["f64"] [src, .imm minus] (some { pred := nanPred }), instr]
  if isComponent dst then return [instr]
  return [instr, ins "setp" ["nan", "f32"] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" ["f32"] [dst.atom, .imm (.f32Bits 0x7fc00000)] (some { pred := nanPred })]

/-- Half-precision `abs` (9.7.4.6): `.f16` or `.bf16` on 16-bit registers, `.f16x2` or
`.bf16x2` on 32-bit ones and on the components of the vector register, as the source and as
the destination, and for the `.f16` types `.ftz` one time in two. A component as destination
gets no guard (`docs/deviations.md`, D1). One time in six the source is the destination. The
operands are whatever bits the registers hold, so NaNs, infinities and subnormal numbers come
up in one element or in both. Nothing is replaced afterwards: where an element is a NaN the
harness answers the oracle with the NaN of the device, `0x7fff` (`scripts/probes/abs-half.py`),
and the comparison is bit for bit. -/
def genAbsHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let ftz ← if t == bf16 || t == bf16x2 then pure false else chance 1 2
  let a ← if ← chance 1 6 then pure dst else pick fits
  return [ins "abs" ((if ftz then ["ftz"] else []) ++ [typeName t]) [dst.atom, a.atom]
    (← genGuard pool dst)]

/-- Half-precision `tanh` (9.7.4.9): `tanh.approx` with `.f16` or `.bf16` on 16-bit registers,
`.f16x2` or `.bf16x2` on 32-bit ones and on the components of the vector register, as the
source and as the destination. A component as destination gets no guard
(`docs/deviations.md`, D1). One time in six the source is the destination. The operands are
whatever bits the registers hold. The model has a set of results; which of them the device
computed is read from its log (`withLog`), so nothing is replaced afterwards.

The model does not define `.bf16` and `.bf16x2` for an element `±0x3f3f`, where the device is
outside the bound (D34). So before a `.bf16` form an element of the source that is `±0x3f3f`
is made `±0x3f3e` (one unit lower in magnitude): with `setp` and a guarded `xor` on the `.b16`
register, and for `.bf16x2` element by element, through another 32-bit place of the pool
that the `tanh` does not read (it is overwritten; nothing depends on it). -/
def genTanhHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let a ← if ← chance 1 6 then pure dst else pick fits
  let instr := ins "tanh" ["approx", typeName t] [dst.atom, a.atom] (← genGuard pool dst)
  let p : Atom := .ident nanPred
  if t == bf16 then
    return [0x3f3f, 0xbf3f].flatMap (fun v =>
      [ins "setp" ["eq", "b16"] [p, a.atom, .imm (.int v)],
       ins "xor" ["b16"] [a.atom, a.atom, .imm (.int 1)] (some { pred := nanPred })]) ++ [instr]
  else if t == bf16x2 then
    let free := fits.filter fun q => q.atom != a.atom
    if free.isEmpty then return [← genMov pool]
    let tmp := (← pick free).atom
    let fix (mask one : Nat) : List Stmt :=
      [ins "and" ["b32"] [tmp, a.atom, .imm (.int mask)],
       ins "setp" ["eq", "b32"] [p, tmp, .imm (.int (0x3f3f * one))],
       ins "xor" ["b32"] [tmp, a.atom, .imm (.int one)],
       ins "selp" ["b32"] [a.atom, tmp, a.atom, p]]
    return fix 0x7fff 1 ++ fix 0x7fff0000 0x10000 ++ [instr]
  else return [instr]

/-- Half-precision `ex2` (9.7.4.10): `ex2.approx.f16` and `ex2.approx.ftz.bf16` on 16-bit
registers, `ex2.approx.f16x2` and `ex2.approx.ftz.bf16x2` on 32-bit ones and on the components
of the vector register, as the source and as the destination. A component as destination
gets no guard (`docs/deviations.md`, D1). One time in six the source is the destination. The
section has no constant as an operand, and `ptxas` takes none: the operands are whatever
bits the registers hold. For `.f16` and `.f16x2` an `abs` of the source comes first: a
negative operand whose `2^x` is below the smallest normal number is not defined (D36), and
the probe has every one of them. The model has a set of results; which of them the device
computed is read from its log (`withLog`), so nothing is replaced. -/
def genEx2Half (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let a ← if ← chance 1 6 then pure dst else pick fits
  let brain := t == bf16 || t == bf16x2
  let mods := ["approx"] ++ (if brain then ["ftz"] else []) ++ [typeName t]
  let ex2 := ins "ex2" mods [dst.atom, a.atom] (← genGuard pool dst)
  return if brain then [ex2] else [ins "abs" [typeName t] [a.atom, a.atom], ex2]

/-- Floating-point `neg` (9.7.3.10): `neg{.ftz}.f32` and `neg.f64`. The operands are
registers of the type or of the bit-size type of its size, with `.f32` also components of the
vector register, as the source and as the destination; one time in six the source is the
destination. With a register as destination the source is a constant one time in four, and
then come the two instructions that replace a NaN, as for `genAddFloat`: `ptxas` evaluates
`neg` of a constant itself, and which NaN it then writes depends on the constant and on
`.ftz` (`scripts/probes/neg-float.py`). From a register the NaN is the one the device gives at
run time, which the harness answers (`stepOnce`), and nothing is replaced. A component as
destination gets no guard (`docs/deviations.md`, D1) and no constant. -/
def genNegFloat (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let ftz ← if t == f32 then chance 1 2 else pure false
  let constant ← if isComponent dst then pure false else chance 1 4
  let src : Atom ← if constant then .imm <$> genImm t
    else if ← chance 1 6 then pure dst.atom else (·.atom) <$> pick fits
  let instr := ins "neg" ((if ftz then ["ftz"] else []) ++ [typeName t]) [dst.atom, src]
    (← genGuard pool dst)
  if !constant then return [instr]
  let nan : ConstExpr :=
    if t == f64 then .f64Bits 0x7ff8000000000000 else .f32Bits 0x7fc00000
  return [instr, ins "setp" ["nan", typeName t] [.ident nanPred, dst.atom, dst.atom],
          ins "mov" [typeName t] [dst.atom, .imm nan] (some { pred := nanPred })]

/-- Half-precision `neg` (9.7.4.5): `neg{.ftz}.f16` and `neg.bf16` on 16-bit registers,
`neg{.ftz}.f16x2` and `neg.bf16x2` on 32-bit ones and on the components of the vector
register, `.ftz` one time in two for the `.f16` types. A component as destination gets no
guard (`docs/deviations.md`, D1). One time in six the source is the destination. The operand
is whatever bits the register holds, so NaNs, infinities and subnormal numbers come up in
one element or in both. Nothing is replaced afterwards: where an element is a NaN the
harness answers the oracle with the NaN of the device (`halfWord`), and the comparison is
bit for bit. -/
def genNegHalf (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f16, f16x2, bf16, bf16x2]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let ftz ← if t == bf16 || t == bf16x2 then pure false else chance 1 2
  let a ← if ← chance 1 6 then pure dst else pick fits
  return [ins "neg" ((if ftz then ["ftz"] else []) ++ [typeName t]) [dst.atom, a.atom]
    (← genGuard pool dst)]

/-- A reciprocal square root: `rsqrt.approx{.ftz}.f32` or `rsqrt.approx.f64`. The operands
are registers of the type or of the bit-size type of its size, with `.f32` also components of
the vector register (`.v4 .b32`), as the source and as the destination; a source is a constant
one time in four. A component as destination gets no guard: under a guard it is not defined
(`docs/deviations.md`, D1). Every form has a set of results in the model; which of them the
device computed is read from its log (`withLog`), so nothing is replaced. -/
def genRsqrt (pool : Pool) : Gen (List Stmt) := do
  let t ← pick [f32, f64]
  let fits := pool.places.filter fun p => t.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ← if ← chance 1 4 then .imm <$> genImm t else (·.atom) <$> pick fits
  let ftz ← if t == f32 then chance 1 2 else pure false
  let mods := ["approx"] ++ (if ftz then ["ftz"] else []) ++ [typeName t]
  return [ins "rsqrt" mods [dst.atom, src] (← genGuard pool dst)]

/-- The gross reciprocal of 9.7.3.14: `rcp.approx.ftz.f64`. The operands are registers of
`.f64` or `.b64` (the fuzzer's vector register is `.v4 .b32`, so there is no component of
64 bits); a source is a constant one time in four (`0d`). A guard as for any instruction. The
model has a set of results; which of them the device computed is read from its log
(`withLog`, which logs every `rcp.approx`), so nothing is replaced. -/
def genRcpApproxF64 (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f64.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ← if ← chance 1 4 then .imm <$> genImm f64 else (·.atom) <$> pick fits
  return [ins "rcp" ["approx", "ftz", "f64"] [dst.atom, src] (← genGuard pool dst)]

/-- The reciprocal square root of 9.7.3.17: `rsqrt.approx.ftz.f64`. The operands are registers
of `.f64` or `.b64` (the fuzzer's vector register is `.v4 .b32`, so there is no component of
64 bits); a source is a constant one time in four (`0d`). A guard as for any instruction. The
model has a set of results; which of them the device computed is read from its log
(`withLog`, which logs every `rsqrt`), so nothing is replaced. -/
def genRsqrtApproxF64 (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f64.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ← if ← chance 1 4 then .imm <$> genImm f64 else (·.atom) <$> pick fits
  return [ins "rsqrt" ["approx", "ftz", "f64"] [dst.atom, src] (← genGuard pool dst)]

/-- A logarithm: `lg2.approx{.ftz}.f32`. The operands are registers of `.f32` or `.b32` and
components of the vector register, as the source and as the destination; a source is a
constant one time in four, half of these from `genImm` and half a positive number of any
exponent, one in four of them next to 1, where the bound is absolute (a register mostly holds
bits of either sign, and a negative operand gives a NaN). A component as destination gets no
guard: under a guard it is not defined (`docs/deviations.md`, D1). The model has a set of
results; which of them the device computed is read from its log (`withLog`), so nothing is
replaced. -/
def genLg2 (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ←
    if ← chance 1 4 then
      if ← chance 1 2 then .imm <$> genImm f32
      else
        let bits ←
          if ← chance 1 4 then pure (0x3f800000 + (← rand 4097) - 2048)
          else pure ((← rand 255) * 2 ^ 23 + (← rand (2 ^ 23)))
        pure (.imm (.f32Bits (BitVec.ofNat 32 bits)))
    else (·.atom) <$> pick fits
  let mods := ["approx"] ++ (if ← chance 1 2 then ["ftz"] else []) ++ ["f32"]
  return [ins "lg2" mods [dst.atom, src] (← genGuard pool dst)]

/-- An exponential: `ex2.approx{.ftz}.f32`. The operands are registers of `.f32` or `.b32`
and components of the vector register, as the source and as the destination; a source is a
constant one time in four, half of these from `genImm` and half a number between -256 and
256, where `2^a` is neither `+Inf` nor `+0` for most of them (a register mostly holds bits
for which it is one of the two). A component as destination gets no guard: under a guard it
is not defined (`docs/deviations.md`, D1). The model has a set of results; which of them the
device computed is read from its log (`withLog`), so nothing is replaced. -/
def genEx2 (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ←
    if ← chance 1 4 then
      if ← chance 1 2 then .imm <$> genImm f32
      else
        let bits := (← rand 2) * 2 ^ 31 + (100 + (← rand 35)) * 2 ^ 23 + (← rand (2 ^ 23))
        pure (.imm (.f32Bits (BitVec.ofNat 32 bits)))
    else (·.atom) <$> pick fits
  let mods := ["approx"] ++ (if ← chance 1 2 then ["ftz"] else []) ++ ["f32"]
  return [ins "ex2" mods [dst.atom, src] (← genGuard pool dst)]

/-- A sine: `sin.approx{.ftz}.f32` (not `.2pi`, which needs PTX 9.5). The operands are
registers of `.f32` or `.b32` and components of the vector register, as the source and as
the destination; a source is a constant one time in four, half of these from `genImm` and
half a number of magnitude between `2^-27` and `2^9`, most of them within `[-100π, 100π]`,
where the section bounds the error. A component as destination gets no guard: under a guard
it is not defined (`docs/deviations.md`, D1). The model has a set of results; which of them
the device computed is read from its log (`withLog`), so nothing is replaced. -/
def genSin (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ←
    if ← chance 1 4 then
      if ← chance 1 2 then .imm <$> genImm f32
      else
        let bits := (← rand 2) * 2 ^ 31 + (100 + (← rand 36)) * 2 ^ 23 + (← rand (2 ^ 23))
        pure (.imm (.f32Bits (BitVec.ofNat 32 bits)))
    else (·.atom) <$> pick fits
  let mods := ["approx"] ++ (if ← chance 1 2 then ["ftz"] else []) ++ ["f32"]
  return [ins "sin" mods [dst.atom, src] (← genGuard pool dst)]

/-- A cosine: `cos.approx{.ftz}.f32` (not `.2pi`, which needs PTX 9.5), with the operands of
`genSin`: registers of `.f32` or `.b32` and components of the vector register, as the source
and as the destination; a source is a constant one time in four, half of these from `genImm`
and half a number of magnitude between `2^-27` and `2^9`, most of them within `[-100π, 100π]`,
where the section bounds the error. A component as destination gets no guard: under a guard
it is not defined (`docs/deviations.md`, D1). The model has a set of results; which of them
the device computed is read from its log (`withLog`). -/
def genCos (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ←
    if ← chance 1 4 then
      if ← chance 1 2 then .imm <$> genImm f32
      else
        let bits := (← rand 2) * 2 ^ 31 + (100 + (← rand 36)) * 2 ^ 23 + (← rand (2 ^ 23))
        pure (.imm (.f32Bits (BitVec.ofNat 32 bits)))
    else (·.atom) <$> pick fits
  let mods := ["approx"] ++ (if ← chance 1 2 then ["ftz"] else []) ++ ["f32"]
  return [ins "cos" mods [dst.atom, src] (← genGuard pool dst)]

/-- A hyperbolic tangent: `tanh.approx.f32`. The operands are registers of `.f32` or
`.b32` and components of the vector register, as the source and as the destination; a
source is a constant one time in four, half of these from `genImm` and half a number of
either sign with a magnitude from `2^-27` up to below `2^8` (a biased exponent from 100 to
134), which has the small operands, where `tanh a` is next to `a`, those near 1, and those
where it is 1 when rounded. A component as destination
gets no guard: under a guard it is not defined (`docs/deviations.md`, D1). The model has a
set of results; which of them the device computed is read from its log (`withLog`), so
nothing is replaced. -/
def genTanh (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type
  if fits.isEmpty then return [← genMov pool]
  let dst ← pick fits
  let src : Atom ←
    if ← chance 1 4 then
      if ← chance 1 2 then .imm <$> genImm f32
      else
        let bits := (← rand 2) * 2 ^ 31 + (100 + (← rand 35)) * 2 ^ 23 + (← rand (2 ^ 23))
        pure (.imm (.f32Bits (BitVec.ofNat 32 bits)))
    else (·.atom) <$> pick fits
  return [ins "tanh" ["approx", "f32"] [dst.atom, src] (← genGuard pool dst)]

/-- A `mul` and an `add` without rounding modifiers that the assembler can fuse: the
product is a source of the `add`, directly or through a `mov`, and has no other use. For
that the registers that held it are written again afterwards, because the module for the
GPU stores every register at the end, and a product that is also stored is not fused
(`scripts/probes/fusion.py`). The `add` mostly has the `.ftz` of the `mul`; with a
different one the device does not fuse. -/
def genMulAdd (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type && !isComponent p
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> genImm f32
  let t ← pick fits
  let u ← pick fits
  let d ← pick fits
  let ftz ← chance 1 3
  let same ← chance 5 6
  let sat ← chance 1 8
  let flag (b : Bool) : List String := if b then ["ftz"] else []
  let mul := ins "mul" (flag ftz ++ ["f32"]) [t.atom, ← operand, ← operand]
  let via ← chance 1 3
  let src := if via then u else t
  let c ← operand
  let guard ← genGuard pool d
  let add := ins "add" (flag (ftz == same) ++ (if sat then ["sat"] else []) ++ ["f32"])
    (if ← chance 1 2 then [d.atom, src.atom, c] else [d.atom, c, src.atom]) guard
  -- The registers that held the product are written again, unless the `add` has
  -- certainly written one of them: a product, and the NaN it may be, is not to be seen.
  let clear := ([t] ++ (if via then [u] else [])).filter (fun p => p.atom != d.atom || guard.isSome)
    |>.map fun p => ins "mov" ["b32"] [p.atom, .imm (.int 0x3f800000)]
  return [mul] ++ (if via then [ins "mov" ["b32"] [u.atom, t.atom]] else []) ++ [add] ++ clear

/-- A `mul` and a `sub` without rounding modifiers that the assembler can fuse, as
`genMulAdd` has them for `add`: the product is the first source of the `sub` (`a * b - c`)
or the second (`c - a * b`), directly or through a `mov`, and has no other use; the `sub`
mostly has the `.ftz` of the `mul`. With `ptxas -O0` nothing is fused, and the model's
choice is 0; with the optimizer on (`INSTRFUZZ_PTXAS`) the device fuses on either side
(`scripts/probes/fusion.py`), and the model has the three choices. -/
def genMulSub (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type && !isComponent p
  if fits.isEmpty then return [← genMov pool]
  let operand : Gen Atom := do
    if ← chance 3 4 then (·.atom) <$> pick fits else .imm <$> genImm f32
  let t ← pick fits
  let u ← pick fits
  let d ← pick fits
  let ftz ← chance 1 3
  let same ← chance 5 6
  let sat ← chance 1 8
  let flag (b : Bool) : List String := if b then ["ftz"] else []
  let mul := ins "mul" (flag ftz ++ ["f32"]) [t.atom, ← operand, ← operand]
  let via ← chance 1 3
  let src := if via then u else t
  let c ← operand
  let guard ← genGuard pool d
  let sub := ins "sub" (flag (ftz == same) ++ (if sat then ["sat"] else []) ++ ["f32"])
    (if ← chance 1 2 then [d.atom, src.atom, c] else [d.atom, c, src.atom]) guard
  -- The registers that held the product are written again, unless the `sub` has
  -- certainly written one of them, as in `genMulAdd`.
  let clear := ([t] ++ (if via then [u] else [])).filter (fun p => p.atom != d.atom || guard.isSome)
    |>.map fun p => ins "mov" ["b32"] [p.atom, .imm (.int 0x3f800000)]
  return [mul] ++ (if via then [ins "mov" ["b32"] [u.atom, t.atom]] else []) ++ [sub] ++ clear

/-- A product and the negated rounded product of the same two registers, added without
rounding modifiers: `t = a * b` without one, `n = -(a * b)` rounded to nearest, and
`add d, t, n`. Not fused it is zero; fused it is what rounding the product lost. With
operands of random bits a fused and an unfused sum mostly agree, and this is where they
do not. -/
def genMulCancel (pool : Pool) : Gen (List Stmt) := do
  let fits := pool.places.filter fun p => f32.accepts p.type && !isComponent p
  let a ← pick fits
  let b ← pick fits
  let free := fits.filter fun p => p.atom != a.atom && p.atom != b.atom
  if free.isEmpty then return [← genMov pool]
  let n ← pick free
  let t ← pick (fits.filter fun p => p.atom != n.atom)
  let d ← pick fits
  let ftz ← chance 1 4
  let guard ← genGuard pool d
  let flag : List String := if ftz then ["ftz"] else []
  let fix (p : Place) : List Stmt :=
    [ins "setp" ["nan", "f32"] [.ident nanPred, p.atom, p.atom],
     ins "mov" ["f32"] [p.atom, .imm (.f32Bits 0x7fc00000)] (some { pred := nanPred })]
  return [ins "mul" ["rn", "f32"] [n.atom, b.atom, .imm (.f32Bits 0xbf800000)]] ++ fix n ++
    [ins "mul" (["rn"] ++ flag ++ ["f32"]) [n.atom, a.atom, n.atom]] ++ fix n ++
    [ins "mul" (flag ++ ["f32"]) [t.atom, a.atom, b.atom],
     ins "add" (flag ++ ["f32"])
       (if ← chance 1 2 then [d.atom, t.atom, n.atom] else [d.atom, n.atom, t.atom]) guard] ++
    (if t.atom != d.atom || guard.isSome then
       [ins "mov" ["b32"] [t.atom, .imm (.int 0x3f800000)]] else [])

/-! ### `cvta`

A generic address and an address of a state space are addresses, and a program never looks
at an address: the model and the GPU have their memory at other addresses. So `cvta` writes
to registers that are not compared, and the program loads and stores through what it gives:
the bytes are compared. A piece converts the address of a place in one of the areas (the
arrays by name with an offset, the host buffer from the register that holds the pointer the
host passed), and often converts it to the state space and back through a register; or it
converts the address of the kernel parameter `pbuf` and loads the pointer through it. Then
it loads or stores through the generic address, or through the address of the space. -/

/-- The registers `cvta` writes, which are not compared: a generic address, an address of
a state space, and the pointer loaded through the kernel parameter. -/
def cvtaRegs : List String := ["%cv", "%cvs", "%cvb"]

/-- The areas whose addresses `cvta` converts: the variable or the register with the
pointer, how `cvta` may name the space, how `ld` and `st` name it, and whether it can be
written. -/
def cvtaAreas : List (String × List String × String × Bool) :=
  [("g", ["global"], "global", true),
   ("s", ["shared", "shared::cta", "shared::cluster"], "shared", true),
   ("l", ["local"], "local", true), ("c", ["const"], "const", false),
   ("%buf", ["global"], "global", true)]

/-- `name+k`, or `name` for 0. -/
def plus (name : String) (k : Nat) : Atom :=
  if k == 0 then .ident name else .sum name (.int k)

/-- A load into a register, or a store from a register or a constant, of a type that is
loaded and stored, at a place of an area of 64 bytes whose address `reg` holds as the
address of the place at offset `base`, a multiple of 8 below 64. The place is at `base` or
after it: the printer writes a negative offset of a register as `%r-8`, which `ptxas` does
not take. -/
def cvtaAccess (pool : Pool) (space : List String) (reg : String) (base : Nat)
    (writable : Bool) : Gen Stmt := do
  let t ← pick (Instructions.memTypes.filter (· != b128))
  let k := t.width / 8
  let pos := (← rand ((areaBytes - k - base) / k + 1)) * k
  let addr : Operand := .brackets [.atom (plus reg pos)]
  let mods := space ++ [typeName t]
  if writable && (← chance 1 2) then
    let fits := pool.places.filter fun p => t.acceptsWide p.type
    let src : Atom ←
      if !fits.isEmpty && (← chance 2 3) then (·.atom) <$> pick fits else .imm <$> genImm t
    return op "st" mods [addr, .atom src] (← genAnyGuard pool)
  let fits := pool.places.filter fun p =>
    t.acceptsWide p.type && !isComponent p && !(Instructions.Ld.narrowSigned t && p.type == b128)
  if fits.isEmpty then return ← genMov pool
  let dst ← pick fits
  return op "ld" mods [.atom dst.atom, addr] (← genGuard pool dst)

def genCvta (pool : Pool) : Gen (List Stmt) := do
  -- The areas and the parameter are the kernel's.
  if !pool.areas.any (·.name == "%buf") then return [← genMov pool]
  let cv := Atom.ident "%cv"
  let cvs := Atom.ident "%cvs"
  if ← chance 1 6 then
    -- The kernel parameter: its generic address, and the pointer loaded through it. For
    -- `.param` only an address in `pbuf` is defined (the model cannot tell another of the
    -- window from one of a later element of an array parameter). Each converted address is
    -- the one the pointer is loaded through, so that a wrong one shows in what is read:
    -- `pbuf+k` and back by `k`; the round trip through `cvta.to.param`; or the global
    -- address, since the parameter window is global.
    let name ← pick ["param", "param::entry"]
    let first := op "cvta" [name, "u64"] [.atom cv, .atom (.ident "pbuf")]
    let way ← rand 3
    let body : List Stmt ←
      if way == 0 then do
        let k := 1 + (← rand 7)
        pure [op "cvta" [name, "u64"] [.atom cvs, .atom (plus "pbuf" k)],
              op "sub" ["u64"] [.atom cvs, .atom cvs, .atom (.imm (.int k))],
              op "ld" ["u64"] [.atom (.ident "%cvb"), .brackets [.atom cvs]]]
      else if way == 1 then do
        pure [op "cvta" ["to", name, "u64"] [.atom cvs, .atom cv],
              op "cvta" [name, "u64"] [.atom cv, .atom cvs] (← genAnyGuard pool),
              op "ld" ["u64"] [.atom (.ident "%cvb"), .brackets [.atom cv]]]
      else
        pure [op "cvta" ["to", "global", "u64"] [.atom cvs, .atom cv],
              op "ld" ["global", "u64"] [.atom (.ident "%cvb"), .brackets [.atom cvs]]]
    let space ← pick [["global"], []]
    return [first] ++ body ++ [← cvtaAccess pool space "%cvb" 0 true]
  -- The shared array twice: it has three ways of naming its space.
  let (var, names, space, writable) ← pick (cvtaAreas ++ cvtaAreas.filter (·.1 == "s"))
  let name ← pick names
  let k ← rand (areaBytes / 8)
  let base := if var == "%buf" then 0 else 8 * k
  let first : Stmt :=
    if var == "%buf" then
      -- The pointer the host passed, as every compiled kernel converts it.
      op "cvta" ["to", "global", "u64"] [.atom cv, .atom (.ident var)]
    else op "cvta" [name, "u64"] [.atom cv, .atom (plus var base)]
  let round ← chance 2 3
  let back : List Stmt ← if round then
      pure [op "cvta" ["to", name, "u64"] [.atom cvs, .atom cv],
            op "cvta" [name, "u64"] [.atom cv, .atom cvs] (← genAnyGuard pool)]
    else pure []
  let ldName := if name == "shared::cluster" then "shared::cluster" else space
  let named ← chance 1 2
  let access ← if round && named then cvtaAccess pool [ldName] "%cvs" base writable
    else cvtaAccess pool [] "%cv" base writable
  return [first] ++ back ++ [access]

/-! ### `isspacep`

The question is asked of an address the program forms, in `%cv`, which is not compared:
the generic address of a place in one of the arrays (`g`, `c`, `l` and `s`, by each name of
its space), of the kernel parameter `pbuf` plus an offset inside it, or the pointer the
host passed. Any of the eight spellings is asked of any of these, so the answer is 1 for
some and 0 for others. The predicate is then used: `selp` writes one of two different
constants to a 32-bit register, so that a wrong answer shows in what the harness compares. A
source of 32 bits is not generated: the windows of the model lie below `2^32`, those of the
device above, so the low 32 bits of an address are in a window in the one and not in the
other (`scripts/probes/isspacep.py` runs them). -/

def isspacepSpaces : List String :=
  ["const", "global", "local", "shared", "shared::cta", "shared::cluster", "param",
   "param::entry"]

def genIsspacep (pool : Pool) : Gen (List Stmt) := do
  if !pool.areas.any (·.name == "%buf") || pool.preds.isEmpty then return [← genMov pool]
  let cv := Atom.ident "%cv"
  let k ← rand 8
  let first : Stmt ← do
    match ← rand 6 with
    | 0 => pure (op "cvta" ["global", "u64"] [.atom cv, .atom (plus "g" (8 * k))])
    | 1 => pure (op "cvta" ["const", "u64"] [.atom cv, .atom (plus "c" (8 * k))])
    | 2 => pure (op "cvta" ["local", "u64"] [.atom cv, .atom (plus "l" (8 * k))])
    | 3 => pure (op "cvta" [← pick ["shared", "shared::cta", "shared::cluster"], "u64"]
                  [.atom cv, .atom (plus "s" (8 * k))])
    | 4 => pure (op "cvta" [← pick ["param", "param::entry"], "u64"] [.atom cv, .atom (plus "pbuf" k)])
    | _ => pure (op "cvta" ["to", "global", "u64"] [.atom cv, .atom (.ident "%buf")])
  let sp ← pick isspacepSpaces
  let p ← pick pool.preds
  let fits := pool.places.filter fun q => u32.accepts q.type
  if fits.isEmpty then return [first, ← genMov pool]
  let d ← pick fits
  let a ← rand (2 ^ 31)
  return [first, op "isspacep" [sp] [.atom p.atom, .atom cv] (← genAnyGuard pool),
          ins "selp" ["u32"] [d.atom, .imm (.int a), .imm (.int (a + 1 + 2 ^ 31)), p.atom]]

/-! ### `createpolicy`

The result is "an opaque 64-bit register": the model gives its bits no meaning, and its
oracle is answered with what the device wrote, which the module for the GPU logs
(`isLogged`). So the programs show that the rest of a program agrees whatever the bits are,
not that the bits are right. The destination is a 64-bit register of an integer or bit
type, compared at the end like any other.

Not generated: what the section makes undefined. The address of `.range` without `.global`
is `g` or the host buffer, both of global memory, with an offset; with `.global` it is
also any 64-bit register (the section has no rule for its value there). The sizes are
constants with `primary-size` not above `total-size`, a 32-bit register with 0 before it
or `0xffffffff` after it, or one register twice. A fraction in a register is put there
first, a value in (0.0, 1.0]; a constant one is such a value too. The access property of
`.cvt` is any 64-bit register. -/

def createpolicyPrimaries : List String :=
  ["L2::evict_last", "L2::evict_normal", "L2::evict_first", "L2::evict_unchanged"]

def genCreatepolicy (pool : Pool) : Gen (List Stmt) := do
  let dsts := pool.places.filter fun p => u64.accepts p.type && !isComponent p
  let words := pool.places.filter fun p => u32.accepts p.type && !isComponent p
  let fracs := pool.places.filter fun p => f32.accepts p.type && !isComponent p
  if dsts.isEmpty || words.isEmpty || fracs.isEmpty then return [← genMov pool]
  let d ← pick dsts
  let guard ← genGuard pool d
  let prios : List String ← do
    let p ← pick createpolicyPrimaries
    match ← rand 3 with
    | 0 => pure [p]
    | 1 => pure [p, "L2::evict_first"]
    | _ => pure [p, "L2::evict_unchanged"]
  -- A fraction in (0.0, 1.0], as its bits: 1.0, a half, or any of them.
  let fracBits : Gen Nat := do
    match ← rand 4 with
    | 0 => pure 0x3F800000
    | 1 => pure 0x3F000000
    | 2 => pure 1
    | _ => pure (1 + (← rand 0x3F800000))
  match ← rand 4 with
  | 0 | 1 =>
    let global ← chance 1 2
    let k := 8 * (← rand 8)
    let hasBuf := pool.areas.any (·.name == "%buf")
    let addr : Operand ← do
      match ← rand 3 with
      | 0 => pure (at_ "g" k)
      | 1 => if hasBuf then pure (at_ "%buf" k) else pure (at_ "g" k)
      | _ =>
        if global then pure (.brackets [.atom (← pick dsts).atom])
        else pure (at_ "g" k)
    let sizes : List Atom ← do
      let w := (← pick words).atom
      match ← rand 4 with
      | 0 =>
        let t ← if ← chance 1 2 then pick [0, 1, 128, 0x200000, 0xffffffff] else rand (2 ^ 32)
        pure [.imm (.int (← rand (t + 1))), .imm (.int t)]
      | 1 => pure [.imm (.int 0), w]
      | 2 => pure [w, .imm (.int 0xffffffff)]
      | _ => pure [w, w]
    return [op "createpolicy" (["range"] ++ (if global then ["global"] else []) ++ prios ++ ["b64"])
      ([.atom d.atom, addr] ++ sizes.map .atom) guard]
  | 2 =>
    let mods := ["fractional"] ++ prios ++ ["b64"]
    match ← rand 3 with
    | 0 => return [ins "createpolicy" mods [d.atom] guard]
    | 1 => return [ins "createpolicy" mods [d.atom, .imm (.f32Bits (BitVec.ofNat 32 (← fracBits)))] guard]
    | _ =>
      let f ← pick fracs
      return [ins "mov" ["b32"] [f.atom, .imm (.f32Bits (BitVec.ofNat 32 (← fracBits)))],
              ins "createpolicy" mods [d.atom, f.atom] guard]
  | _ => return [ins "createpolicy" ["cvt", "L2", "b64"] [d.atom, (← pick dsts).atom] guard]

/-- `nanosleep` (9.7.21.2): the delay `t` is a register of `.u32`, `.s32` or `.b32`, a
component of the vector register among them, or one time in three an integer constant: one
time in four any of `genInt`, of which the instruction reads the low 32 bits, and otherwise
one of the edges of the section (0, 1000000, the longest sleep, the values above it) or a
small delay. A guard one time in four. The model reads `t` and goes on; nothing else
changes, and the program shows that the device leaves every register and the memory so.
A register holds what the program put there, so a sleep may be a millisecond, the longest
there is: the programs stay short. -/
def genNanosleep (pool : Pool) : Gen Stmt := do
  let fits := pool.places.filter fun p => Instructions.Nanosleep.type.accepts p.type
  let t ← if !fits.isEmpty && (← chance 2 3) then (·.atom) <$> pick fits
          else if ← chance 1 4 then .imm <$> genInt
          else (fun k => .imm (.int k)) <$> pick [0, 1, 42, 1000, 1000000, 1000001, 0xffffffff]
  return ins "nanosleep" ["u32"] [t] (← genAnyGuard pool)

/-- `pmevent` (9.7.21.3): the event, a constant from 0 to 15, half the time an edge of the
range (0 or 15); or `.mask` with a constant of 16 bits, half the time one of `0` (no event),
`1`, `0x8000` and `0xffff`. A guard one time in four. It writes nothing, so a program with it
ends as without it. -/
def genPmevent (pool : Pool) : Gen Stmt := do
  if ← chance 1 2 then
    let k ← if ← chance 1 2 then pick [0, 15] else rand 16
    return ins "pmevent" [] [.imm (.int k)] (← genAnyGuard pool)
  else
    let m ← if ← chance 1 2 then pick [0, 1, 0x8000, 0xffff] else rand 0x10000
    return ins "pmevent" ["mask"] [.imm (.int m)] (← genAnyGuard pool)

/-- `trap` (9.7.21.4), under a guard that does not hold, plain or negated: the guard's
predicate is set just before by comparing a register with itself (`setp.ne` for a plain
guard, `setp.eq` for a negated one). A `trap` that is executed ends the launch, and there
is then no state to compare. -/
def genTrap (pool : Pool) : Gen (List Stmt) := do
  let p ← pick pool.preds
  let fits := pool.places.filter fun q => u32.accepts q.type
  if fits.isEmpty then return [← genMov pool]
  let a ← pick fits
  let negated ← chance 1 2
  return [ins "setp" [if negated then "eq" else "ne", "u32"] [p.atom, a.atom, a.atom],
          ins "trap" [] [] (some { pred := guardName p, negated })]

/-- `griddepcontrol` (9.7.15.14): `.launch_dependents` or `.wait`, half the time each; a guard
one time in four. The programs are a launch of one grid, with no prerequisite grid and no
dependent grid, the case the model covers: the instruction writes nothing, and a program with
it ends as without it. -/
def genGriddepcontrol (pool : Pool) : Gen Stmt := do
  return ins "griddepcontrol" [← pick ["launch_dependents", "wait"]] [] (← genAnyGuard pool)

/-- `activemask` (9.7.15.12): the one form, `.b32`. The destination is a register of a type
`.b32` takes (`.b32`, `.u32`, `.s32`, `.f32` here) or a component of the vector register,
with a guard one time in four where it is a register. Which threads are active together is
not in the model: the mask is an answer of the oracle, held to the bit of the thread itself
and to the lanes of threads that are there and have not exited (`Interp.activeOk`). So the
result is logged as an approximate one is (`isLogged`), and the model is run with the
device's mask (`stepOnce`): what a program shows is that the device's mask is one the model
allows, and that the program agrees with that mask. On the device the program is run by one
thread, lane 13 of a warp of fifteen; the other threads have branched to the end. -/
def genActivemask (pool : Pool) : Gen (List Stmt) := do
  let dsts := pool.places.filter fun p => b32.accepts p.type
  let dst ← pick dsts
  return [ins "activemask" ["b32"] [dst.atom] (← genGuard pool dst)]

/-- **The generators of an instruction that is not a branch**, each with its name and its
weight: how often it is chosen among the others. To add an instruction to the fuzzer,
write its generator and add one line here, at the end; nothing else of the choice
changes. The name is what a focus names. -/
def simples : List (String × Nat × (Pool → Gen (List Stmt))) :=
  let one (g : Pool → Gen Stmt) : Pool → Gen (List Stmt) := fun p => do return [← g p]
  [ ("mov", 1, one genMov), ("add", 1, one genAdd), ("ld", 1, one genLd),
    ("st", 1, one genSt), ("setp", 1, one genSetp), ("set", 2, one genSet),
    ("fma", 1, genFma), ("addFloat", 2, genAddFloat), ("addMixed", 1, genAddMixed),
    ("rcp", 1, genRcp), ("mul", 1, genMul), ("mulAdd", 1, genMulAdd),
    ("mulCancel", 1, genMulCancel),
    ("addHalf", 1, genAddHalf), ("mulHalf", 1, genMulHalf),
    ("mulAddHalf", 1, genMulAddHalf), ("mulCancelHalf", 1, genMulCancelHalf),
    ("cvt", 2, one genCvt),
    ("cvtPack", 2, genCvtPack),
    ("szext", 2, genSzext),
    ("sub", 2, one genSub),
    ("and", 2, one genAnd),
    ("or", 2, one genOr),
    ("xor", 2, one genXor),
    ("not", 2, one genNot),
    ("cnot", 2, genCnot),
    ("lop3", 2, one genLop3),
    ("shf", 2, one genShf),
    ("shl", 2, genShl),
    ("shr", 2, genShr),
    ("mulInt", 2, one genMulInt),
    ("madInt", 2, one genMadInt),
    ("mul24", 2, genMul24),
    ("mad24", 2, genMad24),
    ("sad", 2, one genSad),
    ("divInt", 2, genDivInt),
    ("remInt", 2, genRemInt),
    ("absInt", 2, one genAbsInt),
    ("neg", 2, one genNeg),
    ("minInt", 2, one genMinInt),
    ("maxInt", 2, one genMaxInt),
    ("selp", 2, one genSelp),
    ("popc", 2, one genPopc),
    ("clz", 2, genClz),
    ("bfind", 2, genBfind),
    ("bfe", 2, genBfe),
    ("sqrt", 2, genSqrt),
    ("subFloat", 2, genSubFloat),
    ("mulSub", 1, genMulSub),
    ("divFloat", 2, genDivFloat),
    ("maxFloat", 2, genMaxFloat),
    ("testp", 2, one genTestp),
    ("minFloat", 2, genMinFloat),
    ("negFloat", 2, genNegFloat),
    ("absFloat", 2, genAbsFloat),
    ("rsqrt", 2, genRsqrt),
    ("ex2", 2, genEx2),
    ("copysign", 2, one genCopySign),
    ("madFloat", 2, genMadFloat),
    ("lg2", 2, genLg2),
    ("tanh", 2, genTanh),
    ("cvta", 2, genCvta),
    ("sin", 2, genSin),
    ("cos", 2, genCos),
    ("movAddr", 2, genMovAddr),
    ("bfi", 2, genBfi),
    ("bmsk", 2, genBmsk),
    ("prmt", 2, one genPrmt),
    ("ldAddr32", 2, genAddr32),
    ("stAddr32", 2, genStAddr32),
    ("slct", 2, one genSlct),
    ("subHalf", 1, genSubHalf), ("mulSubHalf", 1, genMulSubHalf),
    ("brev", 2, genBrev),
    ("negHalf", 2, genNegHalf),
    ("absHalf", 2, genAbsHalf),
    ("minHalf", 2, genMinHalf),
    ("maxHalf", 2, genMaxHalf),
    ("fmaHalf", 2, genFmaHalf),
    ("rcpApproxF64", 2, genRcpApproxF64),
    ("rsqrtApproxF64", 2, genRsqrtApproxF64),
    ("isspacep", 2, genIsspacep),
    ("tanhHalf", 2, genTanhHalf),
    ("ex2Half", 2, genEx2Half),
    ("fns", 2, genFns),
    ("dp4a", 2, one genDp4a),
    ("dp2a", 2, one genDp2a),
    ("vadd", 2, genVadd),
    ("addCc", 2, genAddCc),
    ("addc", 2, genAddc),
    ("subCc", 2, genSubCc),
    ("madCc", 2, genMadCc),
    ("setpHalf", 2, one genSetpHalf),
    ("subMixed", 1, genSubMixed),
    ("setHalf", 2, one genSetHalf),
    ("createpolicy", 2, genCreatepolicy),
    ("nanosleep", 2, one genNanosleep),
    ("pmevent", 2, one genPmevent),
    ("fmaMixed", 2, genFmaMixed),
    ("trap", 2, genTrap),
    ("griddepcontrol", 2, one genGriddepcontrol),
    ("activemask", 2, genActivemask) ]

/-- An instruction that is not a branch, with what belongs to it: one of `simples`, by
weight. With a focus, the generators it names are chosen about as often as all the
others together: the gate of a unit runs the fuzzer so, and its programs then have the
unit's instruction however many instructions the fuzzer has. -/
def genSimple (pool : Pool) : Gen (List Stmt) := do
  let focus ← read
  let inFocus := (simples.filter (focus.contains ·.1)).foldl (· + ·.2.1) 0
  let others := (simples.filter (!focus.contains ·.1)).foldl (· + ·.2.1) 0
  let boost := if inFocus == 0 then 1 else max 1 (others / inFocus)
  let weighted := simples.map fun (name, w, g) => ((if focus.contains name then w * boost else w), g)
  let rec go : List (Nat × (Pool → Gen (List Stmt))) → Nat → Gen (List Stmt)
    | [], _ => pure []
    | (w, g) :: rest, k => if k < w then g pool else go rest (k - w)
  go weighted (← rand (weighted.foldl (· + ·.1) 0))

def genSimples (pool : Pool) : Gen (List Stmt) := do
  let mut out := []
  for _ in List.range (1 + (← rand 3)) do out := out ++ (← genSimple pool)
  return out

/-- A branch over one to three instructions to the label `name`: under a guard, plain, or
with `.uni` (which goes without a guard only). -/
def genSkip (name : String) : Gen (List Stmt) := do
  let k ← rand 4
  let guard : Option Guard ←
    if k < 2 then pure (some { pred := guardName (← pick kernelPool.preds), negated := ← chance 1 2 })
    else pure none
  return [ins "bra" (if k == 3 then ["uni"] else []) [.ident name] guard] ++ (← genSimples kernelPool) ++
    [.label name]

/-- The counter of the loops and its predicate; no other instruction writes them. -/
def counter : String := "%cnt"
def looping : String := "%lp"

/-- A loop to the label `name` that runs one to three times. -/
def genLoop (name : String) : Gen (List Stmt) := do
  let times := 1 + (← rand 3)
  return [ins "mov" ["u32"] [.ident counter, .imm (.int times)], .label name] ++ (← genSimples kernelPool) ++
    [ins "add" ["u32"] [.ident counter, .ident counter, .imm (.un .neg (.int 1))],
     ins "setp" ["ne", "u32"] [.ident looping, .ident counter, .imm (.int 0)],
     ins "bra" [] [.ident name] (some { pred := looping })]

/-! ## Device functions and calls -/

/-- A `.param` variable the kernel declares to pass an argument or receive a result. -/
def callVar (t : DataType) (name : String) (dims : List (Option Nat) := [])
    (align : Option Nat := none) : VarDecl :=
  { space := .param, align, type := .data ⟨t, 1⟩, name, dims }

/-- The `.param` variables of the kernel: `pa` and `pr` (`.u32`) for the second function,
`xa` (16 bytes) and `xr` (8 bytes), aligned to 8, for the third. -/
def callVars : List VarDecl :=
  [callVar u32 "pa", callVar u32 "pr", callVar b8 "xa" [some 16] (some 8),
   callVar b8 "xr" [some 8] (some 8)]

def regDecl (t : DataType) (n : String) : VarDecl := { space := .reg, type := .data ⟨t, 1⟩, name := n }

/-- `[name+off]` in parameter memory. -/
def ldParam (t : DataType) (dst : Atom) (name : String) (off : Nat := 0) : Stmt :=
  op "ld" ["param", typeName t] [.atom dst, at_ name off]

def stParam (t : DataType) (name : String) (src : Atom) (off : Nat := 0) : Stmt :=
  op "st" ["param", typeName t] [at_ name off, .atom src]

/-- A device function of one of three kinds, with a random body:

* `f0`: `.func (.reg .u32 %res) f0 (.reg .u32 %a, .reg .u64 %b)`, registers only;
* `f1`: `.func (.param .u32 res) f1 (.param .u32 a, .reg .u32 %b)`, a value in memory;
* `f2`: `.func (.param .align 8 .b8 res[8]) f2 (.param .align 8 .b8 a[16])`, arrays.

It first moves its parameters into registers and gives the other registers a value, then
runs a few random instructions on its registers and the arrays of the module, and at the
end sets its return value. -/
def genCallee (kind : Nat) : Gen Function := do
  let pre : List Stmt :=
    if kind == 0 then
      [ins "mov" ["u32"] [.ident "%t0", .ident "%a"], ins "mov" ["u64"] [.ident "%w0", .ident "%b"]]
    else if kind == 1 then
      [ldParam u32 (.ident "%t0") "a", ins "mov" ["u32"] [.ident "%t1", .ident "%b"]]
    else
      [ldParam u32 (.ident "%t0") "a", ldParam u32 (.ident "%t1") "a" 4,
       ldParam u64 (.ident "%w0") "a" 8]
  let set : List String :=
    if kind == 0 then ["%t0", "%w0"] else if kind == 1 then ["%t0", "%t1"]
    else ["%t0", "%t1", "%w0"]
  let mut body := calleeRegs.map (fun (n, t) => Stmt.decl (regDecl t n)) ++
    [.decl (regDecl pred nanPred)] ++ pre
  for (n, t) in calleeRegs do
    if !set.contains n then
      body := body ++ [ins "mov" [typeName t] [.ident n, .imm (← genImm t)]]
  for _ in List.range (2 + (← rand 5)) do
    body := body ++ (← genSimple calleePool)
  let post : List Stmt :=
    if kind == 0 then [ins "add" ["u32"] [.ident "%res", .ident "%t0", .ident "%t1"]]
    else if kind == 1 then [stParam u32 "res" (.ident "%t0")]
    else [stParam u64 "res" (.ident "%w0")]
  let (ret, params) : List VarDecl × List VarDecl :=
    if kind == 0 then ([regDecl u32 "%res"], [regDecl u32 "%a", regDecl u64 "%b"])
    else if kind == 1 then ([callVar u32 "res"], [callVar u32 "a", regDecl u32 "%b"])
    else ([callVar b8 "res" [some 8] (some 8)], [callVar b8 "a" [some 16] (some 8)])
  return { kind := .func, name := s!"f{kind}", ret, params,
           body := some (body ++ post ++ [ins "ret" [] []]) }

/-- The three device functions of a program. -/
def genCallees : Gen (List Function) := do
  return [← genCallee 0, ← genCallee 1, ← genCallee 2]

/-- A call of one of the three functions from the kernel. An argument is a register, a
constant, or a `.param` variable that is stored directly before the call; a result goes to
a register, or to a `.param` variable that is loaded directly after the call. A call with
registers only is sometimes under a guard, or has `.uni`. -/
def genCall : Gen (List Stmt) := do
  let scalars (t : DataType) : List Place :=
    places.filter fun p => t.accepts p.type && !isComponent p
  -- A constant argument is a number the type of the parameter has (7.1): for these
  -- unsigned parameters, one that is not negative and below `2^width`. (`ptxas` takes
  -- any constant and cuts it; the model follows the spec.)
  let value (t : DataType) : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick (scalars t)
    else
      let w := min t.width 63
      let n ← if ← chance 1 2 then pick (edges.filter (· < 2 ^ w)) else rand (2 ^ w)
      return .imm (.int n)
  -- `st.param` from a register wider than the type is not defined (docs/deviations.md, D6).
  let stored (t : DataType) : Gen Atom := do
    if ← chance 2 3 then (·.atom) <$> pick (places.filter fun p => t.accepts p.type)
    else .imm <$> genInt
  let loaded (t : DataType) : Gen Atom :=
    (·.atom) <$> pick (places.filter fun p => t.acceptsWide p.type && !isComponent p)
  let callOf (name : String) (rets args : List Atom) (guard : Option Guard) (uni : Bool) : Stmt :=
    .instr { guard, opcode := "call", mods := if uni then ["uni"] else [],
             operands := [.parens rets, .atom (.ident name), .parens args] }
  let kind ← rand 3
  if kind == 0 then
    let guard ← genAnyGuard kernelPool
    let uni ← if guard.isNone then chance 1 3 else pure false
    return [callOf "f0" [(← pick (scalars u32)).atom] [← value u32, ← value u64] guard uni]
  else if kind == 1 then
    let viaVar ← chance 1 2
    let before ← if viaVar then pure [stParam u32 "pa" (← stored u32)] else pure []
    let a : Atom ← if viaVar then pure (.ident "pa") else value u32
    let b ← value u32
    if ← chance 1 2 then
      -- The result through a `.param` variable.
      return before ++ [callOf "f1" [.ident "pr"] [a, b] none (← chance 1 3),
                        ldParam u32 (← loaded u32) "pr"]
    else
      let guard ← genAnyGuard kernelPool
      return before ++ [callOf "f1" [(← pick (scalars u32)).atom] [a, b] guard false]
  else
    return [stParam u64 "xa" (← stored u64), stParam u64 "xa" (← stored u64) 8,
            callOf "f2" [.ident "xr"] [.ident "xa"] none (← chance 1 3),
            ldParam u64 (← loaded u64) "xr"]

/-- Load the address of the host buffer, then give every byte of the writable areas and
every register a value. A `.b128` register is loaded from the constant array, since `mov`
is not defined for that type. -/
def genInit : Gen (List Stmt) := do
  let mut out := [op "ld" ["param", "u64"] [.atom (.ident "%buf"), at_ "pbuf" 0]]
  for a in areas.filter (·.writable) do
    for k in List.range (areaBytes / 8) do
      let v ← rand (2 ^ 63)
      out := out ++ [op "st" [a.space, "u64"] [at_ a.name (8 * k), .atom (.imm (.int v))]]
  for (p, i) in places.zipIdx do
    if p.type == b128 then
      out := out ++ [op "ld" ["const", "b128"] [.atom p.atom, at_ "c" (16 * (i % 4))]]
    else
      out := out ++ [ins "mov" [typeName p.type] [p.atom, .imm (← genImm p.type)]]
  return out

/-- The number of instructions that set everything up. -/
def initLength : Nat := 1 + (areas.filter (·.writable)).length * (areaBytes / 8) + places.length

/-- The statements of a program: the setup, then `n` pieces, each an instruction, a branch
over a few instructions, or a loop. -/
def genProgram (n : Nat) : Gen (List Stmt) := do
  let mut out ← genInit
  for i in List.range n do
    let k ← rand 12
    out := out ++ (← if k < 7 then genSimple kernelPool
                     else if k < 9 then genSkip s!"skip{i}"
                     else if k < 10 then genLoop s!"loop{i}" else genCall)
  return out

/-- The device functions and the statements of the kernel of a program. -/
def generate (seed n : Nat) (focus : List String := []) : List Function × List Stmt :=
  (((do let fns ← genCallees; let prog ← genProgram n; pure (fns, prog) : Gen _).run focus).run
    (mkStdGen seed)).1

/-- The labels the branches of the statements name. -/
def targets (prog : List Stmt) : List String :=
  prog.filterMap fun
    | .instr { opcode := "bra", operands := [.atom (.ident name none)], .. } => some name
    | _ => none

/-- The statements with every label they name: one that was cut off is put at the end, so
that the beginning of a program is a program, with all its branches still going forward. -/
def close (prog : List Stmt) : List Stmt :=
  let defined := prog.filterMap fun
    | .label name => some name
    | _           => none
  prog ++ ((targets prog).eraseDups.filter (!defined.contains ·)).map .label

/-- The number of instructions among the statements. -/
def instrCount (prog : List Stmt) : Nat :=
  (prog.filter fun | .instr _ => true | _ => false).length

/-! ## The two modules -/

def reg (t : DataType) (n : String) (len : Nat := 1) : Stmt :=
  .decl { space := .reg, type := .data ⟨t, len⟩, name := n }

def array (space : StateSpace) (n : String) (init : List InitItem := []) : VarDecl :=
  { space, align := some 16, type := .data ⟨b8, 1⟩, name := n, dims := [some areaBytes], init }

/-- The registers of a program: those that are compared, then `%buf`, the counter of the
loops with its predicate, the predicate of `genFma`, and the two registers of the addresses
`mov` takes. -/
def decls : List Stmt :=
  [.decl (array .local "l")] ++ callVars.map .decl ++ regs.map (fun (n, t) => reg t n) ++
    [reg b32 vec 4, reg u64 "%buf", reg u32 counter, reg pred looping, reg pred nanPred,
     reg u64 addrReg, reg u32 addrReg32] ++
    cvtaRegs.map (reg u64 ·)

/-- The bytes of the constant array: 1, 8, 15, ... -/
def constBytes : List Nat := (List.range areaBytes).map fun k => (7 * k + 1) % 256

def moduleOf (fns : List Function) (body : List Stmt) (more : List Item := []) : Module where
  version := ⟨9, 2⟩
  target := { arch := ⟨120, .base⟩ }
  addressSize := some .a64
  items :=
    [.var (array .global "g"),
     .var (array .const "c"
       ([.open] ++ constBytes.map (fun k => .value (.const (.int k))) ++ [.close])),
     .var (array .shared "s")] ++ more ++ fns.map .func ++
    [.func { kind := .entry, linkage := .visible, name := "k",
             params := [{ space := .param, type := .data ⟨u64, 1⟩, name := "pbuf" }],
             body := some body }]

/-- The module the model runs. -/
def modelModule (fns : List Function) (prog : List Stmt) : Module :=
  moduleOf fns (decls ++ close prog ++ [ins "ret" [] []])

/-- The thread that runs the program on the GPU, and that the model steps: thread
(3, 2, 0) of CTA (1, 1, 0) in a grid of 3 by 2 CTAs of 5 by 3 threads. -/
def grid : Dim3 := ⟨3, 2, 1⟩
def block : Dim3 := ⟨5, 3, 1⟩
def me : ThreadId := ⟨1 + 1 * 3, 3 + 2 * 5⟩

/-- Where things are in the host buffer: the area the programs access, then 16 bytes for
each register, then the three writable arrays as they are at the end. -/
def slotBytes : Nat := 16
def regsAt : Nat := areaBytes
def dumpAt : Nat := regsAt + slotBytes * places.length
def dumped : List Area := areas.filter fun a => a.writable && a.name != "%buf"
def bufferBytes : Nat := dumpAt + areaBytes * dumped.length

/-! ### The log of approximate results

An approximate instruction has a set of results in the model and one result on the device.
The module for the GPU writes each such result, as it is computed, into a log behind the
compared part of the host buffer: eight bytes for how far the log was written, then eight
bytes for each result, in the order of execution. The model is then run with the log as
the answers of the oracle (`stepOnce`), so the two sides stay comparable bit for bit, and
what is tested of the approximate instruction is that the result of the device is one the
model allows. The model's module has no log. -/

def logSlots : Nat := 512
def logAt : Nat := bufferBytes
def totalBytes : Nat := logAt + 8 + 8 * logSlots

/-- The variable that holds the address of the next entry of the log, and the register a
function uses to write an entry. -/
def logVar : String := "logp"
def logReg : String := "%lg"

/-- An instruction whose result goes into the log: one the model has more than one result
for; `createpolicy`, whose result is any 64 bits the oracle chooses. That is an approximate instruction, and a floating-point `add` without a rounding
modifier (`.f32x2` too) or a half-precision `add` without `.rn`, which the assembler may have
fused with a product; and a floating-point or half-precision `sub` without one. And
`activemask`, whose mask the model leaves to the oracle. -/
def isLogged (i : Instr) : Bool :=
  (i.opcode == "rcp" && i.mods.contains "approx") ||
  (i.opcode == "div" && (i.mods.contains "approx" || i.mods.contains "full")) ||
  (i.opcode == "sqrt" && i.mods.contains "approx") ||
  i.opcode == "rsqrt" ||
  i.opcode == "ex2" ||
  i.opcode == "lg2" ||
  i.opcode == "tanh" ||
  i.opcode == "sin" ||
  i.opcode == "cos" ||
  i.opcode == "createpolicy" ||
  i.opcode == "activemask" ||
  ((i.opcode == "add" || i.opcode == "sub") &&
    (i.mods.contains "f32" || i.mods.contains "f64" || i.mods.contains "f32x2") &&
    !(i.mods.any (["rn", "rz", "rm", "rp", "f16", "bf16"].contains ·))) ||
  ((i.opcode == "add" || i.opcode == "sub") &&
    (i.mods.any (["f16", "f16x2", "bf16", "bf16x2"].contains ·)) &&
    !(i.mods.any (["rn", "f32"].contains ·)))

/-- The type a result is stored into the log with: the type of the instruction, or for a
half-precision one and for `.f32x2` the bit type of its width. -/
def logType (t : String) : String :=
  if t == "f16" || t == "bf16" then "b16" else if t == "f16x2" || t == "bf16x2" then "b32"
  else if t == "f32x2" then "b64" else t

/-- The statements with an entry of the log written after every approximate instruction,
under the guard of that instruction. -/
def withLog (body : List Stmt) : List Stmt :=
  body.flatMap fun
    | .instr i =>
      match isLogged i, i.operands.head?, i.mods.getLast? with
      | true, some dst, some t =>
        [.instr i,
         op "ld" ["global", "u64"] [.atom (.ident logReg), .brackets [.atom (.ident logVar)]] i.guard,
         op "st" ["global", logType t] [.brackets [.atom (.ident logReg)], dst] i.guard,
         ins "add" ["u64"] [.ident logReg, .ident logReg, .imm (.int 8)] i.guard,
         op "st" ["global", "u64"] [.brackets [.atom (.ident logVar)], .atom (.ident logReg)] i.guard]
      | _, _, _ => [.instr i]
    | s => [s]

/-- The module the GPU runs: the same program, run by the one thread only, which at the end
stores every register and the three arrays into the host buffer. A predicate is stored as
a `.u32` 0 or 1. -/
def gpuModule (fns : List Function) (prog : List Stmt) : Module :=
  let prog := close prog
  let only (sreg : String) (c : Fin 4) (v : Nat) : List Stmt :=
    [ins "mov" ["u32"] [.ident "%tmp", .ident sreg (some c)],
     ins "setp" ["ne", "u32"] [.ident "%cond", .ident "%tmp", .imm (.int v)],
     ins "bra" [] [.ident "done"] (some { pred := "%cond" })]
  let store (i : Nat) (p : Place) : List Stmt :=
    let to (t : String) (a : Atom) : Stmt :=
      op "st" ["global", t] [at_ "%buf" (regsAt + slotBytes * i), .atom a]
    if p.type == pred then
      [ins "selp" ["u32"] [.ident "%tmp", .imm (.int 1), .imm (.int 0), p.atom], to "u32" (.ident "%tmp")]
    else if isComponent p then
      [ins "mov" ["u32"] [.ident "%tmp", p.atom], to "u32" (.ident "%tmp")]
    else [to (typeName p.type) p.atom]
  let dump (j : Nat) (a : Area) : List Stmt :=
    (List.range (areaBytes / 8)).flatMap fun k =>
      [op "ld" [a.space, "u64"] [.atom (.ident "%tmp64"), at_ a.name (8 * k)],
       op "st" ["global", "u64"]
         [at_ "%buf" (dumpAt + areaBytes * j + 8 * k), .atom (.ident "%tmp64")]]
  -- The log starts behind its length, and its length is stored at the end.
  let logStart : List Stmt :=
    [ins "add" ["u64"] [.ident "%tmp64", .ident "%buf", .imm (.int (logAt + 8))],
     op "st" ["global", "u64"] [.brackets [.atom (.ident logVar)], .atom (.ident "%tmp64")]]
  let logEnd : List Stmt :=
    [op "ld" ["global", "u64"] [.atom (.ident "%tmp64"), .brackets [.atom (.ident logVar)]],
     ins "sub" ["u64"] [.ident "%tmp64", .ident "%tmp64", .ident "%buf"],
     op "st" ["global", "u64"] [at_ "%buf" logAt, .atom (.ident "%tmp64")]]
  let logged (f : Function) : Function :=
    { f with body := f.body.map fun b => [reg u64 logReg] ++ withLog b }
  moduleOf (fns.map logged) (decls ++
    [reg u32 "%tmp", reg u64 "%tmp64", reg pred "%cond", reg u64 logReg] ++
    prog.take 1 ++
    only "%tid" 0 3 ++ only "%tid" 1 2 ++ only "%ctaid" 0 1 ++ only "%ctaid" 1 1 ++
    logStart ++ withLog (prog.drop 1) ++
    (places.zipIdx.flatMap fun (p, i) => store i p) ++
    (dumped.zipIdx.flatMap fun (a, j) => dump j a) ++
    logEnd ++ [.label "done", ins "ret" [] []])
    [.var { space := .global, align := some 8, type := .data ⟨u64, 1⟩, name := logVar }]

/-! ## The model -/

def windows : Windows where
  const  := ⟨0x10000, 0x10000⟩
  «local» := ⟨0x20000, 0x10000⟩
  shared := ⟨0x30000, 0x10000⟩
  param  := ⟨0x40000, 0x1000⟩

/-- Where the model has the arrays and the host buffer. The GPU has them elsewhere; a
program does not look at addresses. -/
def globalAt : Nat := 0x100000
def bufferAt : Nat := 0x200000
def localAt : Nat := 0x100

/-- The kernel is the last function of the module. -/
def kernelVars (m : LModule Instructions.Form) : List LVar :=
  (m.funcs.getLast?.map (·.vars)).getD []

def launch (m : LModule Instructions.Form) : Launch :=
  { entry := m.funcs.length - 1, grid, block,
    layout := { windows,
                vars := [some ⟨globalAt, areaBytes⟩, some ⟨0, areaBytes⟩, some ⟨0, areaBytes⟩],
                funcVars := m.funcs.map fun f => f.vars.map fun _ => none,
                funcs := (List.range m.funcs.length).map fun i => 0x80000000 + 0x100 * i },
    params := (kernelVars m).map fun v => if v.name == "pbuf" then some ⟨0, 8⟩ else none }

/-- Where the model has variable `i` of the kernel in local memory: 64 bytes apart. -/
def frameAt (i : Nat) : Nat := localAt + 64 * i

/-- Where the `.local` array of the kernel is. -/
def localArrayAt (m : LModule Instructions.Form) : Nat :=
  frameAt ((kernelVars m).findIdx fun v => v.name == "l")

/-- The memory at the start: the module as loaded, the host buffer, and for every CTA and
thread its shared array and the frame variables of the kernel. -/
def start (m : LModule Instructions.Form) : Option Start :=
  ((launch m).layout.image m).bind fun img =>
    (img.global.alloc (Region.zeros bufferAt bufferBytes)).map fun global =>
      { args := [((List.range 8).map fun i => BitVec.ofNat 8 (bufferAt / 2 ^ (8 * i))).toArray],
        global, const := img.const,
        shared := List.replicate grid.count [Region.zeros 0 areaBytes],
        frames := List.replicate grid.count
          (List.replicate block.count ((kernelVars m).zipIdx.map fun (v, i) =>
            if v.name == "pbuf" then none else some (Region.zeros (frameAt i) (v.size?.getD 0)))) }

/-- The NaN an RTX 5090 gives at run time as the result of an `fma` whose result is a NaN,
for the bits of its operands `a`, `b`, `c` (`scripts/probes/fma-nan.ptx`): in single
precision always `0x7fffffff`; in double precision the NaN of `b` if it is one, else of
`c`, else of `a`, made quiet, and `0xfff8000000000000` if none is. The model asks the
oracle for the NaN, and the harness answers as the device does, so that the comparison
stays exact.

In double precision this is not the whole of what the device does: where the assembler
evaluates the instruction itself it can return another operand's NaN. A program replaces
a double-precision NaN result at once (`genFma`), so the answer given here does not show
there. -/
def deviceNaN (t : DataType) (a b c : Nat) : Nat :=
  if t == f32 then 0x7fffffff
  else
    match [b, c, a].find? fun x => FloatFormat.binary64.isNaNCode x with
    | some x => x ||| 0x0008000000000000
    | none   => 0xfff8000000000000

/-- The NaN the device writes for `cvt` to the floating-point type `d` from the type `a`,
for the source bits `x` (`scripts/probes/cvt-float.py`): from or to `.f64` the payload kept
and made quiet (with `.ftz` an `.f32` source as `0x7fffffff`), `.f32` from `.bf16` without
`.ftz` the bits shifted, and otherwise `0x7fff` or
`0x7fffffff`. The model asks the oracle for it and says only that it is a NaN. -/
def cvtNaN (d a : DataType) (ftz : Bool) (x : Nat) : Nat :=
  let ma : Nat := if a == f64 then 52 else if a == f32 then 23 else if a == f16 then 10 else 7
  let wa : Nat := if a == f64 then 64 else if a == f32 then 32 else 16
  -- With `.ftz` an `.f32` NaN source is first made the canonical one.
  let x := if ftz && a == f32 then 0x7fffffff else x
  let sign := x / 2 ^ (wa - 1) % 2
  let payload := x % 2 ^ ma
  if d == f64 then
    if a == f64 then x ||| 0x0008000000000000
    else sign * 2 ^ 63 + (0x7ff8000000000000 ||| payload * 2 ^ (52 - ma))
  else if a == f64 then
    if d == f32 then sign * 2 ^ 31 + (0x7fc00000 ||| payload / 2 ^ 29)
    else if d == f16 then sign * 2 ^ 15 + (0x7e00 ||| payload / 2 ^ 42)
    else sign * 2 ^ 15 + (0x7fc0 ||| payload / 2 ^ 45)
  else if d == f32 then (if a == bf16 && !ftz then x * 2 ^ 16 % 2 ^ 32 else 0x7fffffff)
  else 0x7fff

/-- What the device writes for the values of the elements of a half-precision
instruction: in each element the encoding of the value, and `0x7fff` where the value is a
NaN (`scripts/probes/add-half-vectors.py`, `mul-half-vectors.py`). The model asks the
oracle for this if an element is a NaN, and says of that element only that it is a
NaN. -/
def halfWord (fmt : FloatFormat) (vs : List FVal) : Nat :=
  vs.zipIdx.foldl (init := 0) fun acc (v, i) => acc + ((fmt.encode? v).getD 0x7fff) * 2 ^ (16 * i)

/-- The value `v` of the device has in every element what the value of the model stands
for. -/
def halfFits (fmt : FloatFormat) (vs : List FVal) (v : Nat) : Bool :=
  v < 2 ^ (16 * vs.length) && vs.zipIdx.all fun (x, i) =>
    let c := v / 2 ^ (16 * i) % 2 ^ 16
    match fmt.encode? x with
    | some e => e == c
    | none   => x.isNaN && fmt.isNaNCode c

/-- What the device writes for the values of the two elements of `add.f32x2` and of
`mul.f32x2` and `fma.f32x2`: in each element the encoding of the value, and `0x7fffffff`
where the value is a NaN (`scripts/probes/add-float.py`, `mul-float.py`, `fma.py`). The model asks the oracle for this if an element is a NaN,
and says of that element only that it is a NaN. -/
def pairWord (vs : List FVal) : Nat :=
  vs.zipIdx.foldl (init := 0) fun acc (v, i) =>
    acc + ((FloatFormat.binary32.encode? v).getD 0x7fffffff) * 2 ^ (32 * i)

/-- The value `v` of the device has in both elements what the values of the model stand
for. -/
def pairFits (vs : List FVal) (v : Nat) : Bool :=
  v < 2 ^ (32 * vs.length) && vs.zipIdx.all fun (x, i) =>
    let c := v / 2 ^ (32 * i) % 2 ^ 32
    match FloatFormat.binary32.encode? x with
    | some e => e == c
    | none   => x.isNaN && FloatFormat.binary32.isNaNCode c

/-- What an RTX 5090 writes for an integer `div` of type `t` with the sources `a` and `b`
where the model asks the oracle (`scripts/probes/div.py`, with `ptxas -O0` and `-O3`): by
zero all ones, for each of the six types and whatever the dividend; where the quotient
rounded toward zero and the quotient rounded toward negative infinity differ, the first,
the `/` of C (`Instructions.DivInt.truncated`). The model says only that the result is a
value of the type, or one of the two quotients; the harness answers as the device does, so
that the comparison of the state at the end of a program stays exact. Where the oracle is
not asked, the answer is dropped. -/
def divAnswer (t : DataType) (a b : Nat) : Nat :=
  if b % 2 ^ t.width == 0 then 2 ^ t.width - 1
  else (Instructions.DivInt.truncated t (BitVec.ofNat _ a) (BitVec.ofNat _ b)).toNat

/-- What an RTX 5090 writes for an integer `rem` of type `t` with the sources `a` and `b`
where the model asks the oracle (`scripts/probes/rem.py`, with `ptxas -O0` and `-O3`): by
zero all ones, for each of the six types and whatever the dividend; where the remainder of
the quotient rounded toward zero and that of the quotient rounded toward negative infinity
differ, the first, the `%` of C (`Instructions.RemInt.truncated`). The model says only that
the result is a value of the type, or one of the two remainders; the harness answers as the
device does, so that the comparison of the state at the end of a program stays exact. Where
the oracle is not asked, the answer is dropped. -/
def remAnswer (t : DataType) (a b : Nat) : Nat :=
  if b % 2 ^ t.width == 0 then 2 ^ t.width - 1
  else (Instructions.RemInt.truncated t (BitVec.ofNat _ a) (BitVec.ofNat _ b)).toNat

/-- The answer of the oracle that makes the assembler's choice `k` among the choices
`cs` the launch lists: its place in the list. Nothing if the list has one choice, for
then the oracle is not asked (`Sem.choice`). -/
def picked (cs : List Nat) (k : Nat) : List Nat :=
  if cs.length < 2 then [] else [cs.findIdx (· == k)]

/-- What the harness has from the device while the model runs. -/
structure Replay where
  /-- What is left of the log of the device. -/
  log  : List Nat
  /-- The choices an assembler has at an `add` without a rounding modifier, as the module
  was assembled: only 0 without the optimizer, where nothing is fused. They are what the
  launch of the model lists for the instruction. -/
  choices : List Nat := [0]

/-- One step, with the answers the oracle gives for it.

* At a call it says where the frame of the callee is: above everything the thread has
  allocated, holding zeros (`Step.frameAnswers`). A function does not read a variable
  before it has written it, and does not look at an address, so the choice does not show.
* At an `fma` or a floating-point `mad` it says which NaN the result is, if it is one: the one the device gives
  (`deviceNaN`; for `.f32x2` `0x7fffffff` in an element that is a NaN, `pairWord`). At a floating-point or mixed-precision `add` and at a rounded `rcp` with a
  register as destination it says a fixed NaN, which the program replaces in the next
  instruction; at a rounded `rcp` with a component as destination the device's NaN,
  `0x7fffffff`.
* At an approximate instruction (`rcp.approx`, `sqrt.approx`, `div.approx`, `div.full`) it says the next
  entry of the log of the device, and the step is refused if the model does not allow
  that result.
* At an `add` without a rounding modifier the next entry of the log is the result of the
  device. The model has up to three results there, one for each choice of the assembler
  (not fused, fused with the product in the first source, or in the second). The launch
  lists the choices the assembler had, and the harness answers the oracle with one that
  gives the logged result, or refuses the step if there is none. The choice is made each
  time the instruction runs: an optimizing assembler fuses one instruction in some of
  its executions and not in others (`docs/design.md`, 8.6). For a module assembled
  without the optimizer the only choice is 0, and nothing is asked.
* At an integer `div` it says what the device writes by zero, and which of the two
  quotients where they differ (`divAnswer`).
* At an integer `rem` it says what the device writes by zero, and which of the two
  remainders where they differ (`remAnswer`).
* At an `activemask` it says the next entry of the log, the device's mask, and the step is
  refused if the model does not allow that mask.
* An instruction under a guard that fails logged nothing, and no entry is used.

An answer that is not asked for is dropped. -/
def stepOnce (m : LModule Instructions.Form) (r : Replay) (s : Exec) :
    Except String (Exec × Replay) :=
  let read (t : DataType) (a : LAtom) : Nat :=
    match Interp.exec m me (Sem.read t a) s with
    | .ok (v, _) => v.toNat
    | .error _   => 0
  let exactAt (a : LAtom) : Option Exact :=
    match Interp.exec m me (Sem.exactAt a) s with
    | .ok (e, _) => e
    | .error _   => none
  -- The step with these answers of the oracle, from this state.
  let step (s : Exec) (answers : List Nat) (r : Replay) : Except String (Exec × Replay) :=
    match Step.thread Instructions.semantics m me { s with oracle := answers } with
    | .error why => .error s!"the model stops: {reprStr why}"
    | .ok s'     => .ok (s', r)
  match Step.stmt? m s.machine me, s.machine.thread? me with
  | some st, some t =>
    -- An instruction under a guard that fails does nothing, and the device logged nothing.
    let runs : Bool :=
      match st.guard with
      | none => true
      | some (ref, negated) =>
        match Interp.exec m me (Sem.read .pred ref.atom) s with
        | .ok (v, _) => (v != 0) != negated
        | .error _   => true
    let site : Nat × Nat := (t.top?.map fun f => (f.func, f.pc)).getD (0, 0)
    match st.form with
    | .call f =>
      match Interp.exec m me (Instructions.Call.target f) s with
      | .ok (fn, _) => step s (Step.frameAnswers m t fn) r
      | .error _    => step s [] r
    | .fma f  => step s [deviceNaN f.t (read f.t f.a) (read f.t f.b) (read f.t f.c)] r
    -- Floating-point `mad` is `fma` (`MadFloat.exec_eq_fma`), and on the device gives the
    -- same bits, NaNs included (`scripts/probes/mad-float.py`).
    | .madFloat f => step s [deviceNaN f.t (read f.t f.a) (read f.t f.b) (read f.t f.c)] r
    | .fmaPair f =>
      -- In each element the device's single-precision NaN, `0x7fffffff`
      -- (`scripts/probes/fma.py`).
      step s [pairWord (Instructions.Fma.pairValues f (BitVec.ofNat _ (read .f32x2 f.a))
        (BitVec.ofNat _ (read .f32x2 f.b)) (BitVec.ofNat _ (read .f32x2 f.c)))] r
    | .addFloat f =>
      -- A NaN result of an `add` with a rounding modifier is replaced at once
      -- (`genAddFloat`), so any NaN will do as the answer; in a component of the vector
      -- register it is not, and the answer is the device's single-precision NaN.
      if f.rounded || !runs then step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          let a := BitVec.ofNat f.t.width (read f.t f.a)
          let b := BitVec.ofNat f.t.width (read f.t f.b)
          let fits (k : Nat) : Bool :=
            let x := Instructions.AddFloat.fused f k (exactAt f.a) (exactAt f.b) a b
            match fmt.encode? x with
            | some c => c == v
            | none   => x.isNaN && fmt.isNaNCode v
          match r.choices.filter fits with
          | [] =>
            let show_ (k : Nat) : String :=
              reprStr (fmt.encode? (Instructions.AddFloat.fused f k (exactAt f.a) (exactAt f.b) a b))
            .error s!"the result {v} of the device for the add at {site} is none the model has \
              for a choice of the assembler: the operands are {a.toNat} and {b.toNat}, the \
              model has {show_ 0}, {show_ 1} and {show_ 2}, and the choices are {r.choices}"
          | k :: _ =>
            let launch := { s.machine.launch with choices := [(site, r.choices)] }
            step { s with machine := { s.machine with launch } } (picked r.choices k ++ [v])
              { r with log := rest }
        | _, _ => .error "the device logged fewer results than the model asks for"
    | .addFloatPair f =>
      let a := BitVec.ofNat DataType.f32x2.width (read .f32x2 f.a)
      let b := BitVec.ofNat DataType.f32x2.width (read .f32x2 f.b)
      -- With a rounding modifier there is one result, and the device's NaN in an element is
      -- `0x7fffffff`. An instruction under a guard that fails asks nothing.
      if f.rounded || !runs then step s [pairWord (Instructions.AddFloat.pairValues f a b)] r
      else
        -- Without one, the result is read from the log of the device, as for the scalar
        -- types; the choice of the assembler is one for both elements.
        match r.log with
        | v :: rest =>
          let fits (k : Nat) : Bool :=
            pairFits (Instructions.AddFloat.pairFused f k (exactAt f.a) (exactAt f.b) a b) v
          match r.choices.filter fits with
          | [] =>
            let show_ (k : Nat) : String :=
              toString (pairWord (Instructions.AddFloat.pairFused f k (exactAt f.a) (exactAt f.b) a b))
            .error s!"the result {v} of the device for the add.f32x2 at {site} is none the \
              model has for a choice of the assembler: the operands are {a.toNat} and \
              {b.toNat}, the model has {show_ 0}, {show_ 1} and {show_ 2}, and the choices \
              are {r.choices}"
          | k :: _ =>
            let launch := { s.machine.launch with choices := [(site, r.choices)] }
            step { s with machine := { s.machine with launch } } (picked r.choices k ++ [v])
              { r with log := rest }
        | [] => .error "the device logged fewer results than the model asks for"
    | .subFloat f =>
      -- As for `add`: a NaN result of a `sub` with a rounding modifier is replaced at once
      -- (`genSubFloat`), so any NaN will do as the answer; in a component of the vector
      -- register it is not, and the answer is the device's single-precision NaN.
      if f.rounded || !runs then step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          let a := BitVec.ofNat f.t.width (read f.t f.a)
          let b := BitVec.ofNat f.t.width (read f.t f.b)
          let fits (k : Nat) : Bool :=
            let x := Instructions.SubFloat.fused f k (exactAt f.a) (exactAt f.b) a b
            match fmt.encode? x with
            | some c => c == v
            | none   => x.isNaN && fmt.isNaNCode v
          match r.choices.filter fits with
          | [] =>
            let show_ (k : Nat) : String :=
              reprStr (fmt.encode? (Instructions.SubFloat.fused f k (exactAt f.a) (exactAt f.b) a b))
            .error s!"the result {v} of the device for the sub at {site} is none the model has \
              for a choice of the assembler: the operands are {a.toNat} and {b.toNat}, the \
              model has {show_ 0}, {show_ 1} and {show_ 2}, and the choices are {r.choices}"
          | k :: _ =>
            let launch := { s.machine.launch with choices := [(site, r.choices)] }
            step { s with machine := { s.machine with launch } } (picked r.choices k ++ [v])
              { r with log := rest }
        | _, _ => .error "the device logged fewer results than the model asks for"
    | .subFloatPair f =>
      let a := BitVec.ofNat DataType.f32x2.width (read .f32x2 f.a)
      let b := BitVec.ofNat DataType.f32x2.width (read .f32x2 f.b)
      -- With a rounding modifier there is one result, and the device's NaN in an element is
      -- `0x7fffffff`. An instruction under a guard that fails asks nothing.
      if f.rounded || !runs then step s [pairWord (Instructions.SubFloat.pairValues f a b)] r
      else
        -- Without one, the result is read from the log of the device, as for the scalar
        -- types; the choice of the assembler is one for both elements.
        match r.log with
        | v :: rest =>
          let fits (k : Nat) : Bool :=
            pairFits (Instructions.SubFloat.pairFused f k (exactAt f.a) (exactAt f.b) a b) v
          match r.choices.filter fits with
          | [] =>
            let show_ (k : Nat) : String :=
              toString (pairWord (Instructions.SubFloat.pairFused f k (exactAt f.a) (exactAt f.b) a b))
            .error s!"the result {v} of the device for the sub.f32x2 at {site} is none the \
              model has for a choice of the assembler: the operands are {a.toNat} and \
              {b.toNat}, the model has {show_ 0}, {show_ 1} and {show_ 2}, and the choices \
              are {r.choices}"
          | k :: _ =>
            let launch := { s.machine.launch with choices := [(site, r.choices)] }
            step { s with machine := { s.machine with launch } } (picked r.choices k ++ [v])
              { r with log := rest }
        | [] => .error "the device logged fewer results than the model asks for"
    -- The device's single-precision NaN; a NaN in a register destination is replaced at
    -- once (`genAddMixed`). The forms on packed types are not generated.
    | .addMixed _ => step s [0x7fffffff] r
    -- The same for mixed-precision `sub` (`genSubMixed`).
    | .subMixed _ => step s [0x7fffffff] r
    -- The same for mixed-precision `fma` (`genFmaMixed`).
    | .fmaMixed _ => step s [0x7fffffff] r
    -- A NaN result of `min` and `max` is the oracle's, with `.NaN` and without: the device's
    -- single-precision NaN, and a double-precision one is replaced at once (`genMinMaxFloat`).
    | .minFloat f => step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
    | .maxFloat f => step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
    | .divInt f => step s [divAnswer f.t (read f.t f.a) (read f.t f.b)] r
    | .remInt f => step s [remAnswer f.t (read f.t f.a) (read f.t f.b)] r
    | .mulHalf f =>
      match Instructions.formatOf f.t with
      | some fmt =>
        step s [halfWord fmt (Instructions.MulHalf.values f (BitVec.ofNat _ (read f.t f.a))
          (BitVec.ofNat _ (read f.t f.b)))] r
      | none => step s [] r
    -- Half-precision `min`: in an element that is a NaN the device's NaN, `0x7fff`; in the
    -- other its result.
    | .minHalf f =>
      match Instructions.formatOf f.t with
      | some fmt =>
        step s [halfWord fmt (Instructions.MinHalf.values f (BitVec.ofNat _ (read f.t f.a))
          (BitVec.ofNat _ (read f.t f.b)))] r
      | none => step s [] r
    -- Half-precision `max`: the same.
    | .maxHalf f =>
      match Instructions.formatOf f.t with
      | some fmt =>
        step s [halfWord fmt (Instructions.MaxHalf.values f (BitVec.ofNat _ (read f.t f.a))
          (BitVec.ofNat _ (read f.t f.b)))] r
      | none => step s [] r
    | .fmaHalf f =>
      match Instructions.formatOf f.t with
      | some fmt =>
        step s [halfWord fmt (Instructions.FmaHalf.values f (BitVec.ofNat _ (read f.t f.a))
          (BitVec.ofNat _ (read f.t f.b)) (BitVec.ofNat _ (read f.t f.c)))] r
      | none => step s [] r
    | .addHalf f =>
      match Instructions.formatOf f.t with
      | none => step s [] r
      | some fmt =>
        let a := BitVec.ofNat f.t.width (read f.t f.a)
        let b := BitVec.ofNat f.t.width (read f.t f.b)
        -- With `.rn` there is one result, and the NaN of the device is known. An
        -- instruction under a guard that fails asks nothing.
        if f.rounded || !runs then step s [halfWord fmt (Instructions.AddHalf.values f a b)] r
        else
          -- Without `.rn` the result is read from the log of the device, and must be the
          -- one the model has for a choice of the assembler, as for the single-precision
          -- `add`; the choice is one for both elements.
          match r.log with
          | v :: rest =>
            let fits (k : Nat) : Bool :=
              halfFits fmt (Instructions.AddHalf.fused f k (exactAt f.a) (exactAt f.b) a b) v
            match r.choices.filter fits with
            | [] =>
              let show_ (k : Nat) : String :=
                toString (halfWord fmt (Instructions.AddHalf.fused f k (exactAt f.a) (exactAt f.b) a b))
              .error s!"the result {v} of the device for the half-precision add at {site} is \
                none the model has for a choice of the assembler: the operands are {a.toNat} \
                and {b.toNat}, the model has {show_ 0}, {show_ 1} and {show_ 2}, and the \
                choices are {r.choices}"
            | k :: _ =>
              let launch := { s.machine.launch with choices := [(site, r.choices)] }
              step { s with machine := { s.machine with launch } } (picked r.choices k ++ [v])
                { r with log := rest }
          | [] => .error "the device logged fewer results than the model asks for"
    | .subHalf f =>
      match Instructions.formatOf f.t with
      | none => step s [] r
      | some fmt =>
        let a := BitVec.ofNat f.t.width (read f.t f.a)
        let b := BitVec.ofNat f.t.width (read f.t f.b)
        -- With `.rn` there is one result, and the NaN of the device is known. An
        -- instruction under a guard that fails asks nothing.
        if f.rounded || !runs then step s [halfWord fmt (Instructions.SubHalf.values f a b)] r
        else
          -- Without `.rn` the result is read from the log of the device, and must be the
          -- one the model has for a choice of the assembler, as for half-precision `add`;
          -- the choice is one for both elements.
          match r.log with
          | v :: rest =>
            let fits (k : Nat) : Bool :=
              halfFits fmt (Instructions.SubHalf.fused f k (exactAt f.a) (exactAt f.b) a b) v
            match r.choices.filter fits with
            | [] =>
              let show_ (k : Nat) : String :=
                toString (halfWord fmt (Instructions.SubHalf.fused f k (exactAt f.a) (exactAt f.b) a b))
              .error s!"the result {v} of the device for the half-precision sub at {site} is \
                none the model has for a choice of the assembler: the operands are {a.toNat} \
                and {b.toNat}, the model has {show_ 0}, {show_ 1} and {show_ 2}, and the \
                choices are {r.choices}"
            | k :: _ =>
              let launch := { s.machine.launch with choices := [(site, r.choices)] }
              step { s with machine := { s.machine with launch } } (picked r.choices k ++ [v])
                { r with log := rest }
          | [] => .error "the device logged fewer results than the model asks for"
    -- A single-precision NaN of the device is `0x7fffffff`, also in each element of
    -- `.f32x2`; after a scalar `mul` to a register a NaN is replaced, and in a component it
    -- is not (`genMul`).
    | .cvtFloat f =>
      let x : Nat :=
        match Interp.exec m me (Sem.read f.a f.src f.fit) s with
        | .ok (v, _) => v.toNat
        | .error _   => 0
      step s [cvtNaN f.d f.a f.ftz x] r
    | .mul f => step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
    | .mulPair f =>
      step s [pairWord (Instructions.Mul.pairValues f
        (BitVec.ofNat DataType.f32x2.width (read .f32x2 f.a))
        (BitVec.ofNat DataType.f32x2.width (read .f32x2 f.b)))] r
    -- A NaN of a rounded `rcp` in a register is replaced at once (`genRcp`); in a
    -- component it is not, and the answer is the device's single-precision NaN.
    | .rcp f =>
      match f.mode with
      | .rounded _ => step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
      | .approx =>
        if !runs then step s [] r
        else
          match r.log, Instructions.formatOf f.t with
          | v :: rest, some fmt =>
            if Instructions.Rcp.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
              step s [v] { r with log := rest }
            else .error s!"the result {v} of the device is not one the model allows for rcp.approx"
          | _, _ => .error "the device logged fewer results than the model asks for"
    | .divFloat f =>
      match f.mode with
      -- A NaN of a rounded form is replaced at once, or written to a component, where the
      -- device's single-precision NaN is `0x7fffffff`.
      | .rounded _ => step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
      | _ =>
        if !runs then step s [] r
        else
          match r.log, Instructions.formatOf f.t with
          | v :: rest, some fmt =>
            let a := BitVec.ofNat f.t.width (read f.t f.a)
            let b := BitVec.ofNat f.t.width (read f.t f.b)
            if Instructions.DivFloat.allows f a b (fmt.decodeNat v) then
              step s [v] { r with log := rest }
            else .error s!"the result {v} of the device for the div at {site} is not one the \
              model allows: the operands are {a.toNat} and {b.toNat}"
          | _, _ => .error "the device logged fewer results than the model asks for"
    -- A NaN of `abs.f32` in a register is replaced at once (`genAbsFloat`); in a component
    -- the answer is the device's NaN. `abs.f64` asks nothing.
    | .absFloat _ => step s [0x7fffffff] r
    -- Half-precision `abs`: in an element that is a NaN the device's NaN, `0x7fff`; in the
    -- other its result.
    | .absHalf f =>
      match Instructions.formatOf f.t with
      | some fmt =>
        let rs := Instructions.AbsHalf.results fmt f (BitVec.ofNat _ (read f.t f.a))
        step s [(List.range f.t.count).foldl (init := 0) fun acc i =>
          acc + ((rs.getD i none).map (·.toNat)).getD 0x7fff * 2 ^ (16 * i)] r
      | none => step s [] r
    -- A NaN of a rounded `sqrt` in a register is replaced at once (`genSqrt`); in a
    -- component it is not, and the answer is the device's single-precision NaN.
    | .sqrt f =>
      match f.mode with
      | .rounded _ => step s [if f.t == f64 then 0x7ff8000000000000 else 0x7fffffff] r
      | .approx =>
        if !runs then step s [] r
        else
          match r.log, Instructions.formatOf f.t with
          | v :: rest, some fmt =>
            if Instructions.Sqrt.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
              step s [v] { r with log := rest }
            else .error s!"the result {v} of the device is not one the model allows for sqrt.approx"
          | _, _ => .error "the device logged fewer results than the model asks for"
    -- `rcp.approx.ftz.f64` has a set of results: the device's is read from its log.
    | .rcpApproxF64 f =>
      if !runs then step s [] r
      else
        match r.log with
        | v :: rest =>
          if Instructions.RcpApproxFtzF64.allowed (BitVec.ofNat 64 (read .f64 f.a))
              (BitVec.ofNat 64 v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for \
            rcp.approx.ftz.f64"
        | [] => .error "the device logged fewer results than the model asks for"
    -- Every `rsqrt` is approximate: the answer is the device's result, from its log.
    | .rsqrt f =>
      if !runs then step s [] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          if Instructions.Rsqrt.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for rsqrt"
        | _, _ => .error "the device logged fewer results than the model asks for"
    -- `rsqrt.approx.ftz.f64` has a set of results: the device's is read from its log.
    | .rsqrtApproxF64 f =>
      if !runs then step s [] r
      else
        match r.log with
        | v :: rest =>
          if Instructions.RsqrtApproxFtzF64.allowed (BitVec.ofNat 64 (read .f64 f.a))
              (BitVec.ofNat 64 v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for \
            rsqrt.approx.ftz.f64"
        | [] => .error "the device logged fewer results than the model asks for"
    -- `lg2.approx` has a set of results: the device's is read from its log, as for
    -- `ex2.approx`.
    | .lg2 f =>
      if !runs then step s [] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          if Instructions.Lg2.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for lg2.approx"
        | _, _ => .error "the device logged fewer results than the model asks for"
    -- `ex2.approx` has a set of results: the device's is read from its log, as for
    -- `sqrt.approx`.
    | .ex2 f =>
      if !runs then step s [] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          if Instructions.Ex2.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for ex2.approx"
        | _, _ => .error "the device logged fewer results than the model asks for"
    -- Half-precision `ex2` has a set of results: the device's is read from its log, as for
    -- `ex2.approx`, both elements of a packed type in one entry.
    | .ex2Half f =>
      if !runs then step s [] r
      else
        match r.log with
        | v :: rest =>
          if Instructions.Ex2Half.allows f (BitVec.ofNat _ (read f.t f.a)) (BitVec.ofNat _ v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for \
            half-precision ex2.approx"
        | _ => .error "the device logged fewer results than the model asks for"
    -- `sin.approx` has a set of results: the device's is read from its log, as for `ex2`.
    | .sin f =>
      if !runs then step s [] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          if Instructions.Sin.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for sin.approx"
        | _, _ => .error "the device logged fewer results than the model asks for"
    -- `cos.approx` has a set of results: the device's is read from its log, as for `sin`.
    | .cos f =>
      if !runs then step s [] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          if Instructions.Cos.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for cos.approx"
        | _, _ => .error "the device logged fewer results than the model asks for"
    -- `tanh.approx` has a set of results: the device's is read from its log, as for
    -- `ex2.approx`.
    | .tanh f =>
      if !runs then step s [] r
      else
        match r.log, Instructions.formatOf f.t with
        | v :: rest, some fmt =>
          if Instructions.Tanh.allows f (BitVec.ofNat _ (read f.t f.a)) (fmt.decodeNat v) then
            step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for tanh.approx"
        | _, _ => .error "the device logged fewer results than the model asks for"
    -- Half-precision `tanh` has a set of results: the device's is read from its log, as for
    -- `tanh.approx.f32`, all elements in one entry.
    | .tanhHalf f =>
      if !runs then step s [] r
      else
        match r.log with
        | v :: rest =>
          let a := BitVec.ofNat f.t.width (read f.t f.a)
          if Instructions.TanhHalf.allows f a (BitVec.ofNat _ v) then step s [v] { r with log := rest }
          else .error s!"the result {v} of the device is not one the model allows for \
            tanh.approx.{typeName f.t}: the operand is {a.toNat}"
        | [] => .error "the device logged fewer results than the model asks for"
    -- A NaN of `neg` from a register is what the device gives at run time, with `ptxas -O0`:
    -- `0x7fffffff` in single precision, and in double precision the operand's NaN made
    -- quiet, its sign kept (`scripts/probes/neg-float.py`). After a constant source a NaN is
    -- replaced at once (`genNegFloat`), so any NaN will do there.
    | .negFloat f =>
      step s [if f.t == f64 then read f.t f.a ||| 0x0008000000000000 else 0x7fffffff] r
    -- A NaN element of half-precision `neg` is `0x7fff` on the device, in both formats
    -- (`scripts/probes/neg-half.py`).
    | .negHalf f =>
      match Instructions.formatOf f.t with
      | some fmt => step s [halfWord fmt (Instructions.NegHalf.values f (BitVec.ofNat _ (read f.t f.a)))] r
      | none => step s [] r
    -- The bits of a policy are the oracle's: the answer is what the device wrote, from its
    -- log. An instruction under a guard that fails logged nothing and asks nothing.
    | .createpolicy _ =>
      if !runs then step s [] r
      else
        match r.log with
        | v :: rest => step s [v] { r with log := rest }
        | [] => .error "the device logged fewer results than the model asks for"
    -- Which threads are active together is the device's to say: the mask is read from its
    -- log, and the step is refused if the model does not allow it (`Interp.activeOk`).
    | .activemask _ =>
      if !runs then step s [] r
      else
        match r.log with
        | v :: rest =>
          match Step.thread Instructions.semantics m me { s with oracle := [v % 2 ^ 32] } with
          | .ok s' => .ok (s', { r with log := rest })
          | .error why =>
            .error s!"the mask {v % 2 ^ 32} of the device for the activemask at {site} is not \
              one the model allows: {reprStr why}"
        | [] => .error "the device logged fewer results than the model asks for"
    | _ => step s [] r
  | _, _ => step s [] r

/-- Step the thread until it is at position `stop` of the kernel, in at most `fuel`
steps. Gives the state and what was learned from the device on the way. -/
def runTo (m : LModule Instructions.Form) (stop : Nat) :
    Nat → Replay → Exec → Except String (Exec × Replay)
  | 0, _, _        => .error "the model does not come to the end of the program"
  | fuel + 1, r, s =>
    match s.machine.thread? me with
    | none   => .error "the thread is gone"
    | some t =>
      if t.frames.length == 1 && (t.top?.map (·.pc)) == some stop then .ok (s, r)
      else
        match stepOnce m r s with
        | .error why  => .error why
        | .ok (s', r') => runTo m stop fuel r' s'

/-- The bytes a register value takes in its 16 bytes of the buffer. -/
def bytesOf (t : DataType) (v : Nat) : List Nat :=
  let width := if t == pred then 4 else t.width / 8
  (List.range slotBytes).map fun i => if i < width then v / 2 ^ (8 * i) % 256 else 0

/-- What the model says the host buffer holds at the end, with the answers of the oracle
for the approximate instructions taken from the log, and how many entries of the log it
used; or why there is no answer. -/
def model (fns : List Function) (prog : List Stmt) (log : List Nat)
    (choices : List Nat := [0]) : Except String (List Nat × Nat) :=
  match link Instructions.decoder (modelModule fns prog) with
  | .error e => .error s!"the model does not link the program: {reprStr e}"
  | .ok m =>
    match (start m).bind (Machine.init m (launch m)) with
    | none => .error "the model has no machine for the launch"
    | some M =>
      -- The final `ret` is the instruction after those of the program. A loop runs at
      -- most three times and a call takes at most 25 steps.
      match runTo m (instrCount prog) (100 * prog.length + 1) { log, choices } ⟨M, []⟩ with
      | .error why => .error why
      | .ok (s, replay) =>
        let rest := replay.log
        match s.machine.thread? me with
        | none => .error "the thread is gone"
        | some t =>
          let scalar := regs.zipIdx.map fun ((_, ty), i) =>
            (t.readReg ⟨i, ⟨ty, 1⟩⟩).map fun v => bytesOf ty v.toNat
          let vector := comps.map fun c =>
            (t.readComp ⟨regs.length, ⟨u32, 4⟩⟩ c.val).map fun v => bytesOf u32 v.toNat
          let bytes (mem : Option Mem) (addr : Nat) : Option (List Nat) :=
            mem.bind fun mem => (mem.readBytes addr areaBytes).toOption.map (·.map (·.toNat))
          let parts : List (Option (List Nat)) :=
            [bytes (some s.machine.global) bufferAt] ++ scalar ++ vector ++
            [bytes (some s.machine.global) globalAt, bytes (s.machine.shared? me.cta) 0,
             bytes (some t.local) (localArrayAt m)]
          match parts.mapM id with
          | some bs => .ok (bs.flatten, log.length - rest.length)
          | none    => .error "a register or an array has no value"

/-- What each 8 bytes of the buffer are, for a report. -/
def labels : List String :=
  let eights (n : String) := (List.range (areaBytes / 8)).map fun k => s!"{n}+{8 * k}"
  eights "buffer" ++ places.flatMap (fun p => [Print.atom p.atom, Print.atom p.atom ++ " (upper half)"]) ++
    dumped.flatMap fun a => eights a.name

/-! ## The GPU -/

def hexByte? (s : String) : Option Nat :=
  let d (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  match s.toList with
  | [a, b] => (d a).bind fun x => (d b).map fun y => 16 * x + y
  | _      => none

/-- What running a module on the GPU gave. -/
inductive Gpu where
  /-- The buffer afterwards. -/
  | bytes (bs : List Nat)
  /-- The driver does not accept the module. -/
  | rejected (why : String)
  /-- Nothing was run: no device, no driver, or a launch that failed. This is not an
  observation about the program. -/
  | notRun (why : String)

/-- How the module is assembled: the options of `ptxas`, `-O0` unless the environment
variable `INSTRFUZZ_PTXAS` says otherwise; `driver` there leaves it to the driver, whose
assembler has its optimizer on. -/
def assembly : IO (Option String) := do
  match ← IO.getEnv "INSTRFUZZ_PTXAS" with
  | none          => return some "-O0"
  | some "driver" => return none
  | some opts     => return some opts

/-- Run the kernel of a module on the GPU, assembled as `assembly` says. -/
def runGpu (ptxrun : String) (file : System.FilePath) (size : Nat) : IO Gpu := do
  let image ← match (← assembly) with
    | none => pure file.toString
    | some opts =>
      let cuda := (← IO.getEnv "CUDA_HOME").getD "/usr/local/cuda"
      let cubin := file.toString ++ ".cubin"
      let asm ← IO.Process.output
        { cmd := s!"{cuda}/bin/ptxas",
          args := #["-arch=sm_120"] ++ (opts.splitOn " ").toArray ++ #["-o", cubin, file.toString] }
      if asm.exitCode != 0 then return .rejected (asm.stdout ++ asm.stderr)
      pure cubin
  let out? ← (some <$> IO.Process.output
    { cmd := ptxrun,
      args := #[image, "k", "00", toString size,
                toString grid.x, toString grid.y, toString grid.z,
                toString block.x, toString block.y, toString block.z] }).tryCatch
      fun _ => pure none
  let some out := out? | return .notRun "the runner could not be started"
  if out.exitCode == 4 then return .rejected out.stderr
  if out.exitCode != 0 then return .notRun out.stderr
  let words := ((out.stdout.replace "\n" " ").splitOn " ").filter (· != "")
  match words.mapM hexByte? with
  | some bs => return .bytes bs
  | none    => return .notRun s!"output that is not bytes: {out.stdout}"

/-- How model and GPU compare on a program. -/
inductive Result where
  | agree
  /-- Both ran, and these registers differ (each with both values); or one side has an
  answer and the other refuses the program. This is an observation. -/
  | differ (lines : List String)
  /-- There was nothing to compare: the GPU did not run. -/
  | notRun (why : String)

def compare (ptxrun : String) (file : System.FilePath) (fns : List Function)
    (prog : List Stmt) : IO Result := do
  IO.FS.writeFile file (Print.module (gpuModule fns prog))
  let gpu ← runGpu ptxrun file totalBytes
  -- The log of the device: how far it was written, and its entries.
  let word (bs : List Nat) (at_ : Nat) : Nat :=
    ((bs.drop at_).take 8).zipIdx.foldl (fun acc (b, k) => acc + b * 2 ^ (8 * k)) 0
  let (written, log) : Nat × List Nat :=
    match gpu with
    | .bytes bs =>
      let n := (word bs logAt - (logAt + 8)) / 8
      (n, (List.range (min n logSlots)).map fun k => word bs (logAt + 8 + 8 * k))
    | _ => (0, [])
  -- Without the optimizer nothing is fused; with it the assembler has its three choices.
  let choices := if (← assembly) == some "-O0" then [0] else [0, 1, 2]
  match gpu, model fns prog log choices with
  | .notRun why, _ => return .notRun why
  | .rejected why, .ok _ => return .differ [s!"  the model runs it; the driver rejects it: {why}"]
  | .rejected why, .error e =>
    return .differ [s!"  the driver rejects it: {why}", s!"  and {e}"]
  | .bytes _, .error e => return .differ [s!"  the GPU runs it; {e}"]
  | .bytes all, .ok (expected, used) =>
    let bytes := all.take bufferBytes
    if used != written then
      return .differ [s!"  the device computed {written} approximate results, the model asked for {used}"]
    if expected == bytes then return .agree
    let chunk (l : List Nat) (k : Nat) := (l.drop (8 * k)).take 8
    let bad := labels.zipIdx.filter fun (_, k) => chunk expected k != chunk bytes k
    return .differ (bad.map fun (name, k) =>
      s!"  {name}: model {chunk expected k}, GPU {chunk bytes k}")

/-- The shortest beginning of a program on which model and GPU differ, as the number of
its instructions. It has at least the instructions that set everything up. Only
an observed difference counts; a GPU that did not run ends the search. -/
def shortest (ptxrun : String) (file : System.FilePath) (fns : List Function)
    (prog : List Stmt) : IO Nat := do
  -- A program is not cut between a double-precision `fma` and the two instructions that
  -- replace its NaN: there the NaN would show, and that is no difference of the model.
  let inside (n : Nat) : Bool :=
    match prog[n]? with
    | some (.instr i) =>
      i.guard.any (·.pred == nanPred) || i.operands.any (· == .atom (.ident nanPred))
    | _ => false
  for k in List.range (prog.length + 1 - initLength) do
    let n := initLength + k
    if !inside n then
      match ← compare ptxrun file fns (prog.take n) with
      | .differ _ => return n
      | .notRun _ => return prog.length
      | .agree    => pure ()
  return prog.length

end PTX.InstrFuzz

open PTX PTX.InstrFuzz in
def main (args : List String) : IO UInt32 := do
  let count := (args[0]? >>= String.toNat?).getD 50
  let seed := (args[1]? >>= String.toNat?).getD 0
  let keep : Option String := args[2]?
  let focus := (((← IO.getEnv "INSTRFUZZ_FOCUS").getD "").splitOn ",").filter (· != "")
  match focus.find? fun n => !(simples.any (·.1 == n)) with
  | some n =>
    IO.eprintln s!"INSTRFUZZ_FOCUS: no generator is named {n}; the names are \
      {simples.map (·.1)}"
    return 2
  | none => pure ()
  let dir : System.FilePath ← match keep with
    | some d => do IO.FS.createDirAll d; pure (System.FilePath.mk d)
    | none   => IO.FS.createTempDir
  let cuda := (← IO.getEnv "CUDA_HOME").getD "/usr/local/cuda"
  let ptxrun := (dir / "ptxrun").toString
  let cc ← IO.Process.output
    { cmd := "gcc", args := #["-O1", "-o", ptxrun, "scripts/probes/ptxrun.c",
                               s!"-I{cuda}/include", "-lcuda"] }
  if cc.exitCode != 0 then
    IO.eprintln s!"cannot compile scripts/probes/ptxrun.c: {cc.stderr}"
    return 2
  let mut agree := 0
  let mut differ := 0
  let mut notRun := 0
  let mut instrs := 0
  for i in List.range count do
    let (fns, prog) := generate (seed + i) 40 focus
    let file := dir / s!"p{seed + i}.ptx"
    match ← compare ptxrun file fns prog with
    | .agree =>
      agree := agree + 1
      instrs := instrs + prog.length
    | .notRun why =>
      -- Nothing was observed. Say so once in full, and do not look for a shorter program.
      if notRun == 0 then IO.eprintln s!"program {seed + i} was not run on the GPU: {why}"
      notRun := notRun + 1
    | .differ _ =>
      differ := differ + 1
      -- Report the shortest beginning of the program that shows a difference.
      let n ← shortest ptxrun file fns prog
      let short := prog.take n
      IO.println s!"--- program {seed + i}: differs after {n} of {prog.length} instructions"
      match ← compare ptxrun file fns short with
      | .differ lines => IO.println ("\n".intercalate lines)
      | _             => pure ()
      IO.println (Print.module (modelModule fns short))
  if keep.isNone then IO.FS.removeDirAll dir
  let how := match ← assembly with
    | some opts => s!"ptxas {opts}"
    | none      => "the driver, optimizer on"
  IO.println s!"{count} programs from seed {seed}, assembled by {how}: agree {agree} \
    ({instrs} instructions), DISAGREE {differ}, NOT RUN {notRun}"
  -- 1: an observed difference. 2: no difference observed, but not every program was run.
  return if differ != 0 then 1 else if notRun != 0 then 2 else 0
