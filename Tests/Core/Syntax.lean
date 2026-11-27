module

public import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Syntax`

The first part pins down constant expressions. Each example marked `ptxas` reproduces what
`ptxas` from CUDA 13.2 computed on 2026-11-17: the expression was written as the operand of
a `mov`, the kernel was run on an RTX 5090, and the register was read back.

Three markers flag disagreements:

* STRICTER: the definitions reject an expression that `ptxas` accepts (the value it gave is
  noted). A rejected expression makes a module invalid, which is always safe.
* DIFFERS: `ptxas` and the spec give different values; the definitions follow `ptxas`.
* SPEC ONLY: the definitions follow the spec where `ptxas` rejects the expression.

The second part writes out the tree of a small module by hand.
-/

namespace PTX.Tests.Syntax

/-! ## Notation for writing expressions in the examples

With these, an example reads almost like the PTX text: `((-i 1) &&& (-i 1)) >>> i 1` for
`(-1 & -1) >> 1`. An integer literal is written `i n`, or `U n` with the `U` suffix, and
Lean's operators stand in for the PTX ones: `&&&`, `|||`, `^^^`, `~~~`, `<<<`, `>>>`. -/

/-- An integer literal. -/
def i (n : Nat) : ConstExpr := .int n
instance : Neg ConstExpr := ⟨.un .neg⟩
instance : Complement ConstExpr := ⟨.un .compl⟩
instance : Add ConstExpr := ⟨.bin .add⟩
instance : Sub ConstExpr := ⟨.bin .sub⟩
instance : Mul ConstExpr := ⟨.bin .mul⟩
instance : Div ConstExpr := ⟨.bin .div⟩
instance : Mod ConstExpr := ⟨.bin .rem⟩
instance : AndOp ConstExpr := ⟨.bin .band⟩
instance : OrOp ConstExpr := ⟨.bin .bor⟩
instance : XorOp ConstExpr := ⟨.bin .bxor⟩
instance : HShiftLeft ConstExpr ConstExpr ConstExpr := ⟨.bin .shl⟩
instance : HShiftRight ConstExpr ConstExpr ConstExpr := ⟨.bin .shr⟩

/-- An integer literal with the `U` suffix. -/
def U (n : Nat) : ConstExpr := .int n true
/-- A decimal floating-point literal. -/
def F (q : Rat) : ConstExpr := .float q
def lnot (e : ConstExpr) : ConstExpr := .un .lnot e
def lt (a b : ConstExpr) : ConstExpr := .bin .lt a b
def eq (a b : ConstExpr) : ConstExpr := .bin .eq a b
def land (a b : ConstExpr) : ConstExpr := .bin .land a b
def lor (a b : ConstExpr) : ConstExpr := .bin .lor a b
def cond (c a b : ConstExpr) : ConstExpr := .cond c a b

/-- The value of an expression as the bits `ptxas` would put in a 64-bit register. -/
def bits (e : ConstExpr) : Option Nat :=
  match e.eval with
  | some (.s64 v) => some v.toNat
  | some (.u64 v) => some v.toNat
  | some (.f64 v) => some v.toNat
  | some (.f32 v) => some v.toNat
  | none          => none

/-! ## Integer expressions (`ptxas`) -/

-- Right shift is arithmetic on a signed value and logical on an unsigned one.
example : bits ((-i 1) >>> i 1) = some 0xffffffffffffffff := by decide +kernel
example : bits ((-U 1) >>> i 1) = some 0x7fffffffffffffff := by decide +kernel
example : bits (U 0x8000000000000000 >>> i 63) = some 1 := by decide +kernel
-- A literal too large for a signed 64-bit integer is unsigned.
example : bits (i 9223372036854775808 >>> i 63) = some 1 := by decide +kernel
example : bits ((-i 9223372036854775808) / (-i 1)) = some 0 := by decide +kernel

-- Bitwise operators keep the type given by the usual conversions (the text of 4.5.5).
-- Table 5 of the spec says the result is always unsigned; `ptxas` follows the text.
example : bits (((-i 1) &&& (-i 1)) >>> i 1) = some 0xffffffffffffffff := by decide +kernel
example : bits (((-i 1) ||| i 0) >>> i 1) = some 0xffffffffffffffff := by decide +kernel
example : bits (((-i 1) ^^^ i 0) >>> i 1) = some 0xffffffffffffffff := by decide +kernel
example : bits (((-i 1) &&& U 1) >>> i 60) = some 0 := by decide +kernel
-- Complement gives an unsigned result.
example : bits (~~~i 0 >>> i 1) = some 0x7fffffffffffffff := by decide +kernel
example : bits (~~~i 0 / i 2) = some 0x7fffffffffffffff := by decide +kernel

-- Division truncates toward zero; remainder works on unsigned values.
example : bits ((-i 7) / i 2) = some 0xfffffffffffffffd := by decide +kernel
example : bits ((-i 7) % i 2) = some 1 := by decide +kernel
example : bits (i 7 % (-i 2)) = some 7 := by decide +kernel
-- DIFFERS: the result of `%` is unsigned, so the subtraction and the shift below are
-- unsigned. Table 5 of the spec gives `%` a signed result, which would make this -1.
example : bits ((i 7 % i 3 - i 2) >>> i 1) = some 0x7fffffffffffffff := by decide +kernel
-- Division and remainder by zero are errors.
example : bits (i 5 / i 0) = none := by decide +kernel
example : bits (i 5 % i 0) = none := by decide +kernel

-- Addition wraps.
example : bits (i 0x7fffffffffffffff + i 1) = some 0x8000000000000000 := by decide +kernel
example : bits (i 1 <<< i 63) = some 0x8000000000000000 := by decide +kernel
example : bits (i 5 - i 3 - i 1) = some 1 := by decide +kernel
example : bits (i 2 + i 3 * i 4) = some 14 := by decide +kernel

-- Comparisons and logical operators give a signed 0 or 1.
example : bits (lnot (i 5)) = some 0 := by decide +kernel
example : bits (lnot (i 0)) = some 1 := by decide +kernel
example : bits (lt (i 3) (-i 1)) = some 0 := by decide +kernel
example : bits (lt (U 3) (-i 1)) = some 1 := by decide +kernel
example : bits (lt (-i 1) (U 0)) = some 0 := by decide +kernel
example : bits (eq (i 1) (U 1)) = some 1 := by decide +kernel
example : bits (land (i 2) (i 0)) = some 0 := by decide +kernel
example : bits (lor (i 2) (i 0)) = some 1 := by decide +kernel

-- Casts.
example : bits (ConstExpr.un .toU64 (-i 1) >>> i 1) = some 0x7fffffffffffffff := by
  decide +kernel
example : bits (ConstExpr.un .toS64 (-U 1) >>> i 1) = some 0xffffffffffffffff := by
  decide +kernel

-- The conditional, and the predefined constant.
example : bits (cond (i 1) (i 2) (i 3)) = some 2 := by decide +kernel
example : bits (cond (i 0) (i 2) (i 3)) = some 3 := by decide +kernel
example : bits ConstExpr.warpSize = some 32 := by decide +kernel

-- STRICTER: a shift count of 64 or more. `ptxas` reduces the count modulo 64 and gives
-- 1, 0xffffffffffffffff and 0x8000000000000000 for these three.
example : bits (i 1 <<< i 64) = none := by decide +kernel
example : bits ((-U 1) >>> i 64) = none := by decide +kernel
example : bits (i 1 <<< (-i 1)) = none := by decide +kernel
-- STRICTER: a literal of 2^64 or more. `ptxas` gives 0.
example : bits (i 18446744073709551616) = none := by decide +kernel
-- STRICTER: a conditional with one signed and one unsigned branch. The spec converts both
-- to unsigned, giving 0x7fffffffffffffff here; `ptxas` keeps the chosen branch signed and
-- gives 0xffffffffffffffff.
example : bits (cond (i 1) (-i 1) (U 0) >>> i 1) = none := by decide +kernel

/-! ## Floating-point expressions (`ptxas`) -/

example : bits (F (1 / 10) + F (2 / 10)) = some 0x3fd3333333333334 := by decide +kernel
example : bits (F 1 / F 3) = some 0x3fd5555555555555 := by decide +kernel
example : bits (F (1 / 10) * F 3) = some 0x3fd3333333333334 := by decide +kernel
example : bits (F 2 - F (1 / 10) - F (1 / 10)) = some 0x3ffccccccccccccc := by decide +kernel
example : bits (F 1500) = some 0x4097700000000000 := by decide +kernel
example : bits (-(F 0)) = some 0x8000000000000000 := by decide +kernel
example : bits (-(ConstExpr.f64Bits 0x3FF0000000000000)) = some 0xbff0000000000000 := by
  decide +kernel
example : bits (ConstExpr.f64Bits 0x3FF0000000000000 + F 1) = some 0x4000000000000000 := by
  decide +kernel
-- A comparison of two doubles is an integer.
example : (lt (F (1 / 2)) (F 1)).eval = some (.s64 1) := by decide +kernel
example : (eq (F (1 / 2)) (F (1 / 2))).eval = some (.s64 1) := by decide +kernel

-- Rejected, as by `ptxas`: division by zero, mixing integers and doubles, logical negation
-- of a double, an exact single-precision constant inside an expression, and literals out
-- of range (too large, or too small for a normal double and not a double themselves).
example : bits (F 1 / F 0) = none := by decide +kernel
example : bits (i 1 + F (1 / 2)) = none := by decide +kernel
example : bits (lnot (F (1 / 2))) = none := by decide +kernel
example : bits (ConstExpr.f32Bits 0x3F800000 + F 1) = none := by decide +kernel
example : bits (-(ConstExpr.f32Bits 0x3F800000)) = none := by decide +kernel
example : bits (F (10 ^ 400)) = none := by decide +kernel
example : bits (F (49 / 10 ^ 325)) = none := by decide +kernel
example : bits (F (1 / 10 ^ 400)) = none := by decide +kernel
-- The limits of the range (`scripts/probes/literals.sh`). At the top, the midpoint between the largest double and 2^1024
-- is rejected, and anything below it is the largest double.
example : bits (F (2 ^ 1024 - 2 ^ 971)) = some 0x7fefffffffffffff := by decide +kernel
example : bits (F (2 ^ 1024 - 2 ^ 970)) = none := by decide +kernel
example : bits (F (2 ^ 1024 - 2 ^ 970 - 1 / 2)) = some 0x7fefffffffffffff := by decide +kernel
-- At the bottom, a number below the smallest normal double is accepted if it is a double:
-- three times the smallest subnormal number, and the largest subnormal number.
example : bits (F (3 / 2 ^ 1074)) = some 3 := by decide +kernel
example : bits (F ((2 ^ 52 - 1) / 2 ^ 1074)) = some 0x000fffffffffffff := by decide +kernel
-- Half the smallest subnormal number is not a double, and is rejected.
example : bits (F (1 / 2 ^ 1075)) = none := by decide +kernel
-- So is `2^-1022 - 2^-1075`, although the nearest double is the normal `2^-1022`. One step
-- closer to it, at `2^-1022 - 2^-1076`, the literal is accepted.
example : bits (F ((2 ^ 53 - 1) / 2 ^ 1075)) = none := by decide +kernel
example : bits (F ((2 ^ 54 - 1) / 2 ^ 1076)) = some 0x0010000000000000 := by decide +kernel
example : bits (cond (F (1 / 2)) (F 1) (F 2)) = none := by decide +kernel

-- SPEC ONLY: a conditional choosing between two doubles (Table 5). `ptxas` rejects it.
example : bits (cond (i 1) (F (1 / 2)) (F (1 / 4))) = some 0x3fe0000000000000 := by
  decide +kernel

/-! ## A constant at its use (`ptxas`, with `mov`) -/

/-- The bits a constant expression gives for an operand of type `t`. -/
def use (e : ConstExpr) (t : DataType) : Option Nat :=
  (e.eval.bind (·.toBits? t)).map (·.toNat)

open DataType in
section
-- Integers are cut to the width of the type, without a range check.
example : use (-i 1) u32 = some 0xffffffff := by decide +kernel
example : use (i 0x1FFFFFFFF) u32 = some 0xffffffff := by decide +kernel
example : use (i 4294967295) s32 = some 0xffffffff := by decide +kernel
example : use (i 65537) u16 = some 1 := by decide +kernel
example : use (-i 1) u16 = some 0xffff := by decide +kernel
example : use (i 0x12345) b16 = some 0x2345 := by decide +kernel
-- For `.b128` the 64 bits of the constant are the low half and the high half is zero,
-- also for a negative constant (scripts/probes/operands.ptx).
example : use (i 1) b128 = some 1 := by decide +kernel
example : use (-i 1) b128 = some 0xffffffff_ffffffff := by decide +kernel
example : use (F 1) b128 = none := by decide +kernel
-- A predicate is true for any nonzero integer.
example : use (i 2) pred = some 1 := by decide +kernel
example : use (i 0) pred = some 0 := by decide +kernel
example : use (-i 1) pred = some 1 := by decide +kernel

-- A double is rounded to nearest for `.f32`.
example : use (F (1 / 10)) f32 = some 0x3dcccccd := by decide +kernel
example : use (F 1) f32 = some 0x3f800000 := by decide +kernel
example : use (ConstExpr.f64Bits 0x3FB999999999999A) f32 = some 0x3dcccccd := by decide +kernel
example : use (F 16777217) f32 = some 0x4b800000 := by decide +kernel
example : use (F (10 ^ 39)) f32 = some 0x7f800000 := by decide +kernel
example : use (-(F (1 / 10 ^ 46))) f32 = some 0x80000000 := by decide +kernel
example : use (F (1 / 10)) f64 = some 0x3fb999999999999a := by decide +kernel
-- Bit types take the encoding of a constant of their own width.
example : use (ConstExpr.f32Bits 0x3DCCCCCD) f32 = some 0x3dcccccd := by decide +kernel
example : use (ConstExpr.f32Bits 0x3F800000) b32 = some 0x3f800000 := by decide +kernel
example : use (F 1) b64 = some 0x3ff0000000000000 := by decide +kernel
example : use (ConstExpr.f64Bits 0x3FF0000000000000) b64 = some 0x3ff0000000000000 := by
  decide +kernel

-- Integers and floating-point constants do not stand in for each other.
example : use (i 1) f32 = none := by decide +kernel
example : use (i 1) f64 = none := by decide +kernel
example : use (F (3 / 2)) s64 = none := by decide +kernel
example : use (F (5 / 2)) u32 = none := by decide +kernel
example : use (F 1) b32 = none := by decide +kernel
example : use (ConstExpr.f64Bits 0x3FF0000000000000) b32 = none := by decide +kernel
example : use (ConstExpr.f32Bits 0x3F800000) b64 = none := by decide +kernel
example : use (ConstExpr.f32Bits 0x3F800000) s32 = none := by decide +kernel

-- STRICTER: an exact single-precision constant for `.f64` (`ptxas` zero-extends its 32
-- bits: 0x3dcccccd).
example : use (ConstExpr.f32Bits 0x3DCCCCCD) f64 = none := by decide +kernel

-- A NaN double for `.f32` keeps its sign and the upper 23 bits of its payload, and becomes
-- quiet. The spec does not say which NaN it becomes; these are the values of
-- `scripts/probes/nan-const.ptx` on an RTX 5090.
example : [0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001, 0x7ff4000000000000,
           0x7ff8000020000000, 0x7ff8000010000000, 0x7fffffffffffffff, 0xfff0000000000001,
           0x7ffaaaaaaaaaaaaa, 0x7ff7ffffe0000000].map (fun v => use (ConstExpr.f64Bits v) f32)
    = [0x7fc00000, 0xffc00000, 0x7fc00000, 0x7fe00000, 0x7fc00001, 0x7fc00000, 0x7fffffff,
       0xffc00000, 0x7fd55555, 0x7fffffff].map some := by decide +kernel
-- The low bit of this payload is lost.
example : use (ConstExpr.f64Bits 0x7FF8000000000001) f32 = some 0x7fc00000 := by decide +kernel
end

/-! ## A module, written out

The tree of the following module, which `ptxas` assembles. It has a global with an
initializer, a device function with a loop, and a kernel that calls the function through a
parameter block and stores a two-element vector.

```
.version 9.2
.target sm_120
.address_size 64

.global .align 4 .f32 bias[2] = { 0.5, 0f3F800000 };

.func (.param .b32 func_retval0) fact (.param .b32 n)
{
	.reg .pred %p<3>;
	.reg .b32 %r<4>;
	ld.param.b32 %r2, [n];
	setp.lt.u32 %p1, %r2, 2;
	mov.b32 %r3, 1;
	@%p1 bra $L_done;
$L_loop:
	add.s32 %r1, %r2, -1;
	mul.lo.s32 %r3, %r2, %r3;
	setp.gt.u32 %p2, %r2, 2;
	mov.b32 %r2, %r1;
	@%p2 bra $L_loop;
$L_done:
	st.param.b32 [func_retval0], %r3;
	ret;
}

.visible .entry scale (.param .u64 .ptr .align 4 out, .param .u32 n) .maxntid 64
{
	.reg .b32 %r<4>;
	.reg .b64 %rd<3>;
	ld.param.u64 %rd1, [out];
	ld.param.u32 %r1, [n];
	{
	.param .b32 param0;
	.param .b32 retval0;
	st.param.b32 [param0], %r1;
	call.uni (retval0), fact, (param0);
	ld.param.b32 %r2, [retval0];
	}
	mov.u32 %r3, %tid.x;
	mul.wide.u32 %rd2, %r3, 8;
	add.s64 %rd1, %rd1, %rd2;
	st.global.v2.b32 [%rd1], {%r2, 0};
	ret;
}
```
-/

@[expose] public section

/-- A scalar declaration. -/
def decl (space : StateSpace) (t : DataType) (name : String) (count : Option Nat := none) :
    VarDecl :=
  { space, type := .data ⟨t, 1⟩, name, count }

/-- An instruction statement. -/
def ins (opcode : String) (mods : List String) (operands : List Operand)
    (guard : Option Guard := none) : Stmt :=
  .instr { guard, opcode, mods, operands }

def r (name : String) : Operand := .name name
def n (k : Nat) : Operand := .const (.int k)
def mem (name : String) : Operand := .brackets [.atom (.ident name)]

open DataType in
def fact : Function where
  kind := .func
  name := "fact"
  ret := [decl .param b32 "func_retval0"]
  params := [decl .param b32 "n"]
  body := some [
    .decl (decl .reg pred "%p" (count := some 3)),
    .decl (decl .reg b32 "%r" (count := some 4)),
    ins "ld" ["param", "b32"] [r "%r2", mem "n"],
    ins "setp" ["lt", "u32"] [r "%p1", r "%r2", n 2],
    ins "mov" ["b32"] [r "%r3", n 1],
    ins "bra" [] [r "$L_done"] (guard := some { pred := "%p1" }),
    .label "$L_loop",
    ins "add" ["s32"] [r "%r1", r "%r2", .const (.un .neg (.int 1))],
    ins "mul" ["lo", "s32"] [r "%r3", r "%r2", r "%r3"],
    ins "setp" ["gt", "u32"] [r "%p2", r "%r2", n 2],
    ins "mov" ["b32"] [r "%r2", r "%r1"],
    ins "bra" [] [r "$L_loop"] (guard := some { pred := "%p2" }),
    .label "$L_done",
    ins "st" ["param", "b32"] [mem "func_retval0", r "%r3"],
    ins "ret" [] []]

open DataType in
def scale : Function where
  kind := .entry
  linkage := .visible
  name := "scale"
  params := [
    { space := .param, type := .data ⟨u64, 1⟩, ptr := some { align := some 4 }, name := "out" },
    decl .param u32 "n"]
  tuning := [{ name := "maxntid", args := [64] }]
  body := some [
    .decl (decl .reg b32 "%r" (count := some 4)),
    .decl (decl .reg b64 "%rd" (count := some 3)),
    ins "ld" ["param", "u64"] [r "%rd1", mem "out"],
    ins "ld" ["param", "u32"] [r "%r1", mem "n"],
    .blockOpen,
    .decl (decl .param b32 "param0"),
    .decl (decl .param b32 "retval0"),
    ins "st" ["param", "b32"] [mem "param0", r "%r1"],
    ins "call" ["uni"] [.parens [.ident "retval0"], r "fact", .parens [.ident "param0"]],
    ins "ld" ["param", "b32"] [r "%r2", mem "retval0"],
    .blockClose,
    ins "mov" ["u32"] [r "%r3", .atom (.ident "%tid" (some 0))],
    ins "mul" ["wide", "u32"] [r "%rd2", r "%r3", n 8],
    ins "add" ["s64"] [r "%rd1", r "%rd1", r "%rd2"],
    ins "st" ["global", "v2", "b32"] [mem "%rd1", .braces [.ident "%r2", .imm (.int 0)]],
    ins "ret" [] []]

open DataType in
def sample : Module where
  version := ⟨9, 2⟩
  target := { arch := ⟨120, .base⟩ }
  addressSize := some .a64
  items := [
    .var { space := .global, align := some 4, type := .data ⟨f32, 1⟩, name := "bias",
           dims := [some 2],
           init := [.open, .value (.const (.float (1 / 2))),
                    .value (.const (.f32Bits 0x3F800000)), .close] },
    .func fact,
    .func scale]

end

-- The header gives the configuration.
example : sample.config = { version := ⟨9, 2⟩, arch := ⟨120, .base⟩, addressSize := .a64 } := by
  decide +kernel
example : sample.config.targetValid = true := by decide +kernel
-- Without `.address_size` the address size is 32 bits.
example : ({ sample with addressSize := none } : Module).config.addressSize = .a32 := by
  decide +kernel

example : sample.functions.map (·.name) = ["fact", "scale"] := by decide +kernel
example : sample.entries.map (·.name) = ["scale"] := by decide +kernel
example : sample.variables.map (·.name) = ["bias"] := by decide +kernel
example : fact.instrs.length = 11 := by decide +kernel
example : scale.instrs.length = 10 := by decide +kernel
example : scale.instrs.map (·.opcode)
    = ["ld", "ld", "st", "call", "ld", "mov", "mul", "add", "st", "ret"] := by decide +kernel

-- Address operands in the forms of 6.4.1.
example : (mem "n").asAddress? = some (some "n", .int 0) := by decide +kernel
example : Operand.asAddress? (.brackets [.atom (.sum "%rd4" (.int 16))])
    = some (some "%rd4", .int 16) := by decide +kernel
example : Operand.asAddress? (.brackets [.atom (.imm (.int 4096))]) = some (none, .int 4096) := by
  decide +kernel
example : (r "%r1").asAddress? = none := by decide +kernel

-- The initializer of `bias` holds the two constants 0.5 and 1.0 as single-precision bits.
example : [ConstExpr.float (1 / 2), .f32Bits 0x3F800000].map (fun e => use e DataType.f32)
    = [some 0x3f000000, some 0x3f800000] := by decide +kernel

end PTX.Tests.Syntax
