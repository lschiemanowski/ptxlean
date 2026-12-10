module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for floating-point `neg`

What the decoder of `PTXLean/Instructions/NegFloat.lean` says, with one example for each
probe on floating-point `neg` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); which `neg` is floating-point
`neg`; when the instruction is available; what it computes; and a kernel in which the
oracle chooses the NaN. The model is compared with an RTX 5090 in
`Tests/Instructions/NegFloatVectors.lean`.
-/

namespace PTX.Tests.Instructions.NegFloat

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-! ### Forms -/

-- negf-f32
example : verdict (ins "neg" ["f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- negf-ftz-f32
example : verdict (ins "neg" ["ftz", "f32"] [r "%f", r "%f"]) = .accepted := by decide +kernel
-- negf-f64
example : verdict (ins "neg" ["f64"] [r "%fd", r "%fd"]) = .accepted := by decide +kernel
-- negf-ftz-f64
example : verdict (ins "neg" ["ftz", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- negf-ftz-after-type: STRICTER
example : verdict (ins "neg" ["f32", "ftz"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-ftz-twice
example : verdict (ins "neg" ["ftz", "ftz", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-ftz-around-type
example : verdict (ins "neg" ["ftz", "f32", "ftz"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-rn
example : verdict (ins "neg" ["rn", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-rn-f64
example : verdict (ins "neg" ["rn", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- negf-rz-f64
example : verdict (ins "neg" ["rz", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- negf-sat-f64
example : verdict (ins "neg" ["sat", "f64"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- negf-ftz-sat
example : verdict (ins "neg" ["ftz", "sat", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-approx
example : verdict (ins "neg" ["approx", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-full
example : verdict (ins "neg" ["full", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-cc
example : verdict (ins "neg" ["cc", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-pred-modifier: STRICTER
example : verdict (ins "neg" ["pred", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-pred-after: STRICTER
example : verdict (ins "neg" ["f64", "pred"] [r "%fd", r "%fd"]) = .invalid := by decide +kernel
-- negf-ftz-pred: STRICTER
example : verdict (ins "neg" ["ftz", "pred", "f32"] [r "%f", r "%f"])
    = .invalid := by decide +kernel
-- negf-two-types
example : verdict (ins "neg" ["f32", "f64"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-type-twice
example : verdict (ins "neg" ["f32", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-half-and-single
example : verdict (ins "neg" ["f16", "f32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-single-and-bits
example : verdict (ins "neg" ["f32", "b32"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-ftz-f16: half-precision `neg` (9.7.4.5, `NegHalf.lean`)
example : verdict (ins "neg" ["ftz", "f16"] [r "%fh", r "%fh"]) = .accepted := by decide +kernel
-- negf-f32x2: COARSE
example : verdict (ins "neg" ["f32x2"] [r "%bd", r "%bd"]) = .undefined := by decide +kernel
-- negf-bits-registers
example : verdict (ins "neg" ["f32"] [r "%br", r "%br"]) = .accepted := by decide +kernel
-- negf-bits-source
example : verdict (ins "neg" ["ftz", "f32"] [r "%f", r "%br"]) = .accepted := by decide +kernel
-- negf-f64-bits
example : verdict (ins "neg" ["f64"] [r "%bd", r "%bd"]) = .accepted := by decide +kernel
-- negf-integer-registers
example : verdict (ins "neg" ["f32"] [r "%r", r "%r"]) = .invalid := by decide +kernel
-- negf-integer-source
example : verdict (ins "neg" ["f32"] [r "%f", r "%r"]) = .invalid := by decide +kernel
-- negf-signed-registers
example : verdict (ins "neg" ["f32"] [r "%s", r "%s"]) = .invalid := by decide +kernel
-- negf-f64-integer
example : verdict (ins "neg" ["f64"] [r "%d", r "%d"]) = .invalid := by decide +kernel
-- negf-double-source
example : verdict (ins "neg" ["f32"] [r "%f", r "%fd"]) = .invalid := by decide +kernel
-- negf-double-destination
example : verdict (ins "neg" ["f32"] [r "%fd", r "%f"]) = .invalid := by decide +kernel
-- negf-f64-single
example : verdict (ins "neg" ["f64"] [r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-half-register
example : verdict (ins "neg" ["f32"] [r "%fh", r "%fh"]) = .invalid := by decide +kernel
-- negf-packed-half-register
example : verdict (ins "neg" ["f32"] [r "%hx", r "%hx"]) = .invalid := by decide +kernel
-- negf-b16
example : verdict (ins "neg" ["f32"] [r "%bh", r "%bh"]) = .invalid := by decide +kernel
-- negf-constant
example : verdict (ins "neg" ["f32"] [r "%f", .atom (.imm (.f32Bits 0x3f800000))])
    = .accepted := by decide +kernel
-- negf-ftz-subnormal-constant
example : verdict (ins "neg" ["ftz", "f32"] [r "%f", .atom (.imm (.f32Bits 0x00000001))])
    = .accepted := by decide +kernel
-- negf-double-constant
example : verdict (ins "neg" ["f32"] [r "%f", .atom (.imm (.f64Bits 0x3ff0000000000000))])
    = .accepted := by decide +kernel
-- negf-decimal-constant
example : verdict (ins "neg" ["f32"] [r "%f", dec 1.5]) = .accepted := by decide +kernel
-- negf-integer-constant
example : verdict (ins "neg" ["f32"] [r "%f", n 1]) = .invalid := by decide +kernel
-- negf-hex-integer-constant
example : verdict (ins "neg" ["f32"] [r "%f", n 0x3f800000]) = .invalid := by decide +kernel
-- negf-warp-size
example : verdict (ins "neg" ["f32"] [r "%f", .const .warpSize]) = .invalid := by decide +kernel
-- negf-f64-constant
example : verdict (ins "neg" ["f64"] [r "%fd", .atom (.imm (.f64Bits 0x7ff8000000000000))])
    = .accepted := by decide +kernel
-- negf-f64-decimal-constant
example : verdict (ins "neg" ["f64"] [r "%fd", dec 1.5]) = .accepted := by decide +kernel
-- negf-f64-integer-constant
example : verdict (ins "neg" ["f64"] [r "%fd", n 1]) = .invalid := by decide +kernel
-- negf-single-constant-f64: STRICTER
example : verdict (ins "neg" ["f64"] [r "%fd", .atom (.imm (.f32Bits 0x3f800000))])
    = .invalid := by decide +kernel
-- negf-component-source
example : verdict (ins "neg" ["f32"] [r "%f", sel "%vf" 0]) = .accepted := by decide +kernel
-- negf-component-destination
example : verdict (ins "neg" ["f32"] [sel "%vf" 1, r "%f"]) = .accepted := by decide +kernel
-- negf-component-both
example : verdict (ins "neg" ["ftz", "f32"] [sel "%vf" 3, sel "%vf" 3])
    = .accepted := by decide +kernel
-- negf-bits-component-destination
example : verdict (ins "neg" ["f32"] [sel "%vb" 1, r "%br"]) = .accepted := by decide +kernel
-- negf-f64-component-destination
example : verdict (ins "neg" ["f64"] [sel "%vd" 0, r "%fd"]) = .accepted := by decide +kernel
-- negf-f64-component-source
example : verdict (ins "neg" ["f64"] [r "%bd", sel "%vd" 1]) = .accepted := by decide +kernel
-- negf-component-destination-guard: DEVICE
example : verdict (ins "neg" ["f32"] [sel "%vf" 1, r "%f"] (gd "%p"))
    = .undefined := by decide +kernel
-- negf-component-destination-guard-first: DEVICE
example : verdict (ins "neg" ["ftz", "f32"] [sel "%vf" 0, r "%f"] (gd "%p" true))
    = .undefined := by decide +kernel
-- negf-f64-component-destination-guard: DEVICE
example : verdict (ins "neg" ["f64"] [sel "%vd" 1, r "%fd"] (gd "%p"))
    = .undefined := by decide +kernel
-- negf-guard-not-ptx
example : verdict (ins "neg" ["f32"] [sel "%vf" 1, r "%fd"] (gd "%p"))
    = .invalid := by decide +kernel
-- negf-guard
example : verdict (ins "neg" ["f32"] [r "%f", r "%f"] (gd "%p")) = .accepted := by decide +kernel
-- negf-negated-guard
example : verdict (ins "neg" ["f64"] [r "%fd", r "%fd"] (gd "%p" true))
    = .accepted := by decide +kernel
-- negf-vector
example : verdict (ins "neg" ["f32"] [r "%f", r "%vf"]) = .invalid := by decide +kernel
-- negf-bucket
example : verdict (ins "neg" ["f32"] [.atom (.bucket), r "%f"]) = .invalid := by decide +kernel
-- negf-special-register
example : verdict (ins "neg" ["f32"] [r "%f", r "%laneid"]) = .invalid := by decide +kernel
-- negf-special-bits-register
example : verdict (ins "neg" ["f32"] [r "%f", r "%envreg0"]) = .invalid := by decide +kernel
-- negf-one-operand
example : verdict (ins "neg" ["f32"] [r "%f"]) = .invalid := by decide +kernel
-- negf-three-operands
example : verdict (ins "neg" ["f32"] [r "%f", r "%f", r "%f"]) = .invalid := by decide +kernel
-- negf-address-operand
example : verdict (ins "neg" ["f32"] [r "%f", .brackets [.atom (.ident "g")]])
    = .invalid := by decide +kernel
-- negf-variable
example : verdict (ins "neg" ["f32"] [r "%f", r "g"]) = .invalid := by decide +kernel
-- negf-variable-offset
example : verdict (ins "neg" ["f32"] [r "%f", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- negf-function: STRICTER
example : verdict (ins "neg" ["f32"] [r "%f", r "inc"]) = .invalid := by decide +kernel
-- negf-kernel: STRICTER
example : verdict (ins "neg" ["f64"] [r "%fd", r "k"]) = .invalid := by decide +kernel

/-! ### Which `neg` is floating-point `neg`

One that names `.f32` or `.f64` and that integer `neg` does not claim: so one that names no
integer type. Integer `neg` decodes as before, and a `neg` that names only a half-precision
type (9.7.4.5) is not defined yet. -/

open PTX.Instructions in
example : ([["f32"], ["ftz", "f32"], ["f64"], ["f32", "ftz"], ["sat", "f32"], ["f16", "f32"],
      ["f32", "f64"], ["s32"], ["s32", "f32"], ["u32"], [], ["ftz"], ["f16"], ["ftz", "f16"],
      ["f16x2"], ["bf16"], ["bf16x2"]].map fun mods => NegFloat.claims { opcode := "neg", mods })
    = [true, true, true, true, true, true, true, false, false, false, false, false, false,
       false, false, false, false] := by decide +kernel
open PTX.Instructions in
example : (NegFloat.claims { opcode := "abs", mods := ["f32"] },
    NegFloat.claims { opcode := "add", mods := ["f32"] }) = (false, false) := by decide +kernel

-- Integer `neg` decodes as before; half precision is half-precision `neg`'s (`NegHalf.lean`),
--   where an `.f16x2` register is not an operand of `.f16x2` (STRICTER).
example : ([verdict (ins "neg" ["s32"] [r "%s", r "%s"]),
    verdict (ins "neg" ["s64"] [r "%d", r "%bd"]),
    verdict (ins "neg" ["u32"] [r "%r", r "%r"]),
    verdict (ins "neg" ["s32", "f32"] [r "%s", r "%s"]),
    verdict (ins "neg" ["f16"] [r "%fh", r "%fh"]),
    verdict (ins "neg" ["ftz", "f16x2"] [r "%hx", r "%hx"]),
    verdict (ins "neg" ["bf16"] [r "%bh", r "%bh"]),
    verdict (ins "neg" ["bf16x2"] [r "%br", r "%br"])])
  = [.accepted, .accepted, .invalid, .invalid, .accepted, .invalid, .accepted,
     .accepted] := by decide +kernel

/-! ### What a form needs

"`neg.f32` supported on all target architectures"; "`neg.f64` requires `sm_13` or higher",
which is what the type `.f64` needs, and the form names its type. The kernel declares only
`.b32` and `.b64` registers, so that what is checked is the instruction. (`ptxas` of CUDA
13.2 has no target below `sm_75`, so there is no probe.) -/

def negOn (sm : Nat) (mods : List String) (name : String) : Bool :=
  (check PTX.Instructions.table PTX.Instructions.decoder
    (modOf [kernel [reg b32 "%br", reg b64 "%bd", ins "neg" mods [r name, r name], ret]]
      ⟨9, 2⟩ sm)).toOption.isSome

example : (negOn 10 ["f32"] "%br", negOn 10 ["ftz", "f32"] "%br", negOn 12 ["f64"] "%bd",
    negOn 13 ["f64"] "%bd", negOn 120 ["f64"] "%bd") = (true, true, false, true, true) := by
  decide +kernel

/-! ### What the forms compute

The operand and the result as encodings; `none` is a NaN, which the oracle chooses. -/

open PTX.Instructions in
/-- The encoding of `neg{.ftz}.f32` of an encoding; `none` for a NaN. -/
def single (ftz : Bool) (a : Nat) : Option Nat :=
  let fmt := FloatFormat.binary32
  match NegFloat.valueOf fmt ftz (fmt.decodeNat a) with
  | .nan => none
  | v    => fmt.encode? v

open PTX.Instructions in
/-- The same for `neg.f64`. -/
def double (a : Nat) : Option Nat :=
  let fmt := FloatFormat.binary64
  match NegFloat.valueOf fmt false (fmt.decodeNat a) with
  | .nan => none
  | v    => fmt.encode? v

-- The sign changes and nothing else: one, the zeros, the smallest and the largest
--   subnormal number, the smallest normal number, the largest number, the infinities.
example : [0x3f800000, 0xbf800000, 0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff,
    0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000].map (single false)
  = [some 0xbf800000, some 0x3f800000, some 0x80000000, some 0x00000000, some 0x80000001,
     some 0x00000001, some 0x807fffff, some 0x007fffff, some 0x80800000, some 0xff7fffff,
     some 0x7f7fffff, some 0xff800000, some 0x7f800000] := by decide +kernel

-- `.ftz`: a subnormal operand is a zero of its sign, whose negation is the zero of the other
--   sign; a normal one, a zero and an infinity are not flushed.
example : [0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000, 0x00000000,
    0x80000000, 0xff800000].map (single true)
  = [some 0x80000000, some 0x00000000, some 0x80000000, some 0x00000000, some 0x80800000,
     some 0x00800000, some 0x80000000, some 0x00000000, some 0x7f800000] := by decide +kernel

-- A NaN, quiet or signalling, of either sign, with or without `.ftz`, gives a NaN, which the
--   oracle chooses.
example : ([0x7fc00000, 0xffc00000, 0x7fc12345, 0x7f800001, 0xff800001, 0x7fffffff].map
      (single false),
    [0x7fc00000, 0x7f800001].map (single true))
  = ([none, none, none, none, none, none], [none, none]) := by decide +kernel

-- Double precision: the same, with the subnormal numbers kept.
example : [0x3ff0000000000000, 0x0000000000000000, 0x8000000000000000, 0x0000000000000001,
    0x800fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
    0xfff0000000000000, 0x7ff8000000000000, 0xfff0000000000001].map double
  = [some 0xbff0000000000000, some 0x8000000000000000, some 0x0000000000000000,
     some 0x8000000000000001, some 0x000fffffffffffff, some 0x8010000000000000,
     some 0xffefffffffffffff, some 0xfff0000000000000, some 0x7ff0000000000000, none,
     none] := by decide +kernel

-- Every encoding that is not a NaN gives the encoding with the sign bit changed, on 512
--   encodings of each format spread over the exponents, and with `.ftz` every normal one.
example : (List.range 512).all (fun i =>
    let a := i * 0x00800000 % 0x100000000 + i * 0x1235 % 0x800000
    FloatFormat.binary32.isNaNCode a || single false a == some (a ^^^ 0x80000000)) = true := by
  decide +kernel
example : (List.range 512).all (fun i =>
    let a := i * 0x00800000 % 0x100000000 + i * 0x1235 % 0x800000
    FloatFormat.binary32.isNaNCode a || a % 0x80000000 < 0x00800000 ||
      single true a == some (a ^^^ 0x80000000)) = true := by
  decide +kernel
example : (List.range 512).all (fun i =>
    let a := i * 0x0080000000000000 % 0x10000000000000000 + i * 0x123456789 % 0x10000000000000
    FloatFormat.binary64.isNaNCode a || double a == some (a ^^^ 0x8000000000000000)) = true := by
  decide +kernel

/-! ### The oracle chooses the NaN

```
0  mov.b32 %a, 0x7fc12345     // a NaN
1  neg.f32 %d, %a             // asks the oracle
2  neg.f32 %e, %b             // %b is 1.0: asks nothing
```

The step takes the answer as it comes. That an answer which is not a NaN is no behaviour is
the law `not_behaves_writeFloat_nan_bind` of `Instructions/Floats.lean`. -/

def kernelNeg : List Stmt :=
  [reg f32 "%a", reg f32 "%b", reg f32 "%d", reg f32 "%e",
   ins "mov" ["b32"] [r "%b", n 0x3f800000],
   ins "mov" ["b32"] [r "%a", n 0x7fc12345],
   ins "neg" ["f32"] [r "%d", r "%a"],
   ins "neg" ["f32"] [r "%e", r "%b"], ret]

def launch : Launch :=
  { entry := 0, grid := ⟨1, 1, 1⟩, block := ⟨1, 1, 1⟩,
    layout := { windows, vars := [], funcVars := [[]], funcs := [0x80000000] } }

def steps (m : LModule PTX.Instructions.Form) : Nat → Exec → Except Stop Exec
  | 0, s     => .ok s
  | k + 1, s => (Step.thread PTX.Instructions.semantics m ⟨0, 0⟩ s).bind (steps m k)

/-- After the two `mov` and then `k` more steps with these answers of the oracle: the
registers `%d` and `%e` and the answers that are left; or why a step stopped. -/
def withOracle (answers : List Nat) (k : Nat) :
    Option (Stop ⊕ (Option Nat × Option Nat × List Nat)) :=
  ((link PTX.Instructions.decoder (modOf [kernel kernelNeg])).toOption.bind fun m =>
    (Machine.init m launch { shared := [[]], frames := [[[]]] }).map (m, ·)).map fun (m, M) =>
      match (steps m 2 ⟨M, []⟩).bind fun s => steps m k { s with oracle := answers } with
      | .error e => .inl e
      | .ok s    =>
        match s.machine.thread? ⟨0, 0⟩ with
        | some t => .inr ((t.readReg ⟨2, ⟨f32, 1⟩⟩).map BitVec.toNat,
                          (t.readReg ⟨3, ⟨f32, 1⟩⟩).map BitVec.toNat, s.oracle)
        | none   => .inr (none, none, s.oracle)

-- Without an answer there is no step: a NaN result asks.
example : withOracle [] 1 = some (.inl .noAnswer) := by decide +kernel
-- The NaN the RTX 5090 gives from a register, and the operand with its sign changed, which
--   IEEE 754 would give, can each be the answer.
example : withOracle [0x7fffffff] 1 = some (.inr (some 0x7fffffff, none, [])) := by decide +kernel
example : withOracle [0xffc12345] 1 = some (.inr (some 0xffc12345, none, [])) := by decide +kernel
-- A number has one result and asks nothing: the next answer stays.
example : withOracle [0x7fffffff, 5] 2 = some (.inr (some 0x7fffffff, some 0xbf800000, [5])) := by
  decide +kernel

end PTX.Tests.Instructions.NegFloat
