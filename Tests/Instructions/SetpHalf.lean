module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for half-precision `setp`

What the decoder of `PTXLean/Instructions/SetpHalf.lean` says, with one example for each
probe on half-precision `setp` of `scripts/probes/instructions.sh` with a name that begins
with `setph-`, under the same name (`Tests/Instructions/Common.lean` says how to read them;
the cases named `setp-half-*`, `setp-f16` and the like are in `Tests/Instructions/Setp.lean`);
what the comparisons say; and from which version and on which targets the forms are there.
The results of the device on the cases of `scripts/probes/setp-half.py` are in
`Tests/Instructions/SetpHalfVectors.lean`, checked by the kernel.
-/

namespace PTX.Tests.Instructions.SetpHalf

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions

/-- The verdict on one instruction in the kernel of the probes with two more registers, as
`probeh` of `scripts/probes/instructions.sh` has them: `%vfh` `.v2 .f16` and `%vhx`
`.v2 .f16x2`. -/
def verdictH (i : Stmt) : Verdict :=
  verdictOf [.decl { decl .reg f16 "%vfh" with type := .data ⟨f16, 2⟩ },
             .decl { decl .reg f16x2 "%vhx" with type := .data ⟨f16x2, 2⟩ }, i]

/-- The pair `%p|%p2`. -/
def pq : Operand := .alt (.ident "%p") (.ident "%p2")

/-! ### Destinations -/

-- setph-bucket
example : verdict (ins "setp" ["eq", "f16"] [.atom .bucket, r "%fh", r "%fh"])
    = .accepted := by decide +kernel
-- setph-bucket-first
example : verdict (ins "setp" ["eq", "f16x2"] [.alt .bucket (.ident "%p"), r "%br", r "%br"])
    = .accepted := by decide +kernel
-- setph-bucket-second
example : verdict (ins "setp" ["eq", "f16x2"] [.alt (.ident "%p") .bucket, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- setph-bucket-both
example : verdict (ins "setp" ["eq", "f16x2"] [.alt .bucket .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setph-pair-same: PART: which of the two results the register holds is not said
example : verdict (ins "setp" ["eq", "f16x2"] [.alt (.ident "%p") (.ident "%p"), r "%br", r "%br"])
    = .undefined := by decide +kernel
-- setph-bucket-alone-f16x2: STRICTER: the spec writes `p|q` for the types with two lanes
example : verdict (ins "setp" ["eq", "f16x2"] [.atom .bucket, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setph-guarded-bucket: DEVICE: `ptxas` crashes (docs/deviations.md, A11)
example : verdict (ins "setp" ["eq", "f16"] [.atom .bucket, r "%fh", r "%fh"] (gd "%p2"))
    = .undefined := by decide +kernel
-- setph-guarded-bucket-first: DEVICE: `ptxas` crashes
example : verdict (ins "setp" ["eq", "f16x2"] [.alt .bucket (.ident "%p"), r "%br", r "%br"] (gd "%p2"))
    = .undefined := by decide +kernel
-- setph-guarded-bucket-second
example : verdict (ins "setp" ["eq", "f16x2"] [.alt (.ident "%p") .bucket, r "%br", r "%br"] (gd "%p2"))
    = .accepted := by decide +kernel
-- setph-guarded
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh", r "%fh"] (gd "%p2"))
    = .accepted := by decide +kernel
-- setph-guarded-not
example : verdict (ins "setp" ["eq", "and", "bf16x2"] [pq, r "%br", r "%br", r "%p2"] (gd "%p2" true))
    = .accepted := by decide +kernel
-- setph-dst-b16
example : verdict (ins "setp" ["eq", "f16"] [r "%bh", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-f16-bucket-second: STRICTER: the spec writes `p` alone for `.f16` and `.bf16`
example : verdict (ins "setp" ["eq", "f16"] [.alt (.ident "%p") .bucket, r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-bf16-bucket-second: STRICTER
example : verdict (ins "setp" ["eq", "and", "bf16"] [.alt (.ident "%p") .bucket, r "%bh", r "%bh", r "%p2"])
    = .invalid := by decide +kernel
-- setph-f16-bucket-first
example : verdict (ins "setp" ["eq", "f16"] [.alt .bucket (.ident "%p"), r "%fh", r "%fh"])
    = .invalid := by decide +kernel

/-! ### Comparisons and modifiers -/

-- setph-num-bf16
example : verdict (ins "setp" ["num", "bf16"] [r "%p", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- setph-geu-ftz-f16x2
example : verdict (ins "setp" ["geu", "ftz", "f16x2"] [pq, r "%br", r "%br"])
    = .accepted := by decide +kernel
-- setph-ls-f16x2
example : verdict (ins "setp" ["ls", "f16x2"] [pq, r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setph-two-types
example : verdict (ins "setp" ["eq", "f16", "f16"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-f16-bf16
example : verdict (ins "setp" ["eq", "f16", "bf16"] [r "%p", r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- setph-rn
example : verdict (ins "setp" ["eq", "rn", "f16"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-ftz-twice
example : verdict (ins "setp" ["eq", "ftz", "ftz", "f16"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-bool-ftz
example : verdict (ins "setp" ["eq", "and", "ftz", "f16"] [r "%p", r "%fh", r "%fh", r "%p2"])
    = .accepted := by decide +kernel
-- setph-ftz-last: STRICTER: the syntax has `setp.CmpOp{.BoolOp}{.ftz}.type`, in this order
example : verdict (ins "setp" ["eq", "f16", "ftz"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-ftz-first: STRICTER
example : verdict (ins "setp" ["ftz", "eq", "f16"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-bool-first: STRICTER
example : verdict (ins "setp" ["and", "eq", "f16"] [r "%p", r "%fh", r "%fh", r "%p2"])
    = .invalid := by decide +kernel
-- setph-bool-last: STRICTER
example : verdict (ins "setp" ["eq", "f16", "and"] [r "%p", r "%fh", r "%fh", r "%p2"])
    = .invalid := by decide +kernel
-- setph-ftz-before-bool: STRICTER
example : verdict (ins "setp" ["eq", "ftz", "and", "f16"] [r "%p", r "%fh", r "%fh", r "%p2"])
    = .invalid := by decide +kernel
-- setph-pred-mod: STRICTER: `.pred` is no modifier of `setp`
example : verdict (ins "setp" ["eq", "pred", "f16"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-pred-last: STRICTER
example : verdict (ins "setp" ["eq", "f16", "pred"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-two-bool
example : verdict (ins "setp" ["eq", "and", "or", "f16"] [r "%p", r "%fh", r "%fh", r "%p2"])
    = .invalid := by decide +kernel
-- setph-bool-no-c
example : verdict (ins "setp" ["eq", "and", "f16"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setph-c-no-bool
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh", r "%fh", r "%p2"])
    = .invalid := by decide +kernel

/-! ### Sources -/

-- setph-b16-f16
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh", r "%bh"])
    = .accepted := by decide +kernel
-- setph-comp-f16
example : verdictH (ins "setp" ["eq", "f16"] [r "%p", sel "%vfh" 0, sel "%vfh" 1])
    = .accepted := by decide +kernel
-- setph-comp-b16
example : verdict (ins "setp" ["eq", "f16"] [r "%p", sel "%vh" 0, sel "%vh" 1])
    = .accepted := by decide +kernel
-- setph-comp-b32
example : verdict (ins "setp" ["eq", "f16x2"] [pq, sel "%vb" 0, sel "%vb" 1])
    = .accepted := by decide +kernel
-- setph-f16x2-reg: STRICTER: the operands of `.f16x2` "have type `.b32`"
example : verdict (ins "setp" ["eq", "f16x2"] [pq, r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- setph-f16x2-comp: STRICTER
example : verdictH (ins "setp" ["eq", "f16x2"] [pq, sel "%vhx" 0, sel "%vhx" 1])
    = .invalid := by decide +kernel
-- setph-bf16x2-f16x2-reg
example : verdict (ins "setp" ["eq", "bf16x2"] [pq, r "%hx", r "%hx"])
    = .invalid := by decide +kernel
-- setph-f16-b32
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%br", r "%fh"])
    = .invalid := by decide +kernel
-- setph-f16-f32
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%f", r "%fh"])
    = .invalid := by decide +kernel
-- setph-f16-b64
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%bd", r "%fh"])
    = .invalid := by decide +kernel
-- setph-f16x2-b64
example : verdict (ins "setp" ["eq", "f16x2"] [pq, r "%bd", r "%br"])
    = .invalid := by decide +kernel
-- setph-bf16-u16
example : verdict (ins "setp" ["eq", "bf16"] [r "%p", r "%h", r "%bh"])
    = .invalid := by decide +kernel
-- setph-sreg
example : verdict (ins "setp" ["eq", "f16"] [r "%p", sel "%tid" 0, r "%fh"])
    = .invalid := by decide +kernel
-- setph-const-hex
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%bh", n 0x3c00])
    = .invalid := by decide +kernel
-- setph-const-single
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh", .const (.f32Bits 0x3f800000)])
    = .invalid := by decide +kernel
-- setph-const-f16x2
example : verdict (ins "setp" ["eq", "f16x2"] [pq, r "%br", n 0])
    = .invalid := by decide +kernel
-- setph-var-offset
example : verdict (ins "setp" ["eq", "f16"] [r "%p", .atom (.sum "g" (.int 4)), r "%fh"])
    = .invalid := by decide +kernel
-- setph-func: STRICTER: a function name is an operand of `call` and of `mov` (6.4.4)
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "inc", r "%fh"])
    = .invalid := by decide +kernel
-- setph-kernel: STRICTER
example : verdict (ins "setp" ["eq", "f16x2"] [pq, r "%br", r "k"])
    = .invalid := by decide +kernel

/-! ### The third source -/

-- setph-c-const
example : verdict (ins "setp" ["eq", "and", "f16"] [r "%p", r "%fh", r "%fh", n 1])
    = .accepted := by decide +kernel
-- setph-c-const-f16x2
example : verdict (ins "setp" ["lt", "and", "f16x2"] [pq, r "%br", r "%br", n 1])
    = .accepted := by decide +kernel
-- setph-c-const-high: DEVICE: true by the spec, false on the device (D4)
example : verdict (ins "setp" ["eq", "and", "f16"] [r "%p", r "%fh", r "%fh", n 0x100000000])
    = .undefined := by decide +kernel
-- setph-c-const-bf16: `ptxas` takes no constant third source with the `.bf16` types
example : verdict (ins "setp" ["lt", "and", "bf16"] [r "%p", r "%bh", r "%bh", n 1])
    = .invalid := by decide +kernel
-- setph-c-const-bf16x2
example : verdict (ins "setp" ["lt", "and", "bf16x2"] [pq, r "%br", r "%br", n 0])
    = .invalid := by decide +kernel
-- setph-c-not-bf16x2
example : verdict (ins "setp" ["lt", "and", "bf16x2"] [pq, r "%br", r "%br", .atom (.not "%p2")])
    = .accepted := by decide +kernel
-- setph-c-dest
example : verdict (ins "setp" ["eq", "and", "f16x2"] [pq, r "%br", r "%br", r "%p"])
    = .accepted := by decide +kernel
-- setph-c-var-offset
example : verdict (ins "setp" ["eq", "and", "f16"] [r "%p", r "%fh", r "%fh", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- setph-c-u32
example : verdict (ins "setp" ["eq", "and", "f16"] [r "%p", r "%fh", r "%fh", r "%r"])
    = .invalid := by decide +kernel

/-! ### What the comparisons say -/

open PTX.Instructions PTX.Instructions.SetpHalf in
section

open Setp (Cmp)

-- binary16: 1.0 < 2.0, `-0` equals `+0`, minus infinity is below the lowest number.
example : holds .lt false f16 0x3c00#16 0x4000#16 0 = true := by decide +kernel
example : holds .eq false f16 0x8000#16 0x0000#16 0 = true := by decide +kernel
example : holds .lt false f16 0xfc00#16 0xfbff#16 0 = true := by decide +kernel
-- The format with 8 exponent bits reads the same bits otherwise: `0x3f80` is 1.0 there and
-- `0x4000` 2.0, and `0x3c00` is 1.0 in binary16 and 2^-7 there.
example : holds .lt false bf16 0x3f80#16 0x4000#16 0 = true := by decide +kernel
example : (holds .gt false f16 0x3c00#16 0x3f80#16 0, holds .gt false bf16 0x3c00#16 0x3f80#16 0)
    = (false, false) := by decide +kernel
example : holds .lt false bf16 0x3c00#16 0x3f80#16 0 = true := by decide +kernel

-- With a NaN every ordered comparison is false, `ne` among them, every unordered one true;
-- a signalling NaN (`0x7c01`) is a NaN like a quiet one.
example : [Cmp.eq, .ne, .lt, .le, .gt, .ge, .num].map
    (holds · false f16 0x7e00#16 0x3c00#16 0) = List.replicate 7 false := by decide +kernel
example : [Cmp.equ, .neu, .ltu, .leu, .gtu, .geu, .nan].map
    (holds · false f16 0x3c00#16 0x7c01#16 0) = List.replicate 7 true := by decide +kernel
example : [Cmp.eq, .ne, .lt, .le, .gt, .ge, .num].map
    (holds · false bf16 0xff81#16 0x3f80#16 0) = List.replicate 7 false := by decide +kernel

-- `.ftz`: the smallest subnormal number is above zero, and with `.ftz` it is zero; the
-- smallest normal number (`0x0400`) is not flushed.
example : holds .gt false f16 0x0001#16 0x0000#16 0 = true := by decide +kernel
example : holds .gt true f16 0x0001#16 0x0000#16 0 = false := by decide +kernel
example : holds .eq true f16 0x83ff#16 0x0000#16 0 = true := by decide +kernel
example : holds .gt true f16 0x0400#16 0x0000#16 0 = true := by decide +kernel

-- A packed type: element 0 is in the low 16 bits. `a = (1.0, 2.0)`, `b = (2.0, 1.0)`:
-- `lt` holds of element 0 and not of element 1.
example : compares .lt false f16x2 0x40003c00#32 0x3c004000#32 = [true, false] := by decide +kernel
example : compares .lt false bf16x2 0x40003f80#32 0x3f804000#32 = [true, false] := by decide +kernel
-- `.ftz` in each element.
example : compares .gt true f16x2 0x00010001#32 0x00000000#32 = [false, false] := by decide +kernel
example : compares .gt false f16x2 0x00010400#32 0x00000000#32 = [true, true] := by decide +kernel

/-- The edges of binary16 that `scripts/probes/setp-half.py` runs. -/
def edgesF16 : List (BitVec 16) :=
  [0x0000, 0x8000, 0x3C00, 0xBC00, 0x4000, 0x0001, 0x03FF, 0x8001, 0x83FF, 0x0400, 0x8400,
   0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E00, 0x7C01, 0xFE00, 0xFC01]

/-- The fourteen comparisons. -/
def cmps : List Cmp :=
  [.eq, .ne, .lt, .le, .gt, .ge, .equ, .neu, .ltu, .leu, .gtu, .geu, .num, .nan]

-- For `.f16` the comparison is the one `setp` (9.7.7.2) makes for a 16-bit floating-point
-- type, with `.ftz` and without, on every pair of the edges.
example : [false, true].all fun ftz => cmps.all fun c => edgesF16.all fun x => edgesF16.all fun y =>
    holds c ftz f16 x y 0 == Setp.holds c ftz f16 x y := by decide +kernel

/-- A form for the results: only the comparison, `.ftz`, the type and the operator count. -/
def form (cmp : Cmp) (op : Option Setp.BoolOp) (ftz : Bool) (t : DataType) : SetpHalf.Form :=
  ⟨cmp, ftz, t, .bucket, if t.count == 2 then some .bucket else none, .bucket, .bucket,
    op.map (·, .bucket)⟩

-- `p = BoolOp(t[0], c)`, `q = BoolOp(t[1], c)`: with `a = (1.0, 2.0)` and `b = (2.0, 1.0)`,
-- `t = (true, false)`.
example : results (form .lt none false f16x2) 0x40003c00#32 0x3c004000#32 false = (true, false) := by
  decide +kernel
example : [false, true].map (results (form .lt (some .and) false f16x2) 0x40003c00#32 0x3c004000#32)
    = [(false, false), (true, false)] := by decide +kernel
example : [false, true].map (results (form .lt (some .or) false f16x2) 0x40003c00#32 0x3c004000#32)
    = [(true, false), (true, true)] := by decide +kernel
example : [false, true].map (results (form .lt (some .xor) false bf16x2) 0x40003f80#32 0x3f804000#32)
    = [(true, false), (false, true)] := by decide +kernel
-- Not the complement, as in 9.7.7.2: where both elements compare alike, `q` is `p`.
example : results (form .lt none false f16x2) 0x3c003c00#32 0x40004000#32 false = (true, true) := by
  decide +kernel
-- A scalar type: `p` is the comparison of the whole value.
example : [false, true].map (fun c => (results (form .nan (some .xor) false bf16) 0x7fc1#16 0x3f80#16 c).1)
    = [true, false] := by decide +kernel

end

/-! ### Availability

"Introduced in PTX ISA version 4.2" and "Requires `sm_53` or higher"; the `.bf16` forms from
PTX 7.8 on `sm_90`. -/

open PTX.Instructions in
example : (SetpHalf.features ⟨.lt, true, f16, .bucket, none, .bucket, .bucket, none⟩,
    SetpHalf.features ⟨.nan, false, bf16x2, .bucket, some .bucket, .bucket, .bucket, none⟩,
    SetpHalf.features ⟨.eq, false, bf16, .bucket, none, .bucket, .bucket, none⟩)
    = ([⟨".f16"⟩, halfFeature], [⟨".bf16x2"⟩, SetpHalf.bf16x2Feature],
       [⟨".bf16"⟩, SetpHalf.bf16Feature]) := by decide +kernel

/-- A kernel with one half-precision `setp` of these modifiers, with sources of the register
type `t` and the pair of destinations if `pair`, is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) (t : DataType) (pair : Bool) :
    Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg pred "%p", reg pred "%q", reg t "%x",
        ins "setp" mods [if pair then .alt (.ident "%p") (.ident "%q") else r "%p",
          r "%x", r "%x"], ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨75, .base⟩), (⟨7, 8⟩, ⟨80, .base⟩), (⟨7, 8⟩, ⟨90, .base⟩), (⟨7, 7⟩, ⟨90, .base⟩),
      (⟨9, 2⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lt", "ftz", "f16"] b16 false, validOn v a ["nan", "f16x2"] b32 true,
       validOn v a ["gt", "bf16"] b16 false, validOn v a ["geu", "bf16x2"] b32 true))
    = [(true, true, false, false), (true, true, false, false), (true, true, true, true),
       (false, false, false, false), (true, true, true, true)] := by decide +kernel

end PTX.Tests.Instructions.SetpHalf
