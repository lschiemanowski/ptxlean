module

import PTXLean.Core
import PTXLean.Instructions
import Tests.Instructions.Common

/-!
# Checked examples for `setp`

What the decoder of `PTXLean/Instructions/Setp.lean` says, with one example for each
probe on `setp` of `scripts/probes/instructions.sh`, under the same name
(`Tests/Instructions/Common.lean` says how to read them); and what the comparisons say.
-/

namespace PTX.Tests.Instructions.Setp

open DataType
open PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions


/-! ### Setp: comparisons and types -/

-- setp-eq-u32
example : verdict (ins "setp" ["eq", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-eq-s32
example : verdict (ins "setp" ["eq", "s32"] [r "%p", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- setp-eq-b32
example : verdict (ins "setp" ["eq", "b32"] [r "%p", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- setp-eq-f32
example : verdict (ins "setp" ["eq", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-eq-f64
example : verdict (ins "setp" ["eq", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-ne-u32
example : verdict (ins "setp" ["ne", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-ne-s32
example : verdict (ins "setp" ["ne", "s32"] [r "%p", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- setp-ne-b32
example : verdict (ins "setp" ["ne", "b32"] [r "%p", r "%br", r "%br"])
    = .accepted := by decide +kernel
-- setp-ne-f32
example : verdict (ins "setp" ["ne", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-ne-f64
example : verdict (ins "setp" ["ne", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-lt-u32
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-lt-s32
example : verdict (ins "setp" ["lt", "s32"] [r "%p", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- setp-lt-b32
example : verdict (ins "setp" ["lt", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-lt-f32
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-lt-f64
example : verdict (ins "setp" ["lt", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-le-u32
example : verdict (ins "setp" ["le", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-le-s32
example : verdict (ins "setp" ["le", "s32"] [r "%p", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- setp-le-b32
example : verdict (ins "setp" ["le", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-le-f32
example : verdict (ins "setp" ["le", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-le-f64
example : verdict (ins "setp" ["le", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-gt-u32
example : verdict (ins "setp" ["gt", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-gt-s32
example : verdict (ins "setp" ["gt", "s32"] [r "%p", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- setp-gt-b32
example : verdict (ins "setp" ["gt", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-gt-f32
example : verdict (ins "setp" ["gt", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-gt-f64
example : verdict (ins "setp" ["gt", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-ge-u32
example : verdict (ins "setp" ["ge", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-ge-s32
example : verdict (ins "setp" ["ge", "s32"] [r "%p", r "%s", r "%s"])
    = .accepted := by decide +kernel
-- setp-ge-b32
example : verdict (ins "setp" ["ge", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-ge-f32
example : verdict (ins "setp" ["ge", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-ge-f64
example : verdict (ins "setp" ["ge", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-lo-u32
example : verdict (ins "setp" ["lo", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-lo-s32
example : verdict (ins "setp" ["lo", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-lo-b32
example : verdict (ins "setp" ["lo", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-lo-f32
example : verdict (ins "setp" ["lo", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-lo-f64
example : verdict (ins "setp" ["lo", "f64"] [r "%p", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- setp-ls-u32
example : verdict (ins "setp" ["ls", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-ls-s32
example : verdict (ins "setp" ["ls", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-ls-b32
example : verdict (ins "setp" ["ls", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-ls-f32
example : verdict (ins "setp" ["ls", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-ls-f64
example : verdict (ins "setp" ["ls", "f64"] [r "%p", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- setp-hi-u32
example : verdict (ins "setp" ["hi", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-hi-s32
example : verdict (ins "setp" ["hi", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-hi-b32
example : verdict (ins "setp" ["hi", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-hi-f32
example : verdict (ins "setp" ["hi", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-hi-f64
example : verdict (ins "setp" ["hi", "f64"] [r "%p", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- setp-hs-u32
example : verdict (ins "setp" ["hs", "u32"] [r "%p", r "%r", r "%r"])
    = .accepted := by decide +kernel
-- setp-hs-s32
example : verdict (ins "setp" ["hs", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-hs-b32
example : verdict (ins "setp" ["hs", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-hs-f32
example : verdict (ins "setp" ["hs", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-hs-f64
example : verdict (ins "setp" ["hs", "f64"] [r "%p", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- setp-equ-u32
example : verdict (ins "setp" ["equ", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-equ-s32
example : verdict (ins "setp" ["equ", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-equ-b32
example : verdict (ins "setp" ["equ", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-equ-f32
example : verdict (ins "setp" ["equ", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-equ-f64
example : verdict (ins "setp" ["equ", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-neu-u32
example : verdict (ins "setp" ["neu", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-neu-s32
example : verdict (ins "setp" ["neu", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-neu-b32
example : verdict (ins "setp" ["neu", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-neu-f32
example : verdict (ins "setp" ["neu", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-neu-f64
example : verdict (ins "setp" ["neu", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-ltu-u32
example : verdict (ins "setp" ["ltu", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-ltu-s32
example : verdict (ins "setp" ["ltu", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-ltu-b32
example : verdict (ins "setp" ["ltu", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-ltu-f32
example : verdict (ins "setp" ["ltu", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-ltu-f64
example : verdict (ins "setp" ["ltu", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-leu-u32
example : verdict (ins "setp" ["leu", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-leu-s32
example : verdict (ins "setp" ["leu", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-leu-b32
example : verdict (ins "setp" ["leu", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-leu-f32
example : verdict (ins "setp" ["leu", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-leu-f64
example : verdict (ins "setp" ["leu", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-gtu-u32
example : verdict (ins "setp" ["gtu", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-gtu-s32
example : verdict (ins "setp" ["gtu", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-gtu-b32
example : verdict (ins "setp" ["gtu", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-gtu-f32
example : verdict (ins "setp" ["gtu", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-gtu-f64
example : verdict (ins "setp" ["gtu", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-geu-u32
example : verdict (ins "setp" ["geu", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-geu-s32
example : verdict (ins "setp" ["geu", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-geu-b32
example : verdict (ins "setp" ["geu", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-geu-f32
example : verdict (ins "setp" ["geu", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-geu-f64
example : verdict (ins "setp" ["geu", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-num-u32
example : verdict (ins "setp" ["num", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-num-s32
example : verdict (ins "setp" ["num", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-num-b32
example : verdict (ins "setp" ["num", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-num-f32
example : verdict (ins "setp" ["num", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-num-f64
example : verdict (ins "setp" ["num", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-nan-u32
example : verdict (ins "setp" ["nan", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-nan-s32
example : verdict (ins "setp" ["nan", "s32"] [r "%p", r "%s", r "%s"])
    = .invalid := by decide +kernel
-- setp-nan-b32
example : verdict (ins "setp" ["nan", "b32"] [r "%p", r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-nan-f32
example : verdict (ins "setp" ["nan", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-nan-f64
example : verdict (ins "setp" ["nan", "f64"] [r "%p", r "%fd", r "%fd"])
    = .accepted := by decide +kernel
-- setp-u16
example : verdict (ins "setp" ["eq", "u16"] [r "%p", r "%h", r "%h"])
    = .accepted := by decide +kernel
-- setp-s16
example : verdict (ins "setp" ["lt", "s16"] [r "%p", r "%sh", r "%sh"])
    = .accepted := by decide +kernel
-- setp-b16
example : verdict (ins "setp" ["eq", "b16"] [r "%p", r "%bh", r "%bh"])
    = .accepted := by decide +kernel
-- setp-u64
example : verdict (ins "setp" ["lt", "u64"] [r "%p", r "%d", r "%d"])
    = .accepted := by decide +kernel
-- setp-b64
example : verdict (ins "setp" ["ne", "b64"] [r "%p", r "%bd", r "%bd"])
    = .accepted := by decide +kernel
-- setp-u8
example : verdict (ins "setp" ["eq", "u8"] [r "%p", r "%b", r "%b"]) = .invalid := by decide +kernel
-- setp-pred
example : verdict (ins "setp" ["eq", "pred"] [r "%p", r "%p2", r "%p2"])
    = .invalid := by decide +kernel
-- setp-b128
example : verdict (ins "setp" ["eq", "b128"] [r "%p", r "%q", r "%q"])
    = .invalid := by decide +kernel
-- setp-f16: PART: half precision (9.7.8.2); its forms are checked for validity below
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- setp-bf16: PART
example : verdict (ins "setp" ["lt", "bf16"] [r "%p", r "%bh", r "%bh"])
    = .undefined := by decide +kernel
-- setp-f16x2: PART
example : verdict (ins "setp" ["lt", "f16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%br", r "%br"])
    = .undefined := by decide +kernel

/-! ### Setp: modifiers -/

-- setp-no-cmp
example : verdict (ins "setp" ["u32"] [r "%p", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- setp-no-type
example : verdict (ins "setp" ["eq"] [r "%p", r "%r", r "%r2"]) = .invalid := by decide +kernel
-- setp-two-types
example : verdict (ins "setp" ["lt", "u32", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-type-first: STRICTER: the syntax has `setp.CmpOp{.BoolOp}{.ftz}.type`, in this order
example : verdict (ins "setp" ["u32", "eq"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-two-cmp
example : verdict (ins "setp" ["eq", "ne", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-ftz-f32
example : verdict (ins "setp" ["lt", "ftz", "f32"] [r "%p", r "%f", r "%f"])
    = .accepted := by decide +kernel
-- setp-ftz-first: STRICTER
example : verdict (ins "setp" ["ftz", "lt", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-ftz-last: STRICTER
example : verdict (ins "setp" ["lt", "f32", "ftz"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-ftz-f64
example : verdict (ins "setp" ["lt", "ftz", "f64"] [r "%p", r "%fd", r "%fd"])
    = .invalid := by decide +kernel
-- setp-ftz-u32
example : verdict (ins "setp" ["lt", "ftz", "u32"] [r "%p", r "%r", r "%r"])
    = .invalid := by decide +kernel
-- setp-ftz-twice
example : verdict (ins "setp" ["lt", "ftz", "ftz", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-ftz-f16: PART
example : verdict (ins "setp" ["lt", "ftz", "f16"] [r "%p", r "%fh", r "%fh"])
    = .undefined := by decide +kernel
-- setp-rn
example : verdict (ins "setp" ["lt", "rn", "f32"] [r "%p", r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-pred-mod: STRICTER: `.pred` is no modifier of `setp`
example : verdict (ins "setp" ["eq", "pred", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-pred-first: STRICTER
example : verdict (ins "setp" ["pred", "eq", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-pred-last: STRICTER
example : verdict (ins "setp" ["eq", "u32", "pred"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-pred-twice: STRICTER
example : verdict (ins "setp" ["eq", "pred", "pred", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-half-type-first: STRICTER: the order of 9.7.8.2 is that of 9.7.7.2
example : verdict (ins "setp" ["f16", "lt"] [r "%p", r "%fh", r "%fh"])
    = .invalid := by decide +kernel

/-! ### Setp: destinations -/

-- setp-pair
example : verdict (ins "setp" ["lt", "u32"] [.alt (.ident "%p") (.ident "%p2"), r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- setp-pair-same: PART: which of the two results the register holds is not said
example : verdict (ins "setp" ["lt", "u32"] [.alt (.ident "%p") (.ident "%p"), r "%r", r "%r2"])
    = .undefined := by decide +kernel
-- setp-pair-same-equal: PART: refused as a form, also where the two results are equal
example : verdict (ins "setp" ["eq", "or", "u32"] [.alt (.ident "%p") (.ident "%p"), r "%r", r "%r", n 1])
    = .undefined := by decide +kernel
-- setp-bucket
example : verdict (ins "setp" ["lt", "u32"] [.atom .bucket, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- setp-bucket-first
example : verdict (ins "setp" ["lt", "u32"] [.alt .bucket (.ident "%p2"), r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- setp-bucket-second
example : verdict (ins "setp" ["lt", "u32"] [.alt (.ident "%p") .bucket, r "%r", r "%r2"])
    = .accepted := by decide +kernel
-- setp-bucket-both
example : verdict (ins "setp" ["lt", "u32"] [.alt .bucket .bucket, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-guarded-bucket: DEVICE: `ptxas` crashes (docs/deviations.md, A11)
example : verdict (ins "setp" ["lt", "u32"] [.atom .bucket, r "%r", r "%r2"] (gd "%p2"))
    = .undefined := by decide +kernel
-- setp-guarded-bucket-first: DEVICE: `ptxas` crashes
example : verdict (ins "setp" ["lt", "u32"] [.alt .bucket (.ident "%p"), r "%r", r "%r2"] (gd "%p2"))
    = .undefined := by decide +kernel
-- setp-guarded-bucket-second
example : verdict (ins "setp" ["lt", "u32"] [.alt (.ident "%p") .bucket, r "%r", r "%r2"] (gd "%p2"))
    = .accepted := by decide +kernel
-- setp-dst-u32
example : verdict (ins "setp" ["lt", "u32"] [r "%r", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-dst-b32
example : verdict (ins "setp" ["lt", "u32"] [r "%br", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-dst-comp
example : verdict (ins "setp" ["lt", "u32"] [sel "%v" 0, r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-dst-sreg
example : verdict (ins "setp" ["lt", "u32"] [r "%is_explicit_cluster", r "%r", r "%r2"])
    = .invalid := by decide +kernel

/-! ### Setp: the Boolean operator and the third source -/

-- setp-and
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .accepted := by decide +kernel
-- setp-or
example : verdict (ins "setp" ["lt", "or", "u32"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .accepted := by decide +kernel
-- setp-xor
example : verdict (ins "setp" ["lt", "xor", "u32"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .accepted := by decide +kernel
-- setp-or-pair: the third source may be one of the destinations
example : verdict (ins "setp" ["lt", "or", "u32"] [.alt (.ident "%p") (.ident "%p2"), r "%r", r "%r2", r "%p2"])
    = .accepted := by decide +kernel
-- setp-and-not
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", .atom (.not "%p2")])
    = .accepted := by decide +kernel
-- setp-bool-first: STRICTER: the syntax has `setp.CmpOp.BoolOp{.ftz}.type`, in this order
example : verdict (ins "setp" ["and", "lt", "u32"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .invalid := by decide +kernel
-- setp-bool-after-type: STRICTER
example : verdict (ins "setp" ["lt", "u32", "and"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .invalid := by decide +kernel
-- setp-ftz-and
example : verdict (ins "setp" ["lt", "and", "ftz", "f32"] [r "%p", r "%f", r "%f", r "%p2"])
    = .accepted := by decide +kernel
-- setp-ftz-before-bool: STRICTER
example : verdict (ins "setp" ["lt", "ftz", "and", "f32"] [r "%p", r "%f", r "%f", r "%p2"])
    = .invalid := by decide +kernel
-- setp-type-ftz-bool: STRICTER
example : verdict (ins "setp" ["f32", "lt", "and", "ftz"] [r "%p", r "%f", r "%f", r "%p2"])
    = .invalid := by decide +kernel
-- setp-bool-no-c
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2"])
    = .invalid := by decide +kernel
-- setp-c-no-bool
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .invalid := by decide +kernel
-- setp-two-bool
example : verdict (ins "setp" ["lt", "and", "or", "u32"] [r "%p", r "%r", r "%r2", r "%p2"])
    = .invalid := by decide +kernel
-- setp-c-not-pred
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", r "%r"])
    = .invalid := by decide +kernel
-- setp-c-const
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", n 1])
    = .accepted := by decide +kernel
-- setp-c-sreg
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", r "%is_explicit_cluster"])
    = .invalid := by decide +kernel
-- setp-c-bucket
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", .atom .bucket])
    = .invalid := by decide +kernel
-- setp-c-not-u32: rejected in linking: `!` goes with a predicate register only
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", .atom (.not "%r")])
    = .unlinked := by decide +kernel
-- setp-not-a
example : verdict (ins "setp" ["lt", "u32"] [r "%p", .atom (.not "%r"), r "%r2"])
    = .unlinked := by decide +kernel

/-! ### Setp: sources -/

-- setp-const
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%r", n 5]) = .accepted := by decide +kernel
-- setp-consts
example : verdict (ins "setp" ["lt", "u32"] [r "%p", n 3, n 5]) = .accepted := by decide +kernel
-- setp-neg-const
example : verdict (ins "setp" ["lt", "s32"] [r "%p", r "%s", neg 5])
    = .accepted := by decide +kernel
-- setp-float-const
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%f", dec 1.5])
    = .accepted := by decide +kernel
-- setp-int-const-f32
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%f", n 1]) = .invalid := by decide +kernel
-- setp-float-const-u32
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%r", dec 1.5])
    = .invalid := by decide +kernel
-- setp-hexfloat
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%f", .const (.f32Bits 0x3f800000)])
    = .accepted := by decide +kernel
-- setp-double-const-f32
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%f", .const (.f64Bits 0x3ff0000000000000)])
    = .accepted := by decide +kernel
-- setp-single-const-f64: STRICTER: `ptxas` zero-extends the 32 bits to a double
example : verdict (ins "setp" ["lt", "f64"] [r "%p", r "%fd", .const (.f32Bits 0x3f800000)])
    = .invalid := by decide +kernel
-- setp-signed-unsigned
example : verdict (ins "setp" ["lt", "s32"] [r "%p", r "%r", r "%s"])
    = .accepted := by decide +kernel
-- setp-bits-reg
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%br", r "%r"])
    = .accepted := by decide +kernel
-- setp-f32-bits-reg
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%br", r "%f"])
    = .accepted := by decide +kernel
-- setp-f32-int-reg
example : verdict (ins "setp" ["lt", "f32"] [r "%p", r "%r", r "%f"])
    = .invalid := by decide +kernel
-- setp-wide-reg
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%d", r "%r"])
    = .invalid := by decide +kernel
-- setp-narrow-reg
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%h", r "%r"])
    = .invalid := by decide +kernel
-- setp-comp-src
example : verdict (ins "setp" ["lt", "u32"] [r "%p", sel "%v" 0, sel "%v" 1])
    = .accepted := by decide +kernel
-- setp-sreg
example : verdict (ins "setp" ["lt", "u32"] [r "%p", sel "%tid" 0, r "%r"])
    = .invalid := by decide +kernel
-- setp-vector
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%w", r "%w"])
    = .invalid := by decide +kernel
-- setp-var
example : verdict (ins "setp" ["lt", "u64"] [r "%p", r "%d", r "g"]) = .invalid := by decide +kernel
-- setp-var-offset: STRICTER: an address is an operand of the memory instructions and of `mov` (6.4.1)
example : verdict (ins "setp" ["eq", "u32"] [r "%p", .atom (.sum "g" (.int 4)), r "%r"])
    = .invalid := by decide +kernel
-- setp-func: STRICTER: a function name is an operand of `call` and of `mov` (6.4.4)
example : verdict (ins "setp" ["eq", "u64"] [r "%p", r "inc", r "%d"]) = .invalid := by
  decide +kernel
-- setp-kernel: STRICTER
example : verdict (ins "setp" ["eq", "u32"] [r "%p", r "k", r "%r"]) = .invalid := by
  decide +kernel
-- setp-c-var-offset
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", .atom (.sum "g" (.int 4))])
    = .invalid := by decide +kernel
-- setp-c-func
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", r "inc"])
    = .invalid := by decide +kernel
-- setp-two-operands
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%r"]) = .invalid := by decide +kernel
-- setp-guarded
example : verdict (ins "setp" ["lt", "u32"] [r "%p", r "%r", r "%r2"] (gd "%p2"))
    = .accepted := by decide +kernel

/-! ### Setp: a constant as third source

A predicate constant is true if it is not zero (4.5.3). The device cuts the third source
of `setp` to 32 bits first (`docs/deviations.md`, D4), so a constant on which the two
readings differ is not defined. -/

-- setp-c-const-32
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", n 0xffffffff])
    = .accepted := by decide +kernel
-- setp-c-const-zero
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", n 0])
    = .accepted := by decide +kernel
-- setp-c-const-low-bits: bits above the low 32, and some among them
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", n 0x100000001])
    = .accepted := by decide +kernel
-- setp-c-const-negative
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", neg 1])
    = .accepted := by decide +kernel
-- setp-c-const-high-only: DEVICE: true by the spec, false on the device
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", n 0x100000000])
    = .undefined := by decide +kernel
-- setp-c-const-high-negative: DEVICE
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", neg 0x100000000])
    = .undefined := by decide +kernel
-- setp-c-const-float
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%p", r "%r", r "%r2", dec 1.5])
    = .invalid := by decide +kernel
-- A malformed instruction is invalid, whatever its third source.
example : verdict (ins "setp" ["lt", "and", "u32"] [r "%r", r "%r", r "%r2", n 0x100000000])
    = .invalid := by decide +kernel

/-! ### Setp: a double NaN where a single is expected

A double constant is converted to the type of the instruction; a NaN stays a NaN
(`Const.toBits?`). -/

-- setp-nan-double-const
example : verdict (ins "setp" ["nan", "f32"] [r "%p", r "%f", .const (.f64Bits 0x7ff8000000000000)])
    = .accepted := by decide +kernel
-- mov-nan-double-const
example : verdict (ins "mov" ["f32"] [r "%f", .const (.f64Bits 0x7ff8000000000000)])
    = .accepted := by decide +kernel

/-! ### Setp: the half-precision forms (9.7.8.2)

Not defined yet, and still told apart from what is not PTX: the floating-point
comparisons only, `.ftz` with `.f16` and `.f16x2` only, registers of the right type as
sources (no constants), one destination for a scalar type and a pair for a type with two
lanes. -/

-- setp-half-lt: PART
example : verdict (ins "setp" ["lt", "f16"] [r "%p", r "%bh", r "%fh"]) = .undefined := by
  decide +kernel
-- setp-half-nan-bf16x2: PART
example : verdict (ins "setp" ["nan", "bf16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%br", r "%br"])
    = .undefined := by decide +kernel
-- setp-half-and: PART
example : verdict (ins "setp" ["eq", "and", "f16"] [r "%p", r "%fh", r "%fh", .atom (.not "%p2")])
    = .undefined := by decide +kernel
-- setp-half-ftz-f16x2: PART
example : verdict (ins "setp" ["lt", "ftz", "f16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%br", r "%br"])
    = .undefined := by decide +kernel
-- setp-half-lo
example : verdict (ins "setp" ["lo", "f16"] [r "%p", r "%bh", r "%bh"]) = .invalid := by
  decide +kernel
-- setp-half-hs-bf16x2
example : verdict (ins "setp" ["hs", "bf16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-half-ftz-bf16
example : verdict (ins "setp" ["lt", "ftz", "bf16"] [r "%p", r "%bh", r "%bh"]) = .invalid := by
  decide +kernel
-- setp-half-ftz-bf16x2
example : verdict (ins "setp" ["lt", "ftz", "bf16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%br", r "%br"])
    = .invalid := by decide +kernel
-- setp-half-f16-u32
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%r", r "%r"]) = .invalid := by
  decide +kernel
-- setp-half-f16-u16
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%h", r "%h"]) = .invalid := by
  decide +kernel
-- setp-half-f16x2-f32
example : verdict (ins "setp" ["eq", "f16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%f", r "%f"])
    = .invalid := by decide +kernel
-- setp-half-f16x2-b16
example : verdict (ins "setp" ["eq", "f16x2"] [.alt (.ident "%p") (.ident "%p2"), r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- setp-half-bf16-f16
example : verdict (ins "setp" ["eq", "bf16"] [r "%p", r "%fh", r "%fh"]) = .invalid := by
  decide +kernel
-- setp-half-const
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh", dec 1.0]) = .invalid := by
  decide +kernel
-- setp-half-f16-pair
example : verdict (ins "setp" ["eq", "f16"] [.alt (.ident "%p") (.ident "%p2"), r "%fh", r "%fh"])
    = .invalid := by decide +kernel
-- setp-half-bf16-pair
example : verdict (ins "setp" ["eq", "bf16"] [.alt (.ident "%p") (.ident "%p2"), r "%bh", r "%bh"])
    = .invalid := by decide +kernel
-- setp-half-f16x2-single: STRICTER: the spec writes `p|q` for the types with two lanes
example : verdict (ins "setp" ["eq", "f16x2"] [r "%p", r "%br", r "%br"]) = .invalid := by
  decide +kernel
-- setp-half-dst-u32
example : verdict (ins "setp" ["eq", "f16"] [r "%r", r "%fh", r "%fh"]) = .invalid := by
  decide +kernel
-- setp-half-two-operands
example : verdict (ins "setp" ["eq", "f16"] [r "%p", r "%fh"]) = .invalid := by decide +kernel

/-! ### What the comparisons say -/

open PTX.Instructions.Setp in
section

-- Signed and unsigned: `0xffffffff` is the largest `.u32` and -1 as `.s32`.
example : holds .lt false u32 0xffffffff#32 1#32 = false := by decide +kernel
example : holds .lt false s32 0xffffffff#32 1#32 = true := by decide +kernel
example : holds .hi false u32 0xffffffff#32 1#32 = true := by decide +kernel
example : holds .ge false s64 5#64 5#64 = true := by decide +kernel
example : holds .ne false b16 0x8000#16 0x8000#16 = false := by decide +kernel

-- Floating point: 1.0 < 2.0, and `-0` equals `+0`.
example : holds .lt false f32 0x3f800000#32 0x40000000#32 = true := by decide +kernel
example : holds .eq false f32 0x80000000#32 0x00000000#32 = true := by decide +kernel
example : holds .lt false f32 0x80000000#32 0x00000000#32 = false := by decide +kernel
-- Minus infinity is below every number.
example : holds .lt false f64 0xfff0000000000000#64 0xffefffffffffffff#64 = true := by decide +kernel

-- With a NaN (`0x7fc00000`) every ordered comparison is false, `ne` among them, and every
-- unordered one is true.
example : [Cmp.eq, .ne, .lt, .le, .gt, .ge, .num].map
    (holds · false f32 0x7fc00000#32 0x3f800000#32) = List.replicate 7 false := by decide +kernel
example : [Cmp.equ, .neu, .ltu, .leu, .gtu, .geu, .nan].map
    (holds · false f32 0x3f800000#32 0x7fc00000#32) = List.replicate 7 true := by decide +kernel
-- A NaN is not equal to itself.
example : holds .eq false f32 0x7fc00000#32 0x7fc00000#32 = false := by decide +kernel
example : holds .neu false f32 0x7fc00000#32 0x7fc00000#32 = true := by decide +kernel

-- `.ftz`: the smallest subnormal number is above zero, and with `.ftz` it is zero. The
-- smallest normal number (`0x00800000`) is not flushed.
example : holds .gt false f32 0x00000001#32 0x00000000#32 = true := by decide +kernel
example : holds .gt true f32 0x00000001#32 0x00000000#32 = false := by decide +kernel
example : holds .eq true f32 0x807fffff#32 0x00000000#32 = true := by decide +kernel
example : holds .gt true f32 0x00800000#32 0x00000000#32 = true := by decide +kernel

end

/-! ### Availability

"Introduced in PTX ISA version 1.0", and "setp with .f64 source type requires sm_13 or
higher": a form names its type, and nothing else; `.f64` is available from `sm_13` on as a
type (`Features.typeAvailability`). -/

open PTX.Instructions in
example : (Setp.features ⟨.lt, true, f32, .bucket, none, .bucket, .bucket, none⟩,
    Setp.features ⟨.nan, false, f64, .bucket, some .bucket, .bucket, .bucket, some (.xor, .bucket)⟩,
    Setp.features ⟨.hs, false, u16, .bucket, none, .bucket, .bucket, none⟩)
    = ([⟨".f32"⟩], [⟨".f64"⟩], [⟨".u16"⟩]) := by decide +kernel

/-- A kernel with one `setp` of these modifiers is valid for the version and the target. -/
def validOn (version : Version) (arch : Arch) (mods : List String) (t : DataType) : Bool :=
  (PTX.Instructions.checkModule
    { modOf [kernel [reg pred "%p", reg pred "%q", reg t "%x",
        ins "setp" mods ([.alt (.ident "%p") (.ident "%q"), r "%x", r "%x"] ++
          (if mods.length > 2 then [r "%q"] else [])), ret]] version
      with target := { arch } }).toOption.isSome

example : ([(⟨7, 0⟩, ⟨75, .base⟩), (⟨8, 0⟩, ⟨90, .a⟩), (⟨9, 5⟩, ⟨120, .base⟩)].map fun (v, a) =>
      (validOn v a ["lt", "s16"] s16, validOn v a ["ltu", "or", "f64"] f64,
       validOn v a ["gt", "and", "ftz", "f32"] f32))
    = List.replicate 3 (true, true, true) := by decide +kernel

end PTX.Tests.Instructions.Setp
