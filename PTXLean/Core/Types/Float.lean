module

public import PTXLean.Core.Float
public import PTXLean.Core.Types.Basic

/-!
# The floating-point formats of PTX: definitions

Which `FloatFormat` each PTX floating-point type uses (spec 5.2.1 and 5.2.3), and the value
of the fixed-point type `.s2f6` (5.2.4).

The spec gives field widths, says which formats lack infinity or NaN, and gives the two
NaN encodings of `.e4m3`, `0x7f` and `0xff` (5.2.3). What it leaves open was settled by
decoding every encoding on a GPU (`scripts/probes/`), which also confirmed what it says:

* the formats without NaN treat the largest exponent as an ordinary exponent;
* `.e4m3` has ordinary numbers elsewhere in the binade of its two NaNs;
* `.ue8m0` has neither zero nor subnormals: exponent field `E` stands for `2^(E-127)`.

`.ue4m3` and `.ue5m3` were not run: no probe of the project has them. They are taken to
be `.e4m3`-like without the sign bit, and that layout is not verified.
-/

@[expose] public section

namespace PTX

/-- The format of a floating-point type. `.tf32` has none: its layout is implementation
defined (5.2.3). -/
def FloatKind.format? : FloatKind → Option FloatFormat
  | .f16   => some .binary16
  | .f32   => some .binary32
  | .f64   => some .binary64
  | .bf16  => some { expBits := 8, manBits := 7 }
  | .tf32  => none
  | .e4m3  => some { expBits := 4, manBits := 3, specials := .nanOnly }
  | .e5m2  => some { expBits := 5, manBits := 2 }
  | .e2m1  => some { expBits := 2, manBits := 1, specials := .none }
  | .e2m3  => some { expBits := 2, manBits := 3, specials := .none }
  | .e3m2  => some { expBits := 3, manBits := 2, specials := .none }
  | .ue8m0 => some { expBits := 8, manBits := 0, signed := false, specials := .nanOnly,
                     subnormals := false }
  | .ue4m3 => some { expBits := 4, manBits := 3, signed := false, specials := .nanOnly }
  | .ue5m3 => some { expBits := 5, manBits := 3, signed := false, specials := .nanOnly }

/-- The number an `.s2f6` encoding stands for: its low 8 bits as a signed integer, times
`2^-6`. -/
def s2f6Value {n : Nat} (x : BitVec n) : Rat := ((x.setWidth 8).toInt : Rat) / 64

end PTX
