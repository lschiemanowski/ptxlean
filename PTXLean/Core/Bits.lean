module

public import PTXLean.Core.Bits.Basic
public import PTXLean.Core.Bits.Lemmas

/-!
# Views of raw bits

Generic helpers on `BitVec`, independent of PTX: resizing with chop, zero- or sign-extension,
and the lanes of a value that packs several elements. See `Bits/Basic.lean` for the
definitions and `Bits/Lemmas.lean` for the laws clients should use.
-/
