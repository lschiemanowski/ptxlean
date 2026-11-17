module

/-!
# Numbered names: definitions

PTX writes families of names with a number at the end: `.reg .b32 %r<4>` declares `%r0` to
`%r3`, and the special registers include `%pm0` to `%pm7`. `decimal` writes that number.

It is defined here, and not taken from Lean's library, so that the kernel can evaluate it:
linking a concrete module can then be checked by `decide`.
-/

@[expose] public section

namespace PTX

/-- The decimal digits of `n`, most significant first. -/
def decimalDigits (n : Nat) : List Char :=
  go (n + 1) n []
where
  go : Nat → Nat → List Char → List Char
    | 0,        _, acc => acc
    | fuel + 1, n, acc =>
      let acc := Char.ofNat (48 + n % 10) :: acc
      if n < 10 then acc else go fuel (n / 10) acc

/-- `n` in decimal. -/
def decimal (n : Nat) : String := String.ofList (decimalDigits n)

end PTX
