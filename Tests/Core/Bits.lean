module

import PTXLean.Core

/-!
# Checked examples for `PTXLean.Core.Bits`

Each example is decided by computation. None of them depends on PTX; they pin down the
conventions (lane 0 is the least significant, padding sits above the element).
-/

namespace PTX.Tests.Bits

open PTX.Bits

/-! ## Resizing -/

example : resize false 32 (0xFF#8) = 0x000000FF#32 := by decide
example : resize true 32 (0xFF#8) = 0xFFFFFFFF#32 := by decide
example : resize true 32 (0x7F#8) = 0x0000007F#32 := by decide
example : resize false 8 (0x12345678#32) = 0x78#8 := by decide
example : resize true 8 (0x12345678#32) = 0x78#8 := by decide
example : (resize true 64 (0x80000000#32)).toInt = -2147483648 := by decide

/-! ## Lanes -/

-- Four bytes in a 32-bit value: lane 0 is the low byte.
example : lane 8 8 (0x04030201#32) 0 = 0x01#8 := by decide
example : lane 8 8 (0x04030201#32) 3 = 0x04#8 := by decide
example : pack 32 8 (fun i => BitVec.ofNat 8 (i + 1)) = 0x04030201#32 := by decide

-- Two halves of 16 bits.
example : lane 16 16 (0xBEEF1234#32) 0 = 0x1234#16 := by decide
example : lane 16 16 (0xBEEF1234#32) 1 = 0xBEEF#16 := by decide

-- A lane beyond the container reads as zero.
example : lane 8 8 (0x04030201#32) 4 = 0x00#8 := by decide

-- Padded lanes: 4-bit elements in 8-bit slots.
example : lane 8 4 (0x0D0C0B0A#32) 2 = 0xC#4 := by decide
example : pack 32 8 (fun i => BitVec.ofNat 4 (i + 10)) = 0x0D0C0B0A#32 := by decide
example : Padded 8 4 (0x0D0C0B0A#32) := by decide
example : ¬ Padded 8 4 (0x1D0C0B0A#32) := by decide

-- 6-bit elements in 8-bit slots: the two upper bits of each byte must be zero.
example : Padded 8 6 (0x3F3F#16) := by decide
example : ¬ Padded 8 6 (0x403F#16) := by decide

-- Replacing one lane leaves the others alone.
example : setLane 8 (0x04030201#32) 2 (0xAA#8) = 0x04AA0201#32 := by decide
set_option maxRecDepth 4096 in
example : setLane 32 (0#128) 3 (0xDEADBEEF#32) = 0xDEADBEEF000000000000000000000000#128 := by
  decide

end PTX.Tests.Bits
