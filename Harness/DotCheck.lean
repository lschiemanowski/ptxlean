module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels
public import Harness.Print

/-!
# The dot-product kernel on the device

`lake exe dotcheck [count [seed]]` runs the kernel of `Kernels/Dot/Basic.lean` on the
local GPU on `count` random pairs of arrays (default 100) and compares three things for
each: what the device leaves in the buffer, what the model leaves there, and the value of
`Dot.ref`, which the theorem about the kernel is stated with.

**What is run is the module of the theorem.** The text given to the assembler is
`Print.module Dot.module`, printed anew at each call; no copy of the kernel is kept as
text. It is assembled by `ptxas -O0`, the toolchain the model is of (`docs/design.md`,
9.1), for the architecture `sm_120`; the environment variable `DOTCHECK_PTXAS` gives other
options, or `driver` to leave it to the driver, and `DOTCHECK_ARCH` another architecture.

**A case.** One buffer of `8 * n + 4` bytes: the `n` words of `x`, the `n` words of `y`,
and a cell with `0xdeadbeef`. The kernel is launched with one thread and the arguments
`buffer`, `buffer + 4 * n`, the address of the output cell, and `n`. The output cell is
the cell at the end, or, in one case of eight, the first element of `x` or of `y`: the
theorem allows the cell to be one of the elements.

**What is compared.**

* The whole buffer afterwards, device against model. So the sum is compared and also that
  nothing else was written.
* If `Dot.ref` has a value, it is what the output cell holds. If it has none, a sum on the
  way was a NaN, and the cell holds a NaN. Which one the spec does not say; the model is
  given the NaN the device was seen to give (`0x7fffffff`, `scripts/probes/fma-nan.ptx`)
  as the answer of the oracle, so that the buffers can be compared in that case too.

**The arrays.** A mix chosen for each case: small whole numbers, where every sum is
exact; numbers of ordinary size; numbers near the largest, where the sum overflows; near
the smallest, where products are subnormal or round to zero; any bits at all, with
infinities and NaNs among them; and zeros of both signs. The first cases are fixed:
no elements, one element, and some sums with a known value.

It needs the CUDA toolkit, `gcc` and an NVIDIA GPU, and is run from the root of the
repository (it compiles `scripts/probes/kernelrun.c`).
-/

@[expose] public section

namespace PTX.DotCheck

open PTX.Kernels

/-! ## Arrays -/

abbrev Gen := StateM StdGen

/-- A number below `n` (0 if `n` is 0). -/
def rand (n : Nat) : Gen Nat :=
  if n = 0 then pure 0 else modifyGet fun g => randNat g 0 (n - 1)

/-- Sign, exponent field and fraction as the bits of a single-precision number. -/
def bits (sign exp frac : Nat) : BitVec 32 := BitVec.ofNat 32 (sign * 2 ^ 31 + exp * 2 ^ 23 + frac)

/-- A whole number from -8 to 8 as a single-precision number. -/
def whole (k : Int) : BitVec 32 :=
  if k == 0 then 0
  else BitVec.ofNat 32 ((FloatFormat.binary32.encode? (.finite k)).getD 0)

/-- One number of a kind: 0 whole, 1 of ordinary size, 2 large, 3 tiny, 4 any bits,
5 a zero. -/
def number (kind : Nat) : Gen (BitVec 32) := do
  let sign ← rand 2
  let frac ← rand (2 ^ 23)
  match kind with
  | 0 => return whole ((← rand 17 : Nat) - 8)
  | 1 => return bits sign (100 + (← rand 50)) frac
  | 2 => return bits sign (180 + (← rand 75)) frac
  | 3 => return bits sign (← rand 70) frac
  | 4 => return BitVec.ofNat 32 (← rand (2 ^ 32))
  | _ => return bits sign 0 0

/-- The kinds of number a case draws from. -/
def mixes : List (List Nat) :=
  [[0], [1], [1], [1, 1, 1, 5], [2], [1, 2], [3], [1, 3], [4], [0, 1, 2, 3, 4, 5]]

/-- One case: the two arrays and where the output cell is, in bytes from the start of the
buffer. -/
structure Case where
  xs  : List (BitVec 32)
  ys  : List (BitVec 32)
  out : Nat
deriving Repr

def Case.n (c : Case) : Nat := c.xs.length

def array (mix : List Nat) (n : Nat) : Gen (List (BitVec 32)) :=
  (List.range n).mapM fun _ => do number (mix[(← rand mix.length)]!)

def randomCase : Gen Case := do
  let n ← match ← rand 8 with
    | 0 => rand 4
    | 1 => (· + 100) <$> rand 400
    | _ => (· + 1) <$> rand 40
  let mix := mixes[(← rand mixes.length)]!
  let xs ← array mix n
  let ys ← array mix n
  let out ← match ← rand 8 with
    | 0 => if n == 0 then pure 0 else pure (4 * (← rand 2) * n)
    | _ => pure (8 * n)
  return { xs, ys, out }

/-- The cases that are always run: no elements; one; 1·3 + 2·4; a sum that cancels; one
that overflows; `inf · 0`, a NaN; a NaN that later elements cannot remove; the smallest
numbers; and one with the output cell on the first element. -/
def fixedCases : List Case :=
  let w := whole
  [⟨[], [], 0⟩,
   ⟨[w 3], [w 5], 8⟩,
   ⟨[w 1, w 2], [w 3, w 4], 16⟩,
   ⟨[w 1, bits 0 151 0, w 1, bits 1 151 0], [w 1, w 1, w 1, w 1], 32⟩,
   ⟨[bits 0 254 0, bits 0 254 0], [bits 0 254 0, bits 1 254 0], 16⟩,
   ⟨[bits 0 255 0], [0], 8⟩,
   ⟨[bits 0 255 0, w 1, w 2], [0, w 1, w 2], 24⟩,
   ⟨[bits 0 0 1, bits 0 0 1, bits 0 1 0], [bits 0 0 1, bits 0 127 0, bits 0 126 0], 24⟩,
   ⟨[w 1, w 2], [w 3, w 4], 0⟩]

/-! ## The model -/

def mark : BitVec 32 := 0xdeadbeef

/-- Where the model has the buffer. The device has it elsewhere; the kernel does not look
at addresses. -/
def bufferAt : Nat := 0x200000

def Case.words (c : Case) : List (BitVec 32) := c.xs ++ c.ys ++ [mark]

def bytesOf (ws : List (BitVec 32)) : List Nat := ws.flatMap fun w => (Mem.toBytes 4 w).map (·.toNat)

/-- The NaN the device gives as the result of a single-precision `fma`. -/
def deviceNaN : Nat := 0x7fffffff

/-- The buffer after the launch, as the model has it; or why there is none. -/
def model (c : Case) : Except String (List Nat) :=
  let n := c.n
  match Dot.Example.memory [Dot.Example.region bufferAt c.words] with
  | none => .error "the model has no memory for the buffer"
  | some g =>
    let addr (off : Nat) : BitVec 64 := BitVec.ofNat 64 (bufferAt + off)
    match Dot.Example.run (Dot.steps n) (List.replicate n deviceNaN) g
        (addr 0) (addr (4 * n)) (addr c.out) (BitVec.ofNat 32 n) with
    | none => .error "the model has no machine for the launch"
    | some (.error e) => .error s!"the model stops: {reprStr e}"
    | some (.ok s) =>
      if !s.machine.done then .error "the thread has not returned after the steps counted"
      else match s.machine.global.readBytes bufferAt (8 * n + 4) with
        | .ok bs => .ok (bs.map (·.toNat))
        | .error _ => .error "the buffer cannot be read"

/-! ## The device -/

def hexByte? (s : String) : Option Nat :=
  let d (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  match s.toList with
  | [a, b] => (d a).bind fun x => (d b).map fun y => 16 * x + y
  | _      => none

def hex2 (b : Nat) : String :=
  let d (k : Nat) : Char := if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)
  String.ofList [d (b / 16), d (b % 16)]

/-- The buffer after the launch on the device; or why it was not run. -/
def device (runner image : String) (c : Case) : IO (Except String (List Nat)) := do
  let n := c.n
  let out? ← (some <$> IO.Process.output
    { cmd := runner,
      args := #[image, "dot", String.join ((bytesOf c.words).map hex2), toString (8 * n + 4),
                "p:0", s!"p:{4 * n}", s!"p:{c.out}", s!"u32:{n}"] }).tryCatch fun _ => pure none
  let some out := out? | return .error "the runner could not be started"
  if out.exitCode != 0 then return .error (out.stdout ++ out.stderr)
  let words := ((out.stdout.replace "\n" " ").splitOn " ").filter (· != "")
  match words.mapM hexByte? with
  | some bs => return .ok bs
  | none    => return .error s!"output that is not bytes: {out.stdout}"

/-- The 32-bit word at an offset of the buffer. -/
def wordAt (bs : List Nat) (off : Nat) : Nat :=
  ((bs.drop off).take 4).zipIdx.foldl (fun acc (b, k) => acc + b * 2 ^ (8 * k)) 0

/-- How a case came out. -/
inductive Result where
  | agree
  | differ (why : String)
  | notRun (why : String)

def check (runner image : String) (c : Case) : IO Result := do
  match ← device runner image c with
  | .error why => return .notRun why
  | .ok gpu =>
    let got := wordAt gpu c.out
    -- Against the function the theorem is stated with.
    let refOk : Option String :=
      match Dot.ref c.xs c.ys with
      | some sum =>
        if got == sum.toNat then none
        else some s!"the device stored {hex2 (got / 2^24)}{hex2 (got / 2^16 % 256)}{hex2 (got / 2^8 % 256)}{hex2 (got % 256)}, Dot.ref is {reprStr sum}"
      | none =>
        if (FloatFormat.binary32.decodeNat got).isNaN then none
        else some "Dot.ref has no value, and the device stored a number"
    -- Against the model: the whole buffer.
    let modelOk : Option String :=
      match model c with
      | .error why => some why
      | .ok bs => if bs == gpu then none else some s!"the buffers differ: device {gpu}, model {bs}"
    match refOk, modelOk with
    | none, none => return .agree
    | a, b => return .differ (" ".intercalate ((a.toList ++ b.toList)))

end PTX.DotCheck

open PTX PTX.DotCheck in
def main (args : List String) : IO UInt32 := do
  let count := (args[0]? >>= String.toNat?).getD 100
  let seed := (args[1]? >>= String.toNat?).getD 0
  let dir ← IO.FS.createTempDir
  let cuda := (← IO.getEnv "CUDA_HOME").getD "/usr/local/cuda"
  let runner := (dir / "kernelrun").toString
  let cc ← IO.Process.output
    { cmd := "gcc", args := #["-O1", "-o", runner, "scripts/probes/kernelrun.c",
                               s!"-I{cuda}/include", "-lcuda"] }
  if cc.exitCode != 0 then
    IO.eprintln s!"cannot compile scripts/probes/kernelrun.c: {cc.stderr}"
    return 2
  -- The module of the theorem, as text.
  let ptx := (dir / "dot.ptx").toString
  IO.FS.writeFile ptx (Print.module Kernels.Dot.module)
  let opts := (← IO.getEnv "DOTCHECK_PTXAS").getD "-O0"
  let arch := (← IO.getEnv "DOTCHECK_ARCH").getD "sm_120"
  let image ← if opts == "driver" then pure ptx else do
    let cubin := ptx ++ ".cubin"
    let asm ← IO.Process.output
      { cmd := s!"{cuda}/bin/ptxas",
        args := #[s!"-arch={arch}"] ++ (opts.splitOn " ").toArray ++ #["-o", cubin, ptx] }
    if asm.exitCode != 0 then
      IO.eprintln s!"ptxas does not accept the kernel: {asm.stdout}{asm.stderr}"
      return 1
    pure cubin
  let random := ((List.range count).mapM fun _ => randomCase).run' (mkStdGen seed) |>.run
  let cases := fixedCases ++ random
  let mut agree := 0
  let mut differ := 0
  let mut notRun := 0
  let mut elements := 0
  let mut nans := 0
  for (c, i) in cases.zipIdx do
    match ← check runner image c with
    | .agree =>
      agree := agree + 1
      elements := elements + c.n
      if (Kernels.Dot.ref c.xs c.ys).isNone then nans := nans + 1
    | .notRun why =>
      if notRun == 0 then IO.eprintln s!"case {i} was not run on the GPU: {why}"
      notRun := notRun + 1
    | .differ why =>
      differ := differ + 1
      IO.println s!"--- case {i} (n = {c.n}, output cell at {c.out}): {why}"
      IO.println s!"    x = {reprStr c.xs}\n    y = {reprStr c.ys}"
  IO.FS.removeDirAll dir
  let how := if opts == "driver" then "the driver, optimizer on" else s!"ptxas {opts}"
  IO.println s!"{cases.length} cases ({fixedCases.length} fixed, {count} from seed {seed}), \
    assembled by {how} for {arch}: agree {agree} ({elements} elements, {nans} with a NaN), \
    DISAGREE {differ}, NOT RUN {notRun}"
  -- 1: an observed difference. 2: no difference observed, but not every case was run.
  return if differ != 0 then 1 else if notRun != 0 then 2 else 0
