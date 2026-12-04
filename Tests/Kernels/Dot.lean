module

public import PTXLean.Core
public import PTXLean.Instructions
public import Kernels

/-!
# The dot-product kernel, run in the model

`Dot.Correct` (`Kernels/Dot/Contract.lean`) was stated before it was proved
(`Dot.correct`, `Kernels/Dot/Proof.lean`). These examples try the statement on launches
that can be evaluated: for each, what the statement asks
for holds, and the state the run ends in is the one the statement gives. They also show
what the model does when something the statement asks for is missing.

They say nothing about other launches; that is what the proof is for. At the end the
theorem is applied to one of them. The same kernel is
compared with an RTX 5090 on random arrays by `lake exe dotcheck`.
-/

@[expose] public section

namespace PTX.Tests.Kernels.Dot

open PTX.Kernels.Dot PTX.Kernels.Dot.Example
open PTX.Instructions (semantics)

/-- 0.1, 0.2, 0.3 and 0.7, 0.9, 1.1, each rounded to single precision. -/
def xs : List (BitVec 32) := [0x3dcccccd, 0x3e4ccccd, 0x3e99999a]
def ys : List (BitVec 32) := [0x3f333333, 0x3f666666, 0x3f8ccccd]

/-- What the output cell holds before the launch. -/
def mark : BitVec 32 := 0xdeadbeef

/-- One allocation at `0x200000`: `x`, then `y`, then the output cell. -/
def g : Mem := (memory [region 0x200000 (xs ++ ys ++ [mark])]).get (by decide +kernel)

def x : BitVec 64 := 0x200000
def y : BitVec 64 := 0x20000c
def out : BitVec 64 := 0x200018

/-- Their dot product as the kernel is to compute it. An RTX 5090 stores the same bits
(2026-11-30). -/
def sum : BitVec 32 := 0x3f147ae2

/-- The state the run of `Dot.steps n` steps ends in has every thread returned, global
memory `g'`, constant memory as at the start, and the oracle as it was. -/
def endsWith (oracle : List Nat) (g : Mem) (x y out : BitVec 64) (n : BitVec 32) (g' : Mem) :
    Bool :=
  match final? oracle g x y out n with
  | some s => s.machine.done && s.machine.global == g' && s.machine.const == {} &&
      s.oracle == oracle
  | none   => false

/-! ## The kernel -/

-- Seventeen instructions; the labels are not among them.
example : linked.funcs.map (fun f => (f.name, f.body.map (·.length))) = [("dot", some 17)] := by
  decide +kernel

/-! ## Three elements -/

-- What the statement asks for: a machine for the launch, one thread,
example : (machine? g x y out 3).isSome = true := by decide +kernel
example : launch.grid.count = 1 ∧ launch.block.count = 1 := by decide +kernel
-- the words at `x` and at `y`,
example : words? g x.toNat 3 = some xs := by decide +kernel
example : words? g y.toNat 3 = some ys := by decide +kernel
-- a value for the dot product,
example : ref xs ys = some sum := by decide +kernel
-- and a cell the sum can be stored to.
example : ((g.store out.toNat 4 sum).toOption).isSome = true := by decide +kernel

-- What it gives: the launch ends, with the sum stored and nothing else changed.
example : (g.store out.toNat 4 sum).toOption.map (endsWith [] g x y out 3) = some true := by
  decide +kernel
example : (final? [] g x y out 3).map (fun s => (s.machine.global.load out.toNat 4).toOption)
    = some (some sum) := by decide +kernel
example : (final? [] g x y out 3).map (fun s => words? s.machine.global x.toNat 6)
    = some (some (xs ++ ys)) := by decide +kernel

-- The answers of an oracle are not touched.
example : (g.store out.toNat 4 sum).toOption.map (endsWith [7, 8] g x y out 3) = some true := by
  decide +kernel

-- One step fewer and the thread has not returned; one more is not a run.
example : (run (steps 3 - 1) [] g x y out 3).map (fun r => r.toOption.map (·.machine.done))
    = some (some false) := by decide +kernel
example : (run (steps 3 + 1) [] g x y out 3).map (fun r => r.toOption.isSome) = some false := by
  decide +kernel

/-! ## Fewer elements -/

-- None: nothing is loaded, and `+0` is stored. The addresses of the arrays need not be
-- addresses of anything.
example : ref [] [] = some 0 := by decide +kernel
example : (g.store out.toNat 4 (0 : BitVec 32)).toOption.map (endsWith [] g 1 3 out 0)
    = some true := by decide +kernel

-- One: 0.1 * 0.7, rounded once.
example : ref (xs.take 1) (ys.take 1) = some 0x3d8f5c29 := by decide +kernel
example : (g.store out.toNat 4 (0x3d8f5c29 : BitVec 32)).toOption.map (endsWith [] g x y out 1)
    = some true := by decide +kernel

/-! ## Where the output cell is -/

-- The cell may be an element: the first of `x` here. The sum is that of the values at the
-- start.
example : (g.store x.toNat 4 sum).toOption.map (endsWith [] g x y x 3) = some true := by
  decide +kernel

-- The arrays may be the same array: the sum of the squares.
example : ref xs xs = some 0x3e0f5c29 := by decide +kernel
example : (g.store out.toNat 4 (0x3e0f5c29 : BitVec 32)).toOption.map (endsWith [] g x x out 3)
    = some true := by decide +kernel

/-! ## Another layout

Three allocations far from each other, the first read-only, and the parameters at other
places of the parameter window. -/

def g3 : Mem :=
  (memory [region 0x5000000 xs (writable := false), region 0x900000000 ys,
           region 0x700000 [mark]]).get (by decide +kernel)

def launch' : Launch := { launch with params := [some ⟨32, 8⟩, some ⟨8, 8⟩, some ⟨0, 8⟩, some ⟨20, 4⟩] }

def final' : Option Exec :=
  (Machine.init linked launch' (start g3 0x5000000 0x900000000 0x700000 3)).bind fun M =>
    (Run.exec semantics linked (List.replicate (steps 3) me) ⟨M, []⟩).toOption

example : (g3.store 0x700000 4 sum).toOption = final'.map (·.machine.global) := by
  decide +kernel
example : final'.map (·.machine.done) = some true := by decide +kernel

/-! ## What the statement asks for is needed -/

/-- Why the run of the steps stops, if it does. -/
def stops (g : Mem) (x y out : BitVec 64) (n : BitVec 32) : Option Stop :=
  match run (steps n.toNat) [] g x y out n with
  | some (.error e) => some e
  | _               => none

-- An array at an address that is not a multiple of four: undefined behaviour.
example : stops g (x + 1) y out 3
    = some (.failed (.undefined (.fault .global (.misaligned 0x200001 4)))) := by decide +kernel
example : words? g (x + 1).toNat 3 = none := by decide +kernel

-- More elements than are allocated: `y` has three before the output cell, and the cell
-- after that is not allocated.
example : stops g x y out 5
    = some (.failed (.undefined (.fault .global (.unmapped 0x20001c 4)))) := by decide +kernel
example : words? g y.toNat 5 = none := by decide +kernel

-- An output cell that is not allocated, and one that cannot be written.
example : stops g x y (out + 4) 3
    = some (.failed (.undefined (.fault .global (.unmapped 0x20001c 4)))) := by decide +kernel
example : stops g3 0x5000000 0x900000000 0x5000000 3
    = some (.failed (.undefined (.fault .global (.readOnly 0x5000000 4)))) := by decide +kernel

/-! ## A NaN on the way

`inf * 0` is a NaN, and so is every sum after it. `Dot.ref` has no value, and the
statement says nothing. In the model the oracle is asked at each `fma`, and its answers
are what is stored. -/

def nx : List (BitVec 32) := [0x7f800000, 0x3f800000]
def ny : List (BitVec 32) := [0x00000000, 0x3f800000]
def gn : Mem := (memory [region 0x200000 (nx ++ ny ++ [mark])]).get (by decide +kernel)

example : ref nx ny = none := by decide +kernel

-- Two answers are used, one for each `fma`; the second is what the cell holds.
example : (final? [0x7fffffff, 0x7fc00001, 5] gn 0x200000 0x200008 0x200010 2).map
    (fun s => ((s.machine.global.load 0x200010 4).toOption, s.oracle))
    = some (some 0x7fc00001, [5]) := by decide +kernel

-- Without an answer there is no run.
example : stops gn 0x200000 0x200008 0x200010 2 = some .noAnswer := by decide +kernel

/-! ## The theorem, on the launch of three elements

`Dot.correct` is about every launch. Here it is applied to the one above: what it asks
for is checked by evaluation, and what it gives is that the launch ends with the sum in
the output cell, which the run of the steps gave too. -/

def M : Machine := (machine? g x y out 3).get (by decide +kernel)

theorem hM : Machine.init linked launch (start g x y out 3) = some M := (Option.some_get _).symm

example : ∃ s', Run.Ends semantics linked ⟨M, []⟩ s' ∧
    s'.machine.global.load out.toNat 4 = .ok sum := by
  obtain ⟨g', hg'⟩ : ∃ g', g.store out.toNat 4 sum = .ok g' := by
    cases h : g.store out.toNat 4 sum with
    | ok g' => exact ⟨g', rfl⟩
    | error e =>
      have : ((g.store out.toNat 4 sum).toOption).isSome = true := by decide +kernel
      rw [h] at this
      cases this
  obtain ⟨s', hends, hglob, _, _⟩ := correct launch (start g x y out 3) M [] x y out 3 xs ys
    sum g' hM rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) hg'
  exact ⟨s', hends, by rw [hglob]; exact Mem.load_store_same hg'⟩

/-! ## In the form of `Trust`

`Dot.runs` is the theorem in the form a theorem about a kernel is to have
(`PTXLean/Core/Trust/Basic.lean`), for the half that is about the runs. Applied to the
launch above. -/

theorem hstored : ∃ g', g.store out.toNat 4 sum = .ok g' := by
  cases h : g.store out.toNat 4 sum with
  | ok g' => exact ⟨g', rfl⟩
  | error e =>
    have : ((g.store out.toNat 4 sum).toOption).isSome = true := by decide +kernel
    rw [h] at this
    cases this

/-- The launch is one the form is about: `Machine.init` accepts it, and every variable
the code names has storage. -/
theorem hbegins : Trust.Begins linked launch (start g x y out 3) M := ⟨hM, by decide +kernel⟩

/-- It satisfies what the contract asks. -/
theorem hgiven : Given launch (start g x y out 3) := by
  obtain ⟨g', hg'⟩ := hstored
  exact ⟨rfl, rfl, x, y, out, 3, xs, ys, sum, g', rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, hg'⟩

-- No run of the launch fails, under any oracle; it can end; and wherever it ends the sum
-- is in the output cell.
example (oracle : List Nat) (f : Failure) : ¬ Run.Fails semantics linked ⟨M, oracle⟩ f :=
  runs.not_fails hbegins hgiven oracle f
example : ∃ oracle s', Run.Ends semantics linked ⟨M, oracle⟩ s' := runs.ends hbegins hgiven
example {oracle : List Nat} {s' : Exec} (h : Run.Ends semantics linked ⟨M, oracle⟩ s') :
    s'.machine.global.load out.toNat 4 = .ok sum := by
  obtain ⟨g', hg'⟩ := hstored
  have hp := runs.post_of_ends hbegins hgiven h x y out 3 xs ys sum g' rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hg'
  rw [hp.1]
  exact Mem.load_store_same hg'

-- The other half of the form, what the traces show, is not proved for the kernel. By
-- evaluation: the trace of the run to its end, and of every part of it from the start,
-- is synchronized and uniform; for three elements and for none.
example : ((machine? g x y out 3).map fun M =>
      (List.range (steps 3 + 1)).all fun k =>
        let tr := Trace.ofRun semantics linked (List.replicate k me) ⟨M, []⟩
        Trace.synchronized tr && Trace.uniform (Trust.threads launch) tr,
    (machine? g x y out 0).map fun M =>
      (List.range (steps 0 + 1)).all fun k =>
        let tr := Trace.ofRun semantics linked (List.replicate k me) ⟨M, []⟩
        Trace.synchronized tr && Trace.uniform (Trust.threads launch) tr)
    = (some true, some true) := by decide +kernel
-- The trace of the run to its end has the memory operations of the thread: two loads for
-- each element, the four loads of the arguments, and the store of the sum.
example : (machine? g x y out 3).map (fun M =>
      ((Trace.ofRun semantics linked (List.replicate (steps 3) me) ⟨M, []⟩).filter fun e =>
        match e with | .op _ => true | _ => false).length)
    = some 11 := by decide +kernel

end PTX.Tests.Kernels.Dot
