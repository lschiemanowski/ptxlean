import PTXLean.Instructions.TanhHalf

/-!
# The model on every result of the device for half-precision `tanh`, evaluated

Run by hand, needs no GPU and is not checked by the gate:

    scripts/gpu.sh python3 scripts/probes/tanh-half.py --dump FILE
    lake env lean --run scripts/probes/tanh-half-model.lean FILE

The file has a line `t a d` for every operand of the sweeps of `scripts/probes/tanh-half.py`
and of its cases that are executed and whose form the model defines, with the result of the
device, the operands of D34 left out. This evaluates the model's own `TanhHalf.allows` (the
definition, not a copy of it) on each, and that `TanhHalf.deviates` does not refuse it, and
prints how many it allows. The kernel of Lean checks a part of them
(`Tests/Instructions/TanhHalfVectors.lean`); this is the evaluator, on all.

What it printed on 2026-12-10, in about 55 s:

    525397 of 525397 results of the device are allowed by the model, 0 not
-/

open PTX PTX.Instructions

def typeOf : String → Option DataType
  | "f16" => some .f16 | "f16x2" => some .f16x2 | "bf16" => some .bf16
  | "bf16x2" => some .bf16x2 | _ => none

def main (args : List String) : IO UInt32 := do
  let path := args.headD "tanh-half.txt"
  let lines := (← IO.FS.lines path).toList.filter (· != "")
  let mut ok := 0
  let mut bad := 0
  for l in lines do
    match l.splitOn " " with
    | [tn, a, d] =>
      match typeOf tn, a.toNat?, d.toNat? with
      | some t, some a, some d =>
        let f : TanhHalf.Form := ⟨t, .bucket, .bucket⟩
        if !TanhHalf.deviates f (BitVec.ofNat _ a) &&
            TanhHalf.allows f (BitVec.ofNat _ a) (BitVec.ofNat _ d) then ok := ok + 1
        else
          bad := bad + 1
          if bad ≤ 10 then IO.println s!"not allowed: tanh.approx.{tn} {a} gives {d}"
      | _, _, _ => throw (IO.userError s!"a line that is not `t a d`: {l}")
    | _ => throw (IO.userError s!"a line that is not `t a d`: {l}")
  IO.println s!"{ok} of {lines.length} results of the device are allowed by the model, {bad} not"
  return if bad == 0 then 0 else 1
