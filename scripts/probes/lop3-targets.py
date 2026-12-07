#!/usr/bin/env python3
"""From which PTX version and on which targets does `ptxas` take `lop3` (PTX ISA 9.7.9.6)?

"Introduced in PTX ISA version 4.3. Support for .BoolOp qualifier introduced in PTX ISA
version 8.2." "Requires sm_50 or higher. Qualifier .BoolOp requires sm_70 or higher."

This asks `ptxas` (CUDA 13.2) for a kernel with one `lop3`, without `.BoolOp` and with it,
under the versions and the targets of `GRID`, and compares its answers with those
recorded here, which are what `Tests/Instructions/Lop3.lean` says the model answers for the
same grid (`validOn`, `grid`). No GPU is needed. The `ptxas` at hand assembles for no
target below `sm_75`; as in `scripts/probes/instructions.sh` (`probet`), the module names
the target in `.target` and is assembled for `sm_120`: `ptxas` then checks the module
against the target it names ("Instruction 'lop3' requires .target sm_50 or higher").

  lop3-targets.py            compare with the recorded answers; exit status 1 on a difference
  lop3-targets.py --record   print what ptxas answers
"""
import os, subprocess, sys, tempfile

CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

VERSIONS = ["4.2", "4.3", "7.0", "8.1", "8.2", "9.2"]
TARGETS = ["sm_37", "sm_50", "sm_52", "sm_60", "sm_70", "sm_75", "sm_90", "sm_120"]
FORMS = {"plain": "lop3.b32 %x, %x, %x, %x, 0x40;",
         "BoolOp": "lop3.or.b32 %x|%p, %x, %x, %x, 0x3f, %p;"}
# For each form, a row for each version: 1 where ptxas takes it on the target.
RECORDED = {
    "plain": ["00000000", "01100000", "01111100", "01111110", "01111110", "01111111"],
    "BoolOp": ["00000000", "00000000", "00000000", "00000000", "00001110", "00001111"],
}


def accepts(version, target, line):
    path = os.path.join(TMP, "k.ptx")
    with open(path, "w") as f:
        f.write(f".version {version}\n.target {target}\n.address_size 64\n"
                f".visible .entry k() {{\n  .reg .u32 %x; .reg .pred %p;\n  {line}\n  ret;\n}}\n")
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-arch=sm_120", "-o", os.devnull, path],
                       capture_output=True, text=True)
    return p.returncode == 0


def main():
    fail = 0
    for form, line in FORMS.items():
        rows = ["".join("1" if accepts(v, t, line) else "0" for t in TARGETS) for v in VERSIONS]
        if "--record" in sys.argv:
            print(f"    {form!r}: {rows},")
            continue
        for v, got, want in zip(VERSIONS, rows, RECORDED[form]):
            if got == want:
                print(f"ok    lop3 {form} PTX {v}: {got}")
            else:
                print(f"FAIL  lop3 {form} PTX {v}: ptxas {got}, recorded {want} "
                      f"(targets {' '.join(TARGETS)})")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
