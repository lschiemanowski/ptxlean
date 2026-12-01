#!/usr/bin/env python3
"""`add.sat.s32` of two constants, assembled without the optimizer (docs/deviations.md, D14).

"`.sat` limits result to MININT..MAXINT (no overflow) for the size and signedness of the
operation" (PTX ISA 9.7.1.1). This runs `add.sat.s32` on pairs of operands on the local
GPU, with the module assembled by `ptxas -O0` and by `ptxas -O3`, and compares what comes
out with what was observed on 2026-12-01 (RTX 5090, CUDA 13.2).

What was observed: with `-O0`, where both sources are constants and the first is `-2^31`,
the result is not the limited sum. It is the second constant minus the first, limited:
`7fffffff` for `-2^31 + 1` and for `-2^31 + (-1)`, 0 for `-2^31 + -2^31`; with 0 as the
second constant it is `-2^31`. With the constants the other way round, with a register as
either source, with any other first constant that was tried, with `add.sat.u32`, and
with the optimizer on, the result is the limited sum.

A register operand is loaded from memory, so that the assembler does not know it.

  add-sat-constants.py            compare with the recorded observations; exit status 1 on a difference
  add-sat-constants.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
MIN, MAX = -2**31, 2**31 - 1

def c(v): return ("const", v)
def r(v): return ("reg", v)

# first source, second source, observed with -O0, observed with -O3
TESTS = [
    (c(MIN), c(65536),   0x7fffffff, 0x80010000),
    (c(MIN), c(1),       0x7fffffff, 0x80000001),
    (c(MIN), c(-1),      0x7fffffff, 0x80000000),
    (c(MIN), c(MIN),     0x00000000, 0x80000000),
    (c(MIN), c(MIN + 1), 0x00000001, 0x80000000),
    (c(MIN), c(MAX),     0x7fffffff, 0xffffffff),
    (c(MIN), c(0),       0x80000000, 0x80000000),
    (c(65536), c(MIN),   0x80010000, 0x80010000),
    (c(-1), c(MIN),      0x80000000, 0x80000000),
    (c(MIN), r(65536),   0x80010000, 0x80010000),
    (c(MIN), r(-1),      0x80000000, 0x80000000),
    (r(MIN), c(65536),   0x80010000, 0x80010000),
    (r(MIN), c(-1),      0x80000000, 0x80000000),
    (r(65536), c(MIN),   0x80010000, 0x80010000),
    (c(MIN + 1), c(-5),  0x80000000, 0x80000000),
    (c(MAX), c(5),       0x7fffffff, 0x7fffffff),
    (c(5), c(MAX),       0x7fffffff, 0x7fffffff),
    (c(MAX), c(-5),      0x7ffffffa, 0x7ffffffa),
    (c(-7), c(3),        0xfffffffc, 0xfffffffc),
    (c(2**30), c(2**30), 0x7fffffff, 0x7fffffff),
]

def main():
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    n = len(TESTS)
    regs = []           # the values the registers are loaded with, 4 bytes each, from 0
    lines = [".version 7.0", ".target sm_80", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {", " .reg .u64 %buf; .reg .s32 %d, %x, %y;",
             " ld.param.u64 %buf, [pbuf];"]
    out = 8 * n
    for i, (a, b, _, _) in enumerate(TESTS):
        ops = []
        for name, (kind, v) in (("%x", a), ("%y", b)):
            if kind == "reg":
                lines.append(f" ld.global.s32 {name}, [%buf+{4 * len(regs)}];")
                regs.append(v)
                ops.append(name)
            else:
                ops.append(str(v))
        lines.append(f" add.sat.s32 %d, {ops[0]}, {ops[1]}; st.global.s32 [%buf+{out + 4 * i}], %d;")
    lines += [" ret;", "}"]
    src = os.path.join(TMP, "k.ptx")
    open(src, "w").write("\n".join(lines) + "\n")
    hexin = b"".join(struct.pack("<i", v) for v in regs).hex() or "00"
    got = {}
    for opt in ["-O0", "-O3"]:
        image = os.path.join(TMP, f"k{opt}.o")
        subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
        res = subprocess.run([runner, image, "k", hexin, str(out + 4 * n), "p:0"],
                             capture_output=True, text=True, check=True).stdout
        data = bytes(int(x, 16) for x in res.split())
        got[opt] = struct.unpack_from(f"<{n}I", data, out)
    fail = 0
    for i, (a, b, o0, o3) in enumerate(TESTS):
        name = f"{a[0]} {a[1]}, {b[0]} {b[1]}"
        g0, g3 = got["-O0"][i], got["-O3"][i]
        limited = max(MIN, min(MAX, a[1] + b[1])) & 0xffffffff
        if "--record" in sys.argv:
            print(f"    {name:34s} 0x{g0:08x}, 0x{g3:08x}   limited sum 0x{limited:08x}")
        elif (g0, g3) == (o0, o3):
            print(f"ok    {name}" + ("" if g0 == limited else f"   (-O0 gives {g0:08x}, the limited sum is {limited:08x})"))
        else:
            print(f"FAIL  {name}: -O0 0x{g0:08x} (expected 0x{o0:08x}), -O3 0x{g3:08x} (expected 0x{o3:08x})")
            fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
