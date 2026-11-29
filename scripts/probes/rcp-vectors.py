#!/usr/bin/env python3
"""Generate reference results for `rcp` on the local GPU.

Writes Tests/Instructions/RcpVectors.lean: for each single-precision operand the results
of `rcp.approx.f32`, `rcp.approx.ftz.f32`, `rcp.rnd.f32` under the four rounding modes,
`rcp.rn.ftz.f32` and `rcp.rz.ftz.f32`; for each double-precision operand the results of
`rcp.rnd.f64` under the four rounding modes. Tests/Instructions/RcpGpu.lean checks
`Rcp.allowed` and `Rcp.valueOf` against them.

The operands: special values; subnormal numbers, whose reciprocal is beyond the format or
near its largest number; large numbers, whose reciprocal is subnormal or near the smallest
normal number; powers of two and their neighbours, whose reciprocal is next to a power of
two; and pseudo-random bits. The operand is loaded from memory, so the assembler cannot
evaluate an instruction itself. The seed is fixed: a rerun on the same GPU reproduces the
file exactly. `scripts/probes/rcp-exhaustive.c` tests the approximate form on every operand.

Usage: scripts/probes/rcp-vectors.py     (needs the CUDA toolkit, gcc, an NVIDIA GPU)
"""
import os, random, struct, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "RcpVectors.lean")
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
rng = random.Random(20261201)
subprocess.check_call(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"),
                       f"-I{CUDA}/include", "-lcuda"])
CHUNK = 64


def run(ptx, buf):
    src = os.path.join(TMP, "rcp.ptx")
    open(src, "w").write(ptx)
    hexfile = os.path.join(TMP, "in.hex")
    open(hexfile, "w").write(buf.hex())
    out = subprocess.run([RUN, src, "k", "@" + hexfile, str(len(buf))], capture_output=True,
                         text=True, check=True).stdout.split()
    return bytes(int(x, 16) for x in out[:len(buf)])


def kernel(words, bytes_, reg, load, body, n):
    return f""".version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf)
{{
  .reg .u64 %p; .reg {reg} %x, %r; .reg .u32 %i; .reg .pred %more;
  ld.param.u64 %p, [pbuf];
  mov.u32 %i, 0;
L:
  {load} %x, [%p];
{body}
  add.u64 %p, %p, {words * bytes_}; add.u32 %i, %i, 1;
  setp.lt.u32 %more, %i, {n};
  @%more bra L;
  ret;
}}
"""


def chunks(words, per, bits):
    out = []
    n = len(words) // per
    for s in range(0, n, CHUNK):
        v = 0
        for i, w in enumerate(words[s * per:(s + CHUNK) * per]):
            v |= w << (bits * i)
        out.append(v)
    return out


# Single precision.
S = 0x80000000
cases = [0x00000000, 0x80000000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001,
         0x7fffffff, 0x3f800000, 0xbf800000, 0x40000000, 0x3f000000, 0x40400000, 0x41200000,
         0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000, 0x7f7fffff,
         0xff7fffff, 0x00200000, 0x001fffff, 0x00200001, 0x00400000, 0x003fffff, 0x7e800000,
         0x7e7fffff, 0x7e800001, 0x7f000000, 0x7effffff, 0x7f000001]
# Subnormal operands: the reciprocal is beyond the format, or near its largest number.
for _ in range(500):
    cases.append((rng.getrandbits(rng.randint(1, 23)) or 1) | rng.choice([0, S]))
for k in range(-40, 41):
    cases.append(0x00200000 + k)
# Large operands: the reciprocal is subnormal, or near the smallest normal number.
for _ in range(500):
    cases.append(((rng.randint(250, 254)) << 23) | rng.getrandbits(23) | rng.choice([0, S]))
for k in range(-40, 41):
    cases.append(0x7e800000 + k)
# Powers of two and their neighbours.
for e in range(1, 255):
    for k in (-2, -1, 0, 1, 2):
        cases.append(((e << 23) + k) | rng.choice([0, S]))
# Random bits, and random numbers of ordinary size.
for _ in range(1500):
    cases.append(rng.getrandbits(32))
for _ in range(1000):
    cases.append((rng.randint(100, 150) << 23) | rng.getrandbits(23) | rng.choice([0, S]))
forms32 = ["approx.f32", "approx.ftz.f32", "rn.f32", "rz.f32", "rm.f32", "rp.f32", "rn.ftz.f32",
           "rz.ftz.f32"]
W32 = 1 + len(forms32)
n32 = len(cases)
body = "\n".join(f"  rcp.{m} %r, %x; st.global.f32 [%p+{4 * (i + 1)}], %r;"
                 for i, m in enumerate(forms32))
data = run(kernel(W32, 4, ".f32", "ld.global.f32", body, n32),
           b"".join(struct.pack(f"<{W32}I", a, *([0] * len(forms32))) for a in cases))
words32 = struct.unpack(f"<{W32 * n32}I", data)

# Double precision.
T = 1 << 63
cases64 = [0, T, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001,
           0x3ff0000000000000, 0xbff0000000000000, 0x4000000000000000, 0x4008000000000000,
           1, T | 1, 0x000fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff,
           0x0004000000000000, 0x0003ffffffffffff, 0x0004000000000001, 0x7fd0000000000000,
           0x7fcfffffffffffff, 0x7fd0000000000001, 0x7fe0000000000000]
for _ in range(300):
    cases64.append((rng.getrandbits(rng.randint(1, 52)) or 1) | rng.choice([0, T]))
for _ in range(300):
    cases64.append((rng.randint(2042, 2046) << 52) | rng.getrandbits(52) | rng.choice([0, T]))
for e in list(range(1, 2047, 16)) + [1, 2, 2045, 2046]:
    for k in (-1, 0, 1):
        cases64.append(((e << 52) + k) | rng.choice([0, T]))
for _ in range(700):
    cases64.append(rng.getrandbits(64))
for _ in range(700):
    cases64.append((rng.randint(900, 1150) << 52) | rng.getrandbits(52) | rng.choice([0, T]))
forms64 = ["rn.f64", "rz.f64", "rm.f64", "rp.f64"]
W64 = 1 + len(forms64)
n64 = len(cases64)
body = "\n".join(f"  rcp.{m} %r, %x; st.global.f64 [%p+{8 * (i + 1)}], %r;"
                 for i, m in enumerate(forms64))
data = run(kernel(W64, 8, ".f64", "ld.global.f64", body, n64),
           b"".join(struct.pack(f"<{W64}Q", a, *([0] * len(forms64))) for a in cases64))
words64 = struct.unpack(f"<{W64 * n64}Q", data)

with open(OUT, "w") as f:
    f.write("""module

public import Tests.Core.FloatVectors

/-!
# Reference results for `rcp` from the GPU (generated)

Generated by `scripts/probes/rcp-vectors.py`; do not edit. The tables are packed as those
of `Tests/Core/FloatVectors.lean`.

Produced on an NVIDIA GeForce RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2), with the
operand loaded from memory. `Tests/Instructions/RcpGpu.lean` says what the tables are
compared with.
-/

@[expose] public section

namespace PTX.Tests.RcpVectors

open PTX.Tests.FloatVectors

/-- `f32`: word a, then `rcp.approx`, `rcp.approx.ftz`, `rcp.rnd` under rn, rz, rm, rp,
`rcp.rn.ftz` and `rcp.rz.ftz`. -/
def rcp_f32 : Table where
  wordBits := 32
  words := %d
  count := %d
  chunks := [
""" % (W32, n32))
    f.write(",\n".join("    0x%x" % c for c in chunks(words32, W32, 32)))
    f.write("""]

/-- `f64`: word a, then `rcp.rnd` under rn, rz, rm, rp. -/
def rcp_f64 : Table where
  wordBits := 64
  words := %d
  count := %d
  chunks := [
""" % (W64, n64))
    f.write(",\n".join("    0x%x" % c for c in chunks(words64, W64, 64)))
    f.write("]\n\nend PTX.Tests.RcpVectors\n")
print(f"{n32} single-precision operands ({len(forms32) * n32} results), "
      f"{n64} double-precision operands ({len(forms64) * n64} results), written to {OUT}")
