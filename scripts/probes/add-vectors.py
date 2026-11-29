#!/usr/bin/env python3
"""Generate reference results for single-precision `add` with `.ftz` and `.sat` on the
local GPU.

Writes Tests/Instructions/AddVectors.lean: for each pair of operands the results of
`add.rnd.ftz.f32` under the four rounding modes, of `add.rn.sat.f32`, of
`add.rn.ftz.sat.f32` and of `add.rz.sat.f32`. Tests/Instructions/AddGpu.lean checks
`AddFloat.valueOf` against them.

Most pairs have their sum near the smallest normal number, where it shows when `.ftz`
flushes an input or a result, or near 0 and 1, where `.sat` clamps; the rest are special
values and pseudo-random bits. The operands are loaded from memory, so the assembler
cannot evaluate an instruction itself. The seed is fixed: a rerun on the same GPU
reproduces the file exactly.

Usage: scripts/probes/add-vectors.py            (needs the CUDA toolkit, gcc, an NVIDIA GPU)
"""
import os, random, struct, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "AddVectors.lean")
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
rng = random.Random(20261129)
subprocess.check_call(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"),
                       f"-I{CUDA}/include", "-lcuda"])

WORDS = 9          # a, b, then seven results
CHUNK = 64
SIGN = 0x80000000


def norm(e, m):
    """The encoding of 1.m * 2^e."""
    return ((e + 127) << 23) | m


def bits(x):
    """The encoding of a Python float as a single."""
    return struct.unpack("<I", struct.pack("<f", x))[0]


MANT = [0, 1, 2, 3, 0x7fffff, 0x7ffffe, 0x400000]
cases = []
# Cancellation down to the smallest normal number: two numbers of opposite sign and nearly
# the same size, a few binades above it.
while len(cases) < 1500:
    e = rng.randint(-126, -118)
    a = norm(e, rng.choice(MANT + [rng.getrandbits(23)]))
    k = rng.choice([1, 2, 3, 4, 0x7fffff, rng.getrandbits(6), rng.getrandbits(23)])
    b = (a - k) if rng.random() < 0.5 else (a + k)
    if not (0x00800000 <= b < 0x7f800000):
        continue
    b |= SIGN
    if rng.random() < 0.5:
        a, b = b, a
    cases.append((a, b))
# Sums of small numbers of the same sign around the smallest normal number.
while len(cases) < 2200:
    a = norm(-126, rng.choice(MANT + [rng.getrandbits(23)]))
    b = norm(rng.randint(-126, -124), rng.choice(MANT + [rng.getrandbits(23)]))
    s = rng.choice([0, SIGN])
    cases.append((a | s, b | s))
# Subnormal operands, which `.ftz` takes as zero.
while len(cases) < 3000:
    a = rng.choice([1, 2, 0x7fffff, 0x400000, rng.getrandbits(23) | 1]) | rng.choice([0, SIGN])
    b = rng.choice([0, SIGN, norm(-126, rng.choice(MANT)), norm(-126, 0) | SIGN,
                    rng.getrandbits(23) | 1, (rng.getrandbits(23) | 1) | SIGN,
                    norm(rng.randint(-126, -100), rng.getrandbits(23)), 0x3f800000])
    if rng.random() < 0.5:
        a, b = b, a
    cases.append((a, b))
# Around 0 and 1, where `.sat` clamps.
while len(cases) < 3600:
    x = rng.choice([0.0, 1.0, 0.5, 0.25, 0.75, 1.0 - 2.0 ** -24, 1.0 + 2.0 ** -23, 2.0 ** -149])
    y = rng.choice([0.0, 2.0 ** -24, 2.0 ** -25, 2.0 ** -23, 2.0 ** -149, 2.0 ** -126, 0.5, 1.0,
                    rng.random(), rng.random() * 2.0 ** -20])
    a = bits(x) | rng.choice([0, 0, SIGN])
    b = bits(y) | rng.choice([0, 0, SIGN])
    cases.append((a, b))
# Special values, all pairs of them, and random bits.
SPECIAL = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000,
           0xffc00000, 0x7f800001, 0x00000001, 0x80000001, 0x807fffff, 0x007fffff, 0x00800000,
           0x80800000, 0x7f7fffff, 0xff7fffff, 0x3f000000, 0x40000000, 0x3f7fffff]
for a in SPECIAL:
    for b in SPECIAL:
        cases.append((a, b))
for _ in range(1000):
    cases.append((rng.getrandbits(32), rng.getrandbits(32)))

n = len(cases)
buf = b"".join(struct.pack("<9I", a, b, 0, 0, 0, 0, 0, 0, 0) for a, b in cases)
ptx = f""".version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf)
{{
  .reg .u64 %p; .reg .f32 %x, %y, %r; .reg .u32 %i; .reg .pred %more;
  ld.param.u64 %p, [pbuf];
  mov.u32 %i, 0;
L:
  ld.global.f32 %x, [%p]; ld.global.f32 %y, [%p+4];
  add.rn.ftz.f32 %r, %x, %y; st.global.f32 [%p+8], %r;
  add.rz.ftz.f32 %r, %x, %y; st.global.f32 [%p+12], %r;
  add.rm.ftz.f32 %r, %x, %y; st.global.f32 [%p+16], %r;
  add.rp.ftz.f32 %r, %x, %y; st.global.f32 [%p+20], %r;
  add.rn.sat.f32 %r, %x, %y; st.global.f32 [%p+24], %r;
  add.rn.ftz.sat.f32 %r, %x, %y; st.global.f32 [%p+28], %r;
  add.rz.sat.f32 %r, %x, %y; st.global.f32 [%p+32], %r;
  add.u64 %p, %p, {4 * WORDS}; add.u32 %i, %i, 1;
  setp.lt.u32 %more, %i, {n};
  @%more bra L;
  ret;
}}
"""
src = os.path.join(TMP, "add.ptx")
open(src, "w").write(ptx)
hexfile = os.path.join(TMP, "in.hex")
open(hexfile, "w").write(buf.hex())
out = subprocess.run([RUN, src, "k", "@" + hexfile, str(len(buf))], capture_output=True,
                     text=True, check=True).stdout.split()
data = bytes(int(x, 16) for x in out[:len(buf)])
words = struct.unpack(f"<{WORDS * n}I", data)

chunks = []
for s in range(0, n, CHUNK):
    v = 0
    for i, w in enumerate(words[s * WORDS:(s + CHUNK) * WORDS]):
        v |= w << (32 * i)
    chunks.append(v)

with open(OUT, "w") as f:
    f.write("""module

public import Tests.Core.FloatVectors

/-!
# Reference results for `add` with `.ftz` and `.sat` from the GPU (generated)

Generated by `scripts/probes/add-vectors.py`; do not edit. The table is packed as those of
`Tests/Core/FloatVectors.lean`. Most records have their sum near the smallest normal
number, or near 0 and 1.

Produced on an NVIDIA GeForce RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2), with the
operands loaded from memory. `Tests/Instructions/AddGpu.lean` says what the table is
compared with.
-/

@[expose] public section

namespace PTX.Tests.AddVectors

open PTX.Tests.FloatVectors

/-- `f32`: words a, b, then `add.rnd.ftz` under rn, rz, rm, rp, then `add.rn.sat`,
`add.rn.ftz.sat` and `add.rz.sat`. -/
def add_f32 : Table where
  wordBits := 32
  words := %d
  count := %d
  chunks := [
""" % (WORDS, n))
    f.write(",\n".join("    0x%x" % c for c in chunks))
    f.write("]\n\nend PTX.Tests.AddVectors\n")
print(f"{n} records, {7 * n} results written to {OUT}")
