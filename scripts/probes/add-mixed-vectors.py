#!/usr/bin/env python3
"""Generate reference results for mixed-precision `add` on the local GPU.

Writes Tests/Instructions/AddMixedVectors.lean: for each pair of a 16-bit operand and a
single-precision operand the results of `add.rnd.f32.f16` under the four rounding modes,
of `add.rn.sat.f32.f16` and `add.rz.sat.f32.f16`, of `add.rnd.f32.bf16` under the four
rounding modes and of `add.rn.sat.f32.bf16`. The same 16 bits are read as `.f16` and as
`.bf16`. Tests/Instructions/AddMixedGpu.lean checks `AddMixed.valueOf` against them.

The pairs: the 16-bit operand far below the other, so that some or all of its bits are
rounded away; the two nearly cancelling; around 0 and 1, where `.sat` clamps; special
values, all pairs of them; and pseudo-random bits. The operands are loaded from memory,
so the assembler cannot evaluate an instruction itself. The seed is fixed: a rerun on the
same GPU reproduces the file exactly.

Usage: scripts/probes/add-mixed-vectors.py     (needs the CUDA toolkit, gcc, an NVIDIA GPU)
"""
import os, random, struct, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "AddMixedVectors.lean")
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
rng = random.Random(20261130)
subprocess.check_call(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"),
                       f"-I{CUDA}/include", "-lcuda"])

WORDS = 13         # a, c, then eleven results
CHUNK = 64
SIGN = 0x80000000


def bits(x):
    """The encoding of a Python float as a single."""
    return struct.unpack("<I", struct.pack("<f", x))[0]


def single(w):
    """The number a single-precision encoding stands for."""
    return struct.unpack("<f", struct.pack("<I", w))[0]


def half(h):
    """The single-precision encoding of what 16 bits stand for as `.f16`."""
    return bits(struct.unpack("<e", struct.pack("<H", h))[0])


def brain(h):
    """The single-precision encoding of what 16 bits stand for as `.bf16`."""
    return h << 16


def finite(w):
    return (w >> 23) & 0xff != 0xff


def scaled(w, k, m):
    """A single with the exponent of `w` plus `k` and the fraction `m`, if there is one."""
    e = max((w >> 23) & 0xff, 1) + k
    return (e << 23) | m if 0 < e < 255 else None


MANT = [0, 1, 2, 3, 0x7fffff, 0x7ffffe, 0x400000, 0x400001, 0x3fffff]
cases = []
for conv in (half, brain):
    # The 16-bit operand far below the other: its bits fall at and below the last place.
    start = len(cases)
    while len(cases) < start + 1100:
        h = rng.getrandbits(16)
        w = conv(h)
        if not finite(w) or w & 0x7fffffff == 0:
            continue
        c = scaled(w, rng.randint(8, 27), rng.choice(MANT + [rng.getrandbits(23)]))
        if c is None:
            continue
        cases.append((h, c | rng.choice([0, SIGN])))
    # Nearly cancelling: the other operand is the 16-bit one negated, a few places off.
    start = len(cases)
    while len(cases) < start + 700:
        h = rng.getrandbits(16)
        w = conv(h)
        if not finite(w):
            continue
        k = rng.choice([0, 1, 2, 3, rng.getrandbits(6), rng.getrandbits(16), rng.getrandbits(23)])
        c = (w ^ SIGN) + rng.choice([-k, k])
        if (c ^ w ^ SIGN) >> 31 or not finite(c):
            continue
        cases.append((h, c))
    # Around 0 and 1, where `.sat` clamps.
    start = len(cases)
    while len(cases) < start + 400:
        h = rng.getrandbits(16)
        x = single(conv(h))
        if not (abs(x) <= 2.0):
            continue
        y = rng.choice([0.0, 1.0, 0.5, 1.0 - x, -x, 1.0 - x + 2.0 ** -24, 1.0 - x - 2.0 ** -25,
                        2.0 ** -149, rng.random(), -rng.random()])
        if abs(y) > 4.0:
            continue
        cases.append((h, bits(y)))
# Special values, all pairs of them, and random bits.
SPECIAL16 = [0x0000, 0x8000, 0x3c00, 0xbc00, 0x7c00, 0xfc00, 0x7e00, 0xfe00, 0x7c01, 0x0001,
             0x8001, 0x03ff, 0x0400, 0x7bff, 0xfbff, 0x3800, 0x3f80, 0xbf80, 0x7f80, 0xff80,
             0x7fc0, 0x7f81, 0x007f, 0x0080, 0x7f7f, 0x3bff]
SPECIAL32 = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000,
             0xffc00000, 0x7f800001, 0x00000001, 0x80000001, 0x807fffff, 0x007fffff, 0x00800000,
             0x80800000, 0x7f7fffff, 0xff7fffff, 0x3f000000, 0x40000000, 0x3f7fffff]
for h in SPECIAL16:
    for c in SPECIAL32:
        cases.append((h, c))
for _ in range(1000):
    cases.append((rng.getrandbits(16), rng.getrandbits(32)))
for _ in range(400):
    cases.append((rng.getrandbits(16), rng.choice(SPECIAL32)))

n = len(cases)
buf = b"".join(struct.pack("<13I", a, c, *([0] * 11)) for a, c in cases)
forms = ["rn.f32.f16", "rz.f32.f16", "rm.f32.f16", "rp.f32.f16", "rn.sat.f32.f16",
         "rz.sat.f32.f16", "rn.f32.bf16", "rz.f32.bf16", "rm.f32.bf16", "rp.f32.bf16",
         "rn.sat.f32.bf16"]
body = "\n".join(f"  add.{m} %r, %x, %y; st.global.f32 [%p+{8 + 4 * i}], %r;"
                 for i, m in enumerate(forms))
ptx = f""".version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf)
{{
  .reg .u64 %p; .reg .b16 %x; .reg .f32 %y, %r; .reg .u32 %i; .reg .pred %more;
  ld.param.u64 %p, [pbuf];
  mov.u32 %i, 0;
L:
  ld.global.b16 %x, [%p]; ld.global.f32 %y, [%p+4];
{body}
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
# Reference results for mixed-precision `add` from the GPU (generated)

Generated by `scripts/probes/add-mixed-vectors.py`; do not edit. The table is packed as
those of `Tests/Core/FloatVectors.lean`.

Produced on an NVIDIA GeForce RTX 5090 (target sm_120, PTX ISA 9.2, CUDA 13.2), with the
operands loaded from memory. `Tests/Instructions/AddMixedGpu.lean` says what the table is
compared with.
-/

@[expose] public section

namespace PTX.Tests.AddMixedVectors

open PTX.Tests.FloatVectors

/-- Words a (16 bits), c, then `add.rnd.f32.f16` under rn, rz, rm, rp, `add.rn.sat.f32.f16`,
`add.rz.sat.f32.f16`, `add.rnd.f32.bf16` under rn, rz, rm, rp, and `add.rn.sat.f32.bf16`. -/
def add_mixed : Table where
  wordBits := 32
  words := %d
  count := %d
  chunks := [
""" % (WORDS, n))
    f.write(",\n".join("    0x%x" % c for c in chunks))
    f.write("]\n\nend PTX.Tests.AddMixedVectors\n")
print(f"{n} records, {11 * n} results written to {OUT}")
