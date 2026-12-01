#!/usr/bin/env python3
"""Generate reference results for half-precision `mul` on the local GPU.

Writes Tests/Instructions/MulHalfVectors.lean: for each pair of 32-bit operands the
results of `mul.f16x2`, `mul.rn.ftz.f16x2`, `mul.sat.f16x2`, `mul.rn.ftz.sat.f16x2` and
`mul.bf16x2`, and for the low halves of the same operands the results of `mul.rn.f16`,
`mul.ftz.f16`, `mul.rn.sat.f16`, `mul.ftz.sat.f16` and `mul.rn.bf16`.
Tests/Instructions/MulHalfGpu.lean checks `MulHalf.values` against them.

An operand has two 16-bit elements, and the two elements of a record are chosen
independently, so that an element with a NaN, a flushed or a clamped result meets one
without. Most elements have their product near the smallest normal number of `.f16` or of
`.bf16`, where it shows when `.ftz` flushes an input or a result, near the largest
number, or near 1, where `.sat` clamps; the rest are special values of the two formats
and pseudo-random bits, whose products are mostly inexact. The operands are loaded from memory, so the assembler
cannot evaluate an instruction itself.

The module is assembled by `ptxas -O0`, the toolchain the model is of (docs/design.md,
9.1). The seed is fixed: a rerun on the same GPU reproduces the file exactly.

Usage: scripts/probes/mul-half-vectors.py       (needs the CUDA toolkit, gcc, an NVIDIA GPU)
"""
import os, random, struct, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "MulHalfVectors.lean")
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
ARCH = os.environ.get("PROBE_ARCH", "sm_120")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "kernelrun")
rng = random.Random(20261202)
subprocess.check_call(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "kernelrun.c"),
                       f"-I{CUDA}/include", "-lcuda"])

WORDS = 12         # a, b, five packed results, five scalar results
CHUNK = 64
BATCH = 1024       # records in one launch: the buffer is given on the command line
SIGN = 0x8000


def half(e, m):
    """The `.f16` encoding of 1.m * 2^e (10 bits of m)."""
    return ((e + 15) << 10) | m


def brain(e, m):
    """The `.bf16` encoding of 1.m * 2^e (7 bits of m)."""
    return ((e + 127) << 7) | m


def spread(norm, emin, emax, mbits, count):
    """Pairs whose product is near the smallest normal number, near the largest number, or
    near 1, of a format with exponents from `emin` to `emax`."""
    top = (1 << mbits) - 1
    mant = [0, 1, 2, 3, top, top - 1, 1 << (mbits - 1)]
    m = lambda: rng.choice(mant + [rng.getrandbits(mbits), rng.getrandbits(mbits)])
    out = []
    # The product around the smallest normal number, and down into the subnormal range.
    while len(out) < count // 3:
        e1 = rng.randint(emin, 4)
        e2 = emin - e1 + rng.randint(-3, 2)
        if not (emin <= e2 <= emax):
            continue
        out.append((norm(e1, m()) | rng.choice([0, SIGN]), norm(e2, m()) | rng.choice([0, SIGN])))
    # The product around the largest number.
    while len(out) < count // 2:
        e1 = rng.randint(0, emax)
        e2 = emax - e1 + rng.randint(-1, 1)
        if not (emin <= e2 <= emax):
            continue
        out.append((norm(e1, m()) | rng.choice([0, SIGN]), norm(e2, m()) | rng.choice([0, SIGN])))
    # A subnormal operand, which `.ftz` takes as zero, times a large number.
    while len(out) < 2 * count // 3:
        a = rng.choice([1, 2, top, 1 << (mbits - 1), rng.getrandbits(mbits) | 1]) | rng.choice([0, SIGN])
        b = norm(rng.randint(0, min(emax, mbits + 4)), m()) | rng.choice([0, SIGN])
        out.append((a, b) if rng.random() < 0.5 else (b, a))
    # The product around 1, where `.sat` clamps, and products of numbers near 1, which are
    # halfway between two numbers or close to it.
    while len(out) < count:
        e = rng.randint(-3, 3)
        out.append((norm(e, m()) | rng.choice([0, 0, SIGN]), norm(-e - rng.randint(0, 1), m()) | rng.choice([0, 0, SIGN])))
    return out


elements = spread(half, -14, 15, 10, 2000) + spread(brain, -126, 127, 7, 1200)
# Special values of the two formats, all pairs of them, and random bits.
SPECIAL = [0x0000, 0x8000, 0x3c00, 0xbc00, 0x7c00, 0xfc00, 0x7e00, 0xfe00, 0x7c01, 0x0001,
           0x8001, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x7bff, 0xfbff, 0x3800, 0x4000, 0x3bff,
           0x3f80, 0xbf80, 0x7f80, 0xff80, 0x7fc0, 0x7f81, 0x007f, 0x0080, 0x7f7f, 0xff7f]
for a in SPECIAL:
    for b in SPECIAL:
        elements.append((a, b))
for _ in range(1500):
    elements.append((rng.getrandbits(16), rng.getrandbits(16)))
if len(elements) % 2:
    elements.append((0, 0))
rng.shuffle(elements)
cases = [(elements[i][0] | elements[i + 1][0] << 16, elements[i][1] | elements[i + 1][1] << 16)
         for i in range(0, len(elements), 2)]
n = len(cases)


def kernel(count):
    return f""".version 7.8
.target sm_90
.address_size 64
.visible .entry k(.param .u64 pbuf)
{{
  .reg .u64 %p; .reg .b32 %a, %b, %d; .reg .b16 %ha, %hb, %hd; .reg .u32 %i; .reg .pred %more;
  ld.param.u64 %p, [pbuf];
  mov.u32 %i, 0;
L:
  ld.global.b32 %a, [%p]; ld.global.b32 %b, [%p+4];
  mul.f16x2 %d, %a, %b; st.global.b32 [%p+8], %d;
  mul.rn.ftz.f16x2 %d, %a, %b; st.global.b32 [%p+12], %d;
  mul.sat.f16x2 %d, %a, %b; st.global.b32 [%p+16], %d;
  mul.rn.ftz.sat.f16x2 %d, %a, %b; st.global.b32 [%p+20], %d;
  mul.bf16x2 %d, %a, %b; st.global.b32 [%p+24], %d;
  ld.global.b16 %ha, [%p]; ld.global.b16 %hb, [%p+4];
  mul.rn.f16 %hd, %ha, %hb; st.global.b16 [%p+28], %hd;
  mul.ftz.f16 %hd, %ha, %hb; st.global.b16 [%p+32], %hd;
  mul.rn.sat.f16 %hd, %ha, %hb; st.global.b16 [%p+36], %hd;
  mul.ftz.sat.f16 %hd, %ha, %hb; st.global.b16 [%p+40], %hd;
  mul.rn.bf16 %hd, %ha, %hb; st.global.b16 [%p+44], %hd;
  add.u64 %p, %p, {4 * WORDS}; add.u32 %i, %i, 1;
  setp.lt.u32 %more, %i, {count};
  @%more bra L;
  ret;
}}
"""


words = []
for s in range(0, n, BATCH):
    batch = cases[s:s + BATCH]
    src = os.path.join(TMP, f"mul{len(batch)}.ptx")
    image = os.path.join(TMP, f"mul{len(batch)}.o")
    open(src, "w").write(kernel(len(batch)))
    subprocess.check_call([f"{CUDA}/bin/ptxas", "-O0", f"-arch={ARCH}", "-o", image, src])
    buf = b"".join(struct.pack(f"<{WORDS}I", a, b, *([0] * (WORDS - 2))) for a, b in batch)
    out = subprocess.run([RUN, image, "k", buf.hex(), str(len(buf)), "p:0"], capture_output=True,
                         text=True, check=True).stdout.split()
    data = bytes(int(x, 16) for x in out[:len(buf)])
    words += struct.unpack(f"<{WORDS * len(batch)}I", data)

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
# Reference results for half-precision `mul` from the GPU (generated)

Generated by `scripts/probes/mul-half-vectors.py`; do not edit. The table is packed as
those of `Tests/Core/FloatVectors.lean`. An operand has two 16-bit elements, chosen
independently; most have their product near the smallest normal number of `.f16` or
`.bf16`, near the largest number, or near 1.

Produced on an NVIDIA GeForce RTX 5090 (target sm_120, PTX ISA 7.8, CUDA 13.2), with the
module assembled by `ptxas -O0` and the operands loaded from memory.
`Tests/Instructions/MulHalfGpu.lean` says what the table is compared with.
-/

@[expose] public section

namespace PTX.Tests.MulHalfVectors

open PTX.Tests.FloatVectors

/-- Words a, b, then `mul.f16x2`, `mul.rn.ftz.f16x2`, `mul.sat.f16x2`,
`mul.rn.ftz.sat.f16x2` and `mul.bf16x2` of them, then `mul.rn.f16`, `mul.ftz.f16`,
`mul.rn.sat.f16`, `mul.ftz.sat.f16` and `mul.rn.bf16` of their low halves. -/
def mul_half : Table where
  wordBits := 32
  words := %d
  count := %d
  chunks := [
""" % (WORDS, n))
    f.write(",\n".join("    0x%x" % c for c in chunks))
    f.write("]\n\nend PTX.Tests.MulHalfVectors\n")
print(f"{n} records, {15 * n} element results written to {OUT}")
