#!/usr/bin/env python3
"""Generate reference results for half-precision `add` on the local GPU.

Writes Tests/Instructions/AddHalfVectors.lean: for each pair of 32-bit operands the
results of `add.f16x2`, `add.rn.ftz.f16x2`, `add.sat.f16x2`, `add.rn.ftz.sat.f16x2` and
`add.bf16x2`, and for the low halves of the same operands the results of `add.rn.f16`,
`add.ftz.f16`, `add.rn.sat.f16`, `add.ftz.sat.f16` and `add.rn.bf16`.
Tests/Instructions/AddHalfGpu.lean checks `AddHalf.values` against them.

An operand has two 16-bit elements, and the two elements of a record are chosen
independently, so that an element with a NaN, a flushed or a clamped result meets one
without. Most elements have their sum near the smallest normal number of `.f16` or of
`.bf16`, where it shows when `.ftz` flushes an input or a result, near 0 and 1, where
`.sat` clamps, or halfway between two numbers; the rest are special values of the two
formats and pseudo-random bits. The operands are loaded from memory, so the assembler
cannot evaluate an instruction itself.

The module is assembled by `ptxas -O0`, the toolchain the model is of (docs/design.md,
9.1). The seed is fixed: a rerun on the same GPU reproduces the file exactly.

Usage: scripts/probes/add-half-vectors.py       (needs the CUDA toolkit, gcc, an NVIDIA GPU)
"""
import os, random, struct, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Instructions", "AddHalfVectors.lean")
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
ARCH = os.environ.get("PROBE_ARCH", "sm_120")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "kernelrun")
rng = random.Random(20261201)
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


def near_min(norm, emin, mbits, count):
    """Pairs whose sum is near the smallest normal number of a format."""
    top = (1 << mbits) - 1
    mant = [0, 1, 2, 3, top, top - 1, 1 << (mbits - 1)]
    out = []
    # Cancellation down to the smallest normal number.
    while len(out) < count // 3:
        a = norm(rng.randint(emin, emin + 6), rng.choice(mant + [rng.getrandbits(mbits)]))
        k = rng.choice([1, 2, 3, 4, top, rng.getrandbits(4), rng.getrandbits(mbits)])
        b = (a - k) if rng.random() < 0.5 else (a + k)
        if not (norm(emin, 0) <= b < norm(-emin + 2, 0)):
            continue
        b |= SIGN
        out.append((a, b) if rng.random() < 0.5 else (b, a))
    # Sums of small numbers of the same sign.
    while len(out) < 2 * count // 3:
        a = norm(emin, rng.choice(mant + [rng.getrandbits(mbits)]))
        b = norm(rng.randint(emin, emin + 2), rng.choice(mant + [rng.getrandbits(mbits)]))
        s = rng.choice([0, SIGN])
        out.append((a | s, b | s))
    # Subnormal operands, which `.ftz` takes as zero.
    while len(out) < count:
        a = rng.choice([1, 2, top, 1 << (mbits - 1), rng.getrandbits(mbits) | 1]) | rng.choice([0, SIGN])
        b = rng.choice([0, SIGN, norm(emin, rng.choice(mant)), norm(emin, 0) | SIGN,
                        rng.getrandbits(mbits) | 1, (rng.getrandbits(mbits) | 1) | SIGN,
                        norm(rng.randint(emin, emin + 12), rng.getrandbits(mbits)), norm(0, 0)])
        out.append((a, b) if rng.random() < 0.5 else (b, a))
    return out


elements = near_min(half, -14, 10, 1500) + near_min(brain, -126, 7, 900)
# Around 0 and 1, where `.sat` clamps, and halfway between two numbers.
for norm, mbits in [(half, 10), (brain, 7)]:
    one, top = norm(0, 0), (1 << mbits) - 1
    for _ in range(500):
        x = rng.choice([0, one, norm(-1, 0), norm(-2, 0), norm(-1, 1 << (mbits - 1)), one - 1, one + 1,
                        norm(0, rng.getrandbits(mbits)), norm(-1, rng.getrandbits(mbits))])
        y = rng.choice([0, norm(-mbits - 1, 0), norm(-mbits - 2, 0), norm(-mbits, 0),
                        norm(-mbits - 1, 1), norm(-mbits - 1, top), norm(-1, 0), one,
                        norm(rng.randint(-mbits - 3, 0), rng.getrandbits(mbits))])
        elements.append((x | rng.choice([0, 0, SIGN]), y | rng.choice([0, 0, SIGN])))
# Special values of the two formats, all pairs of them, and random bits.
SPECIAL = [0x0000, 0x8000, 0x3c00, 0xbc00, 0x7c00, 0xfc00, 0x7e00, 0xfe00, 0x7c01, 0x0001,
           0x8001, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x7bff, 0xfbff, 0x3800, 0x4000, 0x3bff,
           0x3f80, 0xbf80, 0x7f80, 0xff80, 0x7fc0, 0x7f81, 0x007f, 0x0080, 0x7f7f, 0xff7f]
for a in SPECIAL:
    for b in SPECIAL:
        elements.append((a, b))
for _ in range(1300):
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
  add.f16x2 %d, %a, %b; st.global.b32 [%p+8], %d;
  add.rn.ftz.f16x2 %d, %a, %b; st.global.b32 [%p+12], %d;
  add.sat.f16x2 %d, %a, %b; st.global.b32 [%p+16], %d;
  add.rn.ftz.sat.f16x2 %d, %a, %b; st.global.b32 [%p+20], %d;
  add.bf16x2 %d, %a, %b; st.global.b32 [%p+24], %d;
  ld.global.b16 %ha, [%p]; ld.global.b16 %hb, [%p+4];
  add.rn.f16 %hd, %ha, %hb; st.global.b16 [%p+28], %hd;
  add.ftz.f16 %hd, %ha, %hb; st.global.b16 [%p+32], %hd;
  add.rn.sat.f16 %hd, %ha, %hb; st.global.b16 [%p+36], %hd;
  add.ftz.sat.f16 %hd, %ha, %hb; st.global.b16 [%p+40], %hd;
  add.rn.bf16 %hd, %ha, %hb; st.global.b16 [%p+44], %hd;
  add.u64 %p, %p, {4 * WORDS}; add.u32 %i, %i, 1;
  setp.lt.u32 %more, %i, {count};
  @%more bra L;
  ret;
}}
"""


words = []
for s in range(0, n, BATCH):
    batch = cases[s:s + BATCH]
    src = os.path.join(TMP, f"add{len(batch)}.ptx")
    image = os.path.join(TMP, f"add{len(batch)}.o")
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
# Reference results for half-precision `add` from the GPU (generated)

Generated by `scripts/probes/add-half-vectors.py`; do not edit. The table is packed as
those of `Tests/Core/FloatVectors.lean`. An operand has two 16-bit elements, chosen
independently; most have their sum near the smallest normal number of `.f16` or `.bf16`,
near 0 and 1, or halfway between two numbers.

Produced on an NVIDIA GeForce RTX 5090 (target sm_120, PTX ISA 7.8, CUDA 13.2), with the
module assembled by `ptxas -O0` and the operands loaded from memory.
`Tests/Instructions/AddHalfGpu.lean` says what the table is compared with.
-/

@[expose] public section

namespace PTX.Tests.AddHalfVectors

open PTX.Tests.FloatVectors

/-- Words a, b, then `add.f16x2`, `add.rn.ftz.f16x2`, `add.sat.f16x2`,
`add.rn.ftz.sat.f16x2` and `add.bf16x2` of them, then `add.rn.f16`, `add.ftz.f16`,
`add.rn.sat.f16`, `add.ftz.sat.f16` and `add.rn.bf16` of their low halves. -/
def add_half : Table where
  wordBits := 32
  words := %d
  count := %d
  chunks := [
""" % (WORDS, n))
    f.write(",\n".join("    0x%x" % c for c in chunks))
    f.write("]\n\nend PTX.Tests.AddHalfVectors\n")
print(f"{n} records, {15 * n} element results written to {OUT}")
