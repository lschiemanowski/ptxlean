#!/usr/bin/env python3
"""Generate floating-point reference results on the local GPU.

For each table below this script writes a PTX kernel that applies a set of instructions to
every input record, runs it with scripts/probes/ptxrun.c, and stores inputs and results in
Tests/Core/FloatVectors.lean as packed numbers. Tests/Core/Float.lean checks the Lean
definitions against them.

Inputs are special values, all pairs of them, and pseudo-random values from a fixed seed, so
a rerun on the same GPU reproduces the file exactly.

Usage: scripts/probes/float-vectors.py            (needs the CUDA toolkit, gcc, an NVIDIA GPU)
"""
import os, random, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "Tests", "Core", "FloatVectors.lean")
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
TARGET = "sm_120a"      # an `a` target: needed for the conversions to the small formats
rng = random.Random(20261117)

subprocess.check_call(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"),
                       f"-I{CUDA}/include", "-lcuda"])


def run(body, decls, rec_bytes, records, check=True):
    """Run `body` once per record. `records` is a list of bytes objects of length rec_bytes
    (inputs filled in, result slots zero). Returns the list of records after the run."""
    n = len(records)
    ptx = f""".version 9.2
.target {TARGET}
.address_size 64
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %p, %end;
 .reg .pred %more;
{decls}
 ld.param.u64 %p, [pbuf];
 add.u64 %end, %p, {n * rec_bytes};
L:
{body}
 add.u64 %p, %p, {rec_bytes};
 setp.lt.u64 %more, %p, %end;
 @%more bra L;
 ret;
}}
"""
    src = os.path.join(TMP, "k.ptx")
    hexf = os.path.join(TMP, "in.hex")
    open(src, "w").write(ptx)
    open(hexf, "w").write(b"".join(records).hex())
    out = subprocess.run([RUN, src, "k", "@" + hexf, str(n * rec_bytes)],
                         capture_output=True, text=True)
    if out.returncode != 0:
        if not check:
            return None
        sys.exit(f"GPU run failed:\n{out.stderr}\n{ptx}")
    data = bytes(int(x, 16) for x in out.stdout.split())
    assert len(data) == n * rec_bytes
    return [data[i * rec_bytes:(i + 1) * rec_bytes] for i in range(n)]


def accepted(line, decls):
    """Whether the local toolkit assembles this instruction (some forms need a later PTX version)."""
    return run(line, decls, 16, [bytes(16)], check=False) is not None


tables = []   # (name, comment, word bits, words per record, records as lists of ints)


def table(name, comment, wbits, inputs, body, decls, nres):
    """inputs: list of tuples of ints (one per input word). The kernel reads input word j at
    [%p + j*wbytes] and writes result word j at [%p + (nin + j)*wbytes]."""
    wb = wbits // 8
    nin = len(inputs[0])
    words = nin + nres
    recs = [b"".join(v.to_bytes(wb, "little") for v in inp) + bytes(nres * wb) for inp in inputs]
    res = run(body, decls, words * wb, recs)
    rows = [[int.from_bytes(r[j * wb:(j + 1) * wb], "little") for j in range(words)] for r in res]
    tables.append((name, comment, wbits, words, rows))
    print(f"{name}: {len(rows)} records, {nres} results each")


# ---------------------------------------------------------------- inputs

def fbits(fmt, x):
    return struct.unpack("<I", struct.pack("<f", x))[0] if fmt == "f32" else \
        struct.unpack("<Q", struct.pack("<d", x))[0]


def specials(e, m):
    """Encodings of a binary format with e exponent and m mantissa bits that sit at the edges."""
    sign = 1 << (e + m)
    top = (1 << e) - 1
    bias = (1 << (e - 1)) - 1
    one = bias << m
    pos = [0, 1, 2, (1 << m) - 1, 1 << m, (1 << m) + 1,                # zero, subnormals, min normal
           one, one + 1, one - 1, one | (1 << (m - 1)),                # 1, neighbours, 1.5
           (bias + 1) << m | (1 << (m - 1)),                           # 3
           (bias - 2) << m | ((1 << m) // 3),                          # about 1/3
           (bias + m + 1) << m, ((bias + m + 1) << m) + 1,             # 2^(m+1), next
           (bias - m - 1) << m, (bias - m - 2) << m,                   # ulp(1)/2, ulp(1)/4
           ((top - 1) << m) | ((1 << m) - 1), (top - 1) << m,          # max, 2^emax
           top << m,                                                   # infinity
           (top << m) | (1 << (m - 1))]                                # NaN
    return pos + [sign | x for x in pos[:9]] + [sign | pos[16], sign | pos[18]]


def rand_enc(e, m, near=None, spread=None):
    """A random finite encoding; its exponent is within `spread` of that of `near` if given.
    One time in four the low mantissa bits are zero, which makes exact ties likely."""
    top = (1 << e) - 1
    if near is None:
        ex = rng.randrange(0, top)
    else:
        ex = min(max(((near >> m) & top) + rng.randint(-spread, spread), 0), top - 1)
    man = rng.getrandbits(m)
    if rng.random() < 0.25:
        man &= ~((1 << rng.randrange(1, m)) - 1)
    return (rng.getrandbits(1) << (e + m)) | (ex << m) | man


def triples(e, m, nrandom):
    sp = specials(e, m)
    out = []
    for i, a in enumerate(sp):
        for j, b in enumerate(sp):
            out.append((a, b, sp[(i * 7 + j * 3) % len(sp)]))
    bias = (1 << (e - 1)) - 1
    for _ in range(nrandom):
        a = rand_enc(e, m)
        b = rand_enc(e, m, a, m + 4)
        pe = ((a >> m) & ((1 << e) - 1)) + ((b >> m) & ((1 << e) - 1)) - bias
        c = rand_enc(e, m, max(pe, 0) << m, m + 4)
        out.append((a, b, c))
    return out


MODES = ["rn", "rz", "rm", "rp"]

# ---------------------------------------------------------------- arithmetic, f32 and f64

for ty, e, m, nrand in (("f32", 8, 23, 500), ("f64", 11, 52, 250)):
    wb = (1 + e + m) // 8
    body = [f" ld.global.{ty} %a, [%p]; ld.global.{ty} %b, [%p+{wb}]; ld.global.{ty} %c, [%p+{2 * wb}];"]
    slot = 3
    for op in ("add", "sub", "mul", "div"):
        for md in MODES:
            body.append(f" {op}.{md}.{ty} %r, %a, %b; st.global.{ty} [%p+{slot * wb}], %r;")
            slot += 1
    for md in MODES:
        body.append(f" fma.{md}.{ty} %r, %a, %b, %c; st.global.{ty} [%p+{slot * wb}], %r;")
        slot += 1
    for md in MODES:
        body.append(f" sqrt.{md}.{ty} %r, %a; st.global.{ty} [%p+{slot * wb}], %r;")
        slot += 1
    table(f"arith_{ty}",
          f"`{ty}`: words a, b, c, then add, sub, mul, div (a, b), fma (a, b, c), sqrt (a), "
          "each under rn, rz, rm, rp",
          8 * wb, triples(e, m, nrand), "\n".join(body), f" .reg .{ty} %a, %b, %c, %r;", 24)

# ---------------------------------------------------------------- arithmetic, f16 and bf16 (rn only)

for ty, reg, e, m in (("f16", "f16", 5, 10), ("bf16", "b16", 8, 7)):
    body = f""" ld.global.b16 %a, [%p]; ld.global.b16 %b, [%p+2]; ld.global.b16 %c, [%p+4];
 add.rn.{ty} %r, %a, %b; st.global.b16 [%p+6], %r;
 sub.rn.{ty} %r, %a, %b; st.global.b16 [%p+8], %r;
 mul.rn.{ty} %r, %a, %b; st.global.b16 [%p+10], %r;
 fma.rn.{ty} %r, %a, %b, %c; st.global.b16 [%p+12], %r;"""
    table(f"arith_{ty}", f"`{ty}`: words a, b, c, then add, sub, mul (a, b), fma (a, b, c), all rn",
          16, triples(e, m, 400), body, " .reg .b16 %a, %b, %c, %r;", 4)

# ---------------------------------------------------------------- conversions between formats


def around(values, e, m):
    """Source-format encodings at and next to the given ones."""
    out = []
    for v in values:
        for d in (-1, 0, 1):
            x = v + d
            if 0 <= x < (1 << (e + m + 1)):
                out.append(x)
    return out


def grid_sweep(src_e, src_m, lo_exp, hi_exp, steps, signed=True):
    """Source-format encodings: in each binade from 2^lo_exp to 2^hi_exp, `steps` evenly spaced
    mantissas, each with its two neighbours; then zeros and infinities."""
    bias = (1 << (src_e - 1)) - 1
    vals = []
    for ex in range(lo_exp, hi_exp + 1):
        for k in range(steps):
            vals.append(((ex + bias) << src_m) | (k * (1 << src_m) // steps))
    vals = around(vals, src_e, src_m)
    sign = 1 << (src_e + src_m)
    inf = ((1 << src_e) - 1) << src_m
    full = vals + [0, inf]
    if signed:
        full += [sign | v for v in vals] + [sign, sign | inf]
    return [(v,) for v in dict.fromkeys(full)]


# f64 -> f32: sweep of f64 values around the f32 grid in a few binades, plus specials
src = grid_sweep(11, 52, -152, -146, 8) + grid_sweep(11, 52, -2, 2, 16) + grid_sweep(11, 52, 126, 128, 8)
src += [(x,) for x in around([fbits("f64", struct.unpack("<f", struct.pack("<I", s))[0])
                               for s in specials(8, 23) if (s >> 23) & 255 != 255], 11, 52)]
src += [(rand_enc(11, 52, 1023 << 52, 160),) for _ in range(300)]
body = "\n".join([" ld.global.f64 %a, [%p];"] +
                 [f" cvt.{md}.f32.f64 %r, %a; st.global.f32 [%p+{8 * (i + 1)}], %r;" for i, md in enumerate(MODES)])
table("cvt_f32_f64", "`cvt.f32.f64`: word a (f64), then the f32 result under rn, rz, rm, rp",
      64, src, body, " .reg .f64 %a; .reg .f32 %r;", 4)

# f32 -> f16 (four modes) and f32 -> bf16 (rn, rz)
src = grid_sweep(8, 23, -27, -22, 8) + grid_sweep(8, 23, -16, -12, 16) + grid_sweep(8, 23, -1, 1, 32) \
    + grid_sweep(8, 23, 14, 17, 16) + [(rand_enc(8, 23, 127 << 23, 30),) for _ in range(300)]
body = "\n".join([" ld.global.f32 %a, [%p];"] +
                 [f" cvt.{md}.f16.f32 %h, %a; st.global.b16 [%p+{4 * (i + 1)}], %h;" for i, md in enumerate(MODES)])
table("cvt_f16_f32", "`cvt.f16.f32`: word a (f32), then the f16 result under rn, rz, rm, rp",
      32, src, body, " .reg .f32 %a; .reg .f16 %h;", 4)

src = grid_sweep(8, 23, -136, -131, 8) + grid_sweep(8, 23, -128, -125, 16) + grid_sweep(8, 23, -1, 1, 32) \
    + grid_sweep(8, 23, 126, 127, 16) + [(rand_enc(8, 23),) for _ in range(300)]
body = "\n".join([" ld.global.f32 %a, [%p];"] +
                 [f" cvt.{md}.bf16.f32 %h, %a; st.global.b16 [%p+{4 * (i + 1)}], %h;" for i, md in enumerate(("rn", "rz"))])
table("cvt_bf16_f32", "`cvt.bf16.f32`: word a (f32), then the bf16 result under rn, rz",
      32, src, body, " .reg .f32 %a; .reg .b16 %h;", 2)

# integer -> float
ints = []
for k in range(0, 64):
    for d in (-1, 0, 1):
        ints.append(((1 << k) + d) & ((1 << 64) - 1))
        ints.append((-(1 << k) + d) & ((1 << 64) - 1))
ints += [((1 << k) | (1 << (k - 24)) | (rng.getrandbits(1) << (k - 25))) for k in range(26, 64)]
ints += [rng.getrandbits(64) >> rng.randrange(0, 60) for _ in range(120)]
ints = [(x,) for x in dict.fromkeys(ints)]
body = [" ld.global.u64 %a, [%p];"]
slot = 1
for dst in ("f32", "f64"):
    for srct in ("s32", "u32", "s64", "u64"):
        for md in MODES:
            body.append(f" cvt.{md}.{dst}.{srct} %{dst[0]}{dst[1:]}, %a; st.global.{dst} [%p+{8 * slot}], %{dst[0]}{dst[1:]};")
            slot += 1
table("cvt_float_int",
      "integer to float: word a (64 bits), then for f32 and then f64 as destination: from s32, u32, "
      "s64, u64 (the low 32 bits of a for the 32-bit sources), each under rn, rz, rm, rp",
      64, ints, "\n".join(body), " .reg .u64 %a; .reg .f32 %f32; .reg .f64 %f64;", 32)

# float -> integer, in range only
fl = []
for k in list(range(0, 40)) + [2 ** 20, 2 ** 23 - 1, 2 ** 23, 2 ** 24 + 2, 2 ** 30]:
    for frac in (0.0, 0.25, 0.5, 0.75):
        for sg in (1.0, -1.0):
            fl.append(fbits("f32", sg * (k + frac)))
fl += [fbits("f32", rng.uniform(-3e9, 3e9) / (1 << rng.randrange(0, 34))) for _ in range(400)]
fl = [(x,) for x in dict.fromkeys(fl) if abs(struct.unpack("<f", struct.pack("<I", x))[0]) < 2 ** 31 - 200]
body = "\n".join([" ld.global.f32 %a, [%p];"] +
                 [f" cvt.{md}.s32.f32 %r, %a; st.global.s32 [%p+{4 * (i + 1)}], %r;"
                  for i, md in enumerate(("rni", "rzi", "rmi", "rpi"))])
table("cvt_s32_f32", "`cvt.s32.f32`: word a (f32, magnitude below 2^31), then the result under rni, rzi, rmi, rpi",
      32, fl, body, " .reg .f32 %a; .reg .s32 %r;", 4)

# ---------------------------------------------------------------- the small formats

# decoding: every byte value, converted to bf16 (exact)
for ty, regw in (("e4m3", 16), ("e5m2", 16), ("e2m3", 16), ("e3m2", 16), ("e2m1", 8), ("ue8m0", 16), ("s2f6", 16)):
    body = f" ld.global.b{regw} %h, [%p];\n cvt.rn.bf16x2.{ty}x2 %d, %h; st.global.b16 [%p+2], %d;"
    table(f"decode_{ty}", f"`cvt.rn.bf16x2.{ty}x2`: word c (a byte, upper byte zero), then the bf16 value of its low element",
          16, [(c,) for c in range(256)], body, f" .reg .b{regw} %h; .reg .b32 %d;", 1)

# encoding from f32 with .satfinite: a sweep across the whole range of the format
for ty, regw, lo, hi, steps, modes, signed in (
        ("e4m3", 16, -12, 10, 32, ("rn", "rz"), True),
        ("e5m2", 16, -20, 17, 16, ("rn", "rz"), True),
        ("e2m3", 16, -6, 4, 32, ("rn", "rz"), True),
        ("e3m2", 16, -7, 6, 32, ("rn", "rz"), True),
        ("e2m1", 8, -4, 4, 16, ("rn", "rz"), True),
        ("ue8m0", 16, -130, 127, 4, ("rz", "rp"), False)):
    src = grid_sweep(8, 23, lo, hi, steps, signed)
    decls = f" .reg .f32 %a; .reg .b{regw} %h;"
    have = [md for md in modes if accepted(f" cvt.{md}.satfinite.{ty}x2.f32 %h, %a, %a;", decls)]
    for md in modes:
        if md not in have:
            print(f"encode_{ty}: .{md} is not accepted by this toolkit, skipped")
    if not have:
        continue
    body = "\n".join([" ld.global.f32 %a, [%p];"] +
                     [f" cvt.{md}.satfinite.{ty}x2.f32 %h, %a, %a; st.global.b{regw} [%p+{4 * (i + 1)}], %h;"
                      for i, md in enumerate(have)])
    table(f"encode_{ty}",
          f"`cvt.satfinite.{ty}x2.f32`: word a (f32, used for both inputs), then the packed result under "
          + ", ".join(have) + " (its low element is the one checked)",
          32, src, body, decls, len(have))

# ---------------------------------------------------------------- write the Lean file

CHUNK = 64   # records per definition; keeps the numeric literals at a size Lean reads quickly
lines = ["""module

/-!
# Floating-point reference results from the GPU (generated)

Generated by `scripts/probes/float-vectors.py`; do not edit. Each table is a list of chunks,
and each chunk packs up to `chunkRecords` records into one number: record `i` of a chunk
occupies bits `i * words * wordBits` upwards, and within a record word `j` occupies bits
`j * wordBits` upwards. The inputs come first, then the results the GPU computed.

Produced on an NVIDIA GeForce RTX 5090 (target """ + TARGET + """, PTX ISA 9.2, CUDA 13.2).
`Tests/Core/Float.lean` says what each table is compared with.
-/

@[expose] public section

namespace PTX.Tests.FloatVectors

/-- A table of records: word size, words per record, number of records, packed chunks. -/
structure Table where
  wordBits : Nat
  words    : Nat
  count    : Nat
  chunks   : List Nat

def chunkRecords : Nat := """ + str(CHUNK) + "\n"]
for name, comment, wbits, words, rows in tables:
    chunks = []
    for i in range(0, len(rows), CHUNK):
        blob = 0
        for r, row in enumerate(rows[i:i + CHUNK]):
            for j, w in enumerate(row):
                blob |= w << ((r * words + j) * wbits)
        chunks.append(blob)
    lines.append(f"/-- {comment}. -/")
    lines.append(f"def {name} : Table where")
    lines.append(f"  wordBits := {wbits}")
    lines.append(f"  words := {words}")
    lines.append(f"  count := {len(rows)}")
    lines.append("  chunks := [")
    lines.append(",\n".join(f"    0x{c:x}" for c in chunks) + "]")
    lines.append("")
lines.append("end PTX.Tests.FloatVectors")
open(OUT, "w").write("\n".join(lines) + "\n")
print(f"wrote {OUT}: {os.path.getsize(OUT) // 1024} KiB")
