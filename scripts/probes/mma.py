#!/usr/bin/env python3
"""What does a warp compute with an integer `mma.sync`, and who has to take part?

`mma.sync.aligned.m16n8k16.row.col{.satfinite}.s32.atype.btype.s32 d, a, b, c` computes
D = A B + C for a 16x16 matrix A and 16x8 matrices B, C and D of which every thread of
the warp holds a fragment (PTX ISA 9.7.16.5.9, 9.7.16.5.14). This runs kernels on one
warp of the local GPU, assembled by `ptxas -O0`, and compares what comes out with the
exact result computed here and with what was observed on 2026-12-01 (RTX 5090, CUDA
13.2). What the model takes from it is in `PTXLean/Instructions/Mma.lean` and
`PTXLean/Core/Step/Basic.lean` (`alignedAt`); `docs/design.md`, 8.5.

Computed here, with the fragments loaded from memory:

* `layout`: A and B have one element each that is not 0, at 24 places. D has the product
  at the row of the one and the column of the other and is 0 elsewhere: the fragments are
  laid out as the spec says;
* `types`: random matrices for the four pairs of `.u8` and `.s8`; without `.satfinite`
  the exact sum is wrapped to 32 bits, with it it is limited to the range of `.s32`;
* `cancel`: an accumulator near the largest number, with products that would overflow it
  and others that cancel them, in both orders. `.satfinite` gives the exact sum: the sum
  is limited, not its parts;
* `in-place`: the accumulators are the destinations. The result is the same.

Observed, about who takes part (the numbers are how many of the 128 elements of D were
exact, were left untouched, and were equal to C):

* `late`: the odd lanes count to 200000 first. All elements are exact: the others waited;
* `two-sites`: the even lanes are at one `mma.sync` and the odd lanes at another with the
  same text. The kernel does not end within the time limit: they do not meet;
* `guard-false`: the guard fails for every lane. Nothing is written, and the kernel ends;
* `guard-true`: it holds for every lane, and the result is exact;
* `partial`, `exited`, `guard-mixed`, `late-exit`: a warp of 16 threads; the odd lanes
  exited before, skip it under a guard, or count and exit without coming to it. The lanes
  that execute it get C: the elements of the lanes that are missing count as 0. The spec
  calls two of these undefined and does not speak of a warp that is not full.

Recorded for the model, which computes the same kernels (`Tests/Instructions/Mma.lean`):

* `model-*`: kernels of instructions the model defines, with registers computed from the
  thread number; the four elements of D of every lane.

A kernel that waits forever would hang the device, so each run has a time limit.

  mma.py            compare with the recorded observations; exit status 1 on a difference
  mma.py --record   print the observations in the form of the tables below
"""
import os, random, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

# Each thread has 64 bytes of the buffer, at 64 times its lane: words 0 and 1 are its
# registers of A, word 2 that of B, words 3 to 6 those of C, and words 8 to 11 are where
# it stores those of D.
HEAD = """.version 7.0
.target sm_80
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %o; .reg .u32 %t, %x, %i, %a<2>, %b, %c<4>, %d<4>; .reg .pred %p, %even;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 cvt.u64.u32 %o, %t;
 shl.b64 %o, %o, 6;
 add.u64 %o, %buf, %o;
 and.b32 %x, %t, 1;
 setp.eq.u32 %even, %x, 0;
"""
LOAD = """ ld.global.u32 %a0, [%o]; ld.global.u32 %a1, [%o+4]; ld.global.u32 %b, [%o+8];
 ld.global.u32 %c0, [%o+12]; ld.global.u32 %c1, [%o+16]; ld.global.u32 %c2, [%o+20]; ld.global.u32 %c3, [%o+24];
 mov.u32 %d0, 0xdead; mov.u32 %d1, 0xdead; mov.u32 %d2, 0xdead; mov.u32 %d3, 0xdead;
"""
# The registers of the kernels the model computes too: from the thread number alone.
MODEL = """ add.u32 %a0, %t, 0x7f80fe03;
 add.u32 %a1, %a0, %a0;
 add.u32 %b, %t, 0x05fb8102;
 add.u32 %b, %b, %a1;
 add.u32 %c0, %t, 100;
 add.u32 %c1, %c0, %c0;
 add.u32 %c2, %t, 0x7ffffff0;
 add.u32 %c3, %t, 0xfffffffb;
"""
def store(r="d"):
    return "".join(f" st.global.u32 [%o+{32 + 4 * i}], %{r}{i};" for i in range(4)) + "\n ret;\n}\n"

def mma(types="s8.s8", sat="", d="d", guard=""):
    return (f" {guard}mma.sync.aligned.m16n8k16.row.col{sat}.s32.{types}.s32 "
            f"{{%{d}0,%{d}1,%{d}2,%{d}3}}, {{%a0,%a1}}, {{%b}}, {{%c0,%c1,%c2,%c3}};\n")

SPIN = " mov.u32 %i, {n};\nspin:\n sub.u32 %i, %i, 1;\n setp.ne.u32 %p, %i, 0;\n @%p bra spin;\n"

def pack(A, B, C):
    """The fragments of the three matrices, as the spec lays them out."""
    buf = bytearray(64 * 32)
    for lane in range(32):
        g, t = lane >> 2, lane % 4
        a = [A[g + (8 if i >= 4 else 0)][t * 4 + (i & 3)] & 0xff for i in range(8)]
        b = [B[t * 4 + i][g] & 0xff for i in range(4)]
        c = [C[g + (8 if i >= 2 else 0)][t * 2 + (i & 1)] & 0xffffffff for i in range(4)]
        words = [a[0] | a[1] << 8 | a[2] << 16 | a[3] << 24, a[4] | a[5] << 8 | a[6] << 16 | a[7] << 24,
                 b[0] | b[1] << 8 | b[2] << 16 | b[3] << 24] + c
        struct.pack_into("<7I", buf, 64 * lane, *words)
    return buf

def launch(name, body, buf=None, threads=32, tail=None):
    """The words 8 to 11 of every lane, or None if the kernel does not end in time."""
    src, image = os.path.join(TMP, name + ".ptx"), os.path.join(TMP, name + ".o")
    open(src, "w").write(HEAD + body + (tail or store()))
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    try:
        out = subprocess.run([RUN, image, "k", (buf or bytearray(1)).hex(), str(64 * 32), "1", "1", "1",
                              str(threads), "1", "1"], capture_output=True, text=True, timeout=20, check=True).stdout
    except subprocess.TimeoutExpired:
        return None
    data = bytes(int(x, 16) for x in out.split())
    return [list(struct.unpack_from("<4I", data, 64 * lane + 32)) for lane in range(32)]

def matrix(rows):
    """D as a matrix, from the words of the lanes."""
    D = [[None] * 8 for _ in range(16)]
    for lane in range(32):
        g, t = lane >> 2, lane % 4
        for i in range(4):
            D[g + (8 if i >= 2 else 0)][t * 2 + (i & 1)] = rows[lane][i]
    return D

def exact(A, B, C):
    return [[sum(A[i][k] * B[k][j] for k in range(16)) + C[i][j] for j in range(8)] for i in range(16)]
def wrap(E): return [[x & 0xffffffff for x in r] for r in E]
def clamp(E): return [[max(-(1 << 31), min((1 << 31) - 1, x)) & 0xffffffff for x in r] for r in E]
def zeros(r, c): return [[0] * c for _ in range(r)]
def signed(x): return x - (1 << 32) if x >> 31 else x

def computed():
    """The tests that are compared with the exact result. A list of names that failed."""
    rnd, bad = random.Random(2), []
    for trial in range(24):
        i, k, j = rnd.randrange(16), rnd.randrange(16), rnd.randrange(8)
        A, B, C = zeros(16, 16), zeros(16, 8), zeros(16, 8)
        A[i][k], B[k][j] = 3, 5
        want = zeros(16, 8); want[i][j] = 15
        if matrix(launch("layout", LOAD + mma(), pack(A, B, C))) != want: bad.append(f"layout {i} {k} {j}")
    for types, (la, ha), (lb, hb) in [("s8.s8", (-128, 127), (-128, 127)), ("u8.u8", (0, 255), (0, 255)),
                                      ("s8.u8", (-128, 127), (0, 255)), ("u8.s8", (0, 255), (-128, 127))]:
        A = [[rnd.randint(la, ha) for _ in range(16)] for _ in range(16)]
        B = [[rnd.randint(lb, hb) for _ in range(8)] for _ in range(16)]
        C = [[rnd.randint(-(1 << 31), (1 << 31) - 1) for _ in range(8)] for _ in range(16)]
        E = exact(A, B, C)
        if matrix(launch("types", LOAD + mma(types), pack(A, B, C))) != wrap(E): bad.append(f"types {types}")
        if matrix(launch("types", LOAD + mma(types, ".satfinite"), pack(A, B, C))) != clamp(E):
            bad.append(f"types {types} satfinite")
    A, B, C = zeros(16, 16), zeros(16, 8), zeros(16, 8)
    A[0] = [127] * 8 + [-127] * 8; A[1] = [-127] * 8 + [127] * 8
    for k in range(16): B[k][0] = B[k][1] = 127
    C[0][0] = C[1][1] = (1 << 31) - 5
    A[2][0] = 1; B[0][2] = 1; C[2][2] = (1 << 31) - 1
    A[3][0] = -1; B[0][3] = 1; C[3][3] = -(1 << 31)
    E = exact(A, B, C)
    if matrix(launch("cancel", LOAD + mma(sat=".satfinite"), pack(A, B, C))) != clamp(E) or clamp(E)[0][0] != (1 << 31) - 5:
        bad.append("cancel")
    A = [[rnd.randint(-128, 127) for _ in range(16)] for _ in range(16)]
    B = [[rnd.randint(-128, 127) for _ in range(8)] for _ in range(16)]
    C = [[rnd.randint(-1000, 1000) for _ in range(8)] for _ in range(16)]
    if matrix(launch("in-place", LOAD + mma(d="c"), pack(A, B, C), tail=store("c"))) != wrap(exact(A, B, C)):
        bad.append("in-place")
    return bad

# name -> (threads, body): who takes part. The matrices are the same for all.
PART = {
  "late": (32, " @%even bra go;\n" + SPIN.format(n=200000) + "go:\n" + mma()),
  "two-sites": (32, " @!%even bra odd;\n" + mma() + " bra done;\nodd:\n" + mma() + "done:\n"),
  "guard-false": (32, " setp.eq.u32 %p, %t, 99;\n" + mma(guard="@%p ")),
  "guard-true": (32, " setp.ne.u32 %p, %t, 99;\n" + mma(guard="@%p ")),
  "partial": (16, mma()),
  "exited": (32, " @%even bra go;\n ret;\ngo:\n" + mma()),
  "guard-mixed": (32, mma(guard="@%even ")),
  "late-exit": (32, " @%even bra go;\n" + SPIN.format(n=200000) + " ret;\ngo:\n" + mma()),
}
# What an RTX 5090 gave: how many of the 128 elements are exact, untouched, equal to C.
EXPECTED_PART = {
  'late': (128, 0, 0),
  'two-sites': None,
  'guard-false': (0, 128, 0),
  'guard-true': (128, 0, 0),
  'partial': (0, 0, 64),
  'exited': (0, 0, 64),
  'guard-mixed': (0, 64, 64),
  'late-exit': (0, 0, 64),
}

def part(name):
    rnd = random.Random(3)
    A = [[rnd.randint(-128, 127) for _ in range(16)] for _ in range(16)]
    B = [[rnd.randint(-128, 127) for _ in range(8)] for _ in range(16)]
    C = [[rnd.randint(1, 1000) for _ in range(8)] for _ in range(16)]
    threads, body = PART[name]
    rows = launch(name, LOAD + body, pack(A, B, C), threads)
    if rows is None: return None
    D, E = matrix(rows), wrap(exact(A, B, C))
    cells = [(i, j) for i in range(16) for j in range(8)]
    return (sum(D[i][j] == E[i][j] for i, j in cells), sum(D[i][j] == 0xdead for i, j in cells),
            sum(D[i][j] == C[i][j] for i, j in cells))

# name -> (modifiers of the types, .satfinite, destination): kernels the model computes
MODELS = {"model-s8-s8": ("s8.s8", "", "d"), "model-u8-s8-satfinite": ("u8.s8", ".satfinite", "d"),
          "model-s8-u8-in-place": ("s8.u8", "", "c"), "model-u8-u8": ("u8.u8", "", "d")}
# What an RTX 5090 gave: element 0 of every lane, then element 1, 2 and 3.
EXPECTED_MODEL = {
  'model-s8-s8': [
    [0xb5c, 0xd0d, 0xebe, 0x106f, 0xc28, 0xf59, 0x128a, 0x15bb, 0xcf4, 0x11a5, 0x1656, 0x1b07, 0xdc0, 0x13f1, 0x1a22, 0x2053, 0xe8c, 0x163d, 0x1dee, 0x259f, 0xf58, 0x1889, 0x21ba, 0x2aeb, 0x1024, 0x1ad5, 0x2586, 0x3037, 0x10f0, 0x1d21, 0x2952, 0x3583],
    [0xc98, 0xe4a, 0xffc, 0x11ae, 0xe28, 0x115a, 0x148c, 0x17be, 0xfb8, 0x146a, 0x191c, 0x1dce, 0x1148, 0x177a, 0x1dac, 0x23de, 0x12d8, 0x1a8a, 0x223c, 0x29ee, 0x1468, 0x1d9a, 0x26cc, 0x2ffe, 0x15f8, 0x20aa, 0x2b5c, 0x360e, 0x1788, 0x23ba, 0x2fec, 0x3c1e],
    [0x7ffff9e4, 0x7ffffd45, 0x800000a6, 0x80000407, 0x7ffffb78, 0x800001d9, 0x8000083a, 0x80000e9b, 0x7ffffd0c, 0x8000066d, 0x80000fce, 0x8000192f, 0x7ffffea0, 0x80000b01, 0x80001762, 0x800023c3, 0x80000034, 0x80000f95, 0x80001ef6, 0x80002e57, 0x800001c8, 0x80001429, 0x8000268a, 0x800038eb, 0x8000035c, 0x800018bd, 0x80002e1e, 0x8000437f, 0x800004f0, 0x80001d51, 0x800035b2, 0x80004e13],
    [0xfffffb9f, 0xffffff00, 0x261, 0x5c2, 0xfffffeb3, 0x514, 0xb75, 0x11d6, 0x1c7, 0xb28, 0x1489, 0x1dea, 0x4db, 0x113c, 0x1d9d, 0x29fe, 0x7ef, 0x1750, 0x26b1, 0x3612, 0xb03, 0x1d64, 0x2fc5, 0x4226, 0xe17, 0x2378, 0x38d9, 0x4e3a, 0x112b, 0x298c, 0x41ed, 0x5a4e],
  ],
  'model-u8-s8-satfinite': [
    [0x1f35c, 0x1f50d, 0x1f6be, 0x1f86f, 0x1f428, 0x1f759, 0x1fa8a, 0x1fdbb, 0x1f4f4, 0x1f9a5, 0x1fe56, 0x20307, 0x1f5c0, 0x1fbf1, 0x20222, 0x20853, 0x1f68c, 0x1fe3d, 0x205ee, 0x20d9f, 0x1f758, 0x20089, 0x209ba, 0x212eb, 0x1f824, 0x202d5, 0x20d86, 0x21837, 0x1f8f0, 0x20521, 0x21152, 0x21d83],
    [0x1f498, 0x1f64a, 0x1f7fc, 0x1f9ae, 0x1f628, 0x1f95a, 0x1fc8c, 0x1ffbe, 0x1f7b8, 0x1fc6a, 0x2011c, 0x205ce, 0x1f948, 0x1ff7a, 0x205ac, 0x20bde, 0x1fad8, 0x2028a, 0x20a3c, 0x211ee, 0x1fc68, 0x2059a, 0x20ecc, 0x217fe, 0x1fdf8, 0x208aa, 0x2135c, 0x21e0e, 0x1ff88, 0x20bba, 0x217ec, 0x2241e],
    [0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff, 0x80020434, 0x80021395, 0x800222f6, 0x80023257, 0x800205c8, 0x80021829, 0x80022a8a, 0x80023ceb, 0x8002075c, 0x80021cbd, 0x8002321e, 0x8002477f, 0x800208f0, 0x80022151, 0x800239b2, 0x80025213],
    [0x1ff9f, 0x20300, 0x20661, 0x209c2, 0x202b3, 0x20914, 0x20f75, 0x215d6, 0x205c7, 0x20f28, 0x21889, 0x221ea, 0x208db, 0x2153c, 0x2219d, 0x22dfe, 0x20bef, 0x21b50, 0x22ab1, 0x23a12, 0x20f03, 0x22164, 0x233c5, 0x24626, 0x21217, 0x22778, 0x23cd9, 0x2523a, 0x2152b, 0x22d8c, 0x245ed, 0x25e4e],
  ],
  'model-s8-u8-in-place': [
    [0xfffe0b5c, 0xfffe0d0d, 0xfffe0ebe, 0xfffe106f, 0xfffe0c28, 0xfffe0f59, 0xfffe128a, 0xfffe15bb, 0xfffe0cf4, 0xfffe11a5, 0xfffe1656, 0xfffe1b07, 0xfffe0dc0, 0xfffe13f1, 0xfffe1a22, 0xfffe2053, 0xfffe0e8c, 0xfffe163d, 0xfffe1dee, 0xfffe259f, 0xfffe0f58, 0xfffe1889, 0xfffe21ba, 0xfffe2aeb, 0xfffe1024, 0xfffe1ad5, 0xfffe2586, 0xfffe3037, 0xfffe10f0, 0xfffe1d21, 0xfffe2952, 0xfffe3583],
    [0xfffe0c98, 0xfffe0e4a, 0xfffe0ffc, 0xfffe11ae, 0xfffe0e28, 0xfffe115a, 0xfffe148c, 0xfffe17be, 0xfffe0fb8, 0xfffe146a, 0xfffe191c, 0xfffe1dce, 0xfffe1148, 0xfffe177a, 0xfffe1dac, 0xfffe23de, 0xfffe12d8, 0xfffe1a8a, 0xfffe223c, 0xfffe29ee, 0xfffe1468, 0xfffe1d9a, 0xfffe26cc, 0xfffe2ffe, 0xfffe15f8, 0xfffe20aa, 0xfffe2b5c, 0xfffe360e, 0xfffe1788, 0xfffe23ba, 0xfffe2fec, 0xfffe3c1e],
    [0x7ffffde4, 0x80000145, 0x800004a6, 0x80000807, 0x7fffff78, 0x800005d9, 0x80000c3a, 0x8000129b, 0x8000010c, 0x80000a6d, 0x800013ce, 0x80001d2f, 0x800002a0, 0x80000f01, 0x80001b62, 0x800027c3, 0x80000434, 0x80001395, 0x800022f6, 0x80003257, 0x800005c8, 0x80001829, 0x80002a8a, 0x80003ceb, 0x8000075c, 0x80001cbd, 0x8000321e, 0x8000477f, 0x800008f0, 0x80002151, 0x800039b2, 0x80005213],
    [0xffffff9f, 0x300, 0x661, 0x9c2, 0x2b3, 0x914, 0xf75, 0x15d6, 0x5c7, 0xf28, 0x1889, 0x21ea, 0x8db, 0x153c, 0x219d, 0x2dfe, 0xbef, 0x1b50, 0x2ab1, 0x3a12, 0xf03, 0x2164, 0x33c5, 0x4626, 0x1217, 0x2778, 0x3cd9, 0x523a, 0x152b, 0x2d8c, 0x45ed, 0x5e4e],
  ],
  'model-u8-u8': [
    [0x3f35c, 0x3f50d, 0x3f6be, 0x3f86f, 0x3f428, 0x3f759, 0x3fa8a, 0x3fdbb, 0x3f4f4, 0x3f9a5, 0x3fe56, 0x40307, 0x3f5c0, 0x3fbf1, 0x40222, 0x40853, 0x3f68c, 0x3fe3d, 0x405ee, 0x40d9f, 0x3f758, 0x40089, 0x409ba, 0x412eb, 0x3f824, 0x402d5, 0x40d86, 0x41837, 0x3f8f0, 0x40521, 0x41152, 0x41d83],
    [0x3f498, 0x3f64a, 0x3f7fc, 0x3f9ae, 0x3f628, 0x3f95a, 0x3fc8c, 0x3ffbe, 0x3f7b8, 0x3fc6a, 0x4011c, 0x405ce, 0x3f948, 0x3ff7a, 0x405ac, 0x40bde, 0x3fad8, 0x4028a, 0x40a3c, 0x411ee, 0x3fc68, 0x4059a, 0x40ecc, 0x417fe, 0x3fdf8, 0x408aa, 0x4135c, 0x41e0e, 0x3ff88, 0x40bba, 0x417ec, 0x4241e],
    [0x800201e4, 0x80020545, 0x800208a6, 0x80020c07, 0x80020378, 0x800209d9, 0x8002103a, 0x8002169b, 0x8002050c, 0x80020e6d, 0x800217ce, 0x8002212f, 0x800206a0, 0x80021301, 0x80021f62, 0x80022bc3, 0x80020834, 0x80021795, 0x800226f6, 0x80023657, 0x800209c8, 0x80021c29, 0x80022e8a, 0x800240eb, 0x80020b5c, 0x800220bd, 0x8002361e, 0x80024b7f, 0x80020cf0, 0x80022551, 0x80023db2, 0x80025613],
    [0x2039f, 0x20700, 0x20a61, 0x20dc2, 0x206b3, 0x20d14, 0x21375, 0x219d6, 0x209c7, 0x21328, 0x21c89, 0x225ea, 0x20cdb, 0x2193c, 0x2259d, 0x231fe, 0x20fef, 0x21f50, 0x22eb1, 0x23e12, 0x21303, 0x22564, 0x237c5, 0x24a26, 0x21617, 0x22b78, 0x240d9, 0x2563a, 0x2192b, 0x2318c, 0x249ed, 0x2624e],
  ],
}

def model(name):
    types, sat, d = MODELS[name]
    rows = launch(name, MODEL + mma(types, sat, d), tail=store(d))
    # the same from the registers as the kernel computes them
    A, B, C = zeros(16, 16), zeros(16, 8), zeros(16, 8)
    sa, sb = types.split(".")[0] == "s8", types.split(".")[1] == "s8"
    def byte(w, i, s):
        v = (w >> (8 * i)) & 0xff
        return v - 256 if s and v >= 128 else v
    for lane in range(32):
        g, t = lane >> 2, lane % 4
        a0 = (lane + 0x7f80fe03) & 0xffffffff; a1 = (2 * a0) & 0xffffffff
        b = (lane + 0x05fb8102 + a1) & 0xffffffff
        c = [lane + 100, 2 * (lane + 100), (lane + 0x7ffffff0) & 0xffffffff, (lane + 0xfffffffb) & 0xffffffff]
        for i in range(8): A[g + (8 if i >= 4 else 0)][t * 4 + (i & 3)] = byte((a0, a1)[i >> 2], i & 3, sa)
        for i in range(4): B[t * 4 + i][g] = byte(b, i, sb)
        for i in range(4): C[g + (8 if i >= 2 else 0)][t * 2 + (i & 1)] = signed(c[i])
    E = exact(A, B, C)
    want = clamp(E) if sat else wrap(E)
    return [[rows[lane][i] for lane in range(32)] for i in range(4)], matrix(rows) == want

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    record, fail = "--record" in sys.argv, 0
    bad = computed()
    print(("FAIL  computed: " + ", ".join(bad)) if bad else "ok    computed (layout, types, cancel, in-place)")
    fail |= bool(bad)
    for name in PART:
        got = part(name)
        if record: print(f"  {name!r}: {got!r},")
        elif got == EXPECTED_PART[name]: print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {got!r}"); fail = 1
    for name in MODELS:
        got, right = model(name)
        if not right: print(f"FAIL  {name}: not the exact result"); fail = 1
        if record:
            print(f"  {name!r}: [\n" + "".join("    [" + ", ".join(hex(v) for v in w) + "],\n" for w in got) + "  ],")
        elif got == EXPECTED_MODEL.get(name): print(f"ok    {name}")
        else: print(f"FAIL  {name}: differs from the record"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
