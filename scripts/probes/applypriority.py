#!/usr/bin/env python3
"""Does `applypriority` change anything a program can see?

`applypriority{.global}.L2::evict_normal [a], 128` "applies the cache eviction priority
specified by the .level::eviction_priority qualifier to the address range [a..a+size) in the
specified cache level" (PTX ISA 9.7.10.17). The model has no caches: its state is registers,
memory and what the threads of a launch share, and a defined `applypriority` changes none of
it (`PTXLean/Instructions/Applypriority.lean`). This probe shows that on the device the
registers and the memory are as without the instruction. It cannot show what the instruction
does to the L2 cache, and claims nothing of it.

A warp of 32 threads runs a fixed sequence of instructions (the skeleton): each thread
computes from its index, stores into its eight words of the host buffer and into a
`.global` array `g` (256 bytes, aligned to 128), loads back from both, computes under guards
that hold for some threads and not for others, and stores again. Each case puts
`applypriority` statements between every two instructions of the skeleton, and after the
last. Every address is aligned to 128 and in global memory: `[g]`, `[g+128]`, the host
buffer through its register `[%buf]` (`cuMemAlloc` aligns to 256) and `[%buf+128]`, and a
register computed from it, `[%p128]` (`%buf + 256`); each with `.global` and without a state
space (a generic address of global memory), under no guard, a guard (`@%g`, which holds for
threads 0 to 12) and its complement (`@!%g`). The skeleton without any `applypriority` is run
once, and each case once; that run and every case are compared with the same expected words,
those the skeleton gives as computed here in Python, and with the 256 bytes of `g`, which
the kernel copies into the buffer at its end.

The probe also reads the machine code (`cuobjdump -sass`): the number of `CCTL.E.DML2`
instructions must be the number of `applypriority` sites, so the instruction is in the program
that ran, once for each site.

On an RTX 5090 with CUDA 13.2 every case passed: run by hand through `scripts/gpu.sh` on
2026-12-11 with `-O0` and with `-O3` (exit status 0 both times), and with `-O0` in the gate.

  applypriority.py         compare; exit status 1 on a difference
  applypriority.py -O3     the same, with the optimizer on
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
OPT = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")

THREADS = 32
WORDS = 8                      # words stored by each thread into the buffer
GBYTES = 256                   # the array `g`
GAT = 4 * WORDS * THREADS      # where the kernel copies `g` into the buffer
M32 = 0xffffffff

HEAD = f""".version 9.2
.target sm_120
.address_size 64
.global .align 128 .b8 g[{GBYTES}];
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %off, %base, %gb, %p128, %x; .reg .u32 %t, %a, %b, %c; .reg .pred %g, %q;
 ld.param.u64 %buf, [pbuf];
 add.u64 %p128, %buf, 256;
 mov.u32 %t, %tid.x;
 mul.wide.u32 %off, %t, {4 * WORDS};
 add.u64 %base, %buf, %off;
 mov.u64 %gb, g;
 mul.wide.u32 %off, %t, 8;
 add.u64 %gb, %gb, %off;
 setp.lt.u32 %g, %t, 13;
"""

# The end: every thread copies one 8-byte word of `g` into the buffer (32 threads, 256 bytes).
TAIL = f""" bar.sync 0;
 ld.global.u64 %x, [%gb];
 mul.wide.u32 %off, %t, 8;
 add.u64 %off, %off, {GAT};
 add.u64 %off, %buf, %off;
 st.global.u64 [%off], %x;
 ret;
}}
"""

# The skeleton: the instructions between which `applypriority` goes.
SKELETON = [
    "mov.u32 %a, %t;",
    "mad.lo.u32 %a, %a, 2654435761, 12345;",
    "st.global.u32 [%base], %a;",
    "st.global.u32 [%gb], %a;",
    "ld.global.u32 %b, [%base];",
    "xor.b32 %b, %b, 0xdeadbeef;",
    "st.global.u32 [%base+4], %b;",
    "st.global.u32 [%gb+4], %b;",
    "@%g add.u32 %b, %b, 1;",
    "st.global.u32 [%base+8], %b;",
    "@!%g shl.b32 %b, %b, 3;",
    "st.global.u32 [%base+12], %b;",
    "setp.ne.u32 %q, %t, 5;",
    "selp.u32 %c, 7, 9, %q;",
    "st.global.u32 [%base+16], %c;",
    "ld.global.u32 %c, [%gb];",
    "add.u32 %c, %c, %a;",
    "st.global.u32 [%base+20], %c;",
    "ld.global.u32 %a, [%gb+4];",
    "st.global.u32 [%base+24], %a;",
    "@%q st.global.u32 [%base+28], %t;",
]

def expected():
    """The words of the skeleton for each thread, then the bytes of `g` as words: the
    section's arithmetic in Python."""
    out, garr = [], []
    for t in range(THREADS):
        g = t < 13
        a = (t * 2654435761 + 12345) & M32
        w0 = a
        b = w0 ^ 0xdeadbeef
        w1 = b
        if g: b = (b + 1) & M32
        w2 = b
        if not g: b = (b << 3) & M32
        w3 = b
        q = t != 5
        c = 7 if q else 9
        w4 = c
        w5 = (w0 + a) & M32
        w6 = w1
        w7 = t if q else 0
        out += [w0, w1, w2, w3, w4, w5, w6, w7]
        garr += [w0, w1]
    return out + garr

ADDRS = ["[g]", "[g+128]", "[%buf]", "[%buf+128]", "[%p128]"]
SPACES = [".global", ""]
GUARDS = ["", "@%g ", "@!%g "]

def site(gd, sp, a):
    return f"{gd}applypriority{sp}.L2::evict_normal {a}, 128;"

CASES = {}
for sp in SPACES:
    for a in ADDRS:
        for gd in GUARDS:
            CASES[site(gd, sp, a).rstrip(";")] = [site(gd, sp, a)]
CASES["mixed"] = [site(GUARDS[i % 3], SPACES[i % 2], a) for i, a in enumerate(ADDRS * 2)]

def kernel(ap):
    """The skeleton with the statements of `ap` between every two of its instructions, in
    turn, and after the last."""
    body = ""
    for i, s in enumerate(SKELETON):
        if ap: body += f" {ap[i % len(ap)]}\n"
        body += f" {s}\n"
    if ap: body += f" {ap[len(SKELETON) % len(ap)]}\n"
    return HEAD + body + TAIL

def run(src):
    path, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(path, "w").write(src)
    r = subprocess.run([f"{CUDA}/bin/ptxas", OPT, "-arch=sm_120", "-o", image, path],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300], None
    sass = subprocess.run([f"{CUDA}/bin/cuobjdump", "-sass", image], capture_output=True, text=True).stdout
    cctl = len(re.findall(r"CCTL\.E\.DML2\b", sass))
    size = GAT + GBYTES
    o = subprocess.run([RUN, image, "k", "00", str(size), "1", "1", "1", str(THREADS), "1", "1"],
                       capture_output=True, text=True, timeout=60)
    if o.returncode: return "run: " + o.stderr.strip()[:200], cctl
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{size // 4}I", data, 0)), cctl

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    want = expected()
    base, c0 = run(kernel([]))
    fail = 0
    if base != want or c0:
        print(f"FAIL  the skeleton alone: {'words differ: ' + str(base)[:200] if base != want else 'CCTL without applypriority'}")
        fail = 1
    else:
        print("ok    the skeleton alone")
    sites = len(SKELETON) + 1
    for name, ap in CASES.items():
        got, cctl = run(kernel(ap))
        if got != want:
            print(f"FAIL  {name}: the words differ from those without applypriority: {str(got)[:200]}")
            fail = 1
        elif cctl != sites:
            print(f"FAIL  {name}: {cctl} CCTL.E.DML2, expected {sites}")
            fail = 1
        else:
            print(f"ok    {name}")
    if not fail: print(f"ok    {len(CASES)} cases and the skeleton, {OPT}")
    return fail

if __name__ == "__main__":
    sys.exit(main())
