#!/usr/bin/env python3
"""Does `cp.async.bulk.prefetch` change anything a program can see?

`cp.async.bulk.prefetch.L2.global{.L2::cache_hint} [srcMem], size{, cache_policy}` "may
initiate an asynchronous prefetch of data from the location specified by source address
operand srcMem, in .src statespace, to the L2 cache" (PTX ISA 9.7.10.28.4.3). The model has
no caches: its state is registers, memory and what the threads of a launch share, and a
defined `cp.async.bulk.prefetch` changes none of it
(`PTXLean/Instructions/BulkPrefetch.lean`). This probe shows that on the device the
registers and the memory are as without the instruction. It cannot show what the
instruction does to the L2 cache, and claims nothing of it.

A warp of 32 threads runs a fixed sequence of instructions (the skeleton): each thread
computes from its index, stores into its eight words of the host buffer and into a
`.global` array `g` (256 bytes, aligned to 128), loads back from both, computes under guards
that hold for some threads and not for others, and stores again. Each case puts
`cp.async.bulk.prefetch` statements between every two instructions of the skeleton, and
after the last. Every address is aligned to 16 and in global memory: `[g]`, `[g+16]`, the
host buffer through its register `[%buf]` and `[%buf+48]`, and a register that differs from
thread to thread, `[%base]` (`%buf + 32 * tid`). The sizes are the constants 0, 16 and 64 and
a register that holds 48. Each site is under no guard, a guard (`@%g`, which holds for
threads 0 to 12) and its complement (`@!%g`). Three cases go beyond the memory of the
program, where the section gives no rule and the model none: 1048560 bytes from `[%buf]`
(the buffer has 1280), an address of global memory that the program does not have
(`%buf + 2^28`), and 1048560 bytes from `[g]`. The skeleton without any prefetch is run
once, and each case once; that run and every case are compared with the same expected
words, those the skeleton gives as computed here in Python, and with the 256 bytes of `g`,
which the kernel copies into the buffer at its end.

The probe also reads the machine code (`cuobjdump -sass`): the number of `UBLKPF.L2`
instructions must be the number of sites, so the instruction is in the program that ran,
once for each site.

**`.L2::cache_hint`, refused (`docs/deviations.md`, D41).** The section calls the cache
policy "a performance hint only" and gives no rule for bits that `createpolicy` did not
write. On the device some policies stop the launch: "an illegal instruction was
encountered" (error 715). The cases named `device: D41` put the form with a policy at every
site, `[%base]` and 32 bytes, each in a launch of its own. Under each guard: with the
policies all ones (a register and the constant -1), `0x0f00000000000000` and
`0xffffffff00000000` the launch must fail so; with one that `createpolicy` wrote, 0 (a
register and the constant), `0x0123456789abcdef` and `0x8000000000000000` the words must be
as without the instruction. Without a guard, the sixteen values of the bits 56 to 59, with
every other bit 0 and with every other bit 1: the launch must fail where bit 59 is set (the
values 8 to 15 of the four bits) and run as without the instruction where it is not. One
more case shows that `ld.global.L2::cache_hint` with the policy -1 fails alike.

On an RTX 5090 with CUDA 13.2 every case passed (64 cases, 59 of D41: one value is in both
lists of D41, and the skeleton), with `-O0` in the gate and by hand through `scripts/gpu.sh`
on 2026-12-11 with `-O3` (exit status 0).

  bulk-prefetch.py         compare; exit status 1 on a difference
  bulk-prefetch.py -O3     the same, with the optimizer on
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
 .reg .u64 %buf, %off, %base, %gb, %x, %far; .reg .b64 %cp, %p0, %p1, %pz;
 .reg .u32 %t, %a, %b, %c, %n48; .reg .pred %g, %q;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 mul.wide.u32 %off, %t, {4 * WORDS};
 add.u64 %base, %buf, %off;
 mov.u64 %gb, g;
 mul.wide.u32 %off, %t, 8;
 add.u64 %gb, %gb, %off;
 setp.lt.u32 %g, %t, 13;
 mov.u32 %n48, 48;
 createpolicy.fractional.L2::evict_last.b64 %cp, 1.0;
 mov.b64 %p0, 0;
 mov.b64 %p1, -1;
 mov.b64 %pz, 0x0123456789abcdef;
 add.u64 %far, %buf, 0x10000000;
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

# The skeleton: the instructions between which the prefetches go.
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

ADDRS = ["[g]", "[g+16]", "[%buf]", "[%buf+48]", "[%base]"]
SIZES = ["0", "16", "64", "%n48"]
GUARDS = ["", "@%g ", "@!%g "]
# D41: the policies with which the launch fails, and those with which it does not.
TRAPS = ["%p1", "-1", "0x0f00000000000000", "0xffffffff00000000"]
RUNS = ["%cp", "%p0", "0", "%pz", "0x8000000000000000"]
ILLEGAL = "run: error 715 (an illegal instruction was encountered) at cuCtxSynchronize()"

def site(gd, a, size, policy=None):
    if policy is None:
        return f"{gd}cp.async.bulk.prefetch.L2.global {a}, {size};"
    return f"{gd}cp.async.bulk.prefetch.L2.global.L2::cache_hint {a}, {size}, {policy};"

CASES = {}
for gd in GUARDS:
    for a in ADDRS:
        for size in SIZES:
            s = site(gd, a, size)
            CASES[s.rstrip(";")] = [s]
CASES["mixed"] = [site(GUARDS[i % 3], a, SIZES[i % 4]) for i, a in enumerate(ADDRS * 2)]
# Beyond the memory of the program: no rule in the section, none in the model.
CASES["beyond: 1048560 bytes from the buffer"] = [site("", "[%buf]", "1048560")]
CASES["beyond: an address the program does not have"] = [site("", "[%far]", "64")]
CASES["beyond: 1048560 bytes from g"] = [site("", "[g]", "1048560")]

# The cases of D41: the statement at every site, and whether the launch must fail.
DEVIATES = {}
for gd in GUARDS:
    for p in TRAPS + RUNS:
        s = site(gd, "[%base]", "32", p)
        DEVIATES["device: D41, " + s.rstrip(";")] = ([s], p in TRAPS)
for rest in (0, 0xffffffffffffffff & ~(0xf << 56)):
    for v in range(16):
        s = site("", "[%base]", "32", f"0x{rest | (v << 56):016x}")
        DEVIATES["device: D41, " + s.rstrip(";")] = ([s], v >= 8)
DEVIATES["device: D41, ld.global.L2::cache_hint.u32 %c, [%base], -1"] = (
    ["ld.global.L2::cache_hint.u32 %c, [%base], -1;"], True)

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
    n = len(re.findall(r"UBLKPF\.L2\b", sass))
    size = GAT + GBYTES
    o = subprocess.run([RUN, image, "k", "00", str(size), "1", "1", "1", str(THREADS), "1", "1"],
                       capture_output=True, text=True, timeout=60)
    if o.returncode: return "run: " + o.stderr.strip()[:200], n
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{size // 4}I", data, 0)), n

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    want = expected()
    base, c0 = run(kernel([]))
    fail = 0
    if base != want or c0:
        print(f"FAIL  the skeleton alone: {'words differ: ' + str(base)[:200] if base != want else 'UBLKPF without a prefetch'}")
        fail = 1
    else:
        print("ok    the skeleton alone")
    sites = len(SKELETON) + 1
    for name, ap in CASES.items():
        got, n = run(kernel(ap))
        if got != want:
            print(f"FAIL  {name}: the words differ from those without the prefetch: {str(got)[:200]}")
            fail = 1
        elif n != sites:
            print(f"FAIL  {name}: {n} UBLKPF.L2, expected {sites}")
            fail = 1
        else:
            print(f"ok    {name}")
    for name, (ap, traps) in DEVIATES.items():
        got, n = run(kernel(ap))
        if traps and got != ILLEGAL:
            print(f"FAIL  {name}: the launch was to fail with error 715 (D41): {str(got)[:200]}")
            fail = 1
        elif not traps and got != want:
            print(f"FAIL  {name}: the words differ from those without the prefetch: {str(got)[:200]}")
            fail = 1
        else:
            print(f"ok    {name}: {'error 715, as recorded' if traps else 'as without it'}")
    if not fail:
        print(f"ok    {len(CASES)} cases, {len(DEVIATES)} of D41 and the skeleton, {OPT}")
    return fail

if __name__ == "__main__":
    sys.exit(main())
