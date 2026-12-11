#!/usr/bin/env python3
"""Does `pmevent` change anything a program can see?

`pmevent a` "triggers a single performance monitor event indexed by immediate operand a, in
the range 0..15"; `pmevent.mask a` "triggers one or more of the performance monitor events.
Each bit in the 16-bit immediate operand a controls an event" (PTX ISA 9.7.21.3). The model
has no profiler: its state is registers, memory and what the threads of a launch share, and
`pmevent` changes none of it (`PTXLean/Instructions/Pmevent.lean`). This probe shows that on
the device the registers and the memory are as without the instruction. It says nothing of
the performance counters.

A warp of 32 threads runs a fixed sequence of instructions (the skeleton): each thread
computes from its index, stores, loads back, computes under guards that hold for some
threads and not for others, and stores again, eight words for each thread. Each case puts
`pmevent` statements between every two instructions of the skeleton, and after the last.
The kernel is assembled by `ptxas -O0` (or the level given). The skeleton without any
`pmevent` is run once, and each case once; that run and every case are compared with the same
expected words, those the skeleton gives as computed here in Python.

The probe also reads the machine code (`cuobjdump -sass`): the operands of the `PMTRIG`
instructions, in the order of the listing, must be those of the `pmevent` sites in the order
of the kernel, `2^k` for `pmevent k` and `m` for `pmevent.mask m`; so the instruction is in
the program that ran, once for each site, with the event or mask of that site. The guard of a
site is not compared: with `-O0` `ptxas` puts a branch around a guarded `PMTRIG`, and the
listing gives the `PMTRIG` itself no predicate.

The cases: each form alone at the edges of its range and within it (`pmevent 0`, `1`, `7`,
`15`, `(16-1)`; `pmevent.mask 0`, `1`, `0x8000`, `0xff`, `0xffff`, `WARP_SZ`), each under
no guard, a guard (`@%g`, which holds for threads 0 to 12) and its complement (`@!%g`); and
a case with all of them mixed.

On an RTX 5090 with CUDA 13.2 (2026-12-11) every case passed with `-O0` (in the gate) and,
run by hand, with `-O3`.

  pmevent.py         compare; exit status 1 on a difference
  pmevent.py -O3     the same, with the optimizer on
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
OPT = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")

THREADS = 32
WORDS = 8          # words stored by each thread
M32 = 0xffffffff

HEAD = f""".version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %off, %base; .reg .u32 %t, %a, %b, %c; .reg .pred %g, %q;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 mul.wide.u32 %off, %t, {4 * WORDS};
 add.u64 %base, %buf, %off;
 setp.lt.u32 %g, %t, 13;
"""
TAIL = " ret;\n}\n"

# The skeleton: the instructions between which `pmevent` goes.
SKELETON = [
    "mov.u32 %a, %t;",
    "mad.lo.u32 %a, %a, 2654435761, 12345;",
    "st.global.u32 [%base], %a;",
    "ld.global.u32 %b, [%base];",
    "xor.b32 %b, %b, 0xdeadbeef;",
    "st.global.u32 [%base+4], %b;",
    "@%g add.u32 %b, %b, 1;",
    "st.global.u32 [%base+8], %b;",
    "@!%g shl.b32 %b, %b, 3;",
    "st.global.u32 [%base+12], %b;",
    "setp.ne.u32 %q, %t, 5;",
    "selp.u32 %c, 7, 9, %q;",
    "st.global.u32 [%base+16], %c;",
    "add.u32 %c, %c, %a;",
    "st.global.u32 [%base+20], %c;",
    "ld.global.u32 %a, [%base+4];",
    "st.global.u32 [%base+24], %a;",
    "@%q st.global.u32 [%base+28], %t;",
]

def expected():
    """The words of the skeleton, for each thread: the section's arithmetic in Python."""
    out = []
    for t in range(THREADS):
        g = t < 13
        a = t
        a = (a * 2654435761 + 12345) & M32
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
        c = (c + a) & M32
        w5 = c
        w6 = w1
        w7 = t if q else 0
        out += [w0, w1, w2, w3, w4, w5, w6, w7]
    return out

SINGLE = ["0", "1", "7", "15", "(16-1)"]
MASK = ["0", "1", "0x8000", "0xff", "0xffff", "WARP_SZ"]
GUARDS = ["", "@%g ", "@!%g "]

def value(text):
    return 32 if text == "WARP_SZ" else eval(text)

CASES = {}
for k in SINGLE:
    for gd in GUARDS:
        CASES[f"{gd}pmevent {k}"] = [f"{gd}pmevent {k};"]
for m in MASK:
    for gd in GUARDS:
        CASES[f"{gd}pmevent.mask {m}"] = [f"{gd}pmevent.mask {m};"]
CASES["mixed"] = [f"{GUARDS[i % 3]}pmevent {k};" for i, k in enumerate(SINGLE)] + \
                 [f"{GUARDS[(i + 1) % 3]}pmevent.mask {m};" for i, m in enumerate(MASK)]

def kernel(pm):
    """The skeleton with the statements of `pm` between every two of its instructions, in
    turn, and after the last."""
    body = ""
    for i, s in enumerate(SKELETON):
        if pm: body += f" {pm[i % len(pm)]}\n"
        body += f" {s}\n"
    if pm: body += f" {pm[len(SKELETON) % len(pm)]}\n"
    return HEAD + body + TAIL

def pmtrigs(pm):
    """The operands the `PMTRIG` instructions should have, one for each `pmevent` site, in
    the order of the sites in the kernel."""
    want = []
    for i in range(len(SKELETON) + 1):
        s = pm[i % len(pm)]
        arg = s.rstrip(";").split()[-1]
        want.append(value(arg) if ".mask" in s else 1 << value(arg))
    return want

def run(src):
    path, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(path, "w").write(src)
    r = subprocess.run([f"{CUDA}/bin/ptxas", OPT, "-arch=sm_120", "-o", image, path],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300], None
    sass = subprocess.run([f"{CUDA}/bin/cuobjdump", "-sass", image], capture_output=True, text=True).stdout
    trig = [int(x, 16) for x in re.findall(r"PMTRIG\s+(0x[0-9a-f]+)", sass)]
    size = 4 * WORDS * THREADS
    o = subprocess.run([RUN, image, "k", "00", str(size), "1", "1", "1", str(THREADS), "1", "1"],
                       capture_output=True, text=True, timeout=60)
    if o.returncode: return "run: " + o.stderr.strip()[:200], trig
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{size // 4}I", data, 0)), trig

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    want = expected()
    base, trig0 = run(kernel([]))
    fail = 0
    if base != want or trig0:
        print(f"FAIL  the skeleton alone: {'words differ' if base != want else 'PMTRIG without pmevent'}")
        fail = 1
    else:
        print("ok    the skeleton alone")
    for name, pm in CASES.items():
        got, trig = run(kernel(pm))
        if got != want:
            print(f"FAIL  {name}: the words differ from those without pmevent: {str(got)[:200]}")
            fail = 1
        elif trig != pmtrigs(pm):
            print(f"FAIL  {name}: PMTRIG {[hex(x) for x in (trig or [])]}, expected {[hex(x) for x in pmtrigs(pm)]}")
            fail = 1
        else:
            print(f"ok    {name}")
    if not fail: print(f"ok    {len(CASES)} cases and the skeleton, {OPT}")
    return fail

if __name__ == "__main__":
    sys.exit(main())
