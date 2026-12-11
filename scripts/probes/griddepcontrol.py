#!/usr/bin/env python3
"""Does `griddepcontrol` change anything a program can see, in a launch that is alone?

`griddepcontrol.launch_dependents` "signals that specific dependents the runtime system
designated to react to this instruction can be scheduled"; `griddepcontrol.wait` "causes the
executing thread to wait until all prerequisite grids in flight have completed" (PTX ISA
9.7.15.14). The model is of one launch with no prerequisite grid and no dependent grid
(`docs/coverage.md`, decision 6), and there `griddepcontrol` changes nothing of its state
(`PTXLean/Instructions/Griddepcontrol.lean`). This probe shows that on the device, in an
ordinary launch of one grid (no dependent launch is built), the registers and the memory are
as without the instruction, and that `.wait` does not hold the threads for ever.

Two CTAs of 32 threads run a fixed sequence of instructions (the skeleton): each thread
computes from its index, stores, loads back, computes under guards that hold for some threads
of the warp and not for others, and stores again, eight words for each thread. Each case puts
`griddepcontrol` statements between every two instructions of the skeleton, and after the
last. The kernel is assembled by `ptxas -O0` (or the level given). The skeleton without any
`griddepcontrol` is run once, and each case once; that run and every case are compared with
the same expected words, those the skeleton gives as computed here in Python.

The probe also reads the machine code (`cuobjdump -sass`): `.wait` is an `ACQBULK` and
`.launch_dependents` a `PREEXIT`, and the sequence of these in the listing must be that of
the sites in the kernel; so the instruction is in the program that ran, once for each site.
The guard of a site is not compared: `ptxas` puts a branch around a guarded one.

The cases: each action under no guard, a guard (`@%g`, which holds for lanes 0 to 12) and its
complement (`@!%g`); and a case with both actions and the three guards mixed.

The gate runs it with `-O0`. Run by hand on 2026-12-11 through `scripts/gpu.sh`, on an RTX
5090 with CUDA 13.2: every case ok with `-O0` and with `-O3`, each with exit status 0; these
runs by hand are not in the saved logs of the gate.

  griddepcontrol.py         compare; exit status 1 on a difference
  griddepcontrol.py -O3     the same, with the optimizer on
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
OPT = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")

CTAS = 2
THREADS = 32       # in a CTA
WORDS = 8          # words stored by each thread
M32 = 0xffffffff

HEAD = f""".version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %off, %base; .reg .u32 %t, %l, %a, %b, %c; .reg .pred %g, %q;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %l, %tid.x;
 mov.u32 %t, %ctaid.x;
 mad.lo.u32 %t, %t, {THREADS}, %l;
 mul.wide.u32 %off, %t, {4 * WORDS};
 add.u64 %base, %buf, %off;
 setp.lt.u32 %g, %l, 13;
"""
TAIL = " ret;\n}\n"

# The skeleton: the instructions between which `griddepcontrol` goes.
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
    "setp.ne.u32 %q, %t, 37;",
    "selp.u32 %c, 7, 9, %q;",
    "st.global.u32 [%base+16], %c;",
    "add.u32 %c, %c, %a;",
    "st.global.u32 [%base+20], %c;",
    "ld.global.u32 %a, [%base+4];",
    "st.global.u32 [%base+24], %a;",
    "@%q st.global.u32 [%base+28], %t;",
]

def expected():
    """The words of the skeleton, for each thread."""
    out = []
    for t in range(CTAS * THREADS):
        g = t % THREADS < 13
        a = (t * 2654435761 + 12345) & M32
        w0 = a
        b = w0 ^ 0xdeadbeef
        w1 = b
        if g: b = (b + 1) & M32
        w2 = b
        if not g: b = (b << 3) & M32
        w3 = b
        q = t != 37
        c = 7 if q else 9
        w4 = c
        w5 = (c + a) & M32
        w6 = w1
        w7 = t if q else 0
        out += [w0, w1, w2, w3, w4, w5, w6, w7]
    return out

ACTIONS = {"launch_dependents": "PREEXIT", "wait": "ACQBULK"}
GUARDS = ["", "@%g ", "@!%g "]

CASES = {}
for act in ACTIONS:
    for gd in GUARDS:
        CASES[f"{gd}griddepcontrol.{act}"] = [f"{gd}griddepcontrol.{act};"]
CASES["mixed"] = [f"{gd}griddepcontrol.{act};" for act in ACTIONS for gd in GUARDS]

def kernel(gc):
    """The skeleton with the statements of `gc` between every two of its instructions, in
    turn, and after the last."""
    body = ""
    for i, s in enumerate(SKELETON):
        if gc: body += f" {gc[i % len(gc)]}\n"
        body += f" {s}\n"
    if gc: body += f" {gc[len(SKELETON) % len(gc)]}\n"
    return HEAD + body + TAIL

def sites(gc):
    """The machine instructions there should be, one for each site, in the order of the
    sites in the kernel."""
    return [ACTIONS[gc[i % len(gc)].rstrip(";").split(".")[-1]] for i in range(len(SKELETON) + 1)]

def run(src):
    path, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(path, "w").write(src)
    r = subprocess.run([f"{CUDA}/bin/ptxas", OPT, "-arch=sm_120", "-o", image, path],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300], None
    sass = subprocess.run([f"{CUDA}/bin/cuobjdump", "-sass", image], capture_output=True, text=True).stdout
    seen = re.findall(r"\b(ACQBULK|PREEXIT)\b", sass)
    size = 4 * WORDS * THREADS * CTAS
    o = subprocess.run([RUN, image, "k", "00", str(size), str(CTAS), "1", "1", str(THREADS), "1", "1"],
                       capture_output=True, text=True, timeout=60)
    if o.returncode: return "run: " + o.stderr.strip()[:200], seen
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{size // 4}I", data, 0)), seen

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    want = expected()
    base, seen0 = run(kernel([]))
    fail = 0
    if base != want or seen0:
        print(f"FAIL  the skeleton alone: {'words differ' if base != want else 'ACQBULK or PREEXIT without griddepcontrol'}")
        fail = 1
    else:
        print("ok    the skeleton alone")
    for name, gc in CASES.items():
        got, seen = run(kernel(gc))
        if got != want:
            print(f"FAIL  {name}: the words differ from those without griddepcontrol: {str(got)[:200]}")
            fail = 1
        elif seen != sites(gc):
            print(f"FAIL  {name}: machine code {seen}, expected {sites(gc)}")
            fail = 1
        else:
            print(f"ok    {name}")
    if not fail: print(f"ok    {len(CASES)} cases and the skeleton, {OPT}")
    return fail

if __name__ == "__main__":
    sys.exit(main())
