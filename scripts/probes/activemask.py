#!/usr/bin/env python3
"""What does `activemask` give on the device?

"`activemask` queries predicated-on active threads from the executing warp and sets the
destination `d` with 32-bit integer mask where bit position in the mask corresponds to the
thread's `laneid`. [...] An active thread will contribute 1 for its entry in the result and
exited or inactive or predicated-off thread will contribute 0" (PTX ISA 9.7.15.12). This
runs kernels on the local GPU, assembled by `ptxas -O0`, and compares what comes out with
what was observed on 2026-12-03 and, for the cases of 48 threads, on 2026-12-11
(RTX 5090, CUDA 13.2). The model computes these
kernels as far as the instruction in `Tests/Instructions/Activemask.lean`, under the same
names (it reads the register and does not store it), with the mask the device gave as the
answer of the oracle: which threads are active together is not in the
model, which says of the mask only that it has the bit of the executing thread and no bit
of a thread that has exited or is not there.

A kernel begins with

    mov.u32 %t, %tid.x          mov.b32 %m, 0xdead
    mov.u32 %l, %laneid         setp.lt.u32 %lo, %l, 16      // the lanes 0 to 15

and stores `%m` to word `%t` of the buffer at its end.

The outcome is the masks that were stored, each with the threads that stored it (a mask
of threads: bit `t` for thread `t`); 0xdead is a thread that did not execute `activemask`,
and 0 one that exited before it stored.

* `all`: one warp: every thread gets 0xffffffff;
* `part of a warp`: 20 threads: 0x000fffff;
* `two warps`: 64 threads: each has the mask of its own warp, 0xffffffff;
* `a warp and a part`: 40 threads: 0xffffffff and 0x000000ff;
* `exited`: the lanes 16 to 31 exit first: the others get 0x0000ffff;
* `guard`: `@%lo activemask`: the lanes 0 to 15 get 0x0000ffff, the mask of the threads
  whose guard holds, and the others do not execute it;
* `two ways`: the lanes 0 to 15 branch to one `activemask` and the others go to another:
  each half gets the mask of its half;
* `one way, later`: the lanes 0 to 15 go round a loop first and all come to the same
  `activemask`.

Each of the last four is run again with 48 threads (`..., 48 threads`): a full warp and a
second one with the lanes 0 to 15 only.

  activemask.py            compare with the recorded observations; exit status 1 on a difference
  activemask.py --record   print the observations in the form of the table below
  activemask.py -O3        the same with the optimizer of ptxas on (not run by the gate)
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
# The level of the assembler's optimizer: -O0, which the model is of, unless one is given.
OPT = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")

HEAD = """.version 7.0
.target sm_75
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %o; .reg .u32 %t, %l, %i; .reg .b32 %m; .reg .pred %lo, %go;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 mov.b32 %m, 0xdead;
 mov.u32 %l, %laneid;
 setp.lt.u32 %lo, %l, 16;
 cvt.u64.u32 %o, %t;
 shl.b64 %o, %o, 2;
 add.u64 %o, %o, %buf;
"""
TAIL = "out:\n st.global.b32 [%o], %m;\n ret;\n}\n"
AM = " activemask.b32 %m;\n"

TESTS = {
  # name -> (threads, body)
  "all": (32, AM),
  "part of a warp": (20, AM),
  "two warps": (64, AM),
  "a warp and a part": (40, AM),
  "exited": (32, " @!%lo exit;\n" + AM),
  "guard": (32, " @%lo activemask.b32 %m;\n"),
  "two ways": (32, " @%lo bra a;\n" + AM + " bra out;\na:\n" + AM),
  "one way, later": (32, " mov.u32 %i, 0;\n @!%lo bra b;\nloop:\n add.u32 %i, %i, 1;\n setp.lt.u32 %go, %i, 100000;\n"
                         " @%go bra loop;\nb:\n" + AM),
}
# Each case of one warp again in a CTA of 48 threads: a full warp and a warp of 16 lanes,
# so that the lanes 16 to 31 of the second warp have no thread.
for _name in ["exited", "guard", "two ways", "one way, later"]:
    TESTS[_name + ", 48 threads"] = (48, TESTS[_name][1])

def run(name):
    threads, body = TESTS[name]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", OPT, "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    try:
        o = subprocess.run([RUN, image, "k", "00", str(4 * threads), "1", "1", "1", str(threads), "1", "1"],
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode: return ("failed" if "cuCtxSynchronize" in o.stderr else "probe: ") + o.stderr.strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    vals = struct.unpack_from(f"<{threads}I", data, 0)
    who = {}
    for t, v in enumerate(vals): who[v] = who.get(v, 0) | (1 << t)
    return sorted((hex(v), hex(ts)) for v, ts in who.items())

# What an RTX 5090 gave.
EXPECTED = {
  'all': [('0xffffffff', '0xffffffff')],
  'part of a warp': [('0xfffff', '0xfffff')],
  'two warps': [('0xffffffff', '0xffffffffffffffff')],
  'a warp and a part': [('0xff', '0xff00000000'), ('0xffffffff', '0xffffffff')],
  'exited': [('0x0', '0xffff0000'), ('0xffff', '0xffff')],
  'guard': [('0xdead', '0xffff0000'), ('0xffff', '0xffff')],
  'two ways': [('0xffff', '0xffff'), ('0xffff0000', '0xffff0000')],
  'one way, later': [('0xffffffff', '0xffffffff')],
  # Recorded on 2026-12-11, same device and toolkit.
  'exited, 48 threads': [('0x0', '0xffff0000'), ('0xffff', '0xffff0000ffff')],
  'guard, 48 threads': [('0xdead', '0xffff0000'), ('0xffff', '0xffff0000ffff')],
  'two ways, 48 threads': [('0xffff', '0xffff0000ffff'), ('0xffff0000', '0xffff0000')],
  'one way, later, 48 threads': [('0xffff', '0xffff00000000'), ('0xffffffff', '0xffffffff')],
}

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name in TESTS:
        got = run(name)
        if "--record" in sys.argv: print(f"  {name!r}: {got!r},")
        elif got == EXPECTED.get(name, "?"): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {got!r}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
