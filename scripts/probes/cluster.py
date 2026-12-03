#!/usr/bin/env python3
"""What do the CTAs of a cluster do with each other's shared memory, and with the barrier
of the cluster, on the device?

"An address in shared memory can be read and written by any thread in a CTA cluster"
(PTX ISA 5.1.7); `barrier.cluster.arrive` and `barrier.cluster.wait` (9.7.15.3). This
runs kernels on the local GPU, assembled by `ptxas -O0`, and compares what comes out with
what was observed on 2026-12-03 (RTX 5090, CUDA 13.2). The same kernels are computed by
the model in `Tests/Instructions/Cluster.lean`, under the same names.

The launch has two CTAs, which are one cluster unless the test says otherwise. The module
has one `.shared` variable `s` of 64 bits. On this device it is at the address 0x400 of
the shared memory of its CTA, and the shared memory of the CTA of rank 1 is 16 MB
(0x1000000) after that of rank 0 in the shared window
(`scripts/probes/cluster-shared.ptx`). So `%so` below is the address of `s` in the other
CTA. A kernel begins with

    mov.u32 %r, %cluster_ctarank       setp.eq.u32 %p, %r, 0       // the CTA of rank 0
    mov.u32 %t, %tid.x
    setp.eq.and.u32 %a, %t, T, %p      setp.eq.and.u32 %b, %t, T, !%p
    setp.eq.u32 %z, %t, 0              setp.ne.u32 %nz, %t, 0
    mov.u64 %so, 1024   @%p mov.u64 %so, 16778240
    mov.u64 %x, 101     @%p mov.u64 %x, 100
    mov.u64 %y, 7

and with `MEET` for `barrier.cluster.arrive; barrier.cluster.wait;`:

* `read the other`: every CTA stores `%x` to its `s`; `MEET`; it loads `s` of the other
  CTA with `ld.shared::cluster` from the address in `%so`, and reports that; `MEET`, so
  that neither CTA exits while the other reads: each reads what the other stored;
* `write the other`: as before, but every CTA stores its `%x` to `s` of the other with
  `st.shared::cluster`, and after one more `MEET` reports its own `s`;
* `its own, through the cluster`: `st.shared::cluster` and `ld.shared::cluster` of `[s]`
  are to the CTA's own variable;
* `the other, with .shared`: the load is `ld.shared`: the launch fails ("an illegal
  instruction was encountered");
* `the other, with a generic address`: the address is converted with `cvta.shared` and
  the load is `ld.u64`, without a state space: as `read the other`;
* `the other, from the name of its own`: the load is `ld.shared::cluster` from
  `[s+16777216]` in the CTA of rank 0 and from `[s+-16777216]` in the other, which are
  the same addresses as in `%so`: the launch fails. An address formed from the name of a
  variable is in the shared memory of the CTA itself, with `.shared::cluster` too;
* `relaxed`, `release and acquire`: `read the other` with `.relaxed` on the arrival, and
  with `.release` and `.acquire` written;
* `aligned, two warps`, `two warps`: CTAs of 34 threads, a warp and two threads of a second; thread 0 stores, all meet (with
  the aligned forms, and with the plain ones), and thread 33 reports what it loads;
* `arrive twice`: `arrive; arrive; wait`; `meet twice`: `MEET; MEET`: both end;
* `wait without an arrival`: `wait` alone, and `wait twice`: `arrive; wait; wait`: both
  end. The spec describes a wait after an arrival, and the model gives these no meaning;
* `without a cluster`: the launch names no cluster: `MEET` ends, both CTAs have rank 0;
* `a CTA that exits`: the CTA of rank 1 exits at once; the other meets and ends;
* `a lane that exits`, `a lane that exits, aligned`: CTAs of 32 threads, of which all but
  thread 0 exit at once; thread 0 meets and ends. For the aligned forms the model says
  undefined: a thread of the warp did not execute the instruction.

`T` is the thread that reports. `OUT` stores `%y` to the first word of the buffer
for thread `T` of the CTA of rank 0, and to the second for that of rank 1. The outcome is
the two words, `failed` where the host is told that the launch failed, or `no end` where
the launch does not end in 20 seconds.

  cluster.py            compare with the recorded observations; exit status 1 on a difference
  cluster.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

def head(t): return f""".version 9.2
.target sm_120
.address_size 64
.shared .align 8 .u64 s;
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %so, %x, %y; .reg .u32 %r, %t; .reg .pred %p, %a, %b, %z, %nz;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %r, %cluster_ctarank;
 setp.eq.u32 %p, %r, 0;
 mov.u32 %t, %tid.x;
 setp.eq.and.u32 %a, %t, {t}, %p;
 setp.eq.and.u32 %b, %t, {t}, !%p;
 setp.eq.u32 %z, %t, 0;
 setp.ne.u32 %nz, %t, 0;
 mov.u64 %so, 1024;
 @%p mov.u64 %so, 16778240;
 mov.u64 %x, 101;
 @%p mov.u64 %x, 100;
 mov.u64 %y, 7;
"""
TAIL = " ret;\n}\n"
OUT = " @%a st.global.u64 [%buf], %y;\n @%b st.global.u64 [%buf+8], %y;\n"
A, W = " barrier.cluster.arrive;\n", " barrier.cluster.wait;\n"
AA, WA = " barrier.cluster.arrive.aligned;\n", " barrier.cluster.wait.aligned;\n"
MEET = A + W
PUT = " st.shared.u64 [s], %x;\n"
def LDO(space="shared::cluster"): return f" ld.{space}.u64 %y, [%so];\n"
STO = " st.shared::cluster.u64 [%so], %x;\n"
# the same place, as an offset from the name of the variable
NAMED = " @%p ld.shared::cluster.u64 %y, [s+16777216];\n @!%p ld.shared::cluster.u64 %y, [s+-16777216];\n"

TESTS = {
  # name -> (threads of a CTA, the thread that reports, cluster, body)
  "read the other": (1, 0, True, PUT + MEET + LDO() + OUT + MEET),
  "write the other": (1, 0, True, PUT + MEET + STO + MEET +
                      " ld.shared.u64 %y, [s];\n" + OUT),
  "its own, through the cluster": (1, 0, True, " st.shared::cluster.u64 [s], %x;\n ld.shared::cluster.u64 %y, [s];\n" + OUT),
  "the other, with .shared": (1, 0, True, PUT + MEET + LDO("shared") + OUT + MEET),
  "the other, with a generic address": (1, 0, True, PUT + MEET +
      " cvta.shared.u64 %so, %so;\n" + " ld.u64 %y, [%so];\n" + OUT + MEET),
  "the other, from the name of its own": (1, 0, True, PUT + MEET + NAMED + OUT + MEET),
  "relaxed": (1, 0, True, PUT + " barrier.cluster.arrive.relaxed;\n" + W +
              LDO() + OUT + MEET),
  "release and acquire": (1, 0, True, PUT + " barrier.cluster.arrive.release;\n barrier.cluster.wait.acquire;\n" +
              LDO() + OUT + MEET),
  "aligned, two warps": (34, 33, True, " @%z st.shared.u64 [s], %x;\n" + AA + WA +
              LDO() + OUT + AA + WA),
  "two warps": (34, 33, True, " @%z st.shared.u64 [s], %x;\n" + MEET +
              LDO() + OUT + MEET),
  "arrive twice": (1, 0, True, A + A + W + OUT),
  "meet twice": (1, 0, True, MEET + MEET + OUT),
  "wait without an arrival": (1, 0, True, W + OUT),
  "wait twice": (1, 0, True, A + W + W + OUT),
  "without a cluster": (1, 0, False, PUT + MEET + " ld.shared::cluster.u64 %y, [s];\n" + OUT),
  "a CTA that exits": (1, 0, True, " @!%p exit;\n" + MEET + OUT),
  "a lane that exits": (32, 0, True, " @%nz exit;\n" + MEET + OUT),
  "a lane that exits, aligned": (32, 0, True, " @%nz exit;\n" + AA + WA + OUT),
}

def run(name):
    threads, t, cluster, body = TESTS[name]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(head(t) + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    dims = ["2", "1", "1", str(threads), "1", "1"] + (["2", "1", "1"] if cluster else [])
    try:
        o = subprocess.run([RUN, image, "k", "00" * 16, "16"] + dims, capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        # only a failure of the launch itself counts as one; a context that cannot be
        # created (no memory on the device) is a failure of the probe
        return "failed" if "cuCtxSynchronize" in o.stderr else "probe: " + (o.stdout + o.stderr).strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from("<2Q", data, 0))

# What an RTX 5090 gave.
EXPECTED = {
  'read the other': [101, 100],
  'write the other': [101, 100],
  'its own, through the cluster': [100, 101],
  'the other, with .shared': 'failed',
  'the other, with a generic address': [101, 100],
  'the other, from the name of its own': 'failed',
  'relaxed': [101, 100],
  'release and acquire': [101, 100],
  'aligned, two warps': [101, 100],
  'two warps': [101, 100],
  'arrive twice': [7, 7],
  'meet twice': [7, 7],
  'wait without an arrival': [7, 7],
  'wait twice': [7, 7],
  'without a cluster': [100, 0],
  'a CTA that exits': [7, 0],
  'a lane that exits': [7, 7],
  'a lane that exits, aligned': [7, 7],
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
