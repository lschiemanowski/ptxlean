#!/usr/bin/env python3
"""`ld.shared::cluster` from an address formed from the name of a variable, on the device
(PTX ISA 9.7.10.8; `docs/deviations.md`, D29).

"[var+immOff]: a sum of address of addressable variable var containing a byte address plus
a constant integer byte offset" (6.4.1), and "an address in shared memory can be read and
written by any thread in a CTA cluster" (5.1.7): by the text, `[s+16777216]` in the CTA of
rank 0 is the address of `s` in the CTA of rank 1 (the slices of the shared window are 16 MB
apart on this device, `scripts/probes/cluster-shared.ptx`), and `ld.shared::cluster` reads
it there. The launch has two CTAs of one thread, which are one cluster of two. The module
has one `.shared` variable `s` of 64 bits; each CTA stores its rank plus 100 to its own `s`,
and the CTAs meet (`barrier.cluster.arrive; barrier.cluster.wait;`) before and after the
load. Each kernel is assembled by `ptxas -O0` and run on the local GPU.

**Checked, as recorded on 2026-12-09 (RTX 5090, CUDA 13.2)**:

* `named, the other`: `ld.shared::cluster.u64 %y, [s+16777216]` in rank 0 and
  `[s+-16777216]` in rank 1: the launch fails; `cuCtxSynchronize` returns error 715,
  `CUDA_ERROR_ILLEGAL_INSTRUCTION`, "an illegal instruction was encountered" (`RECORDED`). The model refuses exactly this (`Ld.execCluster`): D29;
* `named in rank 0 only`, `named in rank 1 only`: each of the two in a launch of its own,
  the other rank loading through the register: each fails in the same way;
* `register, the other`: the same addresses in a register, `ld.shared::cluster.u64 %y,
  [%so]`: each CTA reads the other's `s`, as the text says (the control);
* `named, its own`: `ld.shared::cluster.u64 %y, [s+0]` and `[s+8]` after a store of the
  CTA to `s+8` (an array of two words): each reads its own; defined in the model.

**Observed**, for the unit of `st`: `named store, the other`: `st.shared::cluster.u64
[s+16777216], %x` in rank 0 and `[s+-16777216]` in rank 1 (on 2026-12-09 the launch failed
in the same way, error 715).

  ld-cluster-named.py            compare with the record; exit status 1 on a difference
  ld-cluster-named.py --record   print what each kernel gives
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

# The error the driver reports when the launch fails, as recorded.
RECORDED = "error 715 (an illegal instruction was encountered)"   # CUDA_ERROR_ILLEGAL_INSTRUCTION

HEAD = """.version 9.2
.target sm_120
.address_size 64
.shared .align 16 .u64 s[2];
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %so, %x, %y, %z; .reg .u32 %r; .reg .pred %p;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %r, %cluster_ctarank;
 setp.eq.u32 %p, %r, 0;
 mov.u64 %so, 1024;
 @%p mov.u64 %so, 16778240;
 cvt.u64.u32 %x, %r;
 add.u64 %x, %x, 100;
 st.shared.u64 [s], %x;
 add.u64 %z, %x, 50;
 st.shared.u64 [s+8], %z;
 mov.u64 %y, 7;
 barrier.cluster.arrive;
 barrier.cluster.wait;
"""
# Each CTA reports `%y` (and `%z` where a kernel sets it again): rank 0 to the first two
# words of the buffer, rank 1 to the next two.
TAIL = """ barrier.cluster.arrive;
 barrier.cluster.wait;
 @%p st.global.u64 [%buf], %y;
 @%p st.global.u64 [%buf+8], %z;
 @!%p st.global.u64 [%buf+16], %y;
 @!%p st.global.u64 [%buf+24], %z;
 ret;
}
"""

TESTS = {
    "named, the other": " @%p ld.shared::cluster.u64 %y, [s+16777216];\n"
                        " @!%p ld.shared::cluster.u64 %y, [s+-16777216];\n",
    "register, the other": " ld.shared::cluster.u64 %y, [%so];\n",
    # Each rank alone with the name, the other with the register.
    "named in rank 0 only": " @%p ld.shared::cluster.u64 %y, [s+16777216];\n"
                            " @!%p ld.shared::cluster.u64 %y, [%so];\n",
    "named in rank 1 only": " @%p ld.shared::cluster.u64 %y, [%so];\n"
                            " @!%p ld.shared::cluster.u64 %y, [s+-16777216];\n",
    "named, its own": " ld.shared::cluster.u64 %y, [s+0];\n ld.shared::cluster.u64 %z, [s+8];\n",
    "named store, the other": " @%p st.shared::cluster.u64 [s+16777216], %x;\n"
                              " @!%p st.shared::cluster.u64 [s+-16777216], %x;\n",
}


def run(name):
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + TESTS[name] + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode: return ("ptxas", r.stderr.strip()[:300])
    try:
        o = subprocess.run([RUN, image, "k", "00" * 32, "32", "2", "1", "1", "1", "1", "1", "2", "1", "1"],
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return ("no end", "")
    if o.returncode: return ("failed", (o.stdout + o.stderr).strip())
    data = bytes(int(x, 16) for x in o.stdout.split())
    return ("ok", list(struct.unpack_from("<4Q", data, 0)))


def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    got = {name: run(name) for name in TESTS}
    if "--record" in sys.argv:
        for name, g in got.items(): print(f"{name}: {g}")
    checks = [
        ("named, the other: the launch fails at cuCtxSynchronize with " + RECORDED,
         got["named, the other"][0] == "failed" and "cuCtxSynchronize" in got["named, the other"][1]
         and RECORDED in got["named, the other"][1]),
        ("named in rank 0 only: [s+16777216] in rank 0, a register in rank 1: the launch fails with " + RECORDED,
         got["named in rank 0 only"][0] == "failed" and RECORDED in got["named in rank 0 only"][1]),
        ("named in rank 1 only: [s+-16777216] in rank 1, a register in rank 0: the launch fails with " + RECORDED,
         got["named in rank 1 only"][0] == "failed" and RECORDED in got["named in rank 1 only"][1]),
        ("register, the other: each CTA reads the other's s (101 in rank 0, 100 in rank 1)",
         got["register, the other"] == ("ok", [101, 150, 100, 151])),
        ("named, its own: [s+0] and [s+8] read the CTA's own words",
         got["named, its own"] == ("ok", [100, 150, 101, 151])),
    ]
    fail = 0
    for what, ok in checks:
        print(("ok    " if ok else "FAIL  ") + what)
        fail |= not ok
    g = got["named store, the other"]
    print(f"ok    observed: named store, the other: {g[0]}"
          f"{': ' + g[1].splitlines()[-1] if g[0] == 'failed' and g[1] else ''} (an observation, not a check)")
    return fail


if __name__ == "__main__":
    sys.exit(main())
