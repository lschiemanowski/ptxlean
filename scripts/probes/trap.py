#!/usr/bin/env python3
"""What do `trap` and `exit` do on the device?

`trap`: "Abort execution and generate an interrupt to the host CPU" (PTX ISA 9.7.21.4).
`exit`: "Ends execution of a thread. Barriers exclusively waiting on arrivals from exited
threads are always released" (9.7.14.7). This runs kernels on the local GPU, assembled by
`ptxas -O0`, and compares what comes out with what was observed on 2026-12-03 (RTX 5090,
CUDA 13.2). The same kernels are computed by the model in `Tests/Instructions/Trap.lean`
and `Tests/Instructions/Exit.lean`, under the same names, with two threads where a kernel
here has 32.

A kernel stores words of 32 bits to the buffer of the launch, which starts as zeros. The
outcome is the two first words, or `failed` with the error the host is given where it is
told that the launch failed (`cuCtxSynchronize` returns an error); what the launch stored
before cannot be read then.

Each launch is a process of its own (`ptxrun`) with a context of its own. A launch that
fails leaves its context unusable, and the process ends with it, which frees it. After
each launch that fails, the probe launches a kernel that stores 7 and checks that it is
there (`..., then a launch`): the GPU is usable for the next run.

* `trap`: one thread executes it: failed;
* `trap, for one thread`: thread 1 of 32 executes it (the others would store 7, which
  the probe cannot read when the launch fails): failed;
* `trap, for no thread`: the guard fails for the one thread, and it stores 7;
* `trap, for no thread of 32`: the guard fails for every thread of 32, and they store 7;
* `trap after a store`: the thread stores 7 and executes `trap`: failed;
* `exit`: every thread but thread 0 exits; thread 0 stores 7 and 9;
* `exit and a barrier`: every thread but thread 0 exits, and thread 0 comes to
  `barrier.sync 0`, which waits for all threads of the CTA: it completes, and the thread
  stores 7.

  trap.py            compare with the recorded observations; exit status 1 on a difference
  trap.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.0
.target sm_75
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf; .reg .u32 %t, %v; .reg .pred %p, %q, %n;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 setp.eq.u32 %p, %t, 1;
 setp.ne.u32 %q, %t, 0;
"""
TAIL = " ret;\n}\n"
def put(k, v, guard=""): return f" mov.u32 %v, {v};\n {guard}st.global.u32 [%buf+{4*k}], %v;\n"

# A kernel that stores, launched after each launch that fails.
AFTER = {"a launch": (1, put(0, 7))}

TESTS = {
  # name -> (threads, body)
  "trap": (1, " trap;\n"),
  "trap, for one thread": (32, " @%p trap;\n" + put(0, 7)),
  "trap, for no thread": (1, " @%p trap;\n" + put(0, 7)),
  "trap, for no thread of 32": (32, " setp.gt.u32 %n, %t, 31;\n @%n trap;\n" + put(0, 7)),
  "trap after a store": (1, put(0, 7) + " trap;\n"),
  "exit": (32, " @%q exit;\n" + put(0, 7) + put(1, 9)),
  "exit and a barrier": (32, " @%q exit;\n barrier.sync 0;\n" + put(0, 7)),
}

def run(name):
    threads, body = {**TESTS, **AFTER}[name]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    try:
        o = subprocess.run([RUN, image, "k", "00" * 8, "8", "1", "1", "1", str(threads), "1", "1"],
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        # only a failure of the launch itself counts as one; a context that cannot be
        # created (no memory on the device) is a failure of the probe
        if "cuCtxSynchronize" in o.stderr and o.stderr.startswith("error "):
            return "failed: " + o.stderr.split(" at ")[0][len("error "):]
        return "probe: " + o.stderr.strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from("<2I", data, 0))

# What an RTX 5090 gave.
EXPECTED = {
  'trap': 'failed: 719 (unspecified launch failure)',
  'trap, for one thread': 'failed: 719 (unspecified launch failure)',
  'trap, for no thread': [7, 0],
  'trap, for no thread of 32': [7, 0],
  'trap after a store': 'failed: 719 (unspecified launch failure)',
  'exit': [7, 9],
  'exit and a barrier': [7, 0],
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
        if isinstance(got, str) and got.startswith("failed"):
            # The next launch, in a process and a context of its own, runs as any other.
            after = run("a launch")
            if "--record" in sys.argv: print(f"  # {name}, then a launch: {after!r}")
            elif after == [7, 0]: print(f"ok    {name}, then a launch")
            else: print(f"FAIL  {name}, then a launch: got {after!r}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
