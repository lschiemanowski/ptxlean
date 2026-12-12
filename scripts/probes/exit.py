#!/usr/bin/env python3
"""What does `exit` do on the device?

`exit`: "Ends execution of a thread. Barriers exclusively waiting on arrivals from exited
threads are always released" (PTX ISA 9.7.14.7). This runs kernels on the local GPU,
assembled by `ptxas -O0` and again by `ptxas -O3`, and compares what comes out with what
was observed and recorded on 2026-12-12 (RTX 5090, CUDA 13.2). The same kernels are in
`Tests/Instructions/Exit.lean` under the same names, with two threads where a kernel here
has 32 or 64; the model computes the same outcome for each but `exit and bar.sync`, for
which it has undefined behaviour.

The buffer of a launch has 128 words of 32 bits and starts as zeros. Thread `t` stores
its word "after" (after the `exit` in the text of the kernel) at word `t`, and its word
"before" at word `64 + t`. The outcome of a launch is what the host is told and what is
in the buffer: `ok` when every call of the host, `cuCtxSynchronize` after the launch
among them, returned success, and then the threads whose words are there, as lists of
the thread numbers whose word "after" is 1 and whose word "before" is 1 (every other word
is 0); or `failed` with the error the host is given.

Each launch is a process of its own (`ptxrun`) with a context of its own.

* `exit`: one thread exits before its store: `ok`, nothing stored;
* `exit between two stores`: one thread stores before, exits, and would store after:
  the store before is there, the one after is not;
* `exit, for one thread of 32`: thread 1 exits, every thread stores after: all but 1;
* `exit, for every thread of 32`: every thread exits before its store: nothing stored;
* `exit, for some threads`: every thread stores before; threads 0 to 7 exit; every thread
  stores after: all 32 before, 8 to 31 after;
* `exit, for no thread`: the guard holds for no thread of 32: all after;
* `exit in a called function`: thread 1 calls a function that executes `exit`; every
  thread stores after: all but 1, so the call does not return;
* `ret in a called function`: the same with `ret` in place of `exit`: all 32, the call
  returns;
* `exit and barrier.sync`: every thread but thread 0 exits; the threads that are left
  come to `barrier.sync 0` and store after it;
* `exit and bar.sync`: 64 threads (two warps); thread 1 and the whole second warp exit;
  the threads that are left come to `bar.sync 0` and store after it. The model of `bar`
  (9.7.15.1, `part`) makes an aligned barrier that a thread exited without coming to
  undefined behaviour, so this kernel shows what the device does there, not something
  the model gives.

  exit.py            compare with the recorded observations; exit status 1 on a difference
  exit.py --record   print the observations in the form of the table below
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
WORDS = 128

HEAD = """.version 7.0
.target sm_75
.address_size 64
.func quit () { exit; ret; }
.func back () { ret; }
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %a; .reg .u32 %t, %v; .reg .pred %p, %q, %n;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 setp.eq.u32 %p, %t, 1;
 setp.ne.u32 %q, %t, 0;
 mov.u32 %v, 1;
"""
TAIL = " ret;\n}\n"
# Thread t stores 1 at word t (after) or at word 64 + t (before).
AFTER = " mul.wide.u32 %a, %t, 4;\n add.u64 %a, %buf, %a;\n st.global.u32 [%a], %v;\n"
BEFORE = " mul.wide.u32 %a, %t, 4;\n add.u64 %a, %buf, %a;\n st.global.u32 [%a+256], %v;\n"

TESTS = {
  # name -> (threads, body)
  "exit": (1, " exit;\n" + AFTER),
  "exit between two stores": (1, BEFORE + " exit;\n" + AFTER),
  "exit, for one thread of 32": (32, " @%p exit;\n" + AFTER),
  "exit, for every thread of 32": (32, " exit;\n" + AFTER),
  "exit, for some threads": (32, BEFORE + " setp.lt.u32 %n, %t, 8;\n @%n exit;\n" + AFTER),
  "exit, for no thread": (32, " setp.gt.u32 %n, %t, 31;\n @%n exit;\n" + AFTER),
  "exit in a called function": (32, " @%p call quit;\n" + AFTER),
  "ret in a called function": (32, " @%p call back;\n" + AFTER),
  "exit and barrier.sync": (32, " @%q exit;\n barrier.sync 0;\n" + AFTER),
  "exit and bar.sync": (64, " setp.gt.u32 %n, %t, 31;\n @%n exit;\n @%p exit;\n bar.sync 0;\n" + AFTER),
}
OPTS = ["-O0", "-O3"]

def run(name, opt):
    threads, body = TESTS[name]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    try:
        o = subprocess.run([RUN, image, "k", "00" * 8, str(4 * WORDS), "1", "1", "1", str(threads), "1", "1"],
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        if "cuCtxSynchronize" in o.stderr and o.stderr.startswith("error "):
            return "failed: " + o.stderr.split(" at ")[0][len("error "):]
        return "probe: " + o.stderr.strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    words = [int.from_bytes(data[4 * i:4 * i + 4], "little") for i in range(WORDS)]
    if any(w not in (0, 1) for w in words): return "words: " + repr(words)
    after = [i for i in range(64) if words[i]]
    before = [i for i in range(64) if words[64 + i]]
    return ("ok", spans(after), spans(before))

def spans(ts):
    """A list of thread numbers, written as ranges: [0, 2, 3, 4] as '0, 2-4'."""
    out, i = [], 0
    while i < len(ts):
        j = i
        while j + 1 < len(ts) and ts[j + 1] == ts[j] + 1: j += 1
        out.append(str(ts[i]) if i == j else f"{ts[i]}-{ts[j]}")
        i = j + 1
    return ", ".join(out)

# What an RTX 5090 gave: (what the host is told, threads with the word after, threads
# with the word before). The same at -O0 and at -O3.
EXPECTED = {
  'exit': ('ok', '', ''),
  'exit between two stores': ('ok', '', '0'),
  'exit, for one thread of 32': ('ok', '0, 2-31', ''),
  'exit, for every thread of 32': ('ok', '', ''),
  'exit, for some threads': ('ok', '8-31', '0-31'),
  'exit, for no thread': ('ok', '0-31', ''),
  'exit in a called function': ('ok', '0, 2-31', ''),
  'ret in a called function': ('ok', '0-31', ''),
  'exit and barrier.sync': ('ok', '0', ''),
  'exit and bar.sync': ('ok', '0, 2-31', ''),
}

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for opt in OPTS:
        for name in TESTS:
            got = run(name, opt)
            if "--record" in sys.argv: print(f"  {name!r} ({opt}): {got!r},")
            elif got == EXPECTED.get(name, "?"): print(f"ok    {name} ({opt})")
            else: print(f"FAIL  {name} ({opt}): got {got!r}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
