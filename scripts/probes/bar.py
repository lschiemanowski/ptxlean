#!/usr/bin/env python3
"""What does a CTA barrier do on the device?

"Each CTA instance has sixteen barriers numbered 0..15." A thread that executes
`bar.sync a` signals its arrival and waits "for all non-exited threads from its warp",
and "for non-exited threads of all other warps participating in the barrier to arrive";
with a thread count `b`, "the value must be a multiple of the warp size" (PTX ISA
9.7.15.1). This runs kernels on the local GPU, assembled by `ptxas -O0`, and compares what
comes out with what was observed on 2026-12-02 (RTX 5090, CUDA 13.2). What the model
takes from it is in `PTXLean/Instructions/Bar.lean`.

One CTA. The buffer has a word for every thread at `4 t` (`in`), which the thread writes,
and one at `1024 + 4 t` (`out`), which begins as 0xdead. `SPIN` counts down from a large
number, so that a thread that does not wait is seen to be early.

* `exchange`: 64 threads; warp 1 spins first; every thread stores `t + 1`, waits at
  barrier 0, and reads the word of thread `t ^ 32`. Every thread gets the other's number:
  the barrier waited for the slow warp;
* `no barrier`: the same without the barrier: warp 0 reads before warp 1 has stored;
* `two rounds`: the same twice with the same barrier, and a second barrier use after
  the reads of each round;
* `exited before`: warp 1 returns at once; warp 0 waits at a barrier without a count.
  The kernel ends: threads that have exited are not waited for;
* `exits late`: warp 1 spins and returns without coming to the barrier; warp 0 waits
  meanwhile and goes on when warp 1 has exited;
* `count 32`: warp 0 waits at `bar.sync 0, 32`, warp 1 spins and never comes to it: one
  warp is the 32 threads;
* `count 64, one warp`: warp 0 waits at `bar.sync 0, 64`, warp 1 returns: the kernel
  does not end within the time limit;
* `half warps`: lanes 16 to 31 of both warps return at once, lanes 0 to 15 wait at
  `bar.sync 0, 32`;
* `partial warp`: 48 threads, a barrier without a count;
* `two instructions`: as `exchange`, with the two warps at two `bar.sync 0` instructions.
  The warps meet. (The model gives this no meaning: an aligned instruction is one that
  all threads of the CTA execute.)
* `register`: the barrier and the count from registers.

Where the model is stricter than the device: `exited before` and `exits late` are with
`bar.sync`, which is aligned, and the model calls a thread that exited without coming to
an aligned barrier undefined behaviour; it has them as here for `barrier.sync` without
`.aligned` (`Tests/Instructions/Bar.lean`). `half warps` has no meaning in the model in
either form: with a count, a warp of which a thread has exited does not count there.

**`bar.red` and `bar.arrive`** (2026-12-03). `%p` is true for the threads 0 to 4.

* `red popc`, `red popc, complement`, `red and`, `red or`, `red and, complement of none`:
  every thread gets the number of threads whose predicate (or its complement) is true, or
  whether all or any of them have one: 5, 59, 0, 1, 1; `red popc, constant` has the
  constant 1 as the predicate, which is true: 64;
* `red, count 32`: with a thread count of one warp each warp has its own reduction: 5
  for the first and 0 for the second;
* `red, exited`: the second warp exits, and the first reduces among its own threads
  (`barrier.red`, the form that is not aligned);
* `red and sync`, `two reductions`, `red and arrive`: one warp at `barrier.red.popc` and
  the other at `barrier.sync`; `barrier.red.or` beside `barrier.red.and`; `barrier.red`
  beside `barrier.arrive`. The launch fails: the host is told "an illegal instruction was
  encountered". "`barrier{.cta}.red` should not be intermixed with `barrier{.cta}.sync`
  or `barrier{.cta}.arrive` using the same active barrier. Execution in this case is
  unpredictable"; the model has undefined behaviour for all three;
* `arrive`: the second warp stores, arrives with `barrier.arrive 0, 64` and goes on; the
  first waits at `barrier.sync 0, 64` and reads what the second stored;
* `arrive meets its warp`: lane 0 of each warp is late and stores 55; the other lanes
  come to `barrier.arrive 0, 32` first and load its word afterwards: 55, for every
  thread. A thread at `bar.arrive` waits for the threads of its own warp ("causes
  executing thread to wait for all non-exited threads from its warp");
* `arrive twice`: `barrier.arrive 0, 32` twice in a row: the barrier completes with no
  thread waiting at it, and the warp can come to it again;
* `sync, and arrive twice`: the first warp waits at `barrier.sync 0, 32` and the second
  comes to `barrier.arrive 0, 32` twice: with a count of one warp the barrier completes
  for each warp that arrives, and every thread gets to its end; `sync, and a lane
  arrives twice` is the same with 33 threads, the second warp being one thread;
* `arrive and return`: the same with the second warp returning right after its arrival.
  The device completes the barrier. The model has no meaning for a barrier with a thread
  count in a warp of which a thread has exited, so it has one for this kernel only under
  a schedule in which the first warp is released before a thread of the second returns.

* `neighbours`: the kernel of `Kernels/Exchange` (the text is what `Harness/Print.lean`
  prints for `Kernels.Exchange.module`): a row of `n` threads; thread `t` writes `8 t` to
  the first word of its record at `8 t`, waits at barrier 0, and writes the first word of
  the next record to the second word of its own. Run with 3, 64, 100 and 1024 threads,
  twenty times each: every thread has what its neighbour wrote, and the last thread what
  the buffer held behind the records. This is what `Exchange.exchanges` proves of the
  model under every schedule.

  bar.py            compare with the recorded observations; exit status 1 on a difference
  bar.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.0
.target sm_80
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %in, %out, %o, %nb; .reg .u32 %t, %x, %w, %l, %i, %v, %a, %b; .reg .pred %p, %w1, %hi;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 cvt.u64.u32 %o, %t;
 shl.b64 %o, %o, 2;
 add.u64 %in, %buf, %o;
 add.u64 %out, %in, 1024;
 xor.b32 %x, %t, 32;
 cvt.u64.u32 %nb, %x;
 shl.b64 %nb, %nb, 2;
 add.u64 %nb, %buf, %nb;
 shr.u32 %w, %t, 5;
 setp.eq.u32 %w1, %w, 1;
 and.b32 %l, %t, 31;
 setp.ge.u32 %hi, %l, 16;
"""
TAIL = " ret;\n}\n"
def spin(n, label): return f" mov.u32 %i, {n};\n{label}:\n sub.u32 %i, %i, 1;\n setp.ne.u32 %p, %i, 0;\n @%p bra {label};\n"
STORE = " add.u32 %v, %t, 1;\n st.global.u32 [%in], %v;\n"
READ = " ld.global.u32 %v, [%nb];\n st.global.u32 [%out], %v;\n"
MARK = " mov.u32 %v, 7;\n st.global.u32 [%out], %v;\n"
SLOW1 = " @!%w1 bra go;\n" + spin(300000, "s1") + "go:\n"
FIVE = " setp.lt.u32 %p, %t, 5;\n"
OUT = " st.global.u32 [%out], %v;\n"
FLAG = " mov.u32 %v, 0;\n @%hi mov.u32 %v, 1;\n" + OUT

# name -> (threads, body)
TESTS = {
  "exchange": (64, SLOW1 + STORE + " bar.sync 0;\n" + READ),
  "no barrier": (64, SLOW1 + STORE + READ),
  "two rounds": (64, SLOW1 + STORE + " bar.sync 0;\n" + READ + " bar.sync 0;\n" +
                 " add.u32 %v, %t, 101;\n st.global.u32 [%in], %v;\n bar.sync 0;\n" + READ + " bar.sync 0;\n"),
  "exited before": (64, " @!%w1 bra stay;\n ret;\nstay:\n bar.sync 0;\n" + MARK),
  "exits late": (64, " @!%w1 bra stay;\n" + spin(300000, "s2") + " ret;\nstay:\n bar.sync 0;\n" + MARK),
  "count 32": (64, " @!%w1 bra stay;\n" + spin(300000, "s3") + MARK + " ret;\nstay:\n bar.sync 0, 32;\n" + MARK),
  "count 64, one warp": (64, " @!%w1 bra stay;\n ret;\nstay:\n bar.sync 0, 64;\n" + MARK),
  "half warps": (64, " @!%hi bra stay;\n ret;\nstay:\n bar.sync 0, 32;\n" + MARK),
  "partial warp": (48, STORE + " bar.sync 5;\n" + MARK),
  "two instructions": (64, SLOW1 + STORE + " @%w1 bra other;\n bar.sync 0;\n bra done;\nother:\n bar.sync 0;\ndone:\n" + READ),
  "register": (64, SLOW1 + STORE + " mov.u32 %a, 3;\n mov.u32 %b, 64;\n bar.sync %a, %b;\n" + READ),
  # `bar.red`: %p is true for the threads 0 to 4
  "red popc": (64, FIVE + " bar.red.popc.u32 %v, 0, %p;\n" + OUT),
  "red popc, complement": (64, FIVE + " bar.red.popc.u32 %v, 0, !%p;\n" + OUT),
  "red popc, constant": (64, " bar.red.popc.u32 %v, 0, 1;\n" + OUT),
  "red and": (64, FIVE + " bar.red.and.pred %hi, 0, %p;\n" + FLAG),
  "red or": (64, FIVE + " bar.red.or.pred %hi, 0, %p;\n" + FLAG),
  "red and, complement of none": (64, " setp.gt.u32 %p, %t, 99;\n bar.red.and.pred %hi, 0, !%p;\n" + FLAG),
  "red, count 32": (64, FIVE + " bar.red.popc.u32 %v, 0, 32, %p;\n" + OUT),
  "red, exited": (64, FIVE + " @%w1 exit;\n barrier.red.popc.u32 %v, 0, %p;\n" + OUT),
  "red and sync": (64, FIVE + " @%w1 bra other;\n barrier.red.popc.u32 %v, 0, %p;\n bra done;\nother:\n barrier.sync 0;\ndone:\n" + OUT),
  "two reductions": (64, FIVE + " @%w1 bra other;\n barrier.red.or.pred %hi, 0, %p;\n bra done;\nother:\n barrier.red.and.pred %hi, 0, %p;\ndone:\n" + FLAG),
  "red and arrive": (64, FIVE + " @%w1 bra other;\n barrier.red.popc.u32 %v, 0, 64, %p;\n bra done;\nother:\n barrier.arrive 0, 64;\ndone:\n" + OUT),
  # `bar.arrive`: the second warp stores, arrives and goes on; the first waits and reads
  "arrive": (64, " @!%w1 bra wait;\n" + spin(300000, "s4") + STORE + " barrier.arrive 0, 64;\n" + spin(300000, "s5") +
             " ret;\nwait:\n barrier.sync 0, 64;\n" + READ),
  # lane 0 of each warp is late and stores 55; the others read its word after `barrier.arrive`
  "arrive meets its warp": (64, " setp.eq.u32 %p, %l, 0;\n @!%p bra met;\n" + spin(300000, "s7") +
             " mov.u32 %v, 55;\n st.global.u32 [%in], %v;\nmet:\n barrier.arrive 0, 32;\n" +
             " cvt.u64.u32 %nb, %l;\n shl.b64 %nb, %nb, 2;\n sub.u64 %nb, %in, %nb;\n" + READ),
  # a barrier at which no thread waits completes: a warp comes to it twice
  "arrive twice": (64, " barrier.arrive 0, 32;\n barrier.arrive 0, 32;\n" + MARK),
  # the first warp waits with a count of one warp, the second arrives twice
  "sync, and arrive twice": (64, " @!%w1 bra wait;\n barrier.arrive 0, 32;\n barrier.arrive 0, 32;\n" + MARK +
             " ret;\nwait:\n barrier.sync 0, 32;\n" + MARK),
  "sync, and a lane arrives twice": (33, " @!%w1 bra wait;\n barrier.arrive 0, 32;\n barrier.arrive 0, 32;\n" + MARK +
             " ret;\nwait:\n barrier.sync 0, 32;\n" + MARK),
  "arrive and return": (64, " @!%w1 bra wait;\n" + spin(300000, "s6") + STORE + " barrier.arrive 0, 64;\n ret;\nwait:\n" +
             " barrier.sync 0, 64;\n" + READ),
}

def run(name):
    """The `out` words of the threads, or None if the kernel does not end in time."""
    threads, body = TESTS[name]
    src, image = os.path.join(TMP, "b.ptx"), os.path.join(TMP, "b.o")
    open(src, "w").write(HEAD + body + TAIL)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    init = b"\0" * 1024 + struct.pack("<I", 0xdead) * 256
    try:
        r = subprocess.run([RUN, image, "k", init.hex(), str(2048), "1", "1", "1", str(threads), "1", "1"],
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return None
    if r.returncode:
        # a launch the device reports as failed; anything else is a failure of the probe
        if "cuCtxSynchronize" in r.stderr and "illegal instruction" in r.stderr: return "failed"
        raise RuntimeError(r.stderr.strip()[:300])
    out = r.stdout
    data = bytes(int(x, 16) for x in out.split())
    return [struct.unpack_from("<I", data, 1024 + 4 * t)[0] for t in range(threads)]

def summary(got):
    """The words, shortened to runs: (first thread, last thread, word of the first, step),
    the words of a run going up by the step, 0 or 1, from thread to thread."""
    if got is None or got == "failed": return got
    out, t = [], 0
    while t < len(got):
        best = (t, 0)
        for step in (0, 1):
            u = t
            while u + 1 < len(got) and got[u + 1] == got[t] + step * (u + 1 - t): u += 1
            if u > best[0]: best = (u, step)
        out.append((t, best[0], got[t], best[1])); t = best[0] + 1
    return out

# What an RTX 5090 gave.
EXPECTED = {
  'exchange': [(0, 31, 33, 1), (32, 63, 1, 1)],
  'no barrier': [(0, 31, 0, 0), (32, 63, 1, 1)],
  'two rounds': [(0, 31, 133, 1), (32, 63, 101, 1)],
  'exited before': [(0, 31, 7, 0), (32, 63, 57005, 0)],
  'exits late': [(0, 31, 7, 0), (32, 63, 57005, 0)],
  'count 32': [(0, 63, 7, 0)],
  'count 64, one warp': None,
  'half warps': [(0, 15, 7, 0), (16, 31, 57005, 0), (32, 47, 7, 0), (48, 63, 57005, 0)],
  'partial warp': [(0, 47, 7, 0)],
  'two instructions': [(0, 31, 33, 1), (32, 63, 1, 1)],
  'register': [(0, 31, 33, 1), (32, 63, 1, 1)],
  'red popc': [(0, 63, 5, 0)],
  'red popc, complement': [(0, 63, 59, 0)],
  'red popc, constant': [(0, 63, 64, 0)],
  'red and': [(0, 63, 0, 0)],
  'red or': [(0, 63, 1, 0)],
  'red and, complement of none': [(0, 63, 1, 0)],
  'red, count 32': [(0, 31, 5, 0), (32, 63, 0, 0)],
  'red, exited': [(0, 31, 5, 0), (32, 63, 57005, 0)],
  'red and sync': 'failed',
  'two reductions': 'failed',
  'red and arrive': 'failed',
  'arrive': [(0, 31, 33, 1), (32, 63, 57005, 0)],
  'arrive meets its warp': [(0, 63, 55, 0)],
  'arrive twice': [(0, 63, 7, 0)],
  'sync, and arrive twice': [(0, 63, 7, 0)],
  'sync, and a lane arrives twice': [(0, 32, 7, 0)],
  'arrive and return': [(0, 31, 33, 1), (32, 63, 57005, 0)],
}

NEIGHBOURS = """.version 7.0
.target sm_80
.address_size 64
.visible .entry exchange (.param .u64 buf)
{
  .reg .u64 %p;
  .reg .u64 %a;
  .reg .u64 %q;
  .reg .u32 %v;
  ld.param.u64 %p, [buf];
  cvt.u64.u32 %a, %tid.x;
  add.u64 %a, %a, %a;
  add.u64 %a, %a, %a;
  add.u64 %a, %a, %a;
  add.u64 %q, %p, %a;
  st.global.u32 [%q], %a;
  bar.sync 0;
  ld.global.u32 %v, [%q+8];
  st.global.u32 [%q+4], %v;
  ret;
}
"""

def neighbours(n, times=20):
    """Whether every launch of `n` threads left the buffer as the theorem says."""
    src, image = os.path.join(TMP, "n.ptx"), os.path.join(TMP, "n.o")
    open(src, "w").write(NEIGHBOURS)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    init = struct.pack("<I", 0xaaaaaaaa) * (2 * n) + struct.pack("<II", 0xbbbbbbbb, 0xcccccccc)
    want = []
    for t in range(n):
        want += [8 * t, 8 * (t + 1) if t + 1 < n else 0xbbbbbbbb]
    want += [0xbbbbbbbb, 0xcccccccc]
    for _ in range(times):
        out = subprocess.run([RUN, image, "exchange", init.hex(), str(len(init)), "1", "1", "1", str(n), "1", "1"],
                             capture_output=True, text=True, timeout=20, check=True).stdout
        data = bytes(int(x, 16) for x in out.split())
        if list(struct.unpack_from(f"<{2 * n + 2}I", data, 0)) != want: return False
    return True

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name in TESTS:
        got = summary(run(name))
        if "--record" in sys.argv: print(f"  {name!r}: {got!r},")
        elif got == EXPECTED.get(name, "?"): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {got!r}"); fail = 1
    for n in (3, 64, 100, 1024):
        if neighbours(n): print(f"ok    neighbours, {n} threads")
        else: print(f"FAIL  neighbours, {n} threads"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
