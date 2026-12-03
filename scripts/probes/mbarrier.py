#!/usr/bin/env python3
"""What does an `mbarrier` do on the device?

"`mbarrier` is a barrier created in shared memory", "an opaque object in memory", whose
operations count arrivals and transactions and move it from phase to phase (PTX ISA
9.7.15.16). This runs kernels on the local GPU, assembled by `ptxas -O0`, and compares
what comes out with what was observed on 2026-12-02 (RTX 5090, CUDA 13.2). What the model
takes from it is in `PTXLean/Core/Memory/Mbarrier.lean` and
`PTXLean/Instructions/Mbarrier.lean`; the same kernels are computed by the model in
`Tests/Instructions/Mbarrier.lean`, under the same names.

The module has the `.shared` variables `mb` and `mb2` (`.b64`), `cell` (`.u32`) and `buf`
(64 bytes); the second half of the buffer of the launch holds eight words, 0x11...11 to
0x88...88. A
kernel stores words of 64 bits to the buffer: a state an arrival returned, a pending
count, or 1 or 0 for the answer of a wait. One thread, but for `handoff` and `read and
refill`.

* `self`: an object for one arrival; the thread arrives and asks with the state it got,
  with parity 0 and with parity 1: yes, yes, no. The phase is complete, and the object is
  in phase 1;
* `two arrivals`: an object for two: no after the first arrival, yes after the second,
  with either state;
* `states`: an object for three; the states of two arrivals with `.noComplete` and of a
  third, their pending counts (3 and 2), and the same in the next phase;
* `count`: arrivals with the counts 3 and 2 (the second from a register, into `_`) at an
  object for five;
* `drop`: `mbarrier.arrive_drop` at an object for two: the next phase is complete after
  one arrival;
* `transactions`: 16 are expected; the phase is complete when 12 and then 4 have
  completed, and not before;
* `completion first`: 8 complete before they are expected: the count of transactions
  goes below 0, and the expectation completes the phase;
* `arrive and expect`: `mbarrier.arrive.expect_tx`, and `mbarrier.try_wait`;
* `three phases`: an object for one arrival, three times round: the states of the three
  arrivals, and a wait with the third and with the first. The first and the third state
  are the same bits, and the device answers yes for both; the model gives a wait with a
  state of an older phase no meaning, and takes these bits for the third state;
* `again`: the object is invalidated and initialized again at the same address, for two
  arrivals: it is in phase 0 again;
* `bulk`: `cp.async.bulk` of 32 bytes from global memory to `buf`, tracked by `mb`; the
  thread arrives with 32 bytes expected and asks with `mbarrier.try_wait` until the
  answer is yes; then it loads the first and the last word copied. How often it asks is
  not recorded: it depends on timing (`--timing`);
* `bulk, expected first`: the same with the arrival before the copy;
* `two bulk copies`: two copies of 16 bytes, tracked by one object;
* `handoff`: two threads, two objects, two rounds. Thread 0 stores a number to `cell` and
  arrives at `mb`; thread 1 waits for that phase of `mb`, loads `cell` and arrives at
  `mb2`; thread 0 waits for that phase of `mb2` before the next round. Thread 1 gets 111
  and then 222;
* `read and refill`: two threads. Thread 0 fills `buf` with a bulk copy that `mb` tracks;
  both wait for the phase and load the first word; each executes
  `fence.proxy.async.shared::cta` and they meet at `bar.sync`; thread 0 fills the buffer
  again from another place, and both wait for the next phase and load. Both get the word
  of the first copy and then that of the second. The fence is what orders the loads
  before the second copy (`PTXLean/Core/Trace/Basic.lean`); what it does on the device
  cannot be seen in a result;
* `copy and arrive`: a copy of `cp.async` of 16 bytes to `buf`, and
  `cp.async.mbarrier.arrive`: the system arrives at `mb` when the copy is complete. The
  object is for one arrival, the thread's own; without `.noinc` the instruction adds one
  to the pending count for the system's. The thread arrives, waits, and loads the two
  words copied. `two copies and arrive`: the same after two copies;
* `copy and arrive, noinc`: with `.noinc` the object is initialized for two;
* `noinc alone`: an object for one arrival, which is the system's: the phase completes
  without an arrival of the thread;
* `arrive without a copy`: `cp.async.mbarrier.arrive` with no copy before it: the phase
  completes with the arrival of the thread.

**The states.** On this device the state of an arrival has the parity of the phase in bit
63, the pending count before the arrival, negated, in the twenty bits below, and 1 in bit
0 if the arrival was one with `.noComplete`. So two arrivals in phases 0 and 2 with the
same pending count return the same bits (`three phases`). The model does not use the layout ("contents of
the state operand are implementation specific"): it asks the oracle for the bits, and
asks of them only what these bits also satisfy (`Mbar.admits`). The tests give the model
the states recorded here.

  mbarrier.py            compare with the recorded observations; exit status 1 on a
                         difference
  mbarrier.py --record   print the observations in the form of the table below
  mbarrier.py --timing   an observation that is not compared, because it depends on
                         timing: one thread starts a `cp.async.bulk` from global to
                         shared memory that an `mbarrier` tracks
                         (`.mbarrier::complete_tx::bytes`), arrives with the expected
                         bytes, and asks at once with `mbarrier.test_wait`; then it loops
                         on `mbarrier.try_wait`. On 2026-12-02 `test_wait` answered no in
                         all of 240 launches, and `try_wait` answered yes after 1 to 7
                         rounds, more for larger copies. So an operation an `mbarrier`
                         tracks does not complete when it is started, and a program sees
                         that (`docs/coverage.md`, section 4, point 1). Bulk copies are
                         not in the model yet.
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 8.6
.target sm_90
.address_size 64
.shared .align 8 .b64 mb;
.shared .align 8 .b64 mb2;
.shared .align 4 .u32 cell;
.shared .align 16 .b8 buf[64];
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %s0, %s1, %s2, %s3, %x; .reg .u32 %t, %v, %c; .reg .pred %p, %z;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 setp.eq.u32 %z, %t, 0;
"""
TAIL = " ret;\n}\n"
def out(k, reg): return f" st.global.u64 [%buf+{8*k}], {reg};\n"
def pred(k): return f" mov.u64 %x, 0;\n @%p mov.u64 %x, 1;\n" + out(k, "%x")
def cnt(k): return " cvt.u64.u32 %x, %c;\n" + out(k, "%x")
def wait(label, instr): return f"{label}:\n {instr}\n @!%p bra {label};\n"
def BULK(dst, src, size):
    return (f" cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [buf+{dst}], "
            f"[%buf+{src}], {size}, [mb];\n")
def FILL(src):
    return (" @%z cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [buf], "
            f"[%buf+{src}], 16, [mb];\n @%z mbarrier.arrive.expect_tx.shared.b64 _, [mb], 16;\n")
def COPY(dst, src): return f" cp.async.ca.shared.global [buf+{dst}], [%buf+{src}], 16;\n"
def CARR(mods=""): return f" cp.async.mbarrier.arrive{mods}.shared.b64 [mb];\n"
def GET(k):
    return (f" ld.shared.u64 %x, [buf];\n @%z st.global.u64 [%buf+{8*k}], %x;\n"
            f" @!%z st.global.u64 [%buf+{8*k+8}], %x;\n")
TESTS = {
  # name -> (threads, words of output, body)
  "self": (1, 4, " mbarrier.init.shared.b64 [mb], 1;\n mbarrier.arrive.shared.b64 %s0, [mb];\n" + out(0, "%s0") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(1) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 0;\n" + pred(2) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 1;\n" + pred(3)),
  "two arrivals": (1, 6, " mbarrier.init.shared.b64 [mb], 2;\n mbarrier.arrive.shared.b64 %s0, [mb];\n" + out(0, "%s0") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(1) +
           " mbarrier.arrive.shared.b64 %s1, [mb];\n" + out(2, "%s1") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(3) +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s1;\n" + pred(4) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 1;\n" + pred(5)),
  "states": (1, 12, " mbarrier.init.shared.b64 [mb], 3;\n mbarrier.arrive.noComplete.shared.b64 %s0, [mb], 1;\n" + out(0, "%s0") +
           " mbarrier.arrive.noComplete.shared.b64 %s1, [mb], 1;\n" + out(1, "%s1") +
           " mbarrier.arrive.shared.b64 %s2, [mb];\n" + out(2, "%s2") +
           " mbarrier.pending_count.b64 %c, %s0;\n" + cnt(3) + " mbarrier.pending_count.b64 %c, %s1;\n" + cnt(4) +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(5) +
           " mbarrier.arrive.noComplete.shared.b64 %s3, [mb], 2;\n" + out(6, "%s3") +
           " mbarrier.pending_count.b64 %c, %s3;\n" + cnt(7) +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s3;\n" + pred(8) +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s2;\n" + pred(9) +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n" + out(10, "%s0") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s3;\n" + pred(11)),
  "count": (1, 3, " mbarrier.init.shared.b64 [mb], 5;\n mbarrier.arrive.shared.b64 %s0, [mb], 3;\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(0) +
           " mov.u32 %v, 2;\n mbarrier.arrive.shared.b64 _, [mb], %v;\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(1) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 0;\n" + pred(2)),
  "drop": (1, 5, " mbarrier.init.shared.b64 [mb], 2;\n mbarrier.arrive_drop.shared.b64 %s0, [mb];\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(0) +
           " mbarrier.arrive.shared.b64 %s1, [mb];\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(1) +
           " mbarrier.arrive.shared.b64 %s2, [mb];\n" + out(2, "%s2") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s2;\n" + pred(3) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 1;\n" + pred(4)),
  "transactions": (1, 4, " mbarrier.init.shared.b64 [mb], 1;\n mbarrier.expect_tx.shared.b64 [mb], 16;\n" +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(0) +
           " mbarrier.complete_tx.shared.b64 [mb], 12;\n mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(1) +
           " mov.u32 %v, 4;\n mbarrier.complete_tx.shared.b64 [mb], %v;\n mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(2) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 1;\n" + pred(3)),
  "completion first": (1, 3, " mbarrier.init.shared.b64 [mb], 1;\n mbarrier.complete_tx.shared.b64 [mb], 8;\n" +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(0) +
           " mbarrier.expect_tx.shared.b64 [mb], 8;\n mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(1) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 0;\n" + pred(2)),
  "arrive and expect": (1, 2, " mbarrier.init.shared.b64 [mb], 1;\n mbarrier.arrive.expect_tx.shared.b64 %s0, [mb], 32;\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(0) +
           " mbarrier.complete_tx.shared.b64 [mb], 32;\n mbarrier.try_wait.shared.b64 %p, [mb], %s0;\n" + pred(1)),
  "again": (1, 3, " mbarrier.init.shared.b64 [mb], 1;\n mbarrier.arrive.shared.b64 %s0, [mb];\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(0) + " mbarrier.inval.shared.b64 [mb];\n" +
           " mbarrier.init.shared.b64 [mb], 2;\n mbarrier.arrive.shared.b64 %s1, [mb];\n" +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s1;\n" + pred(1) +
           " mbarrier.test_wait.parity.shared.b64 %p, [mb], 0;\n" + pred(2)),
  "three phases": (1, 5, " mbarrier.init.shared.b64 [mb], 1;\n mbarrier.arrive.shared.b64 %s0, [mb];\n" + out(0, "%s0") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n mbarrier.arrive.shared.b64 %s1, [mb];\n" + out(1, "%s1") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s1;\n mbarrier.arrive.shared.b64 %s2, [mb];\n" + out(2, "%s2") +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s2;\n" + pred(3) +
           " mbarrier.test_wait.shared.b64 %p, [mb], %s0;\n" + pred(4)),
  # bulk copies from the buffer of the launch (bytes 64 to 127) to `buf`, tracked by `mb`
  "bulk": (1, 2, " mbarrier.init.shared.b64 [mb], 1;\n" + BULK(0, 64, 32) +
           " mbarrier.arrive.expect_tx.shared.b64 %s0, [mb], 32;\n" +
           wait("b0", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x") + " ld.shared.u64 %x, [buf+24];\n" + out(1, "%x")),
  "bulk, expected first": (1, 2, " mbarrier.init.shared.b64 [mb], 1;\n" +
           " mbarrier.arrive.expect_tx.shared.b64 %s0, [mb], 32;\n" + BULK(0, 64, 32) +
           wait("b1", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x") + " ld.shared.u64 %x, [buf+24];\n" + out(1, "%x")),
  "two bulk copies": (1, 3, " mbarrier.init.shared.b64 [mb], 1;\n" + BULK(0, 96, 16) + BULK(48, 64, 16) +
           " mbarrier.arrive.expect_tx.shared.b64 %s0, [mb], 32;\n" +
           wait("b2", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x") + " ld.shared.u64 %x, [buf+48];\n" + out(1, "%x") +
           " ld.shared.u64 %x, [buf+56];\n" + out(2, "%x")),
  # two threads, two barriers, two rounds: thread 0 gives 111 and then 222 through `cell`
  "handoff": (2, 2, " @%z mbarrier.init.shared.b64 [mb], 1;\n @%z mbarrier.init.shared.b64 [mb2], 1;\n bar.sync 0;\n @!%z bra take;\n" +
           " mov.u32 %v, 111;\n st.shared.u32 [cell], %v;\n mbarrier.arrive.shared.b64 _, [mb];\n" +
           wait("w0", "mbarrier.try_wait.parity.shared.b64 %p, [mb2], 0;") +
           " mov.u32 %v, 222;\n st.shared.u32 [cell], %v;\n mbarrier.arrive.shared.b64 _, [mb];\n" +
           wait("w1", "mbarrier.try_wait.parity.shared.b64 %p, [mb2], 1;") + " ret;\ntake:\n" +
           wait("t0", "mbarrier.try_wait.parity.shared.b64 %p, [mb], 0;") +
           " ld.shared.u32 %c, [cell];\n" + cnt(0) + " mbarrier.arrive.shared.b64 _, [mb2];\n" +
           wait("t1", "mbarrier.try_wait.parity.shared.b64 %p, [mb], 1;") +
           " ld.shared.u32 %c, [cell];\n" + cnt(1) + " mbarrier.arrive.shared.b64 _, [mb2];\n"),
  # two threads read a buffer that thread 0 fills twice, with a proxy fence between
  "read and refill": (2, 4, " @%z mbarrier.init.shared.b64 [mb], 1;\n bar.sync 0;\n" +
           FILL(64) + wait("a0", "mbarrier.try_wait.parity.shared.b64 %p, [mb], 0;") + GET(0) +
           " fence.proxy.async.shared::cta;\n bar.sync 0;\n" +
           FILL(80) + wait("a1", "mbarrier.try_wait.parity.shared.b64 %p, [mb], 1;") + GET(2)),
  # copies of `cp.async` from the buffer of the launch to `buf`, and the arrival the system
  # performs when they are complete (`cp.async.mbarrier.arrive`)
  "copy and arrive": (1, 2, " mbarrier.init.shared.b64 [mb], 1;\n" + COPY(0, 64) + CARR() +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n" +
           wait("c0", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x") + " ld.shared.u64 %x, [buf+8];\n" + out(1, "%x")),
  "two copies and arrive": (1, 2, " mbarrier.init.shared.b64 [mb], 1;\n" + COPY(0, 64) + COPY(16, 96) + CARR() +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n" +
           wait("c1", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x") + " ld.shared.u64 %x, [buf+16];\n" + out(1, "%x")),
  "copy and arrive, noinc": (1, 2, " mbarrier.init.shared.b64 [mb], 2;\n" + COPY(0, 64) + CARR(".noinc") +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n" +
           wait("c2", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x") + " ld.shared.u64 %x, [buf+8];\n" + out(1, "%x")),
  "noinc alone": (1, 1, " mbarrier.init.shared.b64 [mb], 1;\n" + COPY(0, 64) + CARR(".noinc") +
           wait("c3", "mbarrier.try_wait.parity.shared.b64 %p, [mb], 0;") +
           " ld.shared.u64 %x, [buf];\n" + out(0, "%x")),
  "arrive without a copy": (1, 1, " mbarrier.init.shared.b64 [mb], 1;\n" + CARR() +
           " mbarrier.arrive.shared.b64 %s0, [mb];\n" +
           wait("c4", "mbarrier.try_wait.shared.b64 %p, [mb], %s0;") + pred(0)),
}
def run(name):
    threads, words, body = TESTS[name]
    src, image = os.path.join(TMP, "m.ptx"), os.path.join(TMP, "m.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    init = struct.pack("<Q", 0xdeaddeaddeaddead) * 8 + b"".join(
        struct.pack("<Q", 0x1111111111111111 * (i + 1)) for i in range(8))
    try:
        o = subprocess.run([RUN, image, "k", init.hex(), str(len(init)), "1", "1", "1", str(threads), "1", "1"],
                           capture_output=True, text=True, timeout=20, check=True).stdout
    except subprocess.TimeoutExpired: return None
    data = bytes(int(x, 16) for x in o.split())
    return list(struct.unpack_from(f"<{words}Q", data, 0))

# What an RTX 5090 gave.
EXPECTED = {
  'self': [0x7ffff80000000000, 0x1, 0x1, 0x0],
  'two arrivals': [0x7ffff00000000000, 0x0, 0x7ffff80000000000, 0x1, 0x1, 0x0],
  'states': [0x7fffe80000000001, 0x7ffff00000000001, 0x7ffff80000000000, 0x3, 0x2, 0x1, 0xffffe80000000001, 0x3, 0x0, 0x1, 0xfffff80000000000, 0x1],
  'count': [0x0, 0x1, 0x1],
  'drop': [0x0, 0x1, 0xfffff80000000000, 0x1, 0x1],
  'transactions': [0x0, 0x0, 0x1, 0x0],
  'completion first': [0x0, 0x1, 0x1],
  'arrive and expect': [0x0, 0x1],
  'again': [0x1, 0x0, 0x0],
  'three phases': [0x7ffff80000000000, 0xfffff80000000000, 0x7ffff80000000000, 0x1, 0x1],
  'bulk': [0x1111111111111111, 0x4444444444444444],
  'bulk, expected first': [0x1111111111111111, 0x4444444444444444],
  'two bulk copies': [0x5555555555555555, 0x1111111111111111, 0x2222222222222222],
  'handoff': [0x6f, 0xde],
  'read and refill': [0x1111111111111111, 0x1111111111111111, 0x3333333333333333, 0x3333333333333333],
  'copy and arrive': [0x1111111111111111, 0x2222222222222222],
  'two copies and arrive': [0x1111111111111111, 0x5555555555555555],
  'copy and arrive, noinc': [0x1111111111111111, 0x2222222222222222],
  'noinc alone': [0x1111111111111111],
  'arrive without a copy': [0x1],
}

def timing_ptx(size, first):
    a = f" mbarrier.arrive.expect_tx.shared::cta.b64 %st, [%mb], {size};\n"
    c = f" cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%dst], [%src], {size}, [%mb];\n"
    return f""".version 8.6
.target sm_90
.address_size 64
.shared .align 16 .b8 smem[32784];
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %mb, %dst, %src, %st; .reg .u32 %r, %i, %t; .reg .pred %p, %q, %z;
 mov.u32 %t, %tid.x;
 setp.ne.u32 %z, %t, 0;
 @%z bra done;
 ld.param.u64 %buf, [pbuf];
 mov.u64 %mb, smem;
 add.u64 %dst, %mb, 16;
 add.u64 %src, %buf, 4096;
 mbarrier.init.shared::cta.b64 [%mb], 1;
{a + c if first == "arrive" else c + a} mbarrier.test_wait.shared::cta.b64 %p, [%mb], %st;
 selp.u32 %r, 1, 0, %p;
 st.global.u32 [%buf], %r;
 mov.u32 %i, 0;
loop:
 mbarrier.try_wait.shared::cta.b64 %q, [%mb], %st;
 add.u32 %i, %i, 1;
 @!%q bra loop;
 st.global.u32 [%buf+4], %i;
 ld.shared.u32 %r, [%dst];
 st.global.u32 [%buf+8], %r;
done:
 ret;
}}
"""

def timing():
    for first in ("arrive", "copy"):
        for size in (16, 256, 4096, 32768):
            open(os.path.join(TMP, "m.ptx"), "w").write(timing_ptx(size, first))
            r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", os.path.join(TMP, "m.o"), os.path.join(TMP, "m.ptx")], capture_output=True, text=True)
            if r.returncode: print(first, size, "ptxas:", r.stderr.strip()[:300]); continue
            init = b"\xff" * 4096 + struct.pack("<I", 0x12345678) * (32768 // 4)
            seen = {}
            for _ in range(30):
                try:
                    out = subprocess.run([RUN, os.path.join(TMP, "m.o"), "k", init.hex(), str(len(init)), "1", "1", "1", "32", "1", "1"],
                                         capture_output=True, text=True, timeout=20, check=True).stdout
                except Exception as e:
                    seen[("error", type(e).__name__)] = seen.get(("error", type(e).__name__), 0) + 1; continue
                d = bytes(int(x, 16) for x in out.split())
                key = struct.unpack_from("<III", d, 0); key = (key[0], key[1], hex(key[2]))
                seen[key] = seen.get(key, 0) + 1
            print(f"{first} first, {size} bytes: (test_wait at once, try_wait rounds, first word copied) -> times", seen)

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    if "--timing" in sys.argv: timing(); return 0
    fail = 0
    for name in TESTS:
        got = run(name)
        if "--record" in sys.argv:
            print(f"  {name!r}: " + ("[" + ", ".join(hex(x) for x in got) + "]" if isinstance(got, list) else repr(got)) + ",")
        elif got == EXPECTED.get(name, "?"): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {got!r}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
