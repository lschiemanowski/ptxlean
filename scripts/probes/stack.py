#!/usr/bin/env python3
"""What do `stacksave`, `stackrestore` and `alloca` do on the device?

"The stack manipulation instructions can be used to dynamically allocate and deallocate
memory on the stack frame of the current function" (PTX ISA 9.7.19). This runs kernels of
one thread on the local GPU, assembled by `ptxas -O0`, and compares what comes out with
what was observed on 2026-12-03 (RTX 5090, CUDA 13.2). The same kernels are computed by
the model in `Tests/Instructions/Stack.lean`, under the same names.

Where the stack is on the device is nothing a model can know, so a kernel stores
differences and comparisons of the pointers, as words of 64 bits:

* `save and alloca`: the stack pointer `s0`; `alloca` of 16 bytes, `p1`; the stack
  pointer `s1`; `alloca` of 24 bytes aligned to 32, `p2`; the stack pointer `s2`. Stored:
  `s0 - p1`, whether `s1 = p1`, `s0 - p2`, whether `s2 = p2`, and `p2 mod 32`: 16, 1, 64,
  1, 0. The stack grows down, and the pointer of an allocation is the stack pointer
  afterwards;
* `store and load`: a store of 77 through the pointer with `st.local` and a load with
  `ld.local`: 77;
* `restore`: `stacksave`, `alloca`, `stackrestore`, and `alloca` again: the second
  allocation is where the first was, and the stack pointer is there;
* `call`: a function that allocates, stores its argument and loads it; the stack
  pointer of the caller is as before afterwards: 5, 1;
* `generic address`: a store through the pointer without `.local`: the launch fails ("an
  illegal memory access was encountered"). The pointer is an address of the local state
  space.

Observed and not compared: the stack pointer of a kernel was 0xfffdc0, a multiple of 16;
allocations of 1 byte are 8 bytes apart; the bytes of a new allocation read as 0; `alloca`
of 0 bytes returns the stack pointer and allocates nothing.

  stack.py            compare with the recorded observations; exit status 1 on a difference
  stack.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.3
.target sm_75
.address_size 64
.func (.reg .u64 %res) callee (.reg .u64 %a) {
 .reg .u64 %p;
 alloca.u64 %p, 16;
 st.local.u64 [%p], %a;
 ld.local.u64 %res, [%p];
 ret;
}
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %s0, %s1, %p1, %p2, %x, %y, %e; .reg .pred %q;
 ld.param.u64 %buf, [pbuf];
"""
TAIL = " ret;\n}\n"
def out(k, reg): return f" st.global.u64 [%buf+{8*k}], {reg};\n"
def diff(k, a, b): return f" sub.u64 %e, {a}, {b};\n" + out(k, "%e")
def same(k, a, b): return f" setp.eq.u64 %q, {a}, {b};\n mov.u64 %e, 0;\n @%q mov.u64 %e, 1;\n" + out(k, "%e")

TESTS = {
  # name -> (words, body)
  "save and alloca": (5, " stacksave.u64 %s0;\n alloca.u64 %p1, 16;\n stacksave.u64 %s1;\n" +
      diff(0, "%s0", "%p1") + same(1, "%s1", "%p1") + " alloca.u64 %p2, 24, 32;\n stacksave.u64 %s1;\n" +
      diff(2, "%s0", "%p2") + same(3, "%s1", "%p2") + " and.b64 %e, %p2, 31;\n" + out(4, "%e")),
  "store and load": (1, " alloca.u64 %p1, 16;\n mov.u64 %x, 77;\n st.local.u64 [%p1], %x;\n" +
      " ld.local.u64 %y, [%p1];\n" + out(0, "%y")),
  "restore": (2, " stacksave.u64 %s0;\n alloca.u64 %p1, 16;\n stackrestore.u64 %s0;\n alloca.u64 %p2, 16;\n" +
      " stacksave.u64 %s1;\n" + same(0, "%p2", "%p1") + same(1, "%s1", "%p1")),
  "call": (2, " stacksave.u64 %s0;\n mov.u64 %x, 5;\n call (%y), callee, (%x);\n stacksave.u64 %s1;\n" +
      out(0, "%y") + same(1, "%s1", "%s0")),
  "generic address": (1, " alloca.u64 %p1, 16;\n mov.u64 %x, 77;\n st.u64 [%p1], %x;\n" + out(0, "%x")),
}

def run(name):
    words, body = TESTS[name]
    src, image = os.path.join(TMP, "s.ptx"), os.path.join(TMP, "s.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    o = subprocess.run([RUN, image, "k", "00" * 64, "64", "1", "1", "1", "1", "1", "1"],
                       capture_output=True, text=True, timeout=20)
    if o.returncode:
        if "cuCtxSynchronize" in o.stderr and "illegal memory access" in o.stderr: return "failed"
        return "probe: " + o.stderr.strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{words}Q", data, 0))

# What an RTX 5090 gave.
EXPECTED = {
  'save and alloca': [16, 1, 64, 1, 0],
  'store and load': [77],
  'restore': [1, 1],
  'call': [5, 1],
  'generic address': 'failed',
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
