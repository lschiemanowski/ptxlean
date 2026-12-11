#!/usr/bin/env python3
"""What does `discard` do on the device?

"Semantically, this behaves like a weak write of an unstable indeterminate value: reads of
memory locations with unstable indeterminate values may return different bit patterns
each time until the memory is overwritten" (PTX ISA 9.7.10.20). The model takes the value
of the 128 bytes away, and a load of one of them is whatever the oracle says
(`PTXLean/Instructions/Discard.lean`). So what the device returns for such bytes is
nothing to compare with: every value is one the model allows.

This runs kernels of one thread on the local GPU, assembled by `ptxas -O0`. The buffer of
the launch has 512 bytes, the words 0x101, 0x202, ... of 64 bits; a kernel stores words
to its beginning. Compared with what was observed (RTX 5090, CUDA 13.2; the first two on
2026-12-03, the others on 2026-12-11) is what does not depend on bytes without a value:

* `store after discard`: `discard.global.L2` of the 128 bytes at 128, a store of 7 to the
  first word of them, and loads of that word and of the word at 256: 7, and what the
  buffer held;
* `beside a discard`: loads of the words before and behind the 128 bytes: what the buffer
  held;
* `generic, store after discard` and `generic, beside a discard`: the same with
  `discard.L2`, the words loaded at 128 and 120, and at 120 and 0;
* `another register`: `discard.L2 [%z+64], 128` with `%z` the buffer plus 64, then the
  store and the loads at 128 and 120;
* `guard false`, `negated guard true`: a `discard` under a guard that does not hold: the
  words at 128 and 248 are what the buffer held;
* `guard true`: under a guard that holds, the store and the loads at 128 and 120.

The model's results for the same kernels, on a `.global` array that holds the same words,
are in `Tests/Instructions/Discard.lean` under the same names.

  discard.py            compare with the recorded observations; exit status 1 on a
                        difference
  discard.py --record   print the observations in the form of the table below
  discard.py --observe  an observation that is not compared: two loads of a word that
                        was discarded. On 2026-12-03 both returned what the buffer held
                        before, in every launch tried.
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.4
.target sm_80
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %x, %y, %z, %d;
 .reg .pred %p;
 ld.param.u64 %buf, [pbuf];
"""
TAIL = " ret;\n}\n"
def out(k, reg): return f" st.global.u64 [%buf+{8*k}], {reg};\n"
DISCARD = " discard.global.L2 [%buf+128], 128;\n"

GDISCARD = " discard.L2 [%buf+128], 128;\n"
STORE7 = " mov.u64 %d, 7;\n st.global.u64 [%buf+128], %d;\n"
def loads(a, b): return f" ld.global.u64 %x, [%buf+{a}];\n ld.global.u64 %y, [%buf+{b}];\n" + out(0, "%x") + out(1, "%y")
FALSE = " mov.u64 %d, 0;\n setp.ne.u64 %p, %d, 0;\n"
TRUE = " mov.u64 %d, 0;\n setp.eq.u64 %p, %d, 0;\n"

TESTS = {
  "store after discard": (DISCARD + " mov.u64 %d, 7;\n st.global.u64 [%buf+128], %d;\n" +
      " ld.global.u64 %x, [%buf+128];\n ld.global.u64 %y, [%buf+256];\n" + out(0, "%x") + out(1, "%y")),
  "beside a discard": (DISCARD + " ld.global.u64 %x, [%buf+120];\n ld.global.u64 %y, [%buf+256];\n" +
      out(0, "%x") + out(1, "%y")),
  "generic, store after discard": GDISCARD + STORE7 + loads(128, 120),
  "generic, beside a discard": GDISCARD + loads(120, 0),
  "another register": (" add.u64 %z, %buf, 64;\n discard.L2 [%z+64], 128;\n" + STORE7 +
      loads(128, 120)),
  "guard false": FALSE + " @%p" + DISCARD + loads(128, 248),
  "negated guard true": TRUE + " @!%p" + DISCARD + loads(128, 248),
  "guard true": TRUE + " @%p" + DISCARD + STORE7 + loads(128, 120),
}
OBSERVE = DISCARD + " ld.global.u64 %x, [%buf+128];\n ld.global.u64 %y, [%buf+128];\n" + out(0, "%x") + out(1, "%y")

def run(body):
    src, image = os.path.join(TMP, "d.ptx"), os.path.join(TMP, "d.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    init = b"".join(struct.pack("<Q", 0x101 * (i + 1)) for i in range(64))
    o = subprocess.run([RUN, image, "k", init.hex(), str(len(init)), "1", "1", "1", "1", "1", "1"],
                       capture_output=True, text=True, timeout=20)
    if o.returncode: return "failed: " + o.stderr.strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from("<2Q", data, 0))

# What an RTX 5090 gave.
EXPECTED = {
  'store after discard': [0x7, 0x2121],
  'beside a discard': [0x1010, 0x2121],
  'generic, store after discard': [0x7, 0x1010],
  'generic, beside a discard': [0x1010, 0x101],
  'another register': [0x7, 0x1010],
  'guard false': [0x1111, 0x2020],
  'negated guard true': [0x1111, 0x2020],
  'guard true': [0x7, 0x1010],
}

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    if "--observe" in sys.argv:
        for _ in range(5):
            got = run(OBSERVE)
            print("two loads of a discarded word (it held 0x1111):",
                  ", ".join(hex(x) for x in got) if isinstance(got, list) else got)
        return 0
    fail = 0
    for name in TESTS:
        got = run(TESTS[name])
        if "--record" in sys.argv:
            print(f"  {name!r}: " + ("[" + ", ".join(hex(x) for x in got) + "]" if isinstance(got, list) else repr(got)) + ",")
        elif got == EXPECTED.get(name, "?"): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {got!r}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
