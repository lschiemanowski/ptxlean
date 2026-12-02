#!/usr/bin/env python3
"""Is `atom.add` one operation on its location, for many threads at once?

"Atomically loads the original value at location a into destination register d, performs
a reduction operation with operand b and the value in location a, and stores the result
of the specified operation at location a, overwriting the original value" (PTX ISA
9.7.15.5). This runs kernels on the local GPU, assembled by `ptxas -O0`, and checks what
comes out against what any order of such operations gives. What the model takes from it
is in `PTXLean/Instructions/Atom.lean`; the proof that every schedule gives the sum is
`Tests/Instructions/AtomLaw.lean`.

Every thread adds a number to the word at the start of the buffer with one
`atom.global.add` and stores what it got back in a word of its own.

* `counter`: 1024 threads, thread `t` adds `t + 1`. The word ends as the start value plus
  the sum, and the values the threads got back are those of one order of the additions:
  sorted, each is the one before plus what that thread added, the first is the start
  value and the last plus its addend is the end value;
* `wrap`: 32 threads add 1 to `0xfffffff0`: the sum is taken in 32 bits;
* `s32`: 64 threads add `-(t + 1)` with `atom.global.add.s32`;
* `u64`: 256 threads add `2^32 + t` to a word of 64 bits;
* `guard`: the guard fails for the odd threads, which add nothing and get nothing back;
* `single`: one thread; the model computes this kernel too (`Tests/Instructions/Atom.lean`);
* `ctas`, `ctas-acq_rel-gpu`, `ctas-relaxed-sys`: 16 CTAs of 64 threads, with the default
  scope and with the two the model defines written out. Thread `t` of CTA `c` adds
  `64 c + t + 1`: a scope that includes all the threads makes the additions atomic across
  CTAs (suggested in a review).

  atom.py    exit status 1 if a check fails
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

# The word of 64 bits at 0 is the location; thread t stores what it got back at 8 + 8 t.
def kernel(t, addend, guard="", form=None, ctas=False):
    form = form or f"atom.global.add.{t}"
    number = " mov.u32 %x, %ctaid.x;\n mad.lo.u32 %t, %x, 64, %t;\n" if ctas else ""
    wide = t == "u64"
    reg = ".u64" if wide else "." + t
    return f""".version 7.0
.target sm_80
.address_size 64
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %o, %t64; .reg .u32 %t, %x; .reg {reg} %b, %old; .reg .pred %even;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
{number} cvt.u64.u32 %t64, %t;
 shl.b64 %o, %t64, 3;
 add.u64 %o, %buf, %o;
 and.b32 %x, %t, 1;
 setp.eq.u32 %even, %x, 0;
 mov{reg} %old, 0xdead;
{addend}
 {guard}{form} %old, [%buf], %b;
 st.global{reg} [%o+8], %old;
 ret;
}}
"""

def run(name, t, addend, threads, start, guard="", form=None, ctas=1):
    """The location at the end, and what every thread got back. With `ctas` CTAs the
    block has `threads // ctas` threads."""
    src, image = os.path.join(TMP, name + ".ptx"), os.path.join(TMP, name + ".o")
    open(src, "w").write(kernel(t, addend, guard, form, ctas > 1))
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    out = subprocess.run([RUN, image, "k", struct.pack("<Q", start).hex(), str(8 + 8 * threads),
                          str(ctas), "1", "1", str(threads // ctas), "1", "1"],
                         capture_output=True, text=True, timeout=30, check=True).stdout
    data = bytes(int(x, 16) for x in out.split())
    fmt, mask = ("<Q", (1 << 64) - 1) if t == "u64" else ("<I", (1 << 32) - 1)
    return (struct.unpack_from(fmt, data, 0)[0],
            [struct.unpack_from(fmt, data, 8 + 8 * k)[0] for k in range(threads)], mask)

def serial(start, end, olds, addends, mask):
    """What the threads got back is what one order of the additions gives: from the start
    value, the thread that got the value the word has adds its number, and so on through
    all of them to the end value. (No addend is 0, so no two threads got the same.)"""
    who = {old: k for k, old in enumerate(olds)}
    if len(who) != len(olds): return False
    at = start & mask
    for _ in olds:
        if at not in who: return False
        at = (at + addends[who.pop(at)]) & mask
    return at == end & mask

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    def check(name, ok, what=""):
        nonlocal fail
        print(("ok    " if ok else "FAIL  ") + name + ("" if ok else ": " + what)); fail |= not ok
    end, olds, mask = run("counter", "u32", " add.u32 %b, %t, 1;", 1024, 7)
    check("counter", end == 7 + 1024 * 1025 // 2 and serial(7, end, olds, [t + 1 for t in range(1024)], mask),
          f"the word is {end}")
    end, olds, mask = run("wrap", "u32", " mov.u32 %b, 1;", 32, 0xfffffff0)
    check("wrap", end == 0x10 and serial(0xfffffff0, end, olds, [1] * 32, mask), f"the word is {end:#x}")
    end, olds, mask = run("s32", "s32", " add.u32 %x, %t, 1;\n neg.s32 %b, %x;", 64, 5000)
    check("s32", end == 5000 - 64 * 65 // 2 and serial(5000, end, olds, [-(t + 1) for t in range(64)], mask),
          f"the word is {end}")
    end, olds, mask = run("u64", "u64", " add.u64 %b, %t64, 0x100000000;", 256, 3)
    check("u64", end == 3 + 256 * (1 << 32) + 255 * 256 // 2 and
          serial(3, end, olds, [(1 << 32) + t for t in range(256)], mask), f"the word is {end}")
    end, olds, mask = run("guard", "u32", " mov.u32 %b, 1;", 64, 100, "@%even ")
    check("guard", end == 132 and all(olds[t] == 0xdead for t in range(1, 64, 2)) and
          serial(100, end, olds[0::2], [1] * 32, mask), f"the word is {end}")
    end, olds, mask = run("single", "u32", " mov.u32 %b, 35;", 1, 7)
    check("single", (end, olds) == (42, [7]), f"the word is {end} and the thread got {olds}")
    for name, form in [("ctas", "atom.global.add.u32"),
                       ("ctas-acq_rel-gpu", "atom.acq_rel.gpu.global.add.u32"),
                       ("ctas-relaxed-sys", "atom.relaxed.sys.global.add.u32")]:
        end, olds, mask = run(name, "u32", " add.u32 %b, %t, 1;", 1024, 7, form=form, ctas=16)
        check(name, end == 7 + 1024 * 1025 // 2 and
              serial(7, end, olds, [t + 1 for t in range(1024)], mask), f"the word is {end}")
    return fail

if __name__ == "__main__":
    sys.exit(main())
