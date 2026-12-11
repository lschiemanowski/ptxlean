#!/usr/bin/env python3
"""What does `createpolicy` do on the device?

"The createpolicy instruction creates a cache eviction policy for the specified cache level
in an opaque 64-bit register specified by the destination operand cache_policy" (PTX ISA
9.7.10.21). The model gives the bits of that register no meaning: they are what the oracle
says, each time (`PTXLean/Instructions/Createpolicy.lean`). So the bits the device writes
are nothing to compare with. What is compared is everything else: after the instruction
the other registers and the memory are as they were, and under a guard that fails the
destination keeps its value.

This runs kernels of one thread on the local GPU, assembled by `ptxas -O0`. The buffer of
the launch has 512 bytes, the words 0x101, 0x202, ... of 64 bits. A kernel loads its
operands from the buffer, runs one `createpolicy` into `%pol`, and stores its operands and
the word that follows them back to the first words of the buffer; the policy is stored
last, at word 7, and is not compared. The model runs the same kernels in
`Tests/Instructions/Createpolicy.lean` with the bits the device gave as the answer of the
oracle.

  createpolicy.py            compare with the recorded observations; exit status 1 on a
                             difference
  createpolicy.py --record   print the observations in the form of the table below
  createpolicy.py --observe  the bits of the policy for each form, twice, and the cases
                             the section makes undefined: not compared

Observed on 2026-12-11 with `--observe` (RTX 5090, CUDA 13.2), and not compared: no form
and no undefined case faulted; the bits of a range-based policy changed with the address
(the policy of `[g+8]` differed between two launches, where `g` lay elsewhere), the others
were the same in two launches (`0x14f0000000000000` for `.fractional.L2::evict_last`
without a fraction, `0x1230000000000000` with `.L2::evict_first.L2::evict_unchanged` and
0.25); `createpolicy.cvt` gave its source unchanged, for a policy and for the bits
`0x606`; a fraction of 0.0 or a NaN in a register gave `0x1400000000000000`, one of 2.0
the policy of 1.0; `primary-size` greater than `total-size`, and a generic address of
shared memory, gave `0x1d00002000000000`, the bits of the first case.
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.4
.target sm_80
.address_size 64
.global .align 16 .b8 g[64];
.shared .align 16 .b8 s[64];
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %pol, %a, %x;
 .reg .u32 %p, %t;
 .reg .f32 %f;
 .reg .pred %q;
 ld.param.u64 %buf, [pbuf];
 ld.global.u64 %pol, [%buf+48];
 ld.global.u64 %x, [%buf+40];
 ld.global.u32 %p, [%buf+8];
 ld.global.u32 %t, [%buf+16];
 mov.b32 %f, 0f3F000000;
 add.u64 %a, %buf, 256;
 setp.eq.u32 %q, %p, 0;
"""
# The operands, the word behind them, and the policy last.
TAIL = """ st.global.u64 [%buf+0], %a;
 st.global.u32 [%buf+8], %p;
 st.global.u32 [%buf+16], %t;
 st.global.f32 [%buf+24], %f;
 st.global.u64 [%buf+40], %x;
 ld.global.u64 %x, [%buf+264];
 st.global.u64 [%buf+32], %x;
 st.global.u64 [%buf+56], %pol;
 ret;
}
"""

RANGE = "createpolicy.range.L2::evict_last.L2::evict_first.b64"
TESTS = {
  "range, generic, a register": f" {RANGE} %pol, [%a], %p, %t;\n",
  "range, .global, a register with offset": " createpolicy.range.global.L2::evict_normal.b64 %pol, [%a+64], 4096, 8192;\n",
  "range, a variable": " createpolicy.range.L2::evict_unchanged.b64 %pol, [g+8], 0, 0xffffffff;\n",
  "range, .global, a variable": " createpolicy.range.global.L2::evict_first.L2::evict_unchanged.b64 %pol, [g], %t, %t;\n",
  "fractional, no fraction": " createpolicy.fractional.L2::evict_last.b64 %pol;\n",
  "fractional, a constant": " createpolicy.fractional.L2::evict_first.L2::evict_unchanged.b64 %pol, 0.25;\n",
  "fractional, a register": " createpolicy.fractional.L2::evict_unchanged.L2::evict_first.b64 %pol, %f;\n",
  "fractional, the least fraction": " createpolicy.fractional.L2::evict_normal.b64 %pol, 0f00000001;\n",
  "cvt of a policy": " createpolicy.fractional.L2::evict_last.b64 %pol, 0.5;\n createpolicy.cvt.L2.b64 %pol, %pol;\n",
  "cvt of any bits": " createpolicy.cvt.L2.b64 %pol, %x;\n",
  "guard that fails": f" @%q {RANGE} %pol, [%a], %p, %t;\n @%q createpolicy.cvt.L2.b64 %pol, %x;\n",
}
# Not compared: what the section makes undefined, and nothing it says.
UNDEFINED = {
  "range, primary-size greater than total-size": f" {RANGE} %pol, [%a], %t, %p;\n",
  "range, generic, an address of shared memory": f" {RANGE} %pol, [s], 64, 128;\n",
  "fractional, a register with 0.0": " mov.b32 %f, 0f00000000;\n createpolicy.fractional.L2::evict_last.b64 %pol, %f;\n",
  "fractional, a register with 2.0": " mov.b32 %f, 0f40000000;\n createpolicy.fractional.L2::evict_last.b64 %pol, %f;\n",
  "fractional, a register with a NaN": " mov.b32 %f, 0f7FC00000;\n createpolicy.fractional.L2::evict_last.b64 %pol, %f;\n",
}

def run(body):
    src, image = os.path.join(TMP, "c.ptx"), os.path.join(TMP, "c.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    init = b"".join(struct.pack("<Q", 0x101 * (i + 1)) for i in range(64))
    o = subprocess.run([RUN, image, "k", init.hex(), str(len(init)), "1", "1", "1", "1", "1", "1"],
                       capture_output=True, text=True, timeout=20)
    if o.returncode: return "failed: " + o.stderr.strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from("<8Q", data, 0))

def compared(name, got):
    """The words that are compared: all but the address of the buffer (word 0, which
    differs from launch to launch) and the policy (word 7), which is compared only where
    the guard fails."""
    if not isinstance(got, list): return got
    return got[1:8] if name == "guard that fails" else got[1:7]

# What an RTX 5090 gave on 2026-12-11 (CUDA 13.2): words 1 to 6 of the buffer, and for the
# guard that fails word 7 too, the policy register's value before the instruction.
EXPECTED = {
  'range, generic, a register': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'range, .global, a register with offset': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'range, a variable': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'range, .global, a variable': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'fractional, no fraction': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'fractional, a constant': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'fractional, a register': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'fractional, the least fraction': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'cvt of a policy': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'cvt of any bits': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707],
  'guard that fails': [0x202, 0x303, 0x3f000000, 0x2222, 0x606, 0x707, 0x707],
}

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    if "--observe" in sys.argv:
        for name, body in list(TESTS.items()) + list(UNDEFINED.items()):
            a, b = run(body), run(body)
            show = lambda got: hex(got[7]) if isinstance(got, list) else got
            print(f"{name}: policy {show(a)}, again {show(b)}; the rest {[hex(x) for x in compared(name, a)] if isinstance(a, list) else ''}")
        return 0
    fail = 0
    for name, body in TESTS.items():
        got = compared(name, run(body))
        if "--record" in sys.argv:
            print(f"  {name!r}: " + ("[" + ", ".join(hex(x) for x in got) + "]" if isinstance(got, list) else repr(got)) + ",")
        elif got == EXPECTED.get(name, "?"): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {got!r}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
