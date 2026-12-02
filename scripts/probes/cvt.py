#!/usr/bin/env python3
"""What does `cvt` between integer types do on the device where the destination is not a
plain register?

`cvt` takes registers wider than its types (PTX ISA 9.4.1): "if the destination register
is wider than the destination format, the result is extended to the destination register
width after chopping. The type of extension (sign or zero) is based on the destination
format" (6.5.1), and `.sat` "limits the result to MININT..MAXINT for the size of the
operation" (9.7.10.24). This runs kernels of one thread on the local GPU, assembled by
`ptxas -O0`, and compares what comes out with what was observed on 2026-12-02 (RTX 5090,
CUDA 13.2). What the model takes from it is in `PTXLean/Instructions/Cvt.lean`.

Every kernel begins with `%big` = 0x1234567890abcdef, `%negd` = 0xfffffffffffffff0, `%neg`
= -1, `%h` = 0x80f0, `%r` = 0x8000ff80, `%p` true and `%f` false, the 128-bit register `%q`
= 0xa1 in every byte, and the vector `%v` = (0x11111111, 0x22222222, 0x33333333,
0x44444444). The buffer has 0xf0 in the bytes from 80. Shown are `%q` (upper half, lower
half), `%v`, and the 64 bits a kernel stores at 32.

As the spec says, and as the model has it:

* `r: ...`, `d: ...`: into a register of 32 or 64 bits, with and without `.sat`, from
  registers and from special registers;
* `v: s8.u8`, `v: u32.u64`, `v: s16.u16`, `v: source`: into and from a component of a
  vector register, without `.sat`;
* `q: source`: from a 128-bit register.

Where the device does not do what the spec says (`docs/deviations.md`), and the model does
not define the form:

* D2, `v: sat.u32.u64`, `v: sat.u32.s64`, `v: sat.u32.s32`: with a component of a vector
  register as destination the result is not limited: the low 32 bits of the source come
  out. (`v: sat.s32.u64`, `v: sat.u16.u64`, `v: sat.s8.u32` and others are limited.)
* D3, `q: s16.s16`, `q: s32.u32`, `q: s8.u8`: into a 128-bit register a
  result of a signed type of less than 64 bits is extended by its sign to 64 bits, and
  the upper half is 0. (`q: s64.s64` extends by the sign to 128 bits, and the unsigned
  types by zeros, as the spec says.) A load does the same. Not every time: in 6 of 120
  runs of these three kernels (2026-12-02, forty of each) the upper half was all ones,
  which is what the spec says, with the same kernel and the same input. Both are
  accepted here (`SOMETIMES`); the cause was not found.
* D1, `v: guard false`: a `cvt` whose guard is false writes the value of `%v.x` to the
  component.

  cvt.py            compare with the recorded observations; exit status 1 on a difference
  cvt.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 9.2
.target sm_120
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %big, %negd; .reg .u32 %r; .reg .s32 %neg; .reg .u16 %h; .reg .b128 %q;
 .reg .v4 .u32 %v; .reg .pred %p, %f;
 ld.param.u64 %buf, [pbuf];
 mov.u64 %big, 0x1234567890abcdef; mov.u64 %negd, 0xfffffffffffffff0; mov.s32 %neg, -1;
 mov.u16 %h, 0x80f0; mov.u32 %r, 0x8000ff80;
 setp.eq.u32 %p, %r, %r; setp.ne.u32 %f, %r, %r;
 ld.global.b128 %q, [%buf+64];
 mov.u32 %v.x, 0x11111111; mov.u32 %v.y, 0x22222222; mov.u32 %v.z, 0x33333333; mov.u32 %v.w, 0x44444444;
"""
TAIL = """ st.global.b128 [%buf], %q;
 st.global.u32 [%buf+16], %v.x; st.global.u32 [%buf+20], %v.y; st.global.u32 [%buf+24], %v.z;
 st.global.u32 [%buf+28], %v.w;
 ret;
}
"""
def r(i): return i + " st.global.u32 [%buf+32], %r;"
def d(i): return i + " st.global.u64 [%buf+32], %big;"
LD = "ld.global.u64 %big, [%buf+80]; ld.global.u32 %r, [%buf+80]; ld.global.u16 %h, [%buf+80]; "

TESTS = {
  "r: sat.u32.u64": r("cvt.sat.u32.u64 %r, %big;"),
  "r: sat.u32.s64": r("cvt.sat.u32.s64 %r, %negd;"),
  "r: sat.s32.u64": r("cvt.sat.s32.u64 %r, %big;"),
  "r: sat.s32.s64": r("cvt.sat.s32.s64 %r, %negd;"),
  "r: sat.u32.s32": r("cvt.sat.u32.s32 %r, %neg;"),
  "r: sat.s32.u32": r("cvt.sat.s32.u32 %r, %r;"),
  "r: sat.u16.u64": r("cvt.sat.u16.u64 %r, %big;"),
  "r: sat.s16.s64": r("cvt.sat.s16.s64 %r, %big;"),
  "r: sat.s8.u32": r("cvt.sat.s8.u32 %r, %r;"),
  "r: s8.s16 wide": r("cvt.s8.s16 %r, %r;"),
  "d: u64.s32": d(LD + "cvt.u64.s32 %big, %r;"),
  "d: s64.u32": d(LD + "cvt.s64.u32 %big, %r;"),
  "d: s64.s32": d(LD + "cvt.s64.s32 %big, %r;"),
  "d: s16.s16 wide": d(LD + "cvt.s16.s16 %big, %h;"),
  "d: u16.s16 wide": d(LD + "cvt.u16.s16 %big, %h;"),
  "d: u64.u32 %laneid": d("cvt.u64.u32 %big, %laneid;"),
  "d: s64.s32 %lanemask_ge": d("cvt.s64.s32 %big, %lanemask_ge;"),
  "d: u64.u8 %lanemask_ge": d("cvt.u64.u8 %big, %lanemask_ge;"),
  "d: u64.u32 %tid.x": d("cvt.u64.u32 %big, %tid.x;"),
  "v: s8.u8": "cvt.s8.u8 %v.y, %h;",
  "v: u32.u64": "cvt.u32.u64 %v.y, %big;",
  "v: s16.u16": "cvt.s16.u16 %v.w, %h;",
  "v: source": d("cvt.u64.u32 %big, %v.z;"),
  "v: guard true": "@%p cvt.s16.u16 %v.w, %h;",
  "v: guard false": "@%f cvt.s16.u16 %v.w, %h;",
  "v: sat.u32.u64": "cvt.sat.u32.u64 %v.y, %big;",
  "v: sat.u32.s64": "cvt.sat.u32.s64 %v.y, %negd;",
  "v: sat.u32.s32": "cvt.sat.u32.s32 %v.y, %neg;",
  "v: sat.s32.u64": "cvt.sat.s32.u64 %v.y, %big;",
  "v: sat.s32.u32": "cvt.sat.s32.u32 %v.y, %r;",
  "v: sat.u16.u64": "cvt.sat.u16.u64 %v.y, %big;",
  "v: sat.s8.u32": "cvt.sat.s8.u32 %v.z, %r;",
  "v: sat.u8.u32": "cvt.sat.u8.u32 %v.x, %r;",
  "q: source": d("cvt.u64.u32 %big, %q;"),
  "q: u64.u64": LD + "cvt.u64.u64 %q, %big;",
  "q: u64.s64": LD + "cvt.u64.s64 %q, %big;",
  "q: s64.s64": LD + "cvt.s64.s64 %q, %big;",
  "q: s64.s32": LD + "cvt.s64.s32 %q, %r;",
  "q: s64.u32": LD + "cvt.s64.u32 %q, %r;",
  "q: u32.u32": LD + "cvt.u32.u32 %q, %r;",
  "q: u64.s32": LD + "cvt.u64.s32 %q, %r;",
  "q: s32.u32": LD + "cvt.s32.u32 %q, %r;",
  "q: s16.s16": LD + "cvt.s16.s16 %q, %h;",
  "q: s8.u8": LD + "cvt.s8.u8 %q, %h;",
  "q: guard false": "@%f cvt.s8.s16 %q, %r;",
}

# What an RTX 5090 gave: %q (upper, lower), %v, and the 64 bits at 32.
EXPECTED = {
  'r: sat.u32.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xffffffff],
  'r: sat.u32.s64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'r: sat.s32.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x7fffffff],
  'r: sat.s32.s64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xfffffff0],
  'r: sat.u32.s32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'r: sat.s32.u32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x7fffffff],
  'r: sat.u16.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xffff],
  'r: sat.s16.s64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x7fff],
  'r: sat.s8.u32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x7f],
  'r: s8.s16 wide': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xffffff80],
  'd: u64.s32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xfffffffff0f0f0f0],
  'd: s64.u32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xf0f0f0f0],
  'd: s64.s32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xfffffffff0f0f0f0],
  'd: s16.s16 wide': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xfffffffffffff0f0],
  'd: u16.s16 wide': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xf0f0],
  'd: u64.u32 %laneid': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'd: s64.s32 %lanemask_ge': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xffffffffffffffff],
  'd: u64.u8 %lanemask_ge': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xff],
  'd: u64.u32 %tid.x': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'v: s8.u8': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0xfffffff0, 0x33333333, 0x44444444, 0x0],
  'v: u32.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x90abcdef, 0x33333333, 0x44444444, 0x0],
  'v: s16.u16': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0xffff80f0, 0x0],
  'v: source': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x33333333],
  'v: guard true': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0xffff80f0, 0x0],
  'v: guard false': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x11111111, 0x0],
  'v: sat.u32.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x90abcdef, 0x33333333, 0x44444444, 0x0],
  'v: sat.u32.s64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0xfffffff0, 0x33333333, 0x44444444, 0x0],
  'v: sat.u32.s32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0xffffffff, 0x33333333, 0x44444444, 0x0],
  'v: sat.s32.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x7fffffff, 0x33333333, 0x44444444, 0x0],
  'v: sat.s32.u32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x7fffffff, 0x33333333, 0x44444444, 0x0],
  'v: sat.u16.u64': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0xffff, 0x33333333, 0x44444444, 0x0],
  'v: sat.s8.u32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x7f, 0x44444444, 0x0],
  'v: sat.u8.u32': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0xff, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: source': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0xa1a1a1a1],
  'q: u64.u64': [0x0, 0xf0f0f0f0f0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: u64.s64': [0x0, 0xf0f0f0f0f0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: s64.s64': [0xffffffffffffffff, 0xf0f0f0f0f0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: s64.s32': [0xffffffffffffffff, 0xfffffffff0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: s64.u32': [0x0, 0xf0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: u32.u32': [0x0, 0xf0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: u64.s32': [0x0, 0xfffffffff0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: s32.u32': [0x0, 0xfffffffff0f0f0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: s16.s16': [0x0, 0xfffffffffffff0f0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: s8.u8': [0x0, 0xfffffffffffffff0, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
  'q: guard false': [0xa1a1a1a1a1a1a1a1, 0xa1a1a1a1a1a1a1a1, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x0],
}

# What the same kernel gave on some runs instead: the upper half of the 128-bit register
# all ones.
SOMETIMES = {name: [0xffffffffffffffff] + EXPECTED[name][1:]
             for name in ("q: s32.u32", "q: s16.s16", "q: s8.u8")}

def run(name):
    src, image = os.path.join(TMP, "c.ptx"), os.path.join(TMP, "c.o")
    open(src, "w").write(HEAD + " " + TESTS[name] + "\n" + TAIL)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    init = "00" * 64 + "a1" * 16 + "f0" * 16
    out = subprocess.run([RUN, image, "k", init, "128", "1", "1", "1", "1", "1", "1"],
                         capture_output=True, text=True, timeout=20, check=True).stdout
    b = bytes(int(x, 16) for x in out.split())
    q = struct.unpack_from("<2Q", b, 0)
    return [q[1], q[0]] + list(struct.unpack_from("<4I", b, 16)) + [struct.unpack_from("<Q", b, 32)[0]]

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name in TESTS:
        got = run(name)
        if "--record" in sys.argv:
            print(f"  {name!r}: [" + ", ".join(hex(v) for v in got) + "],")
        elif got == EXPECTED.get(name) or got == SOMETIMES.get(name): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got " + " ".join(hex(v) for v in got)); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
