#!/usr/bin/env python3
"""What does the flag of a subtraction do on the device, across other instructions?

`sub.cc` writes the borrow out of a difference to the carry flag of the condition code
register (PTX ISA 9.7.2.3), `subc` takes it away (9.7.2.4), and `subc.cc` does both. "No
other instructions access the condition code [...]" (9.7.2). This runs kernels of one
thread on the local GPU, assembled by `ptxas -O0`, and compares what comes out with what was
observed on 2026-12-11 (RTX 5090, CUDA 13.2). The kernels are computed by the model too, in
`Tests/Instructions/Subc.lean`, under the same names. `scripts/probes/carry.py` has the
same for the additions, and the first kernels of the subtractions (`borrow in`, `sub: guard
false keeps`, `sub: across a branch`, and the others); this probe adds what `carry.py` asks
of `add.cc` and did not ask of `sub.cc`.

Every kernel begins as those of `carry.py`: `%one` = 1, `%zero` = 0, `%max` = 0xffffffff,
`%p` true and `%q` false, and `%a` to `%d` = 0xdead. `SETB1` is `sub.cc.u32 %e, %zero,
%one`, which borrows, `SETB0` is `sub.cc.u32 %e, %one, %zero`, which does not, and
`subc.u32 r, %zero, %zero` puts the borrow in `r`, as 0xffffffff or 0. Shown are `%a` to
`%d` at the end. Only subtractions set and read the flag: an addition and a subtraction do
not share it on the device (`docs/deviations.md`, D15).

As the spec says, and as the model has it:

* `sub: 64-bit sub between`, `sub: sub, mul and mad between`, `sub: setp and selp between`,
  `sub: shifts and cvt between`: instructions that do not belong to 9.7.2 (a 64-bit `sub`
  that borrows and one that does not; `sub.u64`, `mul.wide.u32`, `mad.lo.u32`, `mul.hi.u32`
  and `sub.u32`; `setp`, `selp` and `setp`; `shl.b64`, `shr.u64` and two `cvt`), which have
  carries and borrows of their own in the machine, leave the flag as it was, a borrow and
  none. The flag is set, a group of these runs, and the flag is read after the group: it is
  not read after each instruction of a group alone;
* `sub: branch not taken`: a branch whose guard fails leaves it, a borrow and none;
* `subc.cc guard false keeps`: a `subc.cc` whose guard fails neither takes the borrow away
  nor writes the flag, where it would have cleared it and where it would have set it;
* `sub.cc section example`: the example of 9.7.2.3 under a guard that holds, the difference
  of two numbers of 128 bits in four words, `0x00000002_00000000_00000000_00000000 - 1`,
  which is `0x00000001_ffffffff_ffffffff_ffffffff` (`%d` to `%a`); `sub.cc section example,
  guard false`: under a guard that fails nothing of it is executed, and no flag is read.

  borrow.py            compare with the recorded observations; exit status 1 on a difference
  borrow.py --record   print the observations in the form of the table below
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
 .reg .u64 %buf, %x, %y, %z; .reg .u32 %a, %b, %c, %d, %e, %f, %one, %zero, %max; .reg .pred %p, %q;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %one, 1; mov.u32 %zero, 0; mov.u32 %max, 0xffffffff;
 setp.eq.u32 %p, %one, 1; setp.eq.u32 %q, %one, 0;
 mov.u32 %a, 0xdead; mov.u32 %b, 0xdead; mov.u32 %c, 0xdead; mov.u32 %d, 0xdead;
"""
TAIL = (" st.global.u32 [%buf], %a; st.global.u32 [%buf+4], %b; st.global.u32 [%buf+8], %c;"
        " st.global.u32 [%buf+12], %d;\n ret;\n}\n")
SETB1 = " sub.cc.u32 %e, %zero, %one;\n"
SETB0 = " sub.cc.u32 %e, %one, %zero;\n"
def bto(r): return f" subc.u32 %{r}, %zero, %zero;\n"

ONES = " mov.u64 %x, 0xffffffffffffffff; mov.u64 %y, 1;\n"
# Instructions that do not belong to 9.7.2, with carries and borrows of their own inside.
MIX = (" sub.u64 %z, %y, %x;\n mul.wide.u32 %z, %max, %max;\n mad.lo.u32 %f, %max, %max, %max;\n"
       " mul.hi.u32 %f, %max, %max;\n sub.u32 %f, %zero, %one;\n")
CMP = " setp.lt.u32 %q, %one, %max;\n selp.u32 %f, %max, %one, %q;\n setp.eq.u32 %q, %one, 0;\n"
SHIFT = " shl.b64 %z, %x, 1;\n shr.u64 %z, %x, 63;\n cvt.u64.u32 %z, %max;\n cvt.u32.u64 %f, %x;\n"
EXAMPLE = (" mov.u32 %f, 2;\n @{g} sub.cc.u32 %a, %zero, %one;\n @{g} subc.cc.u32 %b, %zero, %zero;\n"
           " @{g} subc.cc.u32 %c, %zero, %zero;\n @{g} subc.u32 %d, %f, %zero;\n")

# name -> body
TESTS = {
  "sub: 64-bit sub between": ONES + SETB1 + " sub.u64 %z, %y, %x;\n" + bto("a") + SETB0 +
                             " sub.u64 %z, %x, %y;\n" + bto("b"),
  "sub: sub, mul and mad between": ONES + SETB1 + MIX + bto("a") + SETB0 + MIX + bto("b"),
  "sub: setp and selp between": SETB1 + CMP + bto("a") + SETB0 + CMP + bto("b"),
  "sub: shifts and cvt between": ONES + SETB1 + SHIFT + bto("a") + SETB0 + SHIFT + bto("b"),
  "sub: branch not taken": SETB1 + " @%q bra l;\n mov.u32 %f, 1;\nl:\n" + bto("a") + SETB0 +
                           " @%q bra m;\n mov.u32 %f, 2;\nm:\n" + bto("b"),
  "subc.cc guard false keeps": SETB1 + " @%q subc.cc.u32 %e, %max, %zero;\n" + bto("a") + SETB0 +
                               " @%q subc.cc.u32 %e, %zero, %max;\n" + bto("b"),
  "sub.cc section example": EXAMPLE.format(g="%p"),
  "sub.cc section example, guard false": EXAMPLE.format(g="%q"),
}

# What an RTX 5090 gave: %a, %b, %c and %d at the end.
EXPECTED = {
  'sub: 64-bit sub between': [0xffffffff, 0x0, 0xdead, 0xdead],
  'sub: sub, mul and mad between': [0xffffffff, 0x0, 0xdead, 0xdead],
  'sub: setp and selp between': [0xffffffff, 0x0, 0xdead, 0xdead],
  'sub: shifts and cvt between': [0xffffffff, 0x0, 0xdead, 0xdead],
  'sub: branch not taken': [0xffffffff, 0x0, 0xdead, 0xdead],
  'subc.cc guard false keeps': [0xffffffff, 0x0, 0xdead, 0xdead],
  'sub.cc section example': [0xffffffff, 0xffffffff, 0xffffffff, 0x1],
  'sub.cc section example, guard false': [0xdead, 0xdead, 0xdead, 0xdead],
}

def run(name):
    src, image = os.path.join(TMP, "b.ptx"), os.path.join(TMP, "b.o")
    open(src, "w").write(HEAD + TESTS[name] + TAIL)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    out = subprocess.run([RUN, image, "k", "00", "64", "1", "1", "1", "1", "1", "1"],
                         capture_output=True, text=True, timeout=20, check=True).stdout
    return list(struct.unpack_from("<4I", bytes(int(x, 16) for x in out.split()), 0))

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name in TESTS:
        got = run(name)
        if "--record" in sys.argv:
            print(f"  {name!r}: [" + ", ".join(hex(v) for v in got) + "],")
        elif got == EXPECTED.get(name): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got " + " ".join(hex(v) for v in got)); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
