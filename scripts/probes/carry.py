#!/usr/bin/env python3
"""What does the carry flag do on the device?

`add.cc` writes the carry out of a sum to the carry flag of the condition code register,
`addc` adds the flag, and `addc.cc` does both (PTX ISA 9.7.2). "No other instructions
access the condition code [...]. The condition code register is not preserved across
calls". This runs kernels of one thread on the local GPU, assembled by `ptxas -O0`, and
compares what comes out with what was observed on 2026-12-01 (RTX 5090, CUDA 13.2). What
the model takes from it is in `PTXLean/Instructions/Addc.lean` and `Subc.lean`; the
kernels are computed by the model too, in `Tests/Instructions/Addc.lean` and `Subc.lean`,
under the same names.

Every kernel begins with `%one` = 1, `%zero` = 0, `%max` = 0xffffffff, `%p` true and `%q`
false, and `%a` to `%d` = 0xdead. `SET1` is `add.cc.u32 %e, %max, %one`, which leaves the
carry 1, `SET0` is `add.cc.u32 %e, %one, %one`, which leaves it 0, and `addc.u32 r, %zero,
%zero` puts the carry in `r`. Shown are `%a` to `%d` at the end.

As the spec says, and as the model has it:

* `carry in`: `addc` adds the carry `add.cc` left;
* `addc.cc chain`: `0xffffffff + 0 + 1` is 0 with a carry, which the next `addc.cc` adds and
  clears;
* `other instructions between`: a `mov` and an `add` leave the carry;
* `guard false keeps carry`: an `add.cc` whose guard fails does not write it;
* `addc without .cc keeps`: it reads the carry and leaves it, also where its own sum has a
  carry out;
* `across a branch`, `u64`, `signed`.

Where the model says less than the device does:

* `never written`: a carry no instruction has written reads as 0. In the model it has no
  value, and reading it is undefined behaviour;
* `after a call`: the carry survives a call. The spec says it is "not preserved across
  calls", and in the model it has no value then.

`sub.cc` and `subc` (`PTXLean/Instructions/Subc.lean`, `Tests/Instructions/Subc.lean`;
observed 2026-12-02). `SETB1` is `sub.cc.u32 %e, %zero, %one`, which borrows, `SETB0` is
`sub.cc.u32 %e, %one, %zero`, which does not, and `subc.u32 r, %zero, %zero` puts the
borrow in `r` as 0xffffffff or 0. As the spec says, and as the model has it:

* `borrow in`, `subc.cc chain`, `sub.cc then subc`, `sub: values`: `subc` takes away the
  borrow `sub.cc` left (`5 - 0` after a borrow is 4, and `0 - 1` in 96 bits is all ones);
* `sub: other instructions between`, `sub: guard false keeps`, `subc without .cc keeps`,
  `sub: across a branch`, `sub: u64`, `sub: signed`: as for the additions.

Where the two kinds meet, the device does not do what the formulas of the spec give
(`docs/deviations.md`, D15), and the model gives such a read no meaning:

* `sub.cc then addc`, `add.cc then subc`: after `0 - 1` `addc` adds 0 and after `1 - 0`
  it adds 1, and after `add.cc` with a carry `subc` of 0 and 0 gives 0. The device keeps
  the flag of a subtraction the other way round from the borrow of the spec's formula
  (`d = a - (b + CC.CF)`).

And where the model says less than the device does:

* `sub: never written`: a flag no instruction has written reads as a borrow for `subc`
  (and as no carry for `addc`, above): one bit, 0, read the two ways;
* `sub: after a call`: the flag survives a call.

  carry.py            compare with the recorded observations; exit status 1 on a difference
  carry.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.0
.target sm_80
.address_size 64
{funcs}
.visible .entry k(.param .u64 pbuf) {{
 .reg .u64 %buf, %x, %y, %z; .reg .u32 %a, %b, %c, %d, %e, %f, %one, %zero, %max; .reg .pred %p, %q;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %one, 1; mov.u32 %zero, 0; mov.u32 %max, 0xffffffff;
 setp.eq.u32 %p, %one, 1; setp.eq.u32 %q, %one, 0;
 mov.u32 %a, 0xdead; mov.u32 %b, 0xdead; mov.u32 %c, 0xdead; mov.u32 %d, 0xdead;
"""
TAIL = (" st.global.u32 [%buf], %a; st.global.u32 [%buf+4], %b; st.global.u32 [%buf+8], %c;"
        " st.global.u32 [%buf+12], %d;\n ret;\n}\n")
NOP = ".func nop() { ret; }\n"
SET1 = " add.cc.u32 %e, %max, %one;\n"
SET0 = " add.cc.u32 %e, %one, %one;\n"
def to(r): return f" addc.u32 %{r}, %zero, %zero;\n"
SETB1 = " sub.cc.u32 %e, %zero, %one;\n"
SETB0 = " sub.cc.u32 %e, %one, %zero;\n"
def bto(r): return f" subc.u32 %{r}, %zero, %zero;\n"

# name -> (functions, body)
TESTS = {
  "carry in": ("", SET1 + to("a") + SET0 + to("b")),
  "addc.cc chain": ("", SET1 + " addc.cc.u32 %a, %max, %zero;\n addc.cc.u32 %b, %zero, %zero;\n" + to("c")),
  "other instructions between": ("", SET1 + " mov.u32 %f, %max;\n add.u32 %f, %f, %one;\n" + to("a")),
  "guard false keeps carry": ("", SET1 + " @%q add.cc.u32 %e, %one, %one;\n" + to("a") + SET0 +
                              " @%q add.cc.u32 %e, %max, %one;\n" + to("b")),
  "addc without .cc keeps": ("", SET1 + to("a") + to("b") + SET0 + " addc.u32 %c, %max, %max;\n" + to("d")),
  "across a branch": ("", SET1 + " @%p bra l;\n mov.u32 %f, 1;\nl:\n" + to("a")),
  "u64": ("", " mov.u64 %x, 0xffffffffffffffff; mov.u64 %y, 1;\n add.cc.u64 %z, %x, %y;\n" + to("a")),
  "signed": ("", " add.cc.s32 %e, %max, %one;\n addc.s32 %a, %zero, %zero;\n"),
  "never written": ("", to("a")),
  "after a call": (NOP, SET1 + " call nop;\n" + to("a")),
  "sub.cc then addc": ("", " sub.cc.u32 %e, %zero, %one;\n" + to("a") + " sub.cc.u32 %e, %one, %zero;\n" + to("b")),
  "add.cc then subc": ("", SET1 + " subc.u32 %a, %zero, %zero;\n" + SET0 + " subc.u32 %b, %zero, %zero;\n"),
  "sub.cc then subc": ("", " mov.u32 %f, 5;\n sub.cc.u32 %e, %zero, %one;\n subc.u32 %a, %f, %zero;\n"
                           " sub.cc.u32 %e, %one, %zero;\n subc.u32 %b, %f, %zero;\n"),
  "subc.cc chain": ("", " sub.cc.u32 %a, %zero, %one;\n subc.cc.u32 %b, %zero, %zero;\n subc.u32 %c, %zero, %zero;\n"),
  "borrow in": ("", SETB1 + bto("a") + SETB0 + bto("b")),
  "sub: other instructions between": ("", SETB1 + " mov.u32 %f, %max;\n add.u32 %f, %f, %one;\n" + bto("a")),
  "sub: guard false keeps": ("", SETB1 + " @%q sub.cc.u32 %e, %one, %zero;\n" + bto("a") + SETB0 +
                             " @%q sub.cc.u32 %e, %zero, %one;\n" + bto("b")),
  "subc without .cc keeps": ("", SETB1 + bto("a") + bto("b") + SETB0 + " subc.u32 %c, %zero, %max;\n" + bto("d")),
  "sub: across a branch": ("", SETB1 + " @%p bra l;\n mov.u32 %f, 1;\nl:\n" + bto("a")),
  "sub: u64": ("", " mov.u64 %x, 0; mov.u64 %y, 1;\n sub.cc.u64 %z, %x, %y;\n" + bto("a")),
  "sub: signed": ("", " sub.cc.s32 %e, %zero, %one;\n subc.s32 %a, %zero, %zero;\n"),
  "sub: values": ("", " mov.u32 %f, 5;\n sub.cc.u32 %a, %f, 7;\n subc.cc.u32 %b, %max, %max;\n subc.u32 %c, %f, %zero;\n"),
  "sub: never written": ("", bto("a")),
  "sub: after a call": (NOP, SETB1 + " call nop;\n" + bto("a")),
}

# What an RTX 5090 gave: %a, %b, %c and %d at the end.
EXPECTED = {
  'carry in': [0x1, 0x0, 0xdead, 0xdead],
  'addc.cc chain': [0x0, 0x1, 0x0, 0xdead],
  'other instructions between': [0x1, 0xdead, 0xdead, 0xdead],
  'guard false keeps carry': [0x1, 0x0, 0xdead, 0xdead],
  'addc without .cc keeps': [0x1, 0x1, 0xfffffffe, 0x0],
  'across a branch': [0x1, 0xdead, 0xdead, 0xdead],
  'u64': [0x1, 0xdead, 0xdead, 0xdead],
  'signed': [0x1, 0xdead, 0xdead, 0xdead],
  'never written': [0x0, 0xdead, 0xdead, 0xdead],
  'after a call': [0x1, 0xdead, 0xdead, 0xdead],
  'sub.cc then addc': [0x0, 0x1, 0xdead, 0xdead],
  'add.cc then subc': [0x0, 0xffffffff, 0xdead, 0xdead],
  'sub.cc then subc': [0x4, 0x5, 0xdead, 0xdead],
  'subc.cc chain': [0xffffffff, 0xffffffff, 0xffffffff, 0xdead],
  'borrow in': [0xffffffff, 0x0, 0xdead, 0xdead],
  'sub: other instructions between': [0xffffffff, 0xdead, 0xdead, 0xdead],
  'sub: guard false keeps': [0xffffffff, 0x0, 0xdead, 0xdead],
  'subc without .cc keeps': [0xffffffff, 0xffffffff, 0x1, 0x0],
  'sub: across a branch': [0xffffffff, 0xdead, 0xdead, 0xdead],
  'sub: u64': [0xffffffff, 0xdead, 0xdead, 0xdead],
  'sub: signed': [0xffffffff, 0xdead, 0xdead, 0xdead],
  'sub: values': [0xfffffffe, 0xffffffff, 0x4, 0xdead],
  'sub: never written': [0xffffffff, 0xdead, 0xdead, 0xdead],
  'sub: after a call': [0xffffffff, 0xdead, 0xdead, 0xdead],
}

def run(name):
    funcs, body = TESTS[name]
    src, image = os.path.join(TMP, "c.ptx"), os.path.join(TMP, "c.o")
    open(src, "w").write(HEAD.format(funcs=funcs) + body + TAIL)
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
