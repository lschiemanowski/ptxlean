#!/usr/bin/env python3
"""Does `ptxas` fuse a half-precision multiplication and a later `sub`, and on which side?

"`mul`/`sub` sequences with no rounding modifiers may be optimized to use fused-multiply-add
instructions on the target device" (PTX ISA 9.7.4.2, for `.f16`, `.f16x2`, `.bf16` and
`.bf16x2`). This runs small programs on the local GPU, each assembled by `ptxas` at `-O0`
and at `-O3`, and compares what comes out with what was observed (RTX 5090, CUDA 13.2,
2026-12-09). The model is of `-O0` (`docs/design.md`, 9.1), where nothing may be fused;
what `-O3` does is an observation, of which the model takes that the assembler can fuse a
`sub` on either side, one choice for both elements (`fusedDiff`,
`PTXLean/Instructions/SubHalf.lean`), as it does for `add` (`scripts/probes/fusion-packed.py`).

The operands are those of `fusion-packed.py`. In half precision element 0 is
`m = (1 + 2^-10) * (1 + 5 * 2^-10)`, which rounds to `c = 1 + 6 * 2^-10`, and element 1
`(1 + 3 * 2^-10) * (1 + 2^-10)`, which rounds to `c = 1 + 4 * 2^-10`. So `m - c` is `+0` in
each element if the product is rounded first and what rounding lost if it is fused:
`5 * 2^-20` (`0x0050`) and `3 * 2^-20` (`0x0030`); `c - m` is `+0` or the negative of that
(`0x8050`, `0x8030`). The `.bf16` operands are the same with `2^-7` for `2^-10`: fused
`5 * 2^-14` (`0x39a0`) and `3 * 2^-14` (`0x3940`). So every program but those named below has
a fused and an unfused result that differ, in each element and on either side.

`.ftz`: element 0 is `2^-14 * 1/2` and `2^-14` (`0x0400`), element 1 `2^-13 * 1/4` and
`2^-13` (`0x0800`): the products are below the smallest normal number, and a `mul.ftz` on its
own flushes them to zero. `m - a`: not fused `-a` (`0x88008400`); fused the exact product
less `a`, `-2^-15` in element 0, flushed to `-0` by `.ftz`, and `-3 * 2^-15` in element 1
(`0x86008000`). `a - m`: not fused `a` (`0x08000400`); fused `+0` and `3 * 2^-15`
(`0x06000000`). In `f16x2-tiny` neither has `.ftz`: the products are exact, and the two
results are the same.

What was observed (24 programs; in 22 a fused and an unfused result differ, and in two they
do not: `f16x2-tiny`, and `f16x2-right-sub-sat`, where the fused result is negative and
`.sat` makes it `+0`, as the unfused one is):

* with `-O0` nothing is fused, in any program;
* with `-O3` a `mul` and a later `sub` without a rounding modifier are fused, the product on
  the left (`m - c`) and on the right (`c - m`), in both elements, for the four types, and
  through a `mov.b32`;
* not with `.rn` on either instruction, not with `.sat` on the `mul`, and not with `.ftz` on
  one of the two only; with `.ftz` on both, the fused difference uses the exact product as
  it is, though a `mul.ftz` on its own gives zero, and the result is then flushed;
* `.sat` on the `sub` does not prevent it (`f16x2-sub-sat`);
* the products of a `mul.f16x2` are not used by a `sub.bf16x2`, which reads the same bits as
  other numbers (`x - x` is `+0`).

All of that is what `fusion-packed.py` found for `add`.

  sub-half-fusion.py           compare with the recorded observations; exit status 1 on a difference
  sub-half-fusion.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
ARCH = os.environ.get("PROBE_ARCH", "sm_120")
TMP = tempfile.mkdtemp()

# The buffer: half-precision a 0, b 4, c (the rounded products) 8; bf16 a 16, b 20, c 24;
# the operands for `.ftz` a 32, b 36; results from 48.
INPUT = struct.pack("<12I", 0x3c033c01, 0x3c013c05, 0x3c043c06, 0,
                    0x3f833f81, 0x3f813f85, 0x3f843f86, 0, 0x08000400, 0x34003800, 0, 0)
OUT = 48


def pair(t, mul="", sub="", right=False, off=0):
    """`m = a * b`, then `d = m - c`, or `d = c - m` (`right`)."""
    srcs = "%c, %m" if right else "%m, %c"
    return [f"ld.global.b32 %a, [%buf+{off}]; ld.global.b32 %b, [%buf+{off + 4}]; "
            f"ld.global.b32 %c, [%buf+{off + 8}];",
            f"mul{mul}.{t} %m, %a, %b;", f"sub{sub}.{t} %d, {srcs};"]


def tiny(mul="", sub="", right=False):
    """The operands for `.ftz`: products below the smallest normal number, and `a`."""
    srcs = "%a, %m" if right else "%m, %a"
    return ["ld.global.b32 %a, [%buf+32]; ld.global.b32 %b, [%buf+36];",
            f"mul{mul}.f16x2 %m, %a, %b;", f"sub{sub}.f16x2 %d, {srcs};"]


def scalar(t, off, right=False):
    srcs = "%hc, %hm" if right else "%hm, %hc"
    return [f"ld.global.b16 %ha, [%buf+{off}]; ld.global.b16 %hb, [%buf+{off + 4}]; "
            f"ld.global.b16 %hc, [%buf+{off + 8}];",
            f"mul.{t} %hm, %ha, %hb;", f"sub.{t} %hn, {srcs};", "mov.b32 %d, {%hn, %hn};"]


# name, instructions that leave the result in %d, observed with -O0, observed with -O3
TESTS = [
    ("f16x2-left",         pair("f16x2"),                                    0x00000000, 0x00300050),
    ("f16x2-right",        pair("f16x2", right=True),                        0x00000000, 0x80308050),
    ("f16x2-mul-rn",       pair("f16x2", mul=".rn"),                         0x00000000, 0x00000000),
    ("f16x2-sub-rn",       pair("f16x2", sub=".rn"),                         0x00000000, 0x00000000),
    ("f16x2-right-mul-rn", pair("f16x2", mul=".rn", right=True),             0x00000000, 0x00000000),
    ("f16x2-right-sub-rn", pair("f16x2", sub=".rn", right=True),             0x00000000, 0x00000000),
    ("f16x2-mov",          pair("f16x2")[:2] + ["mov.b32 %q, %m;", "sub.f16x2 %d, %q, %c;"],
                                                                             0x00000000, 0x00300050),
    # `.sat` on the multiplication; and on the subtraction, where the fused results are
    # within [0, 1] on the left and below 0 on the right.
    ("f16x2-mul-sat",      pair("f16x2", mul=".sat"),                        0x9c009e00, 0x9c009e00),
    ("f16x2-sub-sat",      pair("f16x2", sub=".sat"),                        0x00000000, 0x00300050),
    ("f16x2-right-sub-sat", pair("f16x2", sub=".sat", right=True),           0x00000000, 0x00000000),
    # `.ftz` on both, on one only, on neither.
    ("f16x2-ftz",          tiny(mul=".ftz", sub=".ftz"),                     0x88008400, 0x86008000),
    ("f16x2-ftz-right",    tiny(mul=".ftz", sub=".ftz", right=True),         0x08000400, 0x06000000),
    ("f16x2-ftz-mul-only", tiny(mul=".ftz"),                                 0x88008400, 0x88008400),
    ("f16x2-ftz-sub-only", tiny(sub=".ftz"),                                 0x88008400, 0x88008400),
    ("f16x2-tiny",         tiny(),                                           0x86008200, 0x86008200),
    # The bits of the f16 products, subtracted as bf16 numbers: `x - x`, which is 0. An
    # exact f16 product in place of `x` would give something else.
    ("f16x2-as-bf16x2",    pair("f16x2")[:2] + ["sub.bf16x2 %d, %m, %c;"],   0x00000000, 0x00000000),
    # The scalar types; the result is shown in both halves.
    ("f16-left",           scalar("f16", 0),                                 0x00000000, 0x00500050),
    ("f16-right",          scalar("f16", 0, right=True),                     0x00000000, 0x80508050),
    ("bf16-left",          scalar("bf16", 16),                               0x00000000, 0x39a039a0),
    ("bf16-right",         scalar("bf16", 16, right=True),                   0x00000000, 0xb9a0b9a0),
    ("bf16x2-left",        pair("bf16x2", off=16),                           0x00000000, 0x394039a0),
    ("bf16x2-right",       pair("bf16x2", right=True, off=16),               0x00000000, 0xb940b9a0),
    ("bf16x2-mul-rn",      pair("bf16x2", mul=".rn", off=16),                0x00000000, 0x00000000),
    ("bf16x2-sub-rn",      pair("bf16x2", sub=".rn", right=True, off=16),    0x00000000, 0x00000000),
]


def kernel():
    lines = [".version 7.8", ".target sm_90", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {", " .reg .u64 %buf;",
             " .reg .b32 %a, %b, %c, %m, %d, %q;",
             " .reg .b16 %ha, %hb, %hc, %hm, %hn;",
             " ld.param.u64 %buf, [pbuf];"]
    for i, (_, body, _, _) in enumerate(TESTS):
        lines += [" " + l for l in body] + [f" st.global.b32 [%buf+{OUT + 4 * i}], %d;"]
    return "\n".join(lines + [" ret;", "}"]) + "\n"


def main():
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    src = os.path.join(TMP, "k.ptx")
    open(src, "w").write(kernel())
    size = OUT + 4 * len(TESTS)
    got = {}
    for opt in ["-O0", "-O3"]:
        image = os.path.join(TMP, f"k{opt}.o")
        subprocess.run([f"{CUDA}/bin/ptxas", opt, f"-arch={ARCH}", "-o", image, src], check=True)
        out = subprocess.run([runner, image, "k", INPUT.hex(), str(size), "p:0"],
                             capture_output=True, text=True, check=True).stdout
        data = bytes(int(x, 16) for x in out.split())
        got[opt] = [struct.unpack_from("<I", data, OUT + 4 * i)[0] for i in range(len(TESTS))]
    fail = 0
    for i, (name, _, o0, o3) in enumerate(TESTS):
        g0, g3 = got["-O0"][i], got["-O3"][i]
        if "--record" in sys.argv:
            print(f"    {name:22s} 0x{g0:08x}, 0x{g3:08x}")
        elif (g0, g3) == (o0, o3):
            print(f"ok    {name}")
        else:
            print(f"FAIL  {name}: -O0 0x{g0:08x} (expected {o0 and f'0x{o0:08x}'}), "
                  f"-O3 0x{g3:08x} (expected {o3 and f'0x{o3:08x}'})")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
