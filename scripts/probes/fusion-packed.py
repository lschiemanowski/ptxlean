#!/usr/bin/env python3
"""How does `ptxas` fuse a multiplication and an addition of a packed half-precision type?

"`mul`/`add` sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions on the target device" (PTX ISA 9.7.4.1, for `.f16`,
`.f16x2`, `.bf16` and `.bf16x2`). This runs 24 small programs on the local GPU, each
assembled by `ptxas` at `-O0` and at `-O3`, and compares what comes out with what was
observed on 2026-12-01 (RTX 5090, CUDA 13.2). In 23 of them a fused and an unfused result
differ, in each element, with different operands in the two elements; `f16x2-tiny` is the
one in which they do not: its products are exact, and it shows what `.ftz` changes in the
three programs before it.

What the observations say, and what the model takes from them (`docs/design.md`, 8.6;
`Exact` in `PTXLean/Core/Float/Value.lean`; `fusedSum` in `PTXLean/Instructions/Floats.lean`):

* with the optimizer on, both elements are fused, each with its own product, for
  `.f16x2` and for `.bf16x2`, with the product as first or as second source, and through a
  `mov.b32`. So a register component holds one exact value for each element;
* a rounding modifier on either instruction prevents it, and with `-O0` nothing is fused;
* `.sat` on the multiplication prevents it, and so does `.ftz` on one of the two only;
  with `.ftz` on both, the fused sum uses the exact product as it is, also where a
  `mul.ftz` on its own gives zero. That is all as in single precision
  (`scripts/probes/fusion.py`);
* the scalar types `.f16` and `.bf16` are fused in the same way;
* in a loop of three rounds whose product is also the operand of the next round, the pair
  is fused in the last round only (`f16-loop`): the assembler unrolls the loop, and in the
  first two copies the product has another use. So one instruction is fused in some of
  its executions and not in others. The single-precision instructions do the same. So
  the model makes the choice each time the instruction runs (`docs/design.md`, 8.6);
* an element is not fused on its own: a scalar product that was packed with another value
  (`mov.b32 p, {h0, h1}`) is added as its rounded bits, also where one element has its
  product on the left and the other on the right. So the choice is one for the
  instruction, the same for every element;
* a packed product that is taken apart (`mov.b32 {h0, h1}, m`) and put together again in
  the same order is fused as before; put together with the halves swapped it is not, and
  a scalar `add.f16` of one of the halves is not fused either. So the assembler follows
  the whole value through a pair of moves that changes nothing, and not an element. No
  `mov` that packs or unpacks is defined in the model yet (`docs/design.md`, 8.6);
* the products of a `mul.f16x2` are not used by an `add.bf16x2`, which reads the same bits
  as other numbers. So the mark of an exact value names the type, not its width;
* of two packed products, the first source is the one fused, in both elements.

The half-precision operands: element 0 is `(1 + 2^-10) * (1 + 5 * 2^-10)`, which rounds to
`1 + 6 * 2^-10`, plus `-(1 + 6 * 2^-10)`: 0 if the product is rounded first, `5 * 2^-20`
(`0x0050`) if fused. Element 1 is `(1 + 3 * 2^-10) * (1 + 2^-10) - (1 + 4 * 2^-10)`: 0 or
`3 * 2^-20` (`0x0030`). The `.bf16` operands are the same with `2^-7` for `2^-10`: fused
`5 * 2^-14` (`0x39a0`) and `3 * 2^-14` (`0x3940`).

  fusion-packed.py            compare with the recorded observations; exit status 1 on a difference
  fusion-packed.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
ARCH = os.environ.get("PROBE_ARCH", "sm_120")
TMP = tempfile.mkdtemp()

# The buffer: half-precision a 0, b 4, c 8, c with its halves swapped 12; bf16 a 16, b 20,
# c 24; the operands for `.ftz` a 32 (also their c), b 36; results from 48.
INPUT = struct.pack("<12I", 0x3c033c01, 0x3c013c05, 0xbc04bc06, 0xbc06bc04,
                    0x3f833f81, 0x3f813f85, 0xbf84bf86, 0, 0x08000400, 0x34003800, 0, 0)
OUT = 48

def pair(t, mul="", add="", swap=False, off=0):
    srcs = "%c, %m" if swap else "%m, %c"
    return [f"ld.global.b32 %a, [%buf+{off}]; ld.global.b32 %b, [%buf+{off + 4}]; "
            f"ld.global.b32 %c, [%buf+{off + 8}];",
            f"mul{mul}.{t} %m, %a, %b;", f"add{add}.{t} %d, {srcs};"]

def tiny(mul="", add=""):
    """The operands for `.ftz`: products below the smallest normal number, added to `a`."""
    return ["ld.global.b32 %a, [%buf+32]; ld.global.b32 %b, [%buf+36];",
            f"mul{mul}.f16x2 %m, %a, %b;", f"add{add}.f16x2 %d, %m, %a;"]

def scalar(t, off):
    return [f"ld.global.b16 %ha, [%buf+{off}]; ld.global.b16 %hb, [%buf+{off + 4}]; "
            f"ld.global.b16 %hc, [%buf+{off + 8}];",
            f"mul.{t} %hm, %ha, %hb;", f"add.{t} %hn, %hm, %hc;", "mov.b32 %d, {%hn, %hn};"]

HALVES = ["ld.global.b16 %ha, [%buf+0]; ld.global.b16 %hb, [%buf+4]; ld.global.b16 %hc, [%buf+8];",
          "mul.f16 %hm, %ha, %hb;"]

# name, instructions that leave the result in %d, observed with -O0, observed with -O3
TESTS = [
    ("f16x2",              pair("f16x2"),                                    0x00000000, 0x00300050),
    ("f16x2-mul-rn",       pair("f16x2", mul=".rn"),                         0x00000000, 0x00000000),
    ("f16x2-add-rn",       pair("f16x2", add=".rn"),                         0x00000000, 0x00000000),
    ("f16x2-second",       pair("f16x2", swap=True),                         0x00000000, 0x00300050),
    ("f16x2-mov",          pair("f16x2")[:2] + ["mov.b32 %q, %m;", "add.f16x2 %d, %q, %c;"],
                                                                             0x00000000, 0x00300050),
    # m = a * b and m2 = a * c. Not fused: `-2^-10` and `-3 * 2^-10`. Fused on the left,
    # `a * b + round(a * c)`: `0x93f6` and `0x99fe`, which is what comes out. On the right
    # it would be `0x9406` in element 0.
    ("f16x2-two-products", pair("f16x2")[:2] + ["mul.f16x2 %m2, %a, %c;", "add.f16x2 %d, %m, %m2;"],
                                                                             0x9a009400, 0x99fe93f6),
    # The bits of the f16 products, added as bf16 numbers: `x + (-x)`, which is 0. An
    # exact f16 product in place of `x` would give something else.
    ("f16x2-as-bf16x2",    pair("f16x2")[:2] + ["add.bf16x2 %d, %m, %c;"],   0x00000000, 0x00000000),
    # A scalar product packed into element 0, beside -(1 + 6 * 2^-10) in element 1.
    ("f16-packed",         pair("f16x2")[:1] + HALVES + ["mov.b32 %p, {%hm, %hc};", "add.f16x2 %d, %p, %c;"],
                                                                             0xc0050000, 0xc0050000),
    # A scalar product on the left in element 0 and on the right in element 1.
    ("f16-packed-sides",   HALVES + ["mul.f16 %hn, %ha, %hb;", "mov.b32 %p, {%hm, %hc};",
                                     "mov.b32 %q, {%hc, %hn};", "add.f16x2 %d, %p, %q;"],
                                                                             0x00000000, 0x00000000),
    # The packed product taken apart and put together again: in the same order, with the
    # halves swapped (and `c` swapped the same way), and one half added as a scalar.
    ("f16x2-unpack-repack", pair("f16x2")[:2] + ["mov.b32 {%ha, %hb}, %m;", "mov.b32 %p, {%ha, %hb};",
                                                 "add.f16x2 %d, %p, %c;"],   0x00000000, 0x00300050),
    ("f16x2-unpack-swap",  pair("f16x2")[:2] + ["mov.b32 {%ha, %hb}, %m;", "mov.b32 %p, {%hb, %ha};",
                                                "ld.global.b32 %c, [%buf+12];", "add.f16x2 %d, %p, %c;"],
                                                                             0x00000000, 0x00000000),
    ("f16x2-unpack-scalar", pair("f16x2")[:2] + ["mov.b32 {%ha, %hb}, %m;", "ld.global.b16 %hc, [%buf+8];",
                                                 "add.f16 %hn, %ha, %hc;",
                                                 "mov.b32 %d, {%hn, %hn};"], 0x00000000, 0x00000000),
    # `.sat` on the multiplication: not fused, as in single precision.
    ("f16x2-mul-sat",      pair("f16x2", mul=".sat"),                        0x9c009e00, 0x9c009e00),
    # `.ftz`. Element 0 is `2^-14 * 1/2 + 2^-14`, element 1 `2^-13 * 1/4 + 2^-13`: the
    # products are below the smallest normal number. Fused, the exact product is used as
    # it is (`0x0600`, `0x0900`); not fused, the product was flushed to zero first.
    ("f16x2-ftz",          tiny(mul=".ftz", add=".ftz"),                     0x08000400, 0x09000600),
    ("f16x2-ftz-mul-only", tiny(mul=".ftz"),                                 0x08000400, 0x08000400),
    ("f16x2-ftz-add-only", tiny(add=".ftz"),                                 0x08000400, 0x08000400),
    ("f16x2-tiny",         tiny(),                                           0x09000600, 0x09000600),
    # The scalar types; the result is shown in both halves.
    ("f16-scalar",         scalar("f16", 0),                                 0x00000000, 0x00500050),
    ("bf16-scalar",        scalar("bf16", 16),                               0x00000000, 0x39a039a0),
    # A loop of three rounds: `b = b * b`, added to `-(b * b)` rounded. Not fused the sum
    # is 0 in every round; fused it is what rounding lost, `2^-20`, `2^-18` and `2^-16`.
    # Shown are the second round (low half) and the third.
    ("f16-loop",           ["ld.global.b16 %hb, [%buf+0]; mov.b16 %hn, 0; mov.u32 %cnt, 3;",
                            "loop:", "mov.b16 %hc, %hn;", "mov.b16 %ha, 48128;",
                            "mul.rn.f16 %ha, %hb, %ha;", "mul.rn.f16 %ha, %hb, %ha;",
                            "mul.f16 %hb, %hb, %hb;", "add.f16 %hn, %hb, %ha;",
                            "add.u32 %cnt, %cnt, -1;", "setp.ne.u32 %lp, %cnt, 0;", "@%lp bra loop;",
                            "mov.b32 %d, {%hc, %hn};"],                      0x00000000, 0x01000000),
    ("bf16x2",             pair("bf16x2", off=16),                           0x00000000, 0x394039a0),
    ("bf16x2-mul-rn",      pair("bf16x2", mul=".rn", off=16),                0x00000000, 0x00000000),
    ("bf16x2-add-rn",      pair("bf16x2", add=".rn", off=16),                0x00000000, 0x00000000),
    ("bf16x2-second",      pair("bf16x2", swap=True, off=16),                0x00000000, 0x394039a0),
]

def kernel():
    lines = [".version 7.8", ".target sm_90", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {", " .reg .u64 %buf;",
             " .reg .b32 %a, %b, %c, %m, %m2, %d, %p, %q;",
             " .reg .b16 %ha, %hb, %hc, %hm, %hn;", " .reg .u32 %cnt; .reg .pred %lp;",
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
            print(f"FAIL  {name}: -O0 0x{g0:08x} (expected 0x{o0:08x}), -O3 0x{g3:08x} (expected 0x{o3:08x})")
            fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
