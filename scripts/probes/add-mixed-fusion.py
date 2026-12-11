#!/usr/bin/env python3
"""Does `ptxas` fuse a multiplication into a mixed-precision `add` (PTX ISA 9.7.5.1)?

"An add instruction with no rounding modifier defaults to round-to-nearest-even and may be
optimized aggressively by the code optimizer. In particular, mul/add sequences with no
rounding modifiers may be optimized to use fused-multiply-add instructions on the target
device" (9.7.5.1, Notes). The model has the fusion of `Instructions/Floats.lean`: a product
of a `mul` without a rounding modifier stays with its destination, marked with the type of
the `mul` and its `.ftz` (`fusionTag`), and an `add` without a rounding modifier may use a
product with its own mark. This runs small programs on the local GPU, each assembled by
`ptxas` at `-O0` and at `-O3`, and compares what comes out with what was observed on
2026-12-11 (RTX 5090, CUDA 13.2).

The products. `x = 1 + 2^-12` (single): `x * x = 1 + 2^-11 + 2^-24`, which rounds to
`1 + 2^-11`; added to `-1` (a half-precision or `.bf16` operand) that is `2^-11`
(`0x3a000000`) if the product was rounded first, `2^-11 + 2^-24` (`0x3a000400`) if fused.
`1 + 2^-10` in half precision: its square rounds to `1 + 2^-9`; added to the single `-1`
that is `2^-9` (`0x3b000000`), or fused `2^-9 + 2^-20` (`0x3b001000`). `1 + 2^-7` in
`.bf16`: `2^-6` (`0x3c800000`), or fused `2^-6 + 2^-14` (`0x3c808000`).

What was seen, and what the model takes from it (`Instructions/AddMixed.lean`):

* the assembler fuses none of them: not a single-precision product (`mul.f32` without a
  rounding modifier) in the single-precision operand `c`, for `.f16` and for `.bf16`, also
  not through a `mov.b32` or with `.sat`; not a half-precision or `.bf16` product in the
  16-bit operand `a`. With `-O0` and with `-O3` every result is the sum of the rounded
  product. The single-precision `add` beside them (`f32-product-add-f32`) is fused with
  `-O3`, so the operands are such that a fusion would show;
* the section allows a fusion all the same ("may be optimized"), and the model keeps it
  where it is least: a mixed-precision `add` without a rounding modifier may use the exact
  product of a `mul.f32` without `.ftz` in `c` (the mark of `.f32` without `.ftz`), at the
  assembler's choice, as single-precision `add` does; the 16-bit operand is added as its
  bits say. Without the optimizer the choice is 0, and nothing is fused.

  add-mixed-fusion.py            compare with the recorded observations; exit status 1 on a difference
  add-mixed-fusion.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The buffer, in words: x 0; -1 in half precision 4; -1 in `.bf16` 8; 1 + 2^-10 in half
# precision 12; 1 + 2^-7 in `.bf16` 16; -1 in single precision 20; results from 32.
INPUT = struct.pack("<8I", 0x3f800800, 0xbc00, 0xbf80, 0x3c01, 0x3f81, 0xbf800000, 0, 0)
OUT = 32

LOAD = ["ld.global.b32 %x, [%buf+0]; ld.global.b16 %h, [%buf+4]; ld.global.b16 %bh, [%buf+8];",
        "ld.global.b16 %hx, [%buf+12]; ld.global.b16 %bx, [%buf+16]; ld.global.b32 %c, [%buf+20];"]

def single(mul="", add="", narrow="f16", via_mov=False):
    """A single-precision product as `c`."""
    h = "%h" if narrow == "f16" else "%bh"
    m = "%q" if via_mov else "%m"
    return LOAD + [f"mul{mul}.f32 %m, %x, %x;"] + (["mov.b32 %q, %m;"] if via_mov else []) + \
        [f"add{add}.f32.{narrow} %d, {h}, {m};"]

# name, instructions that leave the result in %d, observed with -O0, observed with -O3
TESTS = [
    ("f32-product-as-c",          single(),                          0x3a000000, 0x3a000000),
    ("f32-product-as-c-bf16",     single(narrow="bf16"),             0x3a000000, 0x3a000000),
    ("f32-product-through-mov",   single(via_mov=True),              0x3a000000, 0x3a000000),
    ("f32-product-add-sat",       single(add=".sat"),                0x3a000000, 0x3a000000),
    ("f32-product-add-rn",        single(add=".rn"),                 0x3a000000, 0x3a000000),
    ("f32-product-mul-rn",        single(mul=".rn"),                 0x3a000000, 0x3a000000),
    ("f32-product-mul-ftz",       single(mul=".ftz"),                0x3a000000, 0x3a000000),
    # A 16-bit product as `a`.
    ("f16-product-as-a",          LOAD + ["mul.f16 %hm, %hx, %hx;", "add.f32.f16 %d, %hm, %c;"],
                                                                     0x3b000000, 0x3b000000),
    ("bf16-product-as-a",         LOAD + ["mul.bf16 %hm, %bx, %bx;", "add.f32.bf16 %d, %hm, %c;"],
                                                                     0x3c800000, 0x3c800000),
    # For comparison, single-precision `add`, which 9.7.3.3 fuses.
    ("f32-product-add-f32",       LOAD + ["mul.f32 %m, %x, %x;", "add.f32 %d, %m, %c;"],
                                                                     0x3a000000, 0x3a000400),
]

def kernel():
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {", " .reg .u64 %buf;",
             " .reg .b32 %x, %c, %m, %q, %d;", " .reg .b16 %h, %bh, %hx, %bx, %hm;",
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
        subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
        out = subprocess.run([runner, image, "k", INPUT.hex(), str(size), "p:0"],
                             capture_output=True, text=True, check=True).stdout
        data = bytes(int(x, 16) for x in out.split())
        got[opt] = [struct.unpack_from("<I", data, OUT + 4 * i)[0] for i in range(len(TESTS))]
    fail = 0
    for i, (name, _, o0, o3) in enumerate(TESTS):
        g0, g3 = got["-O0"][i], got["-O3"][i]
        if "--record" in sys.argv:
            print(f"    {name:26s} 0x{g0:08x}, 0x{g3:08x}")
        elif (g0, g3) == (o0, o3):
            print(f"ok    {name}")
        else:
            print(f"FAIL  {name}: -O0 0x{g0:08x} (expected 0x{o0:08x}), -O3 0x{g3:08x} (expected 0x{o3:08x})")
            fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
