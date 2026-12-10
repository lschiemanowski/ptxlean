#!/usr/bin/env python3
"""`fma.oob` in half precision on the device: an observation, not the model (PTX ISA 9.7.4.4).

"`fma.oob.{f16, f16x2, bf16, bf16x2}` clamps the result to 0 if either of the operands is
OOB NaN (defined under Tensors) value", and 5.5.3.3 calls that "a special NaN called
OOB-NaN" without an encoding. The model refuses the forms (`FmaHalf.lean`). This sweep says
which bits the device treats as the OOB-NaN, for the unit that defines them later: for
`fma.rn.oob.f16`, `fma.rn.oob.relu.f16`, `fma.rn.oob.bf16` and `fma.rn.oob.relu.bf16`, each
of the 2^16 values as `a`, as `b` and as `c`, with 1 as the other two (12 x 65,536 results),
on the local GPU with the module assembled by `ptxas -O0`. A result is compared with the
same form without `.oob` (the exact reference of `fma-half.py`, a NaN as `0x7fff`), and the
values where they differ are listed.

What it checks, the reading of 2026-12-10 (CUDA 13.2, RTX 5090): the result differs from the
form without `.oob` exactly where `a` or `b` is `0x7ff7` or `0xfff7`, and is `+0` there; in
position `c` it differs nowhere, so `c = 0x7ff7` and `c = 0xfff7` give the NaN `0x7fff`,
although the text says "either of the operands" (an observation; it is to be a deviation
once the forms are defined); every other NaN input gives `0x7fff`.

Run by hand, not by the gate (it is a sweep, and the forms are not defined):

  scripts/gpu.sh python3 scripts/probes/fma-half-oob.py     exit status 1 where the reading differs
"""
import importlib.util, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
_spec = importlib.util.spec_from_file_location("fma_half_probe", os.path.join(HERE, "fma-half.py"))
fh = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fh)

SWEEPS = [(t, rl, pos) for t in ("f16", "bf16") for rl in (False, True) for pos in "abc"]
OOB = {0x7ff7, 0xfff7}


def kernel():
    lines = [".version 9.2", ".target sm_120", ".address_size 64", ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %p64; .reg .u32 %i; .reg .b16 %x, %one, %d; .reg .pred %lt;",
             " ld.param.u64 %buf, [pbuf];"]
    for n, (t, rl, pos) in enumerate(SWEEPS):
        one = fh.num(fh.elem(t), 1)
        ops = ["%one"] * 3
        ops["abc".index(pos)] = "%x"
        lines += [f" mov.b16 %one, {one};", " mov.u32 %i, 0;", f"L{n}:", " cvt.u16.u32 %x, %i;",
                  f" fma.rn.oob{'.relu' if rl else ''}.{t} %d, {', '.join(ops)};",
                  f" mul.wide.u32 %p64, %i, 2; add.u64 %p64, %p64, %buf; st.global.b16 [%p64+{n * 131072}], %d;",
                  " add.u32 %i, %i, 1;", " setp.lt.u32 %lt, %i, 65536;", f" @%lt bra L{n};"]
    return "\n".join(lines + [" ret;", "}"]) + "\n"


def main():
    src, image, runner = (os.path.join(TMP, x) for x in ("oob.ptx", "oob.o", "kernelrun"))
    open(src, "w").write(kernel())
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    out = subprocess.run([runner, image, "k", "00", str(len(SWEEPS) * 131072), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in out.split())
    fail = 0
    for n, (t, rl, pos) in enumerate(SWEEPS):
        f = fh.elem(t)
        one = fh.num(f, 1)
        got = [data[n * 131072 + 2 * i] | (data[n * 131072 + 2 * i + 1] << 8) for i in range(65536)]
        differ, nans = {}, {}
        for x in range(65536):
            ops = [one, one, one]
            ops["abc".index(pos)] = x
            plain = fh.elem_bits(f, False, False, rl, *ops)
            plain = 0x7fff if plain is None else plain
            if got[x] != plain:
                differ[x] = got[x]
            elif fh.is_nan(f, x):
                nans[got[x]] = nans.get(got[x], 0) + 1
        want = {v: 0 for v in OOB} if pos in "ab" else {}
        form = f"fma.rn.oob{'.relu' if rl else ''}.{t}, the value as {pos}"
        if differ == want:
            print(f"ok    {form}: differs from the form without .oob at "
                  f"{', '.join(f'{v:#06x} (gives {d:#06x})' for v, d in sorted(differ.items())) or 'no value'}; "
                  f"the other NaN inputs give {', '.join(f'{b:#06x} {c} times' for b, c in sorted(nans.items()))}"
                  + (f"; {0x7ff7:#06x} gives {got[0x7ff7]:#06x} and {0xfff7:#06x} gives {got[0xfff7]:#06x}"
                     if pos == "c" else ""))
        else:
            print(f"FAIL  {form}: differs at {[(hex(v), hex(d)) for v, d in sorted(differ.items())][:20]}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
