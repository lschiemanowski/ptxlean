#!/usr/bin/env python3
"""`nanosleep` on the device (PTX ISA 9.7.21.2).

```
nanosleep.u32 t;
```

"Suspends the thread for a sleep duration approximately close to the delay t, specified in
nanoseconds. t may be a register or an immediate value. The sleep duration is approximated,
but guaranteed to be in the interval [0, 2*t]. The maximum sleep duration is 1 millisecond."
The model has no time: the instruction reads `t` and goes on to the next one, and nothing
else changes. This runs `nanosleep` on the local GPU, the module assembled by `ptxas -O0`,
which is the toolchain the model is of, between instructions whose results are read back,
and compares what the device leaves in the registers and in memory with what the section
says: what was there before the instruction. It measures no time and says nothing of the
sleep.

For each case, in one kernel run by one thread:

* a register `%x` is loaded from memory, `%y` is computed from it, a word of global memory
  is written, and the predicate `%p` is set (it holds);
* the operand is put in place: a register of `.u32`, `.s32` or `.b32` loaded from memory,
  the second component of a `.v2 .u32` register (through a scalar register and a `mov`,
  `docs/deviations.md`, A10, so that the assembler does not know its value), or a
  constant;
* `nanosleep.u32`, without a guard, under a guard that holds (`@%p`, `@!%q`) or under one
  that does not (`@%q`, `@!%p`);
* `%z` is computed from `%x` and `%y`, and the word of memory is loaded back;
* `%x`, `%y`, `%z`, the operand register (or the component and the other component), the
  word loaded back and the predicate are stored.

Each of them must be what it was before the instruction (or, for `%z` and the word, what
it is computed from those). The values of `t` are 0, 1, 42, 1000 and, at the edges of the
section, 1000000 (one millisecond, the longest sleep) and the values above it, 1000001 and
the largest `.u32`, of which the section says only that the sleep is at most one
millisecond; and as constants also the forms `ptxas` takes beyond `.u32`, whose low 32 bits
the instruction has ("converted to the appropriate size", 4.5.1): `-1`, `2^32`, `2^63 - 1`,
`2^64 - 1`, and `WARP_SZ`, `(1+2)`, `0b101`, `017` and `1U`; and the examples of the
section. A case sleeps for at most a millisecond, so the kernel for well under one second.

The same kernel without the `nanosleep` lines is run too, and its buffer must be the same,
byte for byte: the registers and the memory are as without the instruction.

After the device, `ptxas` alone is asked whether it takes the form under versions and
targets from PTX 7.0, where the range of the project starts, and `sm_75` on (`GATE_AT`),
and whether it refuses it for a target below `sm_70` (`REFUSED_AT`): the section says
"introduced in PTX ISA 6.3" and "requires sm_70 or higher".

  nanosleep.py            compare with the spec; exit status 1 on a difference
  nanosleep.py --record   print what the device gives beside what the section says
  nanosleep.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
OP = "nanosleep"

# The longest sleep, in nanoseconds: "The maximum sleep duration is 1 millisecond."
MS = 1000000
VALUES = [0, 1, 42, 1000, MS, MS + 1, 2**32 - 1]


def reg(v, t="u32"): return ("reg", v, t)
def comp(v): return ("comp", v, "u32")
def const(text, bits): return ("const", bits, text)


CASES = []
for v in VALUES:
    for t in ("u32", "s32", "b32"):
        CASES.append((reg(v, t), None))
    CASES.append((comp(v), None))
    CASES.append((const(str(v), v), None))
# Constants beyond `.u32` that `ptxas` takes: their low 32 bits.
for text, val in [("-1", -1), ("4294967296", 2**32), ("0x7fffffffffffffff", 2**63 - 1),
                  ("0xffffffffffffffff", 2**64 - 1), ("WARP_SZ", 32), ("(1+2)", 3),
                  ("0b101", 5), ("017", 15), ("1U", 1)]:
    CASES.append((const(text, val & 0xFFFFFFFF), None))
# Guards: that hold (`@%p`, `@!%q`) and that do not (`@%q`, `@!%p`).
for g in ("@%p", "@!%q", "@%q", "@!%p"):
    for o in (reg(42), reg(MS), comp(1000), const("42", 42), const("1000000", MS)):
        CASES.append((o, g))
# The examples of the section: `nanosleep.u32 r;`, `nanosleep.u32 42;`, `@p nanosleep.u32 r;`.
CASES += [(reg(5), None), (const("42", 42), None), (reg(5), "@%p")]
CASES = list(dict.fromkeys(CASES))


def name(k):
    (kind, v, extra), g = k
    o = {"reg": lambda: f"register .{extra} = {v:#x}",
         "comp": lambda: f"component of .v2 .u32 = {v:#x}",
         "const": lambda: f"constant {extra}"}[kind]()
    return f"{OP}.u32 {o}" + (f" under {g}" if g else "")


# What each case stores: %x, %y, %z, the operand register (or the component), the other
# component, the word of memory loaded back, the predicate %p and %q (as 0 or 1).
SLOTS = 8
X0, Y_ADD, M0, OTHER = 0x10203040, 0x1234, 0xA5A50000, 0x55555555


def spec(i, k):
    """What the section gives: everything as before the instruction."""
    (kind, v, _), _ = k
    x = (X0 + 0x101 * i) & 0xFFFFFFFF
    y = (x + Y_ADD) & 0xFFFFFFFF
    z = (x + y) & 0xFFFFFFFF
    t = v & 0xFFFFFFFF if kind in ("reg", "comp") else 0
    other = OTHER if kind == "comp" else 0
    return [x, y, z, t, other, (M0 + i) & 0xFFFFFFFF, 1, 0]


def kernel(cases, sleep=True):
    """The module: for each case the lines above; without `sleep` the `nanosleep` lines
    are left out and nothing else changes."""
    mem = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 4 * mem.index(v)

    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %x, %y, %z, %m, %o32;",
             " .reg .pred %p, %q;",
             " .reg .u32 %t_u32; .reg .s32 %t_s32; .reg .b32 %t_b32; .reg .v2 .u32 %w;",
             " ld.param.u64 %buf, [pbuf];"]
    body = []
    for i, k in enumerate(cases):
        (kind, v, extra), g = k
        out = f"OUT+{4 * SLOTS * i}"
        body.append(f" // case {i}: {name(k)}")
        body.append(f" ld.global.u32 %one, [%buf+{slot(1)}];")
        body.append(" setp.eq.u32 %p, %one, 1; setp.eq.u32 %q, %one, 0;")
        body.append(f" ld.global.u32 %x, [%buf+{slot((X0 + 0x101 * i) & 0xFFFFFFFF)}];")
        body.append(f" add.u32 %y, %x, {Y_ADD};")
        body.append(f" mov.u32 %m, {(M0 + i) & 0xFFFFFFFF}; st.global.u32 [%buf+{out}+20], %m;")
        if kind == "reg":
            a = f"%t_{extra}"
            body.append(f" ld.global.b32 {a}, [%buf+{slot(v)}];")
        elif kind == "comp":
            a = "%w.y"
            body.append(f" ld.global.b32 %o32, [%buf+{slot(v)}];")
            body.append(f" mov.b32 %w.y, %o32; mov.b32 %w.x, {OTHER};")
        else:
            a = extra
        if sleep:
            body.append(f" {g + ' ' if g else ''}{OP}.u32 {a};")
        body.append(" add.u32 %z, %x, %y;")
        body.append(f" ld.global.u32 %m, [%buf+{out}+20];")
        body.append(f" st.global.u32 [%buf+{out}+0], %x;")
        body.append(f" st.global.u32 [%buf+{out}+4], %y;")
        body.append(f" st.global.u32 [%buf+{out}+8], %z;")
        if kind in ("reg", "comp"):
            body.append(f" mov.b32 %o32, {a}; st.global.u32 [%buf+{out}+12], %o32;")
        if kind == "comp":
            body.append(f" mov.b32 %o32, %w.x; st.global.u32 [%buf+{out}+16], %o32;")
        body.append(f" st.global.u32 [%buf+{out}+20], %m;")
        body.append(f" selp.u32 %o32, 1, 0, %p; st.global.u32 [%buf+{out}+24], %o32;")
        body.append(f" selp.u32 %o32, 1, 0, %q; st.global.u32 [%buf+{out}+28], %o32;")
    base = 4 * (len(mem) + 1)
    base += (-base) % 16
    lines += [l.replace("OUT+", f"{base}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, base


def run(cases, runner, opt, sleep):
    """The buffer the device leaves, from where the results begin."""
    tag = "sleep" if sleep else "plain"
    src, image = os.path.join(TMP, f"{OP}-{tag}.ptx"), os.path.join(TMP, f"{OP}-{tag}.o")
    code, mem, base = kernel(cases, sleep)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = base + 4 * SLOTS * len(cases)
    hexin = b"".join(struct.pack("<I", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return data[base:size], code


# Versions and targets at which `ptxas` is asked the form: "introduced in PTX ISA 6.3",
# "requires sm_70 or higher". It assembles for the target of the module from sm_75 on; it
# assembles for no target below sm_75, but it checks a module that names one, and is then
# told to assemble for sm_120.
GATE_FORMS = ["nanosleep.u32 %r;", "nanosleep.u32 42;"]
GATE_AT = [("7.0", "sm_70"), ("7.0", "sm_75"), ("7.0", "sm_80"), ("7.8", "sm_90"),
           ("8.0", "sm_90a"), ("8.6", "sm_100"), ("9.2", "sm_120"), ("9.2", "sm_120f"),
           ("9.2", "sm_121")]
REFUSED_AT = [("7.0", "sm_60"), ("7.0", "sm_61"), ("7.0", "sm_62")]


def takes(form, version, tgt):
    """Whether `ptxas` takes the form under the version and for the target."""
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target {tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .u32 %r; mov.u32 %r, 5; " + form + " ret; }\n")
    arch = tgt if int(re.sub(r"\D", "", tgt)) >= 75 else "sm_120"
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch={arch}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    return p.returncode == 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    slept, code = run(CASES, runner, opt, True)
    plain, _ = run(CASES, runner, opt, False)
    n = len(re.findall(rf"^\s*(@\S+ )?{OP}\.u32 ", code, re.M))
    fail = 0
    if n != len(CASES):
        print(f"FAIL  the kernel has {n} nanosleep instructions for {len(CASES)} cases")
        fail = 1
    names = set()
    for i, k in enumerate(CASES):
        nm = name(k)
        if nm in names:
            print(f"FAIL  {nm}: the case is there twice")
            fail = 1
        names.add(nm)
        got = list(struct.unpack_from(f"<{SLOTS}I", slept, 4 * SLOTS * i))
        without = list(struct.unpack_from(f"<{SLOTS}I", plain, 4 * SLOTS * i))
        want = spec(i, k)
        if "--record" in sys.argv:
            mark = "" if got == want == without else "   <-- differs"
            print(f"    {nm!r}: {[hex(x) for x in got]}, without it {[hex(x) for x in without]}{mark}")
        elif got == want and got == without:
            print(f"ok    {nm}: registers and memory as before, and as without it")
        else:
            print(f"FAIL  {nm}: the device leaves {[hex(x) for x in got]}, without the "
                  f"instruction {[hex(x) for x in without]}, the section gives {[hex(x) for x in want]}")
            fail = 1
    if slept == plain:
        print(f"ok    the whole buffer of {len(CASES)} cases is the same with and without nanosleep")
    else:
        print("FAIL  the buffer differs with and without nanosleep")
        fail = 1
    for form in GATE_FORMS:
        for v, tgt in GATE_AT:
            if takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, {tgt}: {form} takes it")
            else:
                print(f"FAIL  ptxas, PTX {v}, {tgt}: {form} rejects it, and the section says otherwise")
                fail = 1
        for v, tgt in REFUSED_AT:
            if not takes(form, v, tgt):
                print(f"ok    ptxas, PTX {v}, {tgt}: {form} refuses it (requires sm_70)")
            else:
                print(f"FAIL  ptxas, PTX {v}, {tgt}: {form} takes it, and the section says sm_70 or higher")
                fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
