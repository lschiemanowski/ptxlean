#!/usr/bin/env python3
"""`prefetch` and `prefetchu` on the device (PTX ISA 9.7.10.16).

```
prefetch{.space}.level                    [a];   // .space = { .global, .local }, .level = { .L1, .L2 }
prefetch.global.level::eviction_priority  [a];   // { .L2::evict_last, .L2::evict_normal }
prefetchu.L1                              [a];
prefetch{.tensormap_space}.tensormap      [a];   // .tensormap_space = { .const, .param }
```

The caches are not part of the model's state: a defined form reads the register that holds
the address, if there is one, writes nothing and goes on to the next instruction. This runs
the defined forms on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, between instructions whose results are read back, and compares
what the device leaves in the registers and in memory with what the section gives: what
was there before the instruction. It cannot show the cache, and says nothing of it.

For each case, in one kernel run by one thread:

* `%one` is loaded from memory, the predicates `%p` (it holds) and `%q` (it does not) are
  set from it, `%x` is loaded from memory and `%y` computed from it; a word of global
  memory, one of the `.local` array `l` and one of the `.shared` array `s` are written;
* the address is put in place: the name of a variable of the space the form names (with
  and without an offset of 8), or a register `%a` that holds the address of a variable of
  it, the generic address of a variable of each state space (`cvta`), an address in the
  buffer, or an address of no memory: 0, `2^64 - 1`, `2^44`, and 196608, which is in the
  window of shared memory and is not the address of `s`; with and without an offset of 8;
* the prefetch, without a guard, or under one that holds (`@%p`) or that does not (`@%q`);
* `%z` is computed from `%x` and `%y`, and the three words are loaded back;
* ten words are stored: `%x`, `%y`, `%z`, the two halves of `%a` xor a copy of it made
  before the prefetch, the three words loaded back, `%p` and `%q` as 0 or 1.

Each must be what the section gives: what was there before the instruction, and so 0 for
the halves of `%a` xor its copy. (`%a` itself is not stored: where it is the address of a
variable or of the buffer it is not the same in two launches.) The same kernel without the prefetch lines is run too, and the whole buffer each
run leaves is compared byte for byte, from its first byte to its last: the inputs (which
nothing writes, and which must be as they were given), the zeros between, and the results.
A register the kernel does not store is not compared.

The forms with `.tensormap` are not defined; what the device does with some of them where
no tensor map is, the reason for that, is recorded (`OBSERVED`). The form with
`.valid_addr` and `.L1::32B` (PTX 9.4) is not run: the `ptxas` at hand knows PTX 9.2.

After the device, `ptxas` alone is asked whether it takes each form under the versions and
targets where the section has it, and refuses it where the section does not: "Introduced
in PTX ISA version 2.0", the eviction priority from 7.4 and `sm_80`, `.tensormap` from 8.0
and `sm_90`.

  prefetch.py            compare with the spec; exit status 1 on a difference
  prefetch.py --record   print what the device gives beside what the section says
  prefetch.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The forms, each with the kind of address it takes.
FORMS = [("prefetch.global.L1", "global"), ("prefetch.global.L2", "global"),
         ("prefetch.local.L1", "local"), ("prefetch.local.L2", "local"),
         ("prefetch.L1", "generic"), ("prefetch.L2", "generic"),
         ("prefetch.global.L2::evict_last", "global"), ("prefetch.global.L2::evict_normal", "global"),
         ("prefetchu.L1", "uniform")]

# How `%a` is set: a line of PTX, and whether its value is a constant.
NOWHERE = {"0": 0, "ones": 2**64 - 1, "far": 2**44, "shwin": 196608}
SETUP = {"buf": "add.u64 %a, %buf, 8;",
         "mov g": "mov.u64 %a, g;", "mov l": "mov.u64 %a, l;", "mov c": "mov.u64 %a, c;",
         "mov pbuf": "mov.u64 %a, pbuf;",
         "cvta g": "cvta.global.u64 %a, g;", "cvta l": "cvta.local.u64 %a, l;",
         "cvta s": "cvta.shared.u64 %a, s;", "cvta c": "cvta.const.u64 %a, c;",
         "cvta pbuf": "cvta.param.u64 %a, pbuf;"}
SETUP.update({k: f"mov.u64 %a, {v};" for k, v in NOWHERE.items()})

# The addresses of each kind: names of variables, and ways to set `%a`.
NAMES = {"global": ["g", "g+8"], "local": ["l", "l+8"], "generic": ["g", "g+8"],
         "uniform": ["g", "g+8"]}
REGS = {"global": ["buf", "mov g", "0", "ones", "far"],
        "local": ["mov l", "0", "ones", "far"],
        "generic": ["buf", "cvta g", "cvta l", "cvta s", "cvta c", "cvta pbuf", "0", "ones", "far", "shwin"],
        "uniform": ["buf", "cvta g", "cvta l", "cvta s", "cvta c", "0", "ones", "far", "shwin"]}

CASES = []
for form, kind in FORMS:
    for nm in NAMES[kind]:
        CASES.append((form, ("name", nm), None))
    for way in REGS[kind]:
        for off in ("", "+8"):
            if off and way in NOWHERE and way != "0":
                continue
            CASES.append((form, ("reg", way + off), None))
    # Guards: one that holds and one that does not, with a name and with a register.
    for g in ("@%p", "@%q"):
        CASES.append((form, ("name", NAMES[kind][0]), g))
        CASES.append((form, ("reg", REGS[kind][0]), g))
        CASES.append((form, ("reg", "ones"), g))
# The examples of the section that are defined are among them: `prefetch.global.L1 [ptr]`,
# `prefetch.global.L2::evict_last [ptr]`, `prefetchu.L1 [addr]`.
CASES = list(dict.fromkeys(CASES))


def name(k):
    form, (kind, a), g = k
    way, _, off = a.partition("+")
    what = f"[{a}]" if kind == "name" else f"[%a{'+' + off if off else ''}] with %a from {way}"
    return (f"{g} " if g else "") + f"{form} {what}"


SLOTS = 10
X0, Y_ADD, M0, L0, S0 = 0x10203040, 0x1234, 0xA5A50000, 0x5A5A0000, 0x3C3C0000


def spec(i, k):
    """What the section gives: everything as before the instruction; `%a` as it was set."""
    form, (kind, a), _ = k
    x = (X0 + 0x101 * i) & 0xFFFFFFFF
    y = (x + Y_ADD) & 0xFFFFFFFF
    z = (x + y) & 0xFFFFFFFF
    lo = hi = 0
    return [x, y, z, lo, hi, (M0 + i) & 0xFFFFFFFF, (L0 + i) & 0xFFFFFFFF, (S0 + i) & 0xFFFFFFFF, 1, 0]


def kernel(cases, fetch=True):
    """The module: for each case the lines above; without `fetch` the prefetch lines are
    left out and nothing else changes."""
    mem = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 4 * mem.index(v)

    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".global .align 128 .b8 g[256];",
             ".const .align 128 .b8 c[256] = {1, 2, 3};",
             ".shared .align 128 .b8 s[256];",
             ".visible .entry k(.param .u64 pbuf) {",
             " .local .align 128 .b8 l[256];",
             " .reg .u64 %buf, %a, %a0; .reg .u32 %one, %x, %y, %z, %m, %lw, %sw, %o32, %alo, %ahi;",
             " .reg .pred %p, %q;",
             " ld.param.u64 %buf, [pbuf];"]
    body = []
    for i, k in enumerate(cases):
        form, (kind, a), g = k
        out = f"OUT+{4 * SLOTS * i}"
        body.append(f" // case {i}: {name(k)}")
        body.append(f" ld.global.u32 %one, [%buf+{slot(1)}];")
        body.append(" setp.eq.u32 %p, %one, 1; setp.eq.u32 %q, %one, 0;")
        body.append(f" ld.global.u32 %x, [%buf+{slot((X0 + 0x101 * i) & 0xFFFFFFFF)}];")
        body.append(f" add.u32 %y, %x, {Y_ADD};")
        body.append(f" mov.u32 %m, {(M0 + i) & 0xFFFFFFFF}; st.global.u32 [%buf+{out}+20], %m;")
        body.append(f" mov.u32 %lw, {(L0 + i) & 0xFFFFFFFF}; st.local.u32 [l+16], %lw;")
        body.append(f" mov.u32 %sw, {(S0 + i) & 0xFFFFFFFF}; st.shared.u32 [s+16], %sw;")
        if kind == "name":
            body.append(" mov.u64 %a, 0;")
            addr = f"[{a}]"
        else:
            way, _, off = a.partition("+")
            body.append(f" {SETUP[way]}")
            addr = f"[%a+{off}]" if off else "[%a]"
        body.append(" mov.u64 %a0, %a;")
        if fetch:
            body.append(f" {g + ' ' if g else ''}{form} {addr};")
        body.append(" add.u32 %z, %x, %y;")
        body.append(f" ld.global.u32 %m, [%buf+{out}+20];")
        body.append(" ld.local.u32 %lw, [l+16]; ld.shared.u32 %sw, [s+16];")
        body.append(f" st.global.u32 [%buf+{out}+0], %x;")
        body.append(f" st.global.u32 [%buf+{out}+4], %y;")
        body.append(f" st.global.u32 [%buf+{out}+8], %z;")
        body.append(" xor.b64 %a0, %a0, %a;")
        body.append(f" mov.b64 {{%alo, %ahi}}, %a0; st.global.u32 [%buf+{out}+12], %alo; st.global.u32 [%buf+{out}+16], %ahi;")
        body.append(f" st.global.u32 [%buf+{out}+20], %m;")
        body.append(f" st.global.u32 [%buf+{out}+24], %lw;")
        body.append(f" st.global.u32 [%buf+{out}+28], %sw;")
        body.append(f" selp.u32 %o32, 1, 0, %p; st.global.u32 [%buf+{out}+32], %o32;")
        body.append(f" selp.u32 %o32, 1, 0, %q; st.global.u32 [%buf+{out}+36], %o32;")
    base = 4 * (len(mem) + 1)
    base += (-base) % 16
    lines += [l.replace("OUT+", f"{base}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, base


def run(cases, runner, opt, fetch):
    """The whole buffer the device leaves, where the results begin, the expected inputs,
    and the module."""
    tag = "fetch" if fetch else "plain"
    src, image = os.path.join(TMP, f"prefetch-{tag}.ptx"), os.path.join(TMP, f"prefetch-{tag}.o")
    code, mem, base = kernel(cases, fetch)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = base + 4 * SLOTS * len(cases)
    hexin = b"".join(struct.pack("<I", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return data, base, bytes.fromhex(hexin).ljust(base, b"\0"), code


# Why `.tensormap` is not defined: what the device does with a prefetch of a tensor map
# where none is. Each is a kernel of its own, of the cases given; what is recorded is
# whether the launch fails and with which error of CUDA, or that the buffer is the same
# as without the prefetches ("same"). Recorded, not compared with the model, which refuses
# the form. On an RTX 5090: "misaligned address" (716) where the address is not a multiple
# of 64, and "an illegal memory access" (700) where a `.const` prefetch of a tensor map at an
# address of no memory is followed by another; the first alone, and an aligned one of `c`,
# leave everything as it was.
SETUP.update({"const8": "cvta.const.u64 %a, c; add.u64 %a, %a, 8;",
              "far8": f"mov.u64 %a, {2**44 + 8};", "far64": f"mov.u64 %a, {2**44 + 64};"})
OBSERVED = [
    ("prefetch.const.tensormap [%a], %a = 2^44+8",
     [("prefetch.const.tensormap", ("reg", "far8"), None)], "716"),
    ("prefetch.param.tensormap [%a], %a = 2^44+8",
     [("prefetch.param.tensormap", ("reg", "far8"), None)], "716"),
    ("prefetch.tensormap [%a], %a the generic address of c, +8",
     [("prefetch.tensormap", ("reg", "const8"), None)], "716"),
    ("prefetch.const.tensormap [%a], %a = 2^44+64",
     [("prefetch.const.tensormap", ("reg", "far64"), None)], "same"),
    ("prefetch.const.tensormap [%a], %a = 2^44, alone",
     [("prefetch.const.tensormap", ("reg", "far"), None)], "same"),
    ("prefetch.const.tensormap [%a], %a = 2^44, then prefetch.const.tensormap [c]",
     [("prefetch.const.tensormap", ("reg", "far"), None),
      ("prefetch.const.tensormap", ("name", "c"), None)], "700"),
    ("prefetch.const.tensormap [c], alone",
     [("prefetch.const.tensormap", ("name", "c"), None)], "same"),
]


def observe(runner, opt):
    out = []
    for what, cases, want in OBSERVED:
        try:
            data, _, _, _ = run(cases, runner, opt, True)
            plain, _, _, _ = run(cases, runner, opt, False)
            got = "same" if data == plain else "differs"
        except subprocess.CalledProcessError as e:
            m = re.search(r"error (\d+)", e.stderr)
            got = m.group(1) if m else e.stderr.strip()[:80]
        out.append((what, got, want))
    return out


# Whether `ptxas` takes a form under a version and for a target: (form, version, target,
# taken). It assembles for the target of the module from sm_75 on; below, it checks a module
# that names the target and is told to assemble for sm_120.
GATE = [("prefetch.global.L1 [%d];", "7.0", "sm_75", True),
        ("prefetch.L2 [%d];", "7.0", "sm_70", True),
        ("prefetchu.L1 [%d];", "7.0", "sm_75", True),
        ("prefetch.local.L1 [%d];", "9.2", "sm_120", True),
        ("prefetch.global.L2::evict_last [%d];", "7.4", "sm_80", True),
        ("prefetch.global.L2::evict_normal [%d];", "7.4", "sm_80", True),
        ("prefetch.global.L2::evict_last [%d];", "7.3", "sm_80", False),
        ("prefetch.global.L2::evict_last [%d];", "7.4", "sm_75", False),
        ("prefetch.const.tensormap [%d];", "8.0", "sm_90", True),
        ("prefetch.param.tensormap [%d];", "8.0", "sm_90", True),
        ("prefetch.tensormap [%d];", "8.0", "sm_90", True),
        ("prefetch.tensormap [%d];", "7.8", "sm_90", False),
        ("prefetch.const.tensormap [%d];", "8.0", "sm_89", False)]


def takes(form, version, tgt):
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {version}\n.target {tgt}\n.address_size 64\n"
                         ".visible .entry k() { .reg .u64 %d; mov.u64 %d, 0; " + form + " ret; }\n")
    arch = tgt if int(re.sub(r"\D", "", tgt)) >= 75 else "sm_120"
    p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch={arch}", "-o", os.devnull, src],
                       capture_output=True, text=True)
    msg = next((l for l in p.stderr.splitlines() if "error" in l or "fatal" in l), p.stderr.strip())
    return p.returncode == 0, msg


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    whole, base, inputs, code = run(CASES, runner, opt, True)
    whole_plain, base_plain, _, _ = run(CASES, runner, opt, False)
    fetched, plain = whole[base:], whole_plain[base_plain:]
    n = len(re.findall(r"^\s*(@\S+ )?prefetchu?\.", code, re.M))
    fail = 0
    if n != len(CASES):
        print(f"FAIL  the kernel has {n} prefetch instructions for {len(CASES)} cases")
        fail = 1
    for i, k in enumerate(CASES):
        nm = name(k)
        got = list(struct.unpack_from(f"<{SLOTS}I", fetched, 4 * SLOTS * i))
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
    if whole[:base] == inputs:
        print(f"ok    the {base} bytes of the inputs are as they were given")
    else:
        print("FAIL  the bytes of the inputs changed")
        fail = 1
    if whole == whole_plain and base == base_plain:
        print(f"ok    the whole buffer, {len(whole)} bytes for {len(CASES)} cases, is the same with and without the prefetches")
    else:
        print("FAIL  the buffer differs with and without the prefetches")
        fail = 1
    for what, got, want in observe(runner, opt):
        said = {"same": "registers and memory as without it", "716": "the launch fails, misaligned address (716)",
                "700": "the launch fails, an illegal memory access (700)"}
        if got == want:
            print(f"ok    {what} (not defined): {said[got]}, as recorded")
        else:
            print(f"FAIL  {what}: {said.get(got, got)}, where {said[want]} was recorded")
            fail = 1
    for form, v, tgt, want in GATE:
        took, msg = takes(form, v, tgt)
        if took == want:
            print(f"ok    ptxas, PTX {v}, {tgt}: {form} {'takes it' if took else 'refuses it: ' + msg}")
        else:
            print(f"FAIL  ptxas, PTX {v}, {tgt}: {form} {'takes it' if took else 'refuses it: ' + msg}, and the section says otherwise")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
