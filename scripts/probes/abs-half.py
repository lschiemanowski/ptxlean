#!/usr/bin/env python3
"""Half-precision `abs` on the device (PTX ISA 9.7.4.6).

```
abs{.ftz}.f16    d, a;
abs{.ftz}.f16x2  d, a;
abs.bf16         d, a;
abs.bf16x2       d, a;
```

"Take absolute value of a and store the result in d", element by element for the packed
types ("`fA[0] = a[0:15]; fA[1] = a[16:31]`", `d[i] = |fA[i]|`). This runs each of the six
forms of the section on the local GPU, the module assembled by `ptxas -O0`, which is the
toolchain the model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model, on the
bits of an element (`abs_elem`): a number, a zero or an infinity gives the element with its
sign cleared, which is its absolute value (nothing is rounded); with `.ftz` a subnormal
element of either sign is the zero of its sign, whose absolute value is `+0` ("flushes
subnormal inputs and results to sign-preserving zero"; no result is subnormal but that of a
subnormal input); a NaN gives some NaN ("NaN inputs yield an unspecified NaN"). What the
device gives for a NaN is counted by the kind of the input NaN (quiet or signalling, sign,
payload) and printed: "Future implementations may comply with the IEEE 754 standard by
preserving payload and modifying only the sign bit", so the summary says also whether the
device does that.

**The sweeps** (`SWEEPS`), run by a loop in one thread, the operand computed from the loop
counter so that the assembler does not know it:

* `abs.f16`, `abs.ftz.f16` and `abs.bf16`: every one of the 65,536 operands;
* `abs.f16x2`, `abs.ftz.f16x2` and `abs.bf16x2`: every one of the 65,536 values in element
  0 with element 1 fixed at a negative subnormal number (`0x8001`), and every one in
  element 1 with element 0 fixed at a negative signalling NaN with a payload (`0xfc05`,
  `0xff85`): so one sweep has the results side by side but where element 0 is a NaN, and
  the other has a NaN beside every value;
* the same three packed forms on a grid (`GRID`): 21 kinds of element of each format (both
  zeros, the smallest and the largest subnormal number, the smallest normal number and the
  largest number, each of either sign, one, minus one, both infinities, quiet and
  signalling NaNs of either sign with payloads), each in element 0 beside each in element 1,
  441 pairs, from memory.

**The cases** (`CASES`), one instruction each, for each form: registers of each type the
section lists as the source and as the destination (`.f16` and `.b16` for `.f16`; `.f16x2`
and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`); components of a `.v2`
(`.x`, `.y`) and of a `.v4` (`.z`, `.w`) register of each of those types as the source,
without a guard and under one that holds and one that does not; the same components as the
destination, without a guard, under a guard that holds and under one that does not
(`docs/deviations.md`, D1); a guard that holds and one that does not on a register
destination; the destination the same register as the source, without a guard and under
both guards. Each with three operands: a negative number, a negative subnormal number and a
negative signalling NaN (for the packed types two pairs of them). Each component of a vector
register starts with a value of its own (`COMP`), and the destination with `BEFORE`, so
that the source of a copied value can be told. A register operand is loaded from memory,
and a component through a scalar register and a `mov`.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms (D1). Such a
case is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it.

  abs-half.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  abs-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_half_probe", os.path.join(HERE, "add-half.py"))
ah = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ah)

CUDA, TMP = ah.CUDA, ah.TMP
F16, BF16, decode, is_nan = ah.F16, ah.BF16, ah.decode, ah.is_nan

FORMS = [("f16", False), ("f16", True), ("f16x2", False), ("f16x2", True),
         ("bf16", False), ("bf16x2", False)]
# The register types the section lists for each type, the first the default.
REGS = {"f16": ["f16", "b16"], "f16x2": ["b32", "f16x2"], "bf16": ["b16"], "bf16x2": ["b32"]}


def elem(t):
    return F16 if t.startswith("f16") else BF16


def packed(t):
    return t.endswith("x2")


def width(t):
    return 32 if packed(t) else 16


def mods(t, ftz):
    return ("ftz." if ftz else "") + t


# --- The reference ----------------------------------------------------------------------------

def abs_elem(f, ftz, x):
    """The bits the section gives for the bits `x` of one element; None for some NaN."""
    v = decode(f, x)
    if v[0] == "nan":
        return None
    if ftz and v[0] == "num" and abs(v[1]) < f.minnorm:
        return 0
    return x & 0x7fff


def spec_of(t, ftz, a):
    """For a scalar type the bits or None; for a packed type a list of two, element 0 first."""
    f = elem(t)
    if packed(t):
        return [abs_elem(f, ftz, (a >> (16 * i)) & 0xffff) for i in range(2)]
    return abs_elem(f, ftz, a)


def agrees(t, want, got):
    f = elem(t)
    if isinstance(want, list):
        return all((got >> (16 * i)) & 0xffff == w if w is not None
                   else is_nan(f, (got >> (16 * i)) & 0xffff) for i, w in enumerate(want))
    return is_nan(f, got) if want is None else got == want


def show(want):
    if isinstance(want, list):
        return "(" + ", ".join("a NaN" if w is None else f"{w:#06x}" for w in want) + ")"
    return "a NaN" if want is None else f"{want:#x}"


def nan_kind(f, x):
    """The kind of a NaN element: its sign, quiet or signalling, and whether it has a payload
    beyond the quiet bit."""
    quiet = bool(x & (1 << (f.m - 1)))
    payload = bool(x & ((1 << (f.m - 1)) - 1))
    return (f"{'-' if x & f.sign else '+'}{'quiet' if quiet else 'signalling'}"
            f"{' with payload' if payload else ''}")


# --- The sweeps -------------------------------------------------------------------------------

def kinds(f):
    """21 kinds of element of the format."""
    s, q = f.sign, f.inf | (1 << (f.m - 1))
    one = ah.num(f, 1)
    out = [0, s, 1, s | 1, (1 << f.m) - 1, s | ((1 << f.m) - 1), 1 << f.m, s | (1 << f.m),
           f.inf - 1, s | (f.inf - 1), one, s | one, f.inf, s | f.inf,
           q, s | q, q | 5, f.inf | 1, s | f.inf | 5, s | q | 3, f.inf | ((1 << f.m) - 1)]
    return list(dict.fromkeys(out))


# A sweep: (form, its name, operands as (base, step, count) generated by the loop, or a list
# of operands loaded from memory).
FIX1 = 0x8001                                   # a negative subnormal number, in element 1
FIX0 = {"f16": 0xfc05, "bf16": 0xff85}          # a negative signalling NaN, in element 0
SWEEPS = []
for t, ftz in FORMS:
    if not packed(t):
        SWEEPS.append((t, ftz, "every operand", (0, 1, 65536)))
    else:
        f = elem(t)
        SWEEPS.append((t, ftz, f"every element 0 beside {FIX1:#06x}", (FIX1 << 16, 1, 65536)))
        SWEEPS.append((t, ftz, f"every element 1 beside {FIX0[f.name]:#06x}",
                       (FIX0[f.name], 1 << 16, 65536)))
        k = kinds(f)
        SWEEPS.append((t, ftz, f"the grid of {len(k)} by {len(k)} kinds",
                       [(y << 16) | x for y in k for x in k]))


def sweep_kernel(t, ftz, ops):
    """A loop over the operands: computed as `base + j * step`, or loaded from the buffer
    after the first word. The results are stored after the operands, one element width each
    (2 or 4 bytes)."""
    w = width(t)
    gen = isinstance(ops, tuple)
    n = ops[2] if gen else len(ops)
    inp = 8
    out = 8 + (0 if gen else 4 * n)
    out = (out + 15) // 16 * 16
    rt = REGS[t][0]
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %ad; .reg .u32 %j, %v; .reg .u16 %v16; .reg .pred %lp;",
             f" .reg .{rt} %a, %d;",
             " ld.param.u64 %buf, [pbuf];",
             " mov.u32 %j, 0;",
             "L0:"]
    if gen:
        lines.append(f" mad.lo.u32 %v, %j, {ops[1]}, {ops[0]};")
    else:
        lines += [" mul.wide.u32 %ad, %j, 4;", " add.u64 %ad, %buf, %ad;",
                  f" ld.global.u32 %v, [%ad+{inp}];"]
    if w == 16:
        lines += [" cvt.u16.u32 %v16, %v;", " mov.b16 %a, %v16;",
                  f" abs.{mods(t, ftz)} %d, %a;", " mov.b16 %v16, %d;",
                  " mul.wide.u32 %ad, %j, 2;", " add.u64 %ad, %buf, %ad;",
                  f" st.global.b16 [%ad+{out}], %v16;"]
    else:
        lines += [" mov.b32 %a, %v;", f" abs.{mods(t, ftz)} %d, %a;", " mov.b32 %v, %d;",
                  " mul.wide.u32 %ad, %j, 4;", " add.u64 %ad, %buf, %ad;",
                  f" st.global.b32 [%ad+{out}], %v;"]
    lines += [" add.u32 %j, %j, 1;", f" setp.lt.u32 %lp, %j, {n};", " @%lp bra L0;",
              " ret;", "}"]
    mem = struct.pack("<Q", 0) + (b"" if gen else b"".join(struct.pack("<I", v) for v in ops))
    return "\n".join(lines) + "\n", mem, out, n


def runner():
    path = os.path.join(TMP, "kernelrun")
    if not os.path.exists(path):
        subprocess.run(["gcc", "-O1", "-o", path, os.path.join(HERE, "kernelrun.c"),
                        f"-I{CUDA}/include", "-lcuda"], check=True)
    return path


def launch(code, mem, size, opt, name):
    src, image = os.path.join(TMP, f"{name}.ptx"), os.path.join(TMP, f"{name}.o")
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    res = subprocess.run([runner(), image, "k", mem.hex(), str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    return bytes(int(x, 16) for x in res.split())


def run_sweep(sw, opt="-O0"):
    """The operands of a sweep, each with the device's result."""
    t, ftz, _, ops = sw
    code, mem, out, n = sweep_kernel(t, ftz, ops)
    w = width(t) // 8
    data = launch(code, mem, out + w * n, opt, "abs-sweep")
    fmt = "<H" if w == 2 else "<I"
    operands = [ops[0] + j * ops[1] for j in range(n)] if isinstance(ops, tuple) else ops
    return [(a, struct.unpack_from(fmt, data, out + w * j)[0]) for j, a in enumerate(operands)]


# --- The cases --------------------------------------------------------------------------------

BEFORE = {16: 0x0B0A, 32: 0x0D0C0B0A}
COMP = {16: {"x": 0x1111, "y": 0x2222, "z": 0x3333, "w": 0x4444},
        32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444}}


def case(t, ftz, a, src="reg", dst="reg", guard=None, regs=None):
    """`abs{.ftz}.t dst, a`. `a` is the bits of the operand; `src` is `reg` or a component
    `x`, `y` (of a `.v2`), `z`, `w` (of a `.v4`); `dst` is `reg`, `same` (the register of
    the source) or a component; `guard` None, True or False; `regs` the types of the
    destination's and the source's register (or vector register)."""
    rt = REGS[t][0]
    return {"t": t, "ftz": ftz, "a": a, "src": src, "dst": dst, "guard": guard,
            "regs": regs or (rt, rt)}


def name(k):
    w = width(k["t"])
    vec = lambda c: ".v2" if c in ("x", "y") else ".v4"
    s = f"{k['a']:#0{w // 4 + 2}x}" + ("" if k["src"] == "reg" else
                                       f" in .{k['src']} of a {vec(k['src'])} .{k['regs'][1]}")
    d = {"reg": "", "same": " to a"}.get(k["dst"], f" to .{k['dst']} of a {vec(k['dst'])} .{k['regs'][0]}")
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    rt = REGS[k["t"]][0]
    types = "" if k["regs"] == (rt, rt) or k["src"] != "reg" or k["dst"] not in ("reg", "same") \
        else " with registers " + ", ".join("." + x for x in k["regs"])
    if k["dst"] not in ("reg", "same") and k["src"] == "reg" and k["regs"][1] != rt:
        types = f" from a .{k['regs'][1]} register"
    return f"abs.{mods(k['t'], k['ftz'])} {s}{d}{g}{types}"


def before(k):
    return k["a"] if k["dst"] == "same" and k["src"] == "reg" else BEFORE[width(k["t"])]


def spec(k):
    if k["guard"] is False:
        return before(k)
    return spec_of(k["t"], k["ftz"], k["a"])


def values(t):
    f = elem(t)
    x, sub, nan = ah.num(f, -2), f.sign | 3, FIX0[f.name]
    if packed(t):
        return [(sub << 16) | x, (x << 16) | nan]
    return [x, sub, nan]


CASES = []
for t, ftz in FORMS:
    K = dict(t=t, ftz=ftz)
    for a in values(t):
        # Registers of each type the section lists, as the source and as the destination.
        for rd in REGS[t]:
            for ra in REGS[t]:
                CASES.append(case(a=a, regs=(rd, ra), **K))
        # Guards on a register destination; the destination the source.
        for g in (None, True, False):
            CASES += [case(a=a, guard=g, **K), case(a=a, dst="same", guard=g, **K)]
        for vt in REGS[t]:
            for c in "xyzw":
                # A component as the source.
                for g in (None, True, False):
                    CASES.append(case(a=a, src=c, guard=g, regs=(REGS[t][0], vt), **K))
                # A component as the destination (D1 under a guard).
                for g in (None, True, False):
                    CASES.append(case(a=a, dst=c, guard=g, regs=(vt, REGS[t][0]), **K))
# The examples of the section, `abs.ftz.f16 x,f0;`, `abs.bf16 x,b0;`, `abs.bf16x2 x1,b1;`: in
# the forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`COMP`: each component
      starts with a value of its own). The first keeps its value, and so do the components
      that are not the destination."""
    if k["guard"] is False and k["dst"] in ("y", "z", "w"):
        return COMP[width(k["t"])]["x"], "D1"
    return None


def cases_kernel(cases):
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32;"]
    for t in regs:
        lines += [f" .reg .{t} %d_{t}, %a_{t};", f" .reg .v2 .{t} %v_{t}, %va_{t};",
                  f" .reg .v4 .{t} %w_{t}, %wa_{t};"]
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def comps(c):
        return ["x", "y"] if c in ("x", "y") else ["x", "y", "z", "w"]

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, ra = k["regs"]
        if k["src"] == "reg":
            reg = f"%a_{ra}"
            body.append(f" ld.global.b{w} {reg}, [%buf+{slot(k['a'])}];")
            a = reg
        else:
            reg = f"%a_{REGS[k['t']][0]}"
            body.append(f" ld.global.b{w} {reg}, [%buf+{slot(k['a'])}];")
            c = k["src"]
            v = f"%{'va' if c in ('x', 'y') else 'wa'}_{ra}"
            for o in comps(c):
                if o != c:
                    body.append(f" mov.b{w} {v}.{o}, {COMP[w][o]};")
            body.append(f" mov.b{w} {v}.{c}, {reg};")
            a = f"{v}.{c}"
        others = []
        if k["dst"] == "same":
            dst = a
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            c = k["dst"]
            vec = f"%{'v' if c in ('x', 'y') else 'w'}_{rd}"
            others = [f"{vec}.{o}" for o in comps(c) if o != c]
            for o in comps(c):
                if o != c:
                    body.append(f" mov.b{w} {vec}.{o}, {COMP[w][o]};")
            dst = f"{vec}.{c}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        body.append(f" {guard}abs.{mods(k['t'], k['ftz'])} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components of
    the vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    got = []
    for s in range(0, len(cases), 1000):
        part = cases[s:s + 1000]
        code, mem, out = cases_kernel(part)
        data = launch(code, b"".join(struct.pack("<Q", v) for v in mem), out + 32 * len(part),
                      opt, "abs-cases")
        for i, k in enumerate(part):
            mask = 2 ** width(k["t"]) - 1
            vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
            got.append((vals[0] & mask, [v & mask for v in vals[1:]]))
    return list(zip(cases, got))


def kept_others(k, others):
    if k["dst"] in ("x", "y", "z", "w"):
        rest = [c for c in (["x", "y"] if k["dst"] in ("x", "y") else ["x", "y", "z", "w"])
                if c != k["dst"]]
        return all(o == COMP[width(k["t"])][c] for o, c in zip(others, rest))
    return True


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail = 0
    nans = {}

    def count_nans(t, a, d):
        f = elem(t)
        for i in range(2 if packed(t) else 1):
            x, y = (a >> (16 * i)) & 0xffff, (d >> (16 * i)) & 0xffff
            if is_nan(f, x):
                key = (f.name, nan_kind(f, x))
                seen = nans.setdefault(key, {"n": 0, "out": {}, "kept": 0})
                seen["n"] += 1
                seen["out"][y] = seen["out"].get(y, 0) + 1
                seen["kept"] += y == x & 0x7fff

    for sw in SWEEPS:
        t, ftz, what, _ = sw
        bad = 0
        for a, d in run_sweep(sw, opt):
            want = spec_of(t, ftz, a)
            count_nans(t, a, d)
            if not agrees(t, want, d):
                if bad < 10:
                    print(f"FAIL  abs.{mods(t, ftz)} {a:#x}: the device gives {d:#x}, the section {show(want)}")
                bad += 1
        n = sw[3][2] if isinstance(sw[3], tuple) else len(sw[3])
        if bad:
            print(f"FAIL  abs.{mods(t, ftz)}, {what}: {bad} of {n} differ")
            fail = 1
        else:
            print(f"ok    abs.{mods(t, ftz)}, {what}: {n} operands as the section says")
    seen = set()
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        if k["guard"] is not False:
            count_nans(k["t"], k["a"], d)
        good = agrees(k["t"], want, d) and kept_others(k, others)
        dev = deviates(k)
        if dev and not agrees(k["t"], want, dev[0]):
            if d == dev[0] and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {dev[1]})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {dev[0]:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    print(f"ok    {len(seen)} cases")
    for (fmt, kind), s in sorted(nans.items()):
        outs = ", ".join(f"{b:#06x} {c} times" for b, c in sorted(s["out"].items(), key=lambda x: -x[1])[:4])
        print(f"ok    {fmt}: {s['n']} elements that are a NaN, {kind}, give {outs}"
              f"{' ...' if len(s['out']) > 4 else ''}; in {s['kept']} of them that is the "
              f"element with its sign cleared")
    return fail


if __name__ == "__main__":
    sys.exit(main())
