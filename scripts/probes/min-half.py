#!/usr/bin/env python3
"""Half-precision `min` on the device (PTX ISA 9.7.4.7).

```
min{.ftz}{.NaN}{.xorsign.abs}.f16      d, a, b;
min{.ftz}{.NaN}{.xorsign.abs}.f16x2    d, a, b;
min{.NaN}{.xorsign.abs}.bf16           d, a, b;
min{.NaN}{.xorsign.abs}.bf16x2         d, a, b;
```

This runs each of the 24 forms of the section on the local GPU, the module assembled by
`ptxas -O0` (the toolchain the model is of), and compares every result with what the section
says. It is written for `min` and `max` (9.7.4.8) alike: `OP` is the opcode, and the probe of
`max` imports this file and sets it.

**The reference** is computed here from the text of the section, not from the model, on the
bits of an element (`ref_elem`): the semantics block, with `.xorsign` the exclusive or of the
sign bits of `a` and `b` taken first; with `.ftz` a subnormal input the zero of its sign; with
`.abs` both made non-negative; of two NaNs a NaN; with `.NaN` a NaN if either is one; of a NaN
and a number the number; of two numbers the lesser (`max`: the greater), and of two zeros `-0`
(`max`: `+0`; "If values of both inputs are 0.0, then +0.0 > -0.0"); with `.xorsign` a result
that is not a NaN gets that sign bit. A NaN result, canonical with `.NaN` or not, is any NaN of
the format: the spec gives no encoding of a canonical NaN in the 16-bit formats, and
"Half-precision instructions return an unspecified NaN" (9.7.4). What the device gives for a
NaN is counted and printed, by whether both inputs were NaNs or one was, under `.NaN`.

**The sweeps** (`sweeps`), run by a loop in one thread from operands in memory, for each of
the 24 forms: the scalar forms on every pair of 20 kinds of element of the format (`kinds`:
both zeros, the smallest and the largest subnormal number, the smallest normal number, one,
the largest number, a number between, each of either sign, both infinities, a quiet and a
signalling NaN of either sign, with payloads; 400 pairs); the packed forms on every one of
the 400 pairs in element 0 beside each of two fixed pairs in element 1, and every one of the
400 in element 1 beside each of two fixed pairs in element 0 (`FIXED`: a quiet NaN and one,
whose result is a NaN with `.NaN` and one without; and `-0` and `+0`): 1,600 operands each.

**The cases** (`build_cases`), one instruction each, for each of the 24 forms, on two pairs of
operands (`values`: one with a number for its result, one with a NaN for its result under
`.NaN` and a number without; for the packed types the two side by side, in both orders):
registers of each type the section lists as each operand (`.f16` and `.b16` for `.f16`;
`.f16x2` and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`), every
combination for `d`, `a` and `b`; a guard that holds and one that does not on a register
destination; the destination the same register as `a` and as `b`, without a guard and under
both guards; one register as both sources; each component of a `.v2` (`.x`, `.y`) and of a
`.v4` (`.x`, `.y`, `.z`, `.w`) register of each of those types as `a` and as `b`; and each of
those components as the destination, without a guard, under one that holds and under one that
does not (`docs/deviations.md`, D1). Each component of a vector register starts with a value of
its own (`COMP`), and the destination with `BEFORE`, so that the source of a copied value can be
told. A register operand is loaded from memory, and a component through a scalar register and a
`mov`. The examples of the section (`min.ftz.f16 h0,h1,h2;`, `min.f16x2 b0,b1,b2;`,
`min.NaN.f16x2 b0,b1,b2;`, `min.bf16 h0, h1, h2;`, `min.NaN.bf16x2 b0, b1, b2;`,
`min.xorsign.abs.bf16 Rd, Ra, Rb;`) are forms of these.

**Gating**: `ptxas` is asked whether it takes each type alone, with `.NaN` and with
`.xorsign.abs`, under ten PTX versions and seven targets, and compared with the notes
(PTX 7.0 and `sm_80`; `.xorsign.abs` PTX 7.2 and `sm_86`).

**Where the device does not do what the section says**, `deviates` says what was observed and
the entry of `docs/deviations.md`; the model does not define those forms (D1). Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes it.

  min-half.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  min-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_half_probe", os.path.join(HERE, "add-half.py"))
ah = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ah)

CUDA, TMP = ah.CUDA, ah.TMP
F16, BF16, decode, is_nan = ah.F16, ah.BF16, ah.decode, ah.is_nan

OP = "min"

FORMS = [(t, ftz, nan, xs) for t in ("f16", "f16x2", "bf16", "bf16x2")
         for ftz in ((False, True) if t.startswith("f16") else (False,))
         for nan in (False, True) for xs in (False, True)]
# The register types the section lists for each type, the first the default.
REGS = {"f16": ["f16", "b16"], "f16x2": ["b32", "f16x2"], "bf16": ["b16"], "bf16x2": ["b32"]}
COMPS = [("v2", "x"), ("v2", "y"), ("v4", "x"), ("v4", "y"), ("v4", "z"), ("v4", "w")]


def elem(t):
    return F16 if t.startswith("f16") else BF16


def packed(t):
    return t.endswith("x2")


def width(t):
    return 32 if packed(t) else 16


def mods(t, ftz, nan, xs):
    return ("ftz." if ftz else "") + ("NaN." if nan else "") + ("xorsign.abs." if xs else "") + t


def opname(form):
    return f"{OP}.{mods(*form)}"


# --- The reference ----------------------------------------------------------------------------

def key(f, x):
    v = decode(f, x)
    if v[0] == "zero":
        return 0
    if v[0] == "inf":
        return float("-inf") if v[1] else float("inf")
    return v[1]


def ref_elem(f, ftz, nan, xs, a, b):
    """The bits the section gives for the bits of two elements; None for some NaN."""
    s = f.sign
    xsign = (a ^ b) & s

    def flush(x):
        v = decode(f, x)
        return x & s if ftz and v[0] == "num" and abs(v[1]) < f.minnorm else x
    a, b = flush(a), flush(b)
    if xs:
        a, b = a & ~s, b & ~s
    na, nb = is_nan(f, a), is_nan(f, b)
    if na and nb:
        return None
    if nan and (na or nb):
        return None
    if na:
        r = b
    elif nb:
        r = a
    else:
        x, y = key(f, a), key(f, b)
        if OP == "min":
            r = a if x < y else b if y < x else (a if a & s else b)
        else:
            r = a if x > y else b if y > x else (b if a & s else a)
    if xs:
        r = (r & ~s) | xsign
    return r


def spec_of(form, a, b):
    """For a scalar type the bits or None; for a packed type a list of two, element 0 first."""
    t, ftz, nan, xs = form
    f = elem(t)
    if packed(t):
        return [ref_elem(f, ftz, nan, xs, (a >> (16 * i)) & 0xffff, (b >> (16 * i)) & 0xffff)
                for i in range(2)]
    return ref_elem(f, ftz, nan, xs, a, b)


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


# --- The sweeps -------------------------------------------------------------------------------

def kinds(f):
    """20 kinds of element of the format."""
    s, q = f.sign, f.inf | (1 << (f.m - 1))
    out = [0, s, 1, s | 1, (1 << f.m) - 1, s | ((1 << f.m) - 1), 1 << f.m, s | (1 << f.m),
           ah.num(f, 1), s | ah.num(f, 1), ah.num(f, 3) - 5, s | (ah.num(f, 3) - 5),
           f.inf - 1, s | (f.inf - 1), f.inf, s | f.inf, q | 5, s | q | 3, f.inf | 1, s | f.inf | 5]
    assert len(set(out)) == 20
    return out


def fixed(f):
    """The pairs beside which the other element of a packed form runs through the grid."""
    return [(f.inf | (1 << (f.m - 1)), ah.num(f, 1)), (f.sign, 0)]


def sweeps():
    """(form, what, list of operand pairs)."""
    out = []
    for form in FORMS:
        t = form[0]
        f = elem(t)
        grid = [(a, b) for a in kinds(f) for b in kinds(f)]
        if not packed(t):
            out.append((form, f"every pair of {len(kinds(f))} kinds", grid))
        else:
            ops = []
            for (x, y) in fixed(f):
                ops += [((x << 16) | a, (y << 16) | b) for a, b in grid]
                ops += [((a << 16) | x, (b << 16) | y) for a, b in grid]
            out.append((form, f"every pair of {len(kinds(f))} kinds in each element beside two fixed pairs", ops))
    return out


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


def sweep_kernel(form, ops):
    """A loop over the pairs in the buffer after the first word, 8 bytes each; the results
    after them, 4 bytes each."""
    t = form[0]
    w, n = width(t), len(ops)
    out = 8 + 8 * n
    rt = REGS[t][0]
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %ad; .reg .u32 %j, %va, %vb, %vd; .reg .u16 %h; .reg .pred %lp;",
             f" .reg .{rt} %a, %b, %d;",
             " ld.param.u64 %buf, [pbuf];",
             " mov.u32 %j, 0;",
             "L0:",
             " mul.wide.u32 %ad, %j, 8;", " add.u64 %ad, %buf, %ad;",
             " ld.global.u32 %va, [%ad+8];", " ld.global.u32 %vb, [%ad+12];"]
    if w == 16:
        lines += [" cvt.u16.u32 %h, %va;", " mov.b16 %a, %h;", " cvt.u16.u32 %h, %vb;",
                  " mov.b16 %b, %h;", f" {opname(form)} %d, %a, %b;", " mov.b16 %h, %d;",
                  " cvt.u32.u16 %vd, %h;"]
    else:
        lines += [" mov.b32 %a, %va;", " mov.b32 %b, %vb;", f" {opname(form)} %d, %a, %b;",
                  " mov.b32 %vd, %d;"]
    lines += [" mul.wide.u32 %ad, %j, 4;", " add.u64 %ad, %buf, %ad;",
              f" st.global.u32 [%ad+{out}], %vd;",
              " add.u32 %j, %j, 1;", f" setp.lt.u32 %lp, %j, {n};", " @%lp bra L0;",
              " ret;", "}"]
    mem = struct.pack("<Q", 0) + b"".join(struct.pack("<II", a, b) for a, b in ops)
    return "\n".join(lines) + "\n", mem, out, n


def run_sweep(sw, opt="-O0"):
    """The operand pairs of a sweep, each with the device's result."""
    form, _, ops = sw
    code, mem, out, n = sweep_kernel(form, ops)
    data = launch(code, mem, out + 4 * n, opt, "minmax-sweep")
    return [(a, b, struct.unpack_from("<I", data, out + 4 * j)[0]) for j, (a, b) in enumerate(ops)]


# --- The cases --------------------------------------------------------------------------------

BEFORE = {16: 0x0B0A, 32: 0x0D0C0B0A}
COMP = {16: {"x": 0x1111, "y": 0x2222, "z": 0x3333, "w": 0x4444},
        32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444}}


def case(form, a, b, srcs=("reg", "reg"), dst="reg", guard=None, regs=None):
    """`op.mods dst, a, b`. `a`, `b` are the bits of the sources; each of `srcs` is `reg`,
    `both` (one register for both sources) or a component `(vec, c)`; `dst` is `reg`, `a`,
    `b` (the register of that source) or a component `(vec, c)`; `guard` None, True or False;
    `regs` the types of the registers (or vector registers) of `d`, `a` and `b`."""
    rt = REGS[form[0]][0]
    return {"form": form, "a": a, "b": b, "srcs": srcs, "dst": dst, "guard": guard,
            "regs": regs or (rt, rt, rt)}


def name(k):
    t = k["form"][0]
    w = width(t)
    rt = REGS[t][0]

    def opnd(i, x):
        s = k["srcs"][i]
        v = f"{x:#0{w // 4 + 2}x}"
        if s == "reg":
            return v + ("" if k["regs"][i + 1] == rt else f" in a .{k['regs'][i + 1]}")
        if s == "both":
            return v + " (one register for both)"
        return v + f" in .{s[1]} of a .{s[0]} .{k['regs'][i + 1]}"
    d = k["dst"]
    ds = {"reg": "" if k["regs"][0] == rt else f" to a .{k['regs'][0]}", "a": " to a", "b": " to b"}.get(
        d if isinstance(d, str) else None, f" to .{d[1]} of a .{d[0]} .{k['regs'][0]}" if isinstance(d, tuple) else "")
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    return f"{opname(k['form'])} {opnd(0, k['a'])}, {opnd(1, k['b'])}{ds}{g}"


def before(k):
    if k["dst"] == "a":
        return k["a"]
    if k["dst"] == "b":
        return k["b"]
    return BEFORE[width(k["form"][0])]


def spec(k):
    if k["guard"] is False:
        return before(k)
    return spec_of(k["form"], k["a"], k["b"])


def values(t):
    """Two pairs of operands: `(-2, a negative subnormal number)`, whose result is a number in
    every form, and `(a negative signalling NaN with a payload, 1)`, whose result is a NaN with
    `.NaN` and one without; for a packed type the two side by side, in both orders."""
    f = elem(t)
    p1 = (ah.num(f, -2), f.sign | 3)
    p2 = (f.sign | f.inf | 5, ah.num(f, 1))
    if packed(t):
        return [((p2[0] << 16) | p1[0], (p2[1] << 16) | p1[1]),
                ((p1[0] << 16) | p2[0], (p1[1] << 16) | p2[1])]
    return [p1, p2]


def build_cases():
    out = []
    for form in FORMS:
        t = form[0]
        rt = REGS[t][0]
        for a, b in values(t):
            K = dict(form=form, a=a, b=b)
            for rd in REGS[t]:
                for ra in REGS[t]:
                    for rb in REGS[t]:
                        out.append(case(regs=(rd, ra, rb), **K))
            for g in (None, True, False):
                out += [case(guard=g, **K), case(dst="a", guard=g, **K), case(dst="b", guard=g, **K)]
            out.append(case(form=form, a=a, b=a, srcs=("both", "both")))
            for vt in REGS[t]:
                for c in COMPS:
                    out.append(case(srcs=(c, "reg"), regs=(rt, vt, rt), **K))
                    out.append(case(srcs=("reg", c), regs=(rt, rt, vt), **K))
                    for g in (None, True, False):
                        out.append(case(dst=c, guard=g, regs=(vt, rt, rt), **K))
    return list({name(k): k for k in reversed(out)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, a component other than the first of a vector
      register as destination gets the value of the first (`COMP`: each component starts with
      a value of its own). The first keeps its value, and so do the components that are not
      the destination."""
    d = k["dst"]
    if k["guard"] is False and isinstance(d, tuple) and d[1] != "x":
        return COMP[width(k["form"][0])]["x"], "D1"
    return None


def cases_kernel(cases):
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32;"]
    for t in regs:
        lines += [f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %t_{t};"]
        for s in ("d", "a", "b"):
            lines += [f" .reg .v2 .{t} %{s}v2_{t};", f" .reg .v4 .{t} %{s}v4_{t};"]
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def comps(vec):
        return ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]

    for i, k in enumerate(cases):
        t = k["form"][0]
        w = width(t)
        rt = REGS[t][0]
        ops = []
        for j, (s, x) in enumerate(zip(k["srcs"], (k["a"], k["b"]))):
            rty = k["regs"][j + 1]
            nm = "ab"[j]
            if s == "reg":
                body.append(f" ld.global.b{w} %{nm}_{rty}, [%buf+{slot(x)}];")
                ops.append(f"%{nm}_{rty}")
            elif s == "both":
                if j == 0:
                    body.append(f" ld.global.b{w} %a_{rty}, [%buf+{slot(x)}];")
                ops.append(f"%a_{rty}")
            else:
                vec, c = s
                body.append(f" ld.global.b{w} %t_{rt}, [%buf+{slot(x)}];")
                v = f"%{nm}{vec}_{rty}"
                for o in comps(vec):
                    if o != c:
                        body.append(f" mov.b{w} {v}.{o}, {COMP[w][o]};")
                body.append(f" mov.b{w} {v}.{c}, %t_{rt};")
                ops.append(f"{v}.{c}")
        others = []
        d = k["dst"]
        if d == "a":
            dst = ops[0]
        elif d == "b":
            dst = ops[1]
        elif d == "reg":
            dst = f"%d_{k['regs'][0]}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            vec, c = d
            v = f"%d{vec}_{k['regs'][0]}"
            others = [f"{v}.{o}" for o in comps(vec) if o != c]
            for o in comps(vec):
                if o != c:
                    body.append(f" mov.b{w} {v}.{o}, {COMP[w][o]};")
            dst = f"{v}.{c}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        body.append(f" {guard}{opname(k['form'])} {dst}, {ops[0]}, {ops[1]};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def observe(cases, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components of
    the vector register where the destination is a component."""
    got = []
    for s in range(0, len(cases), 800):
        part = cases[s:s + 800]
        code, mem, out = cases_kernel(part)
        data = launch(code, b"".join(struct.pack("<Q", v) for v in mem), out + 32 * len(part),
                      opt, "minmax-cases")
        for i, k in enumerate(part):
            mask = 2 ** width(k["form"][0]) - 1
            vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
            got.append((vals[0] & mask, [v & mask for v in vals[1:]]))
    return list(zip(cases, got))


def kept_others(k, others):
    d = k["dst"]
    if isinstance(d, tuple):
        rest = [c for c in (["x", "y"] if d[0] == "v2" else ["x", "y", "z", "w"]) if c != d[1]]
        return all(o == COMP[width(k["form"][0])][c] for o, c in zip(others, rest))
    return True


# --- Gating -----------------------------------------------------------------------------------

GATE_VERSIONS = ["6.4", "7.0", "7.1", "7.2", "7.8", "8.0", "8.6", "8.7", "8.8", "9.2"]
GATE_TARGETS = [75, 80, 86, 89, 90, 100, 120]


def gate_forms():
    """The forms whose availability the notes give: each type alone and with `.NaN` from PTX
    7.0 on `sm_80`, with `.xorsign.abs` from 7.2 on `sm_86`."""
    out = []
    for t in ("f16", "f16x2", "bf16", "bf16x2"):
        r = "%h" if width(t) == 16 else "%r"
        out += [(f"{OP}.{t} {r}, {r}, {r};", (7, 0), 80), (f"{OP}.NaN.{t} {r}, {r}, {r};", (7, 0), 80),
                (f"{OP}.xorsign.abs.{t} {r}, {r}, {r};", (7, 2), 86)]
    return out


def ptxas_takes(ver, sm, instr):
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {ver}\n.target sm_{sm}\n.address_size 64\n"
                         f".visible .entry k() {{\n .reg .b16 %h; .reg .b32 %r;\n {instr}\n ret;\n}}\n")
    return subprocess.run([f"{CUDA}/bin/ptxas", f"-arch=sm_{sm}", "-o", "/dev/null", src],
                          capture_output=True).returncode == 0


def gating():
    """Whether `ptxas` takes each form of `gate_forms` under each pair of `GATE_VERSIONS` and
    `GATE_TARGETS` as the notes say. A pair whose version does not know the target (`ptxas`
    rejects a plain `mov`) is left out. Lines to print, and whether all agree."""
    known = {(v, t): ptxas_takes(v, t, "mov.b32 %r, %r;") for v in GATE_VERSIONS for t in GATE_TARGETS}
    lines, ok = [], True
    for instr, since, sm in gate_forms():
        agree, bad = 0, []
        for v in GATE_VERSIONS:
            for t in GATE_TARGETS:
                if not known[(v, t)]:
                    continue
                want = tuple(int(x) for x in v.split(".")) >= since and t >= sm
                if ptxas_takes(v, t, instr) == want:
                    agree += 1
                else:
                    bad.append(f"PTX {v} sm_{t}")
        if bad:
            ok = False
            lines.append(f"FAIL  {instr} ptxas differs from the notes on " + ", ".join(bad))
        else:
            lines.append(f"ok    {instr} ptxas agrees with the notes (from PTX {since[0]}.{since[1]}, "
                         f"sm_{sm}) on {agree} pairs of version and target")
    n = sum(known.values())
    lines.append(f"ok    versions {', '.join(GATE_VERSIONS)} and targets "
                 + ", ".join(f"sm_{t}" for t in GATE_TARGETS) + f": {n} pairs the version knows")
    return lines, ok


# --- Main -------------------------------------------------------------------------------------

def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail = 0
    nans = {}

    def count_nans(form, a, b, d):
        t, _, nan, _ = form
        f = elem(t)
        for i in range(2 if packed(t) else 1):
            x, y, z = ((v >> (16 * i)) & 0xffff for v in (a, b, d))
            if is_nan(f, z):
                kind = "two NaNs" if is_nan(f, x) and is_nan(f, y) else "one NaN, with .NaN"
                seen = nans.setdefault((f.name, kind), {})
                seen[z] = seen.get(z, 0) + 1

    n_sweep = 0
    for sw in sweeps():
        form, what, ops = sw
        bad = 0
        for a, b, d in run_sweep(sw, opt):
            want = spec_of(form, a, b)
            count_nans(form, a, b, d)
            if not agrees(form[0], want, d):
                if bad < 10:
                    print(f"FAIL  {opname(form)} {a:#x}, {b:#x}: the device gives {d:#x}, the section {show(want)}")
                bad += 1
        n_sweep += len(ops)
        if bad:
            print(f"FAIL  {opname(form)}, {what}: {bad} of {len(ops)} differ")
            fail = 1
        else:
            print(f"ok    {opname(form)}, {what}: {len(ops)} pairs of operands as the section says")
    seen = set()
    devs = 0
    cases = build_cases()
    for k, (d, others) in observe(cases, opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        if k["guard"] is not False:
            count_nans(k["form"], k["a"], k["b"], d)
        good = agrees(k["form"][0], want, d) and kept_others(k, others)
        dev = deviates(k)
        if dev and not agrees(k["form"][0], want, dev[0]):
            devs += 1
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
    print(f"ok    {n_sweep} pairs of operands in the sweeps; {len(seen)} cases, {devs} of them D1 "
          f"(as recorded, not as the section says), the others as the section says")
    for (fmt, kind), outs in sorted(nans.items()):
        s = ", ".join(f"{b:#06x} {c} times" for b, c in sorted(outs.items(), key=lambda x: -x[1])[:4])
        print(f"ok    {fmt}: NaN elements of {kind}: {sum(outs.values())}, giving {s}"
              f"{' ...' if len(outs) > 4 else ''}")
    lines, ok = gating()
    for l in lines:
        print(l)
    if not ok:
        fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
