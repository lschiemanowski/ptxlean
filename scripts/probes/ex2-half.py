#!/usr/bin/env python3
"""Half-precision `ex2` on the device (PTX ISA 9.7.4.10).

```
ex2.approx.atype     d, a;      .atype = { .f16, .f16x2 }
ex2.approx.ftz.btype d, a;      .btype = { .bf16, .bf16x2 }
```

"Raise 2 to the power a", element by element for the packed types ("`fA[0] = a[0:15]`;
`fA[1] = a[16:31]`", `d[i] = 2 ^ fA[i]`). This runs the four forms of the section on the
local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
tests every result against the set the model's reading of the section allows.

**The reference** is computed here, from the text of the spec and not from the model.
`2^x` is enclosed by `exp2_interval` of `scripts/probes/ex2.py` (Python's `decimal` at 80
digits, widened by `10^-70` relative; exact for an integer `x`). The reading of the section
(the header of `PTXLean/Instructions/Ex2Half.lean` gives the reasons):

* the tables of the section, exactly: `-Inf` gives `+0`, a zero `+1`, `+Inf` gives `+Inf`,
  a NaN a NaN; with `.ftz` (the `.bf16` types) a subnormal operand is a zero of its sign,
  and gives `+1`;
* for a number `x`, with `E` the bound (`2^-9.9` for `.f16`, taken from above as
  `4713709537602 · 2^-52`; `2^-7` for `.bf16`): a result `r` that is not negative with
  `|r - 2^x| <= E · 2^x`, the relative bound, literally (`allowed_elem`); `+Inf` counts as
  the power of two above the largest number (`BEYOND`);
* with `.ftz` the set flushed: no result is subnormal, and `+0` is allowed where some value
  within the bound of `2^x` is below the smallest normal number;
* `.f16` where `2^x` is below the smallest normal number: the device gives `2^x` rounded
  toward zero to the format (`toward_zero`), which the probe asserts for every such element;
  where that is not within the bound the model refuses the operand (`refused_elem`,
  `docs/deviations.md`, D36), and the result is checked to be that rounding, as recorded.

**The sweeps** (`SWEEPS`), run by a loop in one thread, the operand computed from the loop
counter so that the assembler does not know it:

* `ex2.approx.f16` and `ex2.approx.ftz.bf16`: every one of the 65,536 operands;
* `ex2.approx.f16x2` and `ex2.approx.ftz.bf16x2`: every one of the 65,536 values in element
  0 with element 1 fixed at `-1.5`, and every one in element 1 with element 0 fixed at a
  negative signalling NaN with a payload (`0xfc05`, `0xff85`); and a grid of kinds of
  element (`kinds`), each in element 0 beside each in element 1, from memory.

The probe prints, for each form, how many results are allowed and how many operands are
refused (D36), the largest relative error of a number for an operand the model defines, how
the results lie to `RN(2^x)` where that is a normal number (the number of steps of the
format between them), the least operand for which the device gives `+Inf` and the greatest
for which it gives `+0`, how many elements have `2^x` below the smallest normal number and
for how many of them the result is `2^x` rounded toward zero (all, or the probe fails) and
for how many neither neighbour of `2^x` in the format is within the bound, and
what it gives for a NaN. For the packed forms it compares each
element's result with the result of the scalar form for the same operand (the elements
are independent if they agree).

**The cases** (`CASES`), one instruction each, for each form: registers of each type the
section lists as the source and as the destination (`.f16` and `.b16` for `.f16`; `.f16x2`
and `.b32` for `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`); components of a `.v2`
(`.x`, `.y`) and of a `.v4` (`.z`, `.w`) register of each of those types as the source,
without a guard and under one that holds and one that does not; the same components as the
destination, without a guard, under a guard that holds and under one that does not
(`docs/deviations.md`, D1); a guard that holds and one that does not on a register
destination; the destination the same register as the source, without a guard and under
both guards. Each with three operands (`values`). The examples of the section are among
these forms.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms (D1).

  ex2-half.py            compare with the reading of the spec; exit status 1 on a difference
  ex2-half.py -O3        the same with the optimizer of the assembler on, which is not the model's,
                         and every result compared bit for bit with the one at -O0
"""
import importlib.util, math, os, re, struct, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ab = _load("abs_half_probe", "abs-half.py")
ex = _load("ex2_probe", "ex2.py")
ah = ab.ah

F16, BF16, decode, is_nan, round_rn, num = ah.F16, ah.BF16, ah.decode, ah.is_nan, ah.round_rn, ah.num
launch = ab.launch

FORMS = ["f16", "f16x2", "bf16", "bf16x2"]
REGS = ab.REGS

# The bounds of the section: "The maximum relative error for .f16 type is 2^-9.9. The
# maximum relative error for .bf16 type is 2^-7." `2^-9.9` is not rational: the least
# `m · 2^-52` above it.
BOUND = {"f16": Fraction(4713709537602, 2 ** 52), "bf16": Fraction(1, 2 ** 7)}
# The power of two above the largest number, which an infinity counts as.
BEYOND = {"f16": Fraction(2) ** 16, "bf16": Fraction(2) ** 128}


def elem(t):
    return F16 if t.startswith("f16") else BF16


def packed(t):
    return t.endswith("x2")


def width(t):
    return 32 if packed(t) else 16


def ftz(t):
    return t.startswith("bf16")


def mods(t):
    return "approx." + ("ftz." if ftz(t) else "") + t


# --- The reference ----------------------------------------------------------------------------

def exp2_bounds(x):
    """Rationals `lo <= 2^x <= hi`. Beyond `|x| = 200` a stand-in: from 200 on every value
    is beyond both formats so far that only `+Inf` is allowed (`A > 2^199` is above the
    largest number), and from -200 down so small that only `+0` is (`B < 2^-199` is below
    half the smallest subnormal number), the same as for `2^200` and `2^-200`."""
    if x >= 200:
        x = Fraction(200)
    elif x <= -200:
        x = Fraction(-200)
    return ex.exp2_interval(x)


def allowed_elem(f, ftz_, a, r):
    """The model's reading of the section, for the bits `a` of an element and the bits `r` of
    its result: the relative bound, literally, with `+Inf` counted as `BEYOND`; with `.ftz`
    the set flushed."""
    va, vr = decode(f, a), decode(f, r)
    if ftz_:
        va = ah.flush(f, va)
    if va[0] == "nan":
        return vr[0] == "nan"
    if va[0] == "inf":
        return r == (0 if va[1] else f.inf)
    if va[0] == "zero":
        return r == num(f, 1)
    if vr[0] == "nan" or ah.is_neg(vr):
        return False
    e, m = BOUND[f.name], f.minnorm
    lo, hi = exp2_bounds(va[1])
    L, H = lo * (1 - e), hi * (1 + e)
    if vr[0] == "inf":
        return H >= BEYOND[f.name]
    if vr[0] == "zero":
        return ftz_ and L < m
    if ftz_ and vr[1] < m:
        return False
    return L <= vr[1] <= H


def toward_zero(f, a):
    """For an element `a` whose `2^x` is below the smallest normal number: the bits of `2^x`
    rounded toward zero to the format, or None if the enclosure does not decide it."""
    v = decode(f, a)
    if v[0] != "num":
        return None
    lo, hi = exp2_bounds(v[1])
    if hi >= f.minnorm:
        return None
    k = (lo / f.minsub).__floor__()
    if k != (hi / f.minsub).__floor__():
        return "undecided"
    return k


def refused_elem(f, ftz_, a):
    """D36: without `.ftz`, `2^x` below the smallest normal number, and `2^x` rounded toward
    zero not within the bound of `2^x` (or not decided by the enclosure)."""
    if ftz_:
        return False
    k = toward_zero(f, a)
    if k is None:
        return False
    if k == "undecided":
        return True
    lo, _ = exp2_bounds(decode(f, a)[1])
    return k * f.minsub < lo * (1 - BOUND[f.name])


def check(t, a, r):
    """Each element: allowed, or refused (D36) with the device's result `2^x` rounded toward
    zero, as recorded. Returns (ok, the number of refused elements)."""
    f = elem(t)
    n = 2 if packed(t) else 1
    ok, refused = True, 0
    for i in range(n):
        x, y = (a >> (16 * i)) & 0xffff, (r >> (16 * i)) & 0xffff
        if refused_elem(f, ftz(t), x):
            refused += 1
            ok = ok and y == toward_zero(f, x)
        else:
            ok = ok and allowed_elem(f, ftz(t), x, y)
    return ok, refused


def allowed(t, a, r):
    return check(t, a, r)[0]


# --- The sweeps -------------------------------------------------------------------------------

def kinds(f):
    """Kinds of element: both zeros, the smallest and largest subnormal and the smallest
    normal number and the largest number, each of either sign, one and minus one, both
    infinities, NaNs, and operands at the edges of the result (`2^x` near the largest
    number, the smallest normal number and half the smallest subnormal number)."""
    s = f.sign
    edges = [Fraction(15), Fraction(16), Fraction(-14), Fraction(-24), Fraction(-25)] \
        if f is F16 else [Fraction(127), Fraction(128), Fraction(-126), Fraction(-133), Fraction(-134)]
    out = [0, s, 1, s | 1, (1 << f.m) - 1, s | ((1 << f.m) - 1), 1 << f.m, s | (1 << f.m),
           f.inf - 1, s | (f.inf - 1), num(f, 1), num(f, -1), num(f, Fraction(1, 2)),
           num(f, Fraction(-3, 2)), f.inf, s | f.inf, f.inf | (1 << (f.m - 1)),
           s | f.inf | 5, f.inf | 1] + [num(f, x) for x in edges]
    return list(dict.fromkeys(out))


FIX1 = {"f16": num(F16, Fraction(-3, 2)), "bf16": num(BF16, Fraction(-3, 2))}
FIX0 = {"f16": 0xfc05, "bf16": 0xff85}
SWEEPS = []
for t in FORMS:
    f = elem(t)
    if not packed(t):
        SWEEPS.append((t, "every operand", (0, 1, 65536)))
    else:
        SWEEPS.append((t, f"every element 0 beside {FIX1[f.name]:#06x}", (FIX1[f.name] << 16, 1, 65536)))
        SWEEPS.append((t, f"every element 1 beside {FIX0[f.name]:#06x}", (FIX0[f.name], 1 << 16, 65536)))
        k = kinds(f)
        SWEEPS.append((t, f"the grid of {len(k)} by {len(k)} kinds", [(y << 16) | x for y in k for x in k]))


def sweep_kernel(t, ops):
    """A loop over the operands: computed as `base + j * step`, or loaded from the buffer
    after the first word. The results are stored after the operands."""
    w = width(t)
    gen = isinstance(ops, tuple)
    n = ops[2] if gen else len(ops)
    out = (8 + (0 if gen else 4 * n) + 15) // 16 * 16
    rt = REGS[t][0]
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf, %ad; .reg .u32 %j, %v; .reg .u16 %v16; .reg .pred %lp;",
             f" .reg .{rt} %a, %d;", " ld.param.u64 %buf, [pbuf];", " mov.u32 %j, 0;", "L0:"]
    if gen:
        lines.append(f" mad.lo.u32 %v, %j, {ops[1]}, {ops[0]};")
    else:
        lines += [" mul.wide.u32 %ad, %j, 4;", " add.u64 %ad, %buf, %ad;", " ld.global.u32 %v, [%ad+8];"]
    if w == 16:
        lines += [" cvt.u16.u32 %v16, %v;", " mov.b16 %a, %v16;", f" ex2.{mods(t)} %d, %a;",
                  " mov.b16 %v16, %d;", " mul.wide.u32 %ad, %j, 2;", " add.u64 %ad, %buf, %ad;",
                  f" st.global.b16 [%ad+{out}], %v16;"]
    else:
        lines += [" mov.b32 %a, %v;", f" ex2.{mods(t)} %d, %a;", " mov.b32 %v, %d;",
                  " mul.wide.u32 %ad, %j, 4;", " add.u64 %ad, %buf, %ad;",
                  f" st.global.b32 [%ad+{out}], %v;"]
    lines += [" add.u32 %j, %j, 1;", f" setp.lt.u32 %lp, %j, {n};", " @%lp bra L0;", " ret;", "}"]
    mem = struct.pack("<Q", 0) + (b"" if gen else b"".join(struct.pack("<I", v) for v in ops))
    return "\n".join(lines) + "\n", mem, out, n


def run_sweep(sw, opt="-O0"):
    t, _, ops = sw
    code, mem, out, n = sweep_kernel(t, ops)
    w = width(t) // 8
    data = launch(code, mem, out + w * n, opt, "ex2h-sweep")
    fmt = "<H" if w == 2 else "<I"
    operands = [ops[0] + j * ops[1] for j in range(n)] if isinstance(ops, tuple) else ops
    return [(a, struct.unpack_from(fmt, data, out + w * j)[0]) for j, a in enumerate(operands)]


# --- What is printed of the results -----------------------------------------------------------

class Stats:
    def __init__(self, f):
        self.f = f
        self.worst = (Fraction(0), None)
        self.steps = {}
        self.inf_from = None      # the least operand giving +Inf
        self.finite_max = None    # the largest operand giving a number
        self.zero_from = None     # the greatest operand giving +0
        self.sub = {"n": 0, "rz": 0, "undecided": 0, "refused": 0, "none": 0}
        self.nans = {}

    def add(self, a, r):
        f = self.f
        va, vr = decode(f, a), decode(f, r)
        if va[0] == "nan":
            self.nans[r] = self.nans.get(r, 0) + 1
            return
        if va[0] != "num" or (ftz_of(f) and abs(va[1]) < f.minnorm):
            return
        x = va[1]
        lo, hi = exp2_bounds(x)
        if vr[0] == "inf" and (self.inf_from is None or x < self.inf_from):
            self.inf_from = x
        if vr[0] == "num" and (self.finite_max is None or x > self.finite_max):
            self.finite_max = x
        if vr[0] == "zero" and (self.zero_from is None or x > self.zero_from):
            self.zero_from = x
        c = round_rn(f, lo)
        if x < 200 and c == round_rn(f, hi) and c[0] == "num" and c[1] >= f.minnorm:
            s = steps_between(f, c, vr)
            self.steps[s] = self.steps.get(s, 0) + 1
        if vr[0] == "num" and -200 < x and not refused_elem(f, ftz_of(f), a):
            err = max(abs(vr[1] - lo), abs(vr[1] - hi)) / lo
            if err > self.worst[0]:
                self.worst = (err, a)
        k = toward_zero(f, a) if not ftz_of(f) else None
        if k is not None:
            self.sub["n"] += 1
            self.sub["rz"] += k != "undecided" and r == k
            self.sub["undecided"] += k == "undecided"
            self.sub["refused"] += refused_elem(f, False, a)
            if k != "undecided":
                # Neither neighbour of 2^x in the format, k and k + 1 smallest subnormal
                # numbers (k alone if 2^x is one), is within the bound.
                lo, hi = exp2_bounds(x)
                e = BOUND[f.name]
                near = [k] + ([k + 1] if lo != k * f.minsub else [])
                self.sub["none"] += not any(lo * (1 - e) <= c * f.minsub <= hi * (1 + e)
                                            for c in near)


def ftz_of(f):
    return f is BF16


def index(f, v):
    """The place of a positive value among the encodings: `+0` 0, `+Inf` after the largest."""
    if v[0] == "zero":
        return 0
    if v[0] == "inf":
        return f.inf >> 0
    return ah.encode(f, v)


def steps_between(f, c, v):
    if v[0] == "nan" or ah.is_neg(v):
        return None
    return index(f, v) - index(f, c)


def show_x(x):
    return "none" if x is None else f"{float(x):.6g}"


# --- The cases --------------------------------------------------------------------------------

BEFORE, COMP = ab.BEFORE, ab.COMP


def case(t, a, src="reg", dst="reg", guard=None, regs=None):
    rt = REGS[t][0]
    return {"t": t, "a": a, "src": src, "dst": dst, "guard": guard, "regs": regs or (rt, rt)}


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
    return f"ex2.{mods(k['t'])} {s}{d}{g}{types}"


def before(k):
    return k["a"] if k["dst"] == "same" and k["src"] == "reg" else BEFORE[width(k["t"])]


def values(t):
    """Three operands: `1.5`, where `2^x` is no number of the format; `-3.25`; a negative
    signalling NaN. For the packed types two pairs of them, each element beside another."""
    f = elem(t)
    x, y, nan = num(f, Fraction(3, 2)), num(f, Fraction(-13, 4)), FIX0[f.name]
    if packed(t):
        return [(y << 16) | x, (x << 16) | nan]
    return [x, y, nan]


CASES = []
for t in FORMS:
    for a in values(t):
        for rd in REGS[t]:
            for ra in REGS[t]:
                CASES.append(case(t, a, regs=(rd, ra)))
        for g in (None, True, False):
            CASES += [case(t, a, guard=g), case(t, a, dst="same", guard=g)]
        for vt in REGS[t]:
            for c in "xyzw":
                for g in (None, True, False):
                    CASES.append(case(t, a, src=c, guard=g, regs=(REGS[t][0], vt)))
                for g in (None, True, False):
                    CASES.append(case(t, a, dst=c, guard=g, regs=(vt, REGS[t][0])))
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """D1: under a guard that does not hold, the second component of a `.v2` register, and
    the third and the fourth of a `.v4`, get the value of the first."""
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
            a = f"%a_{ra}"
            body.append(f" ld.global.b{w} {a}, [%buf+{slot(k['a'])}];")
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
        body.append(f" {guard}ex2.{mods(k['t'])} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def observe(cases=None, opt="-O0"):
    cases = CASES if cases is None else cases
    got = []
    for s in range(0, len(cases), 1000):
        part = cases[s:s + 1000]
        code, mem, out = cases_kernel(part)
        data = launch(code, b"".join(struct.pack("<Q", v) for v in mem), out + 32 * len(part),
                      opt, "ex2h-cases")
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


# --- Main -------------------------------------------------------------------------------------

def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail = 0
    scalar = {}
    for sw in SWEEPS:
        t, what, ops = sw
        f = elem(t)
        got = run_sweep(sw, opt)
        bad = 0
        stats = Stats(f)
        same = differ = 0
        refused = 0
        if opt != "-O0":
            base = dict(run_sweep(sw, "-O0"))
            diff = sum(base[a] != d for a, d in got)
            print(f"{'ok  ' if not diff else 'FAIL'}  ex2.{mods(t)}, {what}: with {opt} {diff} of"
                  f" {len(got)} results differ from those with -O0, bit for bit")
            fail |= diff != 0
        for a, d in got:
            good, nr = check(t, a, d)
            refused += nr != 0
            if not good:
                if bad < 10:
                    print(f"FAIL  ex2.{mods(t)} {a:#x}: the device gives {d:#x}, not an allowed result")
                bad += 1
            if packed(t):
                for i in range(2):
                    x, y = (a >> (16 * i)) & 0xffff, (d >> (16 * i)) & 0xffff
                    stats.add(x, y)
                    s = scalar.get(elem(t).name, {}).get(x)
                    if s is not None:
                        if s == y:
                            same += 1
                        else:
                            differ += 1
            else:
                stats.add(a, d)
                scalar.setdefault(f.name, {})[a] = d
        n = len(got)
        if bad:
            print(f"FAIL  ex2.{mods(t)}, {what}: {bad} of {n} not allowed")
            fail = 1
        else:
            print(f"ok    ex2.{mods(t)}, {what}: {n} operands, every result allowed, but"
                  f" {refused} refused (D36), whose results are 2^x rounded toward zero as recorded")
        if packed(t):
            print(f"ok    ex2.{mods(t)}, {what}: of the {same + differ} elements, {same} are the result"
                  f" of ex2.{mods(t[:-2])} for the same operand, {differ} are not")
        w = stats.worst
        print(f"ok    ex2.{mods(t)}, {what}: the largest relative error of a number defined by the model"
              f" {float(w[0]):.4g} (2^{math.log2(w[0]) if w[0] else float('-inf'):.3f}) at"
              f" {w[1] if w[1] is None else hex(w[1])}, the bound 2^{math.log2(BOUND[f.name]):.3f}")
        st = ", ".join(f"{k}: {v}" for k, v in sorted(stats.steps.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))
        print(f"ok    ex2.{mods(t)}, {what}: steps from RN(2^x), where it is known and a normal number: {st}")
        print(f"ok    ex2.{mods(t)}, {what}: +Inf from x = {show_x(stats.inf_from)}, a number up to"
              f" x = {show_x(stats.finite_max)}, +0 up to x = {show_x(stats.zero_from)};"
              f" {stats.sub['n']} elements for which 2^x is below the smallest normal number,"
              f" for {stats.sub['rz']} of them the result is 2^x rounded toward zero"
              f" ({stats.sub['undecided']} not decided by the enclosure); {stats.sub['refused']}"
              f" refused (D36), {stats.sub['n'] - stats.sub['refused']} defined; for"
              f" {stats.sub['none']} of them neither neighbour of 2^x in the format is within the"
              f" bound")
        if stats.sub["rz"] != stats.sub["n"]:
            print(f"FAIL  ex2.{mods(t)}, {what}: a result below the smallest normal number that is"
                  f" not 2^x rounded toward zero")
            fail = 1
        if stats.nans:
            print(f"ok    ex2.{mods(t)}, {what}: a NaN element gives " +
                  ", ".join(f"{b:#06x} {c} times" for b, c in sorted(stats.nans.items())))
    seen = set()
    seen_cases = observe(opt=opt)
    if opt != "-O0":
        base = observe(opt="-O0")
        diff = sum(x[1] != y[1] for x, y in zip(seen_cases, base))
        print(f"{'ok  ' if not diff else 'FAIL'}  the cases: with {opt} {diff} of {len(base)}"
              f" differ from -O0, bit for bit (the destination and the other components)")
        fail |= diff != 0
    for k, (d, others) in seen_cases:
        n = name(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = (d == before(k) if k["guard"] is False else allowed(k["t"], k["a"], d)) \
            and kept_others(k, others)
        dev = deviates(k)
        if dev:
            if d == dev[0] and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {before(k):#x}: {dev[1]})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {dev[0]:#x}")
                fail = 1
        elif good:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    print(f"ok    {len(seen)} cases")
    return fail


if __name__ == "__main__":
    sys.exit(main())
