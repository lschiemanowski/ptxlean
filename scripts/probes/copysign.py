#!/usr/bin/env python3
"""`copysign` on the device (PTX ISA 9.7.3.2).

```
copysign.type  d, a, b;

.type = { .f32, .f64 };
```

"Copy sign bit of a into value of b, and return the result as d." This runs both forms of
the section on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the
model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model, on the
bits of the operands: the sign bit of `a`, the highest, and every other bit of `b`. The
section names bits ("sign bit"), and has no NaN rule and no `.ftz`: so a NaN `a` gives its
sign bit like any other operand, and a NaN `b`, quiet or signalling, gives its exponent and
its payload; a subnormal `b` stays as it is. `a` and `b` are taken as the text has them: the
sign from the first source, the value from the second (the reverse of C's `copysign(x, y)`);
`tells_apart` checks that the cases can tell the two readings apart: of the 905 pairs of
registers of each type below (every pair of the 29 operands and the 64 random pairs), 876 give
another result read the other way round; the 29 pairs of an operand with itself cannot.

A constant: `0f` and `0d` are the bits they spell; a decimal constant is a double; a double
constant "is converted to the appropriate floating-point size" (4.5.2), to the nearest single
for `.f32`, a NaN with the upper bits of its payload, made quiet (the helpers of
`scripts/probes/add-float.py`).

The cases, for each of the two forms:

* every pair of 29 operands (`operands`), each as `a` and as `b`: both zeros, the smallest
  and the largest subnormal number of either sign, the smallest normal number of either sign,
  one, minus one, two, minus three, the largest number of either sign, both infinities, and
  13 NaNs, quiet and signalling, of either sign, with several payloads; and 64 pairs of
  pseudo-random bits from a fixed seed (905 pairs of registers for each type);
* the same register as both sources (`copysign x, x` is `x`);
* each source as a constant (`0f` and `0d` for `.f32`, `0d` for `.f64`, and decimal ones),
  among them NaNs of either kind and sign, and both sources constants;
* each source a register that a `mov` of a constant wrote just before, whose value the
  assembler knows, NaNs among them;
* registers of the bit-size type of the size as either source and as the destination;
* a component of a vector register as either source (`.x` and `.y` of a `.v2`, `.z` and `.w`
  of a `.v4` with `.f32`), without a guard and under one that holds and one that does not;
* the destination the same register as `a`, or as `b`, without a guard and under a guard
  that holds and one that does not; a guard that holds and one that does not on a register
  destination;
* a component as the destination, the same components, without a guard, under a guard that
  holds and under one that does not (`docs/deviations.md`, D1), with NaN operands too.

And `ptxas` is asked whether it takes both forms with eight pairs of a PTX version and a
target (`GATING`), from PTX 6.3 with `sm_75` to PTX 9.2 with `sm_120a`.

Each component of a vector register starts with a value of its own (`COMP`), and the
destination with `BEFORE`, so that the source of a copied value can be told.

A register operand is loaded from memory (`ld.global.b32`, `.b64`), and a component through a
scalar register and a `mov`, so that the assembler does not know its value.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant (`0f`) in `copysign.f64`. The section has no such operand; the device's reading is
recorded, and the case fails if a later toolkit changes it.

**Where the device does not do what the section says**, `deviates` says what was observed and
the entry of `docs/deviations.md`; the model does not define those forms (D1). Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes it.

  copysign.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  copysign.py --record   print what the device gives beside what the section says
  copysign.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

CUDA, TMP = af.CUDA, af.TMP
F32, F64 = af.F32, af.F64
num, const_bits, is_nan = af.num, af.const_bits, af.is_nan
r, cr, k0f, k0d, kdec = af.r, af.cr, af.k0f, af.k0d, af.kdec

BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
# The value each component of a vector register starts with, other than the destination.
COMP = {32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444},
        64: {"x": 0x1111111111111111, "y": 0x2222222222222222}}


# --- The reference ------------------------------------------------------------------------------

def copysign_bits(f, a, b):
    """The bits the section gives: the sign bit of `a` and every other bit of `b`."""
    return (a & f.sign) | (b & (f.sign - 1))


def swapped_bits(f, a, b):
    """The other reading, C's `copysign(a, b)`: the sign of `b` and the rest of `a`."""
    return copysign_bits(f, b, a)


# --- The cases ----------------------------------------------------------------------------------

def case(t, a, b, dst="reg", guard=None, regs=None):
    """One instruction: `copysign.t dst, a, b`. `dst` is a register (`reg`), a component of a
    vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a `.v4`), or the
    register of `a` or of `b` (`same:a`, `same:b`). `a` and `b` are registers, components
    (`cr`), registers a `mov` of a constant wrote (`kr`), constants, or `("samereg",)` for `b`:
    the register of `a`. `guard` is None, True or False. `regs` are the types of the registers
    of `dst`, `a` and `b`."""
    return {"t": t, "a": a, "b": b, "dst": dst, "guard": guard, "regs": regs or (t, t, t)}


def width(t):
    return 32 if t == "f32" else 64


def fmt(t):
    return F32 if t == "f32" else F64


def kr(v): return ("kreg", v)


SAME = ("samereg",)


def operand_bits(k, o):
    if o == SAME:
        return operand_bits(k, k["a"])
    if o[0] in ("reg", "creg", "kreg"):
        return o[1]
    return const_bits(k["t"], o[1])


def show_operand(k, o):
    w = width(k["t"])
    if o == SAME:
        return "the same register"
    if o[0] == "reg":
        return f"{o[1]:#0{w // 4 + 2}x}"
    if o[0] == "creg":
        return f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
    if o[0] == "kreg":
        return f"{o[1]:#0{w // 4 + 2}x} moved into the register"
    return f"const {o[1][1]}"


def name(k):
    where = {"reg": "", "same:a": " to a", "same:b": " to b"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    t = k["t"]
    types = "" if k["regs"] == (t, t, t) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"copysign.{t} {show_operand(k, k['a'])}, {show_operand(k, k['b'])}{where}{g}{types}"


def before(k):
    if k["dst"] == "same:a":
        return operand_bits(k, k["a"])
    if k["dst"] == "same:b":
        return operand_bits(k, k["b"])
    return BEFORE[width(k["t"])]


def spec(k):
    """The bits the section gives."""
    if k["guard"] is False:
        return before(k)
    return copysign_bits(fmt(k["t"]), operand_bits(k, k["a"]), operand_bits(k, k["b"]))


def operands(f):
    """The operands every form is run with, as bits: each is taken as `a` and as `b`."""
    n = lambda x: num(f, x)
    s = f.sign
    out = [0, s,                                   # both zeros
           1, s | 1,                               # the smallest subnormal number
           (1 << f.m) - 1, s | ((1 << f.m) - 1),   # the largest subnormal number
           1 << f.m, s | (1 << f.m),               # the smallest normal number
           n(1), n(-1), n(2), n(-3),
           n(f.maxf), n(-f.maxf),                  # the largest number of either sign
           f.inf, f.inf | s]                       # both infinities
    # NaNs: quiet and signalling, of either sign, with payloads.
    q = f.inf | (1 << (f.m - 1))
    out += [q, q | s, q | 0x12345, q | s | 0x2a5, f.inf | 1, f.inf | s | 1, f.inf | 0x12345,
            f.inf | s | 0x12345, f.inf | (1 << (f.m - 2)), f.inf | s | ((1 << f.m) - 1),
            f.inf | ((1 << f.m) - 1), q | (0x5a5a5 << 4), f.inf | s | (0x5a5a5 << 4),
            q | s | ((1 << f.m) - 1)]
    return list(dict.fromkeys(out))


def forms():
    return ["f32", "f64"]


CASES = []
for t in forms():
    f = fmt(t)
    ops = operands(f)
    for a in ops:
        for b in ops:
            CASES.append(case(t, r(a), r(b)))
    rng = random.Random(97302 + f.w)
    for _ in range(64):
        CASES.append(case(t, r(rng.getrandbits(f.w)), r(rng.getrandbits(f.w))))
    # The same register as both sources.
    for a in ops:
        CASES.append(case(t, r(a), SAME))

for t in forms():
    K = dict(t=t)
    f = fmt(t)
    x, y = num(f, -2), num(f, 3)                  # numbers of either sign
    sub = 3                                       # a positive subnormal number
    nan = f.inf | f.sign | 1                      # a negative signalling NaN
    q = f.inf | (1 << (f.m - 1)) | 0x2a5          # a positive quiet NaN with payload
    sn = f.inf | 0x12345                          # a positive signalling NaN with payload
    bits_reg = f"b{width(t)}"
    # Constants.
    if t == "f32":
        consts = [k0f(0xc0800000), k0f(0x40000000), k0f(0x80000000), k0f(0x00000001),
                  k0f(0x80000003), k0f(0xff800000), k0f(0x7f7fffff), k0f(0x7fc12345),
                  k0f(0xffc00001), k0f(0xff800001), k0f(0x7f800001), kdec("2.25"),
                  kdec("-2.75"), kdec("0.1"),
                  k0d(0xbfb999999999999a), k0d(0x8000000000000000), k0d(0xfff8000000000123),
                  k0d(0x7ff0000000000001), k0d(0xc010000000000000), k0d(0x3690000000000000)]
    else:
        consts = [k0d(0xc010000000000000), k0d(0x4000000000000000), k0d(0x8000000000000000),
                  k0d(0x8000000000000003), k0d(0xfff0000000000000), k0d(0x7fefffffffffffff),
                  k0d(0x7ff8000000012345), k0d(0xfff8000000000123), k0d(0xfff0000000000001),
                  k0d(0x7ff0000000000001), k0d(0x0000000000000001), kdec("2.25"),
                  kdec("-2.75"), kdec("0.1")]
    for c in consts:
        for o in [x, y, sub, nan, q, sn]:
            CASES += [case(a=c, b=r(o), **K), case(a=r(o), b=c, **K)]
    for c in consts[:6] + consts[7:10]:
        for c2 in [consts[0], consts[1], consts[8]]:
            CASES += [case(a=c, b=c2, **K)]
    # A register that a `mov` of a constant wrote just before.
    for v in [x, y, sub, nan, q, sn, f.inf | f.sign | (1 << (f.m - 1)) | 0x123]:
        for o in [x, y, nan, q]:
            CASES += [case(a=kr(v), b=r(o), **K), case(a=r(o), b=kr(v), **K)]
        CASES += [case(a=kr(v), b=kr(x), **K), case(a=kr(y), b=kr(v), **K)]
    # Registers of the bit-size type.
    for regs in [(t, bits_reg, t), (t, t, bits_reg), (bits_reg, t, t),
                 (bits_reg, bits_reg, bits_reg)]:
        CASES += [case(a=r(x), b=r(y), regs=regs, **K), case(a=r(y), b=r(nan), regs=regs, **K),
                  case(a=r(nan), b=r(q), regs=regs, **K)]
    # Components as a source, without a guard, under one that holds and one that does not.
    for g in (None, True, False):
        CASES += [case(a=cr(x, "x"), b=r(y), guard=g, **K), case(a=cr(x, "y"), b=r(sn), guard=g, **K),
                  case(a=r(y), b=cr(x, "x"), guard=g, **K), case(a=r(x), b=cr(nan, "y"), guard=g, **K),
                  case(a=cr(nan, "y"), b=cr(q, "x"), guard=g, **K)]
        if t == "f32":
            CASES += [case(a=cr(x, "z", "v4"), b=r(y), guard=g, **K),
                      case(a=r(nan), b=cr(sub, "w", "v4"), guard=g, **K)]
    # Guards on a register destination; the destination as a source.
    for a, b in [(x, y), (y, sub), (nan, q), (q, sn)]:
        for g in (None, True, False):
            CASES += [case(a=r(a), b=r(b), guard=g, dst="same:a", **K),
                      case(a=r(a), b=r(b), guard=g, dst="same:b", **K)]
        CASES += [case(a=r(a), b=r(b), guard=True, **K), case(a=r(a), b=r(b), guard=False, **K)]
    # A component of a vector register as destination, with and without a guard; with NaN
    # operands too.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), b=r(y), dst=d, **K), case(a=r(x), b=r(y), dst=d, guard=True, **K),
                  case(a=r(x), b=r(y), dst=d, guard=False, **K),
                  case(a=r(nan), b=r(sn), dst=d, **K)]
# The examples of the section, `copysign.f32 x, y, z;` and `copysign.f64 A, B, C;`: in the
# forms above.

CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def tells_apart():
    """For each form: how many of the pairs of registers (every pair of `operands` and the
    random pairs; a register destination of the type, no guard) give another result read the
    other way round, and how many such pairs there are."""
    out = {}
    for t in forms():
        f = fmt(t)
        pairs = [k for k in CASES if k["t"] == t and k["a"][0] == "reg" and k["b"][0] == "reg"
                 and k["dst"] == "reg" and k["guard"] is None and k["regs"] == (t, t, t)]
        out[t] = (sum(1 for k in pairs
                      if copysign_bits(f, k["a"][1], k["b"][1]) != swapped_bits(f, k["a"][1], k["b"][1])),
                  len(pairs))
    return out


def deviates(k, opt="-O0"):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`COMP`: each
      component starts with a value of its own). The first component keeps its value, and so
      do the components that are not the destination."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return COMP[width(k["t"])]["x"], "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `copysign.f64`. The model does not define it (`STRICTER`); the device's reading is recorded:
# its 32 bits extended with zeros, as for `add.f64` and `abs.f64`.
STRICT_CASES = [case("f64", k0f(0x80000000), r(num(F64, 3))),
                case("f64", r(num(F64, -2)), k0f(0x40000000)),
                case("f64", r(num(F64, -2)), k0f(0xff800001))]


def strict_reading(k):
    def bits(o):
        if o[0] == "const":
            return int(o[1][1][2:], 16)
        return o[1]
    return copysign_bits(F64, bits(k["a"]), bits(k["b"]))


# --- Versions and targets ------------------------------------------------------------------------

# "Introduced in PTX ISA version 2.0", "Requires sm_20 or higher". The `ptxas` at hand takes no
# target below `sm_75`; these pairs of version and target, which it knows, take both forms. They
# are the pairs of `validOn` in `Tests/Instructions/CopySign.lean`.
GATING = [("6.3", "sm_75"), ("7.0", "sm_75"), ("7.0", "sm_80"), ("8.0", "sm_90a"),
          ("8.6", "sm_100"), ("9.2", "sm_120"), ("9.2", "sm_120f"), ("9.2", "sm_120a")]


def gating():
    """For each pair and type: whether `ptxas` takes a kernel with one `copysign`."""
    out = []
    for v, target in GATING:
        for t in forms():
            src = os.path.join(TMP, "gating.ptx")
            open(src, "w").write(f".version {v}\n.target {target}\n.address_size 64\n"
                                 f".visible .entry k() {{ .reg .{t} %x; copysign.{t} %x, %x, %x; ret; }}\n")
            ok = subprocess.run([f"{CUDA}/bin/ptxas", "-arch=" + target, "-o", os.path.join(TMP, "gating.o"), src],
                                capture_output=True).returncode == 0
            out.append((v, target, t, ok))
    return out


# --- The device ---------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each), and
    where the results begin. A result has 32 bytes: the destination, and for a component the
    other components of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t};")
        if t.endswith("32"):
            lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t}, %wb_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(k, o, rt, which):
        w = width(k["t"])
        if o[0] == "const":
            return o[1][1]
        reg = f"%{which}_{rt}"
        if o[0] == "kreg":
            body.append(f" mov.b{w} {reg}, {o[1]:#x};")
            return reg
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec = o
            v = f"%{('v' if vec == 'v2' else 'w') + which}_{rt}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {COMP[w][c]};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, ra, rb = k["regs"]
        a = source(k, k["a"], ra, "a")
        b = a if k["b"] == SAME else source(k, k["b"], rb, "b")
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same:a":
            dst = a
        elif k["dst"] == "same:b":
            dst = b
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            kind, comp = k["dst"].split(":")
            vec = f"%v_{rd}" if kind == "comp" else f"%w_{rd}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{c}" for c in comps if c != comp]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {vec}.{c}, {COMP[w][c]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}copysign.{k['t']} {dst}, {a}, {b};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "copysign.ptx"), os.path.join(TMP, "copysign.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 32 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    got = []
    for i, k in enumerate(cases):
        mask = 2 ** width(k["t"]) - 1
        vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
        got.append((vals[0] & mask, [v & mask for v in vals[1:]]))
    return got


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components of the
    vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], runner, opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep the values they started with."""
    if k["dst"].startswith("comp"):
        kind, comp = k["dst"].split(":")
        comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
        rest = [c for c in comps if c != comp]
        return all(o == COMP[width(k["t"])][c] for o, c in zip(others, rest))
    return True


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    apart = tells_apart()
    for t, (n, of) in apart.items():
        if n < 100:
            print(f"FAIL  copysign.{t}: only {n} of {of} register pairs tell the two readings apart")
            fail = 1
        else:
            print(f"ok    copysign.{t}: {n} of {of} register pairs tell the sign of a from the sign of b")
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = d == want and kept_others(k, others)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {want:#x}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k, opt) and deviates(k, opt)[0] != want:
            rec, entry = deviates(k, opt)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {want:#x}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {want:#x}")
                fail = 1
        elif good:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {want:#x}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    for v, target, t, ok in gating():
        if ok:
            print(f"ok    ptxas takes copysign.{t} with PTX {v} and {target}")
        else:
            print(f"FAIL  ptxas does not take copysign.{t} with PTX {v} and {target}")
            fail = 1
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), strict_reading(k)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {reading:#x}")
        elif d == reading:
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {reading:#x}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
