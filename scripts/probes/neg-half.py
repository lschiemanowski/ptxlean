#!/usr/bin/env python3
"""Half-precision `neg` on the device (PTX ISA 9.7.4.5).

```
neg{.ftz}.f16    d, a;
neg{.ftz}.f16x2  d, a;
neg.bf16         d, a;
neg.bf16x2       d, a;
```

"Negate the sign of `a` and store the result in `d`." For `.f16x2` and `.bf16x2`,
"`fA[0] = a[0:15]; fA[1] = a[16:31]`" and `d[i] = -fA[i]`. This runs the six forms of the
section on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the
model is of, and compares every result with what the section says.

**The reference** is computed here from the text of the spec, not from the model: an element
is decoded into a value (a `Fraction`, a zero with its sign, an infinity, a NaN), its sign
is changed, and it is encoded again, in binary16 for `.f16` and `.f16x2` and in the format of
8 exponent and 7 fraction bits for `.bf16` and `.bf16x2`. The rules taken from the spec:

* `-a` is exact: the negation of a number of the format is a number of the format, a zero is
  the zero of the other sign, an infinity the infinity of the other sign;
* `.ftz`: "`neg.ftz.{f16, f16x2}` flushes subnormal inputs and results to sign-preserving
  zero": a subnormal element is the zero of its sign, which is then negated; the negation of
  an element that is not subnormal is not subnormal;
* a NaN: "NaN inputs yield an unspecified NaN": some NaN of the format, element by element
  for a packed type. What the device gives is printed beside it.

The section has no constant operand, and `ptxas` takes none (the cases `negh-constant` and
the like of `scripts/probes/instructions.sh`).

Two parts.

**Every operand** (`table`): one thread runs, in a loop, `neg.f16`, `neg.ftz.f16` and
`neg.bf16` on each of the 65,536 values of 16 bits, and `neg.f16x2`, `neg.ftz.f16x2` and
`neg.bf16x2` on 131,648 values of 32 bits: each of the 65,536 values in element 0 with
`0x7fc1` in element 1 (a NaN in both formats), each of the 65,536 in element 1 with
`0x0001` in element 0 (the smallest subnormal number in both formats), and a grid of 24
values in element 0 against the same 24 in element 1 (`GRID`). The operand is computed in a
register from the counter of the loop, or for the grid loaded from memory.
`scripts/probes/neg-half-table.py` writes these results into
`Tests/Instructions/NegHalfTable.lean`.

**The operands and destinations** (`CASES`), for each of the six forms, on the values of
`values`: both zeros, the smallest and the largest subnormal number and the smallest normal
number of either sign, one, minus one, the largest number of either sign, both infinities,
quiet and signalling NaNs of either sign with payloads, and for the packed types the same
values in element 0 against a short list in element 1; and on one value or two:

* registers of each type the section allows (`.f16` and `.b16` for `.f16`; `.b32` for
  `.f16x2`; `.b16` for `.bf16`; `.b32` for `.bf16x2`) as the source and as the destination,
  and for `.f16x2` an `.f16x2` register, which `ptxas` takes and the section does not
  (`strict`: recorded, not defined);
* components of vector registers as the source (`.x` and `.y` of a `.v2`, `.z` and `.w` of
  a `.v4`, of each element type the section allows, and `.f16x2` for `.f16x2`, `strict`);
* a guard that holds and one that does not, on a register destination, with a register as
  the source and with a component as the source (`.y` of a `.v2`, `.w` of a `.v4`, of each
  element type);
* a component of a vector register as destination: the first and the second of a `.v2`,
  the third and the fourth of a `.v4`, of each element type, without a guard, with a guard
  that holds and with one that does not (`docs/deviations.md`, D1);
* the destination as the source.

A register operand is loaded from memory (`ld.global.b16`, `.b32`), and a component through
a scalar register and a `mov` (`docs/deviations.md`, A10), so that the assembler does not
know its value. The guards are uniform across the warp (one thread runs).

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded.

  neg-half.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  neg-half.py --record   print what the device gives beside what the section says
  neg-half.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import os, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

FMT = {"f16": (5, 10), "bf16": (8, 7)}
TYPES = ["f16", "f16x2", "bf16", "bf16x2"]
# The six forms of the section: (type, ftz).
FORMS = [("f16", False), ("f16", True), ("f16x2", False), ("f16x2", True),
         ("bf16", False), ("bf16x2", False)]


# --- The formats ----------------------------------------------------------------------------

class F:
    def __init__(self, name):
        self.name = name
        self.e, self.m = FMT[name]
        self.w = 1 + self.e + self.m
        self.bias = 2 ** (self.e - 1) - 1
        self.emin = 1 - self.bias
        self.sign = 1 << (self.w - 1)
        self.inf = ((1 << self.e) - 1) << self.m
        self.minnorm = Fraction(2) ** self.emin
        self.minsub = Fraction(2) ** (self.emin - self.m)


F16, BF16 = F("f16"), F("bf16")


def elem(t):
    return F16 if t in ("f16", "f16x2") else BF16


def packed(t):
    return t.endswith("x2")


def width(t):
    return 32 if packed(t) else 16


def decode(f, bits):
    """('nan',) | ('inf', neg) | ('zero', neg) | ('num', Fraction)."""
    neg = bool(bits & f.sign)
    ex = (bits >> f.m) & ((1 << f.e) - 1)
    fr = bits & ((1 << f.m) - 1)
    if ex == (1 << f.e) - 1:
        return ("nan",) if fr else ("inf", neg)
    if ex == 0:
        if fr == 0:
            return ("zero", neg)
        v = Fraction(fr) * f.minsub
    else:
        v = Fraction(2 ** f.m + fr) * Fraction(2) ** (ex - f.bias - f.m)
    return ("num", -v if neg else v)


def encode(f, v):
    """The bits of a value the format holds exactly."""
    if v[0] == "zero":
        return f.sign if v[1] else 0
    if v[0] == "inf":
        return f.inf | (f.sign if v[1] else 0)
    x = v[1]
    neg, a = x < 0, abs(x)
    if a < f.minnorm:
        n = a / f.minsub
        assert n.denominator == 1
        out = int(n)
    else:
        e = a.numerator.bit_length() - a.denominator.bit_length()
        while Fraction(2) ** e > a:
            e -= 1
        while Fraction(2) ** (e + 1) <= a:
            e += 1
        n = a / Fraction(2) ** (e - f.m)
        assert n.denominator == 1 and 2 ** f.m <= n < 2 ** (f.m + 1)
        out = ((e + f.bias) << f.m) | (int(n) - 2 ** f.m)
    return out | (f.sign if neg else 0)


def neg_value(f, ftz, v):
    """What the section gives for a decoded element: a decoded value, or ('nan',)."""
    if ftz and v[0] == "num" and abs(v[1]) < f.minnorm:
        v = ("zero", v[1] < 0)
    if v[0] == "nan":
        return v
    if v[0] in ("zero", "inf"):
        r = (v[0], not v[1])
    else:
        r = ("num", -v[1])
    assert not (ftz and r[0] == "num" and abs(r[1]) < f.minnorm), "a subnormal result with .ftz"
    return r


def neg_bits(f, ftz, a):
    """The bits the section gives for the bits of an element, or None for a NaN."""
    r = neg_value(f, ftz, decode(f, a))
    return None if r[0] == "nan" else encode(f, r)


def is_nan(f, bits):
    return decode(f, bits)[0] == "nan"


def spec_of(t, ftz, a):
    """For a scalar type the bits or None for a NaN; for a packed type a list of two."""
    f = elem(t)
    if packed(t):
        return [neg_bits(f, ftz, (a >> (16 * i)) & 0xffff) for i in range(2)]
    return neg_bits(f, ftz, a)


def agrees(t, want, got):
    f = elem(t)
    if isinstance(want, list):
        return all((got >> (16 * i)) & 0xffff == w if w is not None
                   else is_nan(f, (got >> (16 * i)) & 0xffff) for i, w in enumerate(want))
    if want is None:
        return is_nan(f, got)
    return got == want


def show(want):
    if isinstance(want, list):
        return "(" + ", ".join("a NaN" if w is None else f"{w:#06x}" for w in want) + ")"
    return "a NaN" if want is None else f"{want:#x}"


# --- Every operand --------------------------------------------------------------------------

# The grid of the packed types: values of 16 bits that are special in one format or the
# other, each in element 0 against each in element 1.
GRID = [0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x007f, 0x0080,
        0x8080, 0x3c00, 0xbc00, 0x3f80, 0x7bff, 0xfbff, 0x7f7f, 0x7c00, 0xfc00, 0x7f80,
        0x7e00, 0x7fc0, 0xfe01, 0x7c01]
SWEEP0_HIGH = 0x7fc1   # element 1 while element 0 takes every value
SWEEP1_LOW = 0x0001    # element 0 while element 1 takes every value


def table_operands():
    """The operands of the packed table, in order."""
    return ([i | (SWEEP0_HIGH << 16) for i in range(65536)] +
            [SWEEP1_LOW | (i << 16) for i in range(65536)] +
            [lo | (hi << 16) for hi in GRID for lo in GRID])


TABLE_PTX = """.version 9.2
.target sm_120
.address_size 64
.visible .entry s(.param .u64 pbuf) {
 .reg .u64 %buf, %addr, %off; .reg .u32 %i; .reg .u16 %u; .reg .pred %p;
 .reg .b16 %a, %bf; .reg .f16 %fa, %fd, %fz;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %i, 0;
L:
 cvt.u16.u32 %u, %i;
 mov.b16 %a, %u;
 mov.b16 %fa, %a;
 neg.f16 %fd, %fa;
 neg.ftz.f16 %fz, %fa;
 neg.bf16 %bf, %a;
 mul.wide.u32 %off, %i, 8;
 add.u64 %addr, %buf, %off;
 st.global.b16 [%addr], %a;
 st.global.b16 [%addr+2], %fd;
 st.global.b16 [%addr+4], %fz;
 st.global.b16 [%addr+6], %bf;
 add.u32 %i, %i, 1;
 setp.lt.u32 %p, %i, 65536;
 @%p bra L;
 ret;
}
.visible .entry p(.param .u64 pbuf, .param .u64 pgrid) {
 .reg .u64 %buf, %grid, %addr, %off; .reg .u32 %i, %j; .reg .b32 %a, %d, %z, %b; .reg .pred %p, %q;
 ld.param.u64 %buf, [pbuf];
 ld.param.u64 %grid, [pgrid];
 mov.u32 %i, 0;
L:
 setp.lt.u32 %q, %i, 65536;
 @%q or.b32 %a, %i, SWEEP0;
 @%q bra RUN;
 setp.lt.u32 %q, %i, 131072;
 @!%q bra GRID;
 sub.u32 %j, %i, 65536;
 shl.b32 %j, %j, 16;
 or.b32 %a, %j, SWEEP1;
 bra RUN;
GRID:
 sub.u32 %j, %i, 131072;
 mul.wide.u32 %off, %j, 4;
 add.u64 %addr, %grid, %off;
 ld.global.b32 %a, [%addr];
RUN:
 neg.f16x2 %d, %a;
 neg.ftz.f16x2 %z, %a;
 neg.bf16x2 %b, %a;
 mul.wide.u32 %off, %i, 16;
 add.u64 %addr, %buf, %off;
 st.global.b32 [%addr], %a;
 st.global.b32 [%addr+4], %d;
 st.global.b32 [%addr+8], %z;
 st.global.b32 [%addr+12], %b;
 add.u32 %i, %i, 1;
 setp.lt.u32 %p, %i, COUNT;
 @%p bra L;
 ret;
}
"""


def runner():
    path = os.path.join(TMP, "kernelrun")
    if not os.path.exists(path):
        subprocess.run(["gcc", "-O1", "-o", path, os.path.join(HERE, "kernelrun.c"),
                        f"-I{CUDA}/include", "-lcuda"], check=True)
    return path


def launch(image, entry, hexin, size, args):
    res = subprocess.run([runner(), image, entry, hexin, str(size)] + args,
                         capture_output=True, text=True, check=True).stdout
    return bytes(int(x, 16) for x in res.split())


def table(opt="-O0"):
    """The scalar records (a, neg.f16, neg.ftz.f16, neg.bf16) and the packed records
    (a, neg.f16x2, neg.ftz.f16x2, neg.bf16x2), from the device."""
    ops = table_operands()
    src, image = os.path.join(TMP, "table.ptx"), os.path.join(TMP, "table.o")
    code = (TABLE_PTX.replace("SWEEP0", str(SWEEP0_HIGH << 16)).replace("SWEEP1", str(SWEEP1_LOW))
            .replace("COUNT", str(len(ops))))
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    data = launch(image, "s", "", 65536 * 8, ["p:0"])
    scalar = [struct.unpack_from("<HHHH", data, 8 * i) for i in range(65536)]
    grid = ops[131072:]
    gsize = 4 * len(grid)
    psize = 16 * len(ops)
    hexin = b"".join(struct.pack("<I", v) for v in grid).hex()
    data = launch(image, "p", hexin, gsize + psize, [f"p:{gsize}", "p:0"])
    pk = [struct.unpack_from("<IIII", data, gsize + 16 * i) for i in range(len(ops))]
    assert [r[0] for r in scalar] == list(range(65536)), "the scalar operands are not 0 to 65535"
    assert [r[0] for r in pk] == ops, "the packed operands are not those of the table"
    return scalar, pk


# --- The operands and destinations ----------------------------------------------------------

def values(f):
    """Elements of every kind: zeros, subnormal and normal numbers at the edges, one, the
    largest number, infinities, NaNs quiet and signalling of either sign with payloads."""
    q = f.inf | (1 << (f.m - 1))
    maxf = f.inf - 1
    return [0, f.sign, 1, f.sign | 1, (1 << f.m) - 1, f.sign | ((1 << f.m) - 1),
            1 << f.m, f.sign | (1 << f.m), encode(f, ("num", Fraction(1))),
            encode(f, ("num", Fraction(-1))), encode(f, ("num", Fraction(3, 4))), maxf,
            f.sign | maxf, f.inf, f.sign | f.inf, q, q | f.sign, q | 0x15, f.inf | 1,
            f.sign | f.inf | 0x2a]


def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2", vt=None): return ("creg", v, comp, vec, vt)


def default_reg(t):
    return {"f16": "f16", "f16x2": "b32", "bf16": "b16", "bf16x2": "b32"}[t]


def case(t, ftz, a, dst="reg", guard=None, regs=None, dvt=None):
    """One instruction: `neg{.ftz}.t dst, a`. `dst` is a register (`reg`), a component of a
    vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a `.v4`), whose
    element type is `dvt` (the register type of the destination if None), or the register of
    `a` (`same`). `a` is a register or a component (`cr`). `guard` is None, True or False.
    `regs` are the types of the registers of `dst` and `a`."""
    rt = default_reg(t)
    return {"t": t, "ftz": ftz, "a": a, "dst": dst, "guard": guard, "regs": regs or (rt, rt),
            "dvt": dvt}


def mods(k):
    return ("ftz." if k["ftz"] else "") + k["t"]


def name(k):
    w = width(k["t"])
    o = k["a"]
    if o[0] == "reg":
        src = f"{o[1]:#0{w // 4 + 2}x}"
    else:
        _, v, comp, vec, vt = o
        src = f"{v:#0{w // 4 + 2}x} in .{comp} of a .{vec} .{vt or default_reg(k['t'])}"
    where = {"reg": "", "same": " to itself"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'} .{k['dvt'] or k['regs'][0]}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    rt = default_reg(k["t"])
    types = "" if k["regs"] == (rt, rt) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"neg.{mods(k)} {src}{where}{g}{types}"


BEFORE = {16: 0x0B0A, 32: 0x0D0C0B0A}
OTHER = {16: 0x1111, 32: 0x11111111}


def before(k):
    return k["a"][1] if k["dst"] == "same" else BEFORE[width(k["t"])]


def spec(k):
    if k["guard"] is False:
        return before(k)
    return spec_of(k["t"], k["ftz"], k["a"][1])


def element_types(t):
    """The register types the section allows for the operands of type `t`."""
    return {"f16": ["f16", "b16"], "f16x2": ["b32"], "bf16": ["b16"], "bf16x2": ["b32"]}[t]


def operand_values(t, ftz):
    f = elem(t)
    vs = values(f)
    if not packed(t):
        return vs
    second = [0, 1, f.sign | 1, encode(f, ("num", Fraction(1))), f.inf, f.inf | (1 << (f.m - 1))]
    both = [lo | (hi << 16) for hi in second for lo in vs] + [hi | (lo << 16) for hi in second
                                                              for lo in vs]
    return list(dict.fromkeys(both))


def all_cases():
    out = []
    for t, ftz in FORMS:
        f = elem(t)
        for a in operand_values(t, ftz):
            out.append(case(t, ftz, r(a)))
        # One value or two for the rest: a subnormal number (where `.ftz` changes it) and a
        # NaN; for the packed types the two in the two elements.
        sub = (1 << f.m) - 1
        nan = f.inf | (1 << (f.m - 1)) | 5
        pick = [sub | (nan << 16), nan | (f.sign << 16)] if packed(t) else [sub, f.sign | nan]
        ets = element_types(t)
        for a in pick:
            for rd in ets:
                for ra in ets:
                    if (rd, ra) != (default_reg(t), default_reg(t)):
                        out.append(case(t, ftz, r(a), regs=(rd, ra)))
            if t == "f16x2":
                for regs in [("f16x2", "f16x2"), ("b32", "f16x2"), ("f16x2", "b32")]:
                    out.append(case(t, ftz, r(a), regs=regs))
            for vt in ets + (["f16x2"] if t == "f16x2" else []):
                for comp, vec in [("x", "v2"), ("y", "v2"), ("z", "v4"), ("w", "v4")]:
                    out.append(case(t, ftz, cr(a, comp, vec, vt)))
                for comp, vec in [("y", "v2"), ("w", "v4")]:
                    for g in (True, False):
                        out.append(case(t, ftz, cr(a, comp, vec, vt), guard=g))
            for g in (True, False):
                out.append(case(t, ftz, r(a), guard=g))
                out.append(case(t, ftz, r(a), dst="same", guard=g))
            out.append(case(t, ftz, r(a), dst="same"))
            for vt in ets + (["f16x2"] if t == "f16x2" else []):
                for dst in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
                    for g in (None, True, False):
                        out.append(case(t, ftz, r(a), dst=dst, guard=g, dvt=vt))
    return out


CASES = all_cases()


def strict(k):
    """A case `ptxas` takes and the section does not have: an `.f16x2` register, or a
    component of a `.v2` or `.v4 .f16x2` one, as an operand of `neg.f16x2`, whose operands
    "have `.b32` type" (9.7.4.5). The model does not define it (`STRICTER`); what the device
    gives is compared with the section all the same, and recorded."""
    return ("f16x2" in k["regs"] or (k["a"][0] == "creg" and k["a"][4] == "f16x2") or
            (k["dst"].startswith("comp") and k["dvt"] == "f16x2"))


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`); the first
      keeps its value."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[width(k["t"])], "D1"
    return None


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs = sorted({x for k in cases for x in k["regs"]})
    vts = sorted({k["a"][4] or default_reg(k["t"]) for k in cases if k["a"][0] == "creg"} |
                 {k["dvt"] or k["regs"][0] for k in cases if k["dst"].startswith("comp")})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b16 %o16; .reg .b32 %o32;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t};")
    for t in vts:
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t};")
        lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, ra = k["regs"]
        o = k["a"]
        reg = f"%a_{ra}"
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec, vt = o
            vt = vt or default_reg(k["t"])
            v = f"%{'va' if vec == 'v2' else 'wa'}_{vt}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {OTHER[w]};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            a = f"{v}.{comp}"
        else:
            a = reg
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same":
            dst = a
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            kind, comp = k["dst"].split(":")
            vt = k["dvt"] or rd
            vec = f"%v_{vt}" if kind == "comp" else f"%w_{vt}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{c}" for c in comps if c != comp]
            for x in others:
                body.append(f" mov.b{w} {x}, {OTHER[w]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        body.append(f" {guard}neg.{mods(k)} {dst}, {a};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, x in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {x}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, opt):
    src, image = os.path.join(TMP, "neg.ptx"), os.path.join(TMP, "neg.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 32 * len(cases)
    hexin = b"".join(struct.pack("<Q", v) for v in mem).hex()
    data = launch(image, "k", hexin, size, ["p:0"])
    got = []
    for i, k in enumerate(cases):
        mask = 2 ** width(k["t"]) - 1
        vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
        got.append((vals[0] & mask, [v & mask for v in vals[1:]]))
    return got


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components
    of the vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], opt)
    return list(zip(cases, got))


def kept_others(k, others):
    if k["dst"].startswith("comp"):
        n = 1 if k["dst"].startswith("comp:") else 3
        return all(o == OTHER[width(k["t"])] for o in others[:n])
    return True


def count_nans(nans, t, want, d):
    for i, w in enumerate(want if isinstance(want, list) else [want]):
        if w is None:
            e = (d >> (16 * i)) & 0xffff
            key = (elem(t).name, e)
            nans[key] = nans.get(key, 0) + 1


def check_table(opt, nans):
    """Every record of the table against the section. Gives the number of differences."""
    scalar, pk = table(opt)
    bad = 0
    for rec in scalar:
        a = rec[0]
        for (t, ftz), d in zip([("f16", False), ("f16", True), ("bf16", False)], rec[1:]):
            want = spec_of(t, ftz, a)
            if not agrees(t, want, d):
                bad += 1
                if bad <= 20:
                    print(f"FAIL  neg.{'ftz.' if ftz else ''}{t} {a:#06x}: the device gives {d:#06x}, the section gives {show(want)}")
            count_nans(nans, t, want, d)
    for rec in pk:
        a = rec[0]
        for (t, ftz), d in zip([("f16x2", False), ("f16x2", True), ("bf16x2", False)], rec[1:]):
            want = spec_of(t, ftz, a)
            if not agrees(t, want, d):
                bad += 1
                if bad <= 20:
                    print(f"FAIL  neg.{'ftz.' if ftz else ''}{t} {a:#010x}: the device gives {d:#010x}, the section gives {show(want)}")
            count_nans(nans, t, want, d)
    print(f"{'ok  ' if bad == 0 else 'FAIL'}  every operand: {len(scalar)} values of 16 bits for "
          f"neg.f16, neg.ftz.f16 and neg.bf16, {len(pk)} values of 32 bits for neg.f16x2, "
          f"neg.ftz.f16x2 and neg.bf16x2 ({3 * len(scalar) + 3 * len(pk)} results); "
          f"{bad} differ from the section")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    nans = {}
    fail |= check_table(opt, nans)
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k["t"], want, d) and kept_others(k, others)
        note = "   (STRICTER: an .f16x2 register, not defined)" if strict(k) else ""
        if want is None or (isinstance(want, list) and None in want):
            note += f"   (the device's NaN: {d:#x})"
            if k["guard"] is not False:
                count_nans(nans, k["t"], want, d)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k["t"], want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {entry})" +
                      ("   (STRICTER: an .f16x2 register, not defined)" if strict(k) else ""))
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    print(f"ok    {len(seen)} cases of operands and destinations; the NaNs of the device in "
          f"all the NaN elements, by format and bits: " +
          ", ".join(f"{fmt} {b:#06x} {c} times" for (fmt, b), c in sorted(nans.items())))
    return fail


if __name__ == "__main__":
    sys.exit(main())
