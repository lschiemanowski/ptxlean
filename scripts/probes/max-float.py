#!/usr/bin/env python3
"""Floating-point `max` on the device (PTX ISA 9.7.3.12), and with `OP = "min"` floating-point
`min` (9.7.3.11), whose section has the same text with the comparison turned round.

```
max{.ftz}{.NaN}{.xorsign.abs}.f32  d, a, b;
max{.ftz}{.NaN}{.abs}.f32          d, a, b, c;
max.f64                            d, a, b;
```

This runs each of the 17 forms of the section on the local GPU, the module assembled by
`ptxas -O0` for `sm_120` (which has the three-source forms: they need `sm_100`), and
compares every result with what the section says.

**The reference** is the semantics block of the section, written out here on the bits of
the operands, and not the model:

* `.ftz` "flushes subnormal inputs and results to sign-preserving zero": each source below
  the smallest normal number is a zero of its sign, first. A result is one of the inputs,
  so nothing is left to flush after;
* `.xorsign`: "the sign bit of destination d is equal to the XOR of the sign bits of the
  inputs: a and b", taken "before applying .abs", so from the bits of the sources, also
  where a source is a NaN, whose sign bit counts as any other;
* `.abs`: every source made non-negative (`a = |a|`, `b = |b|`, `c = |c|`);
* `max_num` (without `.NaN`): of two NaNs a NaN, of a NaN and a number the number, of two
  numbers the greater, where "+0.0 > -0.0" (the block, and "If values of both inputs are
  0.0, then +0.0 > -0.0" in the Notes). So of `+0` and `-0` the result is `+0` for `max`
  and `-0` for `min` ("-0.0 < +0.0 here"); the spec leaves no choice. Two equal numbers
  that are not zeros have one encoding, so which of the two is returned does not show;
* `max_nan` (with `.NaN`): a NaN if either is one, otherwise the same comparison;
* three sources: `d = two_inputs_max(a, b)`, then `d = two_inputs_max(d, c)`;
* the sign set by `.xorsign` "if the result of max is NaN then the .xorsign and .abs
  modifiers will be ignored": `setSignBit` only where the result is not a NaN.

**Which NaN.** With `.NaN` "the result is canonical NaN if any of the inputs is NaN". The
spec names the encoding of a canonical NaN only in double precision (`0x7fffffff00000000`,
for `rcp.approx.ftz.f64` and `rsqrt.approx.ftz.f64`); for single precision it does not, and
"Single-precision instructions return an unspecified NaN" (9.7.3). So the probe asks only
that the result is a NaN where the block says, as the model does (the oracle's choice), and
prints which NaN the device gave. Without `.NaN`, the result is a NaN where every source is
one (two for two sources; three for three, the NaN of the first two being dropped by the
second comparison), and the block says only "NaN": any NaN as well.

**What the cases are.** For each of the eight forms with two sources, every pair of the 22
values `VALUES`: both zeros, the smallest and the largest subnormal number, the smallest
normal number, 1, the largest number and infinity, each with either sign, and quiet and
signalling NaNs of either sign with payloads; for `.f64` the same 22 values of double
precision. For each of the eight forms with three sources, every triple of the 12 values
`TRIPLE`, and each of the 22 values in each place against four pairs of the others. Then,
for some forms: constants (`0f`, `0d`, decimal) as each source; registers of the bit-size
type; components of vector registers as sources; a guard that holds and one that does
not; the destination as a source; and a component of a vector register as destination,
without a guard and under one (`docs/deviations.md`, D1).

Before it runs, the probe checks that the cases tell each form, with its number of sources,
from the same form of `min` (or `max`), and from the form with each of its modifiers left
out or put in. And it asks `ptxas` whether it takes `.NaN`, `.xorsign.abs`, three sources,
and `.f32` and `.f64` alone, under each of ten PTX versions and seven targets from `sm_75`
to `sm_120` (among them PTX 7.1, 7.2 and `sm_86`, which `scripts/probes/gating.py` does not
have), and compares with the notes of the section (`gating`).

A register operand is loaded from memory, and a component through a scalar register and a
`mov`, so that the assembler does not know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case is
`ok` as long as the device gives what was recorded, and fails when a later toolkit changes it.

**What `ptxas` accepts and the model does not** (`STRICTER`): a single-precision constant in
`max.f64`. The device's reading is recorded there.

  max-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  max-float.py --record   print what the device gives beside what the section says
  max-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)
F32, F64, decode, encode, const_bits = af.F32, af.F64, af.decode, af.encode, af.const_bits
TMP = af.TMP

OP = "max"


# --- The reference ---------------------------------------------------------------------------

def key(v):
    """The place of a value that is not a NaN, with `+0` above `-0`."""
    if v[0] == "inf":
        return (-1 if v[1] else 1, 0, 0)
    if v[0] == "zero":
        return (0, 0, 0 if v[1] else 1)
    return (0, v[1], 0)


def is_nan(f, bits):
    return decode(f, bits)[0] == "nan"


def absolute(v):
    if v[0] in ("zero", "inf"):
        return (v[0], False)
    if v[0] == "num":
        return ("num", abs(v[1]))
    return v


def with_sign(v, neg):
    if v[0] in ("zero", "inf"):
        return (v[0], neg)
    return ("num", -abs(v[1]) if neg else abs(v[1]))


def reference(op, t, ftz, nan, xorsign, abs_, srcs):
    """What the section gives for the bits of the sources: ('bits', b), ('canonical',) or
    ('nan',), a NaN of the format, any."""
    f = F32 if t == "f32" else F64
    vals = [af.flush(f, decode(f, b)) if ftz else decode(f, b) for b in srcs]
    sign = bool(srcs[0] & f.sign) != bool(srcs[1] & f.sign)
    if abs_:
        vals = [absolute(v) for v in vals]

    def two(x, y):
        if nan and (x[0] == "nan" or y[0] == "nan"):
            return ("nan",)
        if x[0] == "nan":
            return y
        if y[0] == "nan":
            return x
        first = key(x) > key(y) if op == "max" else key(x) < key(y)
        return x if first else y

    d = two(vals[0], vals[1])
    if len(vals) == 3:
        d = two(d, vals[2])
    if d[0] == "nan":
        return ("canonical",) if nan else ("nan",)
    if xorsign:
        d = with_sign(d, sign)
    return ("bits", encode(f, d))


# --- The cases --------------------------------------------------------------------------------

def values(f):
    """Both zeros, the smallest and the largest subnormal number, the smallest normal
    number, 1, the largest number and infinity, each with either sign; quiet and signalling
    NaNs with payloads, each with either sign."""
    pos = [0, 1, (1 << f.m) - 1, 1 << f.m, af.num(f, 1), f.inf - 1, f.inf]
    q = f.inf | (1 << (f.m - 1))
    nans = [q, q | 0x123456 & ((1 << f.m) - 1), f.inf | 1, f.inf | 0xabcde]
    out = []
    for x in pos + nans:
        out += [x, x | f.sign]
    return out


VALUES = {"f32": values(F32), "f64": values(F64)}
# The values of the triples: both zeros, a subnormal number of each sign, 1 and -1, the
# largest number, both infinities, a quiet NaN and a negative signalling NaN.
TRIPLE = [0x00000000, 0x80000000, 0x00000001, 0x807fffff, 0x3f800000, 0xbf800000, 0x7f7fffff,
          0x7f800000, 0xff800000, 0x7fc00000, 0xff8abcde, 0x00800000]
# The pairs the other two places have where one place runs through all values.
OTHERS = [(0x00000000, 0x80000000), (0x3f800000, 0xbf800000), (0x7fc00000, 0xff800001),
          (0x7fd23456, 0x00000001)]


def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2"): return ("creg", v, comp, vec)
def k0f(bits): return ("const", ("0f", f"0f{bits:08x}"))
def k0d(bits): return ("const", ("0d", f"0d{bits:016x}"))
def kdec(text): return ("const", ("dec", text))


def case(t, ftz, nan, xorsign, abs_, srcs, dst="reg", guard=None, regs=None, op=None):
    """One instruction: `max{.ftz}{.NaN}{.xorsign.abs | .abs}.t dst, srcs`. `srcs` are
    registers (`r`), components (`cr`) or constants, or the word "a": the register of the
    first source. `dst` is a register (`reg`), a component of a vector register (`comp:x`,
    `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a `.v4`), or the register of the first
    source (`same_a`). `guard` is None, True or False. `regs` are the types of the registers
    of the destination and the sources."""
    n = len(srcs)
    return {"op": op or OP, "t": t, "ftz": ftz, "nan": nan, "xorsign": xorsign, "abs": abs_,
            "srcs": srcs, "dst": dst, "guard": guard, "regs": regs or (t,) * (n + 1)}


def width(t):
    return 32 if t == "f32" else 64


def mods(k):
    return ".".join(x for x in [k["op"], "ftz" if k["ftz"] else None, "NaN" if k["nan"] else None,
                                "xorsign.abs" if k["xorsign"] else "abs" if k["abs"] else None,
                                k["t"]] if x)


def operand_bits(k, o):
    if o == "a":
        return operand_bits(k, k["srcs"][0])
    if o[0] in ("reg", "creg"):
        return o[1]
    return const_bits(k["t"], o[1])


def name(k):
    def op(o):
        if o == "a":
            return "the first again"
        w = width(k["t"])
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        if o[0] == "creg":
            return f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
        return f"const {o[1][1]}"

    where = {"reg": "", "same_a": " to a"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    types = "" if k["regs"] == (k["t"],) * len(k["regs"]) else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"{mods(k)} " + ", ".join(op(o) for o in k["srcs"]) + f"{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of the
# vector register.
BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}
# Each component of a vector register starts with a value of its own, so that a value that
# turns up in another component shows where it came from.
COMP = {32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444},
        64: {"x": 0x1111111111111111, "y": 0x2222222222222222}}


def spec(k):
    """What the section gives: ('bits', b), ('canonical',) or ('nan',)."""
    if k["guard"] is False:
        return ("bits", operand_bits(k, k["srcs"][0]) if k["dst"] == "same_a" else BEFORE[width(k["t"])])
    srcs = [operand_bits(k, o) for o in k["srcs"]]
    return reference(k["op"], k["t"], k["ftz"], k["nan"], k["xorsign"], k["abs"], srcs)


def agrees(k, want, got):
    """The device's bits are what the section gives: equal; for a NaN, with `.NaN` (the
    "canonical NaN", whose encoding the spec does not give for single precision) or
    without, some NaN. Which NaN the device gives is printed."""
    if want[0] == "bits":
        return got == want[1]
    return is_nan(F32 if k["t"] == "f32" else F64, got)


def show(want):
    return {"bits": lambda: f"{want[1]:#x}", "canonical": lambda: "the canonical NaN (a NaN)",
            "nan": lambda: "a NaN"}[want[0]]()


def forms():
    """The 17 forms of the section: (type, ftz, NaN, xorsign, abs, number of sources)."""
    out = []
    for ftz in (False, True):
        for nan in (False, True):
            for xs in (False, True):
                out.append(("f32", ftz, nan, xs, xs, 2))
    for ftz in (False, True):
        for nan in (False, True):
            for ab in (False, True):
                out.append(("f32", ftz, nan, False, ab, 3))
    out.append(("f64", False, False, False, False, 2))
    return out


def build_cases(op):
    cases = []
    for t, ftz, nan, xs, ab, n in forms():
        K = dict(t=t, ftz=ftz, nan=nan, xorsign=xs, abs_=ab, op=op)
        vs = VALUES[t]
        if n == 2:
            cases += [case(srcs=[r(a), r(b)], **K) for a in vs for b in vs]
        else:
            cases += [case(srcs=[r(a), r(b), r(c)], **K) for a in TRIPLE for b in TRIPLE for c in TRIPLE]
            for v in vs:
                for x, y in OTHERS:
                    cases += [case(srcs=[r(v), r(x), r(y)], **K), case(srcs=[r(x), r(v), r(y)], **K),
                              case(srcs=[r(x), r(y), r(v)], **K)]
    # Operands and destinations, for some forms of each kind.
    for t, ftz, nan, xs, ab, n in [("f32", False, False, False, False, 2), ("f32", True, True, True, True, 2),
                                   ("f32", False, True, False, False, 2), ("f32", True, False, False, True, 3),
                                   ("f32", False, True, False, False, 3), ("f64", False, False, False, False, 2)]:
        K = dict(t=t, ftz=ftz, nan=nan, xorsign=xs, abs_=ab, op=op)
        f = F32 if t == "f32" else F64
        x, y, z = af.num(f, -3), af.num(f, 2), af.num(f, -5)
        base = [x, y, z][:n]
        regs = lambda srcs: [r(v) for v in srcs]
        # Constants as each source and as all.
        if t == "f32":
            consts = [k0f(0x3f800000), k0f(0xbfc00000), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003),
                      k0f(0x80000000), kdec("1.5"), kdec("-0.1"), k0d(0x3fb999999999999a),
                      k0d(0x7ff8000000000123), k0d(0xc7efffffefffffff)]
        else:
            consts = [k0d(0x3ff0000000000000), k0d(0x7ff8000000012345), k0d(0xfff0000000000000),
                      k0d(0x8000000000000003), kdec("1.5"), kdec("-0.1")]
        for c in consts:
            for i in range(n):
                srcs = regs(base)
                srcs[i] = c
                cases.append(case(srcs=srcs, **K))
        cases.append(case(srcs=consts[:n], **K))
        cases.append(case(srcs=consts[2:2 + n], **K))
        # Registers of the bit-size type.
        bits_reg = f"b{width(t)}"
        for i in range(n + 1):
            rr = [t] * (n + 1)
            rr[i] = bits_reg
            cases.append(case(srcs=regs(base), regs=tuple(rr), **K))
        cases.append(case(srcs=regs(base), regs=(bits_reg,) * (n + 1), **K))
        # Components as sources.
        comps = [cr(v, c) for v, c in zip(base, ["x", "y", "x"])]
        cases.append(case(srcs=comps, **K))
        cases.append(case(srcs=[cr(base[0], "w", "v4")] + regs(base[1:]), **K) if t == "f32" else
                     case(srcs=[cr(base[0], "y")] + regs(base[1:]), **K))
        # Guards on a register destination, the destination as a source, one register twice.
        cases += [case(srcs=regs(base), guard=True, **K), case(srcs=regs(base), guard=False, **K),
                  case(srcs=regs(base), dst="same_a", **K),
                  case(srcs=regs(base), dst="same_a", guard=True, **K),
                  case(srcs=regs(base), dst="same_a", guard=False, **K),
                  case(srcs=[r(x), "a"] + regs(base[2:]), **K)]
        # A component of a vector register as destination, with and without a guard.
        for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
            cases += [case(srcs=regs(base), dst=d, **K), case(srcs=regs(base), dst=d, guard=True, **K),
                      case(srcs=regs(base), dst=d, guard=False, **K)]
        # A NaN result to a component.
        nan_srcs = [f.inf | (1 << (f.m - 1)) | 5] * n
        cases.append(case(srcs=regs(nan_srcs), dst="comp:y", **K))
    # The examples of the section: `max.ftz.f32 f0,f1,f2;`, `max.f64 a,b,c;`,
    # `max.NaN.f32 f0,f1,f2;`, `max.xorsign.abs.f32 Rd, Ra, Rb;`.
    cases += [case("f32", True, False, False, False, [r(0x00400000), r(0x80000001)], op=op),
              case("f64", False, False, False, False, [r(0x3ff0000000000000), r(0xc000000000000000)], op=op),
              case("f32", False, True, False, False, [r(0x3f800000), r(0x7fc00000)], op=op),
              case("f32", False, False, True, True, [r(0xc0400000), r(0x40000000)], op=op)]
    # A case is there once: the lists above meet.
    return list({name(k): k for k in reversed(cases)}.values())[::-1]


CASES = build_cases(OP)


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None.

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`COMP`: each
      component starts with a value of its own). The first component keeps its value, and so
      do the components that are not the destination. Observed on 2026-12-08, CUDA 13.2,
      for every form tried, with `-O0` and `-O3`."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return COMP[width(k["t"])]["x"], "D1"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `max.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
def strict_cases(op):
    out = []
    for c in [0x3f800000, 0xbf800000, 0x7f800000, 0xc0000000]:
        out.append(case("f64", False, False, False, False, [r(af.num(F64, 1)), k0f(c)], op=op))
    out.append(case("f64", False, False, False, False, [k0f(0xc0000000), r(af.num(F64, -1))], op=op))
    return out



def strict_reading(k):
    """The constant's 32 bits extended with zeros, as the device reads a single-precision
    constant in `add.f64` (`scripts/probes/add-float.py`)."""
    return spec(k)


# --- Versions and targets ---------------------------------------------------------------------

GATE_VERSIONS = ["6.4", "7.0", "7.1", "7.2", "7.8", "8.0", "8.6", "8.7", "8.8", "9.2"]
GATE_TARGETS = [75, 80, 86, 89, 90, 100, 120]


def gate_forms(op):
    """The forms whose availability the notes give, with the version and the target from
    which they are there: `.NaN` from PTX 7.0 on `sm_80`, `.xorsign.abs` from 7.2 on `sm_86`,
    three sources from 8.8 on `sm_100`; `.f32` and `.f64` with two sources everywhere."""
    return [(f"{op}.f32 %f, %f, %f;", (1, 0), 0), (f"{op}.f64 %fd, %fd, %fd;", (1, 0), 0),
            (f"{op}.NaN.f32 %f, %f, %f;", (7, 0), 80),
            (f"{op}.xorsign.abs.f32 %f, %f, %f;", (7, 2), 86),
            (f"{op}.f32 %f, %f, %f, %f;", (8, 8), 100)]


def ptxas_takes(ver, sm, instr):
    src = os.path.join(TMP, "gate.ptx")
    open(src, "w").write(f".version {ver}\n.target sm_{sm}\n.address_size 64\n"
                         f".visible .entry k() {{\n .reg .f32 %f; .reg .f64 %fd;\n {instr}\n ret;\n}}\n")
    return subprocess.run([f"{CUDA}/bin/ptxas", f"-arch=sm_{sm}", "-o", "/dev/null", src],
                          capture_output=True).returncode == 0


def gating(op):
    """Whether `ptxas` takes each form under each pair of `GATE_VERSIONS` and `GATE_TARGETS`
    as the notes say. A pair whose version does not know the target (`ptxas` rejects a plain
    `mov`) is left out. Lines to print, and whether all agree."""
    known = {(v, t): ptxas_takes(v, t, "mov.f32 %f, %f;") for v in GATE_VERSIONS for t in GATE_TARGETS}
    lines, ok = [], True
    for instr, since, sm in gate_forms(op):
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
            lines.append(f"ok    {instr} ptxas agrees with the notes (from PTX {since[0]}.{since[1]}"
                         + (f", sm_{sm}" if sm else "") + f") on {agree} pairs of version and target")
    n = sum(known.values())
    lines.append(f"ok    versions {', '.join(GATE_VERSIONS)} and targets "
                 + ", ".join(f"sm_{t}" for t in GATE_TARGETS) + f": {n} pairs the version knows")
    return lines, ok


# --- What the cases tell apart ----------------------------------------------------------------

def tells_apart(cases):
    """For each form, with its number of sources: a case whose result differs from that of
    the other direction, and for each modifier one whose result differs from that of the form
    without it (with it, for one the form has not). Results differ only in what the
    definition fixes: two numbers with other bits, or a number and a NaN. Two NaNs do not
    differ, whether the block calls one canonical or not: the definition leaves both to the
    oracle (review round 2, finding 1). Lines of failure, or none."""
    fixed = lambda want: want if want[0] == "bits" else ("nan",)
    other = "min" if OP == "max" else "max"
    bad = []
    by_form = {}
    for k in cases:
        if k["guard"] is None and k["dst"] == "reg":
            by_form.setdefault(f"{mods(k)} with {len(k['srcs'])} sources", []).append(k)
    for form, ks in by_form.items():
        k0 = ks[0]
        n = len(k0["srcs"])
        variants = {other: dict(op=other)}
        if k0["t"] == "f32":
            variants["ftz"] = dict(ftz=not k0["ftz"])
            variants["NaN"] = dict(nan=not k0["nan"])
            if n == 2:
                variants["xorsign.abs"] = dict(xorsign=not k0["xorsign"], abs=not k0["abs"])
            else:
                variants["abs"] = dict(abs=not k0["abs"])
        for what, change in variants.items():
            if not any(fixed(spec(k)) != fixed(spec(dict(k, **change))) for k in ks):
                bad.append(f"FAIL  {form}: no case tells it from the form with {what} changed")
    return bad


# --- The device ----------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q;",
             " .reg .b32 %o32; .reg .b64 %o64;"]
    for t in regs:
        lines.append(f" .reg .{t} %d_{t}, %a_{t}, %b_{t}, %c_{t};")
        lines.append(f" .reg .v2 .{t} %v_{t}, %va_{t}, %vb_{t}, %vc_{t};")
        if t.endswith("32"):
            lines.append(f" .reg .v4 .{t} %w_{t}, %wa_{t}, %wb_{t}, %wc_{t};")
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(k, o, which, rt):
        w = width(k["t"])
        if o[0] == "const":
            return o[1][1]
        reg = f"%{which}_{rt}"
        body.append(f" ld.global.b{w} {reg}, [%buf+{slot(o[1])}];")
        if o[0] == "creg":
            _, _, comp, vec = o
            v = f"%{'v' if vec == 'v2' else 'w'}{which}_{rt}"
            comps = ["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]
            for c in comps:
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {COMP[w][c]};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, rs = k["regs"][0], k["regs"][1:]
        ops = []
        for j, (o, rt) in enumerate(zip(k["srcs"], rs)):
            ops.append(ops[0] if o == "a" else source(k, o, "abc"[j], rt))
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same_a":
            dst = ops[0]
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
        body.append(f" {guard}{mods(k)} {dst}, {', '.join(ops)};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, f"{OP}.ptx"), os.path.join(TMP, f"{OP}.o")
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
    """Every case with what the device gives: the destination, and the other components
    of the vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(cases), 2000):
        got += run(cases[i:i + 2000], runner, opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep their values, each its own."""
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
    apart = tells_apart(CASES)
    for line in apart:
        print(line)
    fail = 1 if apart else 0
    if not apart and not record:
        print(f"ok    each of the {len(forms())} forms has cases that tell it from {'min' if OP == 'max' else 'max'} "
              f"and from the form with each modifier changed")
    if not record:
        lines, ok = gating(OP)
        for line in lines:
            print(line)
        fail = fail or (0 if ok else 1)
    nans = {}
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        if want[0] in ("nan", "canonical") and agrees(k, want, d):
            nans.setdefault((k["t"], want[0]), set()).add(d)
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}" + (f"   (the device's NaN: {d:#x})" if want[0] != "bits" else ""))
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    for (t, kind), ds in sorted(nans.items()):
        what = "the canonical NaN (with .NaN)" if kind == "canonical" else "any NaN (without .NaN)"
        print(f"ok    .{t}: where the section gives {what}, the device gave " +
              ", ".join(f"{d:#x}" for d in sorted(ds)))
    for k, (d, _) in observe(strict_cases(OP), opt):
        n, reading = name(k), strict_reading(k)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {show(reading)}")
        elif agrees(k, reading, d):
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {show(reading)}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
