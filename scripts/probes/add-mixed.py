#!/usr/bin/env python3
"""Mixed-precision `add` on the device (PTX ISA 9.7.5.1).

```
add{.rnd}{.sat}.cdtype.atype  d, a, c;

.atype = { .f16, .bf16 };
.cdtype = { .f32 };
.rnd   = { .rn, .rz, .rm, .rp };
```

"Converts input operands, with performing addition, a and c to cdtype/dtype":
`d = convert(a) + c`. This runs each of the twenty forms of the section on `.f32` on the
local GPU, the module assembled by `ptxas -O0`, which is the toolchain the model is of, and
compares every result with what the section says. The forms on packed types (PTX 9.4,
`sm_107f`) are not known to the `ptxas` of CUDA 13.2, and the RTX 5090 is `sm_120`: they
are not run.

**The reference** is computed here, from the text of the spec and not from the model, with
the exact arithmetic of `scripts/probes/add-float.py` (`round_to`, `add_values`, imported
from there): `a` is decoded in its format, half precision (5 bits of exponent, 10 of
fraction) or `.bf16` (8 and 7), which every number of keeps its value as a single; `c` is
a single; the two are added exactly, and the sum is rounded once to single precision in the
mode of the instruction. The rules taken from the spec:

* the rounding modes (Notes): `.rn` to nearest, a tie to the even neighbour; `.rz`, `.rm`,
  `.rp` toward zero, minus infinity, plus infinity; "the default value of rounding
  modifier is `.rn`". The rest as IEEE 754 has it, as for floating-point `add`: an
  overflow, the sign of a zero sum, infinities, a NaN for any NaN operand and for
  infinities of opposite sign;
* "By default, subnormal numbers are supported": nothing is flushed, there is no `.ftz`;
* `.sat` "clamps the result to [0.0, 1.0]. NaN results are flushed to +0.0f": a NaN, a
  negative result and `-0` give `+0`, a result above 1 gives 1;
* a NaN result: the section does not say which; the model says only that it is a NaN, the
  oracle's choice. What the device gives is printed beside it;
* a constant as `c`: `0f` is its 32 bits; a `0d` or decimal constant is a double, "converted
  to the appropriate floating-point size" (4.5.2), to the nearest single (as in
  `add-float.py`). `a` is not a constant: `ptxas` rejects one.

What random programs (`lake exe instrfuzz`) do not reach, or not for certain, and this
does, in every form:

* each rounding mode at ties and just beside them, in both signs, around 1 and in a high
  binade, and a tie between 1 and the number below it;
* sums that are exact, that cancel to zero (the sign of a zero sum in each mode, zeros of
  either sign added), that overflow (for `.bf16`, whose largest numbers are above the
  largest single less its last place), that are subnormal singles;
* subnormal operands of each format; infinities; quiet and signalling NaNs of either sign
  with payloads, as `a`, as `c` and as both;
* `.sat` at 0, 1, below 0, above 1, for `-0`, a NaN and infinities;
* pairs of pseudo-random bits from a fixed seed, and pairs that nearly cancel;

and for six forms (`.f16` with `.rn`, `.rz`, and none with `.sat`; `.bf16` with `.rm`,
`.rp` with `.sat`, and none):

* constants as `c`: `0f`, `0d` and decimal, special values among them;
* registers of `.b16` as `a` (`.f16`; for `.bf16` it is the only type), of `.b32` as `c` and
  as the destination;
* components of `.v2` and `.v4` registers as `a` and as `c`;
* a guard that holds and one that does not, on a register destination;
* the destination as `c`;
* a component of a vector register as destination, the first and the second of a `.v2`, the
  third and the fourth of a `.v4`, without a guard and under a guard that holds and one
  that does not (`docs/deviations.md`, D1), and with `.sat` where it clamps (D2).

A register operand is loaded from memory, and a component through a scalar register and a
`mov` (`docs/deviations.md`, A10), so that the assembler does not know its value.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case
is `ok` as long as the device gives what was recorded, and fails when a later toolkit
changes it.

  add-mixed.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  add-mixed.py --record   print what the device gives beside what the section says
  add-mixed.py -O3        the same with the optimizer of the assembler on, which is not the model's
"""
import importlib.util, os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

_spec = importlib.util.spec_from_file_location("add_float_probe", os.path.join(HERE, "add-float.py"))
af = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(af)

af.FMT.update({"f16": (5, 10), "bf16": (8, 7)})
F16, BF16, F32 = af.F("f16"), af.F("bf16"), af.F32
NARROW = {"f16": F16, "bf16": BF16}
ROUNDINGS = [None, "rn", "rz", "rm", "rp"]
decode, encode, num = af.decode, af.encode, af.num


def exact(f, x):
    """The bits of `x` in the format, if the format holds it exactly; else None."""
    x = Fraction(x)
    if x == 0:
        return 0
    if abs(x) > f.maxf:
        return None
    r = af.round_to(f, x, "rn")
    return encode(f, r) if r[0] == "num" and r[1] == x else None


def add_bits(rnd, sat, n, a, c):
    """The bits the section gives for `a` of type `n` and the single `c`, or None for a NaN."""
    r = af.add_values(F32, rnd or "rn", False, sat, decode(NARROW[n], a), decode(F32, c))
    return None if r[0] == "nan" else encode(F32, r)


# --- The cases ------------------------------------------------------------------------------

def r(v): return ("reg", v)
def cr(v, comp="y", vec="v2"): return ("creg", v, comp, vec)
k0f, k0d, kdec = af.k0f, af.k0d, af.kdec


def case(n, rnd, sat, a, c, dst="reg", guard=None, regs=None):
    """One instruction: `add{.rnd}{.sat}.f32.n dst, a, c`. `dst` is a register (`reg`), a
    component of a vector register (`comp:x`, `comp:y` of a `.v2`; `comp4:z`, `comp4:w` of a
    `.v4`), or the register of `c` (`same_c`). `a` is a register or a component (`cr`), `c`
    also a constant. `guard` is None, True or False. `regs` are the types of the registers
    of `dst`, `a` and `c`."""
    return {"n": n, "rnd": rnd, "sat": sat, "a": a, "c": c, "dst": dst, "guard": guard,
            "regs": regs or ("f32", "f16" if n == "f16" else "b16", "f32")}


def mods(k):
    return ".".join(x for x in [k["rnd"], "sat" if k["sat"] else None, "f32", k["n"]] if x)


def operand_bits(o):
    if o[0] in ("reg", "creg"):
        return o[1]
    return af.const_bits("f32", o[1])


def name(k):
    def op(o, w):
        if o[0] == "reg":
            return f"{o[1]:#0{w // 4 + 2}x}"
        if o[0] == "creg":
            return f"{o[1]:#0{w // 4 + 2}x} in .{o[2]} of a .{o[3]}"
        return f"const {o[1][1]}"

    where = {"reg": "", "same_c": " to c"}.get(k["dst"])
    if where is None:
        kind, comp = k["dst"].split(":")
        where = f" to .{comp} of a .{'v4' if kind == 'comp4' else 'v2'}"
    g = {None: "", True: " under a true guard", False: " under a false guard"}[k["guard"]]
    default = case(k["n"], None, False, None, None)["regs"]
    types = "" if k["regs"] == default else " with registers " + ", ".join("." + x for x in k["regs"])
    return f"add.{mods(k)} {op(k['a'], 16)} + {op(k['c'], 32)}{where}{g}{types}"


# What a destination holds before a guarded instruction, and the other components of a
# vector register.
BEFORE = 0x0D0C0B0A
OTHER = {16: 0x1111, 32: 0x11111111}


def before(k):
    return operand_bits(k["c"]) if k["dst"] == "same_c" else BEFORE


def spec(k):
    """The result the section gives: the bits, or None for a NaN."""
    if k["guard"] is False:
        return before(k)
    return add_bits(k["rnd"], k["sat"], k["n"], operand_bits(k["a"]), operand_bits(k["c"]))


def agrees(want, got):
    return af.is_nan(F32, got) if want is None else got == want


def show(want):
    return "a NaN" if want is None else f"{want:#010x}"


def pairs(n):
    """The pairs of operands every form with the 16-bit type `n` is run with, as bits."""
    fn = NARROW[n]
    two = Fraction(2)
    half = two ** -24                       # half the distance between 1 and the next single
    out = []

    def add(a, c):
        """`a` in the format of `n` and `c` a single, as numbers; left out where the format
        of `n` does not hold `a`."""
        ab = exact(fn, a) if not isinstance(a, tuple) else a[1]
        cb = num(F32, c) if not isinstance(c, tuple) else c[1]
        if ab is not None:
            out.append((ab, cb))

    def bits(b):
        return ("bits", b)

    for s in (1, -1):
        # Ties at 1: the even one below; from the next number, the even one above; beside
        # them; a tie between 1 and the number below it from a sum of opposite signs.
        add(s, s * half)
        add(s * half, s * (1 + 2 * half))
        add(s, s * half * Fraction(9, 8))
        add(s, s * half * Fraction(7, 8))
        add(s * half * Fraction(7, 8), s * (1 + 2 * half))
        add(s, -s * half / 2)
        add(s, -s * half / 2 * Fraction(5, 4))
        add(s * half / 2 * Fraction(3, 2), s)
        # In a high binade, and a sum whose bits the single cannot all keep.
        add(s * two ** 15, s * two ** (15 - 24))
        add(s * 3 * two ** 14, s * two ** (15 - 24) * 3)
        add(s * fn.maxf, s * Fraction(1, 2))
        add(s * fn.maxf, s * (two ** 20 + Fraction(1, 2)))
        add(s * (2 ** 11 - 1), s * (2 ** 24 - 1))
        # Exact sums.
        add(s, s * 2)
        add(s * Fraction(1, 2), s * Fraction(1, 4))
        add(s * 3, -s)
        add(s * Fraction(3, 2), s * Fraction(5, 2))
        # Cancellation to zero.
        add(s, -s)
        add(s * fn.minnorm, -s * fn.minnorm)
        add(s * fn.minsub, -s * fn.minsub)
        add(s * Fraction(7, 2), -s * Fraction(7, 2))
        add(s * fn.maxf, -s * fn.maxf)
        # Overflow (only `.bf16` reaches it): the largest numbers, the tie above the largest
        # single, just below it.
        add(s * fn.maxf, s * F32.maxf)
        add(s * two ** 103, s * F32.maxf)
        add(s * two ** 103 * Fraction(7, 8), s * F32.maxf)
        add(s * two ** 104, s * F32.maxf)
        add(s * two ** 127, s * two ** 127)
        # Subnormal operands and sums.
        add(s * fn.minsub, 0)
        add(s * fn.minsub, s * F32.minsub)
        add(s * fn.minsub, -s * F32.minsub)
        add(s * (fn.minnorm - fn.minsub), s * F32.minsub)
        add(s * fn.minsub, s)
        add(0, s * F32.minsub)
        add(0, s * (F32.minnorm - F32.minsub))
        add(s * fn.minnorm, -s * F32.minsub)
        add(s * F32.minnorm, -s * F32.minsub * 3)
        # Infinities.
        inf_n = fn.inf | (fn.sign if s < 0 else 0)
        inf_f = F32.inf | (F32.sign if s < 0 else 0)
        add(bits(inf_n), 1)
        add(bits(inf_n), -s * F32.maxf)
        add(bits(inf_n), bits(inf_f))
        add(bits(inf_n), bits(inf_f ^ F32.sign))
        add(bits(inf_n), 0)
        add(s * 5, bits(inf_f ^ F32.sign))
        add(s * fn.minsub, bits(inf_f))
        # For `.sat`: 1 exactly, above 1, below 0, between, a tie at 1.
        add(s * Fraction(1, 2), s * Fraction(1, 2))
        add(s * Fraction(3, 4), s * Fraction(3, 4))
        add(-s * Fraction(1, 2), s * Fraction(1, 4))
        add(s * Fraction(1, 4), s * Fraction(1, 8))
        add(s * half, s * (1 - 2 * half))
    # Zeros.
    z16, mz16, z32, mz32 = 0, fn.sign, 0, F32.sign
    for a, c in [(z16, z32), (z16, mz32), (mz16, z32), (mz16, mz32)]:
        out.append((a, c))
    out += [(z16, num(F32, 1)), (mz16, num(F32, -1)), (mz16, num(F32, F32.minsub))]
    # NaNs: quiet and signalling, of either sign, with payloads, in `a`, in `c`, in both.
    qn = fn.inf | (1 << (fn.m - 1))
    qf = F32.inf | (1 << 22)
    nans_n = [qn, qn | fn.sign, qn | 0x15, qn | fn.sign | 0x2a, fn.inf | 1, fn.inf | fn.sign | 0x13,
              fn.inf | (1 << (fn.m - 2)), (fn.inf | (1 << fn.m) - 1) | fn.sign]
    nans_f = [qf, qf | F32.sign, qf | 0x12345, F32.inf | 1, F32.inf | F32.sign | 0x2a5,
              (F32.inf | (1 << 23) - 1) | F32.sign]
    for x in nans_n:
        out += [(x, num(F32, 1)), (x, F32.inf), (x, z32), (x, nans_f[len(out) % len(nans_f)])]
    for y in nans_f:
        out += [(exact(fn, -2), y), (fn.inf | fn.sign, y), (z16, y)]
    # Pairs of pseudo-random bits, and pairs that nearly cancel.
    rng = random.Random(9751 + fn.e)
    for _ in range(40):
        out.append((rng.getrandbits(16), rng.getrandbits(32)))
    for _ in range(30):
        a = rng.getrandbits(15)
        if (a >> fn.m) == (1 << fn.e) - 1:
            a ^= 1 << 14
        v = decode(fn, a)
        x = v[1] if v[0] == "num" else Fraction(0)
        c = num(F32, -x) if x == 0 else encode(F32, af.round_to(F32, -x, "rn"))
        c = (c + rng.choice([-3, -1, 1, 2, rng.getrandbits(6)])) & 0xffffffff
        if (c >> 23) & 0xff == 0xff:
            c = num(F32, -x) if x != 0 else 0
        out.append((a, c))
    return list(dict.fromkeys(out))


def forms():
    """The twenty forms on `.f32`: (16-bit type, rounding modifier, sat)."""
    return [(n, rnd, sat) for n in ("f16", "bf16") for rnd in ROUNDINGS for sat in (False, True)]


CASES = []
PAIRS = {n: pairs(n) for n in NARROW}
for n, rnd, sat in forms():
    for a, c in PAIRS[n]:
        CASES.append(case(n, rnd, sat, r(a), r(c)))

# Operands and destinations, for six forms.
ONE32 = 0x3f800000
for n, rnd, sat in [("f16", "rn", False), ("f16", "rz", False), ("f16", None, True),
                    ("bf16", "rm", False), ("bf16", "rp", True), ("bf16", None, False)]:
    K = dict(n=n, rnd=rnd, sat=sat)
    fn = NARROW[n]
    x, y = exact(fn, Fraction(3, 2)), num(F32, Fraction(5, 2))
    seven = exact(fn, 7)
    at = "f16" if n == "f16" else "b16"
    # Constants as `c`.
    for c in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
              kdec("1.5"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
              k0d(0x47efffffefffffff), k0d(0x3810000000000000), k0d(0xfff0000000000000)]:
        CASES.append(case(a=r(seven), c=c, **K))
    # Registers of the bit-size types.
    for regs in ([("f32", "b16", "f32")] if n == "f16" else []) + \
            [("b32", at, "f32"), ("f32", at, "b32"), ("b32", "b16", "b32")]:
        CASES.append(case(a=r(x), c=r(y), regs=regs, **K))
    # Components as sources.
    CASES += [case(a=cr(x, "x"), c=cr(y, "y"), **K), case(a=cr(x, "y"), c=r(y), **K),
              case(a=r(x), c=cr(y, "x"), **K), case(a=cr(x, "z", "v4"), c=cr(y, "w", "v4"), **K),
              case(a=cr(x, "w", "v4"), c=cr(y, "z", "v4"), regs=("f32", "b16", "b32"), **K)]
    # Guards on a register destination, the destination as `c`.
    CASES += [case(a=r(x), c=r(y), guard=True, **K), case(a=r(x), c=r(y), guard=False, **K),
              case(a=r(x), c=r(y), dst="same_c", **K), case(a=r(x), c=r(y), dst="same_c", guard=True, **K),
              case(a=r(x), c=r(y), dst="same_c", guard=False, **K)]
    # A component of a vector register as destination, with and without a guard.
    for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
        CASES += [case(a=r(x), c=r(y), dst=d, **K), case(a=r(x), c=r(y), dst=d, guard=True, **K),
                  case(a=r(x), c=r(y), dst=d, guard=False, **K)]
    CASES.append(case(a=r(x), c=r(y), dst="comp:y", regs=("b32", at, "f32"), **K))
    if sat:
        # Where `.sat` clamps, to a component: above 1, at 1, below 0, -0, a NaN, an
        # infinity; and within the range.
        for a, c in [(exact(fn, Fraction(3, 4)), num(F32, Fraction(3, 4))),
                     (exact(fn, Fraction(-1, 2)), num(F32, Fraction(1, 4))),
                     (fn.sign, F32.sign), (fn.inf, F32.inf | F32.sign), (fn.inf | (1 << (fn.m - 1)), ONE32),
                     (fn.inf | fn.sign, ONE32), (exact(fn, 2), 0x7f7fffff),
                     (exact(fn, Fraction(1, 4)), num(F32, Fraction(1, 8))), (1, 4), (exact(fn, Fraction(1, 2)), num(F32, Fraction(1, 2)))]:
            for d in ["comp:x", "comp:y", "comp4:z", "comp4:w"]:
                CASES.append(case(a=r(a), c=r(c), dst=d, **K))
                CASES.append(case(a=r(a), c=r(c), dst=d, guard=True, **K))
# The example of the section, `add.rz.f32.bf16.sat fd, fa, fc`, is in the order of the
# syntax here: `add.rz.sat.f32.bf16`, among the forms above.

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-11 with CUDA 13.2, with `ptxas -O0`
    and with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4`, get the value of the first (`OTHER`), for both
      16-bit types and every form tried. The first component keeps its value;
    * D2: `add.sat.f32.f16` and `add.sat.f32.bf16` with a component of a vector register as
      destination and no guard do not clamp: the result is that of the same form without
      `.sat`, for the first, the second, the third and the fourth component, above 1, below 0, `-0`,
      an infinity and a NaN (`0x7fffffff`, the device's NaN). Within the range the result
      is the same either way. Under a guard that holds the result is clamped."""
    comp = k["dst"].split(":")[1] if k["dst"].startswith("comp") else None
    if k["guard"] is False and comp in ("y", "z", "w"):
        return OTHER[32], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        return (0x7fffffff if plain is None else plain), "D2"
    return None


# --- The device ------------------------------------------------------------------------------

def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the three other components of its vector register (a `.v2` has one)."""
    regs32 = sorted({t for k in cases for t in (k["regs"][0], k["regs"][2])})
    regs16 = sorted({k["regs"][1] for k in cases})
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one; .reg .pred %p, %q; .reg .b32 %o32;"]
    for t in regs32:
        lines += [f" .reg .{t} %d_{t}, %c_{t};", f" .reg .v2 .{t} %v_{t}, %vc_{t};",
                  f" .reg .v4 .{t} %w_{t}, %wc_{t};"]
    for t in regs16:
        lines += [f" .reg .{t} %a_{t};", f" .reg .v2 .{t} %va_{t};", f" .reg .v4 .{t} %wa_{t};"]
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %p, %one, 1;", " setp.eq.u32 %q, %one, 0;"]
    body = []

    def slot(v):
        if v not in mem:
            mem.append(v)
        return 8 * mem.index(v)

    def source(o, which, rt, w):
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
                    body.append(f" mov.b{w} {v}.{c}, {OTHER[w]};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        rd, ra, rc = k["regs"]
        a = source(k["a"], "a", ra, 16)
        c = source(k["c"], "c", rc, 32)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"] == "same_c":
            dst = c
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b32 {dst}, {BEFORE};")
        else:
            kind, comp = k["dst"].split(":")
            vec = f"%v_{rd}" if kind == "comp" else f"%w_{rd}"
            comps = ["x", "y"] if kind == "comp" else ["x", "y", "z", "w"]
            others = [f"{vec}.{x}" for x in comps if x != comp]
            for o in others:
                body.append(f" mov.b32 {o}, {OTHER[32]};")
            dst = f"{vec}.{comp}"
            body.append(f" mov.b32 {dst}, {BEFORE};")
        body.append(f" {guard}add.{mods(k)} {dst}, {a}, {c};")
        body.append(f" mov.b32 %o32, {dst}; st.global.b32 [%buf+OUT+{32 * i}], %o32;")
        for j, o in enumerate(others):
            body.append(f" mov.b32 %o32, {o}; st.global.b32 [%buf+OUT+{32 * i + 8 * (j + 1)}], %o32;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt):
    src, image = os.path.join(TMP, "add.ptx"), os.path.join(TMP, "add.o")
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
        vals = struct.unpack_from("<QQQQ", data, out + 32 * i)
        got.append((vals[0] & 0xffffffff, [v & 0xffffffff for v in vals[1:]]))
    return got


def observe(cases=None, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components
    of the vector register where the destination is a component."""
    cases = CASES if cases is None else cases
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(cases), 1500):
        got += run(cases[i:i + 1500], runner, opt)
    return list(zip(cases, got))


def kept_others(k, others):
    """The other components of the vector register keep their values."""
    if k["dst"].startswith("comp"):
        n = 1 if k["dst"].startswith("comp:") else 3
        return all(o == OTHER[32] for o in others[:n])
    return True


def check_reference():
    """A check of the code of the reference, not a reference for it: the conversion of
    every 16-bit operand of each format to a single against the host (`struct`'s half
    precision; `.bf16` as the upper half of a single), and `add.rn` of it and a single
    against the host's double addition rounded to single, where the double sum is exact."""
    bad = total = 0
    for h in range(1 << 16):
        for n, ref in (("f16", struct.unpack("<f", struct.pack("<f", struct.unpack("<e", struct.pack("<H", h))[0]))[0]),
                       ("bf16", struct.unpack("<f", struct.pack("<I", h << 16))[0])):
            total += 1
            v = decode(NARROW[n], h)
            want = af.encode(F32, v) if v[0] != "nan" else None
            got = struct.unpack("<I", struct.pack("<f", ref))[0]
            if (want is None) != (ref != ref) or (want is not None and want != got):
                bad += 1
    rng = random.Random(20261211)
    for _ in range(20000):
        h, c = rng.getrandbits(16), rng.getrandbits(32)
        x = struct.unpack("<e", struct.pack("<H", h))[0] + struct.unpack("<f", struct.pack("<I", c))[0]
        want = add_bits("rn", False, "f16", h, c)
        total += 1
        if x != x:
            bad += want is not None
            continue
        try:
            got = struct.unpack("<I", struct.pack("<f", x))[0]
        except OverflowError:
            got = 0x7f800000 if x > 0 else 0xff800000
        # A double sum of a half and a single is exact unless the exponents are far apart,
        # where rounding the double to single can round twice; those are left out.
        e = lambda v: v[1].numerator.bit_length() - v[1].denominator.bit_length() if v[0] == "num" else 0
        vh, vc = decode(F16, h), decode(F32, c)
        if vh[0] == "num" and vc[0] == "num" and abs(e(vh) - e(vc)) > 25:
            total -= 1
            continue
        bad += want != got
    print(("ok    " if not bad else "FAIL  ") +
          f"the reference agrees with the host on {total - bad} of {total} conversions and sums")
    return 1 if bad else 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    if not record:
        fail = check_reference()
    for k, (d, others) in observe(opt=opt):
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(want, d) and kept_others(k, others)
        nan_note = f"   (the device's NaN: {d:#x})" if want is None else ""
        if record:
            print(f"    {n!r}: {d:#x},   the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}") +
                  ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {show(want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {rec:#x}, the section gives {show(want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{nan_note}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {show(want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
