#!/usr/bin/env python3
"""Floating-point `mad` on the device (PTX ISA 9.7.3.7).

```
mad{.ftz}{.sat}.f32      d, a, b, c;    // .target sm_1x
mad.rnd{.ftz}{.sat}.f32  d, a, b, c;    // .target sm_20
mad.rnd.f64              d, a, b, c;    // .target sm_13 and higher

.rnd = { .rn, .rz, .rm, .rp };
```

For `sm_20` and higher, `mad.f32` and `mad.f64` compute "the product of `a` and `b` to
infinite precision and then add `c` to this product, again in infinite precision. The
resulting value is then rounded ... using the rounding mode specified by `.rnd`", and
"`mad.{f32,f64}` is the same as `fma.{f32,f64}`". `mad.ftz.f32` "flushes subnormal inputs
and results to sign-preserving zero"; `mad.sat.f32` "clamps the result to [0.0, 1.0]. NaN
results are flushed to +0.0f." That is the reading of `fma` (9.7.3.6) word for word, so
**the reference** here is the one of `scripts/probes/fma.py`, which this file imports: exact
rational arithmetic, one rounding by `round_to` of `add-float.py`, the rules of IEEE 754 for
zeros, infinities and invalid operations, `.ftz` on the inputs and on a result that is
below the smallest normal number after rounding with an unbounded exponent, `.sat` after
it. The host's floating point is not used.

Every case runs on the local GPU, the module assembled by `ptxas -O0` for `sm_120` (the
toolchain the model is of), and is compared with the section:

* **each of the twenty forms** `mad.rnd{.ftz}{.sat}.f32` and `mad.rnd.f64` on the triples
  of operands of `fma.py` (`triples`), the same for every form of a type: results a product
  rounded first would not give, ties of the exact result in each mode and beside them,
  exact results, cancellation to zero and the sign of the zero in each mode, zero products
  with zeros of either sign, overflow, subnormal results and the boundary of `.ftz`,
  subnormal operands in each position (with `.ftz` and without), zeros and infinities of
  either sign, zero times infinity with each kind of `c`, an infinity minus an infinity,
  quiet and signalling NaNs with payloads in each position, `.sat` at 0, at 1, above 1,
  below 0, for `-0`, a NaN and an infinity, and pseudo-random triples;
* for eight forms (`.f32` with each rounding modifier and with `.ftz`, `.sat` or both; `.f64`
  with each): constants (`0f`, `0d`, decimal) in each position and in all three, registers
  of the bit-size type, components of `.v2` and `.v4` registers as sources (with `.rz`,
  `.rm` and `.rp` too, on which `ptxas` stops for `div` and `sqrt.f64`), a guard that holds
  and one that does not, the destination as each source, one register as several sources;
* **a component of a vector register as destination**: the first and the second of a
  `.v2`, the third and the fourth of a `.v4 .f32`, without a guard, under a guard that holds
  and under one that does not. Each component starts with a value of its own (`START`), so
  that what a component gets is seen to come from where it comes from (D1);
* `mad.sat.f32` to a component, where it clamps: above 1, below 0, `-0`, a NaN, an infinity,
  zero times infinity, and within the range (D2);
* the example of the section, `@p mad.f32 d,a,b,c;`, which is of `sm_1x` (see below).

**`fma` beside it.** Every case above is also run with `fma` in place of `mad`, the same
modifiers and operands in the same module, and the bits of the two are compared: the
destination and the other components, NaN results included. That is an observation, beside
the comparison of each with the section.

**The forms of `sm_1x`.** `mad{.ftz}{.sat}.f32` without a rounding modifier is a form of
".target sm_1x"; on `sm_20` and higher "a rounding modifier is required" (PTX 2.0 on). The
section gives it a meaning of its own for `sm_1x` devices ("the product of `a` and `b` at
double precision, and then the mantissa is truncated to 23 bits, but the exponent is
preserved"; for `c = +/-0.0` that of a `mul` and an `add`), which no device at hand has, and
"When JIT-compiled for SM 2.0 devices, `mad.f32` is implemented as a fused multiply-add
(i.e., `fma.rn.ftz.f32`)". `ptxas` takes a module of `.target sm_10` to `sm_13` and
assembles it for `sm_120`, so the device can run these forms: here `mad.f32`,
`mad.ftz.f32`, `mad.sat.f32` and `mad.ftz.sat.f32` of `.target sm_10` and of `sm_13`, on the
single-precision triples, compared with `fma.rn.ftz.f32` (and `.sat`) as the section reads
for SM 2.0 devices; and `mad.rn.f64` of `.target sm_13`, which the section gives as on
`sm_20`. The model refuses the single-precision forms (`unsupported`): what they compute is
not fixed for every operand by the text. A module of these targets has no semantics in the
model (`Config.hasSemantics`, `sm_70`).

**The assembler**, without the GPU (`TARGET_CASES`): which of `mad.f32`, `mad.ftz.f32`,
`mad.sat.f32`, `mad.ftz.sat.f32`, `mad.rn.f32`, `mad.rz.ftz.sat.f32`, `mad.f64` and `mad.rn.f64` `ptxas` takes, under the
versions 7.0, 7.8, 8.6 and 9.2 with the targets `sm_10`, `sm_11`, `sm_12`, `sm_13`, `sm_20`,
`sm_75` and (from 7.8) `sm_90` and (9.2) `sm_120` (224 cases), and, outside the range of the
project and from the text only, under older versions with `sm_13` and `sm_20` (1.3, 1.4,
2.0, 3.0, 3.1, 3.2, the module without `.address_size` before 2.3, which those versions
lack; 96 cases). Every module names its `.target` and is assembled with
`ptxas -O0 -arch=sm_120`. Each answer is compared with what was recorded on 2026-12-09 (CUDA
13.2), and beside it is printed what the section says.

**What `ptxas` accepts and the model does not** is in `STRICT_CASES`: a single-precision
constant in `mad.f64`. The section has no such operand; the device's reading is recorded.

**Where the device does not do what the section says**, `deviates` says what was observed
and the entry of `docs/deviations.md`; the model does not define those forms. Such a case
is `ok` as long as the device gives what was recorded.

  mad-float.py            compare with the spec and the recorded deviations; exit status 1 on a difference
  mad-float.py --record   print what the device gives beside what the section says
  mad-float.py -O3        the same with the optimizer of the assembler on, which is not the model's
  mad-float.py --levels   compare the bits of every case with -O0 and with -O3 with each other
"""
import importlib.util, os, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

# The probe of `fma` (9.7.3.6): its reference (`fma_bits`), its triples, its cases and their
# names; and through it the formats and constants of `add-float.py`.
_spec = importlib.util.spec_from_file_location("fma_probe", os.path.join(HERE, "fma.py"))
fp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fp)
F32, F64, num = fp.F32, fp.F64, fp.num
r, cr, k0f, k0d, kdec = fp.r, fp.cr, fp.k0f, fp.k0d, fp.kdec
width, resolve, operand_bits = fp.width, fp.resolve, fp.operand_bits

ROUNDINGS = fp.ROUNDINGS
SM1X = ("sm_10", "sm_11", "sm_12", "sm_13")


def case(t, rnd, ftz, sat, a, b, c, op="mad", target="sm_120", **kw):
    """One instruction, `op.rnd{.ftz}{.sat}.t dst, a, b, c`, in a module of `.target target`;
    the rest as `fma.py`'s `case`. `rnd` is None for a form without a rounding modifier."""
    k = fp.case(t, rnd, ftz, sat, a, b, c, **kw)
    k.update(op=op, target=target)
    return k


def name(k):
    n = k["op"] + fp.name(k)[3:]
    return n if k["target"] == "sm_120" else f"{n} (.target {k['target']})"


# What each component of a vector register holds before the instruction: a value of its
# own, so that a component that gets another's value shows whose. A register destination
# starts with `BEFORE`.
START = {32: {"x": 0x11111111, "y": 0x22222222, "z": 0x33333333, "w": 0x44444444},
         64: {"x": 0x1111111111111111, "y": 0x2222222222222222}}
BEFORE = {32: 0x0D0C0B0A, 64: 0x0D0C0B0A0D0C0B0A}


def comps(k):
    """The components of the vector register of the destination, if it is a component."""
    if not k["dst"].startswith("comp"):
        return []
    return ["x", "y"] if k["dst"].startswith("comp:") else ["x", "y", "z", "w"]


def dest_comp(k):
    return k["dst"].split(":")[1] if k["dst"].startswith("comp") else None


def before(k):
    w = width(k["t"])
    if k["dst"].startswith("same_"):
        return operand_bits(k, k[k["dst"][5:]])
    if dest_comp(k):
        return START[w][dest_comp(k)]
    return BEFORE[w]


def spec(k):
    """The result the section gives: the bits, or None for a NaN. Without a rounding
    modifier (`sm_1x`), the reading for SM 2.0 devices: `fma.rn.ftz.f32`, with `.sat` if
    the form has it."""
    if k["guard"] is False:
        return before(k)
    a, b, c = (operand_bits(k, k[x]) for x in "abc")
    f = F32 if k["t"] == "f32" else F64
    if k["rnd"] is None:
        return fp.fma_bits(f, "rn", True, k["sat"], a, b, c)
    return fp.fma_bits(f, k["rnd"], k["ftz"], k["sat"], a, b, c)


def agrees(k, want, got):
    if want is None:
        return fp.is_nan(F32 if k["t"] == "f32" else F64, got)
    return got == want


def kept_others(k, others):
    """The other components of the vector register keep their values."""
    w = width(k["t"])
    return all(o == START[w][c] for o, c in zip(others, [c for c in comps(k) if c != dest_comp(k)]))


# --- The cases ------------------------------------------------------------------------------

def forms():
    """The twenty forms of the section that have a rounding modifier: (type, rnd, ftz, sat)."""
    out = []
    for rnd in ROUNDINGS:
        for ftz in (False, True):
            for sat in (False, True):
                out.append(("f32", rnd, ftz, sat))
        out.append(("f64", rnd, False, False))
    return out


T32, T64 = fp.T32, fp.T64
CASES = []
for t, rnd, ftz, sat in forms():
    for a, b, c in (T32 if t == "f32" else T64):
        CASES.append(case(t, rnd, ftz, sat, r(a), r(b), r(c)))

ONE32, HALF32, ONE64 = 0x3f800000, 0x3f000000, 0x3ff0000000000000
for t, rnd, ftz, sat in [("f32", "rn", False, False), ("f32", "rz", True, False), ("f32", "rm", False, True),
                         ("f32", "rp", True, True), ("f64", "rn", False, False), ("f64", "rz", False, False),
                         ("f64", "rm", False, False), ("f64", "rp", False, False)]:
    K = dict(t=t, rnd=rnd, ftz=ftz, sat=sat)
    f = F32 if t == "f32" else F64
    x, y, w = num(f, Fraction(3, 2)), num(f, Fraction(5, 2)), num(f, Fraction(-1, 4))
    bits_reg = f"b{width(t)}"
    seven, mseven, one = num(f, 7), num(f, -7), num(f, 1)
    # Constants as each source and as all three.
    if t == "f32":
        for k in [k0f(ONE32), k0f(0x7fc12345), k0f(0xff800000), k0f(0x00000003), k0f(0x80000000),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75"), k0d(0x3fb999999999999a), k0d(0x7ff8000000000123),
                  k0d(0x47efffffefffffff), k0d(0x3810000000000000)]:
            CASES += [case(a=k, b=r(seven), c=r(one), **K), case(a=r(mseven), b=k, c=r(one), **K),
                      case(a=r(seven), b=r(one), c=k, **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), c=kdec("-0.25"), **K),
                  case(a=k0f(0x7f7fffff), b=k0f(0x40000000), c=k0f(0xff7fffff), **K),
                  case(a=k0f(0x3f800001), b=k0f(0x3f800001), c=k0f(0xbf800002), **K),
                  case(a=k0f(0x00000001), b=k0f(0x3f000000), c=k0f(0x80000000), **K)]
    else:
        for k in [k0d(ONE64), k0d(0x7ff8000000012345), k0d(0xfff0000000000000), k0d(0x0000000000000003),
                  kdec("1.5"), kdec("0.1"), kdec("-2.75")]:
            CASES += [case(a=k, b=r(seven), c=r(one), **K), case(a=r(mseven), b=k, c=r(one), **K),
                      case(a=r(seven), b=r(one), c=k, **K)]
        CASES += [case(a=kdec("1.5"), b=kdec("2.5"), c=kdec("-0.25"), **K),
                  case(a=k0d(0x7fefffffffffffff), b=k0d(0x4000000000000000), c=k0d(0xffefffffffffffff), **K),
                  case(a=k0d(0x3ff0000000000001), b=k0d(0x3ff0000000000001), c=k0d(0xbff0000000000002), **K)]
    # Registers of the bit-size type.
    for regs in [(bits_reg, t, t, t), (t, bits_reg, t, t), (t, t, bits_reg, t), (t, t, t, bits_reg),
                 (bits_reg,) * 4]:
        CASES.append(case(a=r(x), b=r(y), c=r(w), regs=regs, **K))
    # Components as sources.
    CASES += [case(a=cr(x, "x"), b=cr(y, "y"), c=r(w), **K), case(a=cr(x, "y"), b=r(y), c=cr(w, "x"), **K),
              case(a=r(x), b=cr(y, "x"), c=cr(w, "y"), **K)]
    if t == "f32":
        CASES += [case(a=cr(x, "z", "v4"), b=cr(y, "w", "v4"), c=cr(w, "x", "v4"), **K)]
    # Guards on a register destination, the destination as each source, one register as
    # several sources.
    CASES += [case(a=r(x), b=r(y), c=r(w), guard=True, **K), case(a=r(x), b=r(y), c=r(w), guard=False, **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_a", **K), case(a=r(x), b=r(y), c=r(w), dst="same_b", **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", guard=True, **K),
              case(a=r(x), b=r(y), c=r(w), dst="same_c", guard=False, **K),
              case(a=r(x), b="a", c=r(w), **K), case(a=r(x), b=r(y), c="a", **K), case(a=r(x), b="a", c="a", **K)]
    # A component of a vector register as destination, with and without a guard; and with a
    # component as a source too.
    for d in ["comp:x", "comp:y"] + (["comp4:z", "comp4:w"] if t == "f32" else []):
        CASES += [case(a=r(x), b=r(y), c=r(w), dst=d, **K), case(a=r(x), b=r(y), c=r(w), dst=d, guard=True, **K),
                  case(a=r(x), b=r(y), c=r(w), dst=d, guard=False, **K)]
    CASES += [case(a=cr(x, "x"), b=r(y), c=cr(w, "y"), dst="comp:y", **K)]
    if sat:
        # Where `.sat` clamps, to a component: above 1, below 0, -0, a NaN, an infinity, zero
        # times infinity; and within the range.
        for a, b, c in [(num(f, Fraction(3, 4)), ONE32, num(f, Fraction(3, 4))),
                        (num(f, Fraction(-1, 2)), ONE32, num(f, Fraction(1, 4))),
                        (0x80000000, ONE32, 0x80000000), (0x7f800000, ONE32, 0xff800000),
                        (0x7fc00000, ONE32, ONE32), (0xff800000, ONE32, ONE32),
                        (0x7f800000, 0, ONE32), (0x7f7fffff, 0x40000000, 0),
                        (num(f, Fraction(1, 4)), ONE32, num(f, Fraction(1, 8))),
                        (0x00000003, ONE32, 0x00000004), (HALF32, ONE32, HALF32)]:
            for d in ["comp:x", "comp:y", "comp4:w"]:
                CASES.append(case(a=r(a), b=r(b), c=r(c), dst=d, **K))

# A case is there once: the lists above meet.
CASES = list({name(k): k for k in reversed(CASES)}.values())[::-1]

# `fma` with the same modifiers and operands, beside each case of `mad`.
TWINS = [dict(k, op="fma") for k in CASES]

# The forms of `sm_1x`, without a rounding modifier, and `mad.rn.f64` of `sm_13`; the
# example of the section, `@p mad.f32 d,a,b,c;`, with a guard that holds and one that does
# not.
OLD = []
for target in ("sm_10", "sm_13"):
    for ftz in (False, True):
        for sat in (False, True):
            for a, b, c in T32:
                OLD.append(case("f32", None, ftz, sat, r(a), r(b), r(c), target=target))
    OLD += [case("f32", None, False, False, r(0x3fc00000), r(0x40200000), r(0xbe800000), guard=g, target=target)
            for g in (True, False)]
for a, b, c in T64:
    OLD.append(case("f64", "rn", False, False, r(a), r(b), r(c), target="sm_13"))
OLD = list({name(k): k for k in reversed(OLD)}.values())[::-1]


def deviates(k):
    """Where the device does not do what the section says: what it gives, and the entry of
    `docs/deviations.md`; or None. Observed on 2026-12-09 with CUDA 13.2, with `ptxas -O0`
    and with `-O3`, for every case of the kind:

    * D1: under a guard that does not hold, the second component of a `.v2` register, and
      the third and the fourth of a `.v4 .f32`, get the value of the first, for both types
      and every form tried. The first component keeps its value, and so do the others;
    * D2: `mad.sat.f32` with a component of a vector register as destination and no guard
      does not clamp: the result is that of the same form without `.sat`, `.ftz` applied,
      a NaN `0x7fffffff`. Under a guard that holds the result is clamped."""
    comp = dest_comp(k)
    w = width(k["t"])
    if k["guard"] is False and comp in ("y", "z", "w"):
        return START[w]["x"], "D1"
    if k["sat"] and comp and k["guard"] is None:
        plain = spec(dict(k, sat=False))
        return (0x7fffffff if plain is None else plain), "D2"
    return None


# What `ptxas` accepts and the section does not have: a single-precision constant in
# `mad.f64`. The model does not define it (`STRICTER`); the device's reading is recorded.
STRICT_CASES = []
for rnd in ROUNDINGS:
    for pos in "abc":
        for bits in [0x3f800000, 0x7f800000, 0xbf800000]:
            ops = {"a": r(num(F64, 2)), "b": r(num(F64, 3)), "c": r(num(F64, 1))}
            ops[pos] = k0f(bits)
            STRICT_CASES.append(case("f64", rnd, False, False, **ops))
STRICT_CASES.append(case("f64", "rn", False, False, k0f(0x3f800000), k0f(0x40000000), k0f(0x40400000)))


# --- The assembler ---------------------------------------------------------------------------

TARGET_INSTRS = ["mad.f32 %f1, %f2, %f3, %f0;", "mad.ftz.f32 %f1, %f2, %f3, %f0;", "mad.sat.f32 %f1, %f2, %f3, %f0;",
                 "mad.ftz.sat.f32 %f1, %f2, %f3, %f0;",
                 "mad.rn.f32 %f1, %f2, %f3, %f0;", "mad.rz.ftz.sat.f32 %f1, %f2, %f3, %f0;",
                 "mad.f64 %fd1, %fd2, %fd3, %fd0;", "mad.rn.f64 %fd1, %fd2, %fd3, %fd0;"]


def section_says(version, target, instr):
    """What the section says of the instruction under the version and the target: `valid`
    (the model defines it), `valid, refused` (valid PTX the model refuses by name),
    `invalid`, or `not available` (the feature table)."""
    sm = int(target[3:])
    vmaj, vmin = (int(x) for x in version.split("."))
    rounded = re.match(r"mad\.r[nzmp]\.", instr) is not None
    if ".f64" in instr:
        if not rounded and (vmaj, vmin) >= (1, 4):
            return "invalid"          # "a rounding modifier is required for mad.f64" from 1.4
        return "valid" if sm >= 13 else "not available"   # "mad.f64 requires sm_13"
    if not rounded:
        return "valid, refused" if sm < 20 else "invalid"   # required for sm_20 from 2.0
    return "valid" if sm >= 20 else "not available"        # rounding modifiers need sm_20


# (version, target, instruction) -> whether ptxas 13.2 takes it, as recorded on 2026-12-09.
# Where it differs from the section, `NOTE` says why.
TARGET_GRID = [(v, t) for v in ("7.0", "7.8", "8.6", "9.2")
               for t in ("sm_10", "sm_11", "sm_12", "sm_13", "sm_20", "sm_75")
               + (("sm_90",) if v != "7.0" else ()) + (("sm_120",) if v == "9.2" else ())] + \
              [(v, t) for v in ("1.3", "1.4", "2.0", "3.0", "3.1", "3.2") for t in ("sm_13", "sm_20")]


def ptxas_expected(version, target, instr):
    """What `ptxas` was seen to answer: `ok` or `err`."""
    sm = int(target[3:])
    vmaj, vmin = (int(x) for x in version.split("."))
    if (vmaj, vmin) < (2, 0) and sm >= 20:
        return "err"                  # the version has no such target
    if (vmaj, vmin) < (1, 2) and sm >= 13:
        return "err"
    rounded = re.match(r"mad\.r[nzmp]\.", instr) is not None
    if ".ftz" in instr and (vmaj, vmin) < (1, 4):
        return "err"                  # "Feature '.ftz' requires PTX ISA .version 1.4 or later"
    if ".f64" in instr:
        return "ok" if rounded or (vmaj, vmin) < (1, 4) else "err"
    if rounded:
        return "ok" if sm >= 20 else "err"
    return "ok" if sm < 20 or (vmaj, vmin) <= (3, 1) else "err"


def note(version, target, instr):
    sm = int(target[3:])
    vmaj, vmin = (int(x) for x in version.split("."))
    if ".ftz" in instr and (vmaj, vmin) < (1, 4) and section_says(version, target, instr) != "invalid":
        return "ptxas asks PTX 1.4 for .ftz, which the section does not say"
    if ".f64" in instr and sm < 13 and ptxas_expected(version, target, instr) == "ok":
        return "ptxas takes .f64 below sm_13, where the section says \"mad.f64 requires sm_13 or higher\""
    if ".f64" not in instr and sm >= 20 and (2, 0) <= (vmaj, vmin) <= (3, 1) \
            and not re.match(r"mad\.r[nzmp]\.", instr):
        return "the Errata: \"for PTX ISA version 3.0 and earlier, ptxas does not enforce this requirement\", and 3.1 warns"
    return ""


def check_targets():
    """`ptxas` on the grid, compared with what was recorded; the section's verdict beside."""
    fail = 0
    path = os.path.join(TMP, "target.ptx")
    for version, target in TARGET_GRID:
        for instr in TARGET_INSTRS:
            old = tuple(int(x) for x in version.split(".")) < (2, 3)
            lines = [f".version {version}", f".target {target}"] + ([] if old else [".address_size 64"]) + \
                    [".entry k() {", " .reg .f32 %f<4>; .reg .f64 %fd<4>;", f" {instr}", " ret;", "}"]
            open(path, "w").write("\n".join(lines) + "\n")
            p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", os.devnull, path],
                               capture_output=True, text=True)
            got = "ok" if p.returncode == 0 else "err"
            msg = next((l.split(":", 2)[-1].strip() for l in (p.stdout + p.stderr).split("\n")
                        if re.search(r"(error|warning)\s*:", l)), "")
            want = ptxas_expected(version, target, instr)
            says = section_says(version, target, instr)
            text = f"PTX {version} .target {target}: {instr[:-1].split(' %')[0]}"
            extra = f"; {note(version, target, instr)}" if note(version, target, instr) else ""
            if tuple(int(x) for x in version.split(".")) < (7, 0):
                extra += "; outside the range of the project (PTX 7.0 to 9.5), from the text"
            if got == want:
                print(f"ok    {text}: ptxas {'takes it' if got == 'ok' else 'rejects it'}"
                      f"{' (' + msg + ')' if msg else ''}; the section: {says}{extra}")
            else:
                print(f"FAIL  {text}: ptxas {got}, recorded {want} ({msg}); the section: {says}")
                fail = 1
    return fail


# --- The device ------------------------------------------------------------------------------

def kernel(cases, target):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 32 bytes: the destination, and for a
    component the other components of its vector register."""
    regs = sorted({x for k in cases for x in k["regs"]})
    lines = [".version 9.2", f".target {target}", ".address_size 64",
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
            for c in (["x", "y"] if vec == "v2" else ["x", "y", "z", "w"]):
                if c != comp:
                    body.append(f" mov.b{w} {v}.{c}, {START[w][c]};")
            body.append(f" mov.b{w} {v}.{comp}, {reg};")
            return f"{v}.{comp}"
        return reg

    for i, k in enumerate(cases):
        w = width(k["t"])
        rd, ra, rb, rc = k["regs"]
        srcs = {}
        for which, rt in zip("abc", (ra, rb, rc)):
            o = k[which]
            srcs[which] = srcs[o] if isinstance(o, str) else source(k, o, which, rt)
        guard = {None: "", True: "@%p ", False: "@%q "}[k["guard"]]
        others = []
        if k["dst"].startswith("same_"):
            dst = srcs[k["dst"][5:]]
        elif k["dst"] == "reg":
            dst = f"%d_{rd}"
            body.append(f" mov.b{w} {dst}, {BEFORE[w]};")
        else:
            vec = f"%v_{rd}" if k["dst"].startswith("comp:") else f"%w_{rd}"
            for c in comps(k):
                body.append(f" mov.b{w} {vec}.{c}, {START[w][c]};")
            others = [f"{vec}.{c}" for c in comps(k) if c != dest_comp(k)]
            dst = f"{vec}.{dest_comp(k)}"
        body.append(f" {guard}{k['op']}.{fp.mods(k)} {dst}, {srcs['a']}, {srcs['b']}, {srcs['c']};")
        body.append(f" mov.b{w} %o{w}, {dst}; st.global.b{w} [%buf+OUT+{32 * i}], %o{w};")
        for j, o in enumerate(others):
            body.append(f" mov.b{w} %o{w}, {o}; st.global.b{w} [%buf+OUT+{32 * i + 8 * (j + 1)}], %o{w};")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt, target):
    src, image = os.path.join(TMP, "mad.ptx"), os.path.join(TMP, "mad.o")
    code, mem, out = kernel(cases, target)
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
        n = len(comps(k)) - 1 if comps(k) else 0
        got.append((vals[0] & mask, [v & mask for v in vals[1:1 + n]]))
    return got


RUNNER = None


def observe(cases, opt="-O0"):
    """Every case with what the device gives: the destination, and the other components of
    the vector register where the destination is a component. The cases of one target
    share modules of at most 1,000 instructions."""
    global RUNNER
    if RUNNER is None:
        RUNNER = os.path.join(TMP, "kernelrun")
        subprocess.run(["gcc", "-O1", "-o", RUNNER, os.path.join(HERE, "kernelrun.c"),
                        f"-I{CUDA}/include", "-lcuda"], check=True)
    got = {}
    for target in dict.fromkeys(k["target"] for k in cases):
        idx = [i for i, k in enumerate(cases) if k["target"] == target]
        for j in range(0, len(idx), 1000):
            part = idx[j:j + 1000]
            for i, g in zip(part, run([cases[i] for i in part], RUNNER, opt, target)):
                got[i] = g
    return [(k, got[i]) for i, k in enumerate(cases)]


def levels():
    """The bits of every case of `mad`, of `fma` beside it and of `STRICT_CASES`, with
    `ptxas -O0` and with `-O3`, compared with each other: the destination and the other
    components. A run at one level compared with the section does not show this where the
    result is a NaN, for which the section takes any NaN. Exit status 1 if a case differs."""
    fail, same, nan_diff = 0, 0, 0
    cases = CASES + OLD + TWINS + STRICT_CASES
    for (k, (d0, o0)), (_, (d3, o3)) in zip(observe(cases, "-O0"), observe(cases, "-O3")):
        if d0 == d3 and o0 == o3:
            same += 1
            continue
        f = F32 if k["t"] == "f32" else F64
        if o0 == o3 and fp.is_nan(f, d0) and fp.is_nan(f, d3):
            nan_diff += 1
            print(f"FAIL  {name(k)}: another NaN, {d0:#x} with -O0 and {d3:#x} with -O3")
        else:
            print(f"FAIL  {name(k)}: {d0:#x} {[hex(x) for x in o0]} with -O0, {d3:#x} {[hex(x) for x in o3]} with -O3")
        fail = 1
    print(("ok    " if not fail else "FAIL  ") + f"{same} of {len(cases)} cases give the same bits with -O0 and "
          f"-O3 ({len(CASES + OLD)} of mad, {len(TWINS)} of fma beside them, {len(STRICT_CASES)} STRICTER); "
          f"{nan_diff} give another NaN; {len(cases) - same - nan_diff} differ otherwise")
    return fail


def main():
    if "--levels" in sys.argv:
        return levels()
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    record = "--record" in sys.argv
    fail, seen = 0, set()
    if not record:
        fail |= check_targets()
    mads = observe(CASES + OLD, opt)
    fmas = observe(TWINS, opt)
    for k, (d, others) in mads:
        n, want = name(k), spec(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        good = agrees(k, want, d) and kept_others(k, others)
        nan = f"   (the device's NaN: {d:#x})" if want is None else ""
        old = "   (sm_1x: the section's reading for SM 2.0 devices, fma.rn.ftz.f32)" \
            if k["rnd"] is None and k["guard"] is not False else ""
        if record:
            print(f"    {n!r}: {d:#x} {[hex(o) for o in others]},   the section gives "
                  f"{'a NaN' if want is None else hex(want)}" + ("" if good else "   <-- differs"))
        elif deviates(k) and not agrees(k, want, deviates(k)[0]):
            rec, entry = deviates(k)
            if d == rec and kept_others(k, others):
                print(f"ok    {n}   (the device gives {d:#x}, the section {fp.show(k, want)}: {entry})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x} {[hex(o) for o in others]}, recorded was "
                      f"{rec:#x}, the section gives {fp.show(k, want)}")
                fail = 1
        elif good:
            print(f"ok    {n}{nan}{old}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, the section gives {fp.show(k, want)}" +
                  ("" if kept_others(k, others) else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    # `fma` beside `mad`: the same bits, NaNs included.
    same, nans, ref_nans, other = 0, 0, 0, []
    for (k, got), (_, twin) in zip(mads, fmas):
        if got == twin:
            same += 1
            nans += fp.is_nan(F32 if k["t"] == "f32" else F64, got[0])
            ref_nans += spec(k) is None
        else:
            other.append((k, got, twin))
    for k, got, twin in other:
        print(f"FAIL  {name(k)}: mad gives {got[0]:#x} {[hex(o) for o in got[1]]}, fma "
              f"{twin[0]:#x} {[hex(o) for o in twin[1]]}")
    if not record:
        print(("ok    " if not other else "FAIL  ") + f"mad and fma with the same modifiers and operands give "
              f"the same bits in {same} of {len(CASES)} cases (the destination and the other components; "
              f"in {nans} of them the device's destination is a NaN, in {ref_nans} the section gives one)")
    fail |= 1 if other else 0
    # What `ptxas` accepts beyond the section: recorded, not defined.
    for k, (d, _) in observe(STRICT_CASES, opt):
        n, reading = name(k), spec(k)
        if record:
            print(f"    {n!r}: {d:#x},   with the 32 bits extended with zeros {fp.show(k, reading)}")
        elif agrees(k, reading, d):
            print(f"ok    {n}   (STRICTER: not defined; the device reads the constant's 32 bits "
                  f"extended with zeros and gives {d:#x})")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}, recorded was {fp.show(k, reading)}")
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
