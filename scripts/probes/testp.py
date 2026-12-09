#!/usr/bin/env python3
"""`testp` on the device (PTX ISA 9.7.3.1).

    testp.op.type  p, a;  // result is .pred

    .op   = { .finite, .infinite, .number, .notanumber, .normal, .subnormal };
    .type = { .f32, .f64 };

"testp tests common properties of floating-point numbers and returns a predicate value of 1
if True and 0 if False." This runs `testp` on the local GPU, the module assembled by
`ptxas -O0`, which is the toolchain the model is of, and compares every result with what
the section says, read here from the value the operand stands for and not from the model:

* `.finite`: "not infinite or NaN"; `.infinite`: "positive or negative infinity";
  `.number`: "not NaN"; `.notanumber`: NaN;
* `.normal`: "a normal number (not NaN, not infinity)", and "positive and negative zero
  are considered normal numbers": a finite value that is zero or at least the smallest
  normal number in magnitude;
* `.subnormal`: "a subnormal number (not NaN, not infinity)": a value that is not zero and
  below the smallest normal number in magnitude.

The class of a value is computed with Python's floats (IEEE 754 doubles): a NaN, an
infinity, a zero, or a number compared with `2^-126` or `2^-1022`.

A predicate cannot be stored: each case gives the destination `%p` a value before the
instruction (by `setp.ne.u32` from a word of memory) and reads it back after it with
`selp.u32` into memory. The value before is the complement of what the section gives, so
that a write shows, and so does a missing one; where the instruction is not executed, it
must keep that value. The exception is the destination as its own guard: there the value
before is what the guard asks (`%p` true for `@%p`, false for `@!%p`), and where the guard
holds and the result is that same value, a missing write would not show: 48 of the 2,070
executed cases of defined forms (18 under `@%p` with the result true, 30 under `@!%p` with
the result false).

The cases:

* each of the six tests with each type, on every value of `F32` or `F64` from a register
  of the type: both zeros, the smallest and the largest subnormal number and the smallest
  and the largest normal number of either sign, one and minus one, both infinities, quiet
  NaNs with three payloads of either sign, signalling NaNs with three positive payloads
  (`1`, the largest, and one between) and two negative ones (`1` and the largest), and
  numbers at random: twenty of any bits, ten subnormal numbers and ten NaNs
  (`random.Random(9731)`);
* a register of the bit-size type of the size (`.b32`, `.b64`), and components of vector
  registers (`.x` and `.y` of `.v2 .f32`, `.z` and `.w` of `.v4 .f32`, `.y` of `.v2 .b32`,
  `.x` and `.y` of `.v2 .f64`, `.y` of `.v2 .b64`), each with the twelve values of `SOME`;
  the other components hold a value for which the test gives the other result, so that a
  wrong component shows;
* constants: `0f` for `.f32`, `0d` for both types, decimal numbers for both, among them
  doubles that `.f32` rounds to a zero, to the smallest subnormal number, to the smallest
  normal number, to the largest number and to infinity, and a signalling double NaN;
* guards: a guard that holds and one that does not, also negated; and the destination as
  its own guard (`@%p testp... %p, a` and `@!%p`), executed and not. Where the guard holds
  the result is compared with the spec. Where it does not, the device writes the result of
  the test anyway: `ptxas` drops the guard of `testp` (`docs/deviations.md`, D22). Those 192
  cases are recorded (`deviates`): each must give the result of the test, which in 144 of
  them is not the value `%p` had (in 48 it coincides); the model does not define a guarded
  `testp`. Each case also has a control, a `setp` into `%c` under the same guard just before
  the `testp`, which must be set exactly where the guard holds; the line `guarded cases: ...`
  gives the three counts and the controls;
* the two examples of the section, with the names they have there (`isnan`, `f0`, `p`,
  `X`);
* forms that `ptxas` takes and the spec does not have (`STRICTER`, refused by the decoder),
  whose results are recorded and not compared with the spec: a single-precision constant
  (`0f`) with `.f64`, whose results agree with its 32 bits extended with zeros (a subnormal
  double, or zero; any other subnormal double gives the same results, so the encoding is not
  established), and `testp` without a test (`testp.f32 p, a`), with `%p` false and true
  before, where `%p` keeps the value it had (`no_test`).

Every case is also run with each of the six tests, so that the cases tell the tests apart:
`tells_apart` checks before it runs that for each test some case has a result that each of
the other five would not give.

Then `scripts/probes/testp-exhaustive.c` is built and run: all 2^32 single-precision
operands and 4,128,768 double-precision ones, compared on the host with the classes of
`fpclassify` (see that file).

What the device gives for the cases in which the instruction is executed and whose form the
model defines is written into `Tests/Instructions/TestpVectors.lean`
(`scripts/probes/testp-vectors.py`), where the model's `test` is checked against it.

  testp.py              compare with the spec (and the recorded forms); exit status 1 on a difference
  testp.py --record     print what the device gives beside what the section says
  testp.py --no-exhaustive  leave out the run of every operand
  testp.py -O3          the same with the optimizer of the assembler on, which is not the model's
"""
import math, os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

OPS = ["finite", "infinite", "number", "notanumber", "normal", "subnormal"]
TYPES = ["f32", "f64"]


def width(t): return int(t[1:])


def r(v): return ("reg", v)           # a register loaded with these bits
def f32(bits): return ("f32", bits)   # `0f` and eight hex digits
def f64(bits): return ("f64", bits)   # `0d` and sixteen hex digits
def dec(text): return ("dec", text)   # a decimal floating-point constant
def expr(text, x): return ("expr", (text, x))   # a constant expression, and its value as a double


def case(op, t, a, reg=None, guard=None, wider=False, example=None, pre=0):
    """One instruction: `{guard} testp.op.t %p, a`.

    `reg` is the register `a` is loaded into: None for one of the type, `b32` or `b64` for
    the bit-size type, or `(vector, component)`, as `("v4f32", 3)`. `guard` is None, True (a
    guard that holds), False (one that does not), `"!true"` (`@!` of a predicate that is
    false), `"!false"` (`@!` of one that is true), `"self"` (`@%p`, with `%p` true before),
    `"self-skip"` (`@%p`, with `%p` false before), `"!self"` (`@!%p`, `%p` false before) or
    `"!self-skip"` (`@!%p`, `%p` true before). `op` None is `testp.t` without a test, and
    `wider` marks `0f` with `.f64`: forms that `ptxas` takes and the spec does not have
    (`STRICTER`); without a test `%p` holds `pre` before. `example` names the registers as
    an example of the section does."""
    return {"op": op, "t": t, "a": a, "reg": reg, "guard": guard, "wider": wider,
            "example": example, "pre": pre}


# What the instruction reads.

def to_single(x):
    """A double as a single, rounded to nearest (4.5.2: "converted to the appropriate
    floating-point size"); the bits. A NaN stays a NaN."""
    if math.isnan(x):
        return 0x7FC00000
    try:
        return struct.unpack("<I", struct.pack("<f", x))[0]
    except OverflowError:
        # Beyond the largest single, also after rounding: an infinity.
        return 0x7F800000 if x > 0 else 0xFF800000


def bits(k):
    """The source as the instruction reads it: its bits."""
    t, (kind, v) = k["t"], k["a"]
    if kind == "reg":
        return v
    if kind == "f32":
        # With `.f64` only in the cases marked `wider`: the 32 bits extended with zeros.
        return v
    x = (struct.unpack("<d", struct.pack("<Q", v))[0] if kind == "f64" else
         v[1] if kind == "expr" else float(v))
    if t == "f64":
        return struct.unpack("<Q", struct.pack("<d", x))[0]
    return to_single(x)


def value(t, v):
    if t == "f32":
        return struct.unpack("<f", struct.pack("<I", v))[0]
    return struct.unpack("<d", struct.pack("<Q", v))[0]


def klass(t, v):
    """The class of the value the bits stand for."""
    x = value(t, v)
    if math.isnan(x):
        return "nan"
    if math.isinf(x):
        return "inf"
    if x == 0:
        return "zero"
    return "subnormal" if abs(x) < 2.0 ** (-126 if t == "f32" else -1022) else "normal"


def test(op, cls):
    """What the section says of a value of the class."""
    return {"finite": cls not in ("inf", "nan"), "infinite": cls == "inf",
            "number": cls != "nan", "notanumber": cls == "nan",
            "normal": cls in ("normal", "zero"), "subnormal": cls == "subnormal"}[op]


def result(k):
    return int(test(k["op"], klass(k["t"], bits(k))))


def before(k):
    """What `%p` holds before the instruction: the complement of the result; with the
    destination as its own guard, what the guard asks."""
    g = k["guard"]
    if g in ("self", "!self-skip"):
        return 1
    if g in ("self-skip", "!self"):
        return 0
    if k["op"] is None:
        return k["pre"]
    return 1 - result(k)


def executes(k):
    return k["guard"] in (None, True, "!false", "self", "!self")


def spec(k):
    """What the section gives for `%p` after the instruction (None for a form it does not
    have)."""
    if k["op"] is None or k["wider"]:
        return None
    return result(k) if executes(k) else before(k)


def text(o):
    kind, v = o
    return {"f32": lambda: f"0f{v:08X}", "f64": lambda: f"0d{v:016X}", "dec": lambda: v,
            "expr": lambda: v[0]}[kind]()


def name(k):
    t = k["t"]
    kind, v = k["a"]
    a = f"{v:#x}" if kind == "reg" else f"const {text(k['a'])}"
    s = f"testp{'.' + k['op'] if k['op'] else ''}.{t} {a}"
    if k["reg"]:
        s += f" from {k['reg'] if isinstance(k['reg'], str) else '%s.%s' % (k['reg'][0], 'xyzw'[k['reg'][1]])}"
    s += {None: "", True: " under a true guard", False: " under a false guard",
          "!true": " under a negated true guard", "!false": " under a negated false guard",
          "self": " under itself as guard, true", "self-skip": " under itself as guard, false",
          "!self": " under itself as negated guard, false",
          "!self-skip": " under itself as negated guard, true"}[k["guard"]]
    if k["example"]:
        s += " (the example of the section)"
    if k["op"] is None:
        s += f" with p {k['pre']} before"
    if k["wider"] or k["op"] is None:
        s += " (not PTX for the spec; ptxas takes it)"
    return s


# The values.

F32 = [0x00000000, 0x80000000, 0x00000001, 0x007FFFFF, 0x80000001, 0x807FFFFF, 0x00800000,
       0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000,
       0x7FC00000, 0x7FD23456, 0x7FFFFFFF, 0xFFC00000, 0xFFD23456, 0xFFFFFFFF,
       0x7F800001, 0x7FA00000, 0x7FBFFFFF, 0xFF800001, 0xFFBFFFFF]
F64 = [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x000FFFFFFFFFFFFF,
       0x8000000000000001, 0x800FFFFFFFFFFFFF, 0x0010000000000000, 0x8010000000000000,
       0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF, 0x3FF0000000000000, 0xBFF0000000000000,
       0x7FF0000000000000, 0xFFF0000000000000,
       0x7FF8000000000000, 0x7FF8123456789ABC, 0x7FFFFFFFFFFFFFFF, 0xFFF8000000000000,
       0xFFF8123456789ABC, 0xFFFFFFFFFFFFFFFF,
       0x7FF0000000000001, 0x7FF4000000000000, 0x7FF7FFFFFFFFFFFF, 0xFFF0000000000001,
       0xFFF7FFFFFFFFFFFF]
RNG = random.Random(9731)
for (vals, n, man) in ((F32, 32, 23), (F64, 64, 52)):
    top = (2 ** (n - 1 - man) - 1) << man
    sign = 1 << (n - 1)
    vals += [RNG.getrandbits(n) for _ in range(20)]
    vals += [RNG.choice([0, sign]) | RNG.randrange(1, 2 ** man) for _ in range(10)]
    vals += [RNG.choice([0, sign]) | top | RNG.randrange(1, 2 ** man) for _ in range(10)]
VALUES = {"f32": F32, "f64": F64}
# One of each kind, of either sign: zero, the smallest subnormal number, the largest normal
# number, an infinity, a quiet and a signalling NaN.
SOME = {"f32": [0x00000000, 0x80000000, 0x00000001, 0x807FFFFF, 0x00800000, 0xFF7FFFFF,
                0x7F800000, 0xFF800000, 0x7FC00000, 0xFFD23456, 0x7F800001, 0xFFBFFFFF],
        "f64": [0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x800FFFFFFFFFFFFF,
                0x0010000000000000, 0xFFEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000,
                0x7FF8000000000000, 0xFFF8123456789ABC, 0x7FF0000000000001, 0xFFF7FFFFFFFFFFFF]}
# For each kind of value, another for which a test can give another result.
OTHERS = {"f32": [0x3F800000, 0x00000001, 0x7F800000, 0x7FC00000],
          "f64": [0x3FF0000000000000, 0x0000000000000001, 0x7FF0000000000000, 0x7FF8000000000000]}


def other(t, op, v):
    """A value for the other components of a vector register: one for which the test gives
    the other result than for `v`."""
    want = test(op, klass(t, v))
    return next(o for o in OTHERS[t] if test(op, klass(t, o)) != want)


CASES = []
# Every test, every type, every value, from a register of the type.
for t in TYPES:
    for op in OPS:
        for v in VALUES[t]:
            CASES.append(case(op, t, r(v)))

# The bit-size register, and components of vector registers.
REGS = {"f32": ["b32", ("v2f32", 0), ("v2f32", 1), ("v4f32", 2), ("v4f32", 3), ("v2b32", 1)],
        "f64": ["b64", ("v2f64", 0), ("v2f64", 1), ("v2b64", 1)]}
for t in TYPES:
    for op in OPS:
        for reg in REGS[t]:
            for v in SOME[t]:
                CASES.append(case(op, t, r(v), reg=reg))

# Constants.
CONSTS = {
    "f32": [f32(v) for v in SOME["f32"]] + [f32(0x007FFFFF), f32(0x7F7FFFFF)] +
           [f64(v) for v in [
               0x0000000000000000, 0x8000000000000000, 0x3FF8000000000000,
               0x0000000000000001,   # the smallest subnormal double: +0 as a single
               0x36A0000000000000,   # 2^-149: the smallest subnormal single
               0x3690000000000000,   # 2^-150: half of it, a tie, to the even +0
               0x3690000000000001,   # just above 2^-150: 2^-149
               0x380FFFFFFFFFFFFF,   # just below 2^-126: 2^-126, normal
               0x380FFFFFC0000000,   # 2^-126 - 2^-150: a tie, to the even 2^-126
               0x380FFFFFBFFFFFFF,   # just below that: the largest subnormal single
               0x47EFFFFFDFFFFFFF,   # just below the largest single and a half unit: the largest single
               0x47EFFFFFE0000000,   # the largest single and a half unit: a tie, to the even infinity
               0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000,
               0x7FF4000000000000,   # a signalling double NaN: a NaN as a single
               0xFFF0000000000001]] +
           [dec(x) for x in ["1.5", "0.0", "-0.0", "-2.5", "1e40", "-1e40", "3.4028235e38",
                             "1e-45", "1e-50", "1.1754942e-38", "1.17549435e-38"]] +
           # Constant expressions, evaluated in double precision (4.5.2) and then rounded:
           # 1e60 is a double, and beyond the largest single.
           [expr("(1.0 + 1.0)", 2.0), expr("(1e30 * 1e30)", 1e60)],
    "f64": [f64(v) for v in SOME["f64"]] + [f64(0x000FFFFFFFFFFFFF), f64(0x7FEFFFFFFFFFFFFF)] +
           [dec(x) for x in ["1.5", "0.0", "-0.0", "1e40", "1e-300", "1.7976931348623157e308"]] +
           [expr("(1.0 + 1.0)", 2.0), expr("(1e30 * 1e30)", 1e60)],
}
for t in TYPES:
    for op in OPS:
        for o in CONSTS[t]:
            CASES.append(case(op, t, o))

# Guards, each with a value for which the test holds and one for which it does not.
GUARDED = {"f32": [0x7FC00000, 0x00000001, 0x3F800000, 0xFF800000],
           "f64": [0x7FF0000000000001, 0x800FFFFFFFFFFFFF, 0x8000000000000000, 0x7FF0000000000000]}
for t in TYPES:
    for op in OPS:
        for v in GUARDED[t]:
            for g in (True, False, "!true", "!false", "self", "self-skip", "!self", "!self-skip"):
                CASES.append(case(op, t, r(v), guard=g))

# The examples of the section: `testp.notanumber.f32 isnan, f0;` and `testp.infinite.f64 p, X;`.
for v in (0x7FC00000, 0x3F800000, 0x7F800001):
    CASES.append(case("notanumber", "f32", r(v), example=("isnan", "f0")))
for v in (0xFFF0000000000000, 0x7FF0000000000001, 0x3FF0000000000000):
    CASES.append(case("infinite", "f64", r(v), example=("p", "X")))

# STRICTER: `0f` with `.f64`. The reference is the reading as its 32 bits extended with
# zeros, a subnormal double or zero; the results agree with it, and with any other subnormal
# double in place of the nonzero ones.
WIDER = [0x7F800000, 0x3F800000, 0x7FC00000, 0x00000000, 0x80000000]
for op in OPS:
    for v in WIDER:
        CASES.append(case(op, "f64", f32(v), wider=True))

# STRICTER: `testp.t` without a test, with `%p` false and true before. Recorded.
for t in TYPES:
    for v in SOME[t]:
        for pre in (0, 1):
            CASES.append(case(None, t, r(v), pre=pre))


def wider_spec(k):
    """What the device gives for `0f` with `.f64`, as recorded: the results agree with the
    test of the 32 bits extended with zeros (a subnormal double, or zero). Any other subnormal
    double gives the same six results, so they do not establish which encoding the device
    reads."""
    return int(test(k["op"], klass("f64", k["a"][1])))


def no_test(k):
    """What `testp.t p, a` without a test gave on an RTX 5090 (CUDA 13.2, 2026-12-09), for each
    of the 24 values and both values of `%p` before (48 cases): `%p` keeps the value it had,
    false or true, whatever the operand. Not a form of the section, and not defined by the
    model."""
    return k["pre"]


def deviates(k):
    """A case of D22: a guard that does not hold. `ptxas` drops the guard of `testp`
    (`docs/deviations.md`, D22), and the device writes the result of the test, where the
    section says that `%p` keeps its value. Such a case is `ok` as long as the device gives
    the result of the test, and fails when a later toolkit changes it. The model does not
    define a guarded `testp`."""
    return k["op"] is not None and not k["wider"] and not executes(k)


def tells_apart():
    """For each test, the cases run with it have results that each other test would not
    give: for each pair of tests, some value of the cases on which the two differ."""
    ok = True
    for t in TYPES:
        vals = {bits(k) for k in CASES if k["t"] == t and k["op"] and not k["wider"]}
        for a in OPS:
            for b in OPS:
                if a != b and all(test(a, klass(t, v)) == test(b, klass(t, v)) for v in vals):
                    print(f"FAIL  the cases of .{t} do not tell .{a} from .{b}")
                    ok = False
    return ok


def kernel(cases):
    """The module for the cases, the values its registers are loaded with (8 bytes each),
    and where the results begin. A result has 16 bytes: `%p` after the case, and the control
    `%c`. The guards are predicates set at run time from words of memory (`%gt`, `%gf`, and
    `%p` itself), so the assembler does not know their values. The control is a
    `setp.eq.u32 %c, %one, %one` under the same guard, just before the `testp`, with `%c`
    false before: it must be true exactly where the guard holds."""
    lines = [".version 9.2", ".target sm_120", ".address_size 64",
             ".visible .entry k(.param .u64 pbuf) {",
             " .reg .u64 %buf; .reg .u32 %one, %w; .reg .pred %p, %gt, %gf, %c, isnan, p;",
             " .reg .f32 %a_f32, f0, %o_f32; .reg .f64 %a_f64, X, %o_f64; .reg .b32 %a_b32;",
             " .reg .b64 %a_b64; .reg .v2 .f32 %v2f32; .reg .v4 .f32 %v4f32; .reg .v2 .b32 %v2b32;",
             " .reg .v2 .f64 %v2f64; .reg .v2 .b64 %v2b64;"]
    mem = [1]
    lines += [" ld.param.u64 %buf, [pbuf];", " ld.global.u32 %one, [%buf];",
              " setp.eq.u32 %gt, %one, 1;", " setp.eq.u32 %gf, %one, 0;"]
    body = []

    def load_pred(reg, v):
        body.append(f" ld.global.u32 %w, [%buf+{8 * len(mem)}]; setp.ne.u32 {reg}, %w, 0;")
        mem.append(v)

    def load(reg, n, v):
        body.append(f" ld.global.b{n} {reg}, [%buf+{8 * len(mem)}];")
        mem.append(v)

    for i, k in enumerate(cases):
        t, n = k["t"], width(k["t"])
        dst = k["example"][0] if k["example"] else "%p"
        load_pred(dst, before(k))
        kind, v = k["a"]
        reg = k["reg"]
        if kind != "reg":
            src = text(k["a"])
        elif k["example"]:
            src = k["example"][1]
            load(src, n, v)
        elif reg is None:
            src = f"%a_{t}"
            load(src, n, v)
        elif isinstance(reg, str):
            src = f"%a_{reg}"
            load(src, n, v)
        else:
            vec, comp = reg
            count = 4 if vec.startswith("v4") else 2
            load(f"%o_{t}", n, other(t, k["op"] or "finite", v))
            for c in range(count):
                body.append(f" mov.b{n} {'%'}{vec}.{'xyzw'[c]}, %o_{t};")
            load(f"%a_{t}", n, v)
            body.append(f" mov.b{n} %{vec}.{'xyzw'[comp]}, %a_{t};")
            src = f"%{vec}.{'xyzw'[comp]}"
        guard = {None: "", True: "@%gt ", False: "@%gf ", "!true": "@!%gt ", "!false": "@!%gf ",
                 "self": f"@{dst} ", "self-skip": f"@{dst} ", "!self": f"@!{dst} ",
                 "!self-skip": f"@!{dst} "}[k["guard"]]
        mods = (f"{k['op']}." if k["op"] else "") + t
        # The control: `%c` false before, and under the same guard, just before the
        # `testp` (where the guard is the destination, its value before), an instruction
        # that sets it true.
        load_pred("%c", 0)
        body.append(f" {guard}setp.eq.u32 %c, %one, %one;")
        body.append(f" {guard}testp.{mods} {dst}, {src};")
        body.append(f" selp.u32 %w, 1, 0, {dst}; st.global.u32 [%buf+OUT+{16 * i}], %w;")
        body.append(f" selp.u32 %w, 1, 0, %c; st.global.u32 [%buf+OUT+{16 * i + 8}], %w;")
    out = 8 * len(mem)
    lines += [l.replace("OUT+", f"{out}+") for l in body] + [" ret;", "}"]
    lines = [re.sub(r"\[%buf\+(\d+)\+(\d+)\]", lambda m: f"[%buf+{int(m.group(1)) + int(m.group(2))}]", l)
             for l in lines]
    return "\n".join(lines) + "\n", mem, out


def run(cases, runner, opt="-O0"):
    """What the device gives for each case: `%p` and the control `%c`, each 0 or 1."""
    src, image = os.path.join(TMP, "testp.ptx"), os.path.join(TMP, "testp.o")
    code, mem, out = kernel(cases)
    open(src, "w").write(code)
    subprocess.run([f"{CUDA}/bin/ptxas", opt, "-arch=sm_120", "-o", image, src], check=True)
    size = out + 16 * len(cases)
    hexin = b"".join(struct.pack("<Q", v & (2**64 - 1)) for v in mem).hex()
    res = subprocess.run([runner, image, "k", hexin, str(size), "p:0"],
                         capture_output=True, text=True, check=True).stdout
    data = bytes(int(x, 16) for x in res.split())
    return [tuple(x & 0xFFFFFFFF for x in struct.unpack_from("<QQ", data, out + 16 * i))
            for i in range(len(cases))]


def observe(opt="-O0"):
    """Every case with what the device gives for `%p` and for the control `%c`."""
    runner = os.path.join(TMP, "kernelrun")
    subprocess.run(["gcc", "-O1", "-o", runner, os.path.join(HERE, "kernelrun.c"),
                    f"-I{CUDA}/include", "-lcuda"], check=True)
    got = []
    for i in range(0, len(CASES), 1000):
        got += run(CASES[i:i + 1000], runner, opt)
    return list(zip(CASES, got))


def exhaustive():
    """Build and run `testp-exhaustive.c`; its lines, and whether it found no difference."""
    exe = os.path.join(TMP, "testp-exhaustive")
    subprocess.run(["gcc", "-O2", "-fopenmp", "-o", exe, os.path.join(HERE, "testp-exhaustive.c"),
                    f"-I{CUDA}/include", "-lcuda", "-lm"], check=True)
    res = subprocess.run([exe], capture_output=True, text=True)
    return res.stdout.splitlines(), res.returncode == 0


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    fail = 0 if tells_apart() else 1
    seen_names = set()
    held, differ, coincide, controls = 0, 0, 0, 0
    for k, (got, ctl) in observe(opt):
        n = name(k)
        # The control under the same guard: set where the guard holds, kept where it does not.
        if k["guard"] is not None:
            controls += 1
        if "--record" not in sys.argv and ctl != int(executes(k)):
            print(f"FAIL  {n}: the control under the same guard gives {ctl}, and the guard "
                  f"{'holds' if executes(k) else 'does not hold'}")
            fail = 1
        if k["guard"] is not None and k["op"] is not None:
            if executes(k):
                held += got == spec(k)
            elif got == spec(k):
                coincide += 1
            else:
                differ += 1
        if n in seen_names:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen_names.add(n)
        want = spec(k)
        if "--record" in sys.argv:
            print(f"    {n!r}: {got};   the section gives {want};   control {ctl}")
        elif k["op"] is None:
            if got == no_test(k):
                print(f"ok    {n}   (the device gives {got}: p keeps its value; recorded)")
            else:
                print(f"FAIL  {n}: the device gives {got}; recorded was {no_test(k)}, p keeping its value")
                fail = 1
        elif deviates(k):
            if got == result(k):
                shows = "" if got == want else ", not what the section gives"
                print(f"ok    {n}   (the device gives {got}, the result of the test{shows}: D22)")
            else:
                print(f"FAIL  {n}: the device gives {got}; recorded was the result of the test, "
                      f"{result(k)} (D22); the section gives {want}")
                fail = 1
        elif k["wider"]:
            w = wider_spec(k)
            if got == w:
                print(f"ok    {n}   (the device gives {got}, as for the 32 bits extended with zeros)")
            else:
                print(f"FAIL  {n}: the device gives {got}; the 32 bits extended with zeros give {w}")
                fail = 1
        elif got == want:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {got}; the section gives {want}")
            fail = 1
    if "--record" not in sys.argv:
        guarded = sum(1 for k in CASES if k["guard"] is not None and k["op"] is not None)
        line = (f"guarded cases: {guarded}; the guard holds in {held}, each as the section says; "
                f"it does not hold in {differ + coincide}: {differ} differ from the value p had, "
                f"{coincide} coincide with it (D22); the control under the same guard as the "
                f"guard says in all {controls}")
        good = held + differ + coincide == guarded and not fail
        print(("ok    " if good else "FAIL  ") + line)
    if "--no-exhaustive" not in sys.argv and "--record" not in sys.argv and opt == "-O0":
        lines, ok = exhaustive()
        for l in lines:
            print(("ok    every operand: " if ok else "FAIL  every operand: ") + l)
        if not ok:
            fail = 1
    return fail


if __name__ == "__main__":
    sys.exit(main())
