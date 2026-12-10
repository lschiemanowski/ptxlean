#!/usr/bin/env python3
"""Half-precision `tanh` on the device (PTX ISA 9.7.4.9).

```
tanh.approx.f16    d, a;
tanh.approx.f16x2  d, a;
tanh.approx.bf16   d, a;
tanh.approx.bf16x2 d, a;
```

"Take hyperbolic tangent value of a", element by element for the packed types ("`fA[0] =
a[0:15]; fA[1] = a[16:31]`", `d[i] = tanh(fA[i])`). This runs each of the four forms of the
section on the local GPU, the module assembled by `ptxas -O0`, which is the toolchain the
model is of, and compares every result with what the section says.

**The reference** is computed here, from the text of the spec and not from the model, on the
bits of an element (`allowed`): the table of the section for the special operands (`-Inf`
gives `-1.0`, `-0.0` gives `-0.0`, `+0.0` gives `+0.0`, `+Inf` gives `1.0`, a NaN gives a NaN),
and for a number `x` a number or a zero `r` of the format with `|r - tanh x| <= E`, where `E`
is "the maximum absolute error": `2^-10.987` for `.f16`, `2^-8` for `.bf16`, both computed by
`mpmath` at 200 bits, as is `tanh x`. With an absolute bound nothing is near the limits of
that precision; a distance within `2^-150` of `E`, where the comparison could not be trusted,
fails the probe (none was). From `|x| = 32` on, where 200 bits do not tell `tanh x` from `±1`,
the error is taken over the interval `(1 - 2^-91, 1)` that holds `|tanh x|`, and an error
that this does not decide fails the probe. The largest absolute error of the device in each format is
printed with its operand. For the packed types each element is compared by itself.

**The excess of the model.** The model allows a little more than the text: it replaces
`2^-10.987` by `541730471 * 2^-40`, `2^-43.596` above it, and measures from an enclosure of
`tanh x` and not from `tanh x` itself, which is at most `2^-82` wide and at most `2^-66 · |x|`
on every operand of either format (`scripts/probes/tanh-half-width.lean`). So it may allow a
number `r` whose distance from `tanh x` is above `E` by no more than those two excesses, which
the text does not. `margins` checks, on every number `x` of each format, that no number of the
format is at such a distance from `tanh x`: so on these formats the model and the text allow
the same results (given that the enclosure holds `tanh x`, the proof owed to the library over
the reals).

**The sweeps** (`SWEEPS`), run by a loop in one thread, the operand computed from the loop
counter so that the assembler does not know it (the kernels of `scripts/probes/abs-half.py`,
with `tanh.approx` in place of `abs`; every kernel run is checked to have the one and not
the other):

* `tanh.approx.f16` and `tanh.approx.bf16`: every one of the 65,536 operands;
* `tanh.approx.f16x2` and `tanh.approx.bf16x2`: every one of the 65,536 values in element 0
  with element 1 fixed at a negative subnormal number (`0x8001`), every one in element 1 with
  element 0 fixed at a negative signalling NaN with a payload (`0xfc05`, `0xff85`), and the
  grid of 21 kinds of element of each format against the same 21 (`abs-half.py`, `kinds`),
  441 pairs, from memory, and every one of the 65,536 values in both elements at once
  (`v | v << 16`). In every result of these sweeps each element must be what the scalar form
  gave for that element's value in its sweep of every operand, or the probe fails: that is
  what the header says of the independence of the elements, on these operands (not on every
  pair of two different values).

**The cases** (`CASES`), one instruction each, for each form: those of `abs-half.py` for the
four forms without `.ftz`: registers of each type the section lists as the source and as the
destination (`.f16` and `.b16` for `.f16`; `.f16x2` and `.b32` for `.f16x2`; `.b16` for
`.bf16`; `.b32` for `.bf16x2`, the same lists as in the section of `abs`); components `.x`,
`.y` of a `.v2` and `.z`, `.w` of a `.v4` register of each of those types as the source,
without a guard, under one that holds and under one that does not; the same components as
the destination, without a guard and under both guards (`docs/deviations.md`, D1); a guard
that holds and one that does not on a register destination; the destination the same
register as the source, without a guard and under both guards. Each with three operands: a
negative number (`-2`), a negative subnormal number and a negative signalling NaN (for the
packed types two pairs of them).

**Where the device does not do what the section says**, `DEVIATES` says what it gives for an
element `±0x3f3f` of `.bf16` (D34: outside the bound), and `abs-half.py`'s `deviates` what was
observed for D1, the one deviation of the cases; the model does not define those. Such a case is `ok` as long as the device gives what was recorded, and fails when a
later toolkit changes it.

  tanh-half.py              compare with the spec and the recorded deviations; exit status 1 on a difference
  tanh-half.py -O3          the same with the optimizer of the assembler on, which is not the model's
  tanh-half.py --dump FILE  also write every operand of the sweeps and of the cases that are
                            executed and defined with the device's result, a line `t a d` each,
                            for `scripts/probes/tanh-half-model.lean`
"""
import bisect, importlib.util, os, re, sys
from fractions import Fraction

from mpmath import mp, mpf, tanh as mp_tanh

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("abs_half_probe", os.path.join(HERE, "abs-half.py"))
absh = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(absh)
ah = absh.ah

mp.prec = 200
F16, BF16, decode, is_nan = ah.F16, ah.BF16, ah.decode, ah.is_nan
elem, packed, width = absh.elem, absh.packed, absh.width

FORMS = ["f16", "f16x2", "bf16", "bf16x2"]
BOUND = {"f16": mpf(2) ** (mpf(-10987) / 1000), "bf16": mpf(2) ** -8}
NEAR = mpf(2) ** -150
# What the model's bound is above the section's: 541730471 * 2^-40 - 2^-10.987 for .f16 (below
# 2^-43.59), nothing for .bf16.
ROUNDED = {"f16": mpf(541730471) * mpf(2) ** -40 - BOUND["f16"], "bf16": mpf(0)}
# Where the device is outside the bound of the section (`docs/deviations.md`, D34): the
# element and what the device gives for it.
DEVIATES = {"bf16": {0x3f3f: 0x3f21, 0xbf3f: 0xbf21}, "f16": {}}

# --- The kernels of abs-half.py, with tanh.approx ----------------------------------------------

_launch = absh.launch


def _tanh_launch(code, mem, size, opt, name):
    """Run a kernel of `abs-half.py` with its `abs.t` replaced by `tanh.approx.t`."""
    n = len(re.findall(r" abs\.", code))
    code = re.sub(r" abs\.", " tanh.approx.", code)
    assert n >= 1 and "abs." not in code and code.count("tanh.approx.") == n
    return _launch(code, mem, size, opt, "tanh-" + name)


absh.launch = _tanh_launch


def name(k):
    return "tanh.approx." + absh.name(k)[len("abs."):]


# --- The reference ----------------------------------------------------------------------------

_tanh = {}


def tanh_of(f, x):
    """`tanh` of the number the bits `x` of format `f` stand for, at 200 bits."""
    key = (f.name, x)
    if key not in _tanh:
        v = decode(f, x)[1]
        _tanh[key] = mp_tanh(mpf(v.numerator) / v.denominator)
    return _tanh[key]


def value(f, y):
    """The value of a result that is a number or a zero, else None."""
    w = decode(f, y)
    return Fraction(0) if w[0] == "zero" else w[1] if w[0] == "num" else None


def allowed(f, x, y):
    """(whether the section allows the bits `y` for the bits `x` of one element, the absolute
    error of `y` where `x` is a number, else None)."""
    v = decode(f, x)
    if v[0] == "nan":
        return is_nan(f, y), None
    if v[0] == "inf":
        return y == ah.num(f, Fraction(-1 if v[1] else 1)), None
    if v[0] == "zero":
        return y == (f.sign if v[1] else 0), None
    r = value(f, y)
    if r is None:
        return False, None
    rm = mpf(r.numerator) / r.denominator
    if abs(v[1]) >= 32:
        # `tanh x` is within `2^-91` of `±1` and not on it (`1 - tanh 32 = 2 / (e^64 + 1)`),
        # which 200 bits do not resolve far out: the error is taken over that interval.
        s = 1 if v[1] > 0 else -1
        e1, e2 = abs(rm - s), abs(rm - s * (1 - mpf(2) ** -91))
        lo_e, hi_e = (min(e1, e2), max(e1, e2)) if abs(rm) <= 1 - mpf(2) ** -91 or abs(rm) >= 1 \
            else (mpf(0), max(e1, e2))
        if hi_e <= BOUND[f.name]:
            return True, hi_e
        if lo_e > BOUND[f.name]:
            return False, lo_e
        raise SystemExit(f"FAIL  {f.name} {x:#06x} -> {y:#06x}: the error is too near the bound to decide")
    err = abs(rm - tanh_of(f, x))
    if abs(err - BOUND[f.name]) < NEAR:
        raise SystemExit(f"FAIL  {f.name} {x:#06x} -> {y:#06x}: the error is too near the bound to decide")
    return err <= BOUND[f.name], err


def elements(t, a):
    return [(a >> (16 * i)) & 0xffff for i in range(2)] if packed(t) else [a]


def deviation(t, a):
    """An element of `a` is one of D34, which the model does not define."""
    return any(x in DEVIATES[elem(t).name] for x in elements(t, a))


def check(t, a, d):
    """(whether every element of `d` is allowed for that of `a`, the errors of the elements).
    An element of D34 is ok if the device gives what was recorded for it, and its error is
    not counted."""
    f = elem(t)
    dev = DEVIATES[f.name]
    res = [((y == dev[x]), None) if x in dev else allowed(f, x, y)
           for x, y in zip(elements(t, a), elements(t, d))]
    return all(ok for ok, _ in res), [(x, y, e) for (x, y), (_, e) in
                                      zip(zip(elements(t, a), elements(t, d)), res)]


# --- The sweeps -------------------------------------------------------------------------------

FIX1, FIX0 = absh.FIX1, absh.FIX0
SWEEPS = []
for t in FORMS:
    if not packed(t):
        SWEEPS.append((t, False, "every operand", (0, 1, 65536)))
    else:
        f = elem(t)
        SWEEPS.append((t, False, f"every element 0 beside {FIX1:#06x}", (FIX1 << 16, 1, 65536)))
        SWEEPS.append((t, False, f"every element 1 beside {FIX0[f.name]:#06x}",
                       (FIX0[f.name], 1 << 16, 65536)))
        SWEEPS.append((t, False, "every value in both elements", (0, 0x10001, 65536)))
        k = absh.kinds(f)
        SWEEPS.append((t, False, f"the grid of {len(k)} by {len(k)} kinds",
                       [(y << 16) | x for y in k for x in k]))

# --- The cases --------------------------------------------------------------------------------

CASES = [k for k in absh.CASES if not k["ftz"]]


def defined(k):
    """The model defines the case and the instruction is executed."""
    comp = k["dst"] in ("x", "y", "z", "w")
    return k["guard"] is not False and not (comp and k["guard"] is not None)


# --- The excess of the model ------------------------------------------------------------------

def margins(f):
    """The smallest distance, over every number `x` of the format, between `tanh x ± E` and a
    number of the format beyond it, less the excess of the model at `x`: `ROUNDED` and the
    width of the enclosure, below `2^-66 · |x|` and `2^-82` on every number of either format
    (`scripts/probes/tanh-half-width.lean`); and where. Positive: the model allows no more
    than the text."""
    vals = sorted({value(f, y) for y in range(65536) if value(f, y) is not None})
    vm = [mpf(v.numerator) / v.denominator for v in vals]
    best = (mpf(1), None)
    for x in range(65536):
        if decode(f, x)[0] != "num":
            continue
        t = tanh_of(f, x)
        v = decode(f, x)[1]
        excess = ROUNDED[f.name] + min(mpf(2) ** -82, mpf(2) ** -66 * abs(mpf(v.numerator) / v.denominator))
        hi, lo = t + BOUND[f.name], t - BOUND[f.name]
        i = bisect.bisect_right(vm, hi)
        if i < len(vm) and vm[i] - hi - excess < best[0]:
            best = (vm[i] - hi - excess, x)
        j = bisect.bisect_left(vm, lo) - 1
        if j >= 0 and lo - vm[j] - excess < best[0]:
            best = (lo - vm[j] - excess, x)
    return best


def log2s(e):
    return f"2^{float(mp.log(e, 2)):.3f}"


def main():
    opt = next((a for a in sys.argv[1:] if a.startswith("-O")), "-O0")
    dump = sys.argv[sys.argv.index("--dump") + 1] if "--dump" in sys.argv else None
    rows = []
    fail = 0
    worst = {}
    nans = {}
    special = {}
    scalar = {}

    def note(t, a, d, errs):
        f = elem(t)
        for x, y, e in errs:
            if e is not None and e > worst.get(f.name, (mpf(-1),))[0]:
                worst[f.name] = (e, x, y)
            v = decode(f, x)
            if v[0] == "nan":
                kind = absh.nan_kind(f, x)
                s = nans.setdefault((f.name, kind), {})
                s[y] = s.get(y, 0) + 1
            elif v[0] == "num":
                r = value(f, y)
                big = r is not None and abs(r) > 1
                other = r is not None and r != 0 and (r < 0) != (v[1] < 0)
                zero = r == 0
                sub = abs(v[1]) < f.minnorm
                for key, hit in (("above 1 in magnitude", big), ("of the other sign", other),
                                 ("a zero", zero), ("of a subnormal operand", sub),
                                 ("of a subnormal operand, the operand itself", sub and y == x)):
                    special.setdefault((f.name, key), 0)
                    special[(f.name, key)] += hit

    for sw in SWEEPS:
        t, _, what, ops = sw
        res = absh.run_sweep(sw, opt)
        bad = 0
        devs = 0
        for a, d in res:
            ok, errs = check(t, a, d)
            note(t, a, d, errs)
            if deviation(t, a):
                devs += 1
                if ok:
                    print(f"ok    tanh.approx.{t} {a:#x}   (the device gives {d:#x}, outside the bound: D34)")
            else:
                rows.append((t, a, d))
            if not ok:
                if bad < 10:
                    print(f"FAIL  tanh.approx.{t} {a:#x}: the device gives {d:#x}, not within the bound")
                bad += 1
        if not packed(t):
            scalar[t] = dict(res)
        n = len(res)
        if bad:
            print(f"FAIL  tanh.approx.{t}, {what}: {bad} of {n} not as the section says")
            fail = 1
        else:
            print(f"ok    tanh.approx.{t}, {what}: {n - devs} operands as the section says"
                  + (f", {devs} as recorded for D34" if devs else ""))
        if packed(t):
            # Each element of each result is what the scalar form gave for that element's
            # value in its sweep of every operand: an observation of the device, which the
            # section does not ask for (it bounds each element), but which the header and
            # the work list state, so a difference fails the probe.
            s = "f16" if t == "f16x2" else "bf16"
            differ = [(a, d) for a, d in res
                      if any(scalar[s][(a >> (16 * i)) & 0xffff] != (d >> (16 * i)) & 0xffff
                             for i in range(2))]
            if differ:
                a, d = differ[0]
                print(f"FAIL  tanh.approx.{t}, {what}: in {len(differ)} of {n} results an element "
                      f"is not what tanh.approx.{s} gives for its value, the first {a:#010x} -> {d:#010x}")
                fail = 1
            else:
                print(f"ok    tanh.approx.{t}, {what}: in each of the {n} results both elements are "
                      f"what tanh.approx.{s} gives for their values")
    seen = set()
    for k, (d, others) in absh.observe(CASES, opt):
        n = name(k)
        if n in seen:
            print(f"FAIL  {n}: the case is there twice")
            fail = 1
        seen.add(n)
        kept = absh.kept_others(k, others)
        if k["guard"] is False:
            want_ok = d == absh.before(k) and kept
        else:
            want_ok, errs = check(k["t"], k["a"], d)
            want_ok = want_ok and kept
            note(k["t"], k["a"], d, errs)
        if defined(k) and not deviation(k["t"], k["a"]):
            rows.append((k["t"], k["a"], d))
        dev = absh.deviates(k)
        if dev:
            if d == dev[0] and kept:
                print(f"ok    {n}   (the device gives {d:#x}, the section {absh.before(k):#x}: {dev[1]})")
            else:
                print(f"FAIL  {n}: the device gives {d:#x}, recorded was {dev[0]:#x}")
                fail = 1
        elif want_ok:
            print(f"ok    {n}")
        else:
            print(f"FAIL  {n}: the device gives {d:#x}" +
                  ("" if kept else f"; the other components are {[hex(o) for o in others]}"))
            fail = 1
    print(f"ok    {len(seen)} cases")
    for fname, (e, x, y) in sorted(worst.items()):
        print(f"ok    {fname}: the largest absolute error is {log2s(e)} ({float(e):.7g}), at "
              f"{x:#06x} -> {y:#06x}; the bound is {log2s(BOUND[fname])}, "
              f"{float(BOUND[fname] - e):.3g} above it")
    for (fname, key), c in sorted(special.items()):
        print(f"ok    {fname}: {c} results of a number are {key}")
    for (fname, kind), s in sorted(nans.items()):
        outs = ", ".join(f"{b:#06x} {c} times" for b, c in sorted(s.items(), key=lambda z: -z[1])[:4])
        print(f"ok    {fname}: {sum(s.values())} elements that are a NaN, {kind}, give {outs}"
              f"{' ...' if len(s) > 4 else ''}")
    for f in (F16, BF16):
        m, x = margins(f)
        line = (f"{f.name}: over every number x, the nearest number of the format beyond tanh x ± E "
                f"is beyond the excess of the model by at least {log2s(m) if m > 0 else m}, at {x:#06x}")
        if m <= 0:
            print(f"FAIL  {line}: within the excess of the model")
            fail = 1
        else:
            print(f"ok    {line}: the model and the text allow the same results")
    if dump:
        with open(dump, "w") as out:
            for t, a, d in rows:
                out.write(f"{t} {a} {d}\n")
        print(f"ok    {len(rows)} results written to {dump}")
    return fail


if __name__ == "__main__":
    sys.exit(main())
