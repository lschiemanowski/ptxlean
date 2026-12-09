#!/usr/bin/env python3
"""Which modifiers each pair of types of `cvt` takes (9.7.10.24, the first two lines): `ptxas`
and the model, on every pair.

For each of the 144 pairs of the twelve types (`.u8` ... `.s64`, `.bf16`, `.f16`, `.f32`,
`.f64`, destination first) and each of 40 combinations of modifiers (no rounding modifier,
each of `.rni`, `.rzi`, `.rmi`, `.rpi`, each of `.rn`, `.rz`, `.rm`, `.rp`, and `.rna`, each
without `.ftz` and `.sat`, with either and with both), 5,760 instructions in all, this asks
`ptxas` (CUDA 13.2, `sm_120`, PTX 9.2) whether it takes the instruction with registers of the
types (`.b16` for `.bf16`), and the model's decoder (`.lake/build/bin/sweepmodel`) what it
says, and compares. No GPU.

The verdicts are compared apart: an instruction `ptxas` takes must be defined by the model
(`ok`; none of these is refused by name), one it rejects invalid. They agree on every
instruction but those where the model is stricter than `ptxas` on purpose (`STRICTER`, `units/9.7.10.24.marks`), which are listed in `STRICTER` here and must be
exactly the instructions where they differ:

* `cvt.bf16.f16` and `cvt.f16.bf16` without a rounding modifier: precision is lost either
  way, and the Floating Point Notes require one;
* `.rn`, `.rz`, `.rm`, `.rp` in `cvt.f32.bf16` and `cvt.f64.bf16` (with `.ftz` for `.f32`):
  nothing is lost, and the Notes make rounding illegal there.

Also: for every pair with a floating-point type, the model takes an instruction exactly when
`valid` of `scripts/probes/cvt-float.py` says it is one of the forms that probe runs on the
device, so that the forms of the device probe are the forms of the decoder.

  cvt-classes.py     compare; exit status 1 on a difference
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import sweep

_spec = importlib.util.spec_from_file_location("cvt_float_probe", os.path.join(HERE, "cvt-float.py"))
cf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cf)

ROUNDINGS = [None, "rni", "rzi", "rmi", "rpi", "rn", "rz", "rm", "rp", "rna"]
EXTRAS = [(False, False), (True, False), (False, True), (True, True)]


def reg(t):
    """The operand of `sweepmodel` for a register of the type: `r:T`."""
    return "r:b16" if t == "bf16" else f"r:{t}"


def strict(d, a, rnd, ftz, sat):
    """The model is stricter than `ptxas` here on purpose."""
    if not sat and not ftz and rnd is None and (d, a) in [("bf16", "f16"), ("f16", "bf16")]:
        return True
    if rnd in cf.FRND and not sat and a == "bf16" and d in ("f32", "f64") and (not ftz or d == "f32"):
        return True
    return False


def main():
    rows = []
    for d in cf.TYPES:
        for a in cf.TYPES:
            for rnd in ROUNDINGS:
                for ftz, sat in EXTRAS:
                    mods = [m for m in [rnd, "ftz" if ftz else None, "sat" if sat else None] if m] + [d, a]
                    rows.append(((d, a, rnd, ftz, sat), sweep.candidate("cvt", mods, [reg(d), reg(a)])))
    model = sweep.run_model([c for _, c in rows], "9.2", "120")
    ptxas = sweep.run_ptxas([m[2] for m in model], "9.2", "120")
    fail = 0
    by_pair = {}
    for (key, _), m, p in zip(rows, model, ptxas):
        # The three verdicts apart: every instruction here is of the first two lines, with
        # registers of its types, so what is PTX must be defined (`ok`), not refused by name.
        takes = m[0] == "ok"
        ptx = p is None
        if m[0] not in ("ok", "invalid"):
            st_bad = f"{m[2]}: the model says {m[0]} ({m[1]}), where only defined or invalid is expected"
        else:
            st_bad = None
        d, a, rnd, ftz, sat = key
        st = by_pair.setdefault((d, a), {"agree": 0, "strict": 0, "taken": 0, "bad": []})
        if st_bad:
            st["bad"].append(st_bad)
        if ptx == takes:
            st["agree"] += 1
            st["taken"] += takes
        elif ptx and not takes and strict(*key):
            st["strict"] += 1
        else:
            st["bad"].append(f"{m[2]}: ptxas {'takes' if ptx else 'rejects'} it, the model says {m[0]}")
        if not (cf.is_int(d) and cf.is_int(a)) and takes != cf.valid(*key):
            st["bad"].append(f"{m[2]}: the model says {m[0]}, the device probe's `valid` says {cf.valid(*key)}")
    total = {"agree": 0, "strict": 0}
    for (d, a), st in by_pair.items():
        total["agree"] += st["agree"]
        total["strict"] += st["strict"]
        if st["bad"]:
            fail = 1
            for b in st["bad"]:
                print(f"FAIL  cvt.{d}.{a}: {b}")
        else:
            extra = f", and the model is stricter on {st['strict']} (STRICTER)" if st["strict"] else ""
            print(f"ok    cvt.{d}.{a}: ptxas and the model agree on {st['agree']} of {len(ROUNDINGS) * len(EXTRAS)}"
                  f" combinations of modifiers: {st['taken']} taken by ptxas and defined by the model, the"
                  f" others invalid for both{extra}")
    print(f"{'ok' if not fail else 'FAIL'}    {len(rows)} instructions: {total['agree']} agree, "
          f"{total['strict']} STRICTER")
    return fail


if __name__ == "__main__":
    sys.exit(main())
