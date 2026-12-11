#!/usr/bin/env python3
"""gating.py check | markers | count : the tables of scripts/probes/gating.py in a merge.

Every unit with a feature adds cases to `CASES` and rows to `EXPECTED` of the gating probe,
and the header of the probe states the number of cases, so two units always conflict there.

* `check`, during a merge (before the commit): every case and every recorded row of the
  merged file is one side's, none of either side is missing, no name is there twice.
* `markers`: where the only conflict left is the number of cases in the header, take ours.
* `count`: set that number to what the merged tables give (cases x versions x targets),
  also where the header of `Tests/Instructions/Gating.lean` quotes it.
"""
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

P = "scripts/probes/gating.py"
QUOTE = "Tests/Instructions/Gating.lean"
COUNT = (r"<<<<<<< ours\n(.*\d+ cases, .*\n)\|\|\|\|\|\|\| base\n.*\d+ cases, .*\n=======\n"
         r".*\d+ cases, .*\n>>>>>>> theirs\n")


def load(text, name):
    p = os.path.join(tempfile.mkdtemp(), name + ".py")
    open(p, "w").write(text)
    s = importlib.util.spec_from_file_location(name, p)
    g = importlib.util.module_from_spec(s)
    s.loader.exec_module(g)
    return g


def show(ref):
    return subprocess.run(["git", "show", f"{ref}:{P}"], capture_output=True, check=True).stdout.decode()


def check():
    m = load(re.sub(COUNT, r"\1", open(P).read()), "m")
    o, th = load(show("HEAD"), "o"), load(show("MERGE_HEAD"), "t")
    bad = 0
    for k, v in m.EXPECTED.items():
        if not ((k in o.EXPECTED and o.EXPECTED[k] == v) or (k in th.EXPECTED and th.EXPECTED[k] == v)):
            print("EXPECTED row is neither side's:", k)
            bad = 1
    for side, g in (("ours", o), ("theirs", th)):
        for k in g.EXPECTED:
            if k not in m.EXPECTED:
                print(f"EXPECTED row of {side} is missing:", k)
                bad = 1
        for c in g.CASES:
            if c not in m.CASES:
                print(f"case of {side} is missing:", c[0])
                bad = 1
    for c in m.CASES:
        if c not in o.CASES and c not in th.CASES:
            print("case is neither side's:", c[0])
            bad = 1
    if len(set(c[0] for c in m.CASES)) != len(m.CASES):
        print("a case name twice")
        bad = 1
    for name in ("KNOWN", "VERSIONS", "TARGETS", "DECL"):
        if getattr(m, name) != getattr(o, name) and getattr(m, name) != getattr(th, name):
            print(name, "is neither side's")
            bad = 1
    print("gating tables:", "DIFFER" if bad else
          f"every one of {len(m.CASES)} cases and {len(m.EXPECTED)} rows is one side's, none missing")
    return bad


def markers():
    t = open(P).read()
    u = re.sub(COUNT, r"\1", t)
    if u != t:
        open(P, "w").write(u)
    return 0


def count():
    t = open(P).read()
    g = load(t, "g")
    n = len(g.CASES) * len(g.VERSIONS) * len(g.TARGETS)
    u = re.sub(r"\d+ cases, and compares", f"{n} cases, and compares", t, count=1)
    if u != t:
        open(P, "w").write(u)
    # The header of the tests quotes the same number.
    if os.path.exists(QUOTE):
        q = open(QUOTE).read()
        v = re.sub(r"(targets, )\d+( cases, all in agreement)", rf"\g<1>{n}\g<2>", q, count=1)
        if v != q:
            open(QUOTE, "w").write(v)
            print("the number quoted in", QUOTE, "is set to", n)
    print("gating cases", n, "rows", len(g.EXPECTED), "cases", len(g.CASES))
    return 0


if __name__ == "__main__":
    sys.exit({"check": check, "markers": markers, "count": count}[sys.argv[1]]())
