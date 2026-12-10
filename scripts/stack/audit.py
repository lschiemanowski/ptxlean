#!/usr/bin/env python3
"""audit.py COMMIT... : for each merge commit, compare line by line what the merge
adds to and takes from its first parent with what the second parent adds to and takes from
the merge base. Prints, per file, the lines on which the two differ."""
import collections, subprocess, sys

def git(*a):
    return subprocess.run(["git", *a], capture_output=True).stdout.decode(errors="replace")

def lines(ref, path):
    r = subprocess.run(["git", "show", f"{ref}:{path}"], capture_output=True)
    return collections.Counter(r.stdout.decode(errors="replace").split("\n")) if r.returncode == 0 else collections.Counter()

for m in sys.argv[1:]:
    p1, p2 = git("rev-parse", m + "^1").strip(), git("rev-parse", m + "^2").strip()
    base = git("merge-base", p1, p2).strip()
    files = set(git("diff", "--name-only", base, p2).split()) & set(git("diff", "--name-only", base, p1).split())
    print(f"== {git('log', '-1', '--format=%h %s', m).strip()} ({len(files)} files changed on both sides)")
    for f in sorted(files):
        M, O, T, B = lines(m, f), lines(p1, f), lines(p2, f), lines(base, f)
        d = [("theirs adds, merge not", (T - B) - (M - O)), ("merge adds, theirs not", (M - O) - (T - B)),
             ("theirs removes, merge not", (B - T) - (O - M)), ("merge removes, theirs not", (O - M) - (B - T))]
        n = sum(sum(c.values()) for _, c in d)
        if n:
            print(f"  {f}: {n} line(s) differ")
            for label, c in d:
                for line, k in list(c.items())[:6]:
                    print(f"      {label}: {line[:150]!r}" + (f" x{k}" if k > 1 else ""))
