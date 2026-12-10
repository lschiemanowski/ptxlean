#!/usr/bin/env python3
"""resolve.py FILE... : resolve the conflicts of a merge in the shared files, where both
sides add to the same lists. resolve.py --check FILE... : compare what was resolved with
what the merged branch added.

For each file the three stages of the index (base, ours, theirs) are merged by lines
(`git merge-file`). Of the conflicts that leaves:

* where both sides only insert lines at one place, the result is ours, then theirs;
* where both change lines of the base, the three texts are cut into list items (after a
  comma, a semicolon, the end of a sentence, before a closing bracket) and merged again,
  and what conflicts then is merged once more word by word;
* what conflicts still keeps its markers, with the base between them, and is counted.

Every resolution is printed, for the merger to read: the order "ours, then theirs" is right
for a list and can be wrong in a sentence. `scripts/stack/audit.py` compares the commit
afterwards line by line with what the unit added.

`--check` is run before the files are added to the index: the words the result adds to and
takes from ours must be those theirs adds to and takes from the base.
"""
import collections
import difflib
import os
import re
import subprocess
import sys
import tempfile


def stage(n, path):
    r = subprocess.run(["git", "show", f":{n}:{path}"], capture_output=True)
    return r.stdout.decode() if r.returncode == 0 else None


def items(text):
    return [x for x in re.split(r"(,[ \t]*\n?|;[ \t]*\n?|(?<=[`\w)])\.[ \t]+(?=[A-Z`])|[ \t]*\][ \t]*\n|\n)", text) if x]


def diff3(o, b, t, words=False):
    """The merge of two token lists against their base, or None where both sides change the
    same tokens of the base differently. Where both only insert at one place, ours first."""
    bo, bt = {}, {}
    for d, other in ((bo, o), (bt, t)):
        for i, j, n in difflib.SequenceMatcher(None, b, other, autojunk=False).get_matching_blocks():
            for k in range(n):
                d[i + k] = j + k
    out, ib, io, it = [], 0, 0, 0
    for i in [i for i in range(len(b)) if i in bo and i in bt] + [None]:
        eb, eo, et = (len(b), len(o), len(t)) if i is None else (i, bo[i], bt[i])
        if eo < io or et < it:
            return None
        cb, co, ct = b[ib:eb], o[io:eo], t[it:et]
        if co == ct or ct == cb:
            out += co
        elif co == cb:
            out += ct
        elif not cb:
            out += co + ct
        else:
            sub = None if words else diff3(*(re.findall(r"\s+|\S+", "".join(x)) for x in (co, cb, ct)), True)
            if sub is None:
                return None
            out += sub
        if i is not None:
            out.append(b[i])
            ib, io, it = i + 1, bo[i] + 1, bt[i] + 1
    return out


def merge(path):
    base, ours, theirs = stage(1, path), stage(2, path), stage(3, path)
    if None in (base, ours, theirs):
        print(f"{path}: not a three-way conflict, left alone")
        return 1
    with tempfile.TemporaryDirectory() as d:
        names = {}
        for name, text in (("ours", ours), ("base", base), ("theirs", theirs)):
            names[name] = os.path.join(d, name)
            open(names[name], "w").write(text)
        r = subprocess.run(["git", "merge-file", "-p", "--diff3", "-L", "ours", "-L", "base", "-L",
                            "theirs", names["ours"], names["base"], names["theirs"]], capture_output=True)
    out, part, parts, left, fine, side = [], None, None, 0, 0, 0
    for line in r.stdout.decode().splitlines(keepends=True):
        s = line.rstrip("\n")
        if s == "<<<<<<< ours":
            part, parts = "o", {"o": [], "b": [], "t": []}
        elif part and s == "||||||| base":
            part = "b"
        elif part and s == "=======":
            part = "t"
        elif part and s == ">>>>>>> theirs":
            o, b, t = ("".join(parts[k]) for k in "obt")
            if not b:
                side += 1
                print(f"--- {path}: both insert here, ours ({len(parts['o'])} lines) then theirs "
                      f"({len(parts['t'])} lines); ours ends {parts['o'][-1][:70]!r}, theirs starts "
                      f"{parts['t'][0][:70]!r}")
                out.append(o + t)
            else:
                m = diff3(items(o), items(b), items(t))
                if m is None:
                    left += 1
                    out.append("<<<<<<< ours\n" + o + "||||||| base\n" + b + "=======\n" + t + ">>>>>>> theirs\n")
                else:
                    fine += 1
                    res = "".join(m)
                    print(f"--- {path}: resolved by items to\n{res[:1200]}{'...' if len(res) > 1200 else ''}---")
                    out.append(res)
            part = None
        elif part:
            parts[part].append(line)
        else:
            out.append(line)
    open(path, "w").write("".join(out))
    print(f"{path}: {side} inserted side by side, {fine} resolved by items, {left} conflict(s) left")
    return left


def check(path):
    base, ours, theirs = stage(1, path), stage(2, path), stage(3, path)
    if None in (base, ours, theirs):
        print(f"{path}: not a three-way conflict, not checked")
        return 1
    words = lambda t: collections.Counter(re.findall(r"\S+", t))
    result = open(path).read()
    want = (words(theirs) - words(base), words(base) - words(theirs))
    got = (words(result) - words(ours), words(ours) - words(result))
    ok = want == got
    print(f"{path}: {'adds and removes exactly what theirs does' if ok else 'DIFFERS'}")
    if not ok:
        for label, w, g in (("added", want[0], got[0]), ("removed", want[1], got[1])):
            if w - g:
                print(f"  theirs {label}, result not:", dict(w - g))
            if g - w:
                print(f"  result {label}, theirs not:", dict(g - w))
    return 0 if ok else 1


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "--check":
        sys.exit(max([check(p) for p in args[1:]] or [0]))
    sys.exit(max([merge(p) for p in args] or [0]))
