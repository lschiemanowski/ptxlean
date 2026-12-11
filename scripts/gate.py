#!/usr/bin/env python3
"""The gate of a unit of work on the instruction set (`docs/protocol.md`).

  gate.py SECTION [--closing] [--base REF] [--no-device] [--only N,...]
  gate.py SECTION --merge [--base REF]
  gate.py --stack SECTION=REF,SECTION=REF,... [--base REF] [--only N,...]
  gate.py --full [--no-device]
  gate.py --status

It is run from the root of the tree that is checked. The scripts it calls are those
beside this file, so the merger can run the gate of `main` on the tree of a pull request:

  cd /path/to/worktree && python3 /path/to/main/scripts/gate.py 9.7.1.2 --closing

**The gates of a unit**, in this order; each is `ok` or `FAIL`, and the output of each is
kept under `.gate/SECTION/`.

1. *scope*    The changes since the branch left `--base` (default `main`), with what is
              not committed, touch the files of the unit, new files of the instruction
              library, and the shared files, and nothing that is protected.
2. *examples* The libraries build, without the tests, and the examples of the unit's
              test files are true when evaluated (`scripts/check-examples.sh`). This
              comes before the tests are built: a false `decide +kernel` can take all
              the memory there is.
3. *build*    `lake build` under the memory cap, with the tools; no `sorry`; the import
              boundaries; every constant rests on the standard axioms only.
4. *lock*     The lock of the core holds (`core.lock`).
5. *sweep*    The decoder agrees with `ptxas` on the forms of the spec for the section
              and on forms near them (`scripts/sweep.py`), up to the marks of the unit.
              With `--closing`, no form of the spec is left "not defined yet". And
              `ptxas` gives the recorded verdict on every hand-written case
              (`scripts/probes/instructions.sh`), the unit's own among them.
6. *device*   The model agrees with the GPU: the random programs of `instrfuzz`, which
              must contain the unit's instruction, and the probes of the unit. Or the
              unit says why nothing of it can be run on the test device.

`--closing` is the gate for a unit that is to be `done`. Without it the gate is for work
in progress and for a unit that closes in part.

**Gate 7** is `--full`: everything the repository checks, on the tree as it is.

**The merge pass** is `SECTION --merge`: what the merger runs on the tree of a pull request
before the merge. It asks that the tree is committed and contains `--base`, runs the gates
of the unit with `--closing`, and then gate 7 without what those covered. The tree that
passes is the tree `main` gets, so nothing is built or checked a second time after the
merge.

**The stack pass** is `--stack S1=REF1,S2=REF2,...`: the merge pass for several units at
once, run on the tree of the last of them. The units stand on each other: each `REF` is
the head of its unit's branch, the branch of a unit contains the one before it, and the
tree that is checked contains them all and `--base`. For each unit, gate 1 compares its
`REF` with the place where it left the unit before it (or `--base`, for the first), and
gates 2 to 6 run on the tree with `--closing`. A branch can contain more of `--base` than
the branch of the unit before it: a file it has exactly as `--base` has it there is not
counted as a change of the unit, and gate 1 names such files. With `--only` the gates
named run for each unit and the pass is not complete; then gate 7 runs once, without what those
covered. So every gate of every unit runs, and the full check once and not once for each.
The tree that passes is the tree `main` gets by merging the last branch.

**The manifest of a unit** is `units/SECTION.unit`, lines of `key = value`:

  definition = PTXLean/Instructions/Sub.lean        files of the unit: the definition,
  tests      = Tests/Instructions/Sub.lean          its tests, its probes
  shares     = PTXLean/Instructions/LogicShift.lean a file the unit wrote for its group:
                                                    any unit may change it, and the gate
                                                    lists the change for the merger
  probes     = scripts/probes/sub.py                each prints lines that begin with ok
  vectors    = scripts/probes/sub-vectors.py        generators of recorded results: a
                                                    rerun must leave the tree unchanged
  corrects   = Tests/Instructions/Subc.lean         a test file of another unit in which
                                                    an example about this unit's
                                                    instruction had to change
  fuzz       = ^\\s*(@\\S+ )?sub\\.                    a regular expression that at least
                                                    20 lines of the fuzzer's programs
                                                    match; one for each kind of form the
                                                    programs are to contain. It must not
                                                    match what the harness itself puts
                                                    into every program
  focus      = sub                                  the name of the unit's generator in
                                                    the fuzzer (`simples`): the random
                                                    programs of the unit's gate favour it
  constant   = 128                                  a constant the sweep tries wherever
                                                    it tries 1: only where the section
                                                    takes no other constant, with its
                                                    sentence as a comment
  device     = yes                                  or `none: REASON`

A key can be given more than once, and a value can name several files. The marks of the
sweep are `units/SECTION.marks`.
"""
import argparse, fnmatch, glob, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TREE = os.getcwd()
CAP = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=48G", "-p", "MemorySwapMax=0"]
if not shutil.which("systemd-run"):
    CAP = []

# What a unit never changes.
PROTECTED = ["PTXLean/Core/*", "PTXLean/Core.lean", "core.lock", "PTXLean/Reals/*",
             "PTXLean/Reals.lean", "Kernels/*", "Kernels.lean", "scripts/gate.py",
             "scripts/sweep.py", "scripts/spec.py", "scripts/check-examples.sh",
             "scripts/check-imports.py", "scripts/fetch-spec.sh", "scripts/worktree.sh", "scripts/gpu.sh",
             "Harness/CoreLock.lean", "Harness/SweepModel.lean", "Harness/Axioms.lean",
             "Harness/Print.lean", ".github/*", "docs/protocol.md", "docs/design.md",
             "lean-toolchain", "lake-manifest.json", "lakefile.toml", "README.md", "TODO.md",
             ".gitignore"]
# What every unit may change, each for its own instruction. The merger looks at these.
SHARED = ["PTXLean/Instructions.lean", "PTXLean/Instructions/Set.lean",
          "PTXLean/Instructions/Features.lean", "PTXLean/Instructions/Steps.lean",
          "PTXLean/Instructions/Orderly.lean", "PTXLean/Instructions/Common.lean",
          "PTXLean/Instructions/Floats.lean", "PTXLean/Instructions/Address.lean",
          "PTXLean/Instructions/Calls.lean", "Tests.lean", "Tests/Instructions/Common.lean",
          "Tests/Instructions/Set.lean",
          "Tests/Instructions/Gating.lean", "Tests/Instructions/Laws.lean",
          "Tests/Instructions/OrderlyLaw.lean", "Harness/InstrFuzz.lean",
          "scripts/probes/instructions.sh", "scripts/probes/gating.py",
          "docs/instructions.md", "docs/deviations.md", "docs/coverage.md"]
# Where a unit may add files.
OPEN_DIRS = ["PTXLean/Instructions/", "Tests/Instructions/", "scripts/probes/"]



def gpu_lock():
    """One lock for the GPU, shared by every worktree of the repository."""
    p = subprocess.run(["git", "rev-parse", "--git-common-dir"], cwd=TREE, capture_output=True, text=True)
    d = p.stdout.strip() or ".git"
    return os.path.join(d if os.path.isabs(d) else os.path.join(TREE, d), "ptxlean-gpu.lock")


def sh(cmd, log=None, cap=False, timeout=None, env=None):
    """Run a command in the tree; its output goes to the log. Returns (status, output)."""
    full = (CAP if cap else []) + cmd
    try:
        p = subprocess.run(full, cwd=TREE, capture_output=True, text=True, timeout=timeout,
                           env=env)
        out, code = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        out, code = f"timed out after {timeout} s\n", 124
    if log:
        with open(log, "a") as f:
            f.write(f"$ {' '.join(cmd)}\n{out}\n[status {code}]\n\n")
    return code, out


def read_manifest(section):
    path = os.path.join(TREE, "units", f"{section}.unit")
    m = {"definition": [], "shares": [], "tests": [], "probes": [], "vectors": [], "corrects": [],
         "fuzz": [], "focus": [], "constant": [], "device": []}
    if not os.path.exists(path):
        return None
    for n, line in enumerate(open(path), 1):
        line = line.split("#")[0].strip() if not line.lstrip().startswith("fuzz") else line.strip()
        if not line:
            continue
        if "=" not in line:
            sys.exit(f"units/{section}.unit:{n}: not `key = value`")
        k, v = (x.strip() for x in line.split("=", 1))
        if k not in m:
            sys.exit(f"units/{section}.unit:{n}: unknown key {k}")
        m[k] += [v] if k in ("fuzz", "device") else v.split()
    return m


def other_claims(section):
    """The files other units claim."""
    out = {}
    for path in glob.glob(os.path.join(TREE, "units", "*.unit")):
        s = os.path.basename(path)[:-5]
        if s == section:
            continue
        m = read_manifest(s)
        for k in ("definition", "tests", "probes", "vectors"):
            for f in m[k]:
                out[f] = s
    return out


def group_files():
    """The files the units wrote for their groups (`shares`): any unit of the tree may
    change one, and the merger and the reviewer read the change."""
    out = set()
    for path in glob.glob(os.path.join(TREE, "units", "*.unit")):
        out |= set(read_manifest(os.path.basename(path)[:-5])["shares"])
    return out


def fork_point(base):
    """Where the branch left `base`: a unit is compared with that, so that what `base`
    got since is not taken for the unit's."""
    code, out = sh(["git", "merge-base", "HEAD", base])
    return out.strip() if code == 0 and out.strip() else base


def changed(base, head=None):
    """The files that differ from `base`: in the tree as it is, with what is not committed,
    or in the commit `head`."""
    code, out = sh(["git", "diff", "--name-only", base] + ([head] if head else []))
    if code != 0:
        sys.exit(f"cannot compare with {base}: {out.strip()}")
    new = ""
    if not head:
        _, new = sh(["git", "ls-files", "--others", "--exclude-standard"])
    return sorted(set(l for l in (out + new).split("\n") if l.strip()))


def matches(path, patterns):
    return any(fnmatch.fnmatch(path, p) for p in patterns)


class Gate:
    def __init__(self, section):
        self.section = section
        self.dir = os.path.join(TREE, ".gate", section)
        shutil.rmtree(self.dir, ignore_errors=True)
        os.makedirs(self.dir)
        self.failed = []

    def log(self, n):
        return os.path.join(self.dir, f"{n}.log")

    def report(self, n, name, ok, lines=()):
        print(f"gate {n} {name}: {'ok' if ok else 'FAIL'}")
        for l in lines:
            print(f"    {l}")
        sys.stdout.flush()
        if not ok:
            self.failed.append(n)
        return ok


def main_in(head, base, main):
    """The commits where `head` left `main` that `base`, the unit before, does not contain.
    There can be several: a stack that was merged into `main` is such a place too."""
    code, out = sh(["git", "merge-base", "--all", head, main])
    xs = out.split() if code == 0 else []
    return [x for x in xs if sh(["git", "merge-base", "--is-ancestor", x, base])[0] != 0]


def from_main(files, base, head, main):
    """In a stack: the files among `files` that the unit's branch only took from `main`.
    The branch of a unit can contain more of `main` than the branch of the unit before it;
    what it differs in from that unit and has exactly as `main` has it, where the branch
    left `main`, is not a change of the unit."""
    xs = main_in(head, base, main)
    blob = lambda c, f: sh(["git", "rev-parse", "--verify", "-q", f"{c}:{f}"])[1].strip()
    return [f for f in files if any(blob(head, f) == blob(x, f) for x in xs)]


def marks_change(f, base, head):
    """What a unit may do to the marks of another unit: remove lines, and add lines of the
    kind `STRICTER`. The lines removed and the lines added, or None if the change does
    anything else."""
    _, diff = sh(["git", "diff", "-U0", base] + ([head] if head else []) + ["--", f])
    lines = [l for l in diff.split("\n") if re.match(r"^[+-](?![+-])", l)]
    if not lines or any(l[0] == "+" and not l.startswith("+STRICTER\t") for l in lines):
        return None
    return [l for l in lines if l[0] == "-"], [l for l in lines if l[0] == "+"]


def gate_scope(g, m, base, head=None, main=None):
    files = changed(base, head)
    taken = from_main(files, base, head, main) if head and main else []
    files = [f for f in files if f not in taken]
    own = set(m["definition"] + m["tests"] + m["probes"] + m["vectors"])
    own |= {f"units/{g.section}.unit", f"units/{g.section}.marks"}
    claims = other_claims(g.section)
    groups = group_files()
    bad, shared = [], []
    corrected, grouped = [], []
    unmarked, stricter = [], []
    for f in files:
        if matches(f, PROTECTED):
            bad.append(f"{f}: protected")
        elif f in groups:
            grouped.append(f)
        elif f in own:
            pass
        elif f in m["corrects"] and f.startswith("Tests/Instructions/"):
            corrected.append(f)
        elif re.fullmatch(r"units/[0-9.]+\.marks", f) and marks_change(f, base, head):
            # A mark of another unit that this unit's decoder leaves nothing to cover, or a
            # form near another unit's that this unit's decoder now refuses and `ptxas` takes.
            lost, gained = marks_change(f, base, head)
            if lost:
                unmarked.append(f)
            if gained:
                stricter.append(f)
        elif f in claims:
            bad.append(f"{f}: a file of unit {claims[f]}")
        elif f in SHARED:
            shared.append(f)
        elif any(f.startswith(d) for d in OPEN_DIRS):
            code, _ = sh(["git", "cat-file", "-e", f"{base}:{f}"])
            if code == 0:
                bad.append(f"{f}: an existing file that is not in the manifest of the unit")
        else:
            bad.append(f"{f}: outside the unit")
    # In the work list a unit changes its own rows.
    if "docs/instructions.md" in files:
        _, diff = sh(["git", "diff", "-U0", base] + ([head] if head else []) + ["--", "docs/instructions.md"])
        theirs = None
        if head and main:   # rows that `main` changed, which the unit before did not have yet
            for x in main_in(head, base, main):
                theirs = (theirs or set()) | set(
                    sh(["git", "show", f"{x}:docs/instructions.md"])[1].split("\n"))
        for l in diff.split("\n"):
            if theirs is not None and re.match(r"^[+-](?![+-])", l) and (l[1:] in theirs) == (l[0] == "+"):
                continue
            if re.match(r"^[+-](?![+-])", l) and not re.match(rf"^[+-]\| {re.escape(g.section)}\b", l):
                bad.append(f"docs/instructions.md: a line that is not a row of {g.section}: {l[:70]}")
    for f in m["definition"] + m["shares"] + m["tests"] + m["probes"] + m["vectors"]:
        if not os.path.exists(os.path.join(TREE, f)):
            bad.append(f"{f}: named in the manifest and not there")
    lines = bad + ([f"shared files changed, for the merger to read: {', '.join(shared)}"] if shared else [])
    if taken:
        lines.append("not counted, as the branch has them from main and the unit before it did "
                     "not yet: " + ", ".join(taken))
    if grouped:
        lines.append("files a group shares changed, for the merger and the reviewer to read: "
                     + ", ".join(grouped))
    if unmarked:
        lines.append("marks of another unit that lost lines, for the merger and the reviewer "
                     f"to read: {', '.join(unmarked)}")
    if stricter:
        lines.append("marks of another unit that gained STRICTER lines, for the merger and the "
                     f"reviewer to read: {', '.join(stricter)}")
    if corrected:
        lines.append("examples corrected in the tests of another unit, for the merger and the "
                     f"reviewer to read: {', '.join(corrected)}")
    with open(g.log(1), "w") as f:
        f.write("\n".join(files) + "\n")
    return g.report(1, "scope", not bad, lines + [f"{len(files)} files differ from {base}"
                                                  + (f" in {head}" if head else "")])


LIBRARIES = ["PTXLeanCore", "PTXLeanInstructions", "PTXLeanKernels"]


def gate_examples(g, m):
    bad, n = [], 0
    # The examples are evaluated against the built libraries, so those come first. The
    # tests are not built here: that is gate 3, after the examples are known to be true.
    ok, errs = build(g, 2, LIBRARIES)
    if not ok:
        return g.report(2, "examples", False, ["the libraries do not build:"] + errs)
    for t in m["tests"]:
        code, out = sh([os.path.join(HERE, "check-examples.sh"), t], g.log(2), timeout=900)
        mm = re.search(r"(\d+) examples", out)
        n += int(mm.group(1)) if mm else 0
        if code != 0:
            bad.append(f"{t}: {out.strip().splitlines()[-1][:120] if out.strip() else 'fails'}")
    if not m["tests"]:
        bad.append("the manifest names no test file")
    return g.report(2, "examples", not bad, bad + [f"{n} examples evaluated in {len(m['tests'])} files"])


TOOLS = ["PTXLeanHarness", "sweepmodel", "instrfuzz", "corelock", "axioms"]


def build(g, n, targets, timeout=5400):
    code, out = sh(["lake", "build"] + targets, g.log(n), cap=True, timeout=timeout)
    errs = [l for l in out.split("\n") if l.startswith("error")]
    return code == 0, errs[:8]


def gate_build(g):
    lines = []
    ok1, e1 = build(g, 3, [])
    ok2, e2 = build(g, 3, TOOLS) if ok1 else (False, [])
    lines += e1 + e2
    code, out = sh(["python3", os.path.join(HERE, "check-imports.py")], g.log(3))
    ok3 = code == 0
    if not ok3:
        lines.append("import boundaries: " + out.strip().splitlines()[-1][:120])
    _, out = sh(["grep", "-rnw", "sorry", "--include=*.lean", "PTXLean", "Tests", "Kernels", "Harness"], g.log(3))
    sorries = [l for l in out.split("\n") if l.strip()]
    if sorries:
        lines.append(f"sorry: {len(sorries)} places, the first: {sorries[0][:100]}")
    ok4 = False
    if ok1 and ok2:
        code, out = sh(["lake", "env", ".lake/build/bin/axioms", "PTXLean.Instructions", "Kernels", "Tests"],
                       g.log(3), timeout=900)
        ok4 = code == 0
        lines.append(out.strip().splitlines()[0][:150] if out.strip() else "axioms: no answer")
    return g.report(3, "build", ok1 and ok2 and ok3 and ok4 and not sorries, lines)


def gate_lock(g):
    code, out = sh(["lake", "env", ".lake/build/bin/corelock", "--check", "core.lock"], g.log(4), timeout=900)
    last = out.strip().splitlines()[-1][:150] if out.strip() else "no answer"
    return g.report(4, "lock", code == 0, [last])


def gate_sweep(g, closing):
    cmd = ["python3", os.path.join(HERE, "sweep.py"), g.section, "--marks", f"units/{g.section}.marks",
           "--dump", os.path.join(g.dir, "sweep.tsv")]
    if closing:
        cmd.append("--closing")
    code, out = sh(cmd, g.log(5), timeout=3600)
    lines = [l.strip()[:150] for l in out.strip().splitlines()[:5]]
    if code:
        lines.append(f"the rest is in .gate/{g.section}/5.log")
    # The hand-written cases, to which a unit adds its own: every one as recorded.
    a_ok, line = cases(g, 5)
    return g.report(5, "sweep", code == 0 and a_ok, lines + [line])


def cases(g, n):
    code, out = sh(["bash", "scripts/probes/instructions.sh"], g.log(n), timeout=3600)
    rows = [l for l in out.split("\n") if l.strip()]
    notok = [l for l in rows if not l.startswith("ok")]
    return code == 0 and not notok, f"instructions.sh: {len(rows) - len(notok)} ok" + \
        (f", and: {notok[0][:90]}" if notok else "")


def with_gpu(cmd):
    return ["flock", gpu_lock()] + cmd if shutil.which("flock") else cmd


def fuzz(g, n, count, seed, patterns, focus=()):
    keep = os.path.join(g.dir, "fuzz")
    shutil.rmtree(keep, ignore_errors=True)
    env = dict(os.environ, INSTRFUZZ_FOCUS=",".join(focus)) if focus else None
    code, out = sh(with_gpu([".lake/build/bin/instrfuzz", str(count), str(seed), keep]), g.log(n),
                   timeout=3600, env=env)
    last = out.strip().splitlines()[-1] if out.strip() else "no answer"
    ok = code == 0 and re.search(rf"agree {count} ", last) and "DISAGREE 0" in last and "NOT RUN 0" in last
    lines = [last[:150] + (f"   (focus: {', '.join(focus)})" if focus else "")]
    for pat in patterns:
        rx, hits = re.compile(pat), 0
        for f in glob.glob(os.path.join(keep, "*.ptx")):
            hits += sum(1 for l in open(f, errors="replace") if rx.search(l))
        lines.append(f"{hits} lines of the fuzzer's programs match {pat}")
        ok = ok and hits >= 20
    shutil.rmtree(keep, ignore_errors=True)
    return bool(ok), lines


def probe(g, n, script):
    cmd = (["bash"] if script.endswith(".sh") else ["python3"]) + [script]
    code, out = sh(with_gpu(cmd), g.log(n), timeout=3600)
    rows = [l for l in out.split("\n") if l.strip()]
    notok = [l for l in rows if not l.startswith("ok")]
    return code == 0 and not notok, f"{script}: {len(rows) - len(notok)} ok" + \
        (f", and: {notok[0][:90]}" if notok else "")


def tests_digest():
    """The contents of every file under Tests/, as one hash."""
    import hashlib
    h = hashlib.sha256()
    for path in sorted(glob.glob(os.path.join(TREE, "Tests", "**", "*"), recursive=True)):
        if os.path.isfile(path):
            h.update(path.encode()); h.update(open(path, "rb").read())
    return h.hexdigest()


def gate_device(g, m):
    dev = m["device"][0] if m["device"] else ""
    if dev.startswith("none"):
        reason = dev.split(":", 1)[1].strip() if ":" in dev else ""
        return g.report(6, "device", bool(reason),
                        [f"from the spec only: {reason}" if reason else "`device = none` needs a reason"])
    if dev != "yes":
        return g.report(6, "device", False, ["the manifest has neither `device = yes` nor `device = none: REASON`"])
    lines, ok = [], True
    if not m["fuzz"]:
        ok = False
        lines.append("the manifest has no `fuzz` pattern: the fuzzer has to contain the instruction")
    f_ok, f_lines = fuzz(g, 6, 200, 932, m["fuzz"], m["focus"])
    ok, lines = ok and f_ok, lines + f_lines
    for s in m["probes"]:
        p_ok, line = probe(g, 6, s)
        ok, lines = ok and p_ok, lines + [line]
    for s in m["vectors"]:
        before = tests_digest()
        code, out = sh(with_gpu(["python3", s]), g.log(6), timeout=3600)
        same = code == 0 and tests_digest() == before
        ok = ok and same
        lines.append(f"{s}: " + ("the recorded results are reproduced" if same else "a rerun changes the recorded results, or fails"))
    return g.report(6, "device", ok, lines)


def unit(section, closing, base, device, only, head=None, main=None):
    """The gates of a unit. With `head`, in a stack pass: gate 1 compares the commit `head`,
    the head of the unit's branch, with the place where it left `base`, without what the
    branch only took from `main`; the other gates run on the tree as it is."""
    m = read_manifest(section)
    if m is None:
        sys.exit(f"units/{section}.unit is missing: the manifest of the unit")
    g = Gate(section)
    if head:
        code, out = sh(["git", "merge-base", head, base])
        base = out.strip() if code == 0 and out.strip() else base
    else:
        base = fork_point(base)
    want = lambda n: only is None or n in only
    if want(1): gate_scope(g, m, base, head, main)
    if want(2) and not gate_examples(g, m) and want(3):
        print("gate 3 build: not run, because an example is false")
        only = [n for n in (only or range(1, 7)) if n not in (3, 4, 5, 6)]
        g.failed.append(3)
    if want(3) and not gate_build(g):
        print("gates 4 to 6: not run, because the build fails")
        only = [n for n in (only or range(1, 7)) if n < 4]
    if want(4): gate_lock(g)
    if want(5): gate_sweep(g, closing)
    if want(6):
        if device: gate_device(g, m)
        else: print("gate 6 device: not run (--no-device)")
    print(f"unit {section}: " + ("every gate that ran is ok" if not g.failed else
                                 "FAIL at gate " + ", ".join(str(n) for n in g.failed)))
    return 1 if g.failed else 0


# Test files that `check-examples.sh` cannot rewrite; the build checks them.
NOT_EVALUATED = ["Tests/Core/Syntax.lean", "Tests/Instructions/AddcLaw.lean",
                 "Tests/Instructions/MmaLaw.lean", "Tests/Instructions/SubcLaw.lean",
                 "Tests/Kernels/Exchange.lean"]
PROBES = ["atom.py", "carry.py", "mma.py", "bar.py", "shfl.py", "cvt.py", "cp.py", "mbarrier.py",
          "trap.py", "discard.py", "stack.py", "cluster.py", "activemask.py", "vote.py"]


def full(device, done=None):
    """Gate 7. With `done`, a unit, or the units of a stack, whose own gates have just run
    on this tree: what those covered is not run again (their examples, their sweeps, their
    probes). The random programs are run again: those of a unit's gate favour the unit's
    generator, these do not."""
    g = Gate("full")
    bad = []
    done = [done] if isinstance(done, str) else list(done or [])
    mine = {"tests": [t for s in done for t in read_manifest(s)["tests"]]} if done else None
    tests = sorted(glob.glob(os.path.join(TREE, "Tests", "**", "*.lean"), recursive=True))
    tests = [os.path.relpath(t, TREE) for t in tests]
    ok, errs = build(g, 2, LIBRARIES)
    if not ok:
        g.report(2, "examples", False, ["the libraries do not build:"] + errs)
        print("full: FAIL")
        return 1
    # Eight files at a time; each evaluation is capped at 8 GB by the script.
    import concurrent.futures
    todo = [t for t in tests if t not in NOT_EVALUATED and not (mine and t in mine["tests"])]
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        codes = list(ex.map(lambda t: sh([os.path.join(HERE, "check-examples.sh"), t], None, timeout=1800), todo))
    with open(g.log(2), "w") as f:
        for t, (code, out) in zip(todo, codes):
            f.write(f"$ check-examples.sh {t}\n{out}\n[status {code}]\n\n")
            if code != 0:
                bad.append(t)
    if not g.report(2, "examples", not bad, bad[:10] + [f"{len(tests)} test files"]):
        print("full: FAIL; nothing is built while an example is false")
        return 1
    if gate_build(g):
        ok, errs = build(g, 3, ["PTXLeanReals", "PTXLeanKernelsReals", "linkfuzz", "dotcheck"])
        g.report(3, "build of the reals", ok, errs)
        gate_lock(g)
        lines, ok = [], True
        if not done:
            ok, line = cases(g, 5)
            lines.append(line)
        for u in sorted(glob.glob(os.path.join(TREE, "units", "*.unit"))):
            s = os.path.basename(u)[:-5]
            if s in done:
                continue
            code, out = sh(["python3", os.path.join(HERE, "sweep.py"), s, "--marks", f"units/{s}.marks"],
                           g.log(5), timeout=3600)
            ok = ok and code == 0
            lines.append(f"sweep {s}: " + (out.strip().splitlines()[-1] if out.strip() else "no answer"))
        code, out = sh([".lake/build/bin/linkfuzz", "300"], g.log(5), timeout=3600)
        last = out.strip().splitlines()[-1][:140] if out.strip() else "no answer"
        ok = ok and code == 0
        lines.append(f"linkfuzz: {last}")
        g.report(5, "assembler", ok, lines)
        if device:
            ok, lines = fuzz(g, 6, 200, 932, [])
            for s in PROBES + ["gating.py"]:
                p_ok, line = probe(g, 6, f"scripts/probes/{s}")
                ok, lines = ok and p_ok, lines + [line]
            # The probes of the units that are merged.
            for u in sorted(glob.glob(os.path.join(TREE, "units", "*.unit"))):
                if os.path.basename(u)[:-5] in done:
                    continue
                for s in read_manifest(os.path.basename(u)[:-5])["probes"]:
                    p_ok, line = probe(g, 6, s)
                    ok, lines = ok and p_ok, lines + [line]
            code, out = sh(with_gpu(["python3", "scripts/probes/gating.py", "--model"]), g.log(6), cap=True, timeout=1800)
            last = out.strip().splitlines()[-1][:140] if out.strip() else "no answer"
            ok = ok and code == 0
            lines.append(f"gating.py --model: {last}")
            code, out = sh(with_gpu([".lake/build/bin/dotcheck", "10", "16"]), g.log(6), timeout=1800)
            last = out.strip().splitlines()[-1][:140] if out.strip() else "no answer"
            ok = ok and code == 0
            lines.append(f"dotcheck: {last}")
            g.report(6, "device", ok, lines)
        else:
            print("gate 6 device: not run (--no-device)")
    print("full: " + ("ok" if not g.failed else "FAIL at gate " + ", ".join(str(n) for n in g.failed)))
    return 1 if g.failed else 0


def merge_pass(section, base, device):
    """What the merger runs on the tree of a pull request before the merge: the gates of
    the unit and then the rest of the full check, once, on one build. The tree has to be
    committed and to contain `base`, so that the merge changes nothing: the tree that was
    checked is the tree `base` gets."""
    _, out = sh(["git", "status", "--porcelain"])
    dirty = [l for l in out.split("\n") if l.strip()]
    behind, _ = sh(["git", "merge-base", "--is-ancestor", base, "HEAD"])
    if dirty or behind != 0:
        if dirty:
            print(f"merge pass: the tree has changes that are not committed ({dirty[0].strip()}, ...)")
        if behind != 0:
            print(f"merge pass: the branch does not contain {base}; merge {base} into it first")
        return 1
    _, head = sh(["git", "rev-parse", "--short", "HEAD"])
    if unit(section, True, base, device, None) != 0:
        print(f"merge pass of {section}: FAIL in the gates of the unit")
        return 1
    if full(device, done=section) != 0:
        print(f"merge pass of {section}: FAIL in the full check")
        return 1
    print(f"merge pass of {section}: ok on {head.strip()}; the tree can be merged as it is")
    return 0


def stack_pass(pairs, base, device, only=None):
    """The merge pass for units that stand on each other, run on the tree of the last:
    `pairs` is the units in order, each with the head of its branch. Gate 1 of each unit
    compares its head with the place where it left the unit before it; gates 2 to 6 of
    each run on this tree; gate 7 runs once."""
    _, out = sh(["git", "status", "--porcelain"])
    dirty = [l for l in out.split("\n") if l.strip()]
    if dirty:
        print(f"stack pass: the tree has changes that are not committed ({dirty[0].strip()}, ...)")
        return 1
    behind, _ = sh(["git", "merge-base", "--is-ancestor", base, "HEAD"])
    if behind != 0:
        print(f"stack pass: the branch does not contain {base}; merge {base} into it first")
        return 1
    prev = base
    for section, ref in pairs:
        if read_manifest(section) is None:
            print(f"stack pass: units/{section}.unit is missing in this tree")
            return 1
        code, _ = sh(["git", "merge-base", "--is-ancestor", ref, "HEAD"])
        if code != 0:
            print(f"stack pass: the tree does not contain {ref}, the head of unit {section}")
            return 1
        if prev != base:
            code, _ = sh(["git", "merge-base", "--is-ancestor", prev, ref])
            if code != 0:
                print(f"stack pass: {ref}, the head of unit {section}, does not contain {prev}, "
                      "the unit before it")
                return 1
        prev = ref
    _, head = sh(["git", "rev-parse", "--short", "HEAD"])
    prev = base
    for section, ref in pairs:
        print(f"--- unit {section}, head {ref}, on {prev}")
        sys.stdout.flush()
        if unit(section, True, prev, device, only, head=ref, main=base) != 0:
            print(f"stack pass: FAIL in the gates of unit {section}")
            return 1
        prev = ref
    if only is not None:
        print("stack pass: not complete, with --only; nothing can be merged on this")
        return 1
    if full(device, done=[s for s, _ in pairs]) != 0:
        print("stack pass: FAIL in the full check")
        return 1
    print(f"stack pass of {', '.join(s for s, _ in pairs)}: ok on {head.strip()}; "
          "the tree can be merged as it is")
    return 0


def status():
    txt = open(os.path.join(TREE, "docs", "instructions.md")).read()
    txt = txt[txt.index("## 4."):]
    count = {}
    for l in txt.split("\n"):
        if re.match(r"^\| 9\.7", l):
            state = l.split("|")[4].strip()
            count[state] = count.get(state, 0) + 1
    total = sum(count.values())
    print(f"{total} units: " + ", ".join(f"{v} {k}" for k, v in sorted(count.items(), key=lambda kv: -kv[1])))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("section", nargs="?")
    ap.add_argument("--closing", action="store_true")
    ap.add_argument("--base", default="main")
    ap.add_argument("--no-device", action="store_true")
    ap.add_argument("--only")
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--merge", action="store_true")
    ap.add_argument("--stack")
    ap.add_argument("--status", action="store_true")
    a = ap.parse_args()
    if not os.path.exists(os.path.join(TREE, "lakefile.toml")):
        sys.exit("run the gate from the root of the tree that is checked")
    if a.status:
        sys.exit(status())
    if a.full:
        sys.exit(full(not a.no_device))
    if a.stack:
        pairs = [tuple(x.split("=", 1)) for x in a.stack.split(",")]
        if any(len(x) != 2 for x in pairs):
            ap.error("--stack takes SECTION=REF,SECTION=REF,...")
        sys.exit(stack_pass(pairs, a.base, not a.no_device,
                            [int(x) for x in a.only.split(",")] if a.only else None))
    if not a.section:
        ap.error("a section, --full, --stack or --status")
    if a.merge:
        sys.exit(merge_pass(a.section, a.base, not a.no_device))
    only = [int(x) for x in a.only.split(",")] if a.only else None
    sys.exit(unit(a.section, a.closing, a.base, not a.no_device, only))


if __name__ == "__main__":
    main()
