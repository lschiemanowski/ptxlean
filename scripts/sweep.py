#!/usr/bin/env python3
"""Compares the decoder of the instruction set with `ptxas` on the forms the spec gives
for an instruction section, and on forms near them. Gate 5 of `docs/protocol.md`.

  sweep.py SECTION [--closing] [--budget N] [--marks FILE] [--version 9.2] [--arch 120]
                   [--examples N] [--dump FILE]

It needs `ptxas` (CUDA 13.2), the spec (`scripts/fetch-spec.sh`) and the built program
`sweepmodel` (`lake build sweepmodel`). No GPU.

**What is compared.** Nothing here is written for an instruction, and nothing comes from
the file that defines it:

* the *forms of the spec*: the syntax blocks of the section, expanded (`scripts/spec.py`);
* *operands* for each form: a register of each type the form names, of `.u32`, `.u64` and
  `.pred`, a constant, the complement of a predicate, the name of a variable, of a
  device function and of the kernel, a name with an offset, for a pair `d|p` a register
  with a predicate register, and for an address in brackets a register, a variable and
  a variable with an offset; every operand the spec
  marks optional there and not, one operand less, and one more. The constant is 1. Where
  a section takes only another constant (`applypriority`: "the only supported value for
  the size operand is 128"), the manifest of the unit names it (`constant = 128`, with the
  sentence of the section as a comment), and that constant is tried wherever 1 is. Where
  the syntax writes an address with two items (`createpolicy.range.fabric`:
  `[aLe, aOff]`), the choices are two registers in brackets, of `.u64` and of `.u32` each,
  and then a register and a variable alone;
* *forms near them*: a form of the spec with a modifier left out, with two exchanged, and
  with a modifier of the section or a common one of PTX put in.

Each candidate is one instruction alone in a fixed kernel (`lake exe sweepmodel --header`).
The model's verdict is that of `Instructions.checkModule`; the assembler's is whether
`ptxas -O0` reports an error for the line.

**What agreement is.**

| `ptxas` | the model |
|---|---|
| accepts | `ok`, or `unsupported`: valid PTX that is refused by name |
| rejects for the target or the version | anything but `ok`: ptxas reports the missing feature before it reads the rest, so it does not say whether the form is PTX |
| rejects | `invalid`, `unknown`, or it does not link |

Anything else is a disagreement, and the sweep fails unless a line of the marks file
covers it. The marks are those of `scripts/probes/instructions.sh`, with two more:

  STRICTER   ptxas accepts what the syntax of the spec does not have; the decoder refuses
  NEWER      ptxas rejects a form of a later PTX version or another target that it does
             not know; the decoder follows the spec
  COARSE     ptxas rejects for a reason the decoder does not see; the decoder says not
             defined
  TARGET     the two differ on whether the target has the form (docs/deviations.md)
  SPEC       a form the expansion of the syntax block gives that is not PTX (the block
             is loose there)

A line of the marks file is `MARK<tab>regular expression<tab>reason`; the expression is
searched in the text of the instruction with its operands, as `--dump` prints it. The
expression of a `SPEC` mark is searched in the form alone, the opcode and its modifiers
without operands (`mul.wide.u64`). A mark that covers nothing is an error, unless
the section has more forms than are tried: a sample can leave out what a mark is for.

**The forms of the spec, counted.** For every form of the spec that was tried: is it
defined (`ok`, `unavailable`) for some operands, refused by name (`unsupported` with a
reason of its own), not defined yet (the answer for an opcode no file defines), or not
PTX for the decoder with every operand list tried? The last fails the sweep unless marked
`SPEC`. With `--closing`, the gate for a unit that is to be `done`, a form that is not
defined yet fails too.

**Limits.** The operands are atoms and lists in braces of one register; an instruction
whose operands are more than that (`call`, the `mma` family) is covered in its spellings
and not in its operands, and its hand-written cases in `scripts/probes/instructions.sh`
stay. A section with more forms than the budget is sampled, the same way on every run.
One target and one version are asked (`sm_120`, PTX 9.2): what a form needs of the target
is the business of `scripts/probes/gating.py`.
"""
import argparse, collections, concurrent.futures, itertools, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import spec

CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
# The model is that of the tree the sweep is run in, which need not be the tree this
# script is in: the merger runs the gate of `main` on the tree of a pull request.
MODEL = os.path.join(os.getcwd(), ".lake", "build", "bin", "sweepmodel")

REG_TYPES = ["pred", "b8", "b16", "b32", "b64", "b128", "u8", "u16", "u32", "u64",
             "s8", "s16", "s32", "s64", "f16", "f32", "f64"]
WIDTHS = {"bf16": 16, "tf32": 32, "e4m3": 8, "e5m2": 8, "e2m1": 4, "e2m3": 8, "e3m2": 8,
          "ue8m0": 8, "ue4m3": 8, "ue5m3": 8, "s2f6": 8, "f16": 16, "f32": 32, "f64": 64}
COMMON = ["sat", "ftz", "rn", "rz", "hi", "lo", "wide", "cc", "sync", "aligned", "uni",
          "global", "shared", "volatile", "u32", "s32", "b32", "f32", "u64", "f64", "f16",
          "pred", "v2"]


def reg_for(word):
    """The type of the register an operand of the type `word` is held in, if `word` is a
    type: the type itself, or the bits of its width for a packed or an alternate one."""
    if word in REG_TYPES:
        return word
    m = re.match(r"^([a-z]+\d*[a-z]*\d*?)(?:p\d+)?x(\d)$", word)
    if m:
        base, n = m.group(1), int(m.group(2))
        w = WIDTHS.get(base)
        if w is None:
            mm = re.match(r"^[usb](\d+)$", base)
            w = int(mm.group(1)) if mm else None
        if w is None:
            return None
        total = w * n
        return f"b{total}" if total in (16, 32, 64, 128) else None
    if word in WIDTHS:
        w = WIDTHS[word]
        return f"b{w}" if w in (8, 16, 32, 64) else "b8"
    return None


def stride_sample(items, n):
    """At most `n` of the items, spread over the list, the same on every run."""
    if len(items) <= n:
        return list(items)
    step = len(items) / n
    return [items[int(i * step)] for i in range(n)]


def manifest_constants(section):
    """The constants the manifest of the unit names (`constant = 128`), besides 1."""
    path = os.path.join("units", f"{section}.unit")
    out = []
    if os.path.exists(path):
        for line in open(path):
            m = re.fullmatch(r"constant\s*=\s*([0-9 ]+)", line.split("#")[0].strip())
            if m:
                out += [c for c in m.group(1).split() if c not in out and c != "1"]
    return out


def shapes(form, cap, constants=()):
    """Operand lists for a form, as lists of tokens of `sweepmodel`."""
    types = []
    for w in form["mods"]:
        r = reg_for(w)
        if r and r not in types:
            types.append(r)
    main = types[:3]
    val = [f"r:{t}" for t in main]
    for extra in ["r:u32", "r:u64", "r:pred", "i"]:
        if extra not in val:
            val.append(extra)
    # A constant the section names as the only one it takes, after 1.
    val += [f"i:{c}" for c in constants]
    if any(t.startswith("f") for t in main):
        val.append("f")
    # What is no value by the spec and what ptxas was seen to take as one: the complement
    # of a predicate, the name of a variable, a name with an offset, and the names of a
    # device function and of the kernel.
    val += ["!", "n:g", "a:g", "n:fn", "n:k"]
    mem = ["m:u64", "mo:u64", "g:g", "go:g", "g:s", "g:pa", "r:u64"]
    # A form with a vector size takes a list of registers where its syntax names one
    # operand (`ld.v2.u32 d, [a]`: `d` a list of two): such a list is a choice of every
    # operand that is a value, after the others.
    vecn = next((w[1:] for w in form["mods"] if re.fullmatch(r"v[248]", w)), None)
    lists = [f"v:{t}:{vecn}" for t in (main or ["u32"])] if vecn else []
    palettes, optional = [], []
    for o in form["operands"]:
        if o["kind"] == "mem" and "," in o["text"]:
            # `[aLe, aOff]`: an address of two items. The sections that have one give the
            # items no type, so each is a register of 64 bits and of 32; then one item.
            palettes.append(["m:u64:u64", "m:u64:u32", "m:u32:u64", "m:u32:u32",
                             "m:u64", "g:g"])
        elif o["kind"] == "mem":
            palettes.append(mem)
        elif o["kind"] == "pair":
            # `d|p`: the pair with a register of each type, and a register alone.
            palettes.append([f"p:{t}" for t in (main or ["u32"])] + ["p:pred", val[0]])
        elif o["kind"] == "optpair":
            palettes.append(val + ["p:pred"] + [f"p:{t}" for t in main])
        elif o["kind"].startswith("vec"):
            n = o["kind"][3:]
            palettes.append([f"v:{t}:{n}" for t in (main or ["u32"])] + [val[0]])
        else:
            # The name the spec gives an operand says what it is most likely to be: that
            # choice stands first, so that the first list tried is a likely one.
            name = re.sub(r"[^A-Za-z]", "", o["text"])
            first = "i" if re.search(r"imm|lut|mask", name, re.I) else \
                "r:pred" if name in ("p", "q") else None
            palettes.append(([first] + [v for v in val if v != first] if first else val)
                            + lists)
        optional.append(o["optional"])
    out = []
    # With every optional operand, and with the optional ones at the end left out.
    lengths = {len(palettes)}
    k = len(palettes)
    while k > 0 and optional[k - 1]:
        k -= 1
        lengths.add(k)
    for n in sorted(lengths):
        ps = palettes[:n]
        total = 1
        for p in ps:
            total *= len(p)
        if total <= cap:
            out += [list(c) for c in itertools.product(*ps)]
        else:
            # Each position with each of its choices while the others have their first,
            # and a spread of the rest.
            base = [p[0] for p in ps]
            out.append(list(base))
            for i, p in enumerate(ps):
                for c in p[1:]:
                    out.append(base[:i] + [c] + base[i + 1:])
            # Two positions changed at once, where that is not too many: a form can need
            # more than one operand that is not the first choice.
            pairs = [(i, j, a, b) for i in range(len(ps)) for j in range(i + 1, len(ps))
                     for a in ps[i][1:] for b in ps[j][1:]]
            if len(pairs) <= 4 * cap:
                for i, j, a, b in pairs:
                    out.append(base[:i] + [a] + base[i + 1:j] + [b] + base[j + 1:])
            # The operands between the first and the last all of one type of the form,
            # while the last has each of its choices: a form whose destination, sources
            # and last operand are of three kinds needs three positions changed at once
            # (`set` with a Boolean operator: a register of the destination type, two of
            # the source type, a predicate).
            if len(ps) >= 4:
                for t in val[:len(main)]:
                    for last in ps[-1]:
                        out.append([base[0]] + [t if t in p else p[0] for p in ps[1:-1]]
                                   + [last])
            for j in range(len(val)):
                out.append([p[j % len(p)] for p in ps])
            allc = itertools.product(*ps)
            step = max(1, total // cap)
            out += [list(c) for i, c in enumerate(allc) if i % step == 0][:cap]
    # One operand less and one more than the form has.
    full = [p[0] for p in palettes]
    if full:
        out.append(full[:-1])
    out.append(full + ["r:u32"])
    seen, uniq = set(), []
    for s in out:
        if tuple(s) not in seen:
            seen.add(tuple(s)); uniq.append(s)
    return uniq


def candidate(opcode, mods, ops):
    return f"{opcode}\t{','.join(mods)}\t{' '.join(ops)}"


def run_model(cands, version, arch):
    if not os.path.exists(MODEL):
        sys.exit("the program sweepmodel is not built: lake build sweepmodel")
    p = subprocess.run([MODEL, version, arch], input="\n".join(cands) + "\n",
                       capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit("sweepmodel failed: " + p.stderr[:2000])
    rows = [l.split("\t") for l in p.stdout.split("\n") if l]
    if len(rows) != len(cands):
        sys.exit(f"sweepmodel answered {len(rows)} of {len(cands)} candidates")
    return [(r[0], r[1], r[2]) for r in rows]


def header(version, arch):
    p = subprocess.run([MODEL, "--header", version, arch], capture_output=True, text=True)
    lines = p.stdout.split("\n")
    at = max(i for i, l in enumerate(lines) if l.strip() == "L:")
    return lines[:at], lines[at:]


TARGET_MSG = re.compile(r"not supported on \.target|requires (?:PTX|\.target|sm_)|"
                        r"supported only (?:on|in|for)|PTX \.version|not supported in \.version|"
                        r"only supported on|is not available on", re.I)


def assemble(texts, head, tail, arch, tmp, tag):
    """What ptxas says of each text: None if it accepts the line, else its first message.
    The lines are assembled together; the lines with errors are taken out and the rest is
    assembled again, until nothing is reported."""
    result = {}
    alive = list(range(len(texts)))
    path = os.path.join(tmp, f"{tag}.ptx")

    def run(idx):
        with open(path, "w") as f:
            f.write("\n".join(head + ["  " + texts[i] for i in idx] + tail) + "\n")
        p = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch=sm_{arch}", "-o", os.devnull, path],
                           capture_output=True, text=True, timeout=600)
        errs, other = {}, []
        for l in (p.stdout + p.stderr).split("\n"):
            m = re.search(r"ptxas (.+?), line (\d+); (?:error|fatal)\s*: (.*)", l)
            if not m:
                continue
            if m.group(1) != path:
                # A message about code that is not the file's: `ptxas` expands some
                # instructions (the video instructions) into built-in code and reports an
                # operand it cannot take as an error of `<builtin>`, with a line number of
                # that code. It says nothing of which line of the file it was.
                other.append(f"{m.group(3).strip()} (in {m.group(1)})")
                continue
            k = int(m.group(2)) - len(head) - 1
            if 0 <= k < len(idx):
                errs.setdefault(idx[k], m.group(3).strip())
        return p.returncode, errs, other, (p.stdout + p.stderr)

    def settle(idx):
        while idx:
            code, errs, other, out = run(idx)
            if code == 0:
                return
            if errs:
                result.update(errs)
                idx = [i for i in idx if i not in errs]
                continue
            # A failure that names no line of the file: halve.
            if len(idx) == 1:
                msg = other or [l for l in out.split("\n") if l.strip()]
                result[idx[0]] = (msg[0] if msg else "ptxas fails")[:200]
                return
            settle(idx[:len(idx) // 2]); settle(idx[len(idx) // 2:])
            return

    settle(alive)
    return [result.get(i) for i in range(len(texts))]


def run_ptxas(texts, version, arch):
    head, tail = header(version, arch)
    tmp = tempfile.mkdtemp()
    size = 800
    chunks = [texts[i:i + size] for i in range(0, len(texts), size)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(16, os.cpu_count() or 4)) as ex:
        parts = list(ex.map(lambda kc: assemble(kc[1], head, tail, arch, tmp, f"c{kc[0]}"),
                            enumerate(chunks)))
    return [x for part in parts for x in part]


GENERIC = re.compile(r": not defined yet$")


def kind_of(model, msg):
    """None for agreement, else the kind of the disagreement."""
    v = model[0]
    if msg is None:
        if v in ("ok", "unsupported"): return None
        if v == "unavailable": return "target"
        return "model refuses"
    if TARGET_MSG.search(msg):
        # ptxas reports a feature the target lacks before it looks at the rest of the
        # instruction, so this message does not say that the form is PTX.
        return "target" if v == "ok" else None
    if v in ("invalid", "unknown", "link"): return None
    if v == "unsupported": return "model does not say invalid"
    return "model accepts"


ALLOWED = {"STRICTER": {"model refuses"}, "NEWER": {"model accepts", "model does not say invalid", "target"},
           "COARSE": {"model does not say invalid", "model accepts"}, "TARGET": {"target"},
           "DEVICE": set(), "PART": {"model does not say invalid"}, "SPEC": {"spec"}}


def read_marks(path):
    marks = []
    if path and os.path.exists(path):
        for n, line in enumerate(open(path), 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) < 3 or parts[0] not in ALLOWED:
                sys.exit(f"{path}:{n}: a mark is MARK<tab>expression<tab>reason, MARK one of "
                         + ", ".join(ALLOWED))
            marks.append({"mark": parts[0], "re": re.compile(parts[1]), "reason": parts[2],
                          "used": 0, "line": n})
    return marks


def marked(marks, kind, text):
    for m in marks:
        if kind in ALLOWED[m["mark"]] and m["re"].search(text):
            m["used"] += 1
            return True
    return False


def main():
    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("section")
    ap.add_argument("--closing", action="store_true")
    ap.add_argument("--budget", type=int, default=60000)
    ap.add_argument("--marks")
    ap.add_argument("--version", default="9.2")
    ap.add_argument("--arch", default="120")
    ap.add_argument("--examples", type=int, default=3)
    ap.add_argument("--dump")
    a = ap.parse_args()

    forms, unread = spec.forms(a.section)
    if not forms:
        sys.exit(f"section {a.section} gives no forms")
    per = 160
    spell = stride_sample(forms, max(40, a.budget // per))
    # A section with few forms gets more operand lists for each.
    per = min(4000, max(per, a.budget // max(1, len(spell))))
    # Every word of the section in at least one form that is tried.
    have = {w for f in spell for w in f["mods"]}
    for f in forms:
        if any(w not in have for w in f["mods"]):
            spell.append(f); have.update(f["mods"])
    vocab = sorted({w for f in forms for w in f["mods"]} | set(COMMON))

    cands, origin = [], []      # origin: (index of the spec form or None)
    constants = manifest_constants(a.section)
    for k, f in enumerate(spell):
        for ops in shapes(f, per, constants):
            cands.append(candidate(f["opcode"], f["mods"], ops)); origin.append(k)
    cands_spec = len(cands)
    model = run_model(cands, a.version, a.arch)
    ptxas = run_ptxas([m[2] for m in model], a.version, a.arch)

    # Forms near those of the spec, with the first operands ptxas took for the form (or
    # that the model took, or the first tried).
    best = {}
    for i, k in enumerate(origin):
        rank = 0 if ptxas[i] is None else 1 if model[i][0] in ("ok", "unavailable") else 2
        if k not in best or rank < best[k][0]:
            best[k] = (rank, cands[i].split("\t")[2])
    spec_spellings = {(f["opcode"], tuple(f["mods"])) for f in forms}
    near = []
    for k, f in stride_sample(list(enumerate(spell)), 400):
        ops = best[k][1].split(" ") if best[k][1] else []
        mods = f["mods"]
        muts = [mods[:i] + mods[i + 1:] for i in range(len(mods))]
        muts += [mods[:i] + [mods[i + 1], mods[i]] + mods[i + 2:] for i in range(len(mods) - 1)]
        muts += [mods[:i] + [w] + mods[i:] for i in range(len(mods) + 1) for w in vocab]
        for m in muts:
            if (f["opcode"], tuple(m)) not in spec_spellings:
                near.append(candidate(f["opcode"], m, ops))
    near = list(dict.fromkeys(near))
    near_all = len(near)
    near = stride_sample(near, max(4000, a.budget // 3))
    sampled = len(spell) < len(forms) or len(near) < near_all
    model2 = run_model(near, a.version, a.arch) if near else []
    ptxas2 = run_ptxas([m[2] for m in model2], a.version, a.arch) if near else []

    marks = read_marks(a.marks)
    groups = collections.OrderedDict()
    fails = 0
    allrows = list(zip(model, ptxas)) + list(zip(model2, ptxas2))
    for (v, msg) in allrows:
        kind = kind_of(v, msg)
        if kind is None or marked(marks, kind, v[2]):
            continue
        fails += 1
        key = (kind, v[0] + (": " + v[1] if v[1] else ""), "accepts" if msg is None else msg)
        groups.setdefault(key, []).append(v[2])

    # The forms of the spec, counted.
    state = {}
    for i, k in enumerate(origin):
        v = model[i]
        s = 3 if v[0] in ("ok", "unavailable") else \
            2 if v[0] == "unsupported" and not GENERIC.search(v[1]) else \
            1 if v[0] == "unsupported" else 0
        state[k] = max(state.get(k, 0), s)
    count = collections.Counter(state.values())
    not_ptx = [k for k, s in state.items() if s == 0]
    undefined = [k for k, s in state.items() if s == 1]
    text_of = lambda k: ".".join([spell[k]["opcode"]] + spell[k]["mods"])
    spec_fail = [k for k in not_ptx if not marked(marks, "spec", text_of(k))]

    print(f"section {a.section}: {len(forms)} forms of the spec, {len(spell)} tried, "
          f"{cands_spec} with operands, {len(near)} near them; PTX {a.version}, sm_{a.arch}")
    if unread:
        print(f"  {len(unread)} lines of the syntax blocks were not read (prose, or a shape "
              f"spec.py does not know):")
        for u in unread[:5]:
            print(f"      {u[:110]}")
    acc = sum(1 for _, m in allrows if m is None)
    print(f"  ptxas accepts {acc} of {len(allrows)} candidates")
    print(f"  forms of the spec: {count[3]} defined, {count[2]} refused by name, "
          f"{count[1]} not defined yet, {count[0]} not PTX for the decoder")
    for k in spec_fail[:12]:
        print(f"      not PTX for the decoder, unmarked: {text_of(k)}")
    if len(spec_fail) > 12:
        print(f"      ... and {len(spec_fail) - 12} more")
    if a.closing:
        for k in undefined[:12]:
            print(f"      not defined yet: {text_of(k)}")
    print(f"  disagreements with ptxas, unmarked: {fails}")
    for (kind, mv, pv), texts in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f"    {len(texts):6d}  {kind}: model {mv[:90]} | ptxas {pv[:90]}")
        for t in texts[:a.examples]:
            print(f"              {t}")
    stale = [m for m in marks if m["used"] == 0]
    for m in stale:
        print(f"  mark of line {m['line']} covers nothing: {m['mark']} {m['re'].pattern}")
    if sampled and stale:
        # What a sample leaves out, a mark cannot cover: then this is no error.
        print("  (the forms were sampled, so a mark that covers nothing is not counted)")
        stale = []
    if a.dump:
        with open(a.dump, "w") as f:
            for (v, msg) in allrows:
                f.write(f"{kind_of(v, msg) or 'agree'}\t{v[0]}\t{v[1]}\t{msg or ''}\t{v[2]}\n")
    bad = fails or spec_fail or stale or (a.closing and undefined)
    print("FAIL" if bad else "ok")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
