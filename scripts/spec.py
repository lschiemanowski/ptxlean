#!/usr/bin/env python3
"""Reads sections of the PTX ISA specification (`spec/ptx-isa-9.5.html`, fetched by
`scripts/fetch-spec.sh`).

  spec.py text SECTION      the text of a section, without its subsections
  spec.py syntax SECTION    the syntax blocks of an instruction section
  spec.py forms SECTION     the forms the syntax blocks give, expanded, as JSON
  spec.py sections          every numbered section of chapter 9.7, with its title

A section is named by its number, `9.7.1.1`.

**The forms of a section.** An instruction section gives its syntax as lines like

    add{.sat}.type2  d, a, b;
    .type2 = { .u32, .u16x2, .u8x4, .s32, .s16x2, .s8x4 };

`forms` expands them: an option in braces is there or not, and a word that a line of the
block defines stands for each of its members, also where it stands for the opcode
(`vop = { vadd, vsub, ... }`). A form is the opcode, the modifiers in
order, and for each operand whether it is a value, a pair (`d|p`), an address in brackets
or a list in braces, and whether it can be left out. This is what the unit of the section has to
define or refuse by name (`docs/protocol.md`), and what `scripts/sweep.py` compares with
`ptxas`.

The expansion reads the blocks as text and knows nothing of PTX, so it can be wrong where
the spec is loose: a word that looks like a modifier and stands for something the block
does not define is taken as a modifier. Such a form is refused by `ptxas` and by a
decoder alike, and is marked in the marks file of the unit.
"""
import html, itertools, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SPEC = os.path.join(HERE, "..", "spec", "ptx-isa-9.5.html")

_cache = None


def sections():
    """The numbered sections, in order: (number, title, html of the section up to the next
    numbered heading)."""
    global _cache
    if _cache is not None:
        return _cache
    if not os.path.exists(SPEC):
        sys.exit("spec/ptx-isa-9.5.html is missing: run scripts/fetch-spec.sh")
    h = open(SPEC, encoding="utf-8").read()
    heads = list(re.finditer(
        r'<h[1-6]>\s*<span class="section-number">([0-9.]+?)\. </span>(.*?)</h[1-6]>', h, flags=re.S))
    out = []
    for k, m in enumerate(heads):
        end = heads[k + 1].start() if k + 1 < len(heads) else len(h)
        title = strip_tags(m.group(2)).strip()
        out.append((m.group(1), title, h[m.end():end]))
    _cache = out
    return out


def strip_tags(s):
    return html.unescape(re.sub(r"<[^>]+>", "", s))


def section(number):
    for n, title, body in sections():
        if n == number:
            return title, body
    sys.exit(f"no section {number} in the spec")


def blocks(body):
    """The section as a list of (kind, text): 'rubric', 'pre', 'p'."""
    out = []
    pos = 0
    for m in re.finditer(r'<pre>(.*?)</pre>|<p class="rubric">(.*?)</p>', body, flags=re.S):
        between = strip_tags(body[pos:m.start()])
        between = "\n".join(l.strip() for l in between.split("\n") if l.strip())
        if between:
            out.append(("p", between))
        if m.group(1) is not None:
            out.append(("pre", strip_tags(m.group(1)).strip("\n")))
        else:
            out.append(("rubric", strip_tags(m.group(2)).strip()))
        pos = m.end()
    rest = "\n".join(l.strip() for l in strip_tags(body[pos:]).split("\n") if l.strip())
    if rest:
        out.append(("p", rest))
    return out


def text(number):
    title, body = section(number)
    lines = [f"{number}. {title}", ""]
    for kind, t in blocks(body):
        if kind == "rubric":
            lines += ["", f"## {t}", ""]
        elif kind == "pre":
            lines += ["```", t, "```"]
        else:
            lines.append(t)
    return "\n".join(lines) + "\n"


AFTER_SYNTAX = {"Description", "Semantics", "Notes", "Examples", "PTX ISA Notes",
                "Target ISA Notes", "Operands", "Example"}


def syntax(number):
    """The `pre` blocks under the rubric "Syntax"."""
    _, body = section(number)
    out, on = [], False
    for kind, t in blocks(body):
        if kind == "rubric":
            if t == "Syntax":
                on = True
            elif t in AFTER_SYNTAX:
                on = False
        elif kind == "pre" and on:
            out.append(t)
    return out


# --- expanding the syntax blocks -------------------------------------------------------

DEF = re.compile(r"^\s*((?:(?:\.|::)?[A-Za-z_][\w:]*\s*=\s*)+)\{")


def indent(line):
    return len(line) - len(line.lstrip())


def split_block(block):
    """Form lines and definitions of a block, in groups: a run of form lines with the
    definitions that follow it. A form or a definition can run over several lines: the
    lines that follow are indented, or the braces of a definition are still open."""
    raws = [l.split("//")[0].rstrip() for l in block.split("\n")]
    raws = [l for l in raws if l.strip()]
    base = min((indent(l) for l in raws), default=0)
    logical, cur, depth = [], None, 0
    for line in raws:
        if cur is not None:
            cur += " " + line.strip()
            depth += line.count("{") - line.count("}")
            if depth <= 0:
                logical.append(("def", cur)); cur = None
        elif DEF.match(line):
            depth = line.count("{") - line.count("}")
            if depth <= 0:
                logical.append(("def", line))
            else:
                cur = line
        elif indent(line) > base and logical and logical[-1][0] == "form" \
                and not logical[-1][1].rstrip().endswith(";"):
            prev = logical[-1][1]
            # A head that goes on (`.sem.sco.b128`) joins without a space.
            glue = "" if line.strip()[0] in ".{" and " " not in prev.strip() else " "
            logical[-1] = ("form", prev + glue + line.strip())
        else:
            logical.append(("form", line.strip()))
    if cur is not None:
        logical.append(("def", cur))
    groups, forms, defs, seen_def = [], [], {}, False
    for kind, line in logical:
        if kind == "form":
            if seen_def:
                groups.append((forms, defs)); forms, defs, seen_def = [], {}, False
            forms.append(line)
        else:
            seen_def = True
            m = DEF.match(line)
            inner = line[m.end():]
            inner = inner[:inner.rfind("}")] if "}" in inner else inner
            for name in re.findall(r"(?:\.|::)?[A-Za-z_][\w:]*", m.group(1)):
                key = name if name.startswith((".", "::")) else "." + name
                defs[key] = members(inner)
                # A name written without a dot can stand for the opcode:
                # `vop = { vadd, vsub, vabsdiff, vmin, vmax };` (9.7.20.1.1).
                if not name.startswith((".", "::")):
                    defs["=" + name] = members(inner)
    groups.append((forms, defs))
    return [g for g in groups if g[0] or g[1]]


def top_split(s, sep=","):
    out, cur, depth = [], "", 0
    for c in s:
        if c in "{[(":
            depth += 1
        elif c in "}])":
            depth -= 1
        if c == sep and depth == 0:
            out.append(cur); cur = ""
        else:
            cur += c
    out.append(cur)
    return [x.strip() for x in out]


def members(inner):
    """The members of a definition: `.a, b, .c{::x, ::y}` gives a, b, c, c::x, c::y."""
    out = []
    for item in top_split(inner):
        if not item:
            continue
        if item.startswith("::"):
            out.append(item)
            continue
        m = re.match(r"^\.?([\w:]+)\s*(\{(.*)\})?$", item)
        if not m:
            out.append(item.lstrip("."))
            continue
        out.append(m.group(1))
        if m.group(3) is not None:
            for suf in top_split(m.group(3)):
                if suf:
                    out.append(m.group(1) + suf)
    return out


def normal_head(head):
    """Repairs of what the spec writes loosely: `.{relu}` for `{.relu}`, `{.abs.}`."""
    head = re.sub(r"\.\{([\w:]+)\}", r"{.\1}", head)
    head = re.sub(r"\.\}", "}", head)
    return head


def parse_head(head):
    """`ld{.weak}{.ss}.type` as the opcode and a list of segments:
    ('word', w, suffixes)   a word, or a word the block defines; with `{::a, ::b}` after it,
                            the word alone or with one of the suffixes;
    ('opt', [segments])     `{.a.b}`: there or not;
    ('alt', [words], opt)   `{.a,.b}`: one of them, or none; `.{a,b}`: one of them."""
    head = normal_head(head)
    m = re.match(r"^[A-Za-z_]\w*", head)
    if not m:
        return None
    opcode, rest = m.group(0), head[m.end():]
    segs, i = [], 0
    while i < len(rest):
        if rest[i] == "." and rest[i + 1:i + 2] == "{":
            j = rest.find("}", i)
            if j < 0:
                return None
            segs.append(("alt", [w.strip().lstrip(".") for w in rest[i + 2:j].split(",")], False))
            i = j + 1
        elif rest[i] == ".":
            m = re.match(r"\.([\w:]+)", rest[i:])
            if not m:
                return None
            i2 = i + m.end()
            sufs = None
            if rest[i2:i2 + 3] == "{::":
                j = rest.index("}", i2)
                sufs = [x for x in top_split(rest[i2 + 1:j]) if x]
                i2 = j + 1
            segs.append(("word", m.group(1), sufs)); i = i2
        elif rest[i] == "{":
            depth, j = 0, i
            while j < len(rest):
                if rest[j] == "{": depth += 1
                if rest[j] == "}":
                    depth -= 1
                    if depth == 0: break
                j += 1
            if j >= len(rest):
                return None
            inner = rest[i + 1:j]
            if "," in inner and "{" not in inner:
                segs.append(("alt", [w.strip().lstrip(".") for w in inner.split(",")], True))
            else:
                sub = parse_head("x" + inner)
                if sub is None:
                    return None
                segs.append(("opt", sub[1]))
            i = j + 1
        else:
            return None
    return opcode, segs


def word_choices(w, sufs, defs):
    alts = defs.get("." + w)
    base = alts if alts is not None else [w]
    # A suffix the block defines: `get_first_ctaid::dimension`.
    out = []
    for b in base:
        hit = [k for k in defs if k.startswith("::") and b.endswith(k)]
        if hit:
            out += [b[:-len(hit[0])] + x for x in defs[hit[0]]]
        else:
            out.append(b)
    c = [[b] for b in out]
    if sufs:
        c = c + [[b + suf] for b in out for suf in sufs]
    return c


def expand(segs, defs, limit=20000):
    """Every list of modifiers the segments give."""
    choices = []
    for s in segs:
        if s[0] == "opt":
            choices.append([[]] + expand(s[1], defs, limit))
        elif s[0] == "alt":
            c = []
            for w in s[1]:
                c += word_choices(w, None, defs)
            choices.append(([[]] if s[2] else []) + c)
        else:
            choices.append(word_choices(s[1], s[2], defs))
    total = 1
    for c in choices:
        total *= len(c)
    if total > limit:
        return sampled(choices, limit)
    return [sum(combo, []) for combo in itertools.product(*choices)]


def sampled(choices, limit):
    """A sample of a product that is too large, the same on every run: each choice of
    each position occurs, the rest by a fixed stride."""
    out, seen = [], set()
    total = 1
    for c in choices:
        total *= len(c)
    stride = max(1, total // limit) | 1
    k = 0
    while len(out) < limit and k < total:
        idx, n = [], k
        for c in reversed(choices):
            idx.append(n % len(c)); n //= len(c)
        combo = tuple(tuple(c[i]) for c, i in zip(choices, reversed(idx)))
        if combo not in seen:
            seen.add(combo); out.append(sum((list(x) for x in combo), []))
        k += stride
    return out


def parse_operands(s):
    """The operands of a form line: for each, its kind and whether it is optional."""
    s = s.strip().rstrip(";").strip()
    if not s:
        return []
    # `d, a{, b}`: an optional operand is written with its comma inside the braces.
    s = re.sub(r"\{\s*,\s*([^{}]*)\}", r", ?\1", s)
    out = []
    for item in top_split(s):
        if not item:
            continue
        opt = item.startswith("?")
        item = item.lstrip("?").strip()
        if item.startswith("["):
            kind = "mem"
        elif re.match(r"^\w+\|\w+$", item):
            kind = "pair"           # `d|p`: a register and a predicate register
        elif re.match(r"^\w+\[\|\w+\]$", item):
            kind = "optpair"        # `p[|q]`: a register, or a pair
        elif item.startswith("{") and "," in item:
            kind = f"vec{len(top_split(item[1:item.rfind('}')]))}"
        elif item.startswith("("):
            kind = "list"
        else:
            kind = "val"
        out.append({"kind": kind, "optional": opt, "text": item})
    return out


def forms(number, limit=20000):
    """The forms of a section: a list of {opcode, mods, operands, line}, and the lines
    that could not be read."""
    out, unread = [], []
    all_defs = {}
    groups = []
    for block in syntax(number):
        for g in split_block(block):
            groups.append(g)
            for k, v in g[1].items():
                all_defs.setdefault(k, v)
    for i, (lines, defs) in enumerate(groups):
        # A word the group does not define may be defined by a later group, or anywhere
        # in the section.
        scope = dict(all_defs)
        for later in reversed(groups[i:]):
            scope.update(later[1])
        scope.update(defs)
        for line in lines:
            body = re.sub(r"^@\w+\s+", "", line)          # `@p bra tgt;`
            body = re.sub(r"\.\s+(?=\w)", ".", body)     # `{.x}. vec_16_bit`
            m = re.match(r"^([^\s;]+)\s*(.*)$", body)
            parsed = parse_head(m.group(1)) if m else None
            if parsed is None:
                unread.append(line)
                continue
            opcode, segs = parsed
            ops = parse_operands(m.group(2).split(";")[0])
            # An opcode the block defines stands for each of its members.
            opcodes = scope.get("=" + opcode, [opcode])
            for mods in expand(segs, scope, limit):
                for o in opcodes:
                    out.append({"opcode": o, "mods": mods, "operands": ops, "line": line})
    # The same form can come from two lines.
    seen, uniq = set(), []
    for f in out:
        key = (f["opcode"], tuple(f["mods"]), json.dumps(f["operands"]))
        if key not in seen:
            seen.add(key); uniq.append(f)
    return uniq, unread


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    cmd = sys.argv[1]
    if cmd == "sections":
        for n, title, _ in sections():
            if n.startswith("9.7."):
                print(f"{n}\t{title}")
    elif cmd == "text":
        sys.stdout.write(text(sys.argv[2]))
    elif cmd == "syntax":
        print("\n\n".join(syntax(sys.argv[2])))
    elif cmd == "forms":
        fs, unread = forms(sys.argv[2])
        json.dump({"forms": fs, "unread": unread}, sys.stdout, indent=1)
        print()
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
