#!/usr/bin/env python3
"""`isspacep` on the device (PTX ISA 9.7.10.22).

"Write predicate register `p` with 1 if generic address `a` falls within the specified
state space window and with 0 otherwise." This runs kernels with `isspacep` on the local
GPU, the module assembled by `ptxas -O0`, and compares what comes out with what the
section says, read here in Python, and not with the model. The kernels whose names begin
with `model:` are computed by the model too, in `Tests/Instructions/Isspacep.lean`, under
the same names, on a layout with the windows of this device (below).

**The answer of one address.** For an address, each of the eight spellings is asked, in
this order, and the answers are packed into one word, bit `i` for spelling `i`:

  0 `.const`  1 `.global`  2 `.local`  3 `.shared`  4 `.shared::cta`  5 `.shared::cluster`
  6 `.param`  7 `.param::entry`

(a kernel asks only some of them where it says so). What the section says, by the class of
the address (6.4.1.1, 5.1.6, 5.1.7 and the section):

* in the `.const` window: `.const` only;
* in the `.local` window: `.local` only;
* in the shared memory of the CTA: `.shared`, `.shared::cta` and `.shared::cluster`;
* in that of another CTA of the cluster: `.shared::cluster` only;
* in the window of the kernel parameters: `.param`, `.param::entry` and `.global` ("as
  `.param` window is contained within the `.global` window");
* anywhere else, `0` included: `.global` only.

**The windows of this device**, which the model takes as its layout (where the windows are
is not the spec's: "each window is defined by a window base and a window size that is equal
to the size of the corresponding state space", 6.4.1.1): the `.const` window is the bytes
the module declares in `.const` (here `c`, 64 bytes); the `.local` window is 16 MB, from
the generic address of the local address 0; the shared window is 4 GB, cut into slices of
16 MB, the CTA of rank `r` owning the `r`-th; the window of the kernel parameters starts at
`pbuf`; all of them lie above `2^32`. These are relations the probe states and checks (the
first and last byte of each window, and the bytes just outside on both sides), never the
addresses themselves.

**What the device does where the model is silent or refuses**, each checked:

* the end of the window of the kernel parameters, checked as the device does it: `pbuf+8`,
  one byte past the only parameter, is in it on this device (`isspacep` compares with `<=`
  the end; `docs/deviations.md`, the observations that change nothing in the model); the
  model's layout has the window as the 8 bytes of the parameter, so the kernels do not ask
  it;
* `docs/deviations.md`, D32: `.shared::cluster` of an address of the shared window
  outside the shared memory of the cluster's CTAs is 1 (the section: 0);
* D33: a `.u32` source with `.const`, `.global` and `.param`: the device compares the 32
  bits with the low 32 bits of the window of `.const` and `.param`.

  isspacep.py            compare with the section; exit status 1 on a difference
  isspacep.py --record   also print the values of every kernel
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
M64 = 2 ** 64
MB16 = 2 ** 24
SLOTS = 128
SIZE = 64 + 8 * SLOTS * 2

SPACES = ["const", "global", "local", "shared", "shared::cta", "shared::cluster", "param",
          "param::entry"]
ALL = list(range(8))
SHARED = [1, 3, 4, 5]          # .global and the three shared spellings
LOCAL_SHARED = [2, 3, 4, 5]    # the spellings a .u32 source is defined for

HEAD = """.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64];
.const .align 16 .b8 c[64] = {1, 2, 3};
.shared .align 16 .b8 s[64];
.visible .entry k(.param .u64 pbuf) {
 .local .align 16 .b8 l[64];
 .reg .u64 %%buf, %%a, %%b, %%o, %%m, %%x, %%z, %%res;
 .reg .b64 %%bd;
 .reg .s64 %%sd;
 .reg .v2 .u64 %%vd;
 .reg .u32 %%rk, %%r;
 .reg .s32 %%sr;
 .reg .pred %%p, %%t, %%f;
 ld.param.u64 %%buf, [pbuf];
 mov.u32 %%rk, %%cluster_ctarank;
 cvt.u64.u32 %%res, %%rk;
 mul.lo.u64 %%res, %%res, %d;
 add.u64 %%res, %%res, %%buf;
 add.u64 %%res, %%res, 64;
 setp.ne.u64 %%t, %%buf, 0;
 setp.eq.u64 %%f, %%buf, 0;
 mov.u64 %%z, 0;
""" % (8 * SLOTS)
TAIL = " ret;\n}\n"


def out(i, reg):
    """Store a register to result slot `i` of the CTA."""
    return f" st.global.u64 [%res+{8 * i}], {reg};\n"


def mask(src, spells=ALL):
    """The answers of the spellings `spells` for the address in `src`, packed into `%m`."""
    return " mov.u64 %m, 0;\n" + "".join(
        f" isspacep.{SPACES[i]} %p, {src};\n selp.u64 %x, {1 << i}, 0, %p;\n or.b64 %m, %m, %x;\n"
        for i in spells)


def bits(names):
    return sum(1 << SPACES.index(n) for n in names)


CONST, GLOBAL, LOCAL = bits(["const"]), bits(["global"]), bits(["local"])
OWN = bits(["shared", "shared::cta", "shared::cluster"])
OTHER = bits(["shared::cluster"])
PARAM = bits(["global", "param", "param::entry"])


def only(m, spells):
    return m & sum(1 << i for i in spells)


# The addresses of one CTA, each with how it is formed, the spellings asked, and its class.
# `%a` holds the address. The first byte of the CTA's shared memory is the generic address
# of `s` with the low 24 bits cleared (its slice is 16 MB, and the window starts at a
# multiple of 16 MB).
SLICE = " cvta.shared.u64 %a, s;\n and.b64 %a, %a, -16777216;\n"
LOCAL0 = " cvta.local.u64 %a, %z;\n"
ADDRESSES = [
    ("0", " mov.u64 %a, 0;\n", ALL, GLOBAL),
    ("c", " cvta.const.u64 %a, c;\n", ALL, CONST),
    ("c+63", " cvta.const.u64 %a, c+63;\n", ALL, CONST),
    ("c-1", " cvta.const.u64 %a, c;\n add.u64 %a, %a, -1;\n", ALL, GLOBAL),
    ("c+64", " cvta.const.u64 %a, c;\n add.u64 %a, %a, 64;\n", ALL, GLOBAL),
    ("g", " cvta.global.u64 %a, g;\n", ALL, GLOBAL),
    ("g+63", " cvta.global.u64 %a, g+63;\n", ALL, GLOBAL),
    ("the host pointer", " mov.u64 %a, %buf;\n", ALL, GLOBAL),
    ("the local window, first byte", LOCAL0, ALL, LOCAL),
    ("the local window, last byte", LOCAL0 + " add.u64 %a, %a, 16777215;\n", ALL, LOCAL),
    ("the local window, one byte before", LOCAL0 + " add.u64 %a, %a, -1;\n", ALL, GLOBAL),
    ("the local window, one byte past", LOCAL0 + " add.u64 %a, %a, 16777216;\n", ALL, GLOBAL),
    ("l", " cvta.local.u64 %a, l;\n", ALL, LOCAL),
    ("l+63", " cvta.local.u64 %a, l+63;\n", ALL, LOCAL),
    ("the CTA's shared memory, first byte", SLICE, ALL, OWN),
    ("the CTA's shared memory, last byte", SLICE + " add.u64 %a, %a, 16777215;\n", ALL, OWN),
    ("the shared window, one byte before", SLICE + " add.u64 %a, %a, -1;\n", ALL, GLOBAL),
    # the next slice, in a launch without a cluster: not the CTA's (`.shared::cluster` of
    # it is D32, checked below)
    ("the next slice, first byte", SLICE + " add.u64 %a, %a, 16777216;\n",
     [i for i in ALL if i != 5], 0),
    ("the shared window, one byte past", SLICE + " add.u64 %a, %a, 4294967296;\n", ALL, GLOBAL),
    ("s", " cvta.shared.u64 %a, s;\n", ALL, OWN),
    ("s+63", " cvta.shared.u64 %a, s+63;\n", ALL, OWN),
    ("pbuf", " cvta.param.u64 %a, pbuf;\n", ALL, PARAM),
    ("pbuf+7", " cvta.param.u64 %a, pbuf+7;\n", ALL, PARAM),
    ("pbuf-1", " cvta.param.u64 %a, pbuf;\n add.u64 %a, %a, -1;\n", ALL, GLOBAL),
    ("pbuf+9", " cvta.param.u64 %a, pbuf;\n add.u64 %a, %a, 9;\n", ALL, GLOBAL),
    # the byte after `s`: in the CTA's slice, in no declared variable
    ("s+64", " cvta.shared.u64 %a, s;\n add.u64 %a, %a, 64;\n", ALL, OWN),
]


def windows_kernel():
    return "".join(code + mask("%a", spells) + out(i, "%m")
                   for i, (_, code, spells, _) in enumerate(ADDRESSES))


def windows_check(v):
    return [(f"{name}: {SPACES_OF(only(want, spells))}", v[i] == only(want, spells))
            for i, (name, _, spells, want) in enumerate(ADDRESSES)]


def SPACES_OF(m):
    names = [SPACES[i] for i in ALL if m >> i & 1]
    return "true for " + ", ".join(names) if names else "false for every spelling asked"


# Other source registers: `.b64`, `.s64`, a component of a `.v2 .u64` register.
OPERANDS = (" cvta.shared.u64 %bd, s;\n" + mask("%bd") + out(0, "%m") +
            " cvta.param.u64 %sd, pbuf;\n" + mask("%sd") + out(1, "%m") +
            " cvta.local.u64 %a, l;\n mov.u64 %vd.x, 0;\n mov.u64 %vd.y, %a;\n" +
            mask("%vd.y") + out(2, "%m") + mask("%vd.x") + out(3, "%m"))


def operands_check(v):
    return [("a .b64 register with the generic address of s", v[0] == OWN),
            ("a .s64 register with that of pbuf", v[1] == PARAM),
            ("a component of a .v2 .u64 register with that of l", v[2] == LOCAL),
            ("the other component, 0", v[3] == GLOBAL)]


# An integer constant as the source, read as a generic address of 64 bits: 0 and 4096, in
# no window. Other constants are checked by the model only.
CONSTANTS = mask("0") + out(0, "%m") + mask("4096") + out(1, "%m")


def constants_check(v):
    return [("the constant 0: true for .global only", v[0] == GLOBAL),
            ("the constant 4096: true for .global only", v[1] == GLOBAL)]


# A `.u32` source, for the spellings it is defined for (the local and shared ones): the
# low 32 bits of the generic addresses of the variables, and 0, 1 and 2^32 - 1. The
# section zero-extends (6.4.1), and every window lies above 2^32: false for each.
U32 = [("the low 32 bits of the generic address of l", " cvta.local.u64 %a, l;\n cvt.u32.u64 %r, %a;\n"),
       ("of s", " cvta.shared.u64 %a, s;\n cvt.u32.u64 %r, %a;\n"),
       ("of c", " cvta.const.u64 %a, c;\n cvt.u32.u64 %r, %a;\n"),
       ("of pbuf", " cvta.param.u64 %a, pbuf;\n cvt.u32.u64 %r, %a;\n"),
       ("0", " mov.u32 %r, 0;\n"), ("1", " mov.u32 %r, 1;\n"),
       ("2^32 - 1", " mov.u32 %r, 4294967295;\n")]
U32_KERNEL = ("".join(code + mask("%r", LOCAL_SHARED) + out(i, "%m") for i, (_, code) in enumerate(U32)) +
              " cvta.shared.u64 %a, s;\n cvt.u32.u64 %r, %a;\n mov.b32 %sr, %r;\n" +
              mask("%sr", LOCAL_SHARED) + out(len(U32), "%m"))


def u32_check(v):
    return ([(f".u32: {name}: false for .local and the shared spellings", v[i] == 0)
             for i, (name, _) in enumerate(U32)] +
            [(".s32 with the low 32 bits of the generic address of s: false", v[len(U32)] == 0)])


# Guards. For each spelling, an address inside its window and one outside, each with the
# destination first set to the complement of the answer. The bits of the word of one case:
#  0  `@%t`  (holds)              1  `@%f`  (does not hold)
#  2  `@!%f` (holds)              3  `@!%t` (does not hold)
#  4  `@%p isspacep %p` with %p false (does not hold)
#  5  `@%p isspacep %p` with %p true  (holds)
#  6  `@!%p isspacep %p` with %p true (does not hold)
#  7  `@!%p isspacep %p` with %p false (holds)
# Under a guard that holds the destination gets the answer, under one that does not it
# keeps its value. A self-guarded case that does not hold shows a write only where the
# answer is the complement of the guard: `@%p` with %p false where the answer is 1, `@!%p`
# with %p true where it is 0; the other one of the two cannot show it.
INSIDE = {"const": " cvta.const.u64 %a, c;\n", "global": " cvta.global.u64 %a, g;\n",
          "local": " cvta.local.u64 %a, l;\n", "shared": " cvta.shared.u64 %a, s;\n",
          "shared::cta": " cvta.shared.u64 %a, s;\n", "shared::cluster": " cvta.shared.u64 %a, s;\n",
          "param": " cvta.param.u64 %a, pbuf;\n", "param::entry": " cvta.param.u64 %a, pbuf;\n"}
OUTSIDE = {sp: " cvta.global.u64 %a, g;\n" for sp in SPACES}
OUTSIDE["global"] = " cvta.const.u64 %a, c;\n"
GUARD_CASES = [(sp, inside) for sp in SPACES for inside in (True, False)]


def setp(value):
    return f" setp.{'ne' if value else 'eq'}.u64 %p, %buf, 0;\n"


def bit(k):
    return f" selp.u64 %x, {1 << k}, 0, %p;\n or.b64 %m, %m, %x;\n"


def guard_case(sp, inside):
    e = inside
    code = (INSIDE if inside else OUTSIDE)[sp] + " mov.u64 %m, 0;\n"
    for k, g in enumerate(["@%t", "@%f", "@!%f", "@!%t"]):
        code += setp(not e) + f" {g} isspacep.{sp} %p, %a;\n" + bit(k)
    for k, (g, start) in enumerate([("@%p", False), ("@%p", True), ("@!%p", True), ("@!%p", False)]):
        code += setp(start) + f" {g} isspacep.{sp} %p, %a;\n" + bit(4 + k)
    return code


GUARDS = "".join(guard_case(sp, inside) + out(i, "%m") for i, (sp, inside) in enumerate(GUARD_CASES))


def guard_want(inside):
    e = int(inside)
    # holds: e; does not hold: the complement it was set to; self-guarded: the start value
    # where the guard does not hold
    return (e | (1 - e) << 1 | e << 2 | (1 - e) << 3 | 0 << 4 | e << 5 | 1 << 6 | e << 7)


def guards_check(v):
    res = []
    for i, (sp, inside) in enumerate(GUARD_CASES):
        res.append((f"isspacep.{sp} of an address "
                    f"{'inside' if inside else 'outside'} the window, under eight guards (the bits of the word)",
                    v[i] == guard_want(inside)))
    return res


def guards_counts():
    """The cases where a guard does not hold, and of them those where a write would show."""
    cases = visible = 0
    for _, inside in GUARD_CASES:
        e = int(inside)
        cases += 4                  # @%f, @!%t, @%p with %p false, @!%p with %p true
        visible += 2 + (e == 1) + (e == 0)
    return cases, visible


# `isspacep` beside `cvta.to`. For each spelling, of the generic addresses at the first and
# the last byte of its window (for `.global`: `g`, the host pointer and `pbuf`, whose window
# counts as global), `cvta.to` and back gives the address again: where `isspacep` is true,
# `cvta.to` converts. The words: the answer of `isspacep`, and the generic address after the
# round trip minus the address (0).
SIDE = []
for sp, firsts in [("const", ["c", "c+63"]), ("global", ["g", "%buf", "pbuf"]),
                   ("local", ["first", "last"]), ("shared", ["own first", "own last"]),
                   ("shared::cta", ["own first", "own last"]), ("shared::cluster", ["own first", "own last"]),
                   ("param", ["pbuf", "pbuf+7"]), ("param::entry", ["pbuf", "pbuf+7"])]:
    for where in firsts:
        code = {"c": " cvta.const.u64 %a, c;\n", "c+63": " cvta.const.u64 %a, c+63;\n",
                "g": " cvta.global.u64 %a, g;\n", "%buf": " mov.u64 %a, %buf;\n",
                "pbuf": " cvta.param.u64 %a, pbuf;\n", "pbuf+7": " cvta.param.u64 %a, pbuf+7;\n",
                "first": LOCAL0, "last": LOCAL0 + " add.u64 %a, %a, 16777215;\n",
                "own first": SLICE, "own last": SLICE + " add.u64 %a, %a, 16777215;\n"}[where]
        SIDE.append((sp, where, code))
SIDE_KERNEL = "".join(
    code + f" isspacep.{sp} %p, %a;\n selp.u64 %m, 1, 0, %p;\n cvta.to.{sp}.u64 %o, %a;\n"
    f" cvta.{sp}.u64 %b, %o;\n sub.u64 %b, %b, %a;\n" + out(2 * i, "%m") + out(2 * i + 1, "%b")
    for i, (sp, where, code) in enumerate(SIDE))


def side_check(v):
    return [(f"isspacep.{sp} of {where} is true, and cvta.{sp} after cvta.to.{sp} gives it back",
             v[2 * i] == 1 and v[2 * i + 1] == 0) for i, (sp, where, _) in enumerate(SIDE)]


# Two CTAs in one cluster. For each CTA: the first and last byte of its own shared memory,
# of the other's (16 MB after for rank 0, before for rank 1), `s`, the other's `s`, asked
# with `.global` and the three shared spellings.
OTHER_SLICE = (" setp.eq.u32 %p, %rk, 0;\n mov.u64 %o, -16777216;\n @%p mov.u64 %o, 16777216;\n")
CLUSTER_ADDRESSES = [
    ("own shared memory, first byte", SLICE, OWN),
    ("own shared memory, last byte", SLICE + " add.u64 %a, %a, 16777215;\n", OWN),
    ("s", " cvta.shared.u64 %a, s;\n", OWN),
    ("the other's shared memory, first byte", SLICE + OTHER_SLICE + " add.u64 %a, %a, %o;\n", OTHER),
    ("the other's shared memory, last byte",
     SLICE + OTHER_SLICE + " add.u64 %a, %a, %o;\n add.u64 %a, %a, 16777215;\n", OTHER),
    ("the other's s", " cvta.shared.u64 %a, s;\n" + OTHER_SLICE + " add.u64 %a, %a, %o;\n", OTHER),
]
CLUSTER = "".join(code + mask("%a", SHARED) + out(i, "%m")
                  for i, (_, code, _) in enumerate(CLUSTER_ADDRESSES))


def cluster_check(v):
    res = []
    for rank in range(2):
        for i, (name, _, want) in enumerate(CLUSTER_ADDRESSES):
            res.append((f"rank {rank}: {name}: {SPACES_OF(only(want, SHARED))}",
                        v[SLOTS * rank + i] == only(want, SHARED)))
    return res


# The deviations, checked: the device does what docs/deviations.md says.
D32_ONE = (SLICE + " add.u64 %a, %a, 16777216;\n" + mask("%a", [5]) + out(0, "%m") +
           SLICE + " add.u64 %a, %a, 4294967295;\n" + mask("%a", [5]) + out(1, "%m"))


def d32_one_check(v):
    return [("D32: without a cluster, .shared::cluster of the first byte of the next slice is 1 (the section: 0)", v[0] == OTHER),
            ("D32: and of the last byte of the shared window", v[1] == OTHER)]


D32_TWO = (SLICE + " setp.eq.u32 %p, %rk, 0;\n mov.u64 %o, 16777216;\n @%p mov.u64 %o, 33554432;\n"
           " add.u64 %a, %a, %o;\n" + mask("%a", SHARED) + out(0, "%m"))


def d32_two_check(v):
    return [(f"D32: rank {rank}: in a cluster of two, the first byte of the slice of rank 2 is "
             ".shared::cluster only (the section: false for every spelling)",
             v[SLOTS * rank] == only(OTHER, SHARED)) for rank in range(2)]


D33 = "".join(code + " cvt.u32.u64 %r, %a;\n" + mask("%r", [0, 1, 6, 7]) + out(i, "%m")
              for i, code in enumerate([" cvta.const.u64 %a, c;\n", " cvta.param.u64 %a, pbuf;\n"]))


def d33_check(v):
    return [("D33: .u32 with the low 32 bits of the generic address of c: .const 1 and .global 0 "
             "(the section: .global only)", v[0] == CONST),
            ("D33: of pbuf: .param, .param::entry and .global 1 (the section: .global only)",
             v[1] == PARAM)]


PARAM_END = "".join(f" cvta.param.u64 %a, pbuf;\n add.u64 %a, %a, {k};\n" + mask("%a", [1, 6, 7]) +
                    out(i, "%m") for i, k in enumerate([8, 9, 15]))


def param_end_check(v):
    return [("pbuf+8, one byte past the only parameter: true for .global, .param and "
             ".param::entry (the window reaches one byte past the parameters)", v[0] == PARAM),
            ("pbuf+9: true for .global only", v[1] == GLOBAL),
            ("pbuf+15: true for .global only", v[2] == GLOBAL)]


# name -> (body, a launch of two CTAs in a cluster, checks or None, observations or None)
TESTS = {
    "model: windows": (windows_kernel(), False, windows_check, None),
    "model: operands": (OPERANDS, False, operands_check, None),
    "model: constants": (CONSTANTS, False, constants_check, None),
    "model: u32": (U32_KERNEL, False, u32_check, None),
    "model: guards": (GUARDS, False, guards_check, None),
    "model: beside cvta.to": (SIDE_KERNEL, False, side_check, None),
    "model: cluster": (CLUSTER, True, cluster_check, None),
    "device: D32 without a cluster": (D32_ONE, False, d32_one_check, None),
    "device: D32 in a cluster of two": (D32_TWO, True, d32_two_check, None),
    "device: D33": (D33, False, d33_check, None),
    "device: the end of the parameter window": (PARAM_END, False, param_end_check, None),
}


def run(name):
    body, cluster, _, _ = TESTS[name]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    dims = (["2", "1", "1", "1", "1", "1", "2", "1", "1"] if cluster else [])
    try:
        o = subprocess.run([RUN, image, "k", "", str(SIZE)] + dims,
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        return "probe: " + (o.stdout + o.stderr).strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{2 * SLOTS}Q", data, 64))


def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    n = 0
    for name, (_, _, check, observe) in TESTS.items():
        got = run(name)
        if "--record" in sys.argv:
            print(f"{name}: {got if isinstance(got, str) else [hex(x) for x in got[:40]]}")
        if isinstance(got, str):
            print(f"FAIL  {name}: {got}"); fail = 1; continue
        for what, ok in (check(got) if check else []):
            n += 1
            if ok: print(f"ok    {name}: {what}")
            else: print(f"FAIL  {name}: {what}"); fail = 1
        for what in (observe(got) if observe else []):
            print(f"ok    {name}: {what} (an observation, not a check)")
    cases, visible = guards_counts()
    print(f"ok    guards: {len(GUARD_CASES)} words, {8 * len(GUARD_CASES)} cases, of which "
          f"{cases} under a guard that does not hold, {visible} of them showing a write if "
          f"there were one")
    print(f"{'FAIL ' if fail else 'ok   '} {n} checks, {'a difference' if fail else 'no difference'}")
    return fail


if __name__ == "__main__":
    sys.exit(main())
