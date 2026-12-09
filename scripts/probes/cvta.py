#!/usr/bin/env python3
"""`cvta` on the device (PTX ISA 9.7.10.23).

"Convert a const, Kernel Function Parameters (`.param`), global, local, or shared address to
a generic address, or vice-versa." This runs kernels with `cvta` on the local GPU, the
module assembled by `ptxas -O0`, which is the toolchain the model is of, and compares what
comes out with what the section says, read here in Python, and not with the model. The
kernels whose names begin with `model:` are computed by the model too, in
`Tests/Instructions/Cvta.lean` under the same names.

**What is compared.** The numeric value of an address is the device's: where the windows
are is not the spec's (6.4.1.1), and the model takes it as an input. So the checks are
relations between addresses, and the bytes read through them, never an address itself:

* *round trip*: for each state space, `cvta.to.space` of the generic address of a
  variable is the address of the variable in the space (what `mov` gives for it), and
  `cvta.space` of that is the generic address again;
* *the bytes*: a load through the generic address reads what a load in the state space
  reads, and what was stored there (for `.const`, the initializer; for the kernel
  parameter, the address of the host buffer);
* *offsets*: the generic address of `var+imm` is that of `var` plus `imm`, for an offset
  inside the variable, a negative one and one just past it; for the kernel parameter
  `pbuf` (8 bytes) only offsets inside it, 4 and 7, since the model converts for `.param`
  only what a program can show to be a kernel parameter address, one in the first element
  of a kernel parameter;
* *global memory*: "an address that does not fall within [the windows] maps to global
  memory" (6.4.1.1), so a global address is its generic address: `cvta.to.global` of the
  pointer the host passed is that pointer, and a load through it reads the host's bytes;
* *the width of an address in a state space*: an address in a 64-bit register is cut to
  the width of the space (6.4.1, "truncated if the register width exceeds the state space
  address width"), so `cvta.space` of the address plus `2^32` is the generic address of
  the address;
* the register forms with a component of a `.v2 .u64` register as destination and as
  source, and a guard that holds and one that does not.

**What is only observed.** Where the section says that the result is undefined
("the resulting address is undefined in cases where the generic address does not fall
within the address window of the specified state space"; with `.shared`, an address that
does not belong to the space of the sub-qualifier; with `.param`, an address that is not
a kernel parameter address, which the model also refuses where a program cannot tell:
an address of the parameter window outside `pbuf`, from a register or as `pbuf+imm`), offsets beyond 32 bits (`ptxas` takes them;
for `.global` the device adds all 64 bits, for the other spaces it cuts the offset to 32
bits, and the model has no result there, the sum being outside the window), and a guarded
write to a component of a vector register
(`docs/deviations.md`, D1), the device's result is printed as an observation and is
never a check: such a line begins with `ok` whatever it shows. The model gives these no
result.

**Clusters.** A launch of two CTAs in one cluster: each CTA stores a value of its own to
its `.shared` variable `s`, both meet at the barrier of the cluster, and each converts the
`.shared::cluster` address of the other's `s` to a generic address and back, and loads
through both. On this device the shared memory of the CTA of rank 1 is 16 MB after that
of rank 0 (`scripts/probes/cluster-shared.ptx`), which is how the kernel finds the other's
`s`; the checks do not depend on it beyond that.

  cvta.py            compare with the section; exit status 1 on a difference
  cvta.py --record   print the values of every kernel
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
M64 = 2 ** 64

# The bytes of the constant array `c`: 1, 8, 15, ...
CONST = [(7 * k + 1) % 256 for k in range(64)]
# What a kernel stores to the second word of `g`, `s` and `l` before it reads it.
STORED = {"g": 0x1122334455667788, "s": 0x0102030405060708, "l": 0x7766554433221100}
# The first 64 bytes of the host buffer: words 0x1000 + k.
HOST = b"".join(struct.pack("<Q", 0x1000 + k) for k in range(8))
SLOTS = 32
SIZE = 64 + 8 * SLOTS * 2

HEAD = """.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64];
.const .align 16 .b8 c[64] = {%s};
.shared .align 16 .b8 s[64];
.visible .entry k(.param .u64 pbuf) {
 .local .align 16 .b8 l[64];
 .reg .u64 %%buf, %%a, %%b, %%o, %%m, %%x, %%y, %%z, %%t, %%u, %%c1, %%c2, %%c3, %%oo, %%res;
 .reg .v2 .u64 %%vd;
 .reg .u32 %%rk;
 .reg .pred %%p, %%q;
 ld.param.u64 %%buf, [pbuf];
 mov.u32 %%rk, %%cluster_ctarank;
 cvt.u64.u32 %%res, %%rk;
 mul.lo.u64 %%res, %%res, %d;
 add.u64 %%res, %%res, %%buf;
 add.u64 %%res, %%res, 64;
""" % (", ".join(str(b) for b in CONST), 8 * SLOTS)
TAIL = " ret;\n}\n"


def out(i, reg):
    """Store a register to result slot `i` of the CTA."""
    return f" st.global.u64 [%res+{8 * i}], {reg};\n"


# The state spaces with a variable each, as the instruction names them: the variable, how
# `ld` and `st` name the space, and the name of `cvta`.
SPACES = [("global", "g", "global"), ("const", "c", "const"), ("local", "l", "local"),
          ("shared", "s", "shared"), ("shared::cta", "s", "shared"),
          ("shared::cluster", "s", "shared")]
# The offsets of `var+imm` tried with each variable: inside it, before it, just past it.
# `c` is the first variable of the constant bank, at its start on this device (and in the
# model's layout), so it gets 8 instead of -8.
OFFSETS = {"g": [16, -8, 64], "c": [16, 8, 64], "l": [16, -8, 64], "s": [16, -8, 64]}


def offset(var, k):
    return f"{var}+{k}"


def space_kernel(name, var, ldspace):
    """Round trip, the bytes and the offsets for a space and its variable. Results: the
    generic address `a`, the address `o` in the space, `a` again from `o`, the word at 8 in
    the space, through `a`, through `o`, and the generic addresses of the offsets."""
    body = ""
    if var in STORED:
        body += f" st.{ldspace}.u64 [{var}+8], {STORED[var]};\n"
    body += (f" cvta.{name}.u64 %a, {var};\n cvta.to.{name}.u64 %o, %a;\n"
             f" cvta.{name}.u64 %b, %o;\n"
             f" ld.{ldspace}.u64 %x, [{var}+8];\n ld.u64 %y, [%a+8];\n"
             f" ld.{ldspace}.u64 %z, [%o+8];\n" +
             "".join(f" cvta.{name}.u64 %c{i + 1}, {offset(var, k)};\n"
                     for i, k in enumerate(OFFSETS[var])))
    return body + "".join(out(i, r) for i, r in enumerate(
        ["%a", "%o", "%b", "%x", "%y", "%z", "%c1", "%c2", "%c3"]))


def space_check(var):
    want = STORED.get(var, struct.unpack_from("<Q", bytes(CONST), 8)[0])
    def check(v):
        a, o, b, x, y, z = v[:6]
        return ([("cvta.space of what cvta.to.space gives is the generic address again", b == a),
                 ("a load in the space reads what was stored", x == want),
                 ("a load through the generic address reads the same", y == x),
                 ("a load through the converted address reads the same", z == x)] +
                [(f"{var}+{k} is {abs(k)} {'after' if k > 0 else 'before'} {var}", (v[6 + i] - a) % M64 == k % M64)
                 for i, k in enumerate(OFFSETS[var])])
    return check


def param_kernel(name):
    """The kernel parameter `pbuf`, which holds the address of the host buffer. For `.param`
    the model converts only what a program can show to be a kernel parameter address, an
    address in the first element of a kernel parameter: here in the 8 bytes of `pbuf`."""
    return (f" cvta.{name}.u64 %a, pbuf;\n cvta.to.{name}.u64 %o, %a;\n"
            f" cvta.{name}.u64 %b, %o;\n"
            f" ld.param.u64 %x, [pbuf];\n ld.u64 %y, [%a];\n"
            f" cvta.to.global.u64 %t, %a;\n ld.global.u64 %u, [%t];\n"
            f" cvta.{name}.u64 %c1, pbuf+4;\n cvta.{name}.u64 %c2, pbuf+7;\n" +
            "".join(out(i, r) for i, r in enumerate(
                ["%a", "%o", "%b", "%x", "%y", "%t", "%u", "%c1", "%c2", "%buf"])))


def param_check(v):
    a, o, b, x, y, t, u, c1, c2, buf = v[:10]
    return [("cvta.param of what cvta.to.param gives is the generic address again", b == a),
            ("ld.param reads the pointer the host passed", x == buf),
            ("a load through the generic address reads the same", y == x),
            ("the parameter window is in the global one: cvta.to.global keeps the address", t == a),
            ("and ld.global through it reads the parameter", u == x),
            ("pbuf+4 is 4 after pbuf", (c1 - a) % M64 == 4),
            ("pbuf+7 is 7 after pbuf", (c2 - a) % M64 == 7)]


GLOBAL_PTR = (" cvta.to.global.u64 %a, %buf;\n ld.global.u64 %x, [%a+8];\n ld.u64 %y, [%buf+8];\n"
              " cvta.global.u64 %b, %a;\n cvta.global.u64 %c1, %buf;\n" +
              "".join(out(i, r) for i, r in enumerate(["%a", "%x", "%y", "%b", "%c1", "%buf"])))


def global_ptr_check(v):
    a, x, y, b, c1, buf = v[:6]
    return [("cvta.to.global of the pointer the host passed is the pointer (6.4.1.1)", a == buf),
            ("ld.global through it reads the host's bytes", x == 0x1001),
            ("ld through the pointer reads the same", y == x),
            ("cvta.global of it is the pointer again", b == buf and c1 == buf)]


# The frame of unoptimized code, `cvta.local.u64 %SP, %SPL`, from a local address that
# `cvta.to.local` gives (the model does not define `mov` of an address).
DEPOT = (" st.local.u64 [l+8], 99;\n cvta.local.u64 %b, l;\n cvta.to.local.u64 %o, %b;\n"
         " cvta.local.u64 %a, %o;\n ld.u64 %x, [%a+8];\n st.u64 [%a+16], %x;\n"
         " ld.local.u64 %y, [l+16];\n" +
         "".join(out(i, r) for i, r in enumerate(["%a", "%b", "%x", "%y"])))


def depot_check(v):
    a, b, x, y = v[:4]
    return [("cvta.local of the local address is the generic address of the depot", a == b),
            ("a load through it reads the depot", x == 99),
            ("a store through it writes the depot", y == 99)]


# On the device only: what `mov` gives for the address of a variable is what `cvta.to`
# gives for its generic address; and the frame as unoptimized code sets it up,
# `mov.u64 %SPL, __local_depot; cvta.local.u64 %SP, %SPL`.
MOVS = "".join(f" cvta.{n}.u64 %a, {v};\n cvta.to.{n}.u64 %o, %a;\n mov.u64 %m, {v};\n"
               f" {out(2 * i, '%o').strip()}\n {out(2 * i + 1, '%m').strip()}\n"
               for i, (n, v) in enumerate([("global", "g"), ("const", "c"), ("local", "l"),
                                           ("shared", "s"), ("param", "pbuf")]))
MOVS += " mov.u64 %o, l;\n cvta.local.u64 %a, %o;\n cvta.local.u64 %b, l;\n" + out(10, "%a") + out(11, "%b")
# `ld.param` through a register, which the model does not define, at the address
# `cvta.to.param` gives.
# The same for `.param::entry`, and the round trip through a register with a load through
# its result.
MOVS += (" cvta.param.u64 %a, pbuf;\n cvta.to.param.u64 %o, %a;\n ld.param.u64 %z, [%o];\n"
         " ld.param.u64 %x, [pbuf];\n" + out(12, "%z") + out(13, "%x"))
MOVS += (" cvta.param::entry.u64 %a, pbuf;\n cvta.to.param::entry.u64 %o, %a;\n ld.param::entry.u64 %z, [%o];\n"
         + out(14, "%z"))
MOVS += "".join(f" cvta.{n}.u64 %a, pbuf;\n cvta.to.{n}.u64 %o, %a;\n cvta.{n}.u64 %b, %o;\n"
                f" ld.u64 %y, [%b];\n {out(15 + 3 * i, '%a').strip()}\n {out(16 + 3 * i, '%b').strip()}\n"
                f" {out(17 + 3 * i, '%y').strip()}\n"
                for i, n in enumerate(["param", "param::entry"]))


def movs_check(v):
    return ([(f"cvta.to.{n} of the generic address of {var} is what mov gives for {var}", v[2 * i] == v[2 * i + 1])
             for i, (n, var) in enumerate([("global", "g"), ("const", "c"), ("local", "l"),
                                           ("shared", "s"), ("param", "pbuf")])] +
            [("cvta.local of what mov gives for the depot is its generic address", v[10] == v[11]),
             ("ld.param through the address cvta.to.param gives reads the parameter", v[12] == v[13]),
             ("ld.param::entry through the address cvta.to.param::entry gives reads the parameter", v[14] == v[13])] +
            [(f"cvta.{n} of what cvta.to.{n} gives is the generic address again, and a load through it reads the parameter",
              v[16 + 3 * i] == v[15 + 3 * i] and v[17 + 3 * i] == v[13])
             for i, n in enumerate(["param", "param::entry"])])


# Guards and components of a vector register.
GUARDS = (" setp.eq.u64 %p, %buf, 0;\n mov.u64 %b, 7;\n @%p cvta.to.global.u64 %b, %buf;\n"
          " mov.u64 %t, 7;\n @!%p cvta.to.global.u64 %t, %buf;\n"
          " mov.u64 %vd.x, 5;\n mov.u64 %vd.y, 6;\n cvta.to.global.u64 %vd.y, %buf;\n"
          " cvta.global.u64 %u, %vd.y;\n mov.u64 %x, %vd.x;\n mov.u64 %y, %vd.y;\n" +
          "".join(out(i, r) for i, r in enumerate(["%b", "%t", "%x", "%y", "%u", "%buf"])))


def guards_check(v):
    b, t, x, y, u, buf = v[:6]
    return [("under a guard that does not hold the destination keeps its value", b == 7),
            ("under one that holds it gets the address", t == buf),
            ("a component as destination: the other keeps its value", x == 5),
            ("and it gets the address", y == buf),
            ("a component as source", u == buf)]


# Two CTAs in one cluster. `%m` is the `.shared::cluster` address of the CTA's own `s`,
# `%oo` that of the other's.
CLUSTER = (" cvt.u64.u32 %x, %rk;\n add.u64 %x, %x, 100;\n st.shared.u64 [s], %x;\n"
           " barrier.cluster.arrive;\n barrier.cluster.wait;\n"
           " cvta.shared.u64 %a, s;\n cvta.to.shared::cluster.u64 %m, %a;\n"
           " setp.eq.u32 %p, %rk, 0;\n"
           " add.u64 %oo, %m, -16777216;\n @%p add.u64 %oo, %m, 16777216;\n"
           " cvta.shared::cluster.u64 %b, %oo;\n"
           " ld.u64 %y, [%b];\n cvta.to.shared::cluster.u64 %o, %b;\n ld.shared::cluster.u64 %z, [%o];\n"
           " cvta.to.shared.u64 %t, %a;\n cvta.shared::cluster.u64 %c1, s;\n"
           " @%p cvta.shared::cluster.u64 %c2, s+16777216;\n"
           " @!%p cvta.shared::cluster.u64 %c2, s+-16777216;\n"
           " barrier.cluster.arrive;\n barrier.cluster.wait;\n" +
           "".join(out(i, r) for i, r in enumerate(["%x", "%m", "%oo", "%a", "%b", "%y", "%o", "%z", "%t", "%c1", "%c2"])))


def cluster_check(v):
    res = []
    for rank in range(2):
        x, m, oo, a, b, y, o, z, t, c1, c2 = v[SLOTS * rank: SLOTS * rank + 11]
        other = v[SLOTS * (1 - rank)]
        res += [(f"rank {rank}: generic of the other's .shared::cluster address is as far from its own", (b - a) % M64 == (oo - m) % M64),
                (f"rank {rank}: a load through it reads the other's s", y == other),
                (f"rank {rank}: cvta.to.shared::cluster gives the other's address back", o == oo),
                (f"rank {rank}: ld.shared::cluster through it reads the other's s", z == other),
                (f"rank {rank}: cvta.to.shared of its own s is its .shared::cluster address", t == m),
                (f"rank {rank}: cvta.shared::cluster of the name is its generic address", c1 == a),
                (f"rank {rank}: cvta.shared::cluster of s+16777216 (rank 0) or s+-16777216 (rank 1) is the generic address of the other's s", c2 == b)]
    return res


def describe(r, inp):
    if r == inp: return "the input"
    if r == inp % 2 ** 32: return "the low 32 bits of the input"
    return "another value"


# Observations only: what the section leaves undefined, or what the model refuses.
D1 = (" setp.eq.u64 %p, %buf, 0;\n mov.u64 %vd.x, 5;\n mov.u64 %vd.y, 6;\n"
      " @%p cvta.to.global.u64 %vd.y, %buf;\n mov.u64 %x, %vd.x;\n mov.u64 %y, %vd.y;\n" +
      out(0, "%x") + out(1, "%y") +
      " mov.u64 %vd.x, 5;\n mov.u64 %vd.y, 6;\n @%p cvta.to.global.u64 %vd.x, %buf;\n"
      " mov.u64 %x, %vd.x;\n mov.u64 %y, %vd.y;\n" + out(2, "%x") + out(3, "%y"))

OUTSIDE = (" cvta.shared.u64 %a, s;\n cvta.const.u64 %c1, c;\n cvta.local.u64 %c2, l;\n"
           " cvta.to.shared.u64 %o, %buf;\n cvta.to.global.u64 %t, %a;\n"
           " cvta.to.local.u64 %u, %a;\n cvta.to.const.u64 %x, %c2;\n cvta.to.param.u64 %y, %buf;\n"
           " cvta.to.shared.u64 %z, %c1;\n" +
           "".join(out(i, r) for i, r in enumerate(["%a", "%c1", "%c2", "%buf", "%o", "%t", "%u", "%x", "%y", "%z"])))


def outside_observe(v):
    a, c1, c2, buf, o, t, u, x, y, z = v[:10]
    return [f"cvta.to.shared of a global address: {describe(o, buf)}",
            f"cvta.to.global of a shared generic address: {describe(t, a)}",
            f"cvta.to.local of a shared generic address: {describe(u, a)}",
            f"cvta.to.const of a local generic address: {describe(x, c2)}",
            f"cvta.to.param of a global address: {describe(y, buf)}",
            f"cvta.to.shared of a const generic address: {describe(z, c1)}"]


# An address of a state space beyond its window: the address plus 2^32 in a 64-bit
# register, and `c+-8` before the start of the constant bank.
WIDE = "".join(f" cvta.{n}.u64 %a, {v};\n cvta.to.{n}.u64 %o, %a;\n add.u64 %t, %o, 4294967296;\n"
               f" cvta.{n}.u64 %u, %t;\n {out(2 * i, '%a').strip()}\n {out(2 * i + 1, '%u').strip()}\n"
               for i, (n, v) in enumerate([("const", "c"), ("local", "l"), ("shared", "s"), ("param", "pbuf")]))
WIDE += " cvta.const.u64 %a, c;\n cvta.const.u64 %u, c+-8;\n" + out(8, "%a") + out(9, "%u")


def wide_observe(v):
    def plus(a, u):
        if u == a: return "the generic address of the address: cut to 32 bits"
        if u == (a + 2 ** 32) % M64: return "the generic address plus 2^32: not cut"
        return "another value"
    res = [f"cvta.{n} of an address plus 2^32: {plus(v[2 * i], v[2 * i + 1])}"
           for i, n in enumerate(["const", "local", "shared", "param"])]
    a, u = v[8], v[9]
    res.append("cvta.const of c+-8: " + ("8 before c" if (a - u) % M64 == 8 else
               "c plus 2^32 - 8: the offset cut to 32 bits" if (u - a) % M64 == 2 ** 32 - 8 else "another value"))
    return res


# Addresses in the parameter window that are not those of a kernel parameter: the kernel has
# one, `pbuf`, of 8 bytes. "For .param{::entry} state space, operand a must be a kernel
# parameter address, otherwise behavior is undefined."
BEYOND_PARAMS = "".join(
    f" cvta.{n}.u64 %a, pbuf;\n cvta.{n}.u64 %c1, pbuf+8;\n cvta.{n}.u64 %c2, pbuf+-1;\n"
    f" cvta.to.{n}.u64 %o, %a;\n add.u64 %t, %o, 256;\n cvta.{n}.u64 %c3, %t;\n"
    f" add.u64 %u, %a, 256;\n cvta.to.{n}.u64 %x, %u;\n" +
    "".join(out(6 * i + j, r) for j, r in enumerate(["%a", "%c1", "%c2", "%o", "%c3", "%x"]))
    for i, n in enumerate(["param", "param::entry"]))


def beyond_params_observe(v):
    def rel(x, a):
        d = (x - a) % M64
        return f"{d} after" if d < 2 ** 63 else f"{M64 - d} before"
    res = []
    for i, n in enumerate(["param", "param::entry"]):
        a, c1, c2, o, c3, x = v[6 * i: 6 * i + 6]
        res += [f"cvta.{n} of pbuf+8 (just past the parameter): {rel(c1, a)} the generic address of pbuf",
                f"cvta.{n} of pbuf+-1: {rel(c2, a)} the generic address of pbuf",
                f"cvta.{n} of the address of pbuf plus 256: {rel(c3, a)} the generic address of pbuf",
                f"cvta.to.{n} of the generic address of pbuf plus 256: {rel(x, o)} the address of pbuf"]
    return res


# Offsets beyond the signed 32-bit range in `var+imm`, which ptxas takes.
BIG = [("global", "g", 2 ** 32), ("global", "g", -2 ** 32), ("global", "g", 2 ** 40 + 16),
       ("const", "c", 2 ** 32), ("local", "l", 2 ** 32), ("shared", "s", 2 ** 32), ("param", "pbuf", 2 ** 32)]
WIDE_OFFSETS = "".join(f" cvta.{n}.u64 %a, {v};\n cvta.{n}.u64 %b, {v}+{k};\n"
                       f" {out(2 * i, '%a').strip()}\n {out(2 * i + 1, '%b').strip()}\n"
                       for i, (n, v, k) in enumerate(BIG))


def wide_offsets_observe(v):
    res = []
    for i, (n, var, k) in enumerate(BIG):
        a, b = v[2 * i], v[2 * i + 1]
        d = (b - a) % M64
        what = ("the offset added in 64 bits" if d == k % M64 else
                "the offset cut to 32 bits" if d == k % 2 ** 32 else
                "the offset cut to 32 bits, signed" if d == (k % 2 ** 32 - (2 ** 32 if k % 2 ** 32 >= 2 ** 31 else 0)) % M64 else
                f"{d:#x} after")
        res.append(f"cvta.{n} of {var}+{k}: {what}")
    return res


CLUSTER_UB = (" cvta.shared.u64 %a, s;\n cvta.to.shared::cluster.u64 %m, %a;\n setp.eq.u32 %p, %rk, 0;\n"
              " add.u64 %oo, %m, -16777216;\n @%p add.u64 %oo, %m, 16777216;\n"
              " cvta.shared::cluster.u64 %b, %oo;\n cvta.to.shared::cta.u64 %o, %b;\n"
              " cvta.to.shared.u64 %t, %b;\n cvta.shared::cta.u64 %u, %oo;\n"
              " @%p cvta.shared::cta.u64 %c1, s+16777216;\n @!%p cvta.shared::cta.u64 %c1, s+-16777216;\n" +
              "".join(out(i, r) for i, r in enumerate(["%oo", "%b", "%o", "%t", "%u", "%c1"])))


def cluster_ub_observe(v):
    res = []
    for rank in range(2):
        oo, b, o, t, u, c1 = v[SLOTS * rank: SLOTS * rank + 6]
        res += [f"rank {rank}: cvta.to.shared::cta of the other's generic address: {describe(o, oo)} of cvta.shared::cluster",
                f"rank {rank}: cvta.to.shared of it: {describe(t, oo)} of cvta.shared::cluster",
                f"rank {rank}: cvta.shared::cta of the other's address: {'the same as with ::cluster' if u == b else 'another value'}",
                f"rank {rank}: cvta.shared::cta of s+16777216 (rank 0) or s+-16777216 (rank 1): "
                f"{'the generic address of the other s' if c1 == b else 'another value'}"]
    return res


# name -> (body, a launch of two CTAs in a cluster, checks or None, observations or None)
TESTS = {}
for name, var, ldspace in SPACES:
    TESTS[f"model: {name}"] = (space_kernel(name, var, ldspace), name == "shared::cluster",
                               space_check(var), None)
for name in ["param", "param::entry"]:
    TESTS[f"model: {name}"] = (param_kernel(name), False, param_check, None)
TESTS["model: the pointer the host passed"] = (GLOBAL_PTR, False, global_ptr_check, None)
TESTS["model: the local depot"] = (DEPOT, False, depot_check, None)
TESTS["model: guards and components"] = (GUARDS, False, guards_check, None)
TESTS["model: cluster"] = (CLUSTER, True, cluster_check, None)
TESTS["device: mov and cvta.to"] = (MOVS, False, movs_check, None)
TESTS["observed: a guarded component (D1)"] = (D1, False, None,
    lambda v: [f"the second component under a guard that does not hold: {'kept' if v[1] == 6 else 'the value of the first' if v[1] == 5 else 'another value'}",
               f"the first component under a guard that does not hold: {'kept' if v[2] == 5 and v[3] == 6 else 'another value'}"])
TESTS["observed: outside the window"] = (OUTSIDE, False, None, outside_observe)
TESTS["observed: beyond the window"] = (WIDE, False, None, wide_observe)
TESTS["observed: beyond the parameters"] = (BEYOND_PARAMS, False, None, beyond_params_observe)
TESTS["observed: offsets beyond 32 bits"] = (WIDE_OFFSETS, False, None, wide_offsets_observe)
TESTS["observed: the other CTA with ::cta"] = (CLUSTER_UB, True, None, cluster_ub_observe)


def run(name):
    body, cluster, _, _ = TESTS[name]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    dims = (["2", "1", "1", "1", "1", "1", "2", "1", "1"] if cluster else [])
    try:
        o = subprocess.run([RUN, image, "k", HOST.hex(), str(SIZE)] + dims,
                           capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        return "failed" if "cuCtxSynchronize" in o.stderr else "probe: " + (o.stdout + o.stderr).strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{2 * SLOTS}Q", data, 64))


def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name, (_, _, check, observe) in TESTS.items():
        got = run(name)
        if "--record" in sys.argv:
            print(f"{name}: {got if isinstance(got, str) else [hex(x) for x in got[:12]]}")
        if isinstance(got, str):
            print(f"FAIL  {name}: {got}"); fail = 1; continue
        for what, ok in (check(got) if check else []):
            if ok: print(f"ok    {name}: {what}")
            else: print(f"FAIL  {name}: {what}"); fail = 1
        for what in (observe(got) if observe else []):
            print(f"ok    {name}: {what} (an observation, not a check)")
    return fail


if __name__ == "__main__":
    sys.exit(main())
