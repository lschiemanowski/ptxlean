#!/usr/bin/env python3
"""`mov` of the address of a variable on the device (PTX ISA 9.7.10.3).

"For variables declared in `.const`, `.global`, `.local`, and `.shared` state spaces, `mov`
places the non-generic address of the variable (i.e., the address of the variable in its
state space) into the destination register"; `mov.type d, avar` and `mov.type d,
avar+imm`, `d = &avar+imm`. "Addresses are zero-extended to the specified width as needed,
and truncated if the register width exceeds the state space address width for the target
architecture" (6.4.1). This runs kernels with such `mov`s on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and compares what comes
out with what the section says, read here in Python, and not with the model. The kernels
whose names begin with `model:` are run by the model too, in `Tests/Instructions/Mov.lean`
under the same names.

**What is compared.** Where the variables are is the device's and not the spec's, and the
model takes it as an input; so the checks are relations between addresses and the bytes
read through them, never an address itself:

* *the address in the state space*: for a variable of each space (`g`, `c`, `s`, `l`, and
  the kernel parameter `pbuf`), `mov.u64` gives what `cvta.to` gives for the generic
  address of the variable, and a load naming the space through it reads the variable (for
  `pbuf` the pointer the host passed; for `c` its initializer);
* *global memory*: the address of a `.global` variable is its generic address too, so a
  load that names no space reads it, and `cvta.global` keeps it;
* *the types*: `.s64` and `.b64` give what `.u64` gives; for the spaces other than global
  memory `.u32`, `.s32` and `.b32` give the same number, which is below `2^32`, so the
  64-bit result is the 32-bit one zero-extended; a load through the 32-bit result widened
  with `cvt.u64.u32` reads the variable;
* *offsets*: `var+imm` is `imm` after `var`, inside the variable, before it and past it;
  for global memory all 64 bits of the offset are added, and for the other spaces the sum
  is taken modulo `2^32` (the width of an address of the space on this device,
  `scripts/probes/space-width.ptx`), for offsets beyond 32 bits and negative ones;
* *the forms compiled kernels use*: `mov.b32` of a `.shared` array, widened and loaded
  through; `mov.b64 %SPL, __local_depot` of a `.local` array followed by
  `cvta.local.u64 %SP, %SPL`, with a store through the generic address and a load in
  local memory; `mov.u64` of a `.global` variable and a load through it;
* *parameters of a device function*: "if the address of a device function parameter is
  moved to a register, the parameter will be copied onto the stack and the address will be
  in the local state space": `ld.local` through the address reads the argument; a store
  through it is what a later `ld.param` of the parameter reads; for a return parameter, a
  store through its address is what the caller receives;
* a guard that holds and one that does not.

**What the device does against the spec**, checked as recorded (`docs/deviations.md`,
D24): the address of an element of an array of vectors steps by the scalar element
(`sv[1]` of `.v4 .u32 sv[4]` is 4 bytes after `sv`, where an element has 16). The model
does not define the address of any array element.

**What is only observed.** What the model does not define, and why: a 16-bit type (the
address cut to 16 bits; the spec does not say what is left of an address that does not
fit); a 32-bit type with a `.global` variable and an offset (cut to 32 bits; without an
offset `ptxas` rejects it); the address of a device function and of the kernel with
`.u32` (on this device they fit 32 bits, so nothing is cut); an array of two dimensions,
whose index the device steps by the base element, where the text does not say how one
index applies to two dimensions; what the device gives for arrays of scalars of one
dimension, with a constant index and with an index in a register of 32 bits (unsigned and
signed) and of 64 bits, for a later unit that defines them; the address of a `.texref`
and a `.surfref`, which the model gives no meaning; and a guarded write to a component of
a vector register (`docs/deviations.md`, D1). Such a line begins with `ok` whatever it
shows.

  mov.py            compare with the section; exit status 1 on a difference
  mov.py --record   print the values of every kernel
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
M64, M32 = 2 ** 64, 2 ** 32

# The bytes of the constant array `c`: 1, 8, 15, ...
CONST = [(7 * k + 1) % 256 for k in range(64)]
# What a kernel stores to the second word of `g`, `s` and `l` before it reads it.
STORED = {"g": 0x1122334455667788, "s": 0x0102030405060708, "l": 0x7766554433221100}
# The first 64 bytes of the host buffer: words 0x1000 + k.
HOST = b"".join(struct.pack("<Q", 0x1000 + k) for k in range(8))
SLOTS = 48
SIZE = 64 + 8 * SLOTS

HEAD = """.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64];
.const .align 16 .b8 c[64] = {%s};
.shared .align 16 .b8 s[64];
.shared .align 16 .v4 .u32 sv[4];
.shared .align 16 .u32 s2d[4][4];
.shared .align 16 .u32 s4[16];
.global .align 16 .u32 g4[16];
.global .texref tx;
.global .surfref sf;
.func (.param .u64 r) fread (.param .u64 x) {
 .reg .u64 %%a, %%v;
 mov.u64 %%a, x;
 ld.local.u64 %%v, [%%a];
 st.param.u64 [r], %%v;
 ret;
}
.func (.param .u64 r) fwrite (.param .u64 x) {
 .reg .u64 %%a, %%v;
 mov.u64 %%a, x;
 st.local.u64 [%%a], 1234;
 ld.param.u64 %%v, [x];
 st.param.u64 [r], %%v;
 ret;
}
.func (.param .u64 r) fret (.param .u64 x) {
 .reg .u64 %%a;
 st.param.u64 [r], 5;
 mov.u64 %%a, r;
 st.local.u64 [%%a], 4321;
 ret;
}
.visible .entry k(.param .u64 pbuf) {
 .local .align 16 .b8 l[64];
 .local .align 16 .b8 __local_depot1[32];
 .reg .u64 %%buf, %%a, %%b, %%o, %%x, %%y, %%z, %%t, %%res, %%SP, %%SPL;
 .reg .u32 %%w, %%r19;
 .reg .s32 %%si;
 .reg .u16 %%h;
 .reg .v2 .u64 %%vd;
 .reg .pred %%p, %%q;
 ld.param.u64 %%buf, [pbuf];
 add.u64 %%res, %%buf, 64;
""" % ", ".join(str(b) for b in CONST)
TAIL = " ret;\n}\n"


def out(i, reg):
    """Store a register to result slot `i`."""
    return f" st.global.u64 [%res+{8 * i}], {reg};\n"


def outs(regs):
    return "".join(out(i, r) for i, r in enumerate(regs))


# The variables, with how `ld`, `st` and `cvta` name their space.
SPACES = [("global", "g"), ("const", "c"), ("shared", "s"), ("local", "l"), ("param", "pbuf")]


def want(var):
    """What a load of 8 bytes at offset 8 of the variable reads (for `pbuf` at offset 0)."""
    if var == "pbuf": return None
    return STORED.get(var, struct.unpack_from("<Q", bytes(CONST), 8)[0])


def space_kernel(space, var):
    """Results: the address `mov.u64` gives, `.s64` and `.b64`, a load in the space through
    it; for global memory a load naming no space; for the others the address `.u32`,
    `.s32` and `.b32` give, widened, and a load through the widened `.u32` one. For `pbuf`
    no load: `ld.param` through a register is not defined in the model (`device: param`
    has it)."""
    body = f" st.{space}.u64 [{var}+8], {STORED[var]};\n" if var in STORED else ""
    body += f" mov.u64 %a, {var};\n mov.s64 %x, {var};\n mov.b64 %y, {var};\n"
    regs = ["%a", "%x", "%y"]
    if var != "pbuf":
        body += f" ld.{space}.u64 %z, [%a+8];\n"
        regs.append("%z")
    if space == "global":
        body += " ld.u64 %t, [%a+8];\n"
        regs.append("%t")
    else:
        for ty, r in [("u32", "%t"), ("s32", "%o"), ("b32", "%b")]:
            body += f" mov.{ty} %w, {var};\n cvt.u64.u32 {r}, %w;\n"
            regs.append(r)
        if var != "pbuf":
            body += f" ld.{space}.u64 %SP, [%t+8];\n"
            regs.append("%SP")
    return body + outs(regs)


def space_check(space, var):
    def check(v):
        a, x, y = v[:3]
        w = want(var)
        res = [(".s64 and .b64 give what .u64 gives", x == a and y == a)]
        rest = v[3:]
        if var != "pbuf":
            res.append(("a load in the space through the address reads the variable", rest[0] == w))
            rest = rest[1:]
        if space == "global":
            res.append(("the address is the generic address: a load naming no space reads the variable", rest[0] == w))
        else:
            res += [("the address is below 2^32: the 32-bit address zero-extended", a < M32),
                    (".u32, .s32 and .b32 give the same number", rest[0] == a and rest[1] == a and rest[2] == a)]
            if var != "pbuf":
                res.append(("a load through the 32-bit address widened reads the variable", rest[3] == w))
        return res
    return check


# On the device only: what `mov` gives is what `cvta.to` gives for the generic address of
# the variable, and `ld.param` through the address of the kernel parameter reads it.
CVTA = "".join(f" mov.u64 %a, {var};\n cvta.{space}.u64 %b, {var};\n cvta.to.{space}.u64 %o, %b;\n"
               + out(2 * i, "%a") + out(2 * i + 1, "%o") for i, (space, var) in enumerate(SPACES))
CVTA += (" mov.u64 %a, pbuf;\n ld.param.u64 %x, [%a];\n mov.u32 %w, pbuf;\n cvt.u64.u32 %t, %w;\n"
         " ld.param.u64 %y, [%t];\n mov.u64 %a, g;\n cvta.global.u64 %b, %a;\n" +
         out(10, "%x") + out(11, "%y") + out(12, "%buf") + out(13, "%a") + out(14, "%b"))


def cvta_check(v):
    return ([(f"mov.u64 of {var} is what cvta.to.{space} gives for its generic address", v[2 * i] == v[2 * i + 1])
             for i, (space, var) in enumerate(SPACES)] +
            [("ld.param through the address of pbuf reads the pointer the host passed", v[10] == v[12]),
             ("and through the 32-bit address widened", v[11] == v[12]),
             ("cvta.global keeps the address of a .global variable", v[14] == v[13])])


# Offsets: inside the variable, before it, past it, and beyond 32 bits either way.
OFFSETS = [16, -8, 64, 2 ** 32, -2 ** 32, 2 ** 40 + 16, 2 ** 31, 2 ** 32 - 8]


def offsets_kernel(var):
    body = f" mov.u64 %a, {var};\n" + out(0, "%a")
    for i, k in enumerate(OFFSETS):
        body += f" mov.u64 %b, {var}+{k};\n" + out(1 + i, "%b")
        if var != "g":
            body += f" mov.u32 %w, {var}+{k};\n cvt.u64.u32 %t, %w;\n" + out(1 + len(OFFSETS) + i, "%t")
    return body


def offsets_check(var):
    def check(v):
        a = v[0]
        res = []
        for i, k in enumerate(OFFSETS):
            b = v[1 + i]
            if var == "g":
                res.append((f"g+{k} is g plus {k} in 64 bits", b == (a + k) % M64))
            else:
                res.append((f"{var}+{k} is ({var} + {k}) modulo 2^32", b == (a + k) % M32))
                res.append((f"and .u32 gives the same", v[1 + len(OFFSETS) + i] == b))
        return res
    return check


# What compiled kernels do (nvcc, sm_120, unoptimized).
COMPILED = (" st.shared.u64 [s+8], 77;\n mov.b32 %r19, s;\n cvt.u64.u32 %a, %r19;\n"
            " ld.shared.u64 %x, [%a+8];\n"
            " mov.b64 %SPL, __local_depot1;\n st.local.u64 [%SPL+8], 99;\n"
            " ld.local.u64 %y, [__local_depot1+8];\n"
            " st.global.u64 [g+16], 55;\n mov.u64 %b, g;\n ld.global.u64 %t, [%b+16];\n" +
            outs(["%x", "%y", "%t"]))


def compiled_check(v):
    return [("mov.b32 of a .shared array, widened: ld.shared through it reads the array", v[0] == 77),
            ("mov.b64 of the local depot: a store in local memory through it is in the depot", v[1] == 99),
            ("mov.u64 of a .global variable: ld.global through it reads the variable", v[2] == 55)]


# The frame as unoptimized code sets it up: `cvta.local` of what `mov` gives (on the device
# only; `cvta` is another unit's).
DEPOT = (" mov.b64 %SPL, __local_depot1;\n cvta.local.u64 %SP, %SPL;\n"
         " st.u64 [%SP+8], 99;\n ld.local.u64 %y, [%SPL+8];\n" + outs(["%y"]))


def depot_check(v):
    return [("cvta.local of the depot's address: a store through the generic address is in the depot", v[0] == 99)]


# Parameters of device functions.
PARAMS = (" call.uni (%x), fread, (%buf);\n call.uni (%y), fwrite, (%buf);\n"
          " call.uni (%z), fret, (%buf);\n" + outs(["%x", "%y", "%z", "%buf"]))


def params_check(v):
    return [("the address of a parameter is local: ld.local through it reads the argument", v[0] == v[3]),
            ("a store through it is what ld.param of the parameter reads afterwards", v[1] == 1234),
            ("a store through the address of a return parameter is what the caller receives", v[2] == 4321)]


GUARDS = (" setp.eq.u64 %p, %buf, 0;\n setp.ne.u64 %q, %buf, 0;\n mov.u64 %a, 7;\n @%p mov.u64 %a, s;\n"
          " mov.u64 %b, 7;\n @%q mov.u64 %b, s+8;\n mov.u64 %x, s;\n" + outs(["%a", "%b", "%x"]))


def guards_check(v):
    return [("under a guard that does not hold the destination keeps its value", v[0] == 7),
            ("under one that holds it gets the address", v[1] == v[2] + 8)]


# Observations only.
NARROW = "".join(f" mov.u64 %a, {var};\n mov.u16 %h, {var};\n cvt.u64.u16 %t, %h;\n" + out(2 * i, "%a") + out(2 * i + 1, "%t")
                 for i, var in enumerate(["g", "c", "s", "l"]))
NARROW += " mov.u64 %a, g+4;\n mov.u32 %w, g+4;\n cvt.u64.u32 %t, %w;\n" + out(8, "%a") + out(9, "%t")


def narrow_observe(v):
    res = [f"mov.u16 of {var}: {'the low 16 bits' if v[2 * i + 1] == v[2 * i] % 2 ** 16 else 'another value'}"
           f"{'' if v[2 * i] < 2 ** 16 else ' (the address does not fit)'}"
           for i, var in enumerate(["g", "c", "s", "l"])]
    res.append(f"mov.u32 of g+4: {'the low 32 bits' if v[9] == v[8] % M32 else 'another value'}")
    return res


ARRAYS = (" mov.u64 %a, sv;\n mov.u64 %b, sv[1];\n mov.u64 %x, s2d;\n mov.u64 %y, s2d[1];\n"
          " mov.u64 %z, s[5];\n mov.u64 %o, s;\n" + outs(["%a", "%b", "%x", "%y", "%z", "%o"]) +
          # Arrays of scalars of one dimension, with a constant and with a register index.
          " mov.u64 %a, s4;\n mov.u64 %b, s4[3];\n mov.u32 %w, 3;\n mov.u64 %x, s4[%w];\n"
          " mov.s32 %si, -1;\n mov.u64 %y, s4[%si];\n mov.u32 %w, s4[3];\n cvt.u64.u32 %z, %w;\n" +
          "".join(out(6 + i, r) for i, r in enumerate(["%a", "%b", "%x", "%y", "%z"])) +
          " mov.u64 %a, g4;\n mov.u64 %b, g4[3];\n mov.u32 %w, 3;\n mov.u64 %x, g4[%w];\n"
          " mov.u32 %w, 0xffffffff;\n mov.u64 %y, g4[%w];\n mov.s32 %si, -1;\n mov.u64 %z, g4[%si];\n"
          " mov.u64 %t, 0xffffffffffffffff;\n mov.u64 %o, g4[%t];\n" +
          "".join(out(11 + i, r) for i, r in enumerate(["%a", "%b", "%x", "%y", "%z", "%o"])))


def arrays_check(v):
    """`docs/deviations.md`, D24: an element of `.v4 .u32 sv[4]` is a vector of 16 bytes
    (5.4.2, 5.4.3, 6.4.2), and the device steps by 4. Checked as recorded on 2026-12-09: it
    fails when a later toolkit does something else, so that the form can be looked at
    again."""
    return [("D24: sv[1] of a .v4 .u32 array is 4 bytes after sv, where the element is 16 bytes",
             v[1] - v[0] == 4)]


def arrays_observe(v):
    """The rest of the array elements, as `mov` takes their address. Of an array of two
    dimensions the spec does not say how one index applies (a C reading of `s2d[1]` is a
    row, 16 bytes); the arrays of scalars of one dimension are for a later unit. The model
    refuses every array element."""
    def rel(x, a):
        d = (x - a) % M64
        return f"{d} bytes after" if d < 2 ** 63 else f"{M64 - d} bytes before"
    s4, g4 = v[6], v[11]
    return [f"s2d[1] of a .u32 array of 4 by 4: {rel(v[3], v[2])} s2d (a row would be 16)",
            f"s[5] of a .b8 array: {rel(v[4], v[5])} s",
            f"s4[3] of a .u32 array: {rel(v[7], s4)} s4",
            f"s4[%w] with a .u32 register holding 3: {rel(v[8], s4)} s4",
            f"s4[%si] with a .s32 register holding -1: {rel(v[9], s4)} s4",
            f"mov.u32 of s4[3], widened: {rel(v[10], s4)} s4",
            f"g4[3] of a .global .u32 array: {rel(v[12], g4)} g4",
            f"g4[%w] with a .u32 register holding 3: {rel(v[13], g4)} g4",
            f"g4[%w] with a .u32 register holding 0xffffffff: {rel(v[14], g4)} g4",
            f"g4[%si] with a .s32 register holding -1: {rel(v[15], g4)} g4",
            f"g4[%t] with a .u64 register holding 2^64 - 1: {rel(v[16], g4)} g4"]


# The address of a function and of the kernel with a 32-bit type: "only .u32 or .u64
# instruction types are allowed", and the text does not say what a 32-bit type gives for a
# 64-bit address. The model does not define it.
FUNCS = (" mov.u64 %a, fread;\n mov.u32 %w, fread;\n cvt.u64.u32 %t, %w;\n"
         " mov.u64 %b, k;\n mov.u32 %w, k;\n cvt.u64.u32 %o, %w;\n" + outs(["%a", "%t", "%b", "%o"]))


def funcs_observe(v):
    def what(full, low):
        if full >= M32:
            return "the low 32 bits of the 64-bit address" if low == full % M32 else "another value"
        return (f"{low:#x}, the same as with .u64: the address fits 32 bits here, so the probe "
                f"does not show what is left of a wider one" if low == full else "another value")
    return [f"mov.u32 of a device function: {what(v[0], v[1])}",
            f"mov.u32 of the kernel: {what(v[2], v[3])}"]


OPAQUE = " mov.u64 %a, tx;\n mov.u64 %b, sf;\n" + outs(["%a", "%b"])


def opaque_observe(v):
    return [f"mov.u64 of a .texref: {v[0]:#x}", f"mov.u64 of a .surfref: {v[1]:#x}"]


D1 = (" setp.eq.u64 %p, %buf, 0;\n mov.u64 %vd.x, 5;\n mov.u64 %vd.y, 6;\n @%p mov.u64 %vd.y, s;\n"
      " mov.u64 %x, %vd.y;\n" + out(0, "%x"))


def d1_observe(v):
    return [f"the second component under a guard that does not hold: "
            f"{'kept' if v[0] == 6 else 'the value of the first' if v[0] == 5 else 'another value'}"]


# name -> (body, checks or None, observations or None)
TESTS = {}
for space, var in SPACES:
    TESTS[f"model: {space}"] = (space_kernel(space, var), space_check(space, var), None)
TESTS["device: mov and cvta"] = (CVTA, cvta_check, None)
for var in ["g", "c", "s", "l", "pbuf"]:
    TESTS[f"model: offsets of {var}"] = (offsets_kernel(var), offsets_check(var), None)
TESTS["model: compiled kernels"] = (COMPILED, compiled_check, None)
TESTS["device: the local depot"] = (DEPOT, depot_check, None)
TESTS["device: parameters of a device function"] = (PARAMS, params_check, None)
TESTS["model: guards"] = (GUARDS, guards_check, None)
TESTS["observed: types narrower than the address"] = (NARROW, None, narrow_observe)
TESTS["device: array elements"] = (ARRAYS, arrays_check, arrays_observe)
TESTS["observed: the address of a function with a 32-bit type"] = (FUNCS, None, funcs_observe)
TESTS["observed: opaque variables"] = (OPAQUE, None, opaque_observe)
TESTS["observed: a guarded component (D1)"] = (D1, None, d1_observe)


def run(name):
    body = TESTS[name][0]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    try:
        o = subprocess.run([RUN, image, "k", HOST.hex(), str(SIZE)], capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        return "failed" if "cuCtxSynchronize" in o.stderr else "probe: " + (o.stdout + o.stderr).strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{SLOTS}Q", data, 64))


def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name, (_, check, observe) in TESTS.items():
        got = run(name)
        if "--record" in sys.argv:
            print(f"{name}: {got if isinstance(got, str) else [hex(x) for x in got[:20]]}")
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
