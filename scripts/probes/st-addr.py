#!/usr/bin/env python3
"""`st` through an address register of less than 64 bits, on the device (PTX ISA 9.7.10.11).

"[reg]: an integer or bit-size type register reg containing a byte address";
"[reg+immOff]: a sum of register reg containing a byte address plus a constant integer
byte offset (signed, 32-bit)"; "Addresses are zero-extended to the specified width as
needed, and truncated if the register width exceeds the state space address width for the
target architecture" (6.4.1). This runs kernels of one thread on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and compares what comes
out with what the text says, read here in Python, and not with the model. The kernels whose
names begin with `model:` are run by the model too, in `Tests/Instructions/StAddr.lean`,
under the same names.

Where the variables are is the device's: the checks are relations between addresses and
the bytes stored through them. Each address register is filled by `mov` of a variable with
a 32-bit type (`Instructions/Mov.lean`), by `cvt` from it, and by integer arithmetic. What
is stored through a narrow register is read back through the 64-bit address of the
variable; the bytes next to it are written first through the 64-bit address and checked to
be left as they were.

On this device the shared memory of a kernel begins at `0x400` and its local variables lie
just below `2^24` (`observed: addresses`): a register of 16 bits reaches shared memory, and
local memory only with an offset that carries the sum out of 16 bits; one of 8 bits
reaches shared memory only with an offset.

**Checked** (a line that begins with `ok` or `FAIL`):

* *the compiled kernel*: the lines `nvcc` writes for a `.shared` array, as written:
  `mov.b32 %r19, s`, `add.s32 %r20, %r19, 8`, `st.shared.b32 [%r20], %r21`,
  `ld.shared.b32 %r22, [%r20]`, and the same bytes read through the 64-bit address of `s`;
* *each space*: for `.shared`, `.shared::cta`, `.shared::cluster` (a launch without a
  cluster) and `.local`, with a `.u32`, a `.s32` and a `.b32` register, stores through
  `[r+16]`, `[r+-4]` (r = var+28), `[r]` (r = var+32) and `[r+2147483640]` (r =
  var+48-2147483640 modulo 2^32, a sum that carries out of 32 bits); var+8 to var+63 are
  read back, so the 8 bytes directly before and after each store are either another
  checked store or a sentinel written before (var+8, var+40, var+56) and left as it was;
* *vectors*: `st.shared.v4.u32` of a list, `st.shared.v4.u32` of a vector register,
  `st.shared.v2.u64` and `st.local.v2.u32`, through a 32-bit register with an offset;
* *a register of 32 bits, where D31 does not apply*: in `.shared` and `.local`, an offset
  with bits above 8 and above 16 set (`[r+0x12350]`), and registers that a wider operation
  wrote: `cvt.u32.u64` of a value with high bits, an `add.u32` that wraps, a `shl.b32` that
  shifts a set bit out; and that `ptxas -O0` keeps that arithmetic (the lines `sass:`, from
  the disassembly by `cuobjdump -sass`);
* a guard that holds and one that does not.

**A register of 16 or 8 bits** (`device:` and `deviation:`, checked on the device only:
the model does not define such a register for `st`, `docs/deviations.md`, D31):

* *where it works*: a `.u16` register with the address of `s`, plain, with offsets and
  with `st.shared.v2.u32`; a `.s16` register with the address of `hi`, whose top bit is set
  (extended with zeros it is `hi`, sign-extended it is not); a `.u16` register with the low
  16 bits of the address of `l` and the offset `0xff0000`, a sum that carries out of 16
  bits, which lands at `l`. In all of these the hardware register holds nothing above the
  narrow value;
* *where it does not* (D31): an 8-bit register holding 0 with the offset 1024 stores at
  shared address 0, the offset cut to 8 bits; an 8-bit register that `cvt.u8.u32` wrote
  from 0x408 (it holds 8) is taken as the address 0x408; a 16-bit register that
  `cvt.u16.u32` wrote from 0x10408 (it holds 0x408) is taken as 0x10408, and the launch
  fails.

**Observed** (a line that begins with `ok` whatever it shows): a store through a `.u8`
register (`[%c]` with `c = 8` in shared memory, where no variable is: the model calls the
store undefined, and on the device the kernel ends);
`st.global` and a generic store through a `.u16` register (`ptxas` takes these; the address
is below `2^16`, where there is nothing); what `mov.u32` gives for each variable; and what
`ptxas` says of a narrow register with each state space, scalar and vector, for the
record.

  st-addr.py            compare with the text; exit status 1 on a difference
  st-addr.py --record   print the values of every kernel
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
M32 = 2 ** 32

SLOTS = 48
SIZE = 64 + 8 * SLOTS
CARRY = 2 ** 31 - 8      # the offset of the store whose sum carries out of 32 bits
HIGH16 = 0xff0000        # the offset that carries a 16-bit register into local memory

HEAD = """.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64];
.shared .align 16 .b8 s[64];
.shared .align 16 .b8 pad[32768];
.shared .align 16 .b8 hi[16];
.visible .entry k(.param .u64 pbuf) {
 .local .align 16 .b8 l[64];
 .reg .u64 %x, %y, %z, %t, %a, %b, %e, %k, %m, %n, %buf, %res;
 .reg .u32 %r1, %r2, %r3, %r4, %r19, %r20, %r21, %r22, %r23;
 .reg .s32 %si;
 .reg .b32 %bi;
 .reg .u16 %h;
 .reg .s16 %hs;
 .reg .u8 %c;
 .reg .v4 .u32 %v4;
 .reg .pred %p, %q;
 ld.param.u64 %buf, [pbuf];
"""
TAIL = " ret;\n}\n"


def outs(regs):
    return " add.u64 %res, %buf, 64;\n" + "".join(f" st.global.u64 [%res+{8 * i}], {r};\n" for i, r in enumerate(regs))


STORED = [0x1111111111111111 * k for k in range(1, 7)]   # what the stores write
KEPT = [0x0102030405060708, 0x1112131415161718, 0x2122232425262728]   # what is next to them

# The compiled kernel, as `nvcc` writes it (`%r21` the value, `%r19` the address).
COMPILED = (" mov.u32 %r21, 0x5a5a1234;\n mov.b32 %r19, s;\n add.s32 %r20, %r19, 8;\n"
            " st.shared.b32 [%r20], %r21;\n ld.shared.b32 %r22, [%r20];\n"
            " mov.u64 %a, s;\n ld.shared.b32 %r23, [%a+8];\n"
            " cvt.u64.u32 %x, %r22;\n cvt.u64.u32 %y, %r23;\n")


def compiled_check(v):
    return [("st.shared.b32 [%r20], %r21 with %r20 = %r19 + 8, then ld.shared.b32 %r22, [%r20], gives the value back",
             v[0] == 0x5a5a1234),
            ("and the 64-bit address of s plus 8 reads the same bytes", v[1] == 0x5a5a1234)]


# Per space: how `st` names the space, and the variable.
SPACES = [("shared", "s"), ("shared::cta", "s"), ("shared::cluster", "s"), ("local", "l")]
REG = {"u32": "%r1", "s32": "%si", "b32": "%bi"}
ADD = {"u32": "u32", "s32": "s32", "b32": "u32"}     # `add` has no bit type


def space_kernel(space, var, rty):
    """Writes KEPT at var+8, var+40 and var+56 through the 64-bit address `%a`; stores
    through [r+16] (r = var), [r+-4] (r = var+28), [r] (r = var+32), [r+CARRY] (r =
    var+48-CARRY modulo 2^32); reads var+8 to var+63 back through `%a`: the 8 bytes directly
    before and after each store are a sentinel or another store that is checked."""
    reg, at = REG[rty], ADD[rty]
    named = space.split("::")[0]
    return (f" mov.u64 %a, {var};\n st.{named}.u64 [%a+8], {KEPT[0]};\n st.{named}.u64 [%a+56], {KEPT[1]};\n"
            f" st.{named}.u64 [%a+40], {KEPT[2]};\n"
            f" mov.{rty} {reg}, {var};\n st.{space}.u64 [{reg}+16], {STORED[0]};\n"
            f" add.{at} {reg}, {reg}, 28;\n st.{space}.u64 [{reg}+-4], {STORED[1]};\n"
            f" add.{at} {reg}, {reg}, 4;\n st.{space}.u64 [{reg}], {STORED[2]};\n"
            f" sub.{at} {reg}, {reg}, {CARRY - 16};\n st.{space}.u64 [{reg}+{CARRY}], {STORED[3]};\n"
            f" ld.{named}.u64 %x, [%a+8];\n ld.{named}.u64 %y, [%a+16];\n ld.{named}.u64 %z, [%a+24];\n"
            f" ld.{named}.u64 %t, [%a+32];\n ld.{named}.u64 %e, [%a+40];\n ld.{named}.u64 %b, [%a+48];\n"
            f" ld.{named}.u64 %m, [%a+56];\n")


SPACE_REGS = ["%x", "%y", "%z", "%t", "%b", "%m", "%a", "%e"]


def space_check(var, rty):
    def check(v):
        return [(f"[r+16] with r the .{rty} address of {var} stores at {var}+16", v[1] == STORED[0]),
                ("[r+-4] with r = var+28 stores at var+24", v[2] == STORED[1]),
                ("[r] with r = var+32 stores at var+32", v[3] == STORED[2]),
                (f"[r+{CARRY}] with r = var+48-{CARRY} modulo 2^32, a sum that carries out of 32 bits, stores at var+48",
                 v[4] == STORED[3]),
                ("the 8 bytes before the first store, between the third and the fourth, and after "
                 "the fourth (var+8, var+40, var+56) are left as they were",
                 v[0] == KEPT[0] and v[7] == KEPT[2] and v[5] == KEPT[1]),
                ("the address of the variable is below 2^32", v[6] < M32)]
    return check


# A register of 32 bits: neither fault of D31. Stores through `.u32` registers, each read
# back through the 64-bit address, with `kept0` at var+8 and `kept2` at var+48 written
# before:
# * an offset with bits above 8 and above 16 set: r = var - 0x12340 (modulo 2^32), and
#   [r+0x12350] is var+16;
# * a register that `cvt.u32.u64` wrote from var+24 + 0xdeadbeef00000000: [r] is var+24;
# * a register that an `add.u32` that wraps wrote: var + 0xffffff00, then + 0x120: var+32;
# * a register that a `shl.b32` wrote, shifting a set bit out: ((var+40) >> 3 | 1 << 29)
#   << 3 is var+40.
WIDE_OFF = 0x12350


def wide_kernel(space, var):
    return (f" mov.u64 %a, {var};\n st.{space}.u64 [%a+8], {KEPT[0]};\n st.{space}.u64 [%a+48], {KEPT[2]};\n"
            f" mov.u32 %r1, {var};\n sub.u32 %r1, %r1, {WIDE_OFF - 16};\n st.{space}.u64 [%r1+{WIDE_OFF}], {STORED[0]};\n"
            f" add.u64 %b, %a, 0xdeadbeef00000018;\n cvt.u32.u64 %r2, %b;\n st.{space}.u64 [%r2], {STORED[1]};\n"
            f" mov.u32 %r3, {var};\n add.u32 %r3, %r3, 0xffffff00;\n add.u32 %r3, %r3, 0x120;\n"
            f" st.{space}.u64 [%r3], {STORED[2]};\n"
            f" mov.u32 %r4, {var};\n add.u32 %r4, %r4, 40;\n shr.u32 %r4, %r4, 3;\n or.b32 %r4, %r4, 0x20000000;\n"
            f" shl.b32 %r4, %r4, 3;\n st.{space}.u64 [%r4], {STORED[3]};\n"
            f" ld.{space}.u64 %x, [%a+8];\n ld.{space}.u64 %y, [%a+16];\n ld.{space}.u64 %z, [%a+24];\n"
            f" ld.{space}.u64 %t, [%a+32];\n ld.{space}.u64 %e, [%a+40];\n ld.{space}.u64 %k, [%a+48];\n")


WIDE_REGS = ["%x", "%y", "%z", "%t", "%e", "%k", "%a", "%b"]


def wide_check(var):
    def check(v):
        return [(f"[r+{WIDE_OFF:#x}], an offset with bits above 8 and above 16 set, stores at {var}+16", v[1] == STORED[0]),
                ("a register that cvt.u32.u64 wrote from a value with high bits stores at var+24", v[2] == STORED[1]),
                ("a register that an add.u32 that wraps wrote stores at var+32", v[3] == STORED[2]),
                ("a register that a shl.b32 wrote, shifting a set bit out, stores at var+40", v[4] == STORED[3]),
                ("var+8 and var+48 are left as they were", v[0] == KEPT[0] and v[5] == KEPT[2]),
                ("the 64-bit value cvt.u32.u64 took has high bits set", v[7] >> 32 == 0xdeadbeef)]
    return check


VECTORS = (" mov.u64 %a, s;\n mov.u32 %r1, s;\n"
           " mov.u32 %r2, 0x01020304;\n mov.u32 %r3, 0x05060708;\n"
           " st.shared.v4.u32 [%r1+16], {%r2, %r3, %r3, %r2};\n"
           " mov.u32 %v4.x, 11;\n mov.u32 %v4.y, 12;\n mov.u32 %v4.z, 13;\n mov.u32 %v4.w, 14;\n"
           " st.shared.v4.u32 [%r1+32], %v4;\n"
           " add.u32 %r1, %r1, 8;\n st.shared.v2.u64 [%r1+40], {%buf, %a};\n"
           " ld.shared.u64 %x, [%a+16];\n ld.shared.u64 %y, [%a+24];\n ld.shared.u64 %z, [%a+32];\n"
           " ld.shared.u64 %t, [%a+40];\n ld.shared.u64 %b, [%a+48];\n ld.shared.u64 %e, [%a+56];\n"
           " mov.u32 %r4, l;\n mov.u64 %k, l;\n st.local.v2.u32 [%r4+8], {%r3, %r2};\n ld.local.u64 %m, [%k+8];\n")
VECTOR_REGS = ["%x", "%y", "%z", "%t", "%b", "%e", "%m", "%n", "%buf"]


def vectors_check(v):
    buf = v[8]
    return [("st.shared.v4.u32 of {r2, r3, r3, r2} through [r+16] stores the four words at s+16, the first lowest",
             v[0] == 0x0506070801020304 and v[1] == 0x0102030405060708),
            ("st.shared.v4.u32 of a vector register through [r+32] stores its components at s+32",
             v[2] == 0x0000000c0000000b and v[3] == 0x0000000e0000000d),
            ("st.shared.v2.u64 through [r+40] with r = s+8 stores at s+48 and s+56",
             v[4] == buf and v[5] == 0x400),
            ("st.local.v2.u32 through [r+8] stores the two words at l+8, the first lowest", v[6] == 0x0102030405060708)]


NARROW = (" mov.u64 %a, s;\n st.shared.u64 [%a], 66;\n st.shared.u64 [%a+24], 55;\n"
          " mov.u32 %r1, s;\n cvt.u16.u32 %h, %r1;\n st.shared.u64 [%h+8], 77;\n st.shared.u64 [%h+16], 88;\n"
          " ld.shared.u64 %x, [%a];\n ld.shared.u64 %y, [%a+8];\n ld.shared.u64 %z, [%a+16];\n"
          " ld.shared.u64 %t, [%a+24];\n"
          # A .s16 register whose top bit is set: the address of `hi`, after `pad`, which the
          # kernel names so that `ptxas` keeps it.
          " mov.u64 %e, pad;\n mov.u64 %b, hi;\n st.shared.u64 [%b+8], 44;\n"
          " mov.u32 %r2, hi;\n cvt.u16.u32 %hs, %r2;\n st.shared.u64 [%hs], 99;\n"
          " ld.shared.u64 %k, [%b];\n ld.shared.u64 %m, [%b+8];\n"
          " st.shared.v2.u32 [%h+32], {5, 6};\n ld.shared.u64 %n, [%a+32];\n")
NARROW_REGS = ["%x", "%y", "%z", "%t", "%k", "%m", "%a", "%b", "%e", "%n"]


def narrow_check(v):
    return [("a .u16 register with the address of s: [h+8] stores at s+8", v[1] == 77),
            ("[h+16] stores at s+16", v[2] == 88),
            ("s and s+24 are left as they were", v[0] == 66 and v[3] == 55),
            ("the address of hi has the top bit of 16 bits set", 2 ** 15 <= v[7] < 2 ** 16),
            ("a .s16 register holding it is extended with zeros: [hs] stores at hi", v[4] == 99),
            ("hi+8 is left as it was", v[5] == 44),
            ("st.shared.v2.u32 through the .u16 register, [h+32], stores the two words at s+32", v[9] == 0x0000000600000005)]


# A sum that carries out of 16 bits: the low 16 bits of the address of `l` plus 0xff0000
# is `l` where `l` lies between 0xff0000 and 0xffffff, as on this device.
CARRY16 = (" mov.u64 %a, l;\n st.local.u64 [%a], 66;\n st.local.u64 [%a+8], 67;\n"
           f" mov.u32 %r1, l;\n cvt.u16.u32 %h, %r1;\n st.local.u64 [%h+{HIGH16}], 99;\n"
           " ld.local.u64 %x, [%a];\n ld.local.u64 %y, [%a+8];\n")


def carry16_check(v):
    if v[2] >> 16 != HIGH16 >> 16:
        return [(f"the address of l lies between {HIGH16:#x} and {HIGH16 + 0xffff:#x}, as the kernel assumes", False)]
    return [(f"a .u16 register with the low bits of the address of l, [h+{HIGH16:#x}], a sum that carries out "
             "of 16 bits, stores at l, the sum extended with zeros", v[0] == 99),
            ("l+8 is left as it was", v[1] == 67)]


GUARDS = (" mov.u64 %a, s;\n st.shared.u64 [%a], 5;\n st.shared.u64 [%a+8], 6;\n"
          " setp.eq.u64 %p, %buf, 0;\n setp.ne.u64 %q, %buf, 0;\n mov.u32 %r1, s;\n"
          " @%p st.shared.u64 [%r1], 7;\n @%q st.shared.u64 [%r1+8], 8;\n"
          " ld.shared.u64 %x, [%a];\n ld.shared.u64 %y, [%a+8];\n")


def guards_check(v):
    return [("a store under a guard that does not hold leaves the memory", v[0] == 5),
            ("one under a guard that holds stores", v[1] == 8)]


BYTE = " mov.u32 %r1, 8;\n cvt.u8.u32 %c, %r1;\n st.shared.u64 [%c], 1;\n"

# Where the device does not do what 6.4.1 says (`docs/deviations.md`, D31): an address
# register of 8 or 16 bits. Each check says what the device does instead, so that a
# change of the toolchain shows.
#
# The offset of an 8-bit register is cut to its low 8 bits: `%c` = 0, read cleanly from
# memory, and `[%c+1024]` stores at shared address 0, not at `s` (0x400); `ptxas -O0`
# writes `IADD R0, R0, 0x0` there, and `0x464` for a 16-bit register and `+1124`.
DEV8_OFFSET = (" mov.u64 %a, s;\n st.shared.u64 [%a], " + str(KEPT[0]) + ";\n mov.u64 %b, 0;\n"
               " st.shared.u64 [%b], 0;\n ld.shared.u8 %c, [%b];\n st.shared.u32 [%c+1024], 0x5a5a1234;\n"
               " ld.shared.u64 %x, [%a];\n ld.shared.u64 %y, [%b];\n")


def dev8_offset_check(v):
    if isinstance(v, str) or v[2] != 0x400:
        return [("s lies at 0x400 and the kernel ends, as the check assumes", False)]
    return [("D31: an 8-bit register holding 0, [c+1024]: the device stores at shared address 0, "
             "with the offset cut to 8 bits, and not at s (the text: at s)",
             v[0] == KEPT[0] and v[1] == 0x5a5a1234)]


# A register of 8 bits that `cvt.u8.u32` wrote from 0x408 holds 8; as an address the device
# takes 0x408, the whole hardware register (`cvt.u32.u8` of it gives 8).
DEV8_CVT = (" mov.u64 %a, s;\n mov.u64 %b, 8;\n st.shared.u64 [%b], 0;\n st.shared.u64 [%a+8], 0;\n"
            " mov.u32 %r1, 0x408;\n cvt.u8.u32 %c, %r1;\n st.shared.u32 [%c], 0x5a5a1234;\n"
            " cvt.u32.u8 %r2, %c;\n cvt.u64.u32 %z, %r2;\n ld.shared.u64 %x, [%a+8];\n ld.shared.u64 %y, [%b];\n")


def dev8_cvt_check(v):
    if isinstance(v, str) or v[3] != 0x400:
        return [("s lies at 0x400 and the kernel ends, as the check assumes", False)]
    return [("the register holds 8 (cvt.u32.u8 of it)", v[2] == 8),
            ("D31: as an address the device takes 0x408 (s+8), the bits the cvt cut off included, "
             "and not 8 (the text: 8)", v[0] == 0x5a5a1234 and v[1] == 0)]


# The same with 16 bits: `cvt.u16.u32` of 0x10408 holds 0x408; as an address the device
# takes 0x10408, past the shared memory, and the launch fails.
DEV16_CVT = (" mov.u32 %r1, 0x10408;\n cvt.u16.u32 %h, %r1;\n st.shared.u32 [%h], 0x5a5a1234;\n")


def dev16_cvt_check(v):
    return [("D31: a 16-bit register that cvt.u16.u32 wrote from 0x10408 (it holds 0x408): as an "
             "address the device takes 0x10408 and the launch fails (the text: s+8)",
             v == "the launch fails")]

GLOBAL16 = " mov.u16 %h, 64;\n st.global.u64 [%h], 1;\n"
GENERIC16 = " mov.u16 %h, 64;\n st.u64 [%h], 1;\n"



def launch_observe(what):
    return lambda v: [f"{what}: the kernel ends"]


VARS = ["s", "pad", "hi", "l", "g"]
ADDRS = "".join(f" mov.u64 {reg}, {var};\n" for var, reg in zip(VARS, ["%x", "%y", "%z", "%t", "%a"]))


def addrs_observe(v):
    return [f"the address of {var}: {v[i]:#x}" for i, var in enumerate(VARS)]


# name -> (body, result registers, checks or None, observations or None); a check that is
# given the string "failed" (the launch failed) fails, as every other.
X = ["%x"]
TESTS = {"model: compiled kernel": (COMPILED, ["%x", "%y"], compiled_check, None)}
for space, var in SPACES:
    for rty in ["u32", "s32", "b32"]:
        TESTS[f"model: {space} through a .{rty} register"] = (space_kernel(space, var, rty), SPACE_REGS,
                                                              space_check(var, rty), None)
for space, var in [("shared", "s"), ("local", "l")]:
    TESTS[f"model: {space}: 32-bit registers that wider operations wrote"] = (wide_kernel(space, var), WIDE_REGS,
                                                                           wide_check(var), None)
TESTS["model: vectors"] = (VECTORS, VECTOR_REGS, vectors_check, None)
TESTS["device: 16 bits"] = (NARROW, NARROW_REGS, narrow_check, None)
TESTS["deviation: the offset of an 8-bit register"] = (DEV8_OFFSET, ["%x", "%y", "%a"], dev8_offset_check, None)
TESTS["deviation: an 8-bit register that cvt wrote"] = (DEV8_CVT, ["%x", "%y", "%z", "%a"], dev8_cvt_check, None)
TESTS["deviation: a 16-bit register that cvt wrote"] = (DEV16_CVT, X, dev16_cvt_check, None)
TESTS["device: a sum that carries out of 16 bits"] = (CARRY16, ["%x", "%y", "%a"], carry16_check, None)
TESTS["model: guards"] = (GUARDS, ["%x", "%y"], guards_check, None)
TESTS["observed: st.shared through an 8-bit register"] = (BYTE, X, None, launch_observe("st.shared.u64 [%c] with %c = 8"))
TESTS["observed: st.global through a 16-bit register"] = (GLOBAL16, X, None, launch_observe("st.global.u64 [%h] with %h = 64"))
TESTS["observed: a generic store through a 16-bit register"] = (GENERIC16, X, None, launch_observe("st.u64 [%h] with %h = 64"))
TESTS["observed: addresses"] = (ADDRS, ["%x", "%y", "%z", "%t", "%a"], None, addrs_observe)

# What `ptxas` says of a narrow register with each state space: the decoder's verdicts are
# the cases of `scripts/probes/instructions.sh`; this is the record.
ASM = []
for w in ["%r1", "%h", "%c"]:
    for ss in [".shared", ".shared::cta", ".shared::cluster", ".local", ".global", ""]:
        ASM += [f"st{ss}.u32 [{w}+4], %r2;", f"st{ss}.v2.u32 [{w}], {{%r2, %r3}};"]


def assemble(line):
    src, image = os.path.join(TMP, "a.ptx"), os.path.join(TMP, "a.o")
    open(src, "w").write(HEAD + " " + line + "\n" + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode == 0: return "takes"
    msg = [l for l in r.stderr.split("\n") if l.strip()]
    return "rejects (" + (msg[0].split(": ", 1)[-1].strip() if msg else "") + ")"


def run(name):
    body, regs = TESTS[name][:2]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + outs(regs) + TAIL)
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode: return "ptxas: " + r.stderr.strip()[:300]
    try:
        o = subprocess.run([RUN, image, "k", "00", str(SIZE)], capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired: return "no end"
    if o.returncode:
        return "the launch fails" if "cuCtxSynchronize" in o.stderr else "probe: " + (o.stdout + o.stderr).strip()[:200]
    data = bytes(int(x, 16) for x in o.stdout.split())
    return list(struct.unpack_from(f"<{SLOTS}Q", data, 64))


def sass_checks():
    """The address arithmetic of `model: shared: 32-bit registers that wider operations
    wrote` survives assembly with `ptxas -O0` and runs: the disassembly has the offset added
    whole, the 64-bit add of the high bits that `cvt.u32.u64` then drops, the add that
    wraps, and the shift that drops a set bit."""
    src, image = os.path.join(TMP, "w.ptx"), os.path.join(TMP, "w.o")
    open(src, "w").write(HEAD + wide_kernel("shared", "s") + TAIL)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    sass = subprocess.run([f"{CUDA}/bin/cuobjdump", "-sass", image], capture_output=True, text=True).stdout
    return [(f"sass: the offset {WIDE_OFF:#x} is added whole (IADD ..., {WIDE_OFF:#x})", f", {WIDE_OFF:#x} ;" in sass),
            ("sass: the 64-bit add of 0xdeadbeef00000018 is there (IADD.64)",
             "0xdeadbeef00000018" in sass and "IADD.64" in sass),
            ("sass: the add that wraps is there (IADD ..., -0x100)", ", -0x100 ;" in sass),
            ("sass: the shift that drops the set bit is there (SHF.L.U32 ..., 0x3)", "SHF.L.U32" in sass and "0x20000000" in sass)]


def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for what, ok in sass_checks():
        print(("ok    " if ok else "FAIL  ") + what); fail |= not ok
    for line in ASM:
        print(f"ok    observed: ptxas {assemble(line)} `{line}` (an observation, not a check)")
    for name, (_, _, check, observe) in TESTS.items():
        got = run(name)
        if "--record" in sys.argv:
            print(f"{name}: {got if isinstance(got, str) else [hex(x) for x in got[:12]]}")
        if isinstance(got, str) and name.startswith("deviation:"):
            for what, ok in check(got):
                print(f"{'ok  ' if ok else 'FAIL'}  {name}: {what}"); fail |= not ok
            continue
        if isinstance(got, str):
            if check is None:
                print(f"ok    {name}: {got} (an observation, not a check)"); continue
            print(f"FAIL  {name}: {got}"); fail = 1; continue
        for what, ok in (check(got) if check else []):
            if ok: print(f"ok    {name}: {what}")
            else: print(f"FAIL  {name}: {what}"); fail = 1
        for what in (observe(got) if observe else []):
            print(f"ok    {name}: {what} (an observation, not a check)")
    return fail


if __name__ == "__main__":
    sys.exit(main())
