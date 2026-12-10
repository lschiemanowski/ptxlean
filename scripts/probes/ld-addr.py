#!/usr/bin/env python3
"""`ld` through an address register of less than 64 bits, on the device (PTX ISA 9.7.10.8).

"[reg]: an integer or bit-size type register reg containing a byte address";
"[reg+immOff]: a sum of register reg containing a byte address plus a constant integer
byte offset (signed, 32-bit)"; "Addresses are zero-extended to the specified width as
needed, and truncated if the register width exceeds the state space address width for the
target architecture" (6.4.1). This runs kernels of one thread on the local GPU, the module
assembled by `ptxas -O0`, which is the toolchain the model is of, and compares what comes
out with what the text says, read here in Python, and not with the model. The kernels whose
names begin with `model:` are run by the model too, in `Tests/Instructions/LdAddr.lean`,
under the same names.

Where the variables are is the device's: the checks are relations between addresses and
the bytes read through them. Each address register is filled by `mov` of a variable with a
32-bit type (`Instructions/Mov.lean`), by `cvt` from it, and by integer arithmetic. A
variable is written through its 64-bit address before it is read through a narrow one.

**Checked** (a line that begins with `ok` or `FAIL`):

* *the compiled kernel*: the lines `nvcc` writes for a `.shared` array: `mov.b32 %r19, s`,
  arithmetic on `%r19`, `ld.shared.b32 %r22, [%r20]`, with the store `st.shared.b32 [%r20],
  %r21` through the 64-bit address of `s` (`model:`) and as written (`device:`, as the model
  does not define a store through a narrow register); and the same bytes read through the
  64-bit address of `s`;
* *each space*: for `.shared`, `.shared::cta`, `.shared::cluster` (a launch without a
  cluster), `.local` and `.const`, with a `.u32`, a `.s32` and a `.b32` register, a load
  through `[r+8]`, `[r+-4]`, `[r]`, and `[r+2147483632]` where the sum carries out of 32 bits;
* *vectors*: `ld.shared.v4.u32`, `ld.local.v2.u32` and `ld.const.v2.u64` through a 32-bit
  register with an offset;
* *32 bits against the faults of D31*: an offset with bits above 8 and above 16, a register
  that `cvt.u32.u64` cut from a value with high bits, and one a wrapping `add.u32` wrote,
  each reading `s+8` (`device:`);
* *D31* (`docs/deviations.md`), as recorded, `device:`: with an 8-bit register of 0 the
  offset 1032 is cut to 8 bits (`IADD R0, R0, 0x8`) and the load does not read `s+8`; with a
  16-bit register of 0 the offset 66568 is cut to 16 bits (`IADD R0, R0, 0x408`) and the
  load reads `s+8`, where the text has `0x10408`; `cvt.u8.u32` of `0x408` leaves the
  machine register as it is (`MOV R0, R0`) and `[%c]` reads `s+8`, where the text has 8;
  `cvt.u16.u32` of `0x10408` likewise, and the launch fails. The model refuses every
  register of 16 or 8 bits; the cases where the value and the offset fit agree with the
  text and are kept as checks of the device (`device: 16 bits, refused (D31)`: a `.u16`
  and a `.s16` register with the address of `s` and of `hi`, whose top bit is set, offsets
  0, 8, 16; `device: 8 bits, refused (D31)`: a `.u8` register with an address of `c`);
* a guard that holds and one that does not;
* *the assembler*: `ld.global.u32` and `ld.u32` through a 32-bit register are rejected
  under 64-bit addressing for `sm_120`, `sm_80` and `sm_75`, with the warning "Program uses
  32-bit address ... conflicting with .address_size 64" and then "32-Bit ABI (--machine 32
  or 32-Bit addressing) is not supported on sm_90 or higher architectures" (`sm_120`) or
  "32-Bit compilation is no longer supported" (`sm_80`, `sm_75`).

**Observed** (a line that begins with `ok` whatever it shows): a sum that carries out of 16 bits; `ld.param` through
a 32-bit register with the address of the kernel parameter (the model does not define
`ld.param` through a register); a load from global memory and through a generic address
with a register of 16 bits and of 8 bits holding 64 (`ptxas` takes these); what
`mov.u32` gives for each variable. And of the other instructions that use the address
operand, which do not take a narrow register in the model yet, for their own units: which
forms `ptxas` takes with a register of 32, 16 and 8 bits; stores through a 32-bit register
to `.shared`, `.shared::cta`, `.shared::cluster` and `.local`, scalar and `st.local.v2`;
and `cp.async`, `cp.async.bulk`, `mbarrier` and `cp.async.mbarrier.arrive` at 32-bit shared
addresses.

  ld-addr.py            compare with the text; exit status 1 on a difference
  ld-addr.py --record   print the values of every kernel
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
M64, M32 = 2 ** 64, 2 ** 32

# The bytes of the constant array `c`: 1, 8, 15, ...
CONST = [(7 * k + 1) % 256 for k in range(64)]
# The first 64 bytes of the host buffer: the words 0x1000 + k; global `g` holds 1 to 64.
HOST = b"".join(struct.pack("<Q", 0x1000 + k) for k in range(8))
SLOTS = 48
SIZE = 64 + 8 * SLOTS
CARRY = 2 ** 31 - 16      # the offset of the sum that carries out of 32 bits

HEAD = """.version 9.2
.target sm_120
.address_size 64
.global .align 16 .b8 g[64] = {%s};
.const .align 16 .b8 c[64] = {%s};
.shared .align 16 .b8 s[64];
.shared .align 16 .b8 pad[32768];
.shared .align 16 .b8 hi[16];
.shared .align 8 .b64 mb;
.visible .entry k(.param .u64 pbuf) {
 .local .align 16 .b8 l[64];
 .reg .u64 %%x, %%y, %%z, %%t, %%a, %%b, %%e, %%k, %%m, %%n, %%buf, %%res;
 .reg .u32 %%r1, %%r2, %%r3, %%r4, %%r5, %%r19, %%r20, %%r21, %%r22, %%r23;
 .reg .s32 %%si;
 .reg .b32 %%bi;
 .reg .u16 %%h;
 .reg .s16 %%hs;
 .reg .u8 %%c;
 .reg .v4 .u32 %%v4;
 .reg .v2 .u32 %%v2;
 .reg .v2 .u64 %%vd;
 .reg .pred %%p, %%q;
 ld.param.u64 %%buf, [pbuf];
""" % (", ".join(str(k + 1) for k in range(64)), ", ".join(str(b) for b in CONST))
# After the body: the result registers go to the buffer the host passed, from byte 64 on.
TAIL = " ret;\n}\n"


def outs(regs):
    return " add.u64 %res, %buf, 64;\n" + "".join(f" st.global.u64 [%res+{8 * i}], {r};\n" for i, r in enumerate(regs))


def word(bs, off, n=8):
    return int.from_bytes(bytes(bs[off:off + n]), "little")


# The compiled kernel, as `nvcc` writes it (`%r21` the value, `%r19` the address). The model
# defines no store through a 32-bit register (`st` is not this unit's), so the kernel it runs
# stores through the 64-bit address of `s` and loads through `%r20`; the lines as written
# run on the device only.
COMPILED = (" mov.u32 %r21, 0x5a5a1234;\n mov.b32 %r19, s;\n add.s32 %r20, %r19, 8;\n"
            " mov.u64 %a, s;\n st.shared.b32 [%a+8], %r21;\n ld.shared.b32 %r22, [%r20];\n"
            " ld.shared.b32 %r23, [%a+8];\n"
            " cvt.u64.u32 %x, %r22;\n cvt.u64.u32 %y, %r23;\n")
COMPILED_AS_WRITTEN = (" mov.u32 %r21, 0x5a5a1234;\n mov.b32 %r19, s;\n add.s32 %r20, %r19, 8;\n"
                       " st.shared.b32 [%r20], %r21;\n ld.shared.b32 %r22, [%r20];\n"
                       " mov.u64 %a, s;\n ld.shared.b32 %r23, [%a+8];\n"
                       " cvt.u64.u32 %x, %r22;\n cvt.u64.u32 %y, %r23;\n")


def compiled_check(v):
    return [("ld.shared.b32 through %r20 = %r19 + 8 reads what was stored at s+8", v[0] == 0x5a5a1234),
            ("and the 64-bit address of s plus 8 reads the same bytes", v[1] == 0x5a5a1234)]


def compiled_as_written_check(v):
    return [("st.shared.b32 [%r20], %r21 then ld.shared.b32 %r22, [%r20] gives the value back", v[0] == 0x5a5a1234),
            ("and the 64-bit address of s plus 8 reads the same bytes", v[1] == 0x5a5a1234)]


# Per space: how `ld` names the space, the variable, whether it is written.
SPACES = [("shared", "s", True), ("shared::cta", "s", True), ("shared::cluster", "s", True),
          ("local", "l", True), ("const", "c", False)]
STORED = [0x1111111111111111 * k for k in range(1, 5)]
REG = {"u32": "%r1", "s32": "%si", "b32": "%bi"}
ADD = {"u32": "u32", "s32": "s32", "b32": "u32"}     # `add` has no bit type


def space_kernel(space, var, store, rty):
    """`%x` to `%t`: loads of 8 bytes at var+8 through [r+8] (r = var), [r+-4]
    (r = var+12), [r] (r = var+8), [r+CARRY] (r = var+8-CARRY modulo 2^32); `%a`: the
    address of var in 64 bits, through which a writable variable is first written."""
    reg, at = REG[rty], ADD[rty]
    named = space.split("::")[0]
    body = f" mov.u64 %a, {var};\n"
    if store:
        body += f" st.{named}.u64 [%a+8], {STORED[0]};\n"
    return body + (f" mov.{rty} {reg}, {var};\n ld.{space}.u64 %x, [{reg}+8];\n"
                   f" add.{at} {reg}, {reg}, 12;\n ld.{space}.u64 %y, [{reg}+-4];\n"
                   f" add.{at} {reg}, {reg}, -4;\n ld.{space}.u64 %z, [{reg}];\n"
                   f" sub.{at} {reg}, {reg}, {CARRY};\n ld.{space}.u64 %t, [{reg}+{CARRY}];\n")


def space_check(space, var, store, rty):
    def check(v):
        want = STORED[0] if store else word(CONST, 8)
        return [(f"[r+8] with r the .{rty} address of {var} reads {var}+8", v[0] == want),
                ("[r+-4] with r = var+12 reads var+8", v[1] == want),
                ("[r] with r = var+8 reads var+8", v[2] == want),
                (f"[r+{CARRY}] with r = var+8-{CARRY} modulo 2^32, a sum that carries out of 32 bits, reads var+8",
                 v[3] == want),
                ("the address of the variable is below 2^32", v[4] < M32)]
    return check


def store_kernel(space, var, rty):
    """Stores through [r+16], [r+-4] (r = var+28) and [r+CARRY] (r = var+32-CARRY), read
    through the 64-bit address into `%b`, `%e`, `%k`."""
    reg, at = REG[rty], ADD[rty]
    named = space.split("::")[0]
    return (f" mov.u64 %a, {var};\n mov.{rty} {reg}, {var};\n st.{space}.u64 [{reg}+16], {STORED[1]};\n"
            f" add.{at} {reg}, {reg}, 28;\n st.{space}.u64 [{reg}+-4], {STORED[2]};\n"
            f" add.{at} {reg}, {reg}, {4 - CARRY};\n st.{space}.u64 [{reg}+{CARRY}], {STORED[3]};\n"
            f" ld.{named}.u64 %b, [%a+16];\n ld.{named}.u64 %e, [%a+24];\n ld.{named}.u64 %k, [%a+32];\n")


def store_observe(space, rty):
    return lambda v: [f"[r+16], [r+-4] and [r+{CARRY}], a sum that carries out of 32 bits: "
                      f"{'each at the address extended with zeros' if v[:3] == STORED[1:4] else [hex(x) for x in v[:3]]}"]


VECTORS = (" mov.u64 %a, s;\n st.shared.v2.u64 [%a+16], {%a, %buf};\n"
           " mov.u32 %r1, s;\n ld.shared.v4.u32 %v4, [%r1+16];\n"
           " cvt.u64.u32 %x, %v4.x;\n cvt.u64.u32 %y, %v4.y;\n cvt.u64.u32 %z, %v4.z;\n cvt.u64.u32 %t, %v4.w;\n"
           " mov.u32 %r2, l;\n mov.u32 %r3, 0x01020304;\n mov.u32 %r4, 0x05060708;\n"
           " mov.u64 %b, l;\n st.local.v2.u32 [%b+8], {%r3, %r4};\n ld.local.v2.u32 %v2, [%r2+8];\n"
           " ld.local.u64 %b, [%b+8];\n cvt.u64.u32 %e, %v2.x;\n cvt.u64.u32 %k, %v2.y;\n"
           " mov.u32 %r5, c;\n ld.const.v2.u64 %vd, [%r5+16];\n mov.u64 %m, %vd.x;\n mov.u64 %n, %vd.y;\n")
VECTOR_REGS = ["%x", "%y", "%z", "%t", "%a", "%buf", "%b", "%e", "%k", "%m", "%n"]


def vectors_check(v):
    a, buf = v[4], v[5]
    return [("ld.shared.v4.u32 through [r+16] reads the four words at s+16, the first lowest",
             [v[0], v[1], v[2], v[3]] == [a % M32, a // M32, buf % M32, buf // M32]),
            ("ld.local.v2.u32 through [r+8] reads the two words at l+8, the first lowest",
             v[6] == 0x0506070801020304 and v[7] == 0x01020304 and v[8] == 0x05060708),
            ("ld.const.v2.u64 through [r+16] reads c+16 and c+24", v[9] == word(CONST, 16) and v[10] == word(CONST, 24))]


STORE_VECTOR = (" mov.u32 %r2, l;\n mov.u32 %r3, 0x01020304;\n mov.u32 %r4, 0x05060708;\n"
                " st.local.v2.u32 [%r2+8], {%r3, %r4};\n mov.u64 %b, l;\n ld.local.u64 %x, [%b+8];\n")


def store_vector_observe(v):
    return [f"st.local.v2.u32 through [r+8]: l+8 holds {v[0]:#x}"
            f"{' (the two words, the first lowest)' if v[0] == 0x0506070801020304 else ''}"]


NARROW = (" mov.u64 %a, s;\n st.shared.u64 [%a+8], 77;\n st.shared.u64 [%a], 66;\n st.shared.u64 [%a+16], 55;\n"
          " mov.u32 %r1, s;\n cvt.u16.u32 %h, %r1;\n ld.shared.u64 %x, [%h+8];\n ld.shared.u64 %y, [%h];\n"
          " ld.shared.u64 %z, [%h+16];\n"
          # A .s16 register whose top bit is set: the address of `hi`, after `pad`, which the
          # kernel names so that `ptxas` keeps it.
          " mov.u64 %e, pad;\n mov.u64 %b, hi;\n st.shared.u64 [%b], 88;\n"
          " mov.u32 %r2, hi;\n cvt.u16.u32 %hs, %r2;\n ld.shared.u64 %t, [%hs];\n")
NARROW_REGS = ["%x", "%y", "%z", "%t", "%a", "%b", "%e"]


def narrow_check(v):
    return [("a .u16 register with the address of s: [h+8] reads s+8", v[0] == 77),
            ("[h] reads s", v[1] == 66),
            ("[h+16] reads s+16", v[2] == 55),
            ("the address of hi has the top bit of 16 bits set", 2 ** 15 <= v[5] < 2 ** 16),
            ("a .s16 register holding it is extended with zeros: [hs] reads hi", v[3] == 88)]


# D31: what the device does with a register of 16 or 8 bits, against 6.4.1. Each kernel first
# stores 77 to s+8 (at 0x408 on this device) and then loads through the narrow register;
# `%x` is what the load gives, `failed` where the launch fails.
PUT = " mov.u64 %a, s;\n st.shared.u64 [%a+8], 77;\n"
D31 = {
    # (1) `ptxas` keeps only the low 8 (16) bits of the offset. A clean register of 0, as
    # `cvt` of 0 writes it: by the text `[c+1032]` is 0x408, s+8; the device adds 0x08.
    "device: D31, an 8-bit register and an offset with bits above 8":
        (PUT + " mov.u32 %r1, 0;\n cvt.u8.u32 %c, %r1;\n ld.shared.u64 %x, [%c+1032];\n",
         lambda v: v != "failed" and v[0] != 77),
    # By the text `[h+66568]` is 0x10408, past the shared memory; the device adds 0x408.
    "device: D31, a 16-bit register and an offset with bits above 16":
        (PUT + " mov.u32 %r1, 0;\n cvt.u16.u32 %h, %r1;\n ld.shared.u64 %x, [%h+66568];\n",
         lambda v: v != "failed" and v[0] == 77),
    # (2) The address is the whole machine register. `cvt.u8.u32` of 0x408 is 8 by the text
    # (the address 8); the device reads at 0x408, s+8.
    "device: D31, an 8-bit register written by cvt from a wider value":
        (PUT + " mov.u32 %r1, 0x408;\n cvt.u8.u32 %c, %r1;\n ld.shared.u64 %x, [%c];\n",
         lambda v: v != "failed" and v[0] == 77),
    # `cvt.u16.u32` of 0x10408 is 0x408 by the text, s+8; the device takes 0x10408 and the
    # launch fails.
    "device: D31, a 16-bit register written by cvt from a wider value":
        (PUT + " mov.u32 %r1, 0x10408;\n cvt.u16.u32 %h, %r1;\n ld.shared.u64 %x, [%h];\n",
         lambda v: v == "failed"),
}
# Neither fault with a register of 32 bits: offsets with bits above 8 and above 16, a value
# that `cvt.u32.u64` cut from 64 bits with high bits set, and one an `add.u32` wrapped. Each
# reads s+8.
WIDE32 = {
    "device: 32 bits, offsets with bits above 8 and 16":
        (PUT + " mov.u32 %r1, s;\n sub.u32 %r1, %r1, 0x12300;\n ld.shared.u64 %x, [%r1+74504];\n",
         lambda v: v != "failed" and v[0] == 77),
    "device: 32 bits, written by cvt.u32.u64 of a value with high bits":
        (PUT + " mov.u64 %b, s;\n add.u64 %b, %b, 0xabcd000000000008;\n cvt.u32.u64 %r1, %b;\n"
               " ld.shared.u64 %x, [%r1];\n",
         lambda v: v != "failed" and v[0] == 77),
    "device: 32 bits, written by an add.u32 that wraps":
        (PUT + " mov.u32 %r1, s;\n add.u32 %r1, %r1, 0xffffff08;\n add.u32 %r1, %r1, 0x100;\n"
               " ld.shared.u64 %x, [%r1];\n",
         lambda v: v != "failed" and v[0] == 77),
}


def d31_check(test):
    return lambda v: [(f"as recorded on 2026-12-09", test(v))]


for _k in D31: D31[_k] = (D31[_k][0], d31_check(D31[_k][1]))
for _k in WIDE32: WIDE32[_k] = (WIDE32[_k][0], d31_check(WIDE32[_k][1]))


# A sum that carries out of 16 bits: 0xfff8 + 1032 is 0x10400 extended with zeros, past the
# shared memory of the kernel, and 0x400, the address of `s`, if cut to 16 bits.
CARRY16 = (" mov.u64 %a, s;\n st.shared.u64 [%a], 66;\n mov.u16 %h, 0xfff8;\n ld.shared.u64 %x, [%h+1032];\n")


def carry16_observe(v):
    return [f"ld.shared through a .u16 register 0xfff8 + 1032: {v[0]:#x}"
            f"{' (s: the sum cut to 16 bits)' if v[0] == 66 else ''}"]


BYTE = (" mov.u32 %r1, c;\n add.u32 %r1, %r1, 8;\n cvt.u8.u32 %c, %r1;\n ld.const.u64 %x, [%c];\n"
        " ld.const.u64 %y, [%c+8];\n mov.u64 %a, c;\n")


def byte_check(v):
    if v[2] + 16 >= 256:
        return [("the address of c is below 240, so an 8-bit register can hold c+8 and c+16", False)]
    return [("a .u8 register with the address c+8: [c] reads c+8", v[0] == word(CONST, 8)),
            ("and [c+8] reads c+16", v[1] == word(CONST, 16))]


ASYNC = (" mov.u32 %r1, s;\n mov.u32 %r2, mb;\n"
         " cp.async.ca.shared.global [%r1+16], [%buf+8], 8;\n cp.async.commit_group;\n cp.async.wait_all;\n"
         " ld.shared.u64 %x, [%r1+16];\n"
         " mbarrier.init.shared.b64 [%r2], 1;\n"
         " cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%r1+32], [%buf+16], 16, [%r2];\n"
         " mbarrier.arrive.expect_tx.shared.b64 _, [%r2], 16;\n"
         "WAIT1:\n mbarrier.try_wait.parity.shared.b64 %p, [%r2], 0;\n @!%p bra WAIT1;\n"
         " ld.shared.u64 %y, [%r1+32];\n ld.shared.u64 %z, [%r1+40];\n"
         " cp.async.ca.shared.global [%r1+48], [%buf+32], 8;\n cp.async.mbarrier.arrive.noinc.shared.b64 [%r2];\n"
         "WAIT2:\n mbarrier.try_wait.parity.shared.b64 %p, [%r2], 1;\n @!%p bra WAIT2;\n"
         " ld.shared.u64 %t, [%r1+48];\n")


def async_observe(v):
    yes = lambda b: "as the text says" if b else "otherwise"
    return [f"cp.async.ca.shared.global to [r+16], r the 32-bit address of s: {yes(v[0] == 0x1001)}",
            f"cp.async.bulk to [r+32], tracked by mbarrier.init, .arrive.expect_tx and .try_wait.parity "
            f"at the 32-bit address of mb: {yes(v[1] == 0x1002 and v[2] == 0x1003)}",
            f"cp.async.mbarrier.arrive.noinc.shared at the 32-bit address of mb: {yes(v[3] == 0x1004)}"]


GUARDS = (" mov.u64 %a, s;\n st.shared.u64 [%a], 5;\n st.shared.u64 [%a+8], 6;\n"
          " setp.eq.u64 %p, %buf, 0;\n setp.ne.u64 %q, %buf, 0;\n mov.u32 %r1, s;\n"
          " mov.u64 %x, 7;\n @%p ld.shared.u64 %x, [%r1+8];\n mov.u64 %y, 7;\n @%q ld.shared.u64 %y, [%r1];\n")


def guards_check(v):
    return [("a load under a guard that does not hold leaves the destination", v[0] == 7),
            ("one under a guard that holds loads", v[1] == 5)]


PARAM = " mov.u32 %r1, pbuf;\n ld.param.u64 %x, [%r1];\n"


def param_observe(v):
    return [f"ld.param through the 32-bit address of the kernel parameter: "
            f"{'the pointer the host passed' if v[0] == v[1] else hex(v[0])}"]


GLOBAL16 = " mov.u16 %h, 64;\n ld.global.u64 %x, [%h];\n"
GENERIC16 = " mov.u16 %h, 64;\n ld.u64 %x, [%h];\n"
GLOBAL8 = " mov.u16 %h, 64;\n cvt.u8.u16 %c, %h;\n ld.global.u64 %x, [%c];\n"
GENERIC8 = " mov.u16 %h, 64;\n cvt.u8.u16 %c, %h;\n ld.u64 %x, [%c];\n"


def value_observe(what):
    return lambda v: [f"{what}: {v[0]:#x}"]


VARS = ["s", "pad", "hi", "mb", "l", "c", "pbuf"]
ADDRS = "".join(f" mov.u32 %r1, {var};\n cvt.u64.u32 {reg}, %r1;\n"
                for var, reg in zip(VARS, ["%x", "%y", "%z", "%t", "%a", "%b", "%e"]))


def addrs_observe(v):
    return [f"mov.u32 of {var}: {v[i]:#x}" for i, var in enumerate(VARS)]


# name -> (body, result registers, checks or None, observations or None)
X = ["%x"]
TESTS = {"model: compiled kernel": (COMPILED, ["%x", "%y"], compiled_check, None),
         "device: compiled kernel as written": (COMPILED_AS_WRITTEN, ["%x", "%y"], compiled_as_written_check, None)}
for space, var, store in SPACES:
    for rty in ["u32", "s32", "b32"]:
        TESTS[f"model: {space} through a .{rty} register"] = (space_kernel(space, var, store, rty),
                                                              ["%x", "%y", "%z", "%t", "%a"],
                                                              space_check(space, var, store, rty), None)
TESTS["model: vectors"] = (VECTORS, VECTOR_REGS, vectors_check, None)
TESTS["device: 16 bits, refused (D31)"] = (NARROW, NARROW_REGS, narrow_check, None)
TESTS["observed: a sum that carries out of 16 bits"] = (CARRY16, X, None, carry16_observe)
TESTS["device: 8 bits, refused (D31)"] = (BYTE, ["%x", "%y", "%a"], byte_check, None)
for name, (body, check) in D31.items():
    TESTS[name] = (body, ["%x"], check, None)
for name, (body, check) in WIDE32.items():
    TESTS[name] = (body, ["%x"], check, None)
TESTS["model: guards"] = (GUARDS, ["%x", "%y"], guards_check, None)
TESTS["observed: ld.param through a 32-bit register"] = (PARAM, ["%x", "%buf"], None, param_observe)
TESTS["observed: ld.global through a 16-bit register"] = (GLOBAL16, X, None, value_observe("ld.global.u64 from [%h] with %h = 64"))
TESTS["observed: a generic address in a 16-bit register"] = (GENERIC16, X, None, value_observe("ld.u64 from [%h] with %h = 64"))
TESTS["observed: ld.global through an 8-bit register"] = (GLOBAL8, X, None, value_observe("ld.global.u64 from [%c] with %c = 64"))
TESTS["observed: a generic address in an 8-bit register"] = (GENERIC8, X, None, value_observe("ld.u64 from [%c] with %c = 64"))
TESTS["observed: addresses"] = (ADDRS, ["%x", "%y", "%z", "%t", "%a", "%b", "%e"], None, addrs_observe)
# Of the other instructions that use the address operand, for their own units.
for space, var, _ in SPACES[:4]:
    for rty in ["u32", "s32", "b32"]:
        TESTS[f"observed: st.{space} through a .{rty} register"] = (store_kernel(space, var, rty), ["%b", "%e", "%k"],
                                                                    None, store_observe(space, rty))
TESTS["observed: st.local.v2.u32 through a 32-bit register"] = (STORE_VECTOR, X, None, store_vector_observe)
TESTS["observed: asynchronous copies and mbarrier at 32-bit shared addresses"] = (
    ASYNC, ["%x", "%y", "%z", "%t"], None, async_observe)

# What `ptxas` takes of the other instructions that use the address operand, with a register
# of 32 (`%r1`), 16 (`%h`) and 8 bits (`%c`): for their own units; not checks of this unit.
ASM = []
for w in ["%r1", "%h", "%c"]:
    ASM += [f"st.shared.u32 [{w}], %r2;", f"st.local.u32 [{w}], %r2;", f"st.global.u32 [{w}], %r2;",
            f"st.u32 [{w}], %r2;", f"atom.global.add.u32 %r2, [{w}], 1;", f"atom.shared.add.u32 %r2, [{w}], 1;",
            f"atom.add.u32 %r2, [{w}], 1;", f"mbarrier.init.shared.b64 [{w}], 1;", f"mbarrier.init.b64 [{w}], 1;",
            f"cp.async.ca.shared.global [{w}], [%x], 4;", f"cp.async.ca.shared.global [%x], [{w}], 4;",
            f"cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [{w}], [%x], 16, [%r3];",
            f"cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%r3], [{w}], 16, [%r3];",
            f"cp.async.mbarrier.arrive.shared.b64 [{w}];", f"cp.async.mbarrier.arrive.b64 [{w}];",
            f"discard.global.L2 [{w}], 128;", f"discard.L2 [{w}], 128;"]


def assemble(line, arch="sm_120", whole=False):
    src, image = os.path.join(TMP, "a.ptx"), os.path.join(TMP, "a.o")
    open(src, "w").write((HEAD + " " + line + "\n" + TAIL).replace("sm_120", arch))
    r = subprocess.run([f"{CUDA}/bin/ptxas", "-O0", f"-arch={arch}", "-o", image, src],
                       capture_output=True, text=True)
    if r.returncode == 0: return "takes"
    msg = [l.split(": ", 1)[-1].strip() for l in r.stderr.split("\n") if l.strip()]
    if whole: return "rejects (" + " / ".join(msg) + ")"
    return "rejects (" + (msg[0] if msg else "") + ")"


# What `ptxas` says of a 32-bit register with global memory and a generic address under
# 64-bit addressing, on the test device's target and on two below `sm_90`: the decoder calls
# these invalid on every target. Checked, as recorded on 2026-12-09.
WARN = "Program uses 32-bit address on line '24' which is conflicting with .address_size 64"
ABI = {"sm_120": "32-Bit ABI (--machine 32 or 32-Bit addressing) is not supported on sm_90 or higher architectures.",
       "sm_80": "32-Bit compilation is no longer supported", "sm_75": "32-Bit compilation is no longer supported"}
ASM_CHECKS = [(line, arch) for arch in ["sm_120", "sm_80", "sm_75"]
              for line in ["ld.global.u32 %r2, [%r1];", "ld.u32 %r2, [%r1];"]]


def run(name):
    body, regs = TESTS[name][:2]
    src, image = os.path.join(TMP, "t.ptx"), os.path.join(TMP, "t.o")
    open(src, "w").write(HEAD + body + outs(regs) + TAIL)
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
    for line, arch in ASM_CHECKS:
        got = assemble(line, arch, whole=True)
        ok = WARN in got and ABI[arch] in got
        print(f"{'ok   ' if ok else 'FAIL '} ptxas -arch={arch} rejects `{line}`: {got}")
        fail |= not ok
    for line in ASM:
        print(f"ok    observed: ptxas {assemble(line)} `{line}` (an observation, not a check)")
    for name, (_, _, check, observe) in TESTS.items():
        got = run(name)
        if "--record" in sys.argv:
            print(f"{name}: {got if isinstance(got, str) else [hex(x) for x in got[:12]]}")
        if isinstance(got, str) and got == "failed" and (name in D31 or name in WIDE32):
            got_ = got
            for what, ok in check(got_):
                print(("ok    " if ok else "FAIL  ") + f"{name}: {'the launch fails; ' if got_ == 'failed' else ''}{what}")
                fail |= not ok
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
