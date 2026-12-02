#!/usr/bin/env python3
"""What do the asynchronous copies do on the device?

`cp.async` "initiates an asynchronous copy operation" from global to shared memory,
`cp.async.commit_group` makes a group of the copies of a thread that are in none, and
`cp.async.wait_group N` waits "till only N or fewer of the most recent cp.async-groups
are pending" (PTX ISA 9.7.10.28.3). This runs kernels of one thread on the local GPU,
assembled by `ptxas -O0`, and compares what comes out with what was observed on
2026-12-02 (RTX 5090, CUDA 13.2). What the model takes from it is in
`PTXLean/Instructions/CpAsync.lean`; the kernels are computed by the model too, in
`Tests/Instructions/CpAsync.lean`, under the same names.

The module has a `.global` array `g` of 64 bytes that holds 1 to 64, and a `.shared` array
`s` of 64 bytes, which every kernel first fills with 0x55. `%p` is true and `%f` false.
Shown are the first 32 bytes of `s` at the end, as four words of 64 bits, or `fault` if
the launch ends with an error.

As the spec says, and as the model has it:

* `ca 16`, `cg 16`, `ca 8`, `ca 4`, `shared::cta`: the bytes are copied, 4, 8 or 16 of
  them;
* `commit, wait 0`, `two groups, wait 0`, `wait all twice`, `nothing to wait for`: groups
  and waits;
* `guard false`: an instruction whose guard fails initiates nothing;
* `destination misaligned`, `source misaligned`: an address that is not a multiple of the
  size ends the launch with a misaligned-address error. In the model the access faults.

Where the spec leaves the result open, and the model gives the step a meaning that a
theorem may use only together with `Trace.Synchronized` (`docs/design.md`, 9.1):

* `no wait`, `two groups, wait 1`, `not committed, wait 0`: the destination is loaded
  before a wait has seen the copy complete. "Reading from the destination memory location
  before the asynchronous operation completes, exhibits undefined behavior". On this
  device the copied bytes are there.

Where the model says less than the device does:

* `same destination twice`: two copies of one group to the same bytes, which is undefined
  behaviour (9.7.10.28.3.2); the device leaves what the second copied.

What the model does not define, as the device has it:

* `source size 3`, `source size constant`: the first bytes are copied and the rest of the
  destination is zero;
* `ignore source`, `do not ignore source`: zeros are copied, or the bytes.

  cp.py            compare with the recorded observations; exit status 1 on a difference
  cp.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.8
.target sm_80
.address_size 64
.global .align 16 .b8 g[64] = {""" + ", ".join(str(i) for i in range(1, 65)) + """};
.shared .align 16 .b8 s[64];
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %x; .reg .u32 %t, %n; .reg .pred %p, %f;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 setp.eq.u32 %p, %t, %t; setp.ne.u32 %f, %t, %t;
 mov.u64 %x, 0x5555555555555555;
 st.shared.u64 [s], %x; st.shared.u64 [s+8], %x; st.shared.u64 [s+16], %x; st.shared.u64 [s+24], %x;
"""
TAIL = """ ld.shared.u64 %x, [s]; st.global.u64 [%buf], %x; ld.shared.u64 %x, [s+8]; st.global.u64 [%buf+8], %x;
 ld.shared.u64 %x, [s+16]; st.global.u64 [%buf+16], %x; ld.shared.u64 %x, [s+24]; st.global.u64 [%buf+24], %x;
 ret;
}
"""
CP = "cp.async.ca.shared.global"

TESTS = {
  "ca 16": f"{CP} [s], [g], 16; cp.async.wait_all;",
  "cg 16": "cp.async.cg.shared.global [s], [g], 16; cp.async.wait_all;",
  "ca 8": f"{CP} [s+8], [g+8], 8; cp.async.wait_all;",
  "ca 4": f"{CP} [s+4], [g+12], 4; cp.async.wait_all;",
  "shared::cta": "cp.async.ca.shared::cta.global [s], [g], 8; cp.async.wait_all;",
  "commit, wait 0": f"{CP} [s], [g], 8; cp.async.commit_group; cp.async.wait_group 0;",
  "two groups, wait 0": f"{CP} [s], [g], 8; cp.async.commit_group; {CP} [s+8], [g+8], 8; cp.async.commit_group; cp.async.wait_group 0;",
  "wait all twice": f"{CP} [s], [g], 8; cp.async.wait_all; {CP} [s+16], [g+16], 8; cp.async.wait_all;",
  "nothing to wait for": "cp.async.wait_group 0; cp.async.wait_all; cp.async.commit_group;",
  "guard false": f"@%f {CP} [s], [g], 8; cp.async.wait_all;",
  "destination misaligned": f"{CP} [s+2], [g], 4; cp.async.wait_all;",
  "source misaligned": f"{CP} [s], [g+2], 4; cp.async.wait_all;",
  "no wait": f"{CP} [s], [g], 8;",
  "two groups, wait 1": f"{CP} [s], [g], 8; cp.async.commit_group; {CP} [s+8], [g+8], 8; cp.async.commit_group; cp.async.wait_group 1;",
  "not committed, wait 0": f"{CP} [s], [g], 8; cp.async.wait_group 0;",
  "same destination twice": f"{CP} [s], [g], 8; {CP} [s], [g+8], 8; cp.async.wait_all;",
  "source size 3": f"mov.u32 %n, 3; {CP} [s], [g], 8, %n; cp.async.wait_all;",
  "source size constant": f"{CP} [s], [g], 4, 2; cp.async.wait_all;",
  "ignore source": f"{CP} [s], [g], 8, %p; cp.async.wait_all;",
  "do not ignore source": f"{CP} [s], [g], 8, %f; cp.async.wait_all;",
}

# What an RTX 5090 gave: four words of 64 bits from `s`, or "fault".
EXPECTED = {
  'ca 16': [0x807060504030201, 0x100f0e0d0c0b0a09, 0x5555555555555555, 0x5555555555555555],
  'cg 16': [0x807060504030201, 0x100f0e0d0c0b0a09, 0x5555555555555555, 0x5555555555555555],
  'ca 8': [0x5555555555555555, 0x100f0e0d0c0b0a09, 0x5555555555555555, 0x5555555555555555],
  'ca 4': [0x100f0e0d55555555, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'shared::cta': [0x807060504030201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'commit, wait 0': [0x807060504030201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'two groups, wait 0': [0x807060504030201, 0x100f0e0d0c0b0a09, 0x5555555555555555, 0x5555555555555555],
  'wait all twice': [0x807060504030201, 0x5555555555555555, 0x1817161514131211, 0x5555555555555555],
  'nothing to wait for': [0x5555555555555555, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'guard false': [0x5555555555555555, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'destination misaligned': 'fault',
  'source misaligned': 'fault',
  'no wait': [0x807060504030201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'two groups, wait 1': [0x807060504030201, 0x100f0e0d0c0b0a09, 0x5555555555555555, 0x5555555555555555],
  'not committed, wait 0': [0x807060504030201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'same destination twice': [0x100f0e0d0c0b0a09, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'source size 3': [0x30201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'source size constant': [0x5555555500000201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'ignore source': [0x0, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
  'do not ignore source': [0x807060504030201, 0x5555555555555555, 0x5555555555555555, 0x5555555555555555],
}

def run(name):
    src, image = os.path.join(TMP, "c.ptx"), os.path.join(TMP, "c.o")
    open(src, "w").write(HEAD + " " + TESTS[name] + "\n" + TAIL)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    out = subprocess.run([RUN, image, "k", "00", "32", "1", "1", "1", "1", "1", "1"],
                         capture_output=True, text=True, timeout=20)
    if out.returncode != 0: return "fault"
    return list(struct.unpack_from("<4Q", bytes(int(x, 16) for x in out.stdout.split()), 0))

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name in TESTS:
        got = run(name)
        show = repr(got) if got == "fault" else "[" + ", ".join(hex(v) for v in got) + "]"
        if "--record" in sys.argv: print(f"  {name!r}: {show},")
        elif got == EXPECTED.get(name): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {show}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
