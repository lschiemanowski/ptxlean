#!/usr/bin/env python3
"""What does `vote.sync` do on the device?

"`vote.sync` will cause executing thread to wait until all non-exited threads corresponding
to `membermask` have executed `vote.sync` with the same qualifiers and same `membermask`
value before resuming execution", and then "performs a reduction of the source predicate
across all non-exited threads in `membermask`" (PTX ISA 9.7.15.10). This runs kernels on the
local GPU, assembled by `ptxas -O0`, and compares what comes out with what was observed on
2026-12-02 (RTX 5090, CUDA 13.2). What the model takes from it is in
`PTXLean/Instructions/Vote.lean`; the kernels are computed by the model too, in
`Tests/Instructions/Vote.lean`, under the same names.

One CTA; thread `t` has `%t` = `t`, and the predicates `%true`, `%false`, `%ne5`
(`t != 5`), `%lt7`, `%lt16` and `%lt20`. Each kernel leaves a word in `%d`, the ballot or
the predicate as 1 or 0, which thread `t` stores at `4 t`. Shown are those words,
shortened to runs: (first thread, last thread, word).

* `all`, `all, one false`, `any, one false`, `uni, one false`, `any, none`, `uni, none`:
  the three reductions over a whole warp;
* `ballot`, `ballot, negated`, `all, negated`: bit `j` of a ballot is the predicate of
  lane `j`, and `!` complements the predicate a thread brings;
* `two groups`: the lanes below 16 name the mask `0xffff` and the others `0xffff0000`.
  Each group votes among its own, and a lane outside the mask "will contribute a 0";
* `partial warp`: 20 threads and the mask `0xffffffff`: the lanes that have no thread are
  not waited for and contribute nothing;
* `two warps`: 64 threads, each warp for itself.

  vote.py            compare with the recorded observations; exit status 1 on a difference
  vote.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")

HEAD = """.version 7.0
.target sm_80
.address_size 64
.visible .entry k(.param .u64 pbuf) {
 .reg .u64 %buf, %o; .reg .u32 %t, %d, %m; .reg .pred %true, %false, %ne5, %lt7, %lt16, %lt20, %q;
 ld.param.u64 %buf, [pbuf];
 mov.u32 %t, %tid.x;
 setp.eq.u32 %true, %t, %t; setp.ne.u32 %false, %t, %t; setp.ne.u32 %ne5, %t, 5;
 setp.lt.u32 %lt7, %t, 7; setp.lt.u32 %lt16, %t, 16; setp.lt.u32 %lt20, %t, 20;
 mov.u32 %d, 0xdead;
"""
TAIL = """ cvt.u64.u32 %o, %t; shl.b64 %o, %o, 2; add.u64 %o, %buf, %o;
 st.global.u32 [%o], %d;
 ret;
}
"""
ALL = "0xffffffff"
def mode(m, a, mask=ALL): return f" vote.sync.{m}.pred %q, {a}, {mask};\n selp.u32 %d, 1, 0, %q;\n"
def ballot(a, mask=ALL): return f" vote.sync.ballot.b32 %d, {a}, {mask};\n"
HALVES = " mov.u32 %m, 0xffff0000;\n @%lt16 mov.u32 %m, 0xffff;\n"

# name -> (threads, body)
TESTS = {
  "all": (32, mode("all", "%true")),
  "all, one false": (32, mode("all", "%ne5")),
  "any, one false": (32, mode("any", "%ne5")),
  "uni, one false": (32, mode("uni", "%ne5")),
  "any, none": (32, mode("any", "%false")),
  "uni, none": (32, mode("uni", "%false")),
  "ballot": (32, ballot("%lt7")),
  "ballot, negated": (32, ballot("!%lt7")),
  "all, negated": (32, mode("all", "!%false")),
  "two groups": (32, HALVES + ballot("%lt7", "%m")),
  "two groups, all": (32, HALVES + mode("all", "%lt20", "%m")),
  "partial warp": (20, ballot("%true")),
  "partial warp, all": (20, mode("all", "%true")),
  "two warps": (64, ballot("%lt7")),
}

# What an RTX 5090 gave.
EXPECTED = {
  'all': [(0, 31, 0x1)],
  'all, one false': [(0, 31, 0x0)],
  'any, one false': [(0, 31, 0x1)],
  'uni, one false': [(0, 31, 0x0)],
  'any, none': [(0, 31, 0x0)],
  'uni, none': [(0, 31, 0x1)],
  'ballot': [(0, 31, 0x7f)],
  'ballot, negated': [(0, 31, 0xffffff80)],
  'all, negated': [(0, 31, 0x1)],
  'two groups': [(0, 15, 0x7f), (16, 31, 0x0)],
  'two groups, all': [(0, 15, 0x1), (16, 31, 0x0)],
  'partial warp': [(0, 19, 0xfffff)],
  'partial warp, all': [(0, 19, 0x1)],
  'two warps': [(0, 31, 0x7f), (32, 63, 0x0)],
}

def run(name):
    threads, body = TESTS[name]
    src, image = os.path.join(TMP, "v.ptx"), os.path.join(TMP, "v.o")
    open(src, "w").write(HEAD + body + TAIL)
    subprocess.run([f"{CUDA}/bin/ptxas", "-O0", "-arch=sm_120", "-o", image, src], check=True)
    out = subprocess.run([RUN, image, "k", "00", str(4 * threads), "1", "1", "1", str(threads), "1", "1"],
                         capture_output=True, text=True, timeout=20, check=True).stdout
    data = bytes(int(x, 16) for x in out.split())
    words = list(struct.unpack_from(f"<{threads}I", data, 0))
    runs, t = [], 0
    while t < threads:
        u = t
        while u + 1 < threads and words[u + 1] == words[t]: u += 1
        runs.append((t, u, words[t])); t = u + 1
    return runs

def main():
    subprocess.run(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"), f"-I{CUDA}/include", "-lcuda"],
                   check=True)
    fail = 0
    for name in TESTS:
        got = run(name)
        show = "[" + ", ".join(f"({a}, {b}, {hex(w)})" for a, b, w in got) + "]"
        if "--record" in sys.argv: print(f"  {name!r}: {show},")
        elif got == EXPECTED.get(name): print(f"ok    {name}")
        else: print(f"FAIL  {name}: got {show}"); fail = 1
    return fail

if __name__ == "__main__":
    sys.exit(main())
