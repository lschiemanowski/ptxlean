#!/usr/bin/env python3
"""Which multiplications and additions does `ptxas` fuse?

"`mul`/`add` and `mul`/`sub` sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions on the target device" (PTX ISA 9.7.3.5). This runs small
programs on the local GPU in which a fused and an unfused result differ, each assembled by
the driver and by `ptxas` at `-O3`, `-O2`, `-O1`, `-O0` and with `--fmad false`, and
compares what comes out with what was observed on 2026-11-29 (RTX 5090, CUDA 13.2).

The model does not reproduce the choices seen here (`docs/design.md`, 8.6;
`PTXLean/Instructions/Floats.lean`). It allows a fusion wherever a product reaches an
addition, and these observations are what that must cover:

* `ptxas` follows a product through `mov`, also of a bit type, through `neg`, across
  branches and around a loop, and through a `.local` variable whose address is not taken;
* it does not follow it through other memory, through `abs`, `min`, `selp`, a scaling or a
  conversion, or across a call;
* a rounding modifier on either instruction, `.ftz` on one of the two only, or `.sat` on
  the `mul` prevents it; so does any other use of the product;
* with `-O0` or `--fmad false` nothing is fused.

Each test has its own copy of the inputs, so that no test shares a value with another.
Unless a test says otherwise, `a = b = 1 + 2^-12` and `c = -(1 + 2^-11)`: the exact product
`1 + 2^-11 + 2^-24` rounds to `1 + 2^-11`, so `a * b + c` is 0 if the product is rounded
first and `2^-24` (`0x33800000`) if the two are fused. The double-precision tests use
`1 + 2^-27` and `-(1 + 2^-26)`, with `2^-54` (`0x3c90000000000000`) for the fused result.

  fusion.py            compare with the recorded observations; exit status 1 on a difference
  fusion.py --record   print the observations in the form of the table below
"""
import os, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()
RUN = os.path.join(TMP, "ptxrun")
REC = 64            # bytes of input for each test
# A record: f32 a 0, b 4, c 8, cp (= -c) 12, a2 (= -a) 16, b2 20, e (2^-30) 24, one 28;
# f64 A 32, B 40, C 48; 8 bytes of scratch at 56.
DEFAULT = dict(a=0x3f800800, b=0x3f800800, c=0xbf801000, cp=0x3f801000, a2=0xbf800800,
               b2=0x3f800800, e=0x32000000, one=0x3f800000, A=0x3ff0000002000000,
               B=0x3ff0000002000000, C=0xbff0000004000000)
LOAD = ("ld.global.f32 %a, [%q]; ld.global.f32 %b, [%q+4]; ld.global.f32 %c, [%q+8]; "
        "ld.global.f32 %cp, [%q+12]; ld.global.f32 %a2, [%q+16]; ld.global.f32 %b2, [%q+20]; "
        "ld.global.f32 %e, [%q+24]; ld.global.f32 %one, [%q+28]; ld.global.f64 %A, [%q+32]; "
        "ld.global.f64 %B, [%q+40]; ld.global.f64 %C, [%q+48]; "
        "setp.eq.f32 %pt, %a, %b; setp.ne.f32 %pf, %a, %b;")
FTZ = dict(a=0x00800000, b=0x3f000000, c=0x00800000)   # a = c = 2^-126, b = 1/2
SAME = dict(a=0x3f800000, b=0x3f800000)                # two loaded values that are equal

# A group is one module: the tests of a group share a kernel, and with it the variables
# whose address is taken or not. A test: name, statements (the result in %d, or in %D for
# 64 bits), other inputs.
GROUPS = [
 ("registers and control flow", [
  ("mul; add d,t,c",                    "mul.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("mul; add d,c,t",                    "mul.f32 %t, %a, %b; add.f32 %d, %c, %t;", {}),
  ("mul.rn; add",                       "mul.rn.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("mul; add.rn",                       "mul.f32 %t, %a, %b; add.rn.f32 %d, %t, %c;", {}),
  ("mul.rz; add",                       "mul.rz.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("mul; add.rz",                       "mul.f32 %t, %a, %b; add.rz.f32 %d, %t, %c;", {}),
  ("product also stored",               "mul.f32 %t, %a, %b; st.global.f32 [%q+56], %t; add.f32 %d, %t, %c;", {}),
  ("product stored after the add",      "mul.f32 %t, %a, %b; add.f32 %d, %t, %c; st.global.f32 [%q+56], %t;", {}),
  ("product also compared",             "mul.f32 %t, %a, %b; setp.gt.f32 %lp, %t, %e; add.f32 %d, %t, %c; @!%lp mov.f32 %d, %e;", {}),
  ("product also multiplied",           "mul.f32 %t, %a, %b; mul.f32 %u, %t, %e; st.global.f32 [%q+56], %u; add.f32 %d, %t, %c;", {}),
  ("product used by two adds, first",   "mul.f32 %t, %a, %b; add.f32 %d, %t, %c; add.f32 %u, %t, %e; st.global.f32 [%q+56], %u;", {}),
  ("product used by two adds, second",  "mul.f32 %t, %a, %b; add.f32 %u, %t, %e; st.global.f32 [%q+56], %u; add.f32 %d, %t, %c;", {}),
  ("through mov",                       "mul.f32 %t, %a, %b; mov.f32 %u, %t; add.f32 %d, %u, %c;", {}),
  ("through mov.b32",                   "mul.f32 %t, %a, %b; mov.b32 %x, %t; mov.b32 %u, %x; add.f32 %d, %u, %c;", {}),
  ("other instructions between",        "mul.f32 %t, %a, %b; add.u32 %i, %i, 1; mul.f32 %u, %e, %e; st.global.f32 [%q+56], %u; add.f32 %d, %t, %c;", {}),
  ("across bra",                        "mul.f32 %t, %a, %b; bra L{n}; L{n}: add.f32 %d, %t, %c;", {}),
  ("one of two definitions reaches",    "mul.f32 %t, %a, %b; @%pt bra L{n}; mov.f32 %t, %e; L{n}: add.f32 %d, %t, %c;", {}),
  ("mul before a branch, add after",    "mul.f32 %t, %a, %b; @%pf bra L{n}; add.u32 %i, %i, 1; L{n}: add.f32 %d, %t, %c;", {}),
  ("add on one side of a branch",       "mul.f32 %t, %a, %b; mov.f32 %d, %e; @%pf bra L{n}; add.f32 %d, %t, %c; L{n}:", {}),
  ("mul on both sides of a branch",     "@%pf bra M{n}; mul.f32 %t, %a, %b; bra L{n}; M{n}: mul.f32 %t, %b, %a; L{n}: add.f32 %d, %t, %c;", {}),
  ("guarded mul",                       "mov.f32 %t, %e; @%pt mul.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("guarded add",                       "mul.f32 %t, %a, %b; mov.f32 %d, %e; @%pt add.f32 %d, %t, %c;", {}),
  ("sub d,t,-c",                        "mul.f32 %t, %a, %b; sub.f32 %d, %t, %cp;", {}),
  ("sub d,-c,t",                        "mul.f32 %t, %a, %b; sub.f32 %d, %cp, %t;", {}),
  ("neg between",                       "mul.f32 %t, %a, %b; neg.f32 %u, %t; add.f32 %d, %u, %cp;", {}),
  ("abs between",                       "mul.f32 %t, %a2, %b; abs.f32 %u, %t; add.f32 %d, %u, %c;", {}),
  ("min between",                       "mul.f32 %t, %a, %b; min.f32 %u, %t, %cp; add.f32 %d, %u, %c;", {}),
  ("selp between",                      "mul.f32 %t, %a, %b; selp.f32 %u, %t, %e, %pt; add.f32 %d, %u, %c;", {}),
  ("times two between",                 "mul.f32 %t, %a, %b; mul.f32 %u, %t, 2.0; add.f32 %d, %u, %c; add.f32 %d, %d, %c;", {}),
  ("two products, first computed first","mul.f32 %t, %a, %b; mul.f32 %u, %a2, %b2; add.f32 %d, %t, %u;", {}),
  ("two products, second computed first","mul.f32 %u, %a2, %b2; mul.f32 %t, %a, %b; add.f32 %d, %t, %u;", {}),
  ("same register: add t,t,c",          "mul.f32 %t, %a, %b; add.f32 %t, %t, %c; mov.f32 %d, %t;", {}),
  ("mul by a constant",                 "mul.f32 %t, %a, 0f3f800800; add.f32 %d, %t, %c;", {}),
  ("chain of additions",                "mul.f32 %t, %a, %b; add.f32 %u, %t, %c; add.f32 %d, %u, %e; sub.f32 %d, %d, %e;", {}),
  ("the product minus its rounding",    "mul.f32 %t, %a, %b; mul.rn.f32 %u, %a, %b; sub.f32 %d, %t, %u;", {}),
  ("mul.ftz; add",                      "mul.ftz.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("mul; add.ftz",                      "mul.f32 %t, %a, %b; add.ftz.f32 %d, %t, %c;", {}),
  ("mul.ftz; add.ftz",                  "mul.ftz.f32 %t, %a, %b; add.ftz.f32 %d, %t, %c;", {}),
  ("mul.ftz; add.ftz, subnormal product", "mul.ftz.f32 %t, %a, %b; add.ftz.f32 %d, %t, %c;", FTZ),
  ("mul; add, subnormal product",       "mul.f32 %t, %a, %b; add.f32 %d, %t, %c;", FTZ),
  ("mul.sat; add",                      "mul.sat.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("mul; add.sat",                      "mul.f32 %t, %a, %b; add.sat.f32 %d, %t, %c;", {}),
  ("bit-typed registers",               "mov.b32 %x, %a; mov.b32 %y, %b; mul.f32 %z, %x, %y; add.f32 %d, %z, %c;", {}),
  ("component of a vector register",    "mul.f32 %v.x, %a, %b; add.f32 %d, %v.x, %c;", {}),
  ("product returned by a function",    "call (%t), prod, (%a, %b); add.f32 %d, %t, %c;", {}),
  ("product passed to a function",      "mul.f32 %t, %a, %b; call (%d), plus, (%t, %c);", {}),
  ("mul and add in a device function",  "call (%d), muladd, (%a, %b, %c);", {}),
  ("product from the last round of a loop", "mov.f32 %t, %one; mov.u32 %i, 0; R{n}: add.f32 %d, %t, %c; mul.f32 %t, %a, %b; add.u32 %i, %i, 1; setp.lt.u32 %lp, %i, 2; @%lp bra R{n};", {}),
  ("a value minus itself",              "sub.f32 %d, %a, %a;", SAME),
  ("two equal loaded values subtracted","sub.f32 %d, %a, %b;", SAME),
  ("local variable, address not taken", "mul.f32 %t, %a, %b; st.local.f32 [loc], %t; ld.local.f32 %u, [loc]; add.f32 %d, %u, %c;", {}),
  ("global memory",                     "mul.f32 %t, %a, %b; st.global.f32 [%q+56], %t; ld.global.f32 %u, [%q+56]; add.f32 %d, %u, %c;", {}),
  ("f64: mul; add",                     "mul.f64 %T, %A, %B; add.f64 %D, %T, %C;", {}),
  ("f64: mul.rn; add",                  "mul.rn.f64 %T, %A, %B; add.f64 %D, %T, %C;", {}),
  ("f64: mul; add.rn",                  "mul.f64 %T, %A, %B; add.rn.f64 %D, %T, %C;", {}),
  ("f64: through mov",                  "mul.f64 %T, %A, %B; mov.f64 %U, %T; add.f64 %D, %U, %C;", {}),
  ("widened product, add.f64",          "mul.f32 %t, %a, %b; cvt.f64.f32 %T, %t; cvt.f64.f32 %U, %c; add.f64 %D, %T, %U;", {}),
  ("explicit fma.rn",                   "fma.rn.f32 %d, %a, %b, %c;", {}),
 ]),
 ("a local variable whose address is taken", [
  ("mul; add",                          "mul.f32 %t, %a, %b; add.f32 %d, %t, %c;", {}),
  ("local variable, by name",           "mul.f32 %t, %a, %b; st.local.f32 [loc], %t; ld.local.f32 %u, [loc]; add.f32 %d, %u, %c;", {}),
  ("local variable, generic by name",   "mul.f32 %t, %a, %b; st.f32 [loc], %t; ld.f32 %u, [loc]; add.f32 %d, %u, %c;", {}),
  ("local, address in a register",      "mov.u64 %r, loc; mul.f32 %t, %a, %b; st.local.f32 [%r], %t; ld.local.f32 %u, [%r]; add.f32 %d, %u, %c;", {}),
  ("local, generic address in a register", "mov.u64 %r, loc; cvta.local.u64 %r, %r; mul.f32 %t, %a, %b; st.f32 [%r], %t; ld.f32 %u, [%r]; add.f32 %d, %u, %c;", {}),
  ("local array element",               "mul.f32 %t, %a, %b; st.local.f32 [arr+8], %t; ld.local.f32 %u, [arr+8]; add.f32 %d, %u, %c;", {}),
  ("shared memory",                     "mul.f32 %t, %a, %b; st.shared.f32 [sh], %t; ld.shared.f32 %u, [sh]; add.f32 %d, %u, %c;", {}),
  ("global variable",                   "mul.f32 %t, %a, %b; st.global.f32 [gl], %t; ld.global.f32 %u, [gl]; add.f32 %d, %u, %c;", {}),
 ]),
]

CONFIGS = [("driver", None), ("-O3", ["-O3"]), ("-O2", ["-O2"]), ("-O1", ["-O1"]),
           ("-O0", ["-O0"]), ("--fmad false", ["--fmad", "false"])]

# What was observed, for each group and test: the result under each configuration.
# 0 is "not fused" in every test but those with a subnormal product and with `mul.sat`.
EXPECTED = {
  ('registers and control flow', 'mul; add d,t,c'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'mul; add d,c,t'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'mul.rn; add'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul; add.rn'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul.rz; add'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul; add.rz'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'product also stored'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'product stored after the add'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'product also compared'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'product also multiplied'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'product used by two adds, first'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'product used by two adds, second'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'through mov'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'through mov.b32'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'other instructions between'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'across bra'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'one of two definitions reaches'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul before a branch, add after'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'add on one side of a branch'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul on both sides of a branch'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'guarded mul'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'guarded add'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'sub d,t,-c'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'sub d,-c,t'): [0xb3800000, 0xb3800000, 0xb3800000, 0xb3800000, 0x0, 0x0],
  ('registers and control flow', 'neg between'): [0xb3800000, 0xb3800000, 0xb3800000, 0xb3800000, 0x0, 0x0],
  ('registers and control flow', 'abs between'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'min between'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'selp between'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'times two between'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'two products, first computed first'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'two products, second computed first'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'same register: add t,t,c'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'mul by a constant'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'chain of additions'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'the product minus its rounding'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'mul.ftz; add'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul; add.ftz'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul.ftz; add.ftz'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'mul.ftz; add.ftz, subnormal product'): [0xc00000, 0xc00000, 0xc00000, 0xc00000, 0x800000, 0x800000],
  ('registers and control flow', 'mul; add, subnormal product'): [0xc00000, 0xc00000, 0xc00000, 0xc00000, 0xc00000, 0xc00000],
  ('registers and control flow', 'mul.sat; add'): [0xba000000, 0xba000000, 0xba000000, 0xba000000, 0xba000000, 0xba000000],
  ('registers and control flow', 'mul; add.sat'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'bit-typed registers'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'component of a vector register'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'product returned by a function'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'product passed to a function'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'mul and add in a device function'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'product from the last round of a loop'): [0x33800000, 0x33800000, 0x33800000, 0x0, 0x0, 0x0],
  ('registers and control flow', 'a value minus itself'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'two equal loaded values subtracted'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'local variable, address not taken'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('registers and control flow', 'global memory'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'f64: mul; add'): [0x3c90000000000000, 0x3c90000000000000, 0x3c90000000000000, 0x3c90000000000000, 0x0, 0x0],
  ('registers and control flow', 'f64: mul.rn; add'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'f64: mul; add.rn'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'f64: through mov'): [0x3c90000000000000, 0x3c90000000000000, 0x3c90000000000000, 0x3c90000000000000, 0x0, 0x0],
  ('registers and control flow', 'widened product, add.f64'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('registers and control flow', 'explicit fma.rn'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x33800000],
  ('a local variable whose address is taken', 'mul; add'): [0x33800000, 0x33800000, 0x33800000, 0x33800000, 0x0, 0x0],
  ('a local variable whose address is taken', 'local variable, by name'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('a local variable whose address is taken', 'local variable, generic by name'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('a local variable whose address is taken', 'local, address in a register'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('a local variable whose address is taken', 'local, generic address in a register'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('a local variable whose address is taken', 'local array element'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('a local variable whose address is taken', 'shared memory'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  ('a local variable whose address is taken', 'global variable'): [0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
}


def module(tests):
    n_tests = len(tests)
    res = REC * n_tests
    body = []
    for n, (name, st, _) in enumerate(tests):
        wide = "%D" in st
        out = f"st.global.f64 [%p+{res + 8 * n}], %D;" if wide else f"st.global.f32 [%p+{res + 8 * n}], %d;"
        body.append(f"  // {n}: {name}\n  add.u64 %q, %p, {REC * n}; {LOAD}\n  {st.replace('{n}', str(n))}\n  {out}")
    return f""".version 9.2
.target sm_120
.address_size 64
.shared .align 4 .f32 sh;
.global .align 4 .f32 gl;
.func (.reg .f32 %r) prod (.reg .f32 %x, .reg .f32 %y) {{ mul.f32 %r, %x, %y; ret; }}
.func (.reg .f32 %r) plus (.reg .f32 %x, .reg .f32 %y) {{ add.f32 %r, %x, %y; ret; }}
.func (.reg .f32 %r) muladd (.reg .f32 %x, .reg .f32 %y, .reg .f32 %z)
{{ .reg .f32 %w; mul.f32 %w, %x, %y; add.f32 %r, %w, %z; ret; }}
.visible .entry k(.param .u64 pbuf)
{{
  .local .align 4 .f32 loc; .local .align 8 .f32 arr[8];
  .reg .u64 %p, %q, %r; .reg .f32 %a, %b, %c, %cp, %a2, %b2, %e, %one, %t, %u, %d;
  .reg .f64 %A, %B, %C, %T, %U, %D; .reg .b32 %x, %y, %z; .reg .u32 %i;
  .reg .pred %pt, %pf, %lp; .reg .v2 .f32 %v;
  ld.param.u64 %p, [pbuf]; mov.u32 %i, 0;
""" + "\n".join(body) + "\n  ret;\n}\n"


def record_of(over):
    v = dict(DEFAULT); v.update(over)
    return struct.pack("<8I3Q", v["a"], v["b"], v["c"], v["cp"], v["a2"], v["b2"], v["e"], v["one"],
                       v["A"], v["B"], v["C"]) + b"\0" * 8


def observe(g, tests):
    src = os.path.join(TMP, f"fusion{g}.ptx")
    open(src, "w").write(module(tests))
    hexfile = os.path.join(TMP, f"in{g}.hex")
    open(hexfile, "w").write(b"".join(record_of(o) for _, _, o in tests).hex())
    size = REC * len(tests) + 8 * len(tests)
    cols = []
    for label, opts in CONFIGS:
        image = src
        if opts is not None:
            image = os.path.join(TMP, f"fusion{g}-{len(cols)}.cubin")
            subprocess.check_call([os.path.join(CUDA, "bin", "ptxas"), "-arch=sm_120", *opts,
                                   "-o", image, src])
        out = subprocess.run([RUN, image, "k", "@" + hexfile, str(size)], capture_output=True,
                             text=True, check=True).stdout.split()
        data = bytes(int(x, 16) for x in out)
        cols.append([struct.unpack_from("<Q", data, REC * len(tests) + 8 * n)[0]
                     for n in range(len(tests))])
    return [[col[n] for col in cols] for n in range(len(tests))]


def main():
    subprocess.check_call(["gcc", "-O1", "-o", RUN, os.path.join(HERE, "ptxrun.c"),
                           f"-I{CUDA}/include", "-lcuda"])
    record = "--record" in sys.argv
    fail = 0
    print(f"{'':44}" + "".join(f"{l:>14}" for l, _ in CONFIGS))
    for g, (title, tests) in enumerate(GROUPS):
        print(f"-- {title}")
        for (name, _, _), row in zip(tests, observe(g, tests)):
            plain = row[-1]
            cells = ["not fused" if v == plain else "FUSED" for v in row]
            if record:
                print(f'  ({title!r}, {name!r}): [' + ", ".join(hex(v) for v in row) + "],")
                continue
            want = EXPECTED.get((title, name))
            ok = want == row
            fail |= not ok
            print(f"{'ok  ' if ok else 'FAIL'}  {name:38}" + "".join(f"{c:>14}" for c in cells)
                  + ("" if ok else f"   observed {[hex(v) for v in row]}, recorded "
                     f"{[hex(v) for v in want] if want else None}"))
    sys.exit(fail)


if __name__ == "__main__":
    main()
