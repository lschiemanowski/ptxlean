#!/usr/bin/env python3
"""From which PTX version and on which targets does `ptxas` take an instruction, and does
the model say the same?

The feature table of the instruction library (`PTXLean/Instructions/Features.lean`) says
when each feature is there. This assembles one-instruction kernels under 18 versions and
9 targets, 23814 cases, and compares whether `ptxas` takes each with what was recorded on
2026-12-02 (CUDA 13.2). With `--model` it also computes the check of the model
(`Instructions.checkModule`) for every case and compares it with what `ptxas` answers
now: they agree on all cases but those of `KNOWN`.

* `cp-async-cta` with PTX 7.0 to 7.7 on `sm_80`: `ptxas` takes `cp.async` with
  `.shared::cta`, and the model does not: "support for sub-qualifier `::cta` introduced in
  PTX ISA version 7.8" (9.7.10.28.3.1). The model follows the spec. (`ptxas` does ask for
  7.8 where a load names `.shared::cta`.)
* `fma-oob-relu` from PTX 8.1 on `sm_90` and higher: `ptxas` takes `fma.rn.oob.relu.f16x2`,
  and the model refuses `.oob` (9.7.4.4: the spec gives no encoding of the OOB-NaN). The
  grid still shows where `ptxas` has it: not before 8.1, not on `sm_80`.

A part of the grid is checked by the kernel of Lean in `Tests/Instructions/Gating.lean`.

What the grid shows:

* a version that does not have a target rejects everything ("PTX .version 7.6 does not
  support .target sm_120"), which is the table of target names in the core
  (`knownTargets`);
* instructions that came later: `szext` and `bmsk` from PTX 7.6;
* forms that were removed: `vote` and `shfl` without `.sync` are taken with PTX 6.3 and
  not from 6.4 on, on every target here, all of which are `sm_70` or higher;
* features of targets: `cp.async` and `mma` from `sm_80`, the cluster registers and
  `.bf16` arithmetic and comparison (`setp.bf16`) from `sm_90`, half-precision `abs` from PTX 6.5 and its `.bf16` forms
  from PTX 7.0 on `sm_80`, half-precision `ex2` from PTX 7.0 on `sm_75` and its `.bf16`
  forms from PTX 7.8 on `sm_90`, `add.f32.f16`, `add.f32x2`, `sub.f32x2`, `mul.f32x2`
  and `fma.f32x2` from `sm_100` (with PTX 8.6, whose targets of 100 and above are `sm_100` and `sm_100a`),
  half-precision `min` and `max` from PTX 7.0 on `sm_80` (with `.xorsign.abs` from `sm_90`
  here, which has no `sm_86`),
  floating-point `min` and `max` with `.NaN` from `sm_80`, with `.xorsign.abs` from `sm_86` and
  with three sources from `sm_100`, `tanh` from PTX 7.0 on `sm_75`, also of `.f16` and
  `.f16x2`, and of `.bf16` and `.bf16x2` from PTX 7.8 on `sm_90`,
  half-precision `fma` with `.relu` and of the `.bf16` types from PTX 7.0 on `sm_80`,
  `add.sat.u32` on `sm_120f` and `sm_120a` and not on `sm_120`;
* `cvt.bf16.f32` from PTX 7.0 and `cvt.f32.bf16` from 7.1 on `sm_80`, the other conversions
  with `.bf16` and `cvt.ftz.f32.bf16` from 7.8 on `sm_90`;
* `cvt.pack` from PTX 6.5 (its `sm_72`, and `sm_75` of the sub-byte types, are below the
  targets here);
* `cvta.param` from PTX 7.7, `cvta` with `::cta` and `::cluster` from 7.8, `::cluster` from
  `sm_90`, `cvta.to.param::entry` from 8.3;
* `rcp.approx.ftz.f64`, which needs PTX 2.1 and `sm_20`, is taken wherever the version has
  the target, as `add`: the bound is below what the `ptxas` at hand takes;
* `rsqrt.approx.ftz.f64`, which needs PTX 4.0 and `sm_20`, likewise;
* `isspacep.param` from PTX 7.7, `isspacep` with `::cta` and `::cluster` from 7.8,
  `::cluster` from `sm_90`, `isspacep.param::entry` from 8.3 (`.const`, from 3.1, and the
  instruction, from 2.0, are below the versions here);
* the address of a kernel (`mov.u64 %d, k`), which needs PTX 3.1 and `sm_35`, is taken on
  every pair of the grid: the bound is below what the `ptxas` at hand takes.
* half-precision `set` (9.7.8.1): `set.f16.f32` and `set.f16x2.f16x2` from PTX 4.2 (below the
  versions here), with an integer destination (`set.u32.f16`, `set.s32.f16x2`) from 6.5, and
  with a `.bf16` type (`set.bf16.u32`, `set.u32.bf16`, `set.bf16x2.bf16x2`) from 7.8 on `sm_90`;
* a form of a later version: `set` of a packed type (`set.ge.s16x2`), "introduced in PTX ISA
  version 9.4" on `sm_107f`, which no version and no target here has; the model agrees from
  the feature table, and what it says of PTX 9.4 is checked in
  `Tests/Instructions/SetCompare.lean`.

The `ptxas` at hand has no target below `sm_75` and takes no version below 6.3 with the
targets it has. What the table says of older versions and targets is from the text of the
spec alone; some of it is tried in `Tests/Instructions/Gating.lean`.

Each row of the table below is a version, each column a target, in the order of `VERSIONS`
and `TARGETS`; 1 is accepted. A case has a name, the instruction as PTX, and the same
instruction as a term of the syntax tree, for the model.

  gating.py            compare `ptxas` with the recorded verdicts; exit status 1 on a
                       difference
  gating.py --record   print the verdicts in the form of the table below
  gating.py --model    compare the model with `ptxas` on every case (run from the
                       repository, with the library built)
"""
import json, os, re, subprocess, sys, tempfile

CUDA = os.environ.get("CUDA_HOME", "/usr/local/cuda")
TMP = tempfile.mkdtemp()

VERSIONS = ['6.3', '6.4', '7.0', '7.5', '7.6', '7.7', '7.8', '8.0', '8.1', '8.2', '8.3', '8.5', '8.6', '8.7', '8.8', '9.0', '9.1', '9.2']
TARGETS = ['75', '80', '90', '90a', '100', '100f', '120', '120f', '120a']
CASES = [
  ('add', 'add.s32 %s, %s, %s;',
   'ins "add" ["s32"] [.atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%s")]'),
  ('cvt', 'cvt.u64.u32 %d, %r;',
   'ins "cvt" ["u64", "u32"] [.atom (.ident "%d"), .atom (.ident "%r")]'),
  ('szext', 'szext.clamp.u32 %r, %r, %r2;',
   'ins "szext" ["clamp", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")]'),
  ('bmsk', 'bmsk.clamp.b32 %r, %r, %r2;',
   'ins "bmsk" ["clamp", "b32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")]'),
  ('bmsk-wrap', 'bmsk.wrap.b32 %br, 1, 2;',
   'ins "bmsk" ["wrap", "b32"] [.atom (.ident "%br"), .atom (.imm (.int 1)), .atom (.imm (.int 2))]'),
  ('vote', 'vote.all.pred %p, %p2;',
   'ins "vote" ["all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2")]'),
  ('vote-ballot', 'vote.ballot.b32 %br, %p;',
   'ins "vote" ["ballot", "b32"] [.atom (.ident "%br"), .atom (.ident "%p")]'),
  ('vote-sync', 'vote.sync.all.pred %p, %p2, 0xffffffff;',
   'ins "vote" ["sync", "all", "pred"] [.atom (.ident "%p"), .atom (.ident "%p2"), .atom (.imm (.int 4294967295))]'),
  ('shfl', 'shfl.up.b32 %br, %br, %br, %br;',
   'ins "shfl" ["up", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('mbarrier-init', 'mbarrier.init.shared.b64 [s], 1;',
   'ins "mbarrier" ["init", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))]'),
  ('mbarrier-init-cta', 'mbarrier.init.shared::cta.b64 [s], 1;',
   'ins "mbarrier" ["init", "shared::cta", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 1))]'),
  ('mbarrier-arrive-sink', 'mbarrier.arrive.shared.b64 _, [s];',
   'ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.bucket), .brackets [.atom (.ident "s")]]'),
  ('mbarrier-arrive-count', 'mbarrier.arrive.shared.b64 %d, [s], 2;',
   'ins "mbarrier" ["arrive", "shared", "b64"] [.atom (.ident "%d"), .brackets [.atom (.ident "s")], .atom (.imm (.int 2))]'),
  ('mbarrier-arrive-release', 'mbarrier.arrive.release.cta.shared.b64 %d, [s];',
   'ins "mbarrier" ["arrive", "release", "cta", "shared", "b64"] [.atom (.ident "%d"), .brackets [.atom (.ident "s")]]'),
  ('mbarrier-test-parity', 'mbarrier.test_wait.parity.shared.b64 %p, [s], %r;',
   'ins "mbarrier" ["test_wait", "parity", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%r")]'),
  ('mbarrier-test-relaxed', 'mbarrier.test_wait.relaxed.cta.shared.b64 %p, [s], %d;',
   'ins "mbarrier" ["test_wait", "relaxed", "cta", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%d")]'),
  ('mbarrier-try-wait', 'mbarrier.try_wait.shared.b64 %p, [s], %d;',
   'ins "mbarrier" ["try_wait", "shared", "b64"] [.atom (.ident "%p"), .brackets [.atom (.ident "s")], .atom (.ident "%d")]'),
  ('mbarrier-expect-tx', 'mbarrier.expect_tx.shared.b64 [s], 16;',
   'ins "mbarrier" ["expect_tx", "shared", "b64"] [.brackets [.atom (.ident "s")], .atom (.imm (.int 16))]'),
  ('cp-async-bulk', 'cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [s], [g], 16, [s+48];',
   'ins "cp" ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 16)), .brackets [.atom (.sum "s" (.int 48))]]'),
  ('membar', 'membar.gl;',
   'ins "membar" ["gl"] []'),
  ('membar-proxy-alias', 'membar.proxy.alias;',
   'ins "membar" ["proxy", "alias"] []'),
  ('fence', 'fence.sc.cta;',
   'ins "fence" ["sc", "cta"] []'),
  ('fence-cluster', 'fence.acq_rel.cluster;',
   'ins "fence" ["acq_rel", "cluster"] []'),
  ('fence-acquire', 'fence.acquire.gpu;',
   'ins "fence" ["acquire", "gpu"] []'),
  ('fence-proxy-alias', 'fence.proxy.alias;',
   'ins "fence" ["proxy", "alias"] []'),
  ('fence-proxy-async', 'fence.proxy.async.shared::cta;',
   'ins "fence" ["proxy", "async", "shared::cta"] []'),
  ('discard', 'discard.global.L2 [g], 128;',
   'ins "discard" ["global", "L2"] [.brackets [.atom (.ident "g")], .atom (.imm (.int 128))]'),
  ('bar-red', 'bar.red.popc.u32 %r, 0, %p;',
   'ins "bar" ["red", "popc", "u32"] [.atom (.ident "%r"), .atom (.imm (.int 0)), .atom (.ident "%p")]'),
  ('barrier-arrive', 'barrier.arrive 0, 32;',
   'ins "barrier" ["arrive"] [.atom (.imm (.int 0)), .atom (.imm (.int 32))]'),
  ('trap', 'trap;',
   'ins "trap" [] []'),
  ('exit', 'exit;',
   'ins "exit" [] []'),
  ('alloca', 'alloca.u64 %d, 16;',
   'ins "alloca" ["u64"] [.atom (.ident "%d"), .atom (.imm (.int 16))]'),
  ('stacksave', 'stacksave.u64 %d;',
   'ins "stacksave" ["u64"] [.atom (.ident "%d")]'),
  ('shfl-sync', 'shfl.sync.up.b32 %br, %br, %br, %br, 0xffffffff;',
   'ins "shfl" ["sync", "up", "b32"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.imm (.int 4294967295))]'),
  ('bar-sync', 'bar.sync 0;',
   'ins "bar" ["sync"] [.atom (.imm (.int 0))]'),
  ('barrier-sync', 'barrier.sync 0;',
   'ins "barrier" ["sync"] [.atom (.imm (.int 0))]'),
  ('barrier-cta', 'barrier.cta.sync 0;',
   'ins "barrier" ["cta", "sync"] [.atom (.imm (.int 0))]'),
  ('barrier-cluster-arrive', 'barrier.cluster.arrive;',
   'ins "barrier" ["cluster", "arrive"] []'),
  ('barrier-cluster-wait', 'barrier.cluster.wait.aligned;',
   'ins "barrier" ["cluster", "wait", "aligned"] []'),
  ('barrier-cluster-release', 'barrier.cluster.arrive.release;',
   'ins "barrier" ["cluster", "arrive", "release"] []'),
  ('barrier-cluster-acquire', 'barrier.cluster.wait.acquire;',
   'ins "barrier" ["cluster", "wait", "acquire"] []'),
  ('activemask', 'activemask.b32 %br;',
   'ins "activemask" ["b32"] [.atom (.ident "%br")]'),
  ('cp-async-mbarrier-arrive', 'cp.async.mbarrier.arrive.shared.b64 [s];',
   'ins "cp" ["async", "mbarrier", "arrive", "shared", "b64"] [.brackets [.atom (.ident "s")]]'),
  ('cp-async-mbarrier-arrive-cta', 'cp.async.mbarrier.arrive.noinc.shared::cta.b64 [s];',
   'ins "cp" ["async", "mbarrier", "arrive", "noinc", "shared::cta", "b64"] [.brackets [.atom (.ident "s")]]'),
  ('ld-cluster', 'ld.shared::cluster.u32 %r, [%d];',
   'ins "ld" ["shared::cluster", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "%d")]]'),
  ('st-cluster', 'st.shared::cluster.u32 [%d], %r;',
   'ins "st" ["shared::cluster", "u32"] [.brackets [.atom (.ident "%d")], .atom (.ident "%r")]'),
  ('atom', 'atom.global.add.u32 %r, [g], %r2;',
   'ins "atom" ["global", "add", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "g")], .atom (.ident "%r2")]'),
  ('st-weak', 'st.weak.global.u32 [g], %r;',
   'ins "st" ["weak", "global", "u32"] [.brackets [.atom (.ident "g")], .atom (.ident "%r")]'),
  ('cp-async', 'cp.async.ca.shared.global [s], [g], 4;',
   'ins "cp" ["async", "ca", "shared", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))]'),
  ('cp-async-cta', 'cp.async.ca.shared::cta.global [s], [g], 4;',
   'ins "cp" ["async", "ca", "shared::cta", "global"] [.brackets [.atom (.ident "s")], .brackets [.atom (.ident "g")], .atom (.imm (.int 4))]'),
  ('ld-shared-cta', 'ld.shared::cta.u32 %r, [s];',
   'ins "ld" ["shared::cta", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "s")]]'),
  ('ld-param-entry', 'ld.param::entry.u32 %r, [n];',
   'ins "ld" ["param::entry", "u32"] [.atom (.ident "%r"), .brackets [.atom (.ident "n")]]'),
  ('ld-b128', 'ld.global.b128 %q, [g];',
   'ins "ld" ["global", "b128"] [.atom (.ident "%q"), .brackets [.atom (.ident "g")]]'),
  ('add-f16', 'add.f16 %fh, %fh, %fh;',
   'ins "add" ["f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('add-bf16', 'add.bf16 %bh, %bh, %bh;',
   'ins "add" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('add-f16x2', 'add.f16x2 %br, %br, %br;',
   'ins "add" ["f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('add-bf16x2', 'add.rn.bf16x2 %br, %br, %br;',
   'ins "add" ["rn", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('sub-f16', 'sub.f16 %fh, %fh, %fh;',
   'ins "sub" ["f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('sub-bf16', 'sub.bf16 %bh, %bh, %bh;',
   'ins "sub" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('sub-f16x2', 'sub.rn.f16x2 %br, %br, %br;',
   'ins "sub" ["rn", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('sub-bf16x2', 'sub.bf16x2 %br, %br, %br;',
   'ins "sub" ["bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('setp-f16', 'setp.lt.ftz.f16 %p, %fh, %fh;',
   'ins "setp" ["lt", "ftz", "f16"] [.atom (.ident "%p"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('setp-bf16', 'setp.lt.bf16 %p, %bh, %bh;',
   'ins "setp" ["lt", "bf16"] [.atom (.ident "%p"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('setp-f16x2', 'setp.nan.f16x2 %p|%p2, %br, %br;',
   'ins "setp" ["nan", "f16x2"] [.alt (.ident "%p") (.ident "%p2"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('setp-bf16x2', 'setp.geu.and.bf16x2 %p|%p2, %br, %br, %p;',
   'ins "setp" ["geu", "and", "bf16x2"] [.alt (.ident "%p") (.ident "%p2"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%p")]'),
  ('abs-f16', 'abs.ftz.f16 %fh, %fh;',
   'ins "abs" ["ftz", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('abs-f16x2', 'abs.f16x2 %br, %br;',
   'ins "abs" ["f16x2"] [.atom (.ident "%br"), .atom (.ident "%br")]'),
  ('abs-bf16', 'abs.bf16 %bh, %bh;',
   'ins "abs" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('abs-bf16x2', 'abs.bf16x2 %br, %br;',
   'ins "abs" ["bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br")]'),
  ('ex2-f16', 'ex2.approx.f16 %fh, %fh;',
   'ins "ex2" ["approx", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('ex2-f16x2', 'ex2.approx.f16x2 %br, %br;',
   'ins "ex2" ["approx", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br")]'),
  ('ex2-bf16', 'ex2.approx.ftz.bf16 %bh, %bh;',
   'ins "ex2" ["approx", "ftz", "bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('ex2-bf16x2', 'ex2.approx.ftz.bf16x2 %br, %br;',
   'ins "ex2" ["approx", "ftz", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br")]'),
  ('add-f32-f16', 'add.rn.f32.f16 %f, %fh, %f;',
   'ins "add" ["rn", "f32", "f16"] [.atom (.ident "%f"), .atom (.ident "%fh"), .atom (.ident "%f")]'),
  ('add-sat-u32', 'add.sat.u32 %r, %r, %r2;',
   'ins "add" ["sat", "u32"] [.atom (.ident "%r"), .atom (.ident "%r"), .atom (.ident "%r2")]'),
  ('add-f32x2', 'add.rn.f32x2 %bd, %bd, %bd;',
   'ins "add" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")]'),
  ('sub-f32x2', 'sub.rn.f32x2 %bd, %bd, %bd;',
   'ins "sub" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")]'),
  ('mul-f32x2', 'mul.rn.f32x2 %bd, %bd, %bd;',
   'ins "mul" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")]'),
  ('mul-f16', 'mul.f16 %fh, %fh, %fh;',
   'ins "mul" ["f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('mul-bf16', 'mul.bf16 %bh, %bh, %bh;',
   'ins "mul" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('mul-f16x2', 'mul.f16x2 %br, %br, %br;',
   'ins "mul" ["f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('mul-bf16x2', 'mul.rn.bf16x2 %br, %br, %br;',
   'ins "mul" ["rn", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('fma-f32x2', 'fma.rn.f32x2 %bd, %bd, %bd, %bd;',
   'ins "fma" ["rn", "f32x2"] [.atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd"), .atom (.ident "%bd")]'),
  ('fma-f16', 'fma.rn.f16 %fh, %fh, %fh, %fh;',
   'ins "fma" ["rn", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('fma-f16x2', 'fma.rn.ftz.sat.f16x2 %br, %br, %br, %br;',
   'ins "fma" ["rn", "ftz", "sat", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('fma-relu-f16', 'fma.rn.relu.f16 %fh, %fh, %fh, %fh;',
   'ins "fma" ["rn", "relu", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('fma-relu-f16x2', 'fma.rn.ftz.relu.f16x2 %br, %br, %br, %br;',
   'ins "fma" ["rn", "ftz", "relu", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('fma-bf16', 'fma.rn.bf16 %bh, %bh, %bh, %bh;',
   'ins "fma" ["rn", "bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('fma-relu-bf16x2', 'fma.rn.relu.bf16x2 %br, %br, %br, %br;',
   'ins "fma" ["rn", "relu", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('fma-oob-relu', 'fma.rn.oob.relu.f16x2 %br, %br, %br, %br;',
   'ins "fma" ["rn", "oob", "relu", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('min-nan', 'min.NaN.f32 %f, %f, %f;',
   'ins "min" ["NaN", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('min-xorsign', 'min.xorsign.abs.f32 %f, %f, %f;',
   'ins "min" ["xorsign", "abs", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('min-three', 'min.f32 %f, %f, %f, %f;',
   'ins "min" ["f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('minh-f16', 'min.ftz.f16 %fh, %fh, %fh;',
   'ins "min" ["ftz", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('minh-f16x2', 'min.NaN.f16x2 %br, %br, %br;',
   'ins "min" ["NaN", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('minh-bf16', 'min.bf16 %bh, %bh, %bh;',
   'ins "min" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('minh-bf16x2', 'min.xorsign.abs.bf16x2 %br, %br, %br;',
   'ins "min" ["xorsign", "abs", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('maxh-f16', 'max.ftz.f16 %fh, %fh, %fh;',
   'ins "max" ["ftz", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('maxh-f16x2', 'max.NaN.f16x2 %br, %br, %br;',
   'ins "max" ["NaN", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('maxh-bf16', 'max.bf16 %bh, %bh, %bh;',
   'ins "max" ["bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('maxh-bf16x2', 'max.xorsign.abs.bf16x2 %br, %br, %br;',
   'ins "max" ["xorsign", "abs", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('max-nan', 'max.NaN.f32 %f, %f, %f;',
   'ins "max" ["NaN", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('max-xorsign', 'max.xorsign.abs.f32 %f, %f, %f;',
   'ins "max" ["xorsign", "abs", "f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('max-three', 'max.f32 %f, %f, %f, %f;',
   'ins "max" ["f32"] [.atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('rcp-approx-ftz-f64', 'rcp.approx.ftz.f64 %bd, %bd;',
   'ins "rcp" ["approx", "ftz", "f64"] [.atom (.ident "%bd"), .atom (.ident "%bd")]'),
  ('rsqrt-approx-ftz-f64', 'rsqrt.approx.ftz.f64 %bd, %bd;',
   'ins "rsqrt" ["approx", "ftz", "f64"] [.atom (.ident "%bd"), .atom (.ident "%bd")]'),
  ('tanh', 'tanh.approx.f32 %f, %f;',
   'ins "tanh" ["approx", "f32"] [.atom (.ident "%f"), .atom (.ident "%f")]'),
  ('tanh-f16', 'tanh.approx.f16 %fh, %fh;',
   'ins "tanh" ["approx", "f16"] [.atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('tanh-f16x2', 'tanh.approx.f16x2 %br, %br;',
   'ins "tanh" ["approx", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br")]'),
  ('tanh-bf16', 'tanh.approx.bf16 %bh, %bh;',
   'ins "tanh" ["approx", "bf16"] [.atom (.ident "%bh"), .atom (.ident "%bh")]'),
  ('tanh-bf16x2', 'tanh.approx.bf16x2 %br, %br;',
   'ins "tanh" ["approx", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br")]'),
  ('mma-s8', 'mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32 {%s,%s,%s,%s}, {%br,%br}, {%br}, {%s,%s,%s,%s};',
   'ins "mma" ["sync", "aligned", "m16n8k16", "row", "col", "s32", "s8", "s8", "s32"] [.braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"], .braces [.ident "%br", .ident "%br"], .braces [.ident "%br"], .braces [.ident "%s", .ident "%s", .ident "%s", .ident "%s"]]'),
  ('set-packed', 'set.ge.s16x2 %br, %br, %br;',
   'ins "set" ["ge", "s16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('set-half-f16', 'set.lt.ftz.f16.f32 %fh, %f, %f;',
   'ins "set" ["lt", "ftz", "f16", "f32"] [.atom (.ident "%fh"), .atom (.ident "%f"), .atom (.ident "%f")]'),
  ('set-half-int', 'set.lt.u32.f16 %r, %fh, %fh;',
   'ins "set" ["lt", "u32", "f16"] [.atom (.ident "%r"), .atom (.ident "%fh"), .atom (.ident "%fh")]'),
  ('set-half-f16x2', 'set.ne.f16x2.f16x2 %br, %br, %br;',
   'ins "set" ["ne", "f16x2", "f16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('set-half-int-f16x2', 'set.geu.s32.f16x2 %s, %br, %br;',
   'ins "set" ["geu", "s32", "f16x2"] [.atom (.ident "%s"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('set-half-bf16', 'set.lt.bf16.u32 %bh, %r, %r2;',
   'ins "set" ["lt", "bf16", "u32"] [.atom (.ident "%bh"), .atom (.ident "%r"), .atom (.ident "%r2")]'),
  ('set-half-int-bf16', 'set.num.and.u32.bf16 %r, %bh, %bh, %p;',
   'ins "set" ["num", "and", "u32", "bf16"] [.atom (.ident "%r"), .atom (.ident "%bh"), .atom (.ident "%bh"), .atom (.ident "%p")]'),
  ('set-half-bf16x2', 'set.equ.bf16x2.bf16x2 %br, %br, %br;',
   'ins "set" ["equ", "bf16x2", "bf16x2"] [.atom (.ident "%br"), .atom (.ident "%br"), .atom (.ident "%br")]'),
  ('laneid', 'mov.u32 %r, %laneid;',
   'ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "%laneid")]'),
  ('cluster-ctarank', 'mov.u32 %r, %cluster_ctarank;',
   'ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "%cluster_ctarank")]'),
  ('is-explicit-cluster', 'mov.pred %p, %is_explicit_cluster;',
   'ins "mov" ["pred"] [.atom (.ident "%p"), .atom (.ident "%is_explicit_cluster")]'),
  ('reserved-smem', 'mov.b32 %br, %reserved_smem_offset_begin;',
   'ins "mov" ["b32"] [.atom (.ident "%br"), .atom (.ident "%reserved_smem_offset_begin")]'),
  ('aggr-smem-size', 'mov.u32 %r, %aggr_smem_size;',
   'ins "mov" ["u32"] [.atom (.ident "%r"), .atom (.ident "%aggr_smem_size")]'),
  ('current-graph-exec', 'mov.u64 %d, %current_graph_exec;',
   'ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "%current_graph_exec")]'),
  ('cvt-pack', 'cvt.pack.sat.s16.s32 %r, %s, %s;',
   'ins "cvt" ["pack", "sat", "s16", "s32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%s")]'),
  ('cvt-pack-u4', 'cvt.pack.sat.u4.s32.b32 %r, %s, %s, %br;',
   'ins "cvt" ["pack", "sat", "u4", "s32", "b32"] [.atom (.ident "%r"), .atom (.ident "%s"), .atom (.ident "%s"), .atom (.ident "%br")]'),
  ('cvta-to-global', 'cvta.to.global.u64 %d, %d;',
   'ins "cvta" ["to", "global", "u64"] [.atom (.ident "%d"), .atom (.ident "%d")]'),
  ('cvta-const', 'cvta.const.u64 %d, %d;',
   'ins "cvta" ["const", "u64"] [.atom (.ident "%d"), .atom (.ident "%d")]'),
  ('cvta-shared-cta', 'cvta.shared::cta.u64 %d, %d;',
   'ins "cvta" ["shared::cta", "u64"] [.atom (.ident "%d"), .atom (.ident "%d")]'),
  ('cvta-shared-cluster', 'cvta.shared::cluster.u64 %d, %d;',
   'ins "cvta" ["shared::cluster", "u64"] [.atom (.ident "%d"), .atom (.ident "%d")]'),
  ('cvta-param', 'cvta.param.u64 %d, %d;',
   'ins "cvta" ["param", "u64"] [.atom (.ident "%d"), .atom (.ident "%d")]'),
  ('cvta-param-entry', 'cvta.to.param::entry.u64 %d, %d;',
   'ins "cvta" ["to", "param::entry", "u64"] [.atom (.ident "%d"), .atom (.ident "%d")]'),
  ('isspacep-global', 'isspacep.global %p, %d;',
   'ins "isspacep" ["global"] [.atom (.ident "%p"), .atom (.ident "%d")]'),
  ('isspacep-const', 'isspacep.const %p, %d;',
   'ins "isspacep" ["const"] [.atom (.ident "%p"), .atom (.ident "%d")]'),
  ('isspacep-shared-cta', 'isspacep.shared::cta %p, %d;',
   'ins "isspacep" ["shared::cta"] [.atom (.ident "%p"), .atom (.ident "%d")]'),
  ('isspacep-shared-cluster', 'isspacep.shared::cluster %p, %d;',
   'ins "isspacep" ["shared::cluster"] [.atom (.ident "%p"), .atom (.ident "%d")]'),
  ('isspacep-param', 'isspacep.param %p, %d;',
   'ins "isspacep" ["param"] [.atom (.ident "%p"), .atom (.ident "%d")]'),
  ('isspacep-param-entry', 'isspacep.param::entry %p, %d;',
   'ins "isspacep" ["param::entry"] [.atom (.ident "%p"), .atom (.ident "%d")]'),
  ('cvt-bf16-f32', 'cvt.rn.bf16.f32 %bh, %f;',
   'ins "cvt" ["rn", "bf16", "f32"] [.atom (.ident "%bh"), .atom (.ident "%f")]'),
  ('cvt-f32-bf16', 'cvt.f32.bf16 %f, %bh;',
   'ins "cvt" ["f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")]'),
  ('cvt-ftz-f32-bf16', 'cvt.ftz.f32.bf16 %f, %bh;',
   'ins "cvt" ["ftz", "f32", "bf16"] [.atom (.ident "%f"), .atom (.ident "%bh")]'),
  ('cvt-bf16-f16', 'cvt.rn.bf16.f16 %bh, %fh;',
   'ins "cvt" ["rn", "bf16", "f16"] [.atom (.ident "%bh"), .atom (.ident "%fh")]'),
  ('cvt-s32-bf16', 'cvt.rzi.s32.bf16 %s, %bh;',
   'ins "cvt" ["rzi", "s32", "bf16"] [.atom (.ident "%s"), .atom (.ident "%bh")]'),
  ('cvt-f32-s32', 'cvt.rn.f32.s32 %f, %s;',
   'ins "cvt" ["rn", "f32", "s32"] [.atom (.ident "%f"), .atom (.ident "%s")]'),
  ('kernel-address', 'mov.u64 %d, k;',
   'ins "mov" ["u64"] [.atom (.ident "%d"), .atom (.ident "k")]'),
]
DECL = '.reg .u32 %r, %r2; .reg .s32 %s; .reg .u64 %d; .reg .b16 %bh; .reg .b32 %br; .reg .f16 %fh; .reg .f32 %f; .reg .pred %p, %p2; .reg .b64 %bd;'

# Where the model does not follow `ptxas`: (case, version, target).
KNOWN = {("cp-async-cta", v, "80") for v in ("7.0", "7.5", "7.6", "7.7")}

def ptxas(ver, sm, name, instr):
    q = " .reg .b128 %q;" if name == "ld-b128" else ""
    src = os.path.join(TMP, "g.ptx")
    open(src, "w").write(f""".version {ver}
.target sm_{sm}
.address_size 64
.global .align 16 .b8 g[64];
.shared .align 16 .b8 s[64];
.visible .entry k(.param .u32 n) {{
  {DECL}{q}
  {instr}
  ret;
}}
""")
    return subprocess.run([f"{CUDA}/bin/ptxas", f"-arch=sm_{sm}", "-o", "/dev/null", src],
                          capture_output=True).returncode == 0

# What `ptxas` of CUDA 13.2 answered.
EXPECTED = {
  'add': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvt': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvt-pack': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvt-pack-u4': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'szext': ['000000000', '000000000', '000000000', '000000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'bmsk': ['000000000', '000000000', '000000000', '000000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'bmsk-wrap': ['000000000', '000000000', '000000000', '000000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'vote': ['100000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000'],
  'vote-ballot': ['100000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000'],
  'vote-sync': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'shfl': ['100000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000'],
  'mbarrier-init': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'mbarrier-init-cta': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'mbarrier-arrive-sink': ['000000000', '000000000', '000000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'mbarrier-arrive-count': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'mbarrier-arrive-release': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'mbarrier-test-parity': ['000000000', '000000000', '000000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'mbarrier-test-relaxed': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'mbarrier-try-wait': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'mbarrier-expect-tx': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'cp-async-bulk': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'membar': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'membar-proxy-alias': ['000000000', '000000000', '000000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'fence': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'fence-cluster': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'fence-acquire': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'fence-proxy-alias': ['000000000', '000000000', '000000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'fence-proxy-async': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'discard': ['000000000', '000000000', '000000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'bar-red': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'barrier-arrive': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'trap': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'exit': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'alloca': ['000000000', '000000000', '000000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'stacksave': ['000000000', '000000000', '000000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'shfl-sync': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'bar-sync': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'barrier-sync': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'barrier-cta': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'barrier-cluster-arrive': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'barrier-cluster-wait': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'barrier-cluster-release': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'barrier-cluster-acquire': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'activemask': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cp-async-mbarrier-arrive': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'cp-async-mbarrier-arrive-cta': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'ld-cluster': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'st-cluster': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'atom': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'st-weak': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cp-async': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'cp-async-cta': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'ld-shared-cta': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'ld-param-entry': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'ld-b128': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'add-f16': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'add-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'add-f16x2': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'add-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'sub-f16': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'sub-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'sub-f16x2': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'sub-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'setp-f16': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'setp-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'setp-f16x2': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'setp-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'abs-f16': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'abs-f16x2': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'abs-bf16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'abs-bf16x2': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'ex2-f16': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'ex2-f16x2': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'ex2-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'ex2-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'add-f32-f16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000010000', '000010101', '000011111', '000011111', '000011111', '000011111'],
  'add-sat-u32': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000011'],
  'add-f32x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000010000', '000010101', '000011111', '000011111', '000011111', '000011111'],
  'sub-f32x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000010000', '000010101', '000011111', '000011111', '000011111', '000011111'],
  'mul-f32x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000010000', '000010101', '000011111', '000011111', '000011111', '000011111'],
  'mul-f16': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'mul-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'mul-f16x2': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'mul-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'fma-f32x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000010000', '000010101', '000011111', '000011111', '000011111', '000011111'],
  'fma-f16': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'fma-f16x2': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'fma-relu-f16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'fma-relu-f16x2': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'fma-bf16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'fma-relu-bf16x2': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'fma-oob-relu': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'min-nan': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'min-xorsign': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'min-three': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000011111', '000011111', '000011111', '000011111'],
  'minh-f16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'minh-f16x2': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'minh-bf16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'minh-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'maxh-f16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'maxh-f16x2': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'maxh-bf16': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'maxh-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'max-nan': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'max-xorsign': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'max-three': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000011111', '000011111', '000011111', '000011111'],
  'rcp-approx-ftz-f64': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'rsqrt-approx-ftz-f64': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'tanh': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'tanh-f16': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'tanh-f16x2': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'tanh-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'tanh-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'mma-s8': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'set-packed': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000'],
  'set-half-f16': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'set-half-int': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'set-half-f16x2': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'set-half-int-f16x2': ['000000000', '000000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'set-half-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'set-half-int-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'set-half-bf16x2': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'laneid': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cluster-ctarank': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'is-explicit-cluster': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'reserved-smem': ['000000000', '000000000', '000000000', '000000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'aggr-smem-size': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'current-graph-exec': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvta-to-global': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvta-const': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvta-shared-cta': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvta-shared-cluster': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'cvta-param': ['000000000', '000000000', '000000000', '000000000', '000000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvta-param-entry': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'isspacep-global': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'isspacep-const': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'isspacep-shared-cta': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'isspacep-shared-cluster': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'isspacep-param': ['000000000', '000000000', '000000000', '000000000', '000000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'isspacep-param-entry': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'cvt-bf16-f32': ['000000000', '000000000', '010000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'cvt-f32-bf16': ['000000000', '000000000', '000000000', '010000000', '010000000', '010000000', '011000000', '011100000', '011100000', '011100000', '011100000', '011100000', '011110000', '011110101', '011111111', '011111111', '011111111', '011111111'],
  'cvt-ftz-f32-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'cvt-bf16-f16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'cvt-s32-bf16': ['000000000', '000000000', '000000000', '000000000', '000000000', '000000000', '001000000', '001100000', '001100000', '001100000', '001100000', '001100000', '001110000', '001110101', '001111111', '001111111', '001111111', '001111111'],
  'cvt-f32-s32': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
  'kernel-address': ['100000000', '100000000', '110000000', '110000000', '110000000', '110000000', '111000000', '111100000', '111100000', '111100000', '111100000', '111100000', '111110000', '111110101', '111111111', '111111111', '111111111', '111111111'],
}

# `fma` with `.oob` (9.7.4.4): `ptxas` takes it from PTX 8.1 on `sm_90` and higher; the model
# refuses it on every version and target (the spec gives no encoding of the OOB-NaN), so its
# check rejects the module wherever `ptxas` takes it.
KNOWN |= {("fma-oob-relu", v, t) for v, row in zip(VERSIONS, EXPECTED["fma-oob-relu"])
          for t, x in zip(TARGETS, row) if x == "1"}

def model():
    """The verdict of the model for every case: name -> rows as in `EXPECTED`."""
    sfx = lambda t: ".f" if t.endswith("f") else ".a" if t.endswith("a") else ".base"
    lines = ["import PTXLean.Core", "import PTXLean.Instructions", "import Tests.Instructions.Common",
             "open PTX PTX.Tests.Syntax PTX.Tests.Linked PTX.Tests.Variables PTX.Tests.Instructions DataType",
             'def rs : List Stmt := [reg u32 "%r", reg u32 "%r2", reg s32 "%s", reg u64 "%d", reg b16 "%bh", '
             'reg b32 "%br", reg f16 "%fh", reg f32 "%f", reg pred "%p", reg pred "%p2", reg b64 "%bd"]',
             "def ok (major minor num : Nat) (sfx : Suffix) (i : Stmt) (q : Bool) : Bool := "
             "(PTX.Instructions.checkModule { version := ⟨major, minor⟩, target := { arch := ⟨num, sfx⟩ }, "
             'addressSize := some .a64, items := [.var { var .global b8 "g" [some 64] with align := some 16 }, '
             '.var { var .shared b8 "s" [some 64] with align := some 16 }, .func { kind := .entry, name := "k", '
             'params := [par u32 "n"], body := some (rs ++ (if q then [reg b128 "%q"] else []) ++ [i, ret]) }] }'
             ").toOption.isSome",
             "def vs : List (Nat × Nat) := [" + ", ".join("(" + v.replace(".", ", ") + ")" for v in VERSIONS) + "]",
             "def ts : List (Nat × Suffix) := [" + ", ".join(f"({t.rstrip('fa')}, {sfx(t)})" for t in TARGETS) + "]"]
    for name, _, term in CASES:
        lines.append(f'#eval ("{name}", vs.map fun v => ts.map fun t => ok v.1 v.2 t.1 t.2 ({term}) '
                     f'{"true" if name == "ld-b128" else "false"})')
    src = os.path.join(TMP, "Grid.lean")
    open(src, "w").write("\n".join(lines) + "\n")
    out = subprocess.run(["lake", "env", "lean", src], capture_output=True, text=True).stdout
    got = {m.group(1): ["".join("1" if x else "0" for x in row) for row in json.loads(m.group(2))]
           for m in re.finditer(r'\("([\w-]+)",\s*(\[\[.*?\]\])\)', out, flags=re.S)}
    if len(got) != len(CASES): sys.exit("the model's verdicts could not be computed:\n" + out[:2000])
    return got

def main():
    fail = 0
    mine = model() if "--model" in sys.argv else None
    agree = known = 0
    for name, instr, _ in CASES:
        got = ["".join("1" if ptxas(v, t, name, instr) else "0" for t in TARGETS) for v in VERSIONS]
        if "--record" in sys.argv: print(f"  {name!r}: {got!r},"); continue
        if mine is not None:
            for v, a, b in zip(VERSIONS, got, mine[name]):
                for t, x, y in zip(TARGETS, a, b):
                    if x == y: agree += 1
                    elif (name, v, t) in KNOWN: known += 1
                    else: print(f"FAIL  {name} with PTX {v} on sm_{t}: ptxas {x}, model {y}"); fail = 1
        elif got == EXPECTED.get(name): print(f"ok    {name}")
        else:
            fail = 1
            for v, a, b in zip(VERSIONS, got, EXPECTED.get(name, [""] * len(VERSIONS))):
                if a != b: print(f"FAIL  {name} with PTX {v}: got {a}, recorded {b}")
    if mine is not None:
        print(f"model and ptxas agree on {agree} cases; {known} differ on purpose (KNOWN)")
    return fail

if __name__ == "__main__":
    sys.exit(main())
