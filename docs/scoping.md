# Scoping read of the PTX ISA 9.5 spec

What the core has to express to cover PTX ISA 7.0 to 9.5. Section numbers refer to the
9.5 spec (`spec/ptx-isa-9.5.html`, fetched by `scripts/fetch-spec.sh`).

How this was produced: chapters 1 to 9.6 (programming model, syntax, state spaces, types,
operands, ABI, memory consistency model, instruction-set preamble), the `.version`/`.target`
directives (11.1) and the release notes for 7.0 to 9.5 (13.1 to 13.24) were read in full.
The instruction chapter (9.7, about 28,000 lines) and chapters 10 to 12 were mined
mechanically (headings, version/target notes, keyword search) and sampled, not read end to end.
The tensor (5.5), texture (5.3) and litmus-test (8.10, 8.11) sections were skimmed.

## 1. Findings that change the plan

1. **Availability is a list of clauses, not a minimum.** A feature is available at
   `(version, target)` if some clause `(since version, target rule)` matches. There are four
   target rules: all targets; `sm_N` or higher; one exact architecture (the `a` targets);
   `sm_Nf` or higher within one family (the `f` targets, new in 8.8). Clauses are added over
   time, e.g. the `.rs` rounding mode: 8.7 on `sm_100a`, 8.8 also on `sm_103a` (Table 74).
2. **Availability is finer than the instruction.** It attaches to types, qualifiers, shapes,
   sub-qualifiers and even operand values (over 200 distinct phrasings of target notes in 9.7).
3. **Targets themselves are versioned and one was renamed.** `sm_101{,a,f}` exists in 8.6 to
   8.8 and is `sm_110{,a,f}` from 9.0. A module may contain several `.target` directives, and
   `.target` also carries platform options (`map_f64_to_f32`, texturing mode, `debug`).
4. **Meaning depends on the target, not only validity.** Examples: subnormal flushing on
   `sm_1x`, machine-specific 16-bit semantics (9.6.1), multiple return values on `sm_1x`,
   per-warp program counter before `sm_70` (3.2). The memory consistency model is stated only
   for `sm_70` and later (8.1). All of `sm_10` upward are still listed as supported targets.
5. **The spec has its own weak memory model (chapter 8).** It is axiomatic, with scopes
   (cta, cluster, gpu, sys), proxies, weak versus strong operations and a definition of data
   race. Plain `ld`/`st` are weak by default. Programs with mixed-size races are outside the
   model (8.7.2). There is a per-location sequential-consistency axiom (8.10.5), but I did
   not find a statement that race-free programs behave sequentially consistently overall.
6. **Asynchronous operations are a core concept.** `cp.async*`, `st.async`, `red.async`,
   `wgmma.mma_async`, `tcgen05.*` and `fabric.*` start work that completes outside program
   order (8.9.1.1) and is observed through groups, `mbarrier` objects or waits. Touching the
   data before completion is undefined.
7. **More levels and more state than planned.** Thread hierarchy: thread, warp, warpgroup
   (four warps, 8.0), CTA, cluster (7.8, `sm_90`+), grid, plus other grids and the host
   (gpu and sys scope). State beyond the classic spaces: tensor memory (`tcgen05`, 8.6),
   per-CTA global memory (9.4), multimem addresses (8.1), fabric handles (9.3), cache
   policies (7.4), a carry flag (`add.cc`/`addc`), the runtime stack (`alloca`, 7.3).
8. **Many number formats.** Besides f16/f32/f64: bf16, tf32 (layout implementation-defined),
   e4m3, e5m2, e2m1, e2m3, e3m2, ue8m0, ue4m3, ue5m3, fixed-point s2f6, and packed x2/x4
   variants of most of these, plus packed integers (5.2.3 to 5.2.5). Some have no infinity
   or restricted NaN encodings. The float layer needs a format descriptor, not a fixed list.
9. **The assembler may change results.** `add`/`sub`/`mul` without an explicit rounding
   modifier may be fused into a multiply-add (Table 29, 9.7.3.3). So even scalar float code
   has a set of allowed results unless every instruction carries a rounding modifier.
10. **Error bounds are stated against real functions.** Approximate instructions are given
    as maximum ulp, relative or absolute error (e.g. `rcp.approx.f32` 1 ulp, `sqrt.approx.f32`
    2^-23 relative). A core without real numbers cannot state these for `sin`, `cos`, `lg2`,
    `ex2`, `tanh`; it needs an abstract "admissible result" hook that the reals library fills in.

## 2. Core-relevant changes per version

Instruction-only additions are omitted. "Semantic" lists entries from each version's
"Semantic Changes and Clarifications".

| Version | Targets | Core-relevant additions | Semantic |
|---|---|---|---|
| 7.0 | `sm_80` | bf16 and tf32 formats; asynchronous copy (`cp.async`); `mbarrier` objects in memory; `redux.sync`; `.relu`, `.NaN` modifiers | none |
| 7.1 | `sm_86` | `mask()` operator in initializers; sparse `mma.sp` | none |
| 7.2 | | `.xorsign`, `.abs` modifiers | none |
| 7.3 | | runtime stack: `alloca`, `stacksave`, `stackrestore` | replaces the never-implemented older `alloca` |
| 7.4 | `sm_87` | cache policies and hints (`createpolicy`, `applypriority`, `discard`) | none |
| 7.5 | | memory model gains proxies and virtual aliases; `fence.proxy` | none |
| 7.6 | | reserved shared-memory special registers | none |
| 7.7 | | `.param` in `isspacep`/`cvta` | none |
| 7.8 | `sm_89`, `sm_90` | cluster level and `.cluster` scope; `.shared::cta`/`::cluster`; `mapa`; `barrier.cluster`; cluster special registers and directives; e4m3, e5m2 formats; grid dependencies | none |
| 8.0 | `sm_90a` (first arch-specific) | warpgroup level (`wgmma`); bulk and tensor async copies, tensor maps; packed integers `.u16x2`/`.s16x2`; `mbarrier` transaction counts; `.unified` attribute; `setmaxnreg` | none |
| 8.1 | | `st.async`, `red.async`; vector `atom`/`red`; multimem addresses in the memory model; `.satfinite`; `.oob` | none |
| 8.2 | | `.mmio` operations; predicate destination for `lop3` | performance note only |
| 8.3 | | `.b128` type on `ld`/`st`/`mov`/`atom`; `.param::entry`/`::func`; `tensormap.replace` | none |
| 8.4 | | `.b128` at sys scope; FP8 in `mma` | none |
| 8.5 | | `mma.sp::ordered_metadata` | four metadata values declared undefined |
| 8.6 | `sm_100`, `sm_100a`, `sm_101`, `sm_101a` | tensor memory and `tcgen05.*`; mixed-precision arithmetic; `.f32x2`; e2m1, e2m3, e3m2, ue8m0 formats; `fence` acquire/release; `clusterlaunchcontrol` | none |
| 8.7 | `sm_120`, `sm_120a` | `.rs` (stochastic) rounding; x4 packed float types; block scaling in `mma` | clarifications |
| 8.8 | `sm_103*`, `sm_121*`, all `f` targets | family-specific targets; 256-bit `ld`/`st`; three-input `min`/`max` | float-to-integer conversion of NaN clarified |
| 9.0 | `sm_88`, `sm_110*` | `sm_101*` renamed to `sm_110*`; `.blocksareclusters`; `.abi_preserve*` | `tcgen05` `.cta_group` must agree within a kernel |
| 9.1 | | s2f6 fixed-point; `.volatile` on local; multimem bulk copies | none |
| 9.2 | | packed `.u8x4`/`.s8x4` arithmetic; `add.sat` | `wgmma` FP8 accumulation precision clarified |
| 9.3 | | fabric operations and fabric proxy; `mbarrier` layouts and phase types; `.language` directive | `red.async` scope clarified |
| 9.4 | `sm_107*` | per-CTA global memory; `ld.proxy::readonly`; ue5m3; packed float arithmetic; `.noftz`; `spcompress`/`spdecompress` | none |
| 9.5 | | `.metadata_section`; locality special registers; `.2pi` on `sin`/`cos` | `tensormap.replace` default clarified |

Observations:

- No entry changes the defined result of a previously valid program. The exceptions to
  "valid at v implies same behaviour at v' > v" are the `sm_101` rename and behaviour newly
  declared undefined (8.5, 9.0).
- Nothing is removed in 7.0 to 9.5. Deprecated but still present: `shfl` and `vote` without
  `.sync`, the `.tex` state space, `.maxnctapersm`, and (from 9.5, marked for removal)
  `fabric.wait.sync_restrict::reads`.
- The major version changed twice (8.0, 9.0). The spec says a major bump signals
  incompatible changes (11.1.1), but the release notes list none beyond the above.

## 3. Underspecified behaviour

Keyword counts outside the release notes: "undefined" on 206 lines, "unspecified" on 33,
"implementation-defined/specific" on 21. They fall into five kinds.

| Kind | Examples |
|---|---|
| Undefined on a violated precondition | misaligned address (6.4.1); state space not matching the address; generic address outside its window; duplicate destination vector elements (6.4.3); `brx.idx` index out of range; call not matching its prototype; access after `stackrestore`; operation on an uninitialized `mbarrier` |
| Undefined on non-uniform warp execution | collective instructions (`mma`, `wmma.*`, `ldmatrix`, `tcgen05.*`, aligned `barrier`) in divergent code; executing thread not in the member mask of a `.sync` instruction; a warp thread has exited |
| Unspecified value | integer division by zero; NaN payload for f16 and f32 results; `shfl` from an inactive thread; uninitialized memory ("unknown but constant", 8.2.6); registers gained by `setmaxnreg` |
| Unspecified computation | `mma`/`wmma` accumulation order, rounding and subnormal handling; approximate functions within an error bound; element order of vector and packed memory operations (8.2.4); multiply-add fusion without a rounding modifier |
| Implementation- or environment-defined | tf32 layout; location of `.param` space; `mbarrier` state encoding; `wmma` fragment layout; `WARP_SZ`; clocks, timers, `%smid`; pragmas |

## 4. Instruction archetypes

Grouped by what an instruction needs from the core. Chapter 9.7 has 21 families and about
140 reserved opcode keywords.

| # | Archetype | Members (examples) | Needs from the core |
|---|---|---|---|
| A | Thread-local, deterministic | integer arithmetic, logic, shifts, bit fields, `mov`, `set`/`setp`/`selp`, integer `cvt`, video instructions | registers, type interpretation, destination extension rules (9.4.1) |
| B | Thread-local with hidden state | `add.cc`, `addc`, `sub.cc`, `subc`, `mad.cc`, `madc` | per-thread carry flag |
| C | Correctly rounded float | `add`, `sub`, `mul`, `fma`, `div`, `sqrt`, `rcp` with a rounding mode; float `cvt` | float layer, rounding modes, `.ftz`/`.sat`/`.relu`/`.satfinite` |
| D | Float with allowed result sets | approximate `div`/`rcp`/`sqrt`/`rsqrt`, `sin`, `cos`, `lg2`, `ex2`, `tanh`; unrounded `add`/`mul` (fusion); NaN results | oracle constrained by an admissibility predicate |
| E | Lane-wise packed and vector | `.f16x2`, `.bf16x2`, `.f32x2`, `.u8x4`, FP8 packed types, `.v2`/`.v4` | packed views over bit vectors, mapping a scalar operation over lanes |
| F | Memory access | `ld`, `st`, `ldu`, `cvta`, `isspacep`, `mapa`, `prefetch` | memory, state spaces and windows, alignment faults, access qualifiers and scopes |
| G | Atomic memory | `atom`, `red` | atomic read-modify-write |
| H | Control flow and calls | `bra`, `brx.idx`, `call`, `ret`, `exit`, `trap`, guards, `alloca`, `stacksave`, `stackrestore` | pc, labels, call stack, `.param` passing, indirect calls, stack memory |
| I | Block and cluster synchronization | `bar`/`barrier`, `barrier.cluster`, `mbarrier.*`, `fence`/`membar`, `nanosleep` | blocking steps, barrier state, wake-up |
| J | Warp-collective, synchronous | `shfl.sync`, `vote.sync`, `match.sync`, `redux.sync`, `elect.sync`, `activemask`, `wmma.*`, `mma`, `mma.sp`, `ldmatrix`, `stmatrix`, `movmatrix` | one step over a set of threads with a member mask; uniformity preconditions |
| K | Asynchronous | `cp.async*`, `st.async`, `red.async`, `wgmma.*`, `tcgen05.*` | in-flight operations, completion events, warpgroups, tensor memory |
| L | Environment-facing | special registers, textures and surfaces, `fabric.*`, `multimem.*`, `tensormap.*`, cache policies, `griddepcontrol`, `clusterlaunchcontrol`, `setmaxnreg`, `pmevent`, `brkpt`, `trace.mark` | launch configuration, host and other-device model, opaque external effects |

Suggested pilot instructions, one per archetype: `add.s32` (A), `addc` (B), `fma.rn.f32` (C),
`rcp.approx.f32` and unrounded `mul.f32` (D), `add.f16x2` (E), `ld`/`st` (F), `atom.add` (G),
`bra` and `call` (H), `bar.sync` (I), `mma.sync` and `shfl.sync` (J), `cp.async` with
`cp.async.wait_group` (K), a `%tid` read (L). For gating: `szext` (added in 7.6) and
non-`.sync` `vote` (deprecated).

**Order of the pilots** (decided 2026-11-25). The goal is error bounds for an inference
engine, so what such a kernel is made of comes first, and synchronization and
asynchronous operations last:

| | Kind | Pilots | Status |
|---|---|---|---|
| 1 | A, L | `mov`, integer `add`, a `%tid` read | done, in part; `add.sat.u32` too, and `cvt` between integer types (2026-12-02) |
| 2 | F | `ld`, `st` | done, in part: plain accesses, scalar and vector |
| 3 | H, A | `bra`, `call`, with `setp` for the condition; `ret` is done | done, in part: direct and indirect calls; `brx.idx` is left |
| 4 | C | `fma.rn.f32` | done, in part: `.f32` and `.f64`, all rounding modes, `.ftz`, `.sat`; floating-point `add` and mixed-precision `add` (`.f32.f16`, `.f32.bf16`) with a rounding modifier in the same way |
| 5 | D | `rcp.approx.f32`, unrounded `mul.f32` | done, in part: `rcp` with `.approx` and with a rounding modifier; floating-point `mul`, and `mul` and `add` without a rounding modifier with multiply-add fusion; `sub` and `neg` are left |
| 6 | E | `add.f16x2` | done, in part: half-precision `add` and `mul` with `.f16`, `.f16x2`, `.bf16` and `.bf16x2`, with `.rn` or without, `.ftz` and `.sat`, and multiply-add fusion in both elements of a packed type; a component of a vector register as destination is left |
| 7 | J | `mma.sync`, `shfl.sync` | done, in part: `shfl.sync` with its four modes, as the first collective instruction, with the step of a group in the core; `mma.sync` with `.u8`/`.s8` elements and shape `.m16n8k16`, as the first aligned instruction, with the meeting of a whole warp in the core, and its law for a step of the warp; `mma.sync` with `.f16` elements (`.f32.f16.f16.f32`), its result held to a bound the launch lists; the laws of that form and the other shapes and types are left |
| 8 | B, G | `addc`, `atom.add` | done, in part: `add.cc` and `addc{.cc}`, and `sub.cc` and `subc{.cc}`, with the carry flag as state of the thread, which remembers whether an addition or a subtraction wrote it, and its effects in the core; `mad.cc` and `madc` are left (they need integer `mul` first); `atom.add` on global memory with `.u32`, `.s32` and `.u64` and the scopes `.gpu` and `.sys`, as a load and a store in one step with a mark for the record of a run, its law for a step, and a theorem that threads adding to one word lose no addition under any schedule, also for a kernel from its launch (`Kernels/Counter`); the other operations of `atom`, its floating-point and vector forms, `.shared` memory, the scopes `.cta` and `.cluster`, and `red` are left |
| 9 | I, K | `bar.sync`; `cp.async` with `cp.async.wait_group` | done, in part: `bar.sync` and `barrier.sync`, with and without a thread count, on barriers whose state is the arrivals the threads keep, the step that completes a barrier, laws for the barrier without a count, and a kernel proved under every schedule with progress (`Kernels/Exchange`); the trace of a run with the properties `Synchronized`, `RaceFree` and `Uniform`; `cp.async` with `commit_group`, `wait_group` and `wait_all`, the copy performed when it is initiated and in flight in the trace. Left: `bar.arrive` and `bar.red`, laws with a thread count across steps, the trace properties proved for a kernel, laws and a kernel for `cp.async`, its source size and bulk forms |
| 10 | gating | `szext`, non-`.sync` `vote` | done: `szext` (PTX 7.6); `vote.sync`, and `vote` and `shfl` without `.sync` as forms that are decoded and gated (removed for `sm_70` and higher with PTX 6.4); the feature table of the instruction library, and its check compared with `ptxas` on a grid of versions and targets |

After step 4 a loop over memory with rounded arithmetic can be written, which is what the
end-to-end proof on a dot product needs (`docs/design.md`, section 11).

## 5. Decisions taken on the open questions

Decided on 2026-11-16.

1. **Target floor.** Dynamic semantics are given only for `sm_70` and later, where the spec's
   memory model and independent thread scheduling apply. Older targets are recognized by the
   gating check but have no semantics.
2. **Concurrency model.** The executable core is operational and sequentially consistent.
   The axiomatic model of chapter 8 is not formalized now. Two provisions keep it possible
   later without unlocking the core:
   - memory events keep their qualifiers (semantics, scope, proxy, state space) instead of
     discarding them;
   - the condition under which the sequential model is trusted is a named predicate that
     kernel theorems carry as a proved hypothesis. Its link to chapter 8 is the one explicit
     assumption. Race freedom in the spec's sense is not enough: conflicting strong
     operations are not a data race (8.7.1) but may still behave non-sequentially without
     `fence.sc` (store-buffering litmus test, 8.10).
3. **Asynchronous and environment-facing features.** The core state is extensible and has
   one generic mechanism for in-flight operations, so that tensor memory, fabric, multimem
   and textures can be added without unlocking it.
   *Superseded later the same day:* no open extension. All state and effects are defined in
   the core; features whose state it lacks are `unsupported` until a versioned core release
   adds them (`docs/design.md`, section 3).
4. **Assembler freedom.** Multiply-add fusion of unrounded float instructions is a
   nondeterministic choice in the semantics, and there is a well-formedness predicate
   ("every float instruction carries a rounding modifier") under which the choice disappears.
