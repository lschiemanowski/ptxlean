# Coverage pass: what every instruction needs of the core

Written on 2026-12-02, from the text of chapter 9.7 of the PTX ISA 9.5 specification
(`spec/ptx-isa-9.5.html`), before the core is locked (`docs/design.md`, section 11,
condition 2). For every instruction of the chapter it says which effects and which state
of the machine its semantics would use, and whether the core has them. Nothing here is
implemented by this pass, and nothing was run on a device; where `ptxas` of CUDA 13.2 was
asked whether it takes a family on a target, it says so.

The scoping read (`docs/scoping.md`) sampled the chapter. This pass is what shows whether
the closed list of effects and the state of the machine are enough, and which families
begin as `unsupported`.

## 1. How to read the tables

What the core has (`docs/design.md`, 7.1 and 8.2), with the letter used below:

| | Needs | In the core |
|---|---|---|
| R | registers, special registers, constants; a function of the operands | `Sem.read`, `Sem.write`, `sreg`, `ctx` |
| O | R, and a result the spec leaves open | the oracle (`choose`), the bounds a launch lists (`accuracy`), the choices of the assembler (`choices`), exact values for fusion |
| C | the carry flag | `carry`, `setCarry` |
| M | memory | `load`, `store` with an `Access`, `addrOf` |
| G | threads of a warp that execute it together, by a mask | the step of a group (`Collective`) |
| W | the whole warp at one instruction (`.aligned`) | `Collective.aligned`, `Thread.passed` |
| B | the sixteen barriers of a CTA | `arrive`, `Thread.arrivals`, the step that completes a barrier |
| A | the non-bulk asynchronous copies of a thread | `initiate`, `commit`, `await`, `Thread.copies` |
| K | control: the next instruction, a call, the end of a thread | `Control`, the frames of a thread |

The last column of each table:

* **fits**: the core has what the instruction needs. What is left is the work of an
  instruction file.
* **+ n**: fits with the addition number *n* of section 3, which is small and named.
* **? n**: waits on decision number *n* of section 4.
* **out**: outside what the machine of the model is (another device, the host, a debugger);
  proposed to begin and stay `unsupported`. Section 5.

"Pilot" marks an instruction that has a file in `PTXLean/Instructions/`, in part.

## 2. The instructions

### 9.7.1 Integer arithmetic

| Instructions | Needs | |
|---|---|---|
| `add` (pilot), `sub`, `mul`, `mad`, `clmad`, `mul24`, `mad24`, `sad`, `div`, `rem`, `abs`, `neg`, `min`, `max`, `popc`, `clz`, `bfind`, `fns`, `brev`, `bfe`, `bfi`, `szext` (pilot), `bmsk`, `dp4a`, `dp2a` | R. division by zero "yields an unspecified, machine-specific value": O | fits |

### 9.7.2 Extended-precision integer arithmetic

| Instructions | Needs | |
|---|---|---|
| `add.cc`, `addc`, `sub.cc`, `subc` (pilots), `mad.cc`, `madc` | R, C | fits |

### 9.7.3 to 9.7.6 Floating point: single and double, half, mixed and alternate precision

| Instructions | Needs | |
|---|---|---|
| `testp`, `copysign`, `abs`, `neg`, `min`, `max` | R; the payload of a NaN: O | fits |
| `add`, `mul` (pilots), `sub`, `fma` (pilot), `mad`, `div` with a rounding mode | R, O for a NaN; without a rounding modifier fusion: O | fits |
| `div.approx`, `div.full`, `rcp` (pilot), `rcp.approx.ftz.f64`, `sqrt`, `rsqrt`, `rsqrt.approx.ftz.f64`, `sin`, `cos`, `lg2`, `ex2`, `tanh` | O, with a bound from the spec ("maximum ulp error") or from the launch | fits |
| half precision `add`, `mul` (pilots), `sub`, `fma`, `neg`, `abs`, `min`, `max`, `tanh`, `ex2` | as above, in each element of a packed type | fits |
| mixed precision `add` (pilot), `sub`, `fma`, `mul`; alternate formats `add`, `sub`, `mul`, `fma` | as above; the formats `.e4m3` and the like need their numbers in `Float` | fits |

### 9.7.7 to 9.7.9 Comparison, selection, logic and shift

| Instructions | Needs | |
|---|---|---|
| `set`, `setp` (pilot), `selp`, `slct`, half precision `set`, `setp` | R | fits |
| `and`, `or`, `xor`, `not`, `cnot`, `lop3`, `shf`, `shl`, `shr` | R | fits |

### 9.7.10 Data movement and conversion

| Instructions | Needs | |
|---|---|---|
| `mov` (pilot), with the address of a variable, a label or a function | R, `addrOf`, `ctx` | fits |
| `shfl.sync` (pilot); `shfl` (removed, decoded) | G | fits |
| `prmt`, `cvt` (pilot for integers), `cvt.pack`, `spcompress`, `spdecompress` | R; `cvt` to a floating-point type: O for a NaN | fits |
| `ld`, `st` (pilots) with `.weak`, `.volatile`, `.relaxed`, `.acquire`, `.release` and a scope | M; the synchronization of the access for the trace | + 1 |
| `ld`, `st`, `atom` with `.mmio` | memory whose accesses have effects outside the machine | out |
| cache operators (`.ca`, `.cg`, `.cs`, `.lu`, `.cv`, `.wb`, `.wt`) and eviction hints on `ld` and `st`; `prefetch`, `prefetchu`, `applypriority`, `applypriority.async.bulk`, `applypriority.async.bulk.tensor`, `cp.async.bulk.prefetch`, `cp.async.bulk.prefetch.tensor` | "performance hints only": no state | fits |
| `createpolicy` | R: an "opaque 64-bit register", so its bits are O | fits |
| `ld.global.nc` | M. The "non-coherent read-only cache" may hold what the memory held before a store of the same launch | ? 6 |
| `ldu` | M, with the promise that "the address is guaranteed to be the same across all threads in the warp" | ? 4 |
| `st.bulk` | M: zeros to shared memory | fits |
| `discard` (pilot, 2026-12-03) | M with bytes that have no value (`Mem.vague`): "a weak write of an unstable indeterminate value: reads [...] may return different bit patterns each time" | fits |
| `isspacep`, `cvta`, `mapa`, `getctarank` | R, the windows of the layout and the slices of a cluster (`ctx`) | fits |
| `cp.async`, `cp.async.commit_group`, `cp.async.wait_group`, `cp.async.wait_all` (pilots) | M, A | fits |
| `cp.async.bulk`, `cp.reduce.async.bulk`, `cp.async.bulk.tensor`, `cp.reduce.async.bulk.tensor`, `cp.async.bulk.commit_group`, `cp.async.bulk.wait_group`, `st.async` | M, A with groups of their own for bulk copies; completion through an `mbarrier`; the shared memory of another CTA of the cluster as destination; a tensor map read from memory | ? 1, + 1 |
| `tensormap.replace`, `tensormap.query.alloc_class_large` | M: fields of a 128-byte object, whose layout the spec does not give ("opaque") | ? 1 (used only with tensor copies) |
| `multimem.ld_reduce`, `multimem.st`, `multimem.red`, `multimem.st.async`, `multimem.cp.async.bulk`, `multimem.cp.reduce.async.bulk` | memory "residing on each GPU's memory" | out |

### 9.7.11 Fabric instructions (PTX 9.3)

| Instructions | Needs | |
|---|---|---|
| `fabric.try_get`, `.try_put`, `.try_red`, `.try_pullred`, `.try_atom`, the `.async.tensor` forms, `fabric.submit`, `fabric.wait` | resources of other devices behind a handle, operations that can fail, completion and reports through an `mbarrier`. `ptxas` of CUDA 13.2 does not know them | out |

### 9.7.12 and 9.7.13 Textures and surfaces

| Instructions | Needs | |
|---|---|---|
| `tex`, `tld4`, `txq`, `istypep` | textures and samplers the host binds; filtering whose result the spec does not define to the bit | out |
| `suld`, `sust`, `sured`, `suq` | surfaces the host binds: a memory of its own, addressed by coordinates | out |

### 9.7.14 Control flow

| Instructions | Needs | |
|---|---|---|
| `{}`, `@`, `bra` (pilot), `call` (pilot), `ret` (pilot), `exit` | K. `exit` ends the thread from inside a call | fits |
| `brx.idx` | K, the table of a `.branchtargets` directive, which linking has | fits |
| `bra.uni`, `brx.idx.uni`, `call.uni` | K, with the promise that the threads of the warp agree | ? 4 |

### 9.7.15 Parallel synchronization and communication

| Instructions | Needs | |
|---|---|---|
| `bar.sync`, `barrier.sync` (pilots) | B | fits |
| `bar.arrive`, `barrier.arrive` (pilot, 2026-12-03) | B with an arrival that does not wait (`Arrival.waits`); the arrival as an event of the trace | fits |
| `bar.red`, `barrier.red` (pilot, 2026-12-03) | B, and a predicate each arriving thread brings (`Arrival.brings`), reduced when the barrier completes | fits |
| `bar.warp.sync` | G, bringing nothing, and ordering memory among its lanes (`Collective.orders`, added after the review of 2026-12-04) | fits |
| `barrier.cluster.arrive`, `barrier.cluster.wait` (pilot, 2026-12-03) | the barrier of the cluster: how often each thread of its CTAs has arrived (`Thread.cluster`), and a thread that stands at the instruction (`Step.clusterGoes`) | fits |
| `membar`, `fence` (pilot, 2026-12-03) | no state in a sequentially consistent memory; an event for the order of the trace (`Eff.fence`, the event `fence`). With `.proxy.async`: the same, and it orders what the generic proxy did before a tracked copy | fits |
| `atom` (pilot for `.add`), `red` | M, atomic because an instruction is one step. With `.cta` or `.cluster` as scope one step is not the meaning | ? 5 |
| `red.async` | as `st.async` | ? 1 |
| `vote.sync` (pilot), `match.sync`, `redux.sync`; `vote` (removed, decoded) | G | fits |
| `elect.sync` | G; "Election of a leader thread happens deterministically", and which thread it is is not said | fits (a probe, or a number the launch lists) |
| `activemask` (pilot, 2026-12-03) | an answer of the oracle, held to the thread itself and the threads of the warp that have not exited (`Eff.activemask`) | fits |
| `griddepcontrol.launch_dependents`, `.wait` | other grids of the same process | ? 6 |
| `mbarrier.init`, `.inval`, `.expect_tx`, `.complete_tx`, `.arrive`, `.arrive_drop`, `.test_wait`, `.try_wait`, `.pending_count`, `.check_layout`, `cp.async.mbarrier.arrive` | an object in shared memory with phases and counts; arrivals and completions the system performs later (pilots, 2026-12-02 and 2026-12-03: `Mbar`, `Mbar.Signal`) | fits |
| `tensormap.cp_fenceproxy` | M, and a third proxy with a fence in one direction for a range of addresses, which the trace does not have | outside this version (2026-12-04) |
| `clusterlaunchcontrol.try_cancel`, `.query_cancel` | clusters of the grid that have not started, and may never start; completion through an `mbarrier` | ? 1, ? 6 |

### 9.7.16 Warp-level matrix multiply-accumulate

| Instructions | Needs | |
|---|---|---|
| `mma.sync` (pilot for two forms), with every shape and type, block scaling, `mma.sp` | W, O with the bound of a launch | fits |
| `wmma.load`, `wmma.store`, `wmma.mma`, `ldmatrix`, `stmatrix`, `movmatrix` | W, M | fits |

### 9.7.17 Asynchronous warpgroup-level matrix multiply-accumulate (`sm_90a` only)

| Instructions | Needs | |
|---|---|---|
| `wgmma.mma_async`, `wgmma.mma_async.sp`, `wgmma.fence`, `wgmma.commit_group`, `wgmma.wait_group` | four warps together (a warpgroup); an operation in flight that writes registers of all of them; groups of such operations; reads of shared memory by the operation | ? 2 |

### 9.7.18 TensorCore, fifth generation (`sm_100a` and `sm_100f`)

| Instructions | Needs | |
|---|---|---|
| `tcgen05.alloc`, `.dealloc`, `.relinquish_alloc_permit` | Tensor Memory: a memory of each CTA, 512 columns of 128 lanes of 32 bits, allocated in columns; an instruction that blocks until columns are free | ? 3 |
| `tcgen05.ld`, `.st`, `.wait` | W, Tensor Memory, operations in flight that write registers | ? 3, ? 2 |
| `tcgen05.cp`, `.shift`, `.mma`, `.mma.sp`, `.mma.ws`, `.mma.ws.sp`, `.commit`, `.fence` | Tensor Memory, shared memory through descriptors, a pair of CTAs (`.cta_group::2`), completion through an `mbarrier` | ? 3, ? 1 |

### 9.7.19 Stack manipulation

| Instructions | Needs | |
|---|---|---|
| `alloca`, `stacksave`, `stackrestore` (pilots, 2026-12-03) | local memory a call allocates while it runs, and a stack pointer in its frame (`Frame.stack`) | fits |

### 9.7.20 Video instructions

| Instructions | Needs | |
|---|---|---|
| `vadd`, `vsub`, `vabsdiff`, `vmin`, `vmax`, `vshl`, `vshr`, `vmad`, `vset` and the forms with `2` and `4` | R | fits |

### 9.7.21 Miscellaneous

| Instructions | Needs | |
|---|---|---|
| `nanosleep`, `pmevent`, `trace.mark` | nothing a program can see: time, and counters of the profiler | fits (no effect) |
| `trap` (pilot, 2026-12-03), `brkpt` | the launch stops (`Failure.aborted`), or is suspended for a debugger | fits; `brkpt` stays outside |
| `setmaxnreg` | "a hint"; `.inc` "blocks the execution until enough registers are available" in a pool of the CTA | ? 3 |

## 3. Additions that are small and named

Each is a field or a case in a structure the core has, with no new mechanism. **Built on
2026-12-03**, each with a first instruction that uses it, except where said: the cluster
barrier of point 3 is not, and of point 1 the loads and stores that name a
synchronization are not decoded as defined yet (the field is there, and the trace reads
it).

| | What the core has now | First use |
|---|---|---|
| 1 | `Access.sync` and `Access.proxy`, the same in `Trace.Op`; two operations are morally strong if both are strong (atomic, or a load or a store that names a synchronization), each with a scope that includes the thread of the other, through the same proxy, on the same bytes (8.7) | the chunks of `cp.async.bulk` are of the asynchronous proxy; the trace reads the proxy from the operation |
| 2 | `Mem.vague`, the fault `indeterminate`, `Mem.loadWith`; the effect `discard`; a load of such bytes asks the oracle | `discard` |
| 3 | `Arrival.brings`, the effect `bring`, `Step.reduce` when a barrier completes; the events `arrive` and who waited, in the trace | `bar.red`, `bar.arrive` |
| 4 | `Frame.stack`, the effects `stackptr`, `alloca`, `restore` | `stacksave`, `alloca`, `stackrestore` |
| 5 | `Failure.aborted` | `trap` (and `exit`, which needed nothing new) |

1. **The synchronization of a plain access, and fences, for the trace.** `Access` says of
   an atomic operation its `.sem` and scope, and the comment of the structure lists as to
   come "the synchronization of a load or a store (`.volatile`, `.relaxed`, `.acquire`,
   `.release`, `.mmio`) with its scope, and `.shared::cluster`". The memory of the model
   is sequentially consistent, so none of them changes a step. They change which pairs of
   operations are morally strong, so `Trace.Op` needs them, and a `fence` needs an event
   (the event is built, 2026-12-03, with `membar` and `fence`; the rest is not).
   Also here: the proxy of an access (generic, async, tensormap), which is a field of the
   same kind.
2. **Indeterminate bytes** (`discard`, and the bytes `cp.async.bulk` with `.ignore_oob`
   leaves "indeterminate"). Bytes of memory that have no value, where a load asks the
   oracle each time. A region has bytes with values today.
3. **Barriers: what an arrival brings, and the barrier of a cluster.** `Arrival` gets what
   `bar.red` reduces (a predicate), and a barrier can belong to a cluster and not a CTA.
   Arrivals become events of the trace, which `bar.arrive` needs (already listed for
   pilot 9).
4. **A stack in the frame** (`alloca`). A frame gets a stack pointer and the regions it
   allocated in local memory, freed when the call returns or by `stackrestore`. The
   design note lists it as "not yet placed" (8.2).
5. **A launch that stops** (`trap`). A third way for a behaviour to end, beside failure
   and the end of all threads: "Abort execution and generate an interrupt to the host
   CPU". Not undefined behaviour and not
   unsupported.

## 4. What needs a decision

Each of these is a mechanism the core does not have. For each: what it is, which
instructions are behind it, and what is proposed.

1. **Operations that complete at a time of their own, where the program can ask whether
   they have** (`mbarrier`; bulk and tensor copies, `st.async`, `red.async`,
   `clusterlaunchcontrol`, `tcgen05.commit`; the fabric operations).

   The copy of `cp.async` is performed when it is initiated, and that it is in flight is
   a matter of the trace (8.5). That works because the only way to observe completion is
   to wait for it. An `mbarrier` is different: `mbarrier.test_wait` and `.try_wait` do
   not block, they answer whether the phase is complete, and a program branches on the
   answer. A model in which a tracked operation completes at once has only the runs in
   which the answer is yes, and a theorem about every behaviour of the model would not
   be about every behaviour of the device.

   What is needed: the state of an `mbarrier` object (phases, pending arrivals, expected
   arrivals, the count of transactions, with `.layout::v1` a report), which lives at an
   address of shared memory and is "opaque"; and completions the system performs, either
   as steps of the environment (which `Step` and `Run` list as not built) or as answers
   of the oracle to each test, held to "not complete before it can be, and complete at
   last". The second keeps `Step` as it is and puts the condition on the oracle; it needs
   fairness in `Run` to prove that a loop around `try_wait` ends.

   On an RTX 5090 (`scripts/probes/mbarrier.py`, 2026-12-02): a thread that starts a
   bulk copy tracked by an `mbarrier` and asks at once with `test_wait` was answered no
   in all of 240 launches, and `try_wait` answered yes after 1 to 7 rounds, more for
   larger copies.

   Decided on 2026-12-02 (`docs/design.md`, section 10, point 4), and begun: the object
   and the operations of a thread are built (`PTXLean/Core/Memory/Mbarrier.lean`,
   `PTXLean/Instructions/Mbarrier.lean`), with the ordering a release arrival and an
   acquire wait give in the trace; and the signals of tracked operations, delivered
   through the oracle before the next operation on the object, with `cp.async.bulk` from
   global memory to the shared memory of the CTA as the first source, and the theorem
   that this has the answers of a delivery at any time (`Mbar.anytime_eq`).

   As proposed: build it before the lock. `ptxas` takes `mbarrier` from `sm_80` and bulk
   copies from `sm_90`, the RTX 5090 has both, and a kernel of an inference engine written
   for this hardware uses them. This is the one family that is in scope, on the test
   device, and not covered.

2. **Operations in flight that write registers, and four warps together** (`wgmma`;
   `tcgen05.ld`). Between `wgmma.mma_async` and a `wgmma.wait_group` that covers it,
   reading the accumulator registers is undefined. That is the rule of `cp.async` with
   registers in the place of bytes: `Thread.copies` with a second kind of destination.
   The warpgroup is a meeting of four warps where `Collective` has one.

   Proposed: not before the lock. `ptxas` takes `wgmma` for `sm_90a` only, so nothing of
   it can be run on either test device. Begin as `unsupported`, and reopen the core for
   it if a Hopper device is ever a target. **Confirmed on 2026-12-03.**

3. **Tensor Memory, and instructions that block on a pool** (`tcgen05`; `setmaxnreg`).
   A third memory of a CTA with an allocator, and instructions that wait until a
   resource is free.

   Proposed: not before the lock, for the same reason: `ptxas` takes `tcgen05` for
   `sm_100a` and not for `sm_120` (`setmaxnreg`: the `a` and `f` targets only). Begin as `unsupported`.
   **Confirmed on 2026-12-03.**

4. **What the threads of a warp do together when no instruction says so**
   (`activemask`; the promises of `.uni` and `ldu`). The model schedules threads one by
   one and has no notion of the threads that are "active" at an instruction. For `.uni`
   the design note already asks "what a program is that breaks the promise" (`Step`, the
   rest).

   Proposed: decide before the lock, because the answer may be a field of the step. The
   candidates: `activemask` as an answer of the oracle that contains the thread itself and
   no thread that has exited; the promise of `.uni` as a condition on the trace, like
   `Uniform`, and no change of a step. **Confirmed on 2026-12-03.** The answer for
   `activemask` has to be held to the threads of the warp that have not exited, which an
   instruction cannot see, so it is an effect of its own (built on 2026-12-03,
   `Eff.activemask`, `Interp.activeOk`). The promise of `.uni` is not built, and the core
   is locked without it (decided 2026-12-03; `docs/design.md`, 7.3).

5. **The scope of an atomic operation.** With `.cta` or `.cluster` two operations of
   threads outside each other's scope are not atomic to each other (already listed for
   pilot 8). Proposed: a condition on the trace (the operations on a word all have a
   scope that contains the threads that perform them), and no change of a step. To
   confirm with addition 1, which carries the scope. **Confirmed on 2026-12-03**, and the
   condition is one the trace has: `RaceFree` asks of two conflicting operations that are
   not ordered that each is strong with a scope that includes the thread of the other.

6. **What happens outside the launch** (`griddepcontrol`, `clusterlaunchcontrol`,
   `ld.global.nc`). The machine is one launch with the
   memory it starts with. Other grids that write the same memory, clusters that are
   cancelled before they start, and a cache that is not coherent with stores are all
   outside it.

   Proposed: an assumption in `Trust` and no state: no other grid runs while the launch
   does. Then `griddepcontrol` has no effect; `ld.global.nc` is a load from memory no
   thread of the launch writes, else undefined; `clusterlaunchcontrol.try_cancel` stays
   `unsupported`, because with it a launch does not consist of the threads the core
   starts. **Confirmed on 2026-12-03**; to be written down with `Trust`.

## 5. Proposed to stay outside

`unsupported` from the start, with no plan to change that: the fabric instructions and
`multimem` (other devices), `.mmio` (device memory with effects), textures and surfaces
(objects of the host, with results the spec does not fix), `brkpt` (a debugger).

## 5a. Outside this version, after the review of the whole core

The review of 2026-12-04 found families this note calls fitting that need a definition
the core does not have. Decided with the user: they are outside this version
(`docs/design.md`, 11, has the list and what each would need), and their rows above are
to be read with that: `cp.async.bulk` with a bulk group and `wait_group.read`,
`applypriority.async.bulk`; an `mbarrier` of another CTA and `.multicast`; `st.async`
and `red.async`; `tensormap.*` and the tensor copies; `.ignore_oob`;
`mbarrier.layout::v1`; the video instructions where an operand has a byte selector;
`ld` with `.unified` or `.proxy::readonly`; `prefetch` with `valid_addr`; `mma.sync` on a
warp that is not full; `trace.mark` with a metadata label; an aligned barrier under a
guard, and a barrier with a count at an unaligned instruction where a lane of the warp
has exited. `mov` of the address of a
label is not PTX (6.4.4 has the address of a function), and the row that lists it is
wrong in that.

## 6. What the pass says about the lock

* Of the 195 entries of the chapter, most fit the core as it is: all of integer,
  floating-point, comparison, logic and video arithmetic, plain memory, control flow,
  the collective instructions of a warp, and `mma` with its loads and stores.
* The effect list is short of one mechanism that is in scope and on the test device:
  completion that a program can ask about (decision 1). Everything else that is missing
  is either small (section 3), a condition on traces (decisions 4 to 6, if confirmed), or
  for targets that cannot be run here (decisions 2 and 3).
* So the lock waits on decision 1, on the confirmation of 4 to 6, and on the five
  additions of section 3, of which 1 and 3 touch `Trace` and should come before
  agents write the instructions that use them.
* State on 2026-12-03: decision 1 is built in its main part, 2 to 6 are confirmed, and
  the five additions are built. The minimal part of clusters is built too: the shared
  memory of another CTA of the cluster (`ld` and `st` with `.shared::cluster`, and a
  generic address) and the barrier of the cluster. The effect for `activemask` (decision 4) is built. Left of all this: what is listed
  for `mbarrier`. The full list is
  in `TODO.md`, "Left of the coverage pass". Since 2026-12-04 most of it is for after
  the lock (`docs/design.md`, section 11).

## 7. Which targets `ptxas` takes the families on

Asked of `ptxas` of CUDA 13.2 with PTX 9.2, one instruction of each family
(2026-12-02). "all" is `sm_75` and higher.

| Family | Targets |
|---|---|
| `alloca`, `stacksave`, `activemask`, `match.sync`, `bar.warp.sync`, `bar.arrive`, `bar.red`, `ldmatrix`, `ld.global.nc`, `cvta`, `isspacep`, `exit`, `trap`, `nanosleep`, `prefetch` | all |
| `mbarrier.init`, `redux.sync`, `discard` | `sm_80` and higher |
| `mbarrier.try_wait`, `cp.async.bulk`, `cp.async.bulk.tensor`, `st.async`, `red.async`, `barrier.cluster`, `griddepcontrol`, `multimem.st`, `elect.sync`, `getctarank`, `mapa` | `sm_90` and higher |
| `clusterlaunchcontrol`, `st.bulk` | `sm_100` and higher |
| `setmaxnreg`, `tensormap.replace` | `sm_90a`, `sm_100a`, `sm_120a`, `sm_120f` |
| `wgmma` | `sm_90a` only |
| `tcgen05` | `sm_100a` only, of the targets asked |
| `fabric` | none (PTX 9.3) |
