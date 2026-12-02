# TODO: core semantics

Scope: PTX ISA 7.0 to 9.5, formalized from the spec. This list covers the core only;
the full instruction set comes afterwards and is written by agents against the locked core.

## 0. Setup

- [x] Get the PTX ISA 9.5 spec: `scripts/fetch-spec.sh` fetches the HTML and PDF into the gitignored `spec/`, pinned by checksum
- [x] Lake package with the libraries `PTXLean.Core`, `PTXLean.Instructions` and `PTXLean.Reals`,
      on Lean v4.35.0 with Mathlib `v4.35.0`; all three build (root modules only, no content yet)
- [x] Import check `scripts/check-imports.py`: core imports only core and Lean; only
      `PTXLean.Reals` imports Mathlib. Tested locally on allowed and forbidden cases
- [ ] Run the CI workflow (`.github/workflows/ci.yml`) on GitHub; it has not been executed yet
- [x] Lean's module system is used in all three libraries; the house rule is in
      `docs/design.md`, section 2.3, and the import check enforces `module` headers and forbids
      `import all` across libraries

## 1. Scoping read of the spec

Results are in `docs/scoping.md`. The instruction chapter was mined and sampled, not read end to end.

- [x] Core-relevant delta table, 7.0 to 9.5
- [x] Shape of availability rules: a list of (since version, target rule) clauses with four kinds of
      target rule, attached to types, qualifiers and shapes as well as instructions
- [x] Inventory of underspecification: five kinds
- [x] Instruction archetypes: twelve, with a suggested pilot instruction for each
- [x] Highest PTX version the installed `ptxas` accepts: 9.2 (CUDA 13.2). Versions 9.3 to 9.5 are
      untestable locally until the toolkit is upgraded
- [ ] Decide whether to also fetch the archived specs for older versions, to cross-check the delta table
      and recover anything the 9.5 text no longer describes

## 2. Design

The design is in `docs/design.md`, consolidated on 2026-11-16. Its section 13 is the decision
log; parts marked provisional there are to be confirmed by the pilot, not by review.

Decided:

- [x] Target floor, concurrency model, fusion (also `docs/scoping.md`, section 5)
- [x] Project shape: one package, three libraries, import check, Lean's module system (2)
- [x] Architecture: a small closed kernel with plug-ins; instruction meanings are effect programs (3)
- [x] Module structure of `PTXLean.Core` in five layers (4)
- [x] One instruction is one atomic transition; waiting as phases (8.5)
- [x] No open extension; in-flight operations are data records in the core (3, 7.1, 8.5)

Open (`docs/design.md`, section 10):

- [ ] The effect set: unplaced items; operand helpers are in the core (decided)
- [ ] Form of readiness conditions
- [x] Collective instructions: an offer and an accept per thread, joined by the kernel in
      one step of the group (decided 2026-12-01; 8.3, 8.5)
- [ ] Completion of in-flight operations
- [x] Interpreters: one handler, a function of the machine and an oracle (decided
      2026-11-24, built 2026-11-25); open is only where the trace is produced
- [ ] Kernel guarantees and the proof calculus
- [ ] Statement of the trusted base
- [ ] Whether `Synchronized` should admit concurrent atomic updates (`atom`/`red`)

## 3. Build the core

Sections refer to `docs/design.md`. One item per module of section 4.

Layer 0, values. These do not depend on any open question:

- [x] `Config`: versions, targets, availability and the gating predicate (5.1); checked
      examples in `Tests/Core/Config.lean`, many reproducing `ptxas` verdicts
- [x] `Bits` and `Types`: resizing, lanes, the data type vocabulary, variable types, operand
      rules (5.2); checked examples in `Tests/Core/Bits.lean` and `Tests/Core/Types.lean`,
      including the spec's Tables 27 and 28 in full
- [x] `Float`: formats, exact operations on rationals, one rounding step, encoding (5.3);
      examples in `Tests/Core/Float.lean`; about 130,000 results compared with the RTX 5090
      in `Tests/Core/FloatGpu.lean`

Layer 1, program:

- [x] `Syntax`: constant expressions and their evaluation, operands, instructions,
      declarations, functions, modules (6.1); examples in `Tests/Core/Syntax.lean`, about 90
      of them reproducing what `ptxas` computes
- [x] `Linked` and the linking step: special registers, resolved operands, the decoder
      interface, `link` (6.2); examples in `Tests/Core/Linked.lean`, with at least one for each
      of the 151 `ptxas` probes of `scripts/probes/linking.sh`; compared with `ptxas` on random
      modules by `lake exe linkfuzz`
- [x] `Check`: target names and options, declarations as written (state space by place,
      array shape, initializer, linking directive), signatures, linking, gating under the
      target in force including the core's own features for types, special registers and
      `mask()` (6.3); examples in `Tests/Core/Variables.lean`, one for each of the 140
      probes of `scripts/probes/variables.sh`; still to add: the rules around `call`, and
      that `%perctamemoryoffset` and `%perctamemorysize` are used only in a kernel with
      `.minperctamemory` (10.34, 10.35; version 9.4, which `ptxas` here does not know)

Layer 2, machine:

- [x] `Memory`: regions, access with bounds and alignment, generic-address resolution, the
      layout as an input, the initial memory of a module, and the laws (7.2); examples in
      `Tests/Core/Memory.lean`. Revised on 2026-11-21 after a review: names for the shared
      memory of a launch, the parameter window as part of the global one, the image only
      for an admissible layout, function addresses below `2^bits`. Extended on 2026-11-24
      with the slices of the shared window of a cluster
- [x] `Thread`: registers per call and component, call frames, frame variables as regions
      of local memory supplied with the call, the carry flag (no value after a call begins
      or returns, 9.7.2), and the laws (7.1); examples
      in `Tests/Core/Thread.lean`; `scripts/probes/frames.ptx` on the GPU. Still to come
      with the instructions: `alloca` and the stack pointer
- [x] `Machine`: the launch record and which launches can happen, positions (warps and
      clusters from the indices), the special registers, the state of a launch and how it
      starts, and the laws (7.1); examples in `Tests/Core/Machine.lean`; `ids.ptx`,
      `cluster-shared.ptx`, `global-persist.ptx`, `smem-size.ptx` and `launch.sh` on the
      GPU. Revised on 2026-11-24 after a review: global and constant memory supplied
      whole, the life of a CTA, scopes of the environment's registers, the memory of a
      variable with its address, no condition on the target for clusters. Revised again the same day after
      a second review: one table of environment registers per scope, the promised forms
      of their values, no empty slice in a shared window that is not empty. And after a
      third: a cluster of fewer than `2^32` CTAs, the aggregate shared size tied to the
      reserved size. After a fourth: a variable may have no storage (also in `Memory`
      and `Thread`), the three shared-size registers describe one allocation. After a
      fifth: the storage assumption covers the launched kernel and what it reaches, and
      a placed `.extern` variable has storage at the start. Still to come
      with the instructions: barrier state, operations in flight; with `Step`: that the
      memory a launch ends with is one the next can begin with; with `ld` and `st`: that
      an access to the reserved shared memory is undefined (10.29); with `Trust`: that
      the oracle answers `%smid` below `%nsmid`
- [ ] `Trace`: event vocabulary and happens-before (7.3); decided 2026-11-25 that memory
      events are read off the record of a run, so the module comes with `Run`

Layer 3, kernel. Partly blocked on the open questions:

- [x] `Prog`: effect programs, the readings `run` and `log`, and the laws (8.1); examples
      in `Tests/Core/Prog.lean`. Revised on 2026-11-25 after a review: `log` is `run` with
      a record of effects and answers, for a handler with state
- [x] `Effect`: the effects for registers, special registers, addresses, the oracle and
      failure; control results; operand access with the width rules; and the laws (8.2);
      examples in `Tests/Core/Effect.lean`, run against a test handler. Extended on
      2026-11-25 with the static checks `Sem.canRead`, `Sem.canWrite` and
      `Sem.guardSafe`. Revised on
      2026-11-25 after a review: the narrow reads of special registers by `mov`, a
      selector only on a vector (also in linking), integer constants of type `.b128`,
      what the oracle must respect as a condition on the record (`Eff.admits`);
      `operands.sh` and `operands.ptx`. Still to come
      with the instructions: memory access, the carry flag, group steps, barriers,
      operations in flight, `call` and `trap`; with the decoders: that a special register
      is an operand of `mov` and `cvt` only, as in `ptxas`
- [x] `InstrDef`: the dynamic half of the instruction interface, a program per decoded
      form, and `InstrSet` (8.3). Still to come with the first collective instruction:
      the group of a form; with the first instruction that waits: how a form selects its
      program by phase
- [x] `Interp`: the state a program runs against, the handler for one thread, the oracle
      as a list of answers, the run of a program and its record, and the laws: what each
      effect does, what no program can do, what the oracle must respect (8.4); examples
      in `Tests/Core/Interp.lean`, on a kernel that declares registers, also through
      its linked instructions. Revised on 2026-11-25 after a review: `noAnswer` is the
      kernel's own (`Stop`), references are checked against the declarations (`Decls`),
      one entry point that checks the thread (`Interp.exec`), one predicate for
      behaviours (`Interp.Behaves`). Still to
      come: the effects that are not built, and the events of the trace
- [x] `Step`, first part: one step of one thread, with guards and control, and the laws
      (8.5); examples in `Tests/Core/Step.lean`, on a kernel with guards and a branch.
      Revised on 2026-11-25 after a review: `Step.Behaves`, no step in a later phase,
      the step taken apart with every equation (`Step.thread_ok_iff`), and the decoder
      is told whether an instruction is guarded (`LInstr.guarded`)
- [x] `Step`, group steps (2026-12-01): `Step.step` and `Step.step`, with `shfl.sync`
- [ ] `Step`, the rest: environment steps, waiting in a later phase (with the phase a form
      is in, and the guard read on entry only); the return from a call with `call`; the
      choice of the next thread with `Run`, built on `Step.Behaves`; what a program is
      that breaks the promise of `.uni`, before a `.uni` form is supported
- [x] `Run`, for steps of threads (2026-11-30): schedules, the run as executed
      (`Run.exec`), behaviours built on `Step.Behaves` with every scheduled thread
      running (`Run.Behaves`), launches that end (`Run.Completes`, `Run.Ends`), and what
      holds for one thread: one schedule, one final state, no failure. Fusion is in the
      thread state and the launch (8.6), not a relation on modules
- [x] `Run`, group steps (2026-12-01): a schedule names a step by a member; `Step.ready`,
      `Step.movers`, `Run.Unmoved`
- [ ] `Run`, the rest: environment steps and waiting in a later phase as transitions of a
      schedule; fairness; that steps of threads that share nothing commute

Layer 4, reasoning:

- [ ] `Trust`: `Synchronized`, `ExplicitRounding`, admissible oracle (9.1); and that the
      variables the code names have storage (`Layout.placesNamed`, `Frame.placesNamed`,
      `Start.placesNamed`, which exist), for the regions of every call the kernel makes
- [ ] `Logic`: proof calculus for effect programs, step and run rules (9.2)

Outside the core:

- [ ] Layer order added to the import check
- [ ] Parser for PTX text

## 4. Validate, then lock

- [x] Build safety (2026-11-25): a `decide +kernel` example that is false can use all the
      memory of the machine while Lean explains the failure. `scripts/check-examples.sh`
      evaluates the examples of a file first; builds run under a memory cap (`README.md`)

- [x] Harness, first part: printer from the syntax tree to PTX text (`Harness/Print.lean`) and
      `lake exe linkfuzz`, random modules checked by `check` and by `ptxas`
- [x] `linkfuzz` covers array shapes, initializers and state-space placement
- [ ] `linkfuzz` to cover the typing of calls (it skips modules that depend on it)
- [x] GPU probes on initializers and addresses, in `run.sh` (2026-11-21): `initializers`,
      `address-width`, `shared-extern`, `param-window`
- [x] GPU probe on call frames, in `run.sh` (2026-11-23): `frames`
- [x] GPU probes on positions, clusters and refused launches, in `run.sh` (2026-11-24):
      `ids`, `cluster-shared` (also with an unused variable), `global-persist`,
      `smem-size`, `shared-64k`, `shared-extern-sized`, `launch.sh`; `ptxrun.c` can launch a grid with clusters,
      several times; `limits.sh` asks `ptxas` about the capacity of shared memory
- [x] Probes on operands (2026-11-25): `operands.sh` asks `ptxas` which operands `mov`
      and others take; `operands.ptx` in `run.sh` checks their values on the GPU
- [ ] `.address_size 32` cannot be tested: `ptxas` of CUDA 13.2 refuses 32-bit addressing
- [ ] The capacity of the state spaces (`.const`: 64 KB; `.shared`: 48 KB or more per CTA)
      is not a rule of the core: a placed variable fits the windows of the layout, and
      the capacity is the device's (`limits.sh`, `shared-64k.ptx`). `ptxas` rejects a
      module with more constants, `check` does not
- [ ] The `debug` option of `.target` is not checked (`ptxas` wants debugging sections,
      which the syntax tree drops)
- [x] Differential test harness, first part (2026-11-25): `lake exe instrfuzz` generates
      random programs of `mov` and `add`, runs them on the RTX 5090 and in the
      model (`link`, `Machine.init`, `Step.thread`) and compares every register; a
      program that differs is cut down to its shortest beginning that differs
- [ ] Differential test harness, the rest: memory, several threads, floating point, the
      oracle replayed from the device
- [ ] Evidence record generated by the harness: spec only / assembler-checked / executed, per form and target
- [x] First instructions (2026-11-25): `mov`, integer `add` and `ret`, in part and marked
      as pilots, one file each (`PTXLean/Instructions/Mov.lean`, `Add.lean`, `Ret.lean`,
      put together in `Set.lean`); 95 `ptxas` probes on their forms
      (`scripts/probes/instructions.sh`), each with an example in the file of its
      instruction in `Tests/Instructions/`; 300 random programs agree with the GPU.
      Revised on 2026-11-25 after a review: malformed and not-yet-defined forms told
      apart, no floating-point read of a special register, the type of an instruction
      as a feature, `ret` through a real step; the harness counts a GPU that did not run
      apart from an observed difference
- [x] `ld` and `st` (2026-11-25): plain accesses in every state space and with generic
      addresses (`PTXLean/Instructions/Ld.lean`, `St.lean`, `Address.lean`); the core's
      `load` and `store` effects with their handler and laws; 122 `ptxas` probes on their
      forms, each with an example; 300 random programs with memory agree with the GPU.
      Revised on 2026-11-26 after a review: the address width of a state space
      (`Windows.spaceBits`, in the core), `.param::entry` kept through execution, what a
      spelling needs kept in the form, offsets limited to signed 32 bits, and the
      qualifiers read for validity before definedness.
      Not defined yet: the other synchronizations and their scopes, cache operators and
      hints, the vector forms, `.shared::cluster`, `st.param`, constant addresses, array
      elements, 32-bit addressing; and the rule that an access to the reserved shared
      memory is undefined (10.29)
- [x] `bra` and `setp` (2026-11-26): `PTXLean/Instructions/Bra.lean` and `Setp.lean`, with
      no change to the kernel; `!p` as an operand in the syntax. 184 `ptxas` probes on
      their forms, each with an example; 300 random programs with comparisons, forward
      branches and counted loops agree with the GPU. Not defined yet: `bra.uni` under a
      guard, the half-precision types of `setp`, `p|p` as destinations.
      Revised on 2026-11-26 after a review: a constant third source of `setp` on which
      device and spec differ is not defined (D4); a double NaN constant for `.f32` is
      converted (in the core, `Const.toBits?`); the half-precision forms are checked for
      validity before they are called not defined
- [x] `call` and the return from a call (2026-11-26, choices agreed before building):
      in the core `Step/Call.lean` (the call site as data, `Call.fits`, the frame of the
      callee from the oracle, call and return as transitions) and `Frame.rets`; in the
      instruction library `Call.lean`, `st.param`, and the rules of 7.1 in `Calls.lean`
      with `Instructions.check`. 89 `ptxas` probes, each with an example; kernels with
      recursion and with parameters in memory stepped in Lean; random programs with
      three device functions agree with the GPU.
      Revised on 2026-11-26 after a review: the kernel checks that a call site names
      declared registers and variables; matching compares alignment and dimensions and
      refuses values of less than 32 bits; register parameters of less than 32 bits are
      rejected by the core's check; an access to a `.param` variable by name stays
      inside it (`Access.var`); a return does not wait, which is what the device does
      and is recorded as deviation D5.
      Not defined yet: `call.uni` under a guard, parameters without a
      size, functions without a body. To come: laws for call and return (a call that
      returns leaves the registers and the local memory of the caller as they were,
      apart from the destinations), and that a module `Instructions.check` accepts never
      has a call refused by the kernel
- [x] `fma` (2026-11-26, choices agreed before building): `.f32` and `.f64`, the four
      rounding modes, `.ftz` and `.sat` (`PTXLean/Instructions/Fma.lean`, with
      `Floats.lean` for `.ftz`, `.sat` and a NaN result as the oracle's choice). 46
      `ptxas` probes, each with an example; 61 results compared with the GPU case by
      case (`fma.ptx`); random programs agree with the GPU, with the oracle answered as
      the device answers.
      Revised on 2026-11-26 after a review: `.ftz` flushes by the result after rounding
      without a lower bound on the exponent (25,032 results of the device in
      `Tests/Instructions/FmaGpu.lean`); the random programs replace a double-precision
      NaN at once and no program is set aside; the other families of `fma` are checked
      for validity; a form names `fma.f32` or `fma.f64` as a feature.
      Not defined yet: `.f32x2`, the half-precision, mixed-precision
      and alternate-format `fma`, a component as destination, `mad.f32`
- [x] The first statement over the reals (2026-11-27): how far rounding moves a value
      (`PTXLean/Reals/Round.lean`), for every format and rounding mode, when the exact
      value is not beyond the largest finite number: half a unit in the last place to
      nearest, one unit otherwise; relative and absolute error, `2^-24` and `2^-150` for
      `.f32` to nearest; the direction of `.rm`, `.rp`, `.rz`. Proved over the rationals
      and restated over the reals (`FVal.toReal?`)
- [x] The statement for the value of `fma` (`Fma.valueOf`), 2026-11-27, in
      `PTXLean/Reals/Fma.lean`, with what `.ftz` and `.sat` do to a number in
      `PTXLean/Reals/Floats.lean`: plain (the rounding theorem on `x * y + z`); with
      `.ftz` (against the exact result of the flushed inputs, absolute term the smallest
      normal number; inputs that are not subnormal are not changed); with `.sat` (a number
      from 0 to 1 for all operands, against the clamped exact result). For rationals and
      reals, and for `fma.rn.f32` and `fma.rn.f64` with the constants.
      Revised on 2026-11-27 after a review: the unit in the last place at zero is that
      of the lowest binade; `.ftz` has an exact statement (`flushes`, the test the
      instruction makes) besides the one for error bounds, with three examples checked
      in the kernel; the overview no longer says that rounding to nearest gives an
      infinity right beyond the largest finite number.
      Not stated: `.sat` together with `.ftz` as one theorem (it follows from the two);
      operands that are infinite or NaN; directed rounding for the instruction (the
      rounding theorem has it)
- [x] The result of `round` is a number of the format (2026-11-27,
      `PTXLean/Reals/Encode.lean`): it has an encoding, and decoding the encoding of a
      value gives the value back. For formats laid out like the IEEE 754 ones
      (`FloatFormat.Ieee`: `.f16`, `.bf16`, `.f32`, `.f64`), because a format without a
      zero cannot hold every result (`.ue8m0`: `2^-129` rounded toward zero is a zero).
      For `fma`: its value is a NaN or has an encoding, for all operands and forms, and is
      read back from a register as it was written; `writeFloat` does not stop on it
- [ ] No number of the format lies between the result of `round` and the exact value;
      rounding is monotone and leaves a number of the format unchanged
- [x] `Logic`, the start (2026-11-27, `PTXLean/Core/Logic`): how a law about an
      instruction is stated and proved. Operands (`Interp.Reads`, `Writes`, `setDest`,
      with the rules that carry a proof through a program) and the lift from a law about
      the program to a law about a step (`Step.At`, `Step.behaves_iff`,
      `Step.behaves_next`, the guard). First laws: `Mov.behaves_exec`, `Add.behaves_exec`,
      applied to a linked program in `Tests/Instructions/Laws.lean`.
      Revised on 2026-11-27 after a review: what is known of the operands before a step
      is carried to where its program runs (`Interp.Reads.enter`, `Writes.enter`), and
      the test states its hypotheses there; a component of a special register such as
      `%tid.x` has its read law (`reads_sreg_comp`)
- [x] The bit-exact laws of `fma` (2026-11-27, `PTXLean/Instructions/Fma.lean`): the
      destination gets the encoding of `Fma.value` (`behaves_exec`), or for a NaN the
      answer of the oracle if that is a NaN (`behaves_exec_nan`); an answer that is not a
      NaN is no behaviour (`not_behaves_exec_nan`). With the rule for a question to the
      oracle in the core (`Logic/Oracle.lean`) and the laws of `writeFloat`
      (`Instructions/Floats.lean`). Applied to a linked program, a number and a NaN, in
      `Tests/Instructions/Laws.lean`. Not there: a step-level statement that a step has
      no behaviour when its program has none
- [x] The real-number law of `fma` (2026-11-27, `PTXLean/Reals/Fma.lean`): for sources
      that read as numbers (`ReadsNum`), the program has one behaviour and the destination
      holds a number within the bound (`behaves_exec_real`, `_ftz`, `_sat`); for one step
      of the machine, `step_real`, `f32_rn_step`, `f64_rn_step`, with the outcome as the
      state `Step.goNext id (Interp.setDest ...)`.
      Not there: the step-level laws with `.ftz`, `.sat` or a guard; an application to a
      linked program (the tests do not use Mathlib; a test library for the reals is
      needed); that a later instruction reads the destination as the number it holds
- [x] Laws for `setp`, `bra` and `ret` (2026-11-27), with the lifts for a jump, a skipped
      statement and a `ret` in a kernel (`Step.behaves_goTo`, `behaves_skipped`,
      `behaves_halted`; `Step.GuardHolds`, `GuardFails`). Applied along a linked loop in
      `Tests/Instructions/Laws.lean`: `setp`, the branch taken, the branch skipped,
      `bra.uni`, `ret`. The step law of `fma` now takes any guard that holds
- [x] Laws for `ld` and `st` (2026-11-27): `Logic/Memory.lean` (`Interp.Loads`, `Stores`,
      `storeAt`), `Addr.EvalsTo` for the address operand, `Ld.behaves_exec`,
      `St.behaves_exec`, the step lift for a store, and the transport of memory facts
      across the start of a step. Applied to a linked kernel with a local variable in
      `Tests/Instructions/Laws.lean`. Not there: the laws that say when an access is
      undefined; that a later load reads what an earlier step stored (a rule for
      sequences).
      Revised on 2026-11-27 after a review: `storeAt` makes the handler's checks and
      changes nothing when the store stops (`run_store_eq`, with a test of a store that
      leaves the variable it names); the transport of memory facts across the start of
      a step is stated for the thread that makes the access only
- [x] Indirect calls (2026-11-27): through a 64-bit register, with a `.calltargets`
      label, a call table or a `.callprototype` label; `mov` with a function name gives
      its address. The program of `call` finds the function (`Call.target`); the kernel's
      call step is unchanged. Core: a call that does not match the function it reaches is
      undefined behaviour; a program can ask for the declared call tables (`Ctx.tables`,
      `LVar.callTable?`). Module rules: every function of a list or table matches the
      call, a prototype matches its operands (`Calls.callOk`). 30 new probes against
      `ptxas`, stepped examples for the three kinds and the three undefined cases, and a
      GPU probe (`scripts/probes/indirect-call.ptx`).
      Revised on 2026-11-27 after a review: a function matches a prototype as a
      signature, which the kernel compares when it makes the call (`Call.proto`,
      `Call.fits`), and no longer only through the operands, which a constant fits for
      several types; the functions of a `.calltargets` directive and of a call table
      have one signature (`Calls.oneSignature`, `LFunction.callTargets`); a call table is
      an array of one dimension; an indirect `call.uni` is not defined; an indirect call
      names the feature `indirect call`. 9 more probes.
      Not defined: an address register of 32 bits; an indirect `call.uni`; `mov` of a
      function name with a type that is not 64 bits wide; `mov` of the address of a
      variable. The random programs of `instrfuzz` have no indirect calls yet
- [ ] The availability of directives is not checked: `.calltargets` and `.callprototype`
      (PTX 2.1, `sm_20`), and of the tuning directives, among them `.noreturn` (6.4,
      `sm_30`) and `.abi_preserve` (9.0, `sm_80`). An indirect call is gated through its
      own feature, so what is missed for the first two is a directive no call uses
- [x] Laws for `call` and for the return from a call (2026-11-27): `Call.behaves_exec`
      and `behaves_exec_indirect` for the program; `Logic/Call.lean` for the steps
      (`Step.behaves_call`, `behaves_ret`), when the kernel makes a call or a return
      (`call_eq`, `call_ok`, `ret_eq`, `ret_ok`), where the thread is afterwards
      (`call_frames`, `at_callee`, `ret_frames`, `at_return`, `SameCall`), and the thread
      written out for registers (`setParams_cons_reg`, `ret_reg`, `ret_none`). The
      kernel's call was not changed; three of its parts got names (`argValues`,
      `setParams`, `setDests`). Applied to a linked kernel that calls a function
      (`Tests/Instructions/Laws.lean`).
      Revised on 2026-11-28 after a review: after a call a register parameter holds the
      value passed for it, if no later parameter is a register with the same number
      (`Step.call_readReg`, `call_readReg_reg`, from `readReg_setParams`); `SameCall`
      requires that both threads have ended or neither. The indirect law is applied to
      a linked kernel with two register arguments and a variable in the frame of the
      callee, where the call uses up two answers of the oracle.
      Not done: what a `.param` variable of the callee holds after the call, and one of
      the caller after the return, as `ld.param` sees it (compiled code passes values
      this way); the statement from a call to its return (needs `Run`)
- [x] Vector loads (2026-11-28): `ld` with `.v2` or `.v4` for at most 128 bits, into a
      vector register or a list of registers in braces (`Ld.VecForm`, `Ld.execVec`). One
      access to all the bytes (`Sem.loadVec`); the access descriptor says how large an
      element is (`Access.elem`), and the model has no element order. The address is a
      multiple of the size of the whole vector; the same register twice among the
      destinations is undefined behaviour. Law `Ld.behaves_execVec`, with
      `Interp.LoadsVec`, `Interp.setDests` and `Step.behaves_goNext_setDests` in
      `Logic`. The rules around calls take a vector load as a scalar one (`Calls.loadAddr?`).
      39 new probes against `ptxas`, three GPU probes (`vector-load.ptx`,
      `vector-misaligned.ptx`, `vector-load-b128.ptx`), stepped examples with the values
      the device gave, the law applied to a linked kernel, and vector loads in the
      programs of `instrfuzz`, which found two things: `ptxas` refuses a list in which a
      `.u32` and an `.f32` register stand next to each other (the registers of a list
      now have types that are compatible two by two), and the device does not put the
      elements into a list of `.b128` registers as the spec says (deviation D7).
      Revised on 2026-11-28 after a review: the explanation no longer says that a vector
      load is the scalar loads of its elements in every case (a vector over two regions
      faults as a whole; test in `Tests/Instructions/Laws.lean`); a written `.weak` and
      an access without a state space name features (`weakFeature`, `genericFeature`),
      for scalar and vector loads and for stores; the destination of a load of 256 bits
      is checked before the form is said to be valid and not defined. 8 more probes.
      Open: the theorem that a vector load which ends gives what the scalar loads of its
      elements give (needs that the regions of a memory do not overlap). Decided the
      same day: a vector access stays one access in one region, for loads and stores.
      Not defined: the loads of 256 bits (`.v8` with a 32-bit type, `.v4` with a 64-bit
      type; PTX 8.8, `sm_100`), with the bit bucket in their lists; a component of a
      vector register in a list; a 128-bit register in a list (D7)
- [x] Vector stores (2026-11-28): `st` with `.v2` or `.v4` for at most 128 bits, from a
      vector register or a list in braces of registers, components and constants
      (`St.VecForm`, `St.execVec`), as the vector loads: one access to all the bytes
      (`Sem.storeVec`, `Sem.pack`), at a multiple of the size of the whole vector. Law
      `St.behaves_execVec`, with `Interp.ReadsAll`, `Interp.StoresVec` and
      `Interp.storeVecAt` in `Logic`; the laws of stores are now proved once for a store
      of bytes (`storeBytesAt`) and the scalar and the vector ones follow. The rules
      around calls take a vector store as a scalar one. 46 new probes against `ptxas`,
      three GPU probes (`vector-store.ptx`, `vector-store-misaligned.ptx`,
      `vector-store-narrow.ptx`), stepped examples with the values the device gave, the
      law applied to a linked kernel, and vector stores in the programs of `instrfuzz`,
      which found three things: `ptxas` refuses a list with a component and a constant,
      and one with an integer next to a floating-point number (both invalid now); and
      the device converts the value of a wider register of a bit type in a vector store
      of an integer or floating-point type, where the spec cuts it (deviation D8).
      Not defined: the stores of 256 bits; a special register in a list; a vector of an
      integer or floating-point type from a wider register of a bit type (D8)
- [x] `add.sat.u32` (2026-11-29): the unsigned sum limited to `2^32 - 1` (`Add.satAddU`),
      with the feature `add.sat.u32` (PTX 9.2; `sm_107f` and `sm_120f` and higher in
      their families). With a component of a vector register as destination the device
      does not limit the sum, as for `.s32` (D2), so that form is not defined. Probes
      for a target of their own (`TARGET=` in `instructions.sh`), a GPU probe with
      `.target sm_120a` (`add-sat-u32.ptx`).
- [x] Floating-point `add` with a rounding modifier (2026-11-29):
      `add.rnd{.ftz}{.sat}.f32` and `add.rnd.f64`, in a file of its own
      (`Instructions/AddFloat.lean`); the instruction set sends an `add` with a
      floating-point type there. The exact sum rounded once, `.ftz` and `.sat` as for
      `fma`, a NaN from the oracle; laws `AddFloat.behaves_exec`, `behaves_exec_nan`,
      `not_behaves_exec_nan`. `add.rm.f32` and `add.rp.f32` name a feature (`sm_20`).
      27 new probes against `ptxas`; 35,000 results with `.ftz` and `.sat` from the
      device (`scripts/probes/add-vectors.py`, `Tests/Instructions/AddGpu.lean`);
      floating-point `add` in the programs of `instrfuzz`.
      Not defined: `add` without a rounding modifier (step 5, with fusion); `.f32x2`
      (step 6). Open: the theorems over the reals for `add`, as `Reals/Fma.lean` has them
      for `fma`; the law applied to a linked program.
- [x] Mixed-precision `add` with a rounding modifier (2026-11-29):
      `add.rnd{.sat}.f32.f16` and `add.rnd{.sat}.f32.bf16` (9.7.5.1), in a file of its
      own (`Instructions/AddMixed.lean`); the instruction set sends an `add` with more
      than one type there. The conversion of the 16-bit operand changes no value, so the
      value is that of the single-precision `add` (`AddFloat.valueOf`); `.sat` as there,
      no `.ftz`, a NaN from the oracle; laws `AddMixed.behaves_exec`, `behaves_exec_nan`,
      `not_behaves_exec_nan`. The features `add.f32.f16` and `add.f32.bf16` (PTX 8.6,
      `sm_100`). 56 new probes against `ptxas`; 69,520 results from the device
      (`scripts/probes/add-mixed-vectors.py`, `Tests/Instructions/AddMixedGpu.lean`);
      mixed-precision `add` in the programs of `instrfuzz`.
      Not defined: the form without a rounding modifier (step 5, with fusion); the forms
      on packed types (PTX 9.4, which the `ptxas` of CUDA 13.2 does not know; decoded
      from the spec alone); a component of a vector register as destination.
      Open: the theorems over the reals; the law applied to a linked program.
- [x] A component of a vector register is an operand of the forms of `add` and `fma`
      that are not defined yet (2026-11-29, after review): `add.rn.f32x2`, and the
      packed, half-precision and mixed-precision `fma`. The decoders called them
      invalid; `ptxas` accepts them. 18 probes
- [x] The forms of `add` and `fma` that are not defined are checked for validity like
      the defined ones (2026-11-29, after review): `add` and `fma` on the alternate
      formats (9.7.6.1, 9.7.6.4) decode as not defined (`add` was called invalid, `fma`
      was required to have a rounding modifier), with `.satfinite` as a modifier of
      `add`; the operands of packed mixed-precision `fma`, of half-precision `add`, of
      `add` on the packed integer types and of `add.cc` have to fit their types. 85
      probes; those on forms from PTX 9.4 follow the spec alone, because the `ptxas` of
      CUDA 13.2 does not know them
- [ ] The rest of `add` comes with steps 5, 6 and 8 of the pilot
- [x] Audit of the forms that are not defined (2026-11-29): a decoder tests everything
      that makes an instruction invalid before it says the instruction is not defined.
      Compared with `ptxas` on 438 candidates, 405 of them kept as probes with examples.
      Fixed: `mov`'s vector forms (`mov.vN.type`, packing and unpacking) are checked for
      sizes, types and operands, an address takes an integer or bit type, an array
      element is an address, a label is not an operand; in `ld` and `st` an address that
      is not defined (a constant, an array element, a narrow register) no longer hides an
      invalid data operand, a constant address goes with `.local` only, a register of
      more than 64 bits is not an address, the cache hints are checked (global memory
      only, one priority for each level, an L2 priority with 256 bits only, not with a
      cache operator, `.volatile` and `.mmio` restrictions, `.nc` restrictions), and a
      cache policy goes with `.L2::cache_hint` and is a 64-bit register or an integer;
      `ld.param::entry` through a register is PTX and not defined (it was invalid).
      `setp`, `bra` and `ret` needed no change
- [ ] A call that is not defined (`call.uni` under a guard, or through a register) is
      not held against the signature of its function: the decoder stops linking before
      the rules around calls run, so a call with the wrong arguments is called valid PTX
      (probes `call-guarded-uni-return-type`, `-arguments`, marked COARSE). To close it,
      a not-defined call would have to be decoded and refused later
- [ ] What a decoder does not see, and `ptxas` rejects (marked COARSE): the address of a
      `.param` variable that is not a parameter (`mov`), an index on a variable that is
      not an array, `.param::func` in a kernel
- [ ] `ld`: `.proxy::readonly` (PTX 9.4) and `.unified` on the address (PTX 8.0) are PTX
      and decode as invalid; the syntax has no place for `.unified`
- [ ] `ptxas` of CUDA 13.2 crashes on `st.param.u32 [%d], %d`, `ld.param.ca.u32 %r, [pa]`,
      `ld.param.u32 %r, ua[1]` and `ld.param::func.u32 %r, [pa]` in a kernel; the decoder
      says not defined for all four, unchecked
- [ ] `Logic`: laws that say when a step is undefined. What is still known after a step
      is there for steps on registers (`Logic/After.lean`) and for loads from and stores
      to global memory and loads of kernel parameters (`Logic/Launch.lean`, 2026-11-30).
      Missing: what a load gives after a store, as a law of steps; the other state
      spaces and generic addresses; calls
- [x] The feature table of the instruction library (2026-12-02, pilot 10;
      `Instructions/Features.lean`, `Instructions.table`, `Instructions.checkModule`):
      every feature the instruction files name, with its clauses from the spec; the
      types (`.b128` from PTX 8.3, `.f64` from `sm_13`); the special registers; `mask()`
- [ ] A stronger condition on the oracle's NaN where a statement needs one: `isNaNBits`
      admits signalling NaNs, and the result of an IEEE operation is quiet. The spec says
      "unspecified NaN" for single precision, so the weaker condition is the one it gives
- [ ] The rule that `.f64` is there on `sm_10` to `sm_12` with `map_f64_to_f32` (a
      target option; the feature table has `.f64` from `sm_13`)
- [x] Pilot step 5a, approximate results (2026-11-29): `rcp.approx{.ftz}.f32`, with
      `rcp.rnd{.ftz}.f32` and `rcp.rnd.f64` (`Instructions/Rcp.lean`). An approximate
      instruction has a set of allowed results, of which the oracle chooses one
      (`writeAmong`, `withinUlps`, `withinUlpsFtz` in `Instructions/Floats.lean`); laws
      `Rcp.behaves_exec_rounded`, `behaves_exec_rounded_nan`, `behaves_exec_approx`,
      `not_behaves_exec_approx`. Features: `rcp.f32 with a rounding modifier` and
      `rcp.f64 with .rz, .rm or .rp` (`sm_20`). On an RTX 5090 every result of
      `rcp.approx.f32` and `rcp.approx.ftz.f32` is allowed, for all 2^32 operands
      (`scripts/probes/rcp-exhaustive.c`); 49,392 results agree with the model
      (`scripts/probes/rcp-vectors.py`, `Tests/Instructions/RcpGpu.lean`); 58 probes
      against `ptxas`; `rcp` in the programs of `instrfuzz`, which now replays the
      approximate results of the device as answers of the oracle.
      Not defined: `rcp.approx.ftz.f64`; a component of a vector register as destination.
      Open: theorems over the reals from `Rcp.allowed` (a relative error bound); the
      laws applied to a linked program
- [x] Pilot steps 5b and 5c, `mul` and multiply-add fusion (2026-11-29). Floating-point
      `mul` (`Instructions/Mul.lean`): `mul{.rnd}{.ftz}{.sat}.f32`, `mul{.rnd}.f64`. `add`
      without a rounding modifier is defined (`Instructions/AddFloat.lean`).
      Fusion (`docs/design.md`, 8.6): a register holds the exact product of a `mul`
      without a rounding modifier besides its bits (`Exact` in the register file; effects
      `exactOf`, `keepExact`); the assembler's choice at an `add` is in the launch
      (`Launch.choices`, effect `choice`); `mov` copies the product.
      `Core/Logic/Exact.lean` (`Holds`, `Keeps`, `Chooses`);
      laws `Mul.behaves_exec`, `AddFloat.behaves_exec_fused`, `Mov.behaves_exec_exact`;
      `fusedSum_cases` (the sum is one of three); `Instructions.explicitRounding`.
      `scripts/probes/fusion.py`: 66 programs on the device, each assembled six ways.
      `instrfuzz` logs the result of every `add` without a rounding modifier on the
      device and requires one choice per instruction that explains all of them; for a
      module assembled with `-O0` that choice is 0.
- [x] The optimizer of the assembler (2026-11-29). `instrfuzz` with the programs for
      fusion found five cases in which `ptxas` with its optimizer on gives another value
      than the device computes at run time (`docs/deviations.md`, D9 to D13, each with a
      probe in `run.sh`): `mul.ftz` of known operands, an `add` merged into an `add.sat`,
      a saturating sum replaced by a constant, two multiplications by constants combined,
      and `add.rn` of two known operands at a tie. Decided: the model is of a module
      assembled with `ptxas -O0` (`docs/design.md`, 9.1). The cases are defined as the
      spec has them; the declines that were tried first, and the withdrawal of `add.sat`,
      are undone. `instrfuzz` assembles with `-O0` by default
      (`INSTRFUZZ_PTXAS=driver` for the optimizer)
- [ ] After the decision for `-O0`: the GPU probes of `run.sh` and the generated tables
      of device results were made with the optimizer on. The probes give the same bytes
      with `-O0`, except those of D9 to D13 and the NaN of a folded `fma`; the tables
      (`FloatVectors`, `FmaVectors`, `AddVectors`, `AddMixedVectors`, `RcpVectors`) were
      not made again. To do: run both ways and record both
- [ ] How a user gets a binary the model is about: `ptxas -O0` on the PTX text, loaded as
      a cubin. Whether `nvcc` can be made to assemble that way, and what it costs in
      speed, is not looked at
- [x] The exact values a register component holds are one for each element of a packed
      type (`Exact.values`), and their mark names the type (`Instructions.fusionTag`,
      `fusionTag_inj`), not its width (2026-12-01; found by pilot 6 before any packed
      instruction was written, the mark after a review). On the device a packed `mul` and
      `add` are fused in both elements or in none (`scripts/probes/fusion-packed.py`).
      Examples of the definitions in `Tests/Instructions/Mul.lean`; kernels come with the
      half-precision `add` and `mul`
- [ ] Fusion, open: `sub` and `neg` (the assembler fuses through both); half-precision
      and mixed-precision `mul` and `add`; a theorem over the reals from `fusedSum_cases`
      (the error of a fused or unfused sum); the invariant that an exact value a register
      holds rounds to its bits, for every step; that a module with
      `explicitRounding` does not depend on `Launch.choices`, as a theorem about runs;
      which NaN a double-precision `mul` without a rounding modifier gives on the device
      (the fuzzer has it in single precision only)
- [x] Pilot 6, a packed type: half-precision `add` (`Instructions/AddHalf.lean`,
      2026-12-01), `.f16`, `.f16x2`, `.bf16` and `.bf16x2`, with `.rn` or without, `.ftz`
      and `.sat`. The elements are computed one by one with the value function of the
      single-precision `add` and written as one value (`writeFloats`); a NaN in an element
      is one question to the oracle for the whole value. Checked: 51 assembler probes with
      an example each; 42,000 element results of an RTX 5090 (`AddHalfGpu.lean`); the
      instruction fuzzer generates the four types. The `.bf16` forms name the features
      `add.bf16` and `add.bf16x2` (PTX 7.8, `sm_90`), the `.f16` forms the feature of
      half-precision arithmetic (`sm_53`; after a review, as was the test in
      `writeFloats` that there is a value for each element)
- [ ] A `mov` that packs or unpacks (`mov.b32 p, {h0, h1}`, `mov.b32 {h0, h1}, p`) is not
      defined. When it is, the exact values of the elements have to go through it as
      `docs/design.md`, 8.6 says: `ptxas` still fuses a packed product that was unpacked
      and packed again in the same order (`scripts/probes/fusion-packed.py`)
- [x] Pilot 6, half-precision `mul` (`Instructions/MulHalf.lean`, 2026-12-01), the four
      types as for `add`; without `.rn` and `.sat` it leaves the exact product of each
      element. Checked: 47 assembler probes with an example each; 42,000 element results
      of an RTX 5090 (`MulHalfGpu.lean`); 22 kernels with a `mul` and an `add` under each
      choice of the assembler, with the results of the device at `-O0` and `-O3`
      (`Tests/Instructions/MulHalf.lean`, `scripts/probes/fusion-packed.py`); the
      instruction fuzzer generates `mul`, pairs of `mul` and `add`, and logs an `add`
      without `.rn` as it does in single precision
- [x] `add.sat.s32` of two constants is not defined (`docs/deviations.md`, D14,
      2026-12-01): with `ptxas -O0` the device does not give the limited sum where the
      first constant is `-2^31`. Found by `instrfuzz` while this pilot was checked; the
      first difference with the toolchain the model is of
- [x] The assembler's choice at an `add` without a rounding modifier is made each time
      the instruction runs (2026-12-01): `Launch.choices` lists the choices the assembler
      may make at an instruction, and the oracle says which where there are several
      (`Sem.choice`, `Interp.Allows`). `ptxas` with its optimizer on fuses one instruction
      in some executions and not in others, where it unrolls a loop
      (`scripts/probes/fusion-packed.py`, `f16-loop`); the loop is a test with the
      device's result (`Tests/Instructions/MulHalf.lean`). Nothing changes for a module
      assembled with `-O0`
- [ ] Pilot 6, what is left: a component of a vector register as destination (not
      compared with the device); the laws as steps (`Instructions/Steps.lean`); a bound
      over the reals for an element
- [x] Pilot 7, a collective instruction: `shfl.sync` (`Instructions/Shfl.lean`,
      2026-12-01), and with it the step of a group in the core (`Step.step`, `Step.step`,
      `Step/Group.lean`): a collective form is an offer and an accept for each thread
      (`Semantics.collective`); the threads the mask names meet by mode and mask and are
      advanced in one step; a guard that fails skips the instruction for that thread
      alone; a thread that waits cannot be scheduled (`Step.ready`) and takes no step
      (`Step.Takes`); `Run` says which threads a step advances (`Step.movers`,
      `Run.Unmoved`). After a second review: whether threads meet is decided from their
      terms before any data is read, and terms and offers cannot ask the oracle. Checked: 35 assembler probes
      with an example each; the source lane of every lane for eight settings, and kernels
      on a warp and on two threads, with the results of an RTX 5090
      (`scripts/probes/shfl.py`, 10 kernels; `Tests/Instructions/Shfl.lean`)
- [x] Laws for a step of a group (2026-12-01; `Core/Logic/Group.lean`,
      `Instructions/Steps.lean`): a meeting from facts about its members
      (`Step.meeting_eq`), the members' parts as steps of threads (`Step.Accepts`), the
      exact outcome (`Step.takes_group`), that the step is the same whichever member
      names it (`Step.takes_iff_of_mem`), and for `shfl.sync` with every source lane
      there (`Shfl.step_group`). Applied to an exchange in place on 32 lanes with any
      values (`Tests/Instructions/ShflLaw.lean`). Before them, after a review: all
      threads have arrived before any offer is read
- [x] The law of `shfl.sync` for source lanes that bring nothing (2026-12-01;
      `Shfl.step_group_asked` in `Instructions/Steps.lean`, with
      `Step.InCall.step_setDest_with` in `Core/Logic/Group.lean`): one answer of the
      oracle for each member that asks, in the order of the lanes; exactly one outcome.
      `Shfl.step_group` is now a case of it. Applied to two lanes that both ask, with any
      answers (`Ask.both_ask` in `Tests/Instructions/ShflLaw.lean`). After a review: a
      source may be a component of a vector register (`Step.Operand.comp`, applied in
      `Comp.exchange_comp`), and the descriptions of `Step.Kept` and `Step.KeptAll` say
      what they list and no more (the flag that a CTA has started is not kept)
- [x] Pilot 7, integer `mma.sync` (`Instructions/Mma.lean`, 2026-12-01):
      `mma.sync.aligned.m16n8k16.row.col{.satfinite}.s32.atype.btype.s32` with `.u8` and
      `.s8` elements; the sum is exact and then wrapped or limited. With it the meeting of
      an aligned warp in the core (`Step.alignedAt`, `Collective.aligned`; after two
      reviews): the 32 lanes at one place, each with a guard that holds; a thread whose
      guard fails goes on alone; undefined where guards differ at the place, where
      threads execute different aligned instructions, and where one has exited; a warp
      of fewer threads not defined. The laws about meetings hold for
      it too, with that the step is the same whoever names it. 105 probes of the forms
      against `ptxas`; on an RTX 5090 the layout by matrices with one element, the four
      pairs of types, wrapping, `.satfinite` on a sum whose parts overflow and cancel, an
      accumulator that is its own destination, and who has to take part
      (`scripts/probes/mma.py`, 15 checks); four kernels computed by the model and by
      the device, 128 elements each, and two instructions of the same text that do not
      meet (`Tests/Instructions/Mma.lean`)
- [x] Laws for a step of an aligned warp, and the exact statement for integer `mma.sync`
      (2026-12-01): the meeting from facts about the threads of the warp
      (`Step.meeting?_aligned_eq`), a step that sets several registers
      (`Step.InCall.step_setDests`), `Mma.step_group` with exactly one outcome and the
      four elements of D of every lane, and `Mma.element_of_holds` for what an element is
      in terms of the matrices. Applied to `D = A B + C` in place on 32 lanes with any
      integer matrices (`matmul_in_place` in `Tests/Instructions/MmaLaw.lean`)
- [x] After a review of the laws (2026-12-01): a destination of `mma.sync` twice is
      undefined behaviour, the law asks for different destinations and what each holds is
      `Mma.readReg_result`; `Step.Kept` and `Step.KeptAll` say that a thread that still
      runs keeps its local memory and its carry flag (`Step.Own`); the aligned rule was
      revised (a warp whose guards all failed could block a kernel the device runs; two
      `mma.sync` with different qualifiers waited where the spec says undefined)
- [x] What is taken of the device, in the launch record (2026-12-01; decided for the
      floating-point `mma.sync`): `Launch.accuracy` lists bounds by name, `Sem.accuracy`
      reads them, with `Interp.run_accuracy`, `Interp.behaves_accuracy_bind` and
      `Step.enters_accuracy`; examples in `Tests/Core/Interp.lean`. No instruction reads
      it yet
- [x] `mma.sync` with half-precision elements (`Instructions/MmaFloat.lean`, 2026-12-01):
      `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32`. Each element of D is 32 bits
      the oracle chooses, held to the bound the launch lists (`MmaFloat.allowed`): at
      most `β` times the sum of the magnitudes of the terms from the exact sum, where
      the inputs are numbers that are not subnormal and the sum cannot leave the format;
      anything otherwise, and with nothing listed. 59 probes of the forms against
      `ptxas`; on an RTX 5090 the layout of the fragments by matrices with one element
      (24 places), and the bound `2^-21` on matrices of five kinds (largest error seen
      `2^-22.3`); for a kernel the model computes too, the 128 results of the device are
      allowed with `2^-21` listed (`scripts/probes/mma.py`, 18 checks;
      `Tests/Instructions/MmaFloat.lean`)
- [x] Laws for `mma.sync` with half-precision elements (2026-12-01): the step of the
      warp (`MmaFloat.step_group`, with `behaves_results_bind` and
      `Step.InCall.step_setDests_with`), the bound in exact rationals
      (`MmaFloat.allowed_bound`) and over the reals (`MmaFloat.allowed_bound_real` in
      `PTXLean/Reals/Mma.lean`); applied to a symbolic step of a warp
      (`Tests/Instructions/MmaFloatLaw.lean`)
- [x] After a review (2026-12-02):
      - the condition of an aligned instruction is compared by visits. A thread records
        the aligned instructions it passes without executing (`Thread.passed`,
        `Step.pass`), a place includes how often it passed the instruction there
        (`Step.position?`), and a thread that has passed it more often than one that
        executes it is undefined (`Step.ahead`). Before, a loop whose guard fails for
        every lane in one round and holds for every lane in the next was undefined under
        the schedule that lets one lane run ahead (`rounds` in
        `Tests/Instructions/Mma.lean` and `scripts/probes/mma.py`). The law of a thread
        that passes (`Step.InCall.takes_pass`); `Step.Own` keeps the record across other
        steps; the laws of a step of the warp ask for threads on the same visit;
      - the bound of `mma.sync` with half-precision elements for every step that is taken
        (`MmaFloat.step_group_inv`, `float_step_within`; in the core
        `Interp.behaves_choose_bind_inv`): nothing is assumed about the oracle's answers;
      - reading a carry flag that has no value is said to be a restriction of the model,
        not something the spec calls undefined (`Instructions/Addc.lean`, design 7.1);
      - `atom`: the device probe also runs 16 CTAs of 64 threads, with the default scope,
        `.acq_rel.gpu` and `.relaxed.sys` (`scripts/probes/atom.py`, 9 kernels), and
        `counter` says that it begins from a prepared state and not from a launch
- [x] The counter from a launch (`Kernels/Counter`, 2026-12-02): a kernel that loads the
      address of a word from its parameter, reads `%tid.x`, adds one and adds the result
      to the word with `atom.global.add.u32`. `Counter.counts`: for every launch of it,
      of any grid and block, with the address of a word that can be read and written, no
      behaviour fails under any schedule, the word holds the start value plus the sum of
      `%tid.x + 1` over the threads whenever all have exited, and some schedule ends.
      The invariant says of each thread that has not added at which of four stages it is
      and what its registers hold by then; the start is from `Machine.init`. Run in the
      model for launches of 1, 6 and 64 threads (`Tests/Kernels/Counter.lean`), where the
      theorem is applied to one. In the core for it: `Mem.store_any`
- [x] `sub.cc` and `subc` (`Instructions/Subc.lean`, 2026-12-02), and a carry flag that
      remembers its kind (`FlagKind`, in `Thread.carry` and in the effects `carry` and
      `setCarry`): the device keeps the flag of a subtraction the other way round (D15),
      so a `subc` that reads the flag of an addition and an `addc` that reads the flag of
      a subtraction are not defined (`unsupported`); within a kind the formulas of the
      spec hold on the device. 51 probes of the forms against `ptxas`; ten more kernels
      on an RTX 5090 (`scripts/probes/carry.py`, 24 in all), computed by the model too
      (`Tests/Instructions/Subc.lean`); the laws of a step (`Subc.step`, `Subc.step_cc`),
      applied to a difference of 64 bits in two halves (`sub64` in
      `Tests/Instructions/SubcLaw.lean`)
- [x] Pilot 9, step 1, first part (2026-12-02): barriers of a CTA and `bar.sync`
      (`Instructions/Bar.lean`). The state of a barrier is the arrivals its threads keep
      (`Thread.arrivals`, the effect `arrive`); a waiting thread is parked in a later
      phase; `Step.barrierOpen` says when a barrier is complete, and the step named by
      any waiter moves all of them on (`Step.release`). `bar.sync` and `barrier.sync`
      with `.cta` and `.aligned`, with and without a thread count. 48 probes of the forms
      against `ptxas`; eleven kernels on an RTX 5090 (`scripts/probes/bar.py`); kernels of
      their kind in the model under schedules (`Tests/Instructions/Bar.lean`). After a
      review: with a count a barrier completes for the threads of the first warps that
      arrived and for no others (`Step.participants`, `Arrival.stamp`); the aligned rules
      do not depend on the order of arrival, a thread that exited without coming to an
      aligned barrier is undefined behaviour, two warps at different aligned instructions
      have no meaning, and an aligned barrier under a guard is not defined. After a
      second review: with a count only a whole warp counts, and a thread that waits in a
      warp of which one has exited has no meaning (`Step.broken`), so that an exit does
      not change which warps a complete barrier is complete for; and that threads come
      to an aligned instruction alike is not checked by the step but a named obligation
      (`Uniform`, design 9.1; the loop that shows it is `rounds` in the tests)
- [x] Pilot 9, step 1, laws (2026-12-02; `Core/Logic/Barrier.lean`,
      `Core/Logic/Shared.lean`): the step of an arrival (`Bar.step_arrive`,
      `Step.InCall.step_park`, `Interp.arrived_ok`), the step that completes a barrier
      (`Step.takes_release`, `Step.release_spec`, `Step.completes?_of_all`), a step of an
      ordinary instruction in a module that is not plain (`Step.takes_of_at`), and `ld`
      and `st` on shared memory (`Ld.step_shared`, `St.step_shared`). Applied to a CTA of
      any number of threads at `bar.sync 0` (`arrive` and `meet` in
      `Tests/Instructions/BarLaw.lean`); and no thread that waits at a barrier without a
      count can be scheduled while a live thread of the CTA has not arrived
      (`Step.not_ready_of_fresh`, applied as `wait`)
- [x] Integer `cvt` (2026-12-02; `Instructions/Cvt.lean`): `cvt{.sat}.d.a` between the
      eight integer types, registers wider than the types (9.4.1), a special register or a
      constant as source; `Cvt.step`. 192 probes of the forms against `ptxas`, the 128
      pairs of types with and without `.sat` all as `ptxas` has them; in the random
      programs of `instrfuzz` (600 programs agree with an RTX 5090). Two forms differ on
      the device and are not defined: `cvt.sat` into a component of a vector register
      (D2) and `cvt` into a 128-bit register (D3); `scripts/probes/cvt.py` (45 kernels).
      Conversions from or to a floating-point type are left
- [x] Pilot 9, step 1, a kernel with a barrier proved under every schedule (2026-12-02;
      `Kernels/Exchange`, `Exchange.exchanges`): a row of `n` threads, each writes a word,
      waits at `bar.sync 0`, reads the word of the next thread and writes it to a second
      word. No behaviour fails; when all have exited every record holds what its thread
      gave and what it got; and every behaviour can be continued to the end (progress,
      not only that some schedule ends). The proof is an invariant in two phases, with
      `Step.not_ready_of_fresh` for the threads that wait and `Step.takes_release` for
      the step that completes the barrier. Run in the model under schedules
      (`Tests/Kernels/Exchange.lean`) and, printed from the module, on an RTX 5090 with
      3 to 1024 threads (`bar.py`, `neighbours`). New in the core for it:
      `Step.takes_unique`, `Step.arrivals_init`, `Mem.store_after`
- [x] Pilot 9, step 1, a barrier with a count stays complete for the same threads
      (2026-12-02, asked for in a review; `Step.counted_stable`, `Interp.arrived_stamp`
      in `Core/Logic/Barrier.lean`). For it the warps that have arrived are listed from
      the warps of the CTA (`Step.warps`, `Step.warpStamp`, `Step.counted`), not from the
      arrivals; what the definitions give is unchanged (the tests are as they were)
- [x] Pilot 9, step 2: the trace (2026-12-02; `Core/Trace/Basic.lean`,
      `Core/Trace/Lemmas.lean`). Events read off a run beside it (`Trace.ofRun`): where a
      thread is at each step, memory operations, barrier completions, groups, the
      initiation and observed completion of a copy, exits. Three checks on a trace, each
      with its proposition: `Synchronized` (the premise of A1), `RaceFree` (8.7.1) and
      `Uniform` (aligned instructions are reached alike, by every thread of the CTA).
      `Trace.ofRun_append`, `ofStep_parked`, `raceFree_of_synchronized`. Checked on the
      exchange kernel, the counter, barrier kernels and copies
- [x] Pilot 9, step 3: `cp.async`, `cp.async.commit_group`, `cp.async.wait_group`,
      `cp.async.wait_all` (2026-12-02; `Instructions/CpAsync.lean`). The copy is
      performed when it is initiated; the thread keeps the numbers and groups of its
      copies (`Thread.copies`; the effects `initiate`, `commit`, `await`); in the trace
      a copy is an agent of its own, so that a load of the destination or a store to
      the source before a wait saw the copy complete makes the trace not synchronized.
      43 probes of the forms against `ptxas`; twenty kernels on an RTX 5090
      (`scripts/probes/cp.py`), the same in the model. Not as planned first (completion
      as an entry of the schedule): design 8.5 says why
- [x] Pilot 9, a review by Astra through the command line (2026-12-02), on the exchange
      kernel, the stability theorem, the trace and the plan for `cp.async`. Taken:
      `Uniform` asks of every thread of the CTA; the step that completes a barrier and
      fails has no event; the scope of the check behind A1 is stated (no aliasing, the
      generic proxy, bytes); the comment of `Cvt.convert_unsigned`; eager copies with a
      trace check, with the regression that a barrier does not carry the order of a
      copy the thread has not waited for. Not taken yet: the next entry
- [x] Pilot 10: gating (2026-12-02).
      - `szext` (`Instructions/Szext.lean`), the instruction that is younger than the
        oldest version in scope (PTX 7.6): 35 probes of the forms against `ptxas`, in
        the random programs of `instrfuzz` (400 programs agree with an RTX 5090).
      - `vote.sync` (`Instructions/Vote.lean`) as a collective instruction, as
        `shfl.sync` is: 45 probes of the forms, fourteen kernels on an RTX 5090
        (`scripts/probes/vote.py`), the same in the model. The key the threads meet on
        begins with a number for the instruction (0 `shfl.sync`, 1 `vote.sync`).
      - `vote` without `.sync` and `shfl` without `.sync`, the forms that were removed
        ("not supported on `sm_70` or higher starting PTX ISA version 6.4"): decoded,
        each with a feature the table gates by two clauses, and no program. For them
        the target rule `TargetRule.between`.
      - The feature table (above), and the check of a module with it compared with
        `ptxas` on 29 instructions under 18 versions and 9 targets
        (`scripts/probes/gating.py`, and `gating.py --model` for the model's side of
        every case): 4698 cases, all in agreement but four, where `ptxas` takes
        `cp.async` with `.shared::cta` before PTX 7.8 and the model follows the spec.
        A part of the grid, and the boundaries below `sm_75`, are computed by the
        kernel of Lean in `Tests/Instructions/Gating.lean`.
      - Astra's review (asked through `codex`), taken: the removed clause let the form
        in on `sm_10` and `sm_11` (`between` in place of a first rule `below`); `shfl`
        without `.sync` hid from the check as `unsupported` (now decoded and gated);
        `.b128` asks for `sm_70`; the rounded `rcp` rows from PTX 2.0; the claim that no
        machine comes to a removed form was wrong (below), and the header of
        `Vote.lean` says so, with both ways as tests; the comparison of the whole grid
        can be repeated (`--model`).
      - Astra's second review, taken: **the floor of a launch** is now about the whole
        module (`LModule.inScope` in `Launch.admissible`: PTX 7.0 or later, every
        function and instruction for `sm_70` or higher). Before, a kernel for `sm_80`
        whose body goes on with `.target sm_60` was launched and could execute
        `shfl.sync` or `vote.sync` by the rule of `sm_70`; a module of PTX 6.3 too.
        `shfl` without `.sync` takes the mode and the type in either order and a
        component of a vector register as destination, as `ptxas` does with PTX 6.3
        (`vote` without `.sync` the component too); headers corrected (`shfl.sync` is
        gated from `sm_30`, as the spec has it).
      - Astra's third review, taken: the kernels that are proved about were linked
        with `link`, which asks nothing of versions and targets (a module with `szext`
        under PTX 7.0 links, and a machine starts on it). Each kernel now has `valid`
        and `checked`: `Instructions.checkModule module = .ok linked`, so the module of
        its theorems is the checked module (`Kernels/{Dot,Counter,Exchange}/Basic.lean`;
        `link_of_check` in the core and `link_of_checkModule` for the library say that
        the check does not change what is linked).
- [ ] Pilot 10, what is left:
      - target options (`map_f64_to_f32`) are not built;
      - versions before 6.3 and targets below `sm_75` rest on the text of the spec
        alone, and the table is meant to be exact for PTX 7.0 and later only; the old
        tables of the tests are as they were (each test has the clauses it tries)
- [ ] Pilot 9, what is left before the lock:
      - that a barrier with a count stays complete across the steps of a launch, from
        `Step.counted_stable`: its two conditions for every step that does not complete
        the barrier (needs that a thread with a waiting arrival is parked), and the
        same along a run;
      - `Trace.Synchronized` and `Trace.Uniform` proved of every schedule of the
        exchange kernel, as the first such proof;
      - that an eager copy is what a synchronized execution observes, against a
        semantics in which a copy completes at a time of its own (now part of
        assumption A1);
      - `Uniform` in the form that accepts threads that branch differently before an
        aligned instruction none of the branches is a condition of;
      - arrivals at a barrier as events of their own, so that `Uniform` can speak of an
        aligned barrier that never completes (now covered only by a proof that the
        launch ends), and for `bar.arrive`;
      - laws for the steps of `cp.async`, and a kernel with a theorem (a per-thread
        destination needs the address of a shared variable in a register: `mov` of a
        name, or `cvta`);
      - a source size and `ignore-src`, cache hints, `cp.async.bulk`, `mbarrier`
- [ ] Pilot 9, step 1, what is left: laws for a barrier with a count and for the
      undefined cases (the theorem that such a barrier stays complete for the same
      threads is there, as a statement about two states; that the steps of a kernel
      satisfy its two conditions is for the laws); a kernel with two rounds and a
      barrier used again; the same kernel on shared memory, which needs `mov` of the
      address of a variable; the shared-memory laws applied; `bar.arrive`,
      `bar.red`, `bar.warp.sync`, `barrier.cluster`; an aligned barrier under a guard
      (needs visits, as `mma.sync`); a live thread that never comes to an aligned barrier;
      a barrier with a count in a warp of which a thread has exited (the device takes
      the rest as the warp; to follow it an exit needs a place in the order of arrivals)
- [ ] The counter, what is left: what each thread gets back (`%old`) as a statement about
      a run; the kernel printed and run on the device by a harness, as `dotcheck` does
      for the dot product (it was run once by hand, 2026-12-02, with the sums for 16
      CTAs of 64 threads and for 1024 threads; the device probe `atom.py` has the same
      instructions written by hand)
- [ ] `mma.sync`, what is left:
      laws for the undefined cases; `.satfinite` in an applied statement; the other shapes and types;
      a warp of fewer than 32 threads; a bound for a device other than the RTX 5090.
      Observed on that device with `.f32.f16.f16.f32`, and not in the model: results are
      truncated and not rounded to nearest; a small term is lost when large ones cancel
      (`2^30 - 2^30 + 1` gives 0); subnormal inputs are exact; a NaN is `0x7fffffff`;
      `(-0) * 1 + (-0)` is `+0`. (The largest `.f32` plus `65504^2` stays the largest
      `.f32`, which rounding to nearest gives too, so it says nothing about overflow.)
- [ ] Pilot 7, what is left besides: the law of `shfl.sync` for a form with a second
      destination; a whole launch of a kernel with `shfl.sync`; a component of a vector
      register as destination; the instruction fuzzer runs one thread and does not
      generate `shfl.sync`
- [x] Pilot 8, the carry flag: `add.cc` and `addc{.cc}` (`Instructions/Addc.lean`,
      2026-12-01), with two effects in the core, `carry` and `setCarry`, and in the logic
      `Step.Carry`, `Step.carried`, `Carry.of_kept` and `InCall.step_setDest_carry`. The
      flag has no value until it is written and after a call; reading it then is
      undefined behaviour (`UBReason.noCarry`). 49 probes of the forms against `ptxas`
      (three stricter by the spec: `.cc` twice, `addc.u16`, `addc.sat`); 14 kernels on an
      RTX 5090 (`scripts/probes/carry.py`), eight of them computed by the model too
      (`Tests/Instructions/Addc.lean`); the laws as steps (`Addc.step`, `Addc.step_cc`),
      applied to a sum of 64 bits in two halves (`add64` in
      `Tests/Instructions/AddcLaw.lean`)
- [x] Pilot 8, atomics: `atom{.sem}{.scope}.global.add` with `.u32`, `.s32` and `.u64`
      and the scopes `.gpu` and `.sys` (`Instructions/Atom.lean`, 2026-12-01): a load and a store in one program, each
      marked as a half of one atomic operation with its `.sem` and `.scope`
      (`Access.atomic`, which the kernel does not look at); atomic because an instruction
      is one step. 93 probes of the forms against `ptxas`; six kernels on an RTX 5090 with
      up to 1024 threads (`scripts/probes/atom.py`), and kernels of their kind computed by
      the model under several schedules (`Tests/Instructions/Atom.lean`); the law as a
      step (`Atom.step_global`); and `counter` (`Tests/Instructions/AtomLaw.lean`):
      threads that each add a number to one word never fail, the word holds the sum when
      all have exited, whatever the schedule, and there is a schedule under which all
      exit. In the core for it: `GlobalApart.store`, `Mem.store_after_store`,
      `Mem.store_regions`, `Machine.done_of_not_running`,
      `InCall.step_store_global_setDest`
- [ ] Pilot 8, what is left: of `atom`, the other operations (`.inc`, `.dec`, `.min`,
      `.max`, `.and`, `.or`, `.xor`, `.exch`, `.cas`), the floating-point and vector
      forms, `.shared` memory and a generic address, the bit bucket or a component as
      destination, `.L2::cache_hint`, the scopes `.cta` and `.cluster` (under which two
      operations of threads outside each other's scope are not atomic to each other, so
      one step is not their meaning; a counter confined to one CTA would satisfy the
      condition with `.cta`, so what is needed is the scope against the threads that
      access the word, not against the launch), and `red`; what `Synchronized` says of
      atomic accesses (with `Trace`, which should take the marked load and store as one
      read-modify-write, and keep atomicity on the word apart from the order of accesses
      to other locations); the instruction fuzzer does not generate `atom`;
      `mad.cc`, `madc` (they need integer `mul`, and are not probed against D15); plain
      `sub`; the instruction fuzzer does not generate
      `add.cc`, `addc`, `sub.cc` and `subc`, because a program must not read a carry that has no value; on
      the device a carry that was never written reads as 0 and a carry survives a call,
      where the model has undefined behaviour
- [ ] Pilot instructions, one per archetype (list and order in `docs/scoping.md`, section
      4; order decided 2026-11-25: memory, control flow, rounded float, float with
      allowed result sets, packed, warp-collective, then carry, atomics, synchronization,
      asynchronous, gating), including one added after 7.0, one deprecated form and
      `mma.sync`
- [x] A record of where the device and the assembler differ from the spec
      (`docs/deviations.md`, 2026-11-25); a new case gets an entry and a probe
- [ ] Forms the toolchain does not handle as the spec says, and the core therefore
      does not define (`docs/deviations.md`, D1 to D4, D6, D14, A10 and A11): a guarded write to a
      component of a vector register, `add.sat.s32` into one, a signed load of less than
      64 bits into a `.b128` register, a load into a component, a constant third source
      of `setp` with bits only above the low 32, a guarded `setp` with the bit bucket
      as first destination, `st.param` from a register wider than the type, and `add.sat.s32` of two constants. To do: whether `set` reads its third source like `setp`; check with a
      newer toolkit; check which other instructions that write a component are affected;
      decide whether to report them to NVIDIA
- [ ] Reals library: real-number view of floats (done); the error of `round` (done);
      `round` returns a neighbour of the exact value; error-bound lemmas for the basic
      operations
- [x] End-to-end proof on a small kernel (dot product) with an error bound: done for one
      thread and `fma.rn.f32` (`Dot.correct`, `Dot.correct_real`, 2026-11-30). The items
      below that are still open are theorems of their own. Plan
      (2026-11-30, with points of a review taken over):
      - The kernel: one thread, a loop over two arrays of `n` binary32 values,
        accumulating with `fma.rn.f32` from `+0`, the result stored to an output cell.
        Defined once as a `Module` in Lean; that value is linked for the proof and
        printed (`PTX.Print.module`) for `ptxas -O0` and the GPU, so the text that is
        run cannot drift from the kernel that is proved
      - The statement, fixed before the lemmas are written: for every `n` the counter
        can hold, zero included, with the two arrays readable, the output cell writable
        and the ranges of addresses such that the address arithmetic does not wrap, the
        launch ends (`Run.Ends`), and the four bytes of the output cell are the encoding
        of the left-to-right `fma.rn.f32` fold over the values in the memory at the
        start. For `n = 0` it stores `+0` and loads nothing. Bit-exact, without Mathlib.
        As written (`Dot.Correct`): readable includes aligned; that the addresses do not
        wrap follows from where memory lies at the start; the output cell may be an
        element; the fold must not meet a NaN
      - [x] What is still known after a step, for steps on registers
        (`Core/Logic/After.lean`: the frame of the thread, `Step.InCall`, and what is
        kept, `Step.Kept`; `Instructions/Steps.lean`: `mov`, integer `add`, `setp`,
        `bra`, `ret` as such steps; `Run.Reaches`: steps of one thread in a row). An
        integer loop as the check (`Tests/Instructions/Loop.lean`): any number of rounds
        from a described state, and a launch of 5006 steps that ends
      - [x] The same for the steps the dot product adds (`Core/Logic/Launch.lean`,
        `Core/Memory/Regions.lean`, more of `Instructions/Steps.lean`): a load from
        global memory through a register, `ld.param` of an argument, `fma`, and the
        store at the end (global memory is then the memory with the value stored). And
        the start: what `Machine.init` gives the thread and parameter memory
      - [x] The kernel (`Kernels/Dot/Basic.lean`), what it is compared with
        (`Dot.ref`) and the statement as a definition (`Dot.Correct`,
        `Kernels/Dot/Contract.lean`; `docs/design.md`, 9.4); evaluated on launches in
        `Tests/Kernels/Dot.lean`; run on the GPU from the printed text and compared
        with the model and with `Dot.ref` (`lake exe dotcheck`)
      - [x] The proof of `Dot.Correct` (`Dot.correct`, `Kernels/Dot/Proof.lean`,
        2026-11-30), of the statement as it was written, and `Dot.correct_all`: that is
        all the launch can do
      - [ ] The statement for a NaN on the way: the cell holds some NaN, for every
        oracle whose answers are NaNs. The first that follows the answers of the oracle
        through a loop
      - [x] The bound over the reals (`Kernels/Reals/Dot.lean`, 2026-11-30):
        `Dot.ref_bound`, `Dot.ref_bound_gamma` and, with the theorem about the bits,
        `Dot.correct_real`. With `u = 2^-24`: under
        `(1 + u)^n (sum |x_i y_i| + 2^-126) <= 2^128 - 2^104` the result is within
        `((1 + u)^n - 1) (sum |x_i y_i| + 2^-126)` of the exact dot product. From the
        value of one `fma` (`Fma.f32_rn`), not from the law of a step
      - [ ] Then, each a theorem of its own: the kernel with `mul` and `add` without
        rounding modifiers, for every `Launch.choices` (needs the error of `add` and
        `mul` over the reals and `fusedSum_cases`); the kernel on many threads, each with
        its own output cell (needs that the steps of the other threads do not disturb it)
- [ ] Monotonicity theorem: a module valid at version v behaves the same at any later version
      (known exception: the `sm_101` to `sm_110` rename in 9.0)
- [x] Coverage pass (2026-12-02; `docs/coverage.md`): for every instruction of chapter
      9.7, which effects and state it needs, from the text of the spec, with what
      `ptxas` takes on which target for the families in question. Most entries fit
      the core as it is. Five additions are small and named (the synchronization of a
      plain access and fences for the trace; indeterminate bytes; what an arrival
      brings and the barrier of a cluster; a stack in the frame; a launch that stops).
      Six things need a decision, in the next entry. Not looked at by the pass: the
      directives and chapters other than 9.7 (per-CTA global memory, 9.4, which the
      start of a launch does not have to supply, is still open)
- [ ] Decisions from the coverage pass (`docs/coverage.md`, section 4), before the lock:
      1. completion a program can ask about (`mbarrier`, bulk and tensor copies,
         `st.async`, `red.async`): proposed to build before the lock; it is in scope
         and on the RTX 5090, and the eager copy of `cp.async` does not carry to it;
      2. operations in flight that write registers, and four warps together (`wgmma`,
         `sm_90a` only): proposed to begin as `unsupported`;
      3. Tensor Memory and instructions that block on a pool (`tcgen05`, `sm_100a`;
         `setmaxnreg`): proposed to begin as `unsupported`;
      4. `activemask` and the promises of `.uni` and `ldu`: to decide; proposed as an
         answer of the oracle and as conditions on the trace;
      5. the scope of an atomic operation: proposed as a condition on the trace;
      6. what happens outside the launch (`griddepcontrol`, `clusterlaunchcontrol`,
         `ld.global.nc`): proposed as an assumption in `Trust`
- [ ] Review, then lock: CI rejects changes under `PTXLean/Core`
