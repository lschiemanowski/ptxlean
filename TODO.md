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
- [ ] Collective instructions: one program per group or per thread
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
- [ ] `Step`, the rest: group steps, environment steps, waiting (with the phase a form
      is in, and the guard read on entry only); the return from a call with `call`; the
      choice of the next thread with `Run`, built on `Step.Behaves`; what a program is
      that breaks the promise of `.uni`, before a `.uni` form is supported
- [ ] `Run`, including the fusion relation (8.6)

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
- [ ] Before steps 5 to 10 of the pilot: `add`: `add.sat.u32`, floating-point `add` with
      a rounding modifier, mixed-precision `add` (the rest of `add` with steps 5, 6 and 8)
- [ ] `Logic`: laws that say when a step is undefined; rules for whole runs (needs `Run`)
- [ ] The feature table of the instruction library needs, for what is defined so far:
      `.weak` (PTX 6.0, `sm_70`) and `generic addressing` (PTX 2.0, `sm_20`) of `ld` and
      `st`; `indirect call` (PTX 2.1, `sm_20`);
      `fma.f32` (PTX 2.0, `sm_20`), `fma.f64` (PTX 1.4, `sm_13`); and `setp` with `.f64`
      (`sm_13`), which no form names yet
- [ ] A stronger condition on the oracle's NaN where a statement needs one: `isNaNBits`
      admits signalling NaNs, and the result of an IEEE operation is quiet. The spec says
      "unspecified NaN" for single precision, so the weaker condition is the one it gives
- [ ] The feature table of the instruction library, with the rule that `.f64` needs
      `map_f64_to_f32` on `sm_10` to `sm_12`
- [ ] Pilot instructions, one per archetype (list and order in `docs/scoping.md`, section
      4; order decided 2026-11-25: memory, control flow, rounded float, float with
      allowed result sets, packed, warp-collective, then carry, atomics, synchronization,
      asynchronous, gating), including one added after 7.0, one deprecated form and
      `mma.sync`
- [x] A record of where the device and the assembler differ from the spec
      (`docs/deviations.md`, 2026-11-25); a new case gets an entry and a probe
- [ ] Forms the toolchain does not handle as the spec says, and the core therefore
      does not define (`docs/deviations.md`, D1 to D4, D6, A10 and A11): a guarded write to a
      component of a vector register, `add.sat.s32` into one, a signed load of less than
      64 bits into a `.b128` register, a load into a component, a constant third source
      of `setp` with bits only above the low 32, a guarded `setp` with the bit bucket
      as first destination, and `st.param` from a register wider than the type. To do: whether `set` reads its third source like `setp`; check with a
      newer toolkit; check which other instructions that write a component are affected;
      decide whether to report them to NVIDIA
- [ ] Reals library: real-number view of floats (done); the error of `round` (done);
      `round` returns a neighbour of the exact value; error-bound lemmas for the basic
      operations
- [ ] End-to-end proof on a small kernel (dot product) with an error bound
- [ ] Monotonicity theorem: a module valid at version v behaves the same at any later version
      (known exception: the `sm_101` to `sm_110` rename in 9.0)
- [ ] Coverage pass: for every instruction family, which effects and state it needs
      (a condition for locking; `docs/design.md`, section 11). Already known to need
      state the machine does not have: `clusterlaunchcontrol.try_cancel`, which can keep
      a cluster from ever starting; and per-CTA global memory (9.4), which the start of
      a launch does not have to supply
- [ ] Review, then lock: CI rejects changes under `PTXLean/Core`
