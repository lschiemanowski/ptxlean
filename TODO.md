# TODO: core semantics

Scope: PTX ISA 7.0 to 9.5, formalized from the spec. This list covers the core only;
the full instruction set comes afterwards and is written by agents against the locked core.
The work list of the instruction set, one row for each instruction of the spec, is
`docs/instructions.md`. How a unit of it is done is `docs/protocol.md`.
Found while the loop was set up, for the units they belong to:
- `fabric` and `trace` are not among `Instructions.opcodes`, so a `fabric.*` instruction and
  `trace.mark` decode as an unknown opcode and not as valid PTX that is not defined.
- `scripts/spec.py` does not expand a word that stands in the place of the opcode (the
  video instructions write `vop`), so the sweep of those sections asks about `vop`.
- Floating-point `add` (9.7.3.3): `ptxas` takes a single-precision constant in `add.f64`,
  and the decoder says it does not fit the type.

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
- [ ] `Step`, the rest (outside this version, 2026-12-04; the point on `.uni` is held
      against the rule of the lock list in the review, its step 3): environment steps, waiting in a later phase (with the phase a form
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
- [ ] `Run`, the rest (outside this version, 2026-12-04; that steps commute is a lemma
      for after the lock): environment steps and waiting in a later phase as transitions of a
      schedule; fairness; that steps of threads that share nothing commute

Layer 4, reasoning:

- [x] `Trust` (2026-12-04; step 2 of the lock list in section 4): the form of a theorem
      about a kernel, with `Synchronized` and `Uniform` in it and the storage of the
      variables the code names (`Start.placesNamed`) asked of the launch. Explicit
      rounding is not a premise, and the oracle is held to bounds by the steps, not by
      the form (9.1)
- [ ] `Logic`: proof calculus for effect programs, step and run rules (9.2)

Outside the core:

- [ ] Layer order added to the import check
- [ ] Parser for PTX text

## 4. Validate, then lock

**The lock list** (decided 2026-12-04; `docs/design.md`, section 11). The four conditions
for the lock are met. An item comes before the lock only if doing it could change a
definition under `PTXLean/Core`; what only adds (a lemma, a form of an instruction, a
theorem about a kernel) comes after. Every "what is left" entry below is read by that
rule: it is after the lock unless it is named here.

- [x] 1. One step on `Trace` (2026-12-04). On reading the code the step was smaller than
      listed: of its three points one needed a decision, and that was one of scope.
      - An arrival at a barrier by an aligned instruction is compared when it happens,
        not only when the barrier completes: `Event.arrive` says whether the instruction
        is aligned, and `Trace.uniform` asks at such an arrival that every thread of the
        CTA goes the way the thread took to it. Before, a `bar.arrive 0, 64` that one
        warp of two comes to, in a launch that ends with the barrier never complete, was
        uniform (`arrives alone` in `Tests/Instructions/Bar.lean`).
      - The edge from a bulk copy to a waiter through a release arrival of its issuer
        (9.7.15.16.19, third point), for a copy that completed in an earlier phase: the
        mark `Trace.Mark.landed` (`later phase` in `Tests/Instructions/Mbarrier.lean`).
        Still stricter than the spec, and meant: a copy whose completion has not been
        delivered when its thread arrives.
      - `Uniform` in the form that accepts threads that branch differently before an
        aligned instruction: after the lock (decided by the user, 2026-12-04), as a
        second predicate. How it is to be added without a change to a definition is in
        `docs/design.md`, 9.1, for the review of step 3 to check.
      - Astra's review (2026-12-04): no finding on the two changes; every obligation
        `Uniform` had is kept, and the weaker predicate needs no change to an existing
        definition. Taken: an arrival of `mbarrier.arrive_drop` does not carry a copy
        that has landed (the sentence of the spec names `mbarrier.arrive`; the event
        `release` says which it is; tried on traces written by hand in
        `Tests/Instructions/Fence.lean`, with the other limits of the rule); stale
        comments in `Trace/Basic.lean`, one of which still denied the new edge; in the
        lock list, what is outside this version are the *aligned* barrier forms at
        different places, not the unaligned ones, which work; that `exchanges` says a
        launch can be continued to its end, not that it ends under every schedule; that
        the random programs do have floating point; what the sketch of the weaker
        predicate has to cover (a failing guard, a later phase, exit, indirect calls,
        returns, a loop that does not end). Noted and not changed: in a trace that ends
        before a barrier completes, threads that took different branches to the same
        unconditional aligned instruction are now not uniform already at the first
        arrival; before, they were not from the completion on. That is the strict form.
- [x] 2. The module `Trust` (2026-12-04; `PTXLean/Core/Trust`, `docs/design.md`, 9.1).
      Decided with the user: the links to the device are text and not axioms; one form
      for a theorem about a kernel; one assumption about memory, A1.
      - `Trust.Meets sem m pre post`, with two parts at first and a third, `Settles`,
        since the review of the whole core (step 3). `Runs`: from every launch that
        satisfies `pre`, under every oracle and schedule, no run fails, `post` holds
        when every thread has exited, and the launch can be finished from where the run
        stands. `Traces`: the trace of every run is synchronized and uniform.
        `Trust.Begins`: what is asked of a launch. `Instructions.Meets`: with the check
        of the module text. The list of what is taken on faith is at the head of
        `Trust/Basic.lean`; explicit rounding is not a premise.
      - Lemmas: `Runs.not_fails`, `Runs.post_of_ends`, `Runs.ends`, the `mono` rules,
        and `runs_of_sole` for a launch of one thread.
      - The kernels in the form: `Dot.runs` and `Exchange.runs`
        (`Kernels/Dot/Trust.lean`, `Kernels/Exchange/Trust.lean`), applied to launches in
        `Tests/Kernels`. The counter is not in it (its theorem has the end from the
        start only, and its trace is not synchronized).
      - Not proved, and after the lock: `Traces` and `Settles` for the two kernels, so
        no kernel has `Instructions.Meets` yet. (`Settles` needs that no instruction of
        the kernel makes an `mbarrier` object, a fact about programs too.) For the dot product it needs that no access of its
        instructions is one of an asynchronous copy, a fact about programs as `Calm`
        is; for the exchange, the proof about every schedule. Both are evaluated on
        launches.
      - Astra's review (2026-12-04): no finding on the definitions, on how the two
        contracts are packed, or on why `Traces` waits. Taken, all in the text: the
        theorems in the form say less than the ones they come from (the end under the
        oracle as it is; for the dot product the oracle untouched); "can be finished"
        is about the model and not a claim that a device finishes, nor that the given
        oracle can be extended; A1 does not cover the destination of a copy no wait has
        seen complete, nor memory mapped twice; the model does not hold every answer of
        the oracle to the spec (`%smid`, a NaN), and a condition on the oracle cannot
        be asked in the form; room on the device's stack is assumed; the check of a
        module is less than "valid PTX"; which variables `placesNamed` covers; that
        the launch is alone means no other grid runs. For the review of step 3:
        whether `%smid` should be held below `%nsmid` by the step.
- [ ] 3. One review of the whole core by Astra. A wrong meaning is corrected; a missing
      meaning is recorded as not defined. The review also holds the entries moved behind
      the lock against the rule.
      Done on 2026-12-04, with a second reading of the changes it led to, which found
      eight of them incomplete (below, "second reading"). Seven
      readings in parallel: values; the program; the state; effects and interpreter;
      steps and runs; the trace and `Trust`; and whether the core is closed. Each finding
      was held against the code and the spec before anything was changed.
      - *Wrong meanings, corrected.*
        - The check (`Core/Check.lean`, `Linked/Link.lean`): the limit of the parameters
          of a kernel (32764 bytes from PTX 8.1, 4352 before); `.reqntid` with
          `.maxntid`, `.maxclusterrank` with `.reqnctapercluster`, `.blocksareclusters`
          without what it needs, `.noreturn` with return parameters (`badDirectives`);
          the state space of a `.ptr`; an opaque variable in an initializer; an open
          size only in a last parameter of `.b8`; directives that agree between a
          declaration and the definition; of two `.extern` declarations the one that
          gives the size.
          Second reading: the directives that are compared are those of the prototype
          of a device function (`.noreturn`, `.abi_preserve`, `.abi_preserve_control`;
          `Function.promises`), as part of the signature, so that an alias cannot drop
          `.noreturn` either and a kernel's launch directives are left alone;
          `.noreturn` is not for a kernel; the parameters are counted with what their
          alignment puts between them, and the limit is asked of the launch too
          (`Launch.paramsOk`); two declarations of one variable agree in their
          attributes; a version above 9.5 does not pass the check.
        - Scope (`LModule.inScope`): PTX 7.0 to 9.5 and not above; no variable declared
          `.unified`.
        - Calls (`Step/Call.lean`): a return from a function that says `.noreturn` is
          undefined, and a prototype with `.noreturn` goes with such a function only; a
          constant passed to a call must be a number the type of the parameter has
          (`Const.represented`; second reading: by the sign of the constant and of the
          type, so `-1` is none for `.u32`, and a finite double that rounds to an
          infinity is none for `.f32`).
        - `%smid` is held below `%nsmid` by the handler, and below `2^32 - 1` where the
          launch does not list it (second reading); `%nwarpid` is not 0.
        - Layout: the window a variable lies in begins at a multiple of its alignment
          (static variables, kernel parameters, frame variables).
        - `cp.async`: the copies of a group are compared where their bytes lie, after
          the address is cut to the width of the state space.
        - Trace: every use of an `mbarrier` object is a load of its bytes, so that its
          initialization has to be visible to the thread that uses it; two operations
          of the asynchronous proxy are ordered only if they are of one CTA; a group
          step records the loads of what its members read to meet, as weak loads
          (second reading: such a load may have read what the program itself stored
          and the step dropped), no store, and no meeting if a part fails.
        - `Trust`: the third part `Settles`, and three more items in the list of what
          is taken on faith (the definitions and the syntax tree; warps by linear index
          and the slices of a cluster; that A1 is about the device's own order of
          `fence.sc` and its own observations).
        - `mov` of the address of a function with `.b64`: not defined (the spec names
          `.u32` and `.u64`).
      - *The fuzzer.* `instrfuzz` passed any integer constant to a call, which the
        device cuts; 141 of 200 programs then had no meaning in the model. It now
        generates constants the type of the parameter has; 200 of 200 agree.
      - *Third reading* (2026-12-04, of commit f5ab476, with the question which
        definitions still give a wrong meaning). No finding on `%smid`, on the alias, on
        the integer ranges of a call constant, on the weak loads of an offer, on the
        definition-file diff as a whole. Taken:
        - a call through a prototype is held against all three directives of a
          prototype, `.abi_preserve` and `.abi_preserve_control` with their numbers as
          well as `.noreturn` (`Tuning.promised`): a caller relies on what the function
          preserves;
        - a declaration and the definition of a function have the same attributes;
        - a double constant for a `.f32` parameter must be a number of single precision
          exactly, and no NaN; a negative constant is none for a type of more than 64
          bits;
        - the bytes of the parameters of a kernel: the check counts them without
          padding again (a layout is the implementation's, and declaration order had
          rejected lists that fit), the launch counts the bytes of the places and no
          longer where they end, and the limit before PTX 1.5 is 256;
        - where a directive may stand: `.abi_preserve` and `.abi_preserve_control` on
          device functions, `.maxnreg`, `.maxntid`, `.reqntid`, `.minnctapersm`,
          `.minperctamemory`, `.blocksareclusters` on kernels;
        - a version above 9.5 has an error of its own (`badVersion`);
        - `Op.morallyStrong` has the case of two operations of one agent (8.7).
        Recorded and not changed: that only a kernel with `.minperctamemory` reads
        `%perctamemoryoffset` or `%perctamemorysize` is not asked; attributes are
        compared as written, so the same ones in another order are two declarations
        that do not agree; the trace of a run that fails can lack what the failing
        step read, which no theorem of the form `Trust.Meets` is about, since `Runs`
        has no failing run.
      - *Lock risks*, places where a family still to come needs a definition of the
        core. Decided with the user on 2026-12-04: the four small ones are closed, the
        other nine are outside this version (`docs/design.md`, 11).
        - Closed: the read of an atomic reduction completes no acquire pattern
          (`Access.red`, `Trace.Op.red`); a meeting can order memory
          (`Collective.orders`, `Event.group`, for `bar.warp.sync`); a barrier
          reduction can write one component of a register (`Brought.comp`, and the
          handler checks the register); a program can ask for the size of an element
          of a variable (`Ctx.elems`), which an array element as an operand needs.
        - Outside this version: bulk copies in groups of their own and
          `wait_group.read`; `mbarrier` objects of another CTA, `.multicast`;
          `st.async`, `red.async`; `tensormap` and the tensor copies; `.ignore_oob`;
          `mbarrier.layout::v1`; an aligned barrier under a guard and a counted
          unaligned barrier with an exited lane; the byte selectors of the video
          instructions, `.unified` on an address, the readonly proxy; `prefetch` with
          `valid_addr`; `mma.sync` on a warp that is not full; `trace.mark` with a
          metadata label.
      - *Known, and left as it is.* One of these is not on the safe side: the model
        gives a meaning where the spec gives none.
        - A state of an `mbarrier` and a saved stack pointer are known by their bits, so
          a program that compares two before it uses the older is given a meaning the
          spec does not give. A device cannot tell the two apart either, so a theorem
          about such a program is true of the device and not of the spec.
        The others are on the safe side: the model gives no meaning, or has more
        layouts or more answers than the device.
        - `Op.morallyStrong` has not the case "related in program order" of 8.7; it is
          asked of operations of different agents only;
        - a delivery of the system at an `mbarrier` object is no use of the object in
          the trace, so one that comes just before an invalidation is not held against
          it, and the trace alone is synchronized. What excludes such a kernel is
          `Runs`, which is about every oracle: under the one that leaves the signal
          pending the invalidation is refused. So `Traces` alone does not say that a
          kernel uses its objects in order; `Meets` does;
        - `bar.warp.sync`, as `elect.sync` below, with a lane named that has exited;
        - that a variable an index is applied to is an array is not seen by a decoder
          or a program (`Ctx.elems` has the size of an element); a check after linking
          can see the declaration;
        - an `.extern` shared array of no bytes can be placed on a static variable when
          the launch has no dynamic shared memory;
        - the alignment a `.ptr` parameter promises is not asked of the argument; a
          theorem that needs it asks for it;
        - the sizes of shared memory the environment reports can be 128 bytes off at a
          boundary of the allocation unit;
        - a barrier without a count and one with the count of the whole CTA are two
          counts at one barrier, which is undefined here;
        - `elect.sync` with a lane named that has exited: to be left undefined by the
          instruction, since the group meets without that lane;
        - a second `cp.async` to a destination without a group between the two is
          undefined here, also where an `mbarrier` wait came between;
        - `stackrestore` of a pointer whose allocation an earlier restore freed is
          undefined here;
        - two operations that share a byte and begin at different addresses are
          compared as overlapping (a reading of 8.9.5).
      - *Not tested yet*: the return from a `.noreturn` function and a prototype with
        `.noreturn`, the bounds of `%smid` and `%nwarpid`, the alignment of a window, a
        copy group with two addresses of one location, a reduction into a component,
        `Ctx.elems`, the choice among `.extern` declarations, `Settles`, and what a
        group step records where an offer stores or a part fails, have no example of
        their own; the rules of the check, the scope and the trace have
        (`Tests/Core/Variables.lean`, `Tests/Instructions/Fence.lean`). An older example
        that calls a function with an open `.u32` parameter accepted
        (`Tests/Instructions/Call.lean`) goes through the rules around calls only and
        not through the check of declarations.
- [x] 4. The lock: the CI workflow run on GitHub, and a check that rejects a change to a
      definition under `PTXLean/Core` (a file of lemmas can still be added).
      The check is done (2026-12-04): `core.lock` and `lake exe corelock`
      (`Harness/CoreLock.lean`; `docs/design.md`, 11): the 5915 constants of the core
      that are not theorems, each with a hash of its type and value. Tried on a changed
      comment, an added lemma and an added definition (holds) and on a changed
      definition and a changed structure (fails). The step is in the CI workflow.
      The workflow ran on GitHub with the lock on 2026-12-07 (40 minutes): the tests
      build under the memory of a hosted runner, and the hashes are the same on another
      machine. No fourth reading of the corrections of the third was made, by
      decision of the user

Outside this version: aligned barrier instructions at different places on one barrier
(two warps at `bar.arrive` and at `bar.sync`) and an aligned barrier a thread has exited
without coming to, both of which have a meaning with the unaligned forms `barrier.arrive`
and `barrier.sync` (corrected after Astra's review of 2026-12-04: the first version named
the unaligned forms); and environment steps, waiting in a later phase, fairness and
progress.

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
        `ptxas` on 39 instructions (nine of them `mbarrier` and one `cp.async.bulk`, added with them) under 18 versions and 9 targets
        (`scripts/probes/gating.py`, and `gating.py --model` for the model's side of
        every case): 6318 cases, all in agreement but four, where `ptxas` takes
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
- [ ] Pilot 9, what is left (after the lock):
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
        aligned instruction none of the branches is a condition of (a second predicate;
        `docs/design.md`, 9.1);
      - arrivals at a barrier as events of their own: done, the event on 2026-12-03 and
        the comparison at an aligned arrival on 2026-12-04 (step 1 of the lock list);
      - laws for the steps of `cp.async`, and a kernel with a theorem (a per-thread
        destination needs the address of a shared variable in a register: `mov` of a
        name, or `cvta`);
      - a source size and `ignore-src`, cache hints; of `cp.async.bulk` and `mbarrier`
        what their own entries below list (both are built in part since)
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
- [x] `mbarrier`, first part (2026-12-02): the object and the operations of a thread.
      - Core: `Mbar` and `Mbars` (`Core/Memory/Mbarrier.lean`), the objects of a CTA
        beside its shared memory (`Cta.mbars`); the effects `mbar` and `pendingOf` with
        `Interp.mbar`; the bytes of a live object are no memory (`Machine.mbarFree` in
        `Interp.within`); `Step.Kept.mbars`; the trace events `release` and `acquire`
        with a phase of an object as something that can be after an operation
        (`Trace.Mark`).
      - `Instructions/Mbarrier.lean`: `init`, `inval`, `arrive` and `arrive_drop` (with
        `.noComplete`, `.expect_tx`, a count, `.release.cta` or `.relaxed.cta`),
        `test_wait` and `try_wait` (by a state or by parity), `expect_tx`,
        `complete_tx`, `pending_count`; nine features in the table.
      - Checked: 141 probes of the forms against `ptxas` (two stricter by the spec:
        the order of the modifiers; five of PTX 9.3 that this `ptxas` does not know);
        the features on a grid of versions and targets; eleven kernels on an RTX 5090
        (`scripts/probes/mbarrier.py`) and the same in the model with the states the
        device returned; a handoff of two threads through two objects, under four
        rules for who is next, with a synchronized trace; and with the store after the
        arrival, or a relaxed arrival, a trace that is not
        (`Tests/Instructions/Mbarrier.lean`).
      - Found on the way: `ld` and `st` laws for shared memory take the condition that
        the bytes are of no object; `mbarrier.test_wait` right after a bulk copy was
        started answers no on the device (`mbarrier.py --timing`).
      - Astra's review (asked through `codex`), taken: the pending count of a state is
        kept when its object is invalidated, and looked up in the whole launch; the
        count is asked only of the states of arrivals with `.noComplete`; an
        `arrive_drop` that leaves no expected arrival is undefined, as the spec says
        (it was "not defined"); a variable that is not `.shared` is no address also
        without a state space; `_` at `arrive_drop` is as old as the instruction; an
        initialization and an invalidation are stores to the bytes in the trace, so a
        copy into the slot has to be seen complete first; that the device repeats the
        bits of a state two phases apart is now recorded (`three phases`), not
        inferred.
- [x] `mbarrier`, second part (2026-12-02): operations in flight.
      - Core: `Mbar.Signal` and the signals of an object; `Mbar.land`; the oracle is
        asked before every operation on an object which pending signals have been
        delivered (`Interp.deliver`); the effects `issue` and `track`; the answer of an
        operation says which object it was on, its phase and what was delivered
        (`Mbar.Seen`); an object with a signal pending cannot be invalidated;
        `Mbars.quiet`.
      - `Mbar.anytime_eq`: deliveries at any time are deliveries before the next
        operation, with the same answers; what is left out is deliveries after the
        last operation.
      - `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes`
        (`Instructions/CpAsync.lean`): the bytes are copied when the copy is initiated,
        sixteen at a time, as operations of an agent of its own, and the object tracks
        the copy.
      - Trace: the events `issue` and `deliver`; a copy the object tracks is before
        what a thread does after an acquire wait answered yes for the phase the
        completion landed in; before such a copy is only what the asynchronous proxy
        did before, for a thread that has seen it complete (no fence is in the model).
      - Astra's review, taken: both addresses and both ranges of a bulk copy are
        checked once, also for a size of 0; a constant size is from 0 to `2^20 - 16`;
        two copies of the asynchronous proxy are ordered through their thread; the
        claim about a wait that answers no is for a phase the bytes were expected in;
        `Interp.deliver_landAll` ties the handler to the theorem, which is said to be
        about one object. Not taken: a bound on the count of transactions as a check
        at the end (a predicate without its lemma; `Mbars.quiet` is the premise).
      - Checked: 31 probes of the forms against `ptxas`; the feature on the grid; three
        kernels on an RTX 5090 (`mbarrier.py`: `bulk`, `bulk, expected first`, `two bulk
        copies`) and the same in the model under several oracles, where the oracle
        decides at which wait the answer is yes; a load before the wait and a store to
        the buffer before the copy are not synchronized; an oracle that says no and
        ends gives no run.
- [x] `membar`, `fence` (2026-12-03): the proxy fence, so that a buffer that is read and
      filled again is synchronized.
      - Core: the effect `fence` (`Fence`: a memory fence with its semantics and scope,
        a proxy fence for aliases, one between the generic and the asynchronous proxy
        for a state space or for all), which changes nothing and is in the record; the
        event `fence` of the trace.
      - The order of the trace (`Trace.After`, `step`): beside what is after an
        operation, what is after it by a way on which a thread executed a proxy fence
        that covers its memory. A tracked copy is after an operation of the generic
        proxy if its thread is after it by such a way: the rule the spec has for the
        alias fence ("along the base causality path", 8.9.5), taken for this kind.
        A memory fence and the alias fence order nothing.
      - Changed with it: the completion of a tracked copy carries the operations of
        that copy only (8.9.1.1: the complete-tx "does not transitively establish
        ordering with respect to prior instructions from the issuing thread"). Before,
        the delivery of any copy that was after an operation carried it on.
      - `Instructions/Fence.lean`: `membar.cta`, `.gl`, `.sys`; `fence` with `.sc`,
        `.acq_rel`, `.acquire`, `.release` and the four scopes; `fence.proxy.alias`,
        `membar.proxy.alias`; `fence.proxy.async` with `.global`, `.shared::cta`,
        `.shared::cluster` or none. Not defined: `.op_restrict`, `.sync_restrict`, the
        fences in one direction (`tensormap::generic`, `async::generic`, the fabric
        proxy), an alias fence with semantics.
      - Checked: 91 probes of the forms against `ptxas` (two STRICTER, five from the
        spec alone because they are of PTX 9.3 and later); seven more rows on the grid,
        now 46 instructions under 18 versions and 9 targets, 7452 cases, all in
        agreement but the four known; `read and refill` on an RTX 5090 (`mbarrier.py`)
        and in the model under three rules for who is next and two oracles; the rules
        of the order on traces written by hand (`Tests/Instructions/Fence.lean`).
      - Astra's review: no finding on the rules. Taken: the reason for the rule names
        the pattern NVIDIA documents (CUDA Programming Guide, 4.13.2) and no longer an
        argument from the sentence about composition, which did not hold; the comment of
        the kernel test speaks of the runs shown. Recorded and not built: the edge of
        9.7.15.16.19, third point, for a copy that completed in an earlier phase its
        issuer did not wait for, where the issuer arrives at the same object later (the
        model is stricter there). Not taken: `membar.proxy.async` as valid and not
        defined; `ptxas` rejects it, and the model follows `ptxas` where it is narrower.
      - `Fence.step` (`Instructions/Steps.lean`): a step of a fence goes on and changes
        nothing.
      - Built since (2026-12-03, the entry "The missing rules of the trace"): the
        Fence-SC order, and the acquire and release patterns a fence is part of (8.8).
- [ ] `mbarrier`, what is left:
      - the edge from a tracked copy to a waiter through a release arrival of its
        issuer (9.7.15.16.19, third point), where the completion landed in an earlier
        phase: done on 2026-12-04 (step 1 of the lock list);
      - a premise weaker than `Mbars.quiet` for the end of a kernel: that every
        delivery of what is pending is a legal one, in every order. For a complete-tx
        that is a count of transactions that stays in range; for an arrival of the
        system (`cp.async.mbarrier.arrive`) it is what an arrive-on needs: that a
        wait has answered yes for the phase before (`Mbar.waited`), and a pending
        count above zero. So counts of transactions in range are not enough. With
        the lemma that every order of
        deliveries then has a meaning (Astra);
      - `cp.async.mbarrier.arrive`: done on 2026-12-03 (the entry below);
      - a statement for the whole machine against deliveries as steps of their own
        (`Mbar.anytime_eq` is about one object; `Interp.deliver_landAll` ties the
        handler to it);
      - the statement of progress for a kernel that asks in a loop: safety for every
        prefix, and that every prefix can be finished under a longer oracle (the form
        of `Exchange.exchanges` does not hold when the oracle left says no and ends);
        with no signal pending at the end (`Mbars.quiet`);
      - laws for the steps (none yet), and a kernel with a theorem;
      - the other bulk copies (to `.shared::cluster`, from shared memory with
        `.bulk_group`, `.ignore_oob`, the tensor copies), `st.async`, `red.async`;
      - `.layout::v1` with the report, `.phase_type`, `mbarrier.check_layout` (PTX 9.3,
        which this `ptxas` does not know); objects in `.shared::cluster`, the scope
        `.cluster`, `.multicast`;
      - `mov` of the address of a shared variable, without which an object is only
        reached by its name or by an address that came from outside;
      - a wait by parity in phase 0 for the phase before is not defined: to ask the
        device
- [x] Decisions from the coverage pass (`docs/coverage.md`, section 4): 1 built in its
      main part (`mbarrier`, above); 2 to 6 confirmed as proposed on 2026-12-03: `wgmma`,
      `tcgen05` and `setmaxnreg` begin as `unsupported`; `activemask` as an answer of the
      oracle and the promise of `.uni` as a condition on the trace; the scope of an atomic
      operation as a condition on the trace, which `RaceFree` is; what happens outside
      the launch as an assumption in `Trust`.
- [x] The five small additions of the coverage pass (2026-12-03; `docs/coverage.md`,
      section 3), each with a first instruction:
      - A launch a program stops: `Failure.aborted`; `trap`, and `exit`
        (`Instructions/Trap.lean`). On an RTX 5090 one thread of 32 that executes `trap`
        fails the launch (`scripts/probes/trap.py`, 6 kernels).
      - `Access.sync` and `Access.proxy`, the same in `Trace.Op`; `morallyStrong` is of
        two strong operations, atomic or not, of one proxy; the trace reads the proxy
        from the operation and no longer keeps a list of copies. Not done: `ld` and `st`
        with `.relaxed`, `.acquire`, `.release`, `.volatile` still decode as not defined.
      - What an arrival brings: `Arrival.brings`, the effect `bring`, `Step.reduce`;
        `bar.red` and `bar.arrive` (`Instructions/Bar.lean`, `More`). Arrivals are events
        of the trace, and a barrier event says who waited: what a thread did before it
        arrived is before what a thread that waited does afterwards. Mixing kinds at one
        barrier is undefined (the device: "illegal instruction"). 64 probes of the
        forms, 13 kernels on the device (`bar.py`). `Step.takes_release` asks that no
        arrival brings anything; the exchange kernel and the law of `bar.sync` say so.
      - Bytes without a value: `Mem.vague`, `Fault.indeterminate`, `Mem.loadWith`, the
        effect `discard`; `discard` (`Instructions/Discard.lean`). The laws of the memory
        are as they were. 24 probes of the forms; what the device returns for such bytes
        is not compared (`scripts/probes/discard.py`).
      - The stack of a call: `Frame.stack`, the effects `stackptr`, `alloca`, `restore`;
        `stacksave`, `alloca`, `stackrestore` (`Instructions/Stack.lean`). 39 probes of
        the forms, 5 kernels on the device (`scripts/probes/stack.py`).
      - The grid of versions and targets has 53 instructions now, 8586 cases, all in
        agreement but the four known.
      - Astra's review (2026-12-03): no finding on the trace rule for arrivals, on
        the load and store paths of bytes without a value, on the cleanup of the stack,
        on `trap`, or on the feature rows. Taken: an integer constant is a predicate
        (4.5.3), so `bar.red.popc.u32 d, 0, 1` is accepted and not called stricter; the
        tables of the design note name the third failure and what a load does with
        bytes without a value. Recorded in the list below and not built: how
        `bar.arrive` treats the warp of its thread (its P1), and seven smaller points.
- [x] `bar.arrive` waits for the warp of its thread (2026-12-03; Astra's P1 on the five
      additions). "`barrier{.cta}` instruction causes executing thread to wait for all
      non-exited threads from its warp and marks warps' arrival at barrier"; only
      "threads of other participating warps" are not waited for.
      - `Step.meets?`: a thread that arrived without waiting for the other warps is
        parked until every thread of its warp has arrived at the barrier.
        `Step.passes?`: its step then moves it on alone, with its arrival kept; or,
        where the barrier is complete then, completes it, for whichever threads it is
        complete for (the warps that arrived first, with a thread count), and the
        thread goes on. `Step.released` moves on every thread that is still parked at a
        barrier that completes (`parkedAt`: at the instruction of its latest arrival).
      - Astra's second review found the first version wanting: it completed only a
        barrier that was complete for the thread itself with no thread waiting, which
        left a barrier complete and never reset when the first warp waits and a later
        one only arrives. Taken as above. Also taken: the parking is explicit
        (`parkedAt`); a thread at `bar.arrive` in a warp of which a thread has exited
        stops as not defined (`broken`), where it went on with an arrival that could
        never count; the comment of `movers`.
      - Its third review had a counterexample to the second version, with a second warp
        of one thread (33 threads): the thread completed the barrier for the first warp
        and went on, and the barrier was complete for its own warp with no thread at
        it. Taken: a thread that completes the barrier for other threads stays at it
        while the barrier is complete again (`Step.passed`); so a thread goes on, with
        its arrival kept, only from a barrier that is not complete. Also taken:
        `Uniform` compares the ways of the threads as far as their arrivals at the
        barrier (`Trace.pathTo`), since a thread at `bar.arrive` has gone on when the
        barrier completes. Recorded: `Step.counted_stable` asks that the threads are as
        they were, which a step law for a second barrier cannot give once a thread can
        be past one barrier and wait at another; it should ask for their running
        status and their arrivals at the barrier only. (Done on 2026-12-03, with the
        arrivals that stay: it asks for their arrivals at the barrier.)
      - `resume_ok` says the three outcomes of the step of a parked thread; what was
        proved of `bar.sync` is as it was (`passes?_of_waits`: a thread that waits for
        the other warps is not one of these).
      - The trace has the completion by such a step as a barrier event with no waiter;
        that a thread has met its warp orders nothing.
      - Checked: `arrive meets its warp`, `arrive twice`, `sync, and arrive twice` and
        `sync, and a lane arrives twice` on an RTX 5090 (`bar.py`, 32 kernels now): the
        lanes of a warp at `barrier.arrive` wait for a lane that comes late and read
        what it stored; two warps come to `barrier.arrive 0, 32` twice; the same beside
        a warp that waits; and the same with 33 threads. In the model: the first two
        for one warp, the last two as on the device, under several schedules.
      - That a complete barrier always has a thread at it whose step completes it was
        argued in the comment of `Step.passes?`; proved on 2026-12-03 (the entry "A
        complete barrier has a thread whose step completes it" below).
      - Done since (2026-12-03, the entry "An arrival stays when its thread exits"
        below): a thread that went on from `bar.arrive` and returned took its arrival
        along.
      - Not built: laws for these steps.
- [x] The minimal part of clusters (2026-12-03): the shared memory of another CTA of the
      cluster, and the barrier of the cluster. The launch had clusters; no thread could
      act on another CTA of its cluster.
      - `Interp.home`: a `load` or `store` without a state space (a generic address), or
        with `.shared::cluster` (`Access.cluster`), at an address in the slice of
        another CTA of the cluster is to the shared memory of that CTA, if it has
        started and has not exited; otherwise undefined (`Interp.noMemory`). An access
        that names `.shared`, or whose address is formed from the name of a variable,
        is to the thread's own CTA. `ld` and `st` with `.shared::cluster` are forms of
        the instruction set (`ldCluster`, `stCluster`; scalar).
      - The lemmas of memory are for an access to the thread's own memory
        (`home acc addr id s = id`; `home_of_space`, `home_of_not_shared`,
        `home_enter`); `Touched` and `run_machine` have the shared memory of another
        CTA; the laws of shared memory ask that the access is not a cluster one.
      - `barrier.cluster.arrive{.sem}{.aligned}` and `.wait{.acquire}{.aligned}`
        (`Bar.More.cluster`, the effect `cluster`, `Thread.cluster`,
        `Machine.clusterDone`, `Step.clusterStop?`, `clusterGoes`, `clusterMissing`,
        `clusterPassed`): the barrier is the arrival counts of the threads; a thread
        stands at either instruction until its warp has come to it, and at a wait until
        the barrier has completed for its arrival; `resume_ok` has a fourth outcome,
        and what was proved of the barriers of a CTA is as it was.
      - The trace: `clusterCome` and `clusterGo`, with `Mark.round`; a load or a
        store is at the memory it went to (`Place.of` with `Interp.home`).
      - The grid of versions and targets has 59 instructions now, 9558 cases, all in
        agreement but the four known.
      - Checked: 18 kernels on an RTX 5090 with two CTAs in a cluster
        (`scripts/probes/cluster.py`), the same in the model
        (`Tests/Instructions/Cluster.lean`, 97 examples) under several schedules; 48
        forms against `ptxas`. The device corrected one assumption on the way: a
        variable is not at the start of the slice of its CTA (0x400 on this device),
        and an address formed from the name of a variable does not leave the CTA's own
        shared memory, with `.shared::cluster` either.
      - Stricter than the device: an aligned form in a warp of which a thread has
        exited without coming to that instruction is undefined (the device ends).
        Without a meaning, where the device ends: a wait without an arrival since the
        last wait.
      - Astra's review (2026-12-03) found two faults in the first version of the
        aligned rule. A thread that went on from an aligned arrival and came to the
        aligned wait was compared with a thread of its warp that still stood at the
        arrival, and called undefined: now threads are compared only if they have come
        to instructions for the same meeting (`Interp.clustered`). And threads that come
        to the same aligned instruction by different ways were found by nothing: the
        trace now has `clusterCome` and `clusterGo`, and `Uniform` compares the ways
        of the threads of the warp to an aligned `barrier.cluster` instruction. Also
        taken: a thread that stands at an aligned instruction which a thread of its
        warp exited without coming to can step, and its step is undefined, whether or
        not it could go on otherwise (`Step.clusterMissing` before `clusterGoes`);
        the variable an access names is the issuing thread's, and the `mbarrier`
        objects are the owner's (`Interp.within` with `owner`).
      - Recorded from the review, not done: `fence.proxy.async.shared::cluster`
        covers the shared memory of the thread's own CTA only (`Trace.covers`), so an
        order through such a fence to an operation on a peer's shared memory is not
        seen (the check says less, not more); an address register of 32 bits, which
        `ptxas` takes for shared memory, is not defined (for no state space).
      - Not done (the scope `.cluster` and the proxy fence for a cluster are done
        since, 2026-12-03): `mapa`, `cvta`, `mov` of the address of a variable; `.shared::cluster`
        on vector accesses, `atom`, `cp.async.bulk`, `mbarrier`; laws for these steps;
        `.multicast`.
- [x] An arrival stays when its thread exits (2026-12-03). `Thread.halt` keeps the
      arrivals; `Step.arrivals`, `warpArrived`, `meets?` and the others of
      `Interp.arrived` no longer ask that the thread is running; `Step.missing` and
      `Step.broken` are about a thread that exited without arriving. A warp that
      arrived with `bar.arrive`, went on and returned counts, and the completion of the
      barrier takes the arrivals of its threads.
      - Lemmas: `mem_arrivals` and `arrived_ok` without "has not exited";
        `completes?_of_all` asks that the arrivals at the barrier are all without a
        count; `running_of_mem_movers` is gone (a completion can change a thread that
        has exited) and `Step.running_resume`, `Step.step_not_running` say what
        `Run.Sole.step` needs; `Step.counted_stable` asks only that the arrivals at the
        barrier are as they were (`Step.arrivalAt?`), which was recorded as too strong
        before. The exchange proof and `BarLaw` follow.
      - Checked: `arrive and return` in the model as on the device
        (`Tests/Instructions/Bar.lean`: the first warp reads what the second stored,
        no arrival is left, the launch ends; the old example under that name stopped
        earlier than it said, at a thread of the second warp that could not step).
      - Astra's review (2026-12-03): no finding on the rule or the lemmas. Recorded
        from it, both from before this change and both `unsupported`, not a wrong
        result: (1) a barrier completes with the step of a thread that is parked at
        it, not at the arrival that meets the count; a thread that comes to the same
        barrier with another thread count between the two is refused ("arrivals at one
        barrier with different thread counts"), where the device has reset the barrier
        (its example: 65 threads, two warps at `barrier.arrive 0, 64`, and the last
        thread at `barrier.sync 0, 32` before the completing step). To check an arrival
        against the arrivals of the phase that is not complete only, `Interp.arrived`
        would have to know for whom the barrier is complete, which is defined above it
        (`Step.participants`). (2) A warp of which some threads exited without arriving
        does not count at a barrier with a thread count (`Step.broken`), where the
        device takes the rest of the warp (`half warps` of `bar.py`).
- [x] `activemask` (2026-12-03; decision 4 of the coverage pass). The effect
      `activemask` asks the oracle for the mask, and the kernel holds the answer to the
      bit of the executing thread and to the threads of the warp that have not exited
      (`Interp.activeOk`); with another answer there is no run. `Instructions/Activemask.lean`:
      `activemask.b32 d`, the destination a register of 32 bits or a component of one.
      - Checked: 8 kernels on an RTX 5090 (`scripts/probes/activemask.py`): the mask is
        of the threads that are there, without those that exited or whose guard
        fails; two halves of a warp on two ways get the mask of their half; a warp of
        which a half comes later gets the full mask. The same kernels in the model
        with those masks as the answers (`Tests/Instructions/Activemask.lean`, 37
        examples), and answers that do not fit; 23 forms against `ptxas`; a row of the
        grid (60 instructions, 9720 cases).
      - What the model does not say, by design: which other threads are in the mask.
        The mask of the thread alone is an answer everywhere, and under a guard the
        mask of all is one, where the device gives the threads whose guard holds.
- [x] The missing rules of the trace (2026-12-03), `Core/Trace/Basic.lean`:
      - the Fence-SC order (`carryFence`, `Mark.sc`): `fence.sc` operations that are
        morally strong are ordered as the trace has them;
      - release and acquire patterns (8.8; `carryOp`, `Mark.released`, `Mark.holds`,
        `Mark.seen`): a release operation, or a release fence or operation and a strong
        write; an acquire operation, or a strong read and an acquire fence or operation;
        the read has to observe the write, and the first and the last operation of the
        two patterns have to be morally strong;
      - the scope `.cluster` exactly (`Op.cluster`, `Op.reaches`; the event of a fence
        has the cluster of its thread);
      - `fence.proxy.async.shared::cluster` covers the shared memory of every CTA of
        the cluster (`Fence.asyncCluster`);
      - a vector access is an operation for each element (`Trace.pieces`), and
        `ofPerformed` gives a list of events.
      - Checked on traces written by hand, each rule with the cases in which it must
        not order (`Tests/Instructions/Fence.lean`). No instruction makes
        a strong load or store yet (`ld` and `st` with `.relaxed`, `.acquire`,
        `.release` are instruction work), so no kernel exercises the patterns but
        through `atom`.
      - Left out, fewer edges each: the observation order through an atomic operation
        of a third thread; the patterns of asynchronous operations.
      - To do with `red`, or the trace orders what the spec does not: the strong read
        of a reduction "does not form an acquire pattern" (8.11.1); the access has to
        say that it is a reduction.
      - Astra's review (2026-12-03) had three cases against the first version, all of
        one kind: something inside an instruction taken as before or after it (the
        elements of a vector store with `.release`; the store of an `atom.acquire`; a
        release store followed by a second store). The rules are about instructions
        now: the trace knows where a thread begins one (`Mark.busy`, `Mark.due`).
        Also from the review: every release fence and every release operation that
        can begin a pattern is kept (`Mark.anchor`); a `fence.acq_rel` passes on what
        it acquired; and what the new edges ask of assumption A1 is written down
        (`docs/design.md`, 9.1).
      - Built and taken out again after the second review: a strong write that a
        morally strong read observes orders by itself, without a pattern (8.9.5, second
        way of the causality order). It holds for a later operation to the same address
        through the generic proxy only, a condition at the far end of the path, which
        the marks do not have; as "the thread is after" it ordered too much. Fewer
        edges without it.
      - Noted from the second review: the events a member of a group has for what it
        brings (`meets`, `offer`) come before its `at`. No collective form has a memory
        operation there; one that gets one needs the `at` first.
      - Not built: the promise of `.uni` (`bra.uni`, `call.uni` under a guard,
        `ret.uni`). Which threads execute an instruction together is not in the model,
        and no condition on the trace was found that is neither unsound (threads that
        came the same way: misses threads that came apart and together again) nor
        useless (all executions of the instruction: rejects a loop). The forms stay
        `unsupported`. Decided on 2026-12-03: the core is locked without it, and
        without an event kept ready for it. Compilers write `.uni` where it holds
        trivially (an unconditional `bra.uni`, a direct `call.uni`), which is defined.
        If it is ever to be built, the trace needs an event for the outcome of such a
        branch: one event and one effect.
- [x] `cp.async.mbarrier.arrive` (2026-12-03): the arrival the system performs at an
      `mbarrier` object when the copies of a thread are complete. `Mbar.Signal` has a
      second kind (`arrive`, with the copies it is for), `Mbar.awaitArrival` adds one to
      the pending count unless the instruction says `.noinc`, `Mbar.land` performs an
      arrive-on with the count 1 for it; the effect `arriveAsync`; the form
      `CpAsync.Form.arrive`. In the trace a delivery is a `deliver` event for each copy.
      - Checked: five kernels on an RTX 5090 (`mbarrier.py`, 20 now), the same in the
        model under oracles that deliver the arrival early and late
        (`Tests/Instructions/Mbarrier.lean`); 23 forms against `ptxas`; two rows of the
        grid (62 instructions, 10044 cases).
      - After Astra's review (2026-12-03): the arrival is for all copies the thread
        has initiated so far, also those a group wait of its own has seen complete
        (`Copies.past`, `Copies.all`), with a test of two threads; without a state
        space a `.global` or `.local` variable is an operand, as for `ptxas`, and the
        instruction is undefined when it executes (five more forms, 28).
      - With it, for every instruction: an address without a state space that is
        formed from a variable is not defined where the sum is not an address of the
        memory the variable is in (`Addr.eval`, `Windows.keeps`): past the window of
        the state space, in another CTA's slice of the shared window, or from a
        variable of global memory inside a window. Before, it was cut to the address
        width of the space as an address in a named space is, and could come back to
        the variable, or was a fault of the variable's memory. Not built: the generic
        address it is on the device (another memory, or nothing). Not probed on the
        device: `ld [s+16777216]` in a cluster (the probe there names
        `.shared::cluster`).
      - Not defined: an address register of 32 bits.
- [x] A complete barrier has a thread whose step completes it (2026-12-03;
      `Core/Logic/Complete.lean`). The first of the proofs before the lock. The step
      completes the barrier or reports its undefined behaviour (an aligned barrier a
      thread exited without coming to; a reduction among arrivals of other kinds):
      `Step.step_of_completer`.
      - `Step.Orderly sem m arrives`: the condition on an instruction set. A step of a
        thread is quiet (arrivals and `barrier.cluster` stop as they were), or records
        one arrival and leaves the thread in a later phase of a form that waits and
        records arrivals (`Step.Arrives`), or leaves it in a later phase of a form that
        records none (`Step.Stops`); an arrival that does not wait names a count; the
        part of a thread in a group step is quiet.
      - `Step.Sound`: the invariant (`Step.Local` for each thread, `Step.Tidy` between
        them, and `completer`). `Sound.init`, `Sound.step`, `Sound.exec`,
        `Sound.ready`. By the kind of step: `Sound.same` (arrivals kept: an ordinary
        instruction, an exit, a reduction, the record of a pass, a thread that goes on
        from a barrier that is not complete or from a `barrier.cluster` instruction),
        `Sound.arrive`, `Sound.of_release`.
      - The comment had "while no thread exits". No exit is excluded: an exit does not
        make a barrier with a count complete, and at a barrier without a count every
        arrival waits.
      - Why the condition has two of its clauses (by the argument; neither is of PTX,
        and neither was run): an arrival that does not wait and names no count could
        be left at a barrier that an exit makes complete; and a form that records an
        arrival on one visit and brings the thread to a `barrier.cluster` instruction
        on another could move a thread on from an arrival it is still at.
      - Checked: `orphans` in `Tests/Instructions/Bar.lean`, every state of five runs
        (the two counterexamples of the reviews, `arrive twice`, `arrive and return`,
        and a warp that exits): the thread is parked and ready, and no run stops.
      - Astra's review (2026-12-03): no finding on the statements, and by inspection
        PTX can meet `Orderly`. Taken: the documents said "completes it" where the
        step may report the barrier's undefined behaviour (now also a lemma); the test
        did not ask that the thread is parked and ready and hid a schedule error; a
        sentence of the explanation was too broad.
      - `Orderly` for the instruction set of PTX (2026-12-03;
        `Core/Logic/Orderly.lean`, `Instructions/Orderly.lean`):
        `Instructions.orderly`, and with it `Instructions.complete_has_step` for every
        state a run of a module reaches from the start of a launch (a run whose steps
        do not stop; the states before a step that stops are covered).
        - Core: `Interp.Calm` (a program none of whose effects is an arrival at a
          barrier of a CTA or of the cluster; an arrive-on at an `mbarrier` object is
          not one) with
          `Calm.run_stands`; for it `Interp.Touched` says, for an effect that is no
          arrival, that a thread that is replaced stands where it stood
          (`Interp.standing`). `Step.control_kept`, `Step.thread_calm`. `Step.Parks`
          (effects that are no arrivals, then an end or one arrival and a later
          phase: a bound, which a program without an arrival meets), `Parks.run`,
          `Step.thread_parks`, `Step.orderly_of_parks`.
        - The tactic `calm` and its lemmas (`calm_leaf`, extended by `macro_rules`):
          the first tactic of the project. It introduces what a bind binds, splits
          case distinctions, and closes a goal with an assumption or a lemma; a
          program that is a bind underneath its name it follows without a rule. What
          it cannot close it leaves as a goal.
        - Instructions: a theorem for each of the 36 programs that are no barrier's
          and the four of the group steps; `parks_bar`, `parks_barMore`;
          `Instructions.arrives` (`bar.sync`, `bar.arrive`, `bar.red`).
        - For an instruction that is added: a theorem `calm_…` of one line and a case
          in `parks_exec`; for one a group executes, also a theorem for its `accept`
          and a case in `calm_accept`.
        - Astra's review (2026-12-03): no finding on `Instructions.orderly`, on the
          coverage of the programs, or on the definitions. Taken: "whose step
          completes it" again without "or reports the undefined behaviour"; two stale
          passages of the design document about barriers; "every run" made "every
          state a run reaches"; that an arrival is here one at `bar` or
          `barrier.cluster` and not at an `mbarrier` object, and that `Parks` is a
          bound; `thread_calm` asked every form to be calm where the form at hand is
          enough; comments of two lemmas and of the test.
- [ ] Left of the coverage pass (with Astra's review of the five additions, 2026-12-03;
      after the lock since 2026-12-04, but for the layout of the stack, which is said in
      `Trust`, and the two points on barriers, which are outside this version):
      - of clusters, after the minimal part: the scope `.cluster`, `.multicast`, and
        the address instructions (`mapa`, `cvta`);
      - `ld` and `st` that name a synchronization (instruction work: the field is there);
      - `alloca` of 0 bytes (the device returns the stack pointer; not defined here);
        the type `.u32` of the stack instructions;
      - the stack of a callee can be anywhere in the local window, also above the
        stack pointer of its caller, as the frame variables of a call can: the model
        has more layouts than the device, which puts it below. A layout abstraction;
        to say so in `Trust` with the placement of frames;
      - known from before, and seen again with the new forms (Astra, P2): two warps at
        `bar.arrive` and at `bar.sync` on one barrier, the spec's own example of a
        producer and a consumer, have no meaning here because both are aligned forms at
        different instructions (`Interp.arrived`); and an aligned barrier that a thread
        exited without coming to is undefined behaviour here, where "barriers
        exclusively waiting on arrivals from exited threads are always released"
        (9.7.14.7). Both are for the unaligned `barrier` forms as the device has them;
      - valid forms that decode as not defined: an aligned barrier under a guard, a
        component of a vector register as destination of `bar.red.popc`, `stacksave`
        and `alloca`;
      - `discard` of 128 bytes that lie in two regions next to each other is a fault
        here, as every access across two regions is (`Memory/Basic.lean`);
      - bytes without a value: done for shared memory on 2026-12-03 (the effect
        `forget`, for what `.ignore_oob` of a bulk copy leaves "indeterminate"; no
        instruction uses it yet). Local memory cannot have them: `Mem.free` does not
        take the addresses of a freed region off the list, and the effect refuses a
        memory whose regions come and go;
        Astra's review found that `mbarrier.init` could then not be executed on such
        bytes (it looked at them with a load): it asks only that they are there now. An
        empty span is nothing. Noted for the instruction: `.ignore_oob` also goes with
        `.relaxed` and `.b128`, where the trace needs the strong operation of 16 bytes
        kept beside the bytes that are indeterminate;
      - laws for the steps of the new instructions.
- [ ] Review, then lock: steps 3 and 4 of the lock list at the head of this section
