# The protocol of a unit

**Version 18** (2026-12-11).

How one unit of work on the instruction set is done, from the row of the work list
(`docs/instructions.md`) to the merge. Every unit follows it, and its pull request names
the version it followed.

The principle: whoever writes a definition does not decide that it is right. What a
script can check, a script checks (the gate, `scripts/gate.py`). The one judgment a
script cannot make, whether the definition says what the spec says, has a fixed form
(the review, section 5) and a fixed limit (the stop rules, section 6).

## 1. Roles

| Role | Does | Who |
|---|---|---|
| Implementer | writes the unit in a worktree of its own, runs the gate, opens the pull request, answers the findings that are accepted | a fresh Claude session for each unit |
| Reviewer | reads the section of the spec against the diff, without running anything; every finding with a witness | Astra (`codex exec -s read-only`), a model of another family |
| Merger | starts the unit, judges the findings, runs the gate of `main` on the merged tree, merges, keeps the work list | the session that runs the loop |
| User | decides on a change to the core and on a revision of this protocol; reads the status | |

The reviewer sees the section of the spec and the diff, and not the reasoning of the
implementer. The implementer does not see the review prompt's answers of other units.
Which Claude model implements is fixed for a run of units and written into the pull
request. The first four units were implemented by Claude Fable 5.2; from `not` (9.7.9.4)
on the implementer is Claude Opus 5.5, whose first unit came through the gate and the
review as the others did. A family of another kind (floating point, memory) is looked at
again when its first unit is in.

## 2. What a unit delivers

For its section, and for nothing else:

1. **The definition**: the instruction's file in `PTXLean/Instructions/`, with what the
   instruction set asks of every instruction (`Instructions/Common.lean`), and in
   `Instructions/Set.lean` one line in the table of the decoder (`entries`), in the place
   its section has, and one case in each function of a form. A new form also needs a
   case in `Instructions/Orderly.lean` (`parks_exec`, with its `calm_` lemma), and the
   file its import in `PTXLean/Instructions.lean` and its tests theirs in `Tests.lean`. Every form of the section is defined, or
   refused by name: `unsupported` with a reason that says which form and why. The header
   of the file has the table of what is defined and what is refused, and how each part
   was checked: against the device, or from the spec only.
2. **Tests** in `Tests/Instructions/`: for each form that is defined, examples of its
   result; for each rule of the decoder, an example that is accepted and one that is
   refused; an example for every finding of the review that was accepted.
3. **The device.** Where the test device can run the forms: the instruction in the
   fuzzer (`Harness/InstrFuzz.lean`: a generator, and one line in `simples`, whose name
   the manifest gives under `focus`), and a probe in `scripts/probes/` for what random
   programs do not reach (edges of the types, special values). The manifest has one
   `fuzz` pattern for each kind of form the random programs are to contain (each type,
   a guard, a constant as a source, a component of a vector register), so that the gate
   shows which forms were run and not only that the instruction was. Where the device differs
   from the spec: the form is refused, with the probe and an entry in
   `docs/deviations.md`. That does not stop the unit.
4. **The feature rows** (`Instructions/Features.lean`): from which PTX version and on
   which targets each form is there, from the "PTX ISA Notes" and "Target ISA Notes" of
   the section. None, where the section says the instruction is there from PTX 1.0 on
   every target and a form names nothing but its type; the pull request then says so.
5. **The manifest** `units/SECTION.unit` and, where the sweep needs them, the marks
   `units/SECTION.marks` (`scripts/gate.py` and `scripts/sweep.py` say what they hold).
6. **Its row** of `docs/instructions.md`: the file, the state the unit claims (`done`, or
   `part` with what is done), and in the note how the unit was checked and what is
   refused. The merge is what makes the state true.

**Examples elsewhere that the unit makes false.** A unit that defines an instruction for
the first time can make an example in the tests of another unit false: one that said the
instruction is not defined. The unit corrects such an example, and only that, and names
the file under `corrects` in its manifest. The gate lists these files, and the merger and
the reviewer read the change.

**Marks elsewhere that the unit makes stale.** A unit that claims forms another unit
left open can leave a mark of that unit with nothing to cover: a `COARSE` mark for forms
"not defined yet" that are now decided. The sweep of that unit then fails on the mark.
The unit removes such a line from the marks of the other unit. The gate lists these files,
and the merger and the reviewer read the change.

**Forms near another unit's that the unit now refuses.** The sweep of a unit also tries
forms near its own, and some of them are decided by the decoder of another unit: the
sweep of integer `add` tries `add.u32.cc`, which the decoder of `add.cc` decides. A unit
that follows the spec where `ptxas` takes more (the order of two modifiers, say) refuses
such a form, and the sweep of the other unit then finds a disagreement it has no mark
for. The unit adds a line of the kind `STRICTER` for it to the marks of the other unit,
with the reason and the section whose syntax it follows. That is all a unit does to the
marks of another: it removes lines and adds `STRICTER` lines, and changes none; a
`STRICTER` line can only cover a form that the model refuses. The gate lists these files
too. Since the gate of a unit runs the sweep of that unit alone, the unit runs the sweep
of each finished unit with the same opcode once before its pull request
(`scripts/sweep.py SECTION --marks units/SECTION.marks`).

Not asked of a unit: laws of its steps for proofs about kernels
(`Instructions/Steps.lean`). They are written when a kernel needs them.

**What a group shares.** The first unit of a group writes what the group can share into
a file of its own and names it under `shares` in its manifest. A later unit of the group
may change that file; the gate lists the change, and the merger and the reviewer read it,
because it reaches every instruction that uses the file.

A unit **closes in part** where its section is too large: it names the part it defines,
refuses the rest by name, sets its row to `part` with what is done, and adds a row for
what is left.

## 3. The steps

1. **Start** (merger). A session in a worktree of its own, on a branch of its own (the
   app names it after the unit), prepared with `scripts/worktree.sh`. The implementer
   gets the brief of section 7 and the number of the section.
2. **Implement** (implementer). Read the section (`scripts/spec.py text SECTION`) and
   the forms it gives (`scripts/spec.py forms SECTION`), then write what section 2 lists.
3. **Gate** (implementer). `scripts/gate.py SECTION --closing`, until every gate is ok.
   Three failed runs of the whole gate with no progress between them: stop, and say so.
4. **Pull request** (implementer). Against `main`, with the template filled in. It is
   the record of the unit: the diff, the output of the gate, and the findings of the
   review with what became of them. Nothing waits on CI, which runs on `main` after a
   merge.
5. **Review** (merger asks, reviewer answers). The prompt of section 5, with the section
   of the spec and the diff. The merger judges each finding: a witness is reproduced, by
   evaluation or on the device, before it is accepted.
6. **Rework** (implementer). For each accepted finding a correction and a test. Then the
   gate again. At most two rounds of review (section 6). Before a merge of the unit alone
   the implementer merges `main` into the branch, if `main` has moved, and runs the gate
   once more; a unit that goes into a stack does not (step 7).
7. **Merge** (merger). The merge pass of `main`'s gate, run in the worktree of the unit:
   `python3 MAIN/scripts/gate.py SECTION --merge`. It asks that the tree is committed
   and contains `main`, runs the gates of the unit and then the rest of the full check,
   on the one build the worktree has. If it is ok, the pull request is merged, and the
   main worktree takes the build (`scripts/worktree.sh --take-build PATH`). The tree
   that passed is the tree `main` gets, so nothing is checked again after the merge. The
   row is then `done`.

   Several units that are reviewed and wait for the merge are merged as a stack, and the
   merger puts the stack together. A unit does not merge another unit's branch, and need
   not merge `main` again after its review. The merger makes an integration branch
   (`claude/stack-N`) in a worktree of its own, from `main` or from the tip of a stack
   that is still in its pass, and merges the branch of each unit into it, one merge commit
   for a unit, in the order it chooses (`scripts/stack/integrate.sh`); `main` is merged
   last, if it has moved. The conflicts are in the shared files, where every unit adds to
   the same lists: each is resolved by keeping what both sides added
   (`scripts/stack/resolve.py`, which prints every resolution; the merger reads them, and
   resolves by hand what it leaves and what it put in the wrong order). Nothing of a unit
   is changed in a merge but the shared lines both sides wrote and the counts that follow
   from the merged tables. Each merge commit is compared line by line with what its unit
   added (`scripts/stack/audit.py`). Then one build of the branch, under the cap.

   The merger opens a pull request for the integration branch and runs
   `python3 MAIN/scripts/gate.py --stack S1=REF1,S2=REF2,...` in its worktree
   (`scripts/stack/pass.sh`), where the REF of a unit is its merge commit and that of the
   last unit is the tip: gate 1 of each unit on what its merge added to the one before it,
   gates 2 to 6 of each unit on the tree, and the full check once. If it is ok, the pull
   request of the integration branch is merged, which brings the heads of the units' pull
   requests into `main`, and those close as merged. If it fails for a reason that is a
   unit's, the stack is cut below that unit: the units before it are merged as a shorter
   stack, and the others wait. Nothing is pushed to `main` while a pass runs: the tree
   that passed is the tree `main` gets.
8. **After the merge.** CI runs on the push to `main`: the build, the lock and the
   axioms on another machine. If it fails, the merge is reverted or corrected at once,
   before another unit is merged.

Units of one group run beside each other only after the first of the group, which
writes what the group shares, is merged.

## 4. The gates

`scripts/gate.py` has the exact rules; this is what each one is for.

| | Gate | Fails when |
|---|---|---|
| 1 | scope | the unit changes a protected file (the core, the lock, the gate, CI, this protocol), a file of another unit, or a row of the work list that is not its own |
| 2 | examples | the libraries do not build, or an example of the unit's tests is false when evaluated |
| 3 | build | the build fails under the memory cap, a proof is left open, an import crosses a boundary, or a constant rests on an axiom that is not standard |
| 4 | lock | a definition of the core differs from `core.lock` |
| 5 | sweep | the decoder and `ptxas` differ on a form of the spec or one near it, unmarked; a form of the spec is not PTX for the decoder; with `--closing`, a form of the spec is still "not defined yet" |
| 6 | device | a random program differs between the model and the GPU, the programs do not contain the instruction, a probe fails, or recorded results are not reproduced |
| 7 | full | anything the repository checks fails on the tree of the pull request, which contains `main` |

Three things keep the gate from being worked around:

* **The gate that counts is that of `main`**, run by the merger on the tree of the pull
  request, as the merge pass. Gate 1 fails if the unit changed the gate.
* **The sweep is not written for the instruction.** Its forms come from the syntax
  blocks of the spec, its operands and the forms near them from fixed rules, and the
  verdict from `ptxas`. A modifier the implementer forgot shows as a form that is "not
  defined yet" or "not PTX for the decoder".
* **A mark is read.** Every line of a marks file has a reason, the reviewer is asked
  whether it is true, and a mark that covers nothing is an error.

What the gate does not show, so that nobody reads more into it:

* The sweep is about which forms are PTX, not about what they do.
* Its operands are atoms and lists of one register: registers, a constant, the
  complement of a predicate, the names of a variable, a device function and the kernel,
  a name with an offset, and a pair of a register and a predicate register (`d|p`). Operands with more structure (`call`, the matrices of `mma`)
  are covered by the hand-written cases of `scripts/probes/instructions.sh`.
* It asks one target and one version (`sm_120`, PTX 9.2). A form of a later version, or
  of a target the test device is not, is checked from the spec only.
* Gate 6 shows that the fuzzer's programs contain the instruction, not that they contain
  each of its forms. Which forms the device has run is what the header of the file and
  the probes say, and the reviewer is asked about it.
* The random programs compare the registers and the memory at the end. A guard is the
  core's: under a guard that does not hold, an instruction does nothing in the model
  whatever it is. So of a guard that does not hold, the random programs show that programs
  with the guarded instruction end alike in the model and on the device, and not that a
  guard was false in them. A unit claims that and no more.
* The random programs of a unit's gate favour the unit's generator (`focus`): the share
  of one instruction among the programs falls with every instruction the fuzzer gets.
  The even mix is run by the full check.
* A new instruction in the fuzzer changes the random programs of every seed. So a
  disagreement in gate 6 can come from another instruction than the unit's: it is still
  a disagreement, and it goes to the merger.

## 5. The review

One prompt for every unit. The merger fills in the three paths and nothing else.

```
You are the reviewer of one unit of PTXLean, a Lean 4 formalization of NVIDIA's PTX ISA
(versions 7.0 to 9.5), written from the specification. Read only; run nothing; edit
nothing.

The unit is section {SECTION} of the spec. Its text is in {SPEC_TEXT}. The change under
review is the diff in {DIFF}. The files of the repository are there to be read:
PTXLean/Instructions/Common.lean says what an instruction file consists of, and
docs/protocol.md what a unit has to deliver.

The project's rules for a definition: it follows the spec. Where ptxas accepts more than
the spec, it follows the spec; where ptxas accepts less than the text of the spec, it
follows ptxas and says invalid, and the header of the file says so; where the test device
does something else than the spec says, the form is not defined (unsupported) and
docs/deviations.md records it. What the
spec leaves undefined has no defined result; what it leaves unspecified is an answer of
the oracle. A guard is not the instruction's: the core skips an instruction whose guard
does not hold, and the random programs of the fuzzer compare the model and the device on
the state at the end of a program only.

Settled for the whole project, and not findings: where the spec does not fix the encoding
of a NaN result, the result is any NaN the oracle picks, also a signalling one (the model
says less than IEEE 754 there, on purpose); every guarded write to a component of a vector
register is refused (D1), the first component with the others, though the device keeps its
value; where the spec calls a result machine-dependent between two values, the oracle is
asked at each execution; the messages of the shared operand checks keep one wording.

Answer these questions in this order. For each, either findings or the words "No
findings".

1. Forms. Is there a form of the section's syntax (a modifier, a type, an operand
   shape) that the decoder neither accepts nor refuses by name?
2. Meaning. Is there an input for which the definition gives a result the section does
   not allow? Check each form that is defined against "Description", "Semantics" and
   "Notes", at the edges of its types.
3. Undefined and unspecified. Where the section says undefined, unspecified,
   unpredictable or implementation-specific: does the definition give a defined result
   there?
4. Versions and targets. Do the feature rows say what "PTX ISA Notes" and "Target ISA
   Notes" say?
5. Refusals. Is a form refused for a reason that is not true?
6. Claims. Does the header of the file, the row of the work list or the pull request
   claim a check (a test, a probe, a comparison with the device) that the diff does not
   contain?
7. Marks. Is the reason of a line of the marks file not true?

Every finding has:
- a grade: P1, a wrong meaning (the definition gives a result the spec does not allow,
  or a defined result where the spec gives none, or accepts what is not PTX); P2,
  something missing or a wrong claim; P3, wording;
- for P1 and P2 a witness: the instruction as PTX text, the inputs, what the definition
  gives, what the spec says, with the file and line of both.

Do not report style, naming or anything outside the unit. If you could not check
something, say which and why.
```

How the findings are judged:

* A finding is **accepted** when the merger has reproduced its witness: evaluated the
  definition on the inputs, or run the instruction on the device.
* A finding that is **not accepted** gets one line in the pull request saying why.
* Every accepted P1 and P2 becomes a test of the unit, so that from then on the gate
  holds it.
* A finding about the core, or about another unit, is not worked in the unit. It goes
  to the merger's list for the user.
* A finding that holds of the unit's model as well, because the unit copied it from
  there, is corrected in the model too: by the merger, on `main`. Otherwise every later
  unit copies it again.

## 6. Stop rules

* **Two rounds of review at most.** A unit is merged when the merge pass is ok and the
  last round has no accepted P1. Accepted P2 findings are worked in or, if they are
  about a form, the form is refused by name. If the second round still has an accepted
  P1, the unit is not merged as `done`: the forms concerned are refused by name, the row
  says so, and the merger reports it.
* **The core is not changed in a unit.** If an instruction cannot be defined on the core
  as it is, the unit stops for those forms: they are refused by name, the row gets the
  state `later` or a note, and the merger puts the question to the user. A change to the
  core is a decision of the user, with the lock written again (`docs/design.md`, 11).
* **A deviation of the device does not stop a unit.** The form is refused, with a probe
  and an entry in `docs/deviations.md`.
* **Three runs of the gate without progress stop the implementer**, who reports what
  fails instead of trying further.
* **Nothing is weakened to pass.** No test is deleted or loosened, no mark is added
  without a true reason, and no form is refused only because its definition is hard:
  the reason of a refusal names what the core or the device lacks.

## 7. The brief of the implementer

The merger gives this to the session that implements, with the section filled in.

```
You implement one unit of PTXLean: section {SECTION} of the PTX ISA spec, in this
worktree, on the branch it has. Follow docs/protocol.md, version 18. Run
scripts/worktree.sh first.

Read first: docs/protocol.md; the row of the section in docs/instructions.md;
PTXLean/Instructions/Common.lean and PTXLean/Instructions/Set.lean (what an instruction
file consists of and where it is put into the set); one finished file of the same kind
as a model, with its tests; and the section itself: scripts/spec.py text {SECTION} and
scripts/spec.py forms {SECTION}.

Deliver what section 2 of the protocol lists. Then run scripts/gate.py {SECTION}
--closing until every gate is ok, and open a pull request against main with the
template filled in.

Rules that are not negotiable:
- Do not change anything under PTXLean/Core, core.lock, the gate, CI or the protocol. If
  the instruction cannot be defined on the core as it is, refuse those forms by name and
  say so in the pull request.
- Every build is capped: systemd-run --user --scope -q -p MemoryMax=48G -p
  MemorySwapMax=0 lake build. Evaluate new examples with scripts/check-examples.sh
  before building them: a false `decide +kernel` can take all the memory there is.
- No well-founded recursion in a definition that a test checks with `decide +kernel`.
- Never run `lake update` or `lake exe cache get` in this worktree, and do not build the
  libraries over the reals.
- The GPU is shared. Run device programs only through the gate, which takes the lock, and
  a probe by hand only as `scripts/gpu.sh python3 scripts/probes/NAME.py`. Touch no other
  process on the machine.
- Follow the spec. Where ptxas accepts more than the spec, follow the spec and mark it.
  Where the device differs from the spec, refuse the form and record the deviation.
- Do not weaken a test or the gate to pass, and do not state a check you did not run.
  If the gate fails three times without progress, stop and report what fails.
- Do not merge the branch of another unit into yours: the merger puts the units of a
  stack together. If you find a deviation of the device, ask the merger for its number.

Your last message says: what is defined, what is refused and why, which forms were run
on the device and which are from the spec only, what the gate printed, and anything you
are unsure of.
```

## 8. Revising the protocol

* The protocol changes only between units, in a commit of its own that raises the
  version and adds a line below with the reason. A unit that has started finishes under
  the version it started with.
* A revision is planned after the first three units, which test the protocol more than
  the instructions.
* A change to the gate (`scripts/gate.py`, `scripts/sweep.py`, `scripts/spec.py`) is a
  revision of the protocol.

| Version | Date | What changed, and why |
|---|---|---|
| 1 | 2026-12-07 | The first version. |
| 2 | 2026-12-07 | After the first unit (9.7.1.2, `sub`), which could not pass gate 1 for reasons that were the gate's. The link to the spec that `worktree.sh` makes is ignored (`.gitignore`). A unit may correct an example about its own instruction in the tests of another unit, declared under `corrects`; `Tests/Instructions/Set.lean` is a shared file. Gate 2 builds the libraries before it evaluates examples, which a fresh worktree needs. The check of recorded results compares the files and no longer the output of `git status`, which is the same for a file that is not committed whatever is written to it. The sweep tries every form near those of the spec where the section is small, and a mark that covers nothing is no error where the forms were sampled. The row of a unit says `done` in the pull request, and the merge makes it so. The branch is named by the app. The review prompt states the rule for where `ptxas` is narrower than the spec, which the first review did not know and so reported. |
| 3 | 2026-12-07 | After the merge of the first unit. The decoder of the instruction set is a table with one line for an instruction, and each line brings its own proof that what it accepts is well typed; before, a unit added a case to one chain and to one proof about it, and that proof ran out of steps at about fifteen cases (the new decoder gives the same verdict as the old on 2.1 million candidates of the sweeps of all units). The sweep takes the model of the tree it is run in, so that the gate of `main` run on the tree of a pull request asks that tree's decoder; it had asked `main`'s. The full check runs the probes of the units that are merged. |
| 4 | 2026-12-07 | The merge of the first unit took about 95 minutes beside the review, of which 40 were spent waiting for CI and 30 on a second build and check of the merged tree. CI checks a part of what the merger's gate checks, without the assembler and the GPU, so a merge no longer waits for it: it runs on pushes to `main`, after the merge. The full check is run once, before the merge, on the tree of the pull request brought up to date with `main` (the merge pass, `gate.py SECTION --merge`), on the build the worktree already has; `main` then takes that build. |
| 5 | 2026-12-07 | After the second unit (9.7.9.1, `and`). A file a unit writes for its group is named under `shares`, and a later unit may change it: before, the scope gate refused that either way. The protocol names what a new form needs beside its cases in `Set.lean` (the case in `Orderly.lean`, the imports). One `fuzz` pattern for each kind of form, as the unit did of its own accord, so that the gate shows which forms the random programs ran. The sweep's operands have the complement of a predicate, the names of a variable, a device function and the kernel, and a name with an offset: `ptxas` takes several of these as a source and the spec does not, which the unit found by hand; integer `add` and `sub` had the same unrecorded, and have their marks now. |
| 6 | 2026-12-07 | After the first three units that ran side by side (`or`, `xor`, `not`). Gate 5 runs the hand-written assembler cases, to which every unit adds and which only the full check ran. The fuzzer chooses among its generators from a list with one line for an instruction (`simples`); it was a chain of thresholds that two units could only merge by hand. The random programs of a unit's gate favour the unit's generator (`focus` in the manifest, `INSTRFUZZ_FOCUS`): one pattern of `not` had 14 lines where the gate asks for 20, and with every further instruction each would have had fewer; the full check runs the even mix. `scripts/gpu.sh` takes the GPU lock for a probe run by hand, which the brief had promised and nothing did. A finding that holds of the model a unit copied is corrected in the model too: all four units of the group had one gap in their probe, copied from the first. The protocol and the review prompt say what random programs show of a guard that does not hold, which the reviewer questioned in three units. "No feature rows" is an answer. The implementer is Opus 5.5 from here on. |
| 7 | 2026-12-07 | The sweep has an operand for a pair, `d|p`. The unit of `lop3` (9.7.9.6) could not pass gate 5: its two forms with a boolean operation write a register and a predicate, the sweep gave every operand as one atom, and so it counted two forms of the spec as not PTX for the decoder, which a mark could only have covered with a false reason. The unit asked instead of marking. |
| 8 | 2026-12-07 | The sweep's operand lists. With the pair operand the two `.BoolOp` forms of `lop3` still counted as not PTX: they have six operands, the lists were sampled, and the sample changed one position at a time from a list of registers, while the form needs a constant in one place and a predicate in another. The first choice for an operand now follows the name the spec gives it (`immLut`, `p`, `q`), two positions are changed at once where that is not too many, and a section with few forms gets more lists for each (up to 4,000). The six merged units are ok with it, with five to eight times the operand lists they had. |
| 9 | 2026-12-08 | After the first units of the floating-point group. The review prompt names what is settled for the whole project, so that it is not raised as a finding in every unit: the reviewer raised the signalling NaN in each of eight floating-point reviews and the guarded write to the first component in six. Agreed by the user on 2026-12-08. Nothing a unit delivers changes. |
| 10 | 2026-12-08 | With ten reviewed units waiting, each merge pass took about 25 minutes and the queue four hours, while six units were implemented in under an hour. Units that wait are merged as a stack: every gate of every unit still runs, and the full check runs once for the stack and not once for each (`gate.py --stack`). Agreed by the user on 2026-12-08. |
| 11 | 2026-12-09 | After the unit of half-precision `sub` (9.7.4.2), whose decoder decides every `sub` that names a half type, so that the `COARSE` mark of integer `sub` for such forms covered nothing and the sweep of that merged unit failed. A unit may remove a line from the marks of another unit that it makes stale (and only remove); the gate lists the file. Two limits of the sweep were lifted the same day, each after a unit that could not pass for a reason that was the sweep's: lists with the sources of one type and each choice of the last operand (`set` with a Boolean operator), and a list of registers as an operand of a form with a vector size (`ld`) |
| 12 | 2026-12-10 | The stack was put together by its units, each merging the one before it and building: about 25 minutes for a link, one after the other, so that thirteen reviewed units waited behind a stack of eight. The merger now merges the units of a stack into one integration branch and builds once; a unit merges no other unit. For stack 9 that was ten minutes of merges and one build of half an hour for eight units, where the chain would have taken about three hours. The conflicts are all in the shared lists and are resolved by keeping both sides, with a script that prints what it did and an audit of every merge commit against what its unit added (`scripts/stack/`). The stack pass is as it was. Agreed by the user on 2026-12-10, as a trial that is written in here after it worked. |
| 13 | 2026-12-11 | The cap on a build is 48 GB, in the gate and in the brief; it was 24 GB. With 71 units in the set, a change to `Instructions/Set.lean` rebuilds every test module at once, and that build no longer fits in 24 GB: on 2026-12-10 the builds of several units and the first build of a stack were killed for memory with no false example among them, and went through on a second run or under 48 GB, each second run costing about 25 minutes. The cap is there to stop a false `decide +kernel` before it takes the machine, which 48 GB of 251 still does, also with five units building at once. An exit code of 137 or 143 still means: look for a false example first. |
| 14 | 2026-12-11 | After the unit of `add.cc` (9.7.2.1), which on a review finding refuses `.cc` after the type (`add.u32.cc`; `ptxas` takes it, the section writes `add.cc.type`). The sweep of the merged integer `add` tries those spellings as forms near its own and had no mark for them, so the full check of stack 12 failed; the gate of the unit, which runs its own sweep only, had passed. A unit may now add a line of the kind `STRICTER` to the marks of another unit (the gate allowed it to remove lines only, since version 11), the gate lists the file, and a unit runs the sweeps of the finished units with its opcode before its pull request. For stack 12 the merger added the line in the integration branch. |
| 15 | 2026-12-11 | After the first video unit (9.7.20.1.1) found that the reader of the spec took `vop` for the opcode of all its forms: the block writes `vop = { vadd, vsub, vabsdiff, vmin, vmax };` and the forms as `vop.dtype.atype.btype...`, so the sweep would have compared nothing of the real opcodes. `scripts/spec.py` now lets an opcode that the block defines stand for each of its members. The forms of the four video sections that write it so change (9.7.20.1.1, 9.7.20.1.2, 9.7.20.2.1, 9.7.20.2.3), those of no other section do. |
| 16 | 2026-12-11 | After the same unit, whose sweep failed for a reason that was the sweep's. `ptxas` expands a video instruction into built-in code and reports an operand it cannot take there (`vadd.u32.u32.u32 r, r, g+4`) as `ptxas <builtin>, line 40; fatal`, with a line number of that code. The sweep read every `line N` as a line of the file it had written, blamed candidate 40 of the chunk, took it out, ran again and blamed the next one: about 3,000 disagreements on lines `ptxas` takes. It now attributes a message only if it names the chunk's own file; a failure that names no line of the file is found by halving, as before, and keeps the message with its source (`in <builtin>`). The sweeps of 9.7.1.1 and 9.7.8.2 give what they gave. |
| 17 | 2026-12-11 | After the unit of `applypriority` (9.7.10.17), whose sweep could not pass for a reason that was the sweep's. The sweep's only constant was 1, and the section takes one constant only ("The only supported value for the size operand is 128"): `ptxas` and the decoder agreed on every candidate, all refused, so both forms of the spec counted as not PTX for the decoder, which only a `SPEC` mark covers, and that mark says the block is loose, which is false here. The manifest of a unit can name a constant (`constant = 128`, with the sentence of the section as a comment), and the sweep tries it wherever it tries 1 (`i:128` in `sweepmodel`). Only where the section takes no other constant: it is not a way to choose operands for a unit. Without the key the sweep is what it was (the candidates of `bfe` are the same, line for line). |
| 18 | 2026-12-11 | After the unit of `createpolicy` (9.7.10.21), whose sweep could not pass for a reason that was the sweep's. The sweep wrote every address in brackets with one item, and the syntax of `createpolicy.range.fabric` has two (`[aLe, aOff]`): the decoder, which follows the syntax, said `invalid` for every candidate, so the twelve forms counted as not PTX for the decoder, which only a `SPEC` mark covers, and that mark says the block is loose, which is false here. Where the syntax of a form writes an address with a comma in the brackets, the sweep now writes two registers there, of 64 bits and of 32 each (`m:T:U` in `sweepmodel`), and then one register and one variable alone. No finished unit has such an address, so their sweeps are what they were. |
