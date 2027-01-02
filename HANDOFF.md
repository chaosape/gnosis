# Gnosis handoff

## Current plan

**Start with [V08 and C06](docs/roadmap.md#next-priority-for-v08-and-c06).**
Read the [system review](docs/system-review.md) and reproduce the
allocation refusal case. The first proof should connect scalar output
and reports to the handle rules for the current argument view. The
unrestricted implication from `ServiceTrace.Complete` to `Schedule.Legal`
is false. Preserve the distinct roles of argument probes and handles.
Keep application claims and their proofs in Gnosis. Leave reviewed
utility inputs unchanged unless a human approves them.

Preserve the A and B gates in the [review index](docs/review-milestones.md#review-index).
Run `make check-all` from this directory with the utilities checkout
alongside it.

**Runtime dependencies for [C05-C06](docs/roadmap.md#9-connect-compiler-and-runtime).**
Run `make copy test-streams`. Read
[the file execution guarantee](docs/byte-windows.md#starting-from-the-file).
The program proof is in Gnosis. Lean checks the general bridge to file
execution with modeled buffer and byte services. [PhysicalWitness](verifier/Verifier/PhysicalWitness.lean)
now supplies a disjoint layout for accepted schedules. Free preserves
other readable ranges. [Schedule.checkedRegistry](verifier/Verifier/RegistryBytes.lean)
tracks the link and token bytes from a null head back to a null head.
[Schedule.checkedLifetime](verifier/Verifier/RegistryLifetime.lean)
also rules out orphan registry headers in the model.
[Receipt.lifetime](verifier/Verifier/Release.lean) carries this through
the R execution claims and the emitted file. Keep both interpretations
of the claims, especially for implications.
[Unlink](verifier/Verifier/Unlink.lean) executes the same instruction list
used to emit the runtime free function. Native refinement still needs
the connection from emitted C and its pointer lifetimes to this model.
[IntegerModel](compiler/Compiler/IntegerModel.lean)
checks scalar arithmetic. LLVM and native conformance remain open.

**Program reasoning and language.** Read [proof sessions](docs/proof-sessions.md).
Use `gnosis-replay` for release checks and `gnosis-prove` for direct
R or SL certificates. [Retry and countdown](docs/protocol-loops.md#two-programs-under-one-contract)
share one contract. The same wc proof now accepts reordered reader
declarations and nested branches in the read dispatch. An optional
[R invariant](docs/byte-scans.md#supplying-a-reader-invariant) covers
the reader flags. Generalizing the surrounding loop check comes after
reply coverage. For
[device bindings](docs/logical-apis.md#finite-api-bindings), distinguish
finite provider simulation from external conformance. The
[program link](docs/logical-apis.md#check-a-program-against-a-device)
checks selected schedules and all finite paths of established loops
against one device or [several independent devices](docs/logical-apis.md#compose-independent-devices).
Use [application proof exports](docs/proof-sessions.md#export-an-application-proof-section)
to replay the R part of a memory or execution claim. The generated
section names the selected premises. Program replay still needs the
actual reviewed inputs and implementation to check those facts.
For the decoded file alone, export `gnosis-replay --file-proof` and
[check the certificate](docs/proof-sessions.md#standalone-file-certificates)
with `gnosis-file-check`. Use the independently reviewed spec. Only
the selected section is covered. Use
[`--file-proof --loops` and `--loops`](docs/proof-sessions.md#replay-a-loop-from-ir)
to check arbitrary finite paths. Use `--compare OTHER_IR --using OTHER_CERT`
for different frame invariants under one loop specification.
[Scan replay](docs/proof-sessions.md#replay-a-buffered-reader-from-ir)
uses `--file-proof --scan` and `--scan` for the empty argument paths.
Start at [Reader.Checked.guarantee](verifier/Verifier/FileReader.lean).
Preserve the supplied R invariant, nonvacuous scan premise, linear
frames and cleanup. [CLI replay](docs/proof-sessions.md#check-argument-dependent-scans)
checks all flag sets on concrete representatives or a requested vector
with the same certificate. Read [Commands.replacement](verifier/Verifier/ReaderReplacement.lean).
[Driver replay](docs/proof-sessions.md#check-a-complete-scan-driver)
already covers all in-range arguments and repeated operands with ML
and compiler proofs. Read [Driver.guarantee](verifier/Verifier/ReleaseDriver.lean)
and [replacement](verifier/Verifier/DriverReplacement.lean). Preserve
the same diagnostic position and keep the refusal-only regression.
After whole-driver inclusion, bring parser and operand induction to
independent file replay. Add
[`--api` groups](docs/proof-sessions.md#check-service-paths-against-device-theories)
for the device paths. For eligible copy protocols, the file theorem
also covers completed interactions and continuations in the modeled
buffer registry. Native conformance remains open. Interactive R and SL
[rewriting](docs/proof-sessions.md#rewrite-using-equality) produces
trees for the existing logic checker.
Use [views](examples/views/) for straight-line memory calls in common ML.
[Emit](examples/emit/) checks a loop under a [mixed schedule](docs/memory.md#mixing-memory-and-streams)
with a heap counter and stream replies. Run `make test-heap` to build
both and check the [heap ABI](docs/memory.md#checked-heap-lowering).
The proof covers ordered effects, cleanup and results through decoded
IR at proved cases. Unlisted inputs and native refinement remain open.

**Related work in [V02c and V06-V08](docs/roadmap.md#language-first).**
Run `make buffers`. Read [the four-file client](docs/buffer-workflow.md)
and [entry safety](docs/entry-safety.md). Start from
[Verified.returns_iff and Verified.safety](verifier/Verifier/BufferWorkflow.lean).
Every legal return of this client has no live buffer. The required
executions include failure and retry. Repeated refusals may still
prevent termination.

[FiniteControl](verifier/Verifier/FiniteControl.lean) now checks
block and guard obligations. [ControlSafety](verifier/Verifier/ControlSafety.lean)
checks their connections in R. [FiniteService](verifier/Verifier/FiniteService.lean)
covers all replies to supported requests. [Retry](verifier/Tests/Safety.lean)
no longer needs manual local proofs. The general entry theorem and
interpreter link remain in Lean.

Keep application claims and derivations in [Gnosis](docs/linked-proofs.md).
Lean justifies the checker, reusable rules and bridges. The sibling
utilities contain the actual link proofs. Both builds require R replay.
[Symbolic paths](docs/symbolic-paths.md) now connect the option
loop exit to the reader and the entire stdin driver. Start with
[Emitted.pathClaims](verifier/Verifier/ScanWorkflow.lean) and
[Paths.Holds](verifier/Verifier/ScanPaths.lean). The [ordered fold](docs/stream-fold.md)
adds repeated blocks with independent schedules. Read `Emitted.foldClaims`
and [Fold.Holds](verifier/Verifier/FoldProof.lean). Run `make pairs` to
build the binary counter. Its successful parse requires a nonempty
operand list. Preserve the refusal and skipped-operand regressions.
[Command exits](docs/cli-exits.md) cover all non-admitted argument
vectors in range and all combinations of byte output replies. Run
`make retry` for [finite protocol induction](docs/protocol-loops.md).
The application supplies the graph, reply policy, invariant rows and
R proof. Read `Holds.answers` and [Verified.loopBuild](verifier/Verifier/NamedTarget.lean). Run
`make refusals` for a logical event count, modular arithmetic,
linked helper calls and one-buffer release. Run `make tallies` for
[independent counts](docs/protocol-loops.md#compare-counts-at-a-join)
and ownership across retries. Run `make frames` for the
[framed helper proof](docs/helper-contracts.md). Read `Holds.service`,
`Holds.framed` and `Helpers.exported`. The helper proof covers arbitrary
distinct live handles. Run `make relay drain` for
[successive calls and reads](docs/helper-input.md). Read
`Helpers.Linked.atCalls`, `Pool.effect` and `Helpers.Updates.read`.
Run `make copy` for [byte windows and conservation](docs/byte-windows.md).
Read `replayWindows`, `Conserves`, `Executions.replayed` and
`WindowAdapter.refinement`. A supply selects the observed byte. The same
SL path drives the byte comparison and the executable registry.
`Verified.loopBuild` also transfers each supplied script and exit code
to the interpreter of the emitted file. See [C02](docs/roadmap.md#9-connect-compiler-and-runtime)
for the current compiler boundary.
[Verified.arguments](verifier/Verifier/CommandArguments.lean)
covers the named operand slots and the adapter's parser reads.
[Adapter.refinement](verifier/Verifier/RuntimeArguments.lean) proves
a trace result for the two programs in [Runtime](runtime/README.md#argument-adapter)
and checks their C rendering. Native execution is still assumed.
Use the client's .proof for the connections. Keep CLI policy in .spec,
command declarations in .impl and function or loop selection in .bind.

[Statement.coveredEntry](verifier/Verifier/StatementCoverage.lean)
covers all linked cat and wc functions. The recursive SL statement query
checks lexical mutation, early returns, loops, call frames and all 18
pure operators. [Operator agreement](verifier/Verifier/OperatorAgreement.lean)
excludes malformed rows. No external operator table is needed.

[Statement.WithEffects](verifier/Verifier/StatementEffects.lean)
links the consumed calls to an SL transition family. The
[transfer instance](verifier/Verifier/TransferEffects.lean) checks
buffer allocation, release, reads, byte loads and writes. It recovers
[linear ownership](verifier/Verifier/TransferOwnership.lean). The
[copy proof](verifier/Verifier/CopyCleanup.lean) covers every
compatible history after operand selection. The [scan proof](verifier/Verifier/ScanObservation.lean)
covers the reader loop given a live buffer. Both distinguish the
older protocols' negative errors from the adapter's -1. Run the
[transfer regressions](verifier/Tests/Transfers.lean) with `make check`.

[Argument access](docs/statement-execution.md#argument-access) now
checks argByte and argEquals. [Option lookup](verifier/Verifier/OptionLookup.lean)
agrees with [Cli.classify](verifier/Verifier/CliArguments.lean) on
checked tables. [Linked.parse](verifier/Verifier/OptionEntry.lean)
now connects the ML classifier, controller and loop to a single
exit with the cursor, option slots and argument reads. See
[scan parsing](verifier/Verifier/CliScan.lean) and the [copy link](verifier/Verifier/SelectorUniversal.lean).
Both utilities use [R libraries and execution claims](docs/reasoning-programs.md).
Start with [Initial](examples/initial/) for a program without a
specialized verifier. The clients derive their own conclusions from
checked input families. The program must give the same recorded
behavior on every extension of a specified argument prefix. Non-argv
replies are assumptions. Next connect general R service preconditions,
continuations and resource invariants. Keep program proofs in Gnosis.
The tree proof includes nested command exits and successful arrival
at the selected parser continuation. Arbitrary client behavior after
selection and native refinement remain open. [ServiceTrace.complete](verifier/Verifier/ServiceTrace.lean)
checks the argument, memory and output projections of one script
in SL. These services have independent states.

[Full quantified correspondence](docs/indexed-replay.md#full-correspondence)
is checked. Start at `Sequents.correspondence` in
[Sequents.lean](logic/Logic/Reasoning/Adequacy/Quantified/Sequents.lean).
The proof covers all 37 constructors in both modes. The R definition
binds the proof tree. Only signature declarations are supplied externally.
Use `Sequents.holds` and `derives_iff` when proving external results.
`Transfer` and `Derived` are external corollaries. The three closed
binder proofs in `Indexed.Binders` are internal R theorems.
`Sequents.checkR_iff` covers R proof tokens alone given a typed
sequent and a legal selection of signature declarations.

For `cat`, start with [CliCopy.Checked.successful](verifier/Verifier/SelectorUniversal.lean).
The submitted selection and run proofs apply to every successful
leaf invocation within the bounds, without an example argv.
It rechecks the copy contract on the combined program. The raw count
enters `gnosis_main`, which calls `gnosis_inputs`, `selectInputs`
and the bound `copyInputs`. The optional [invocation proof](libraries/cli/README.md#checking-a-selector)
checks the entire main trace for one successful selection and every
admitted copy session with canonical write errors. It can cover
all operand lists of that length after `--` if only the terminator
was read. Run `make test-utility-blocks` for both cases. See [Emitted.environmentGuarantee](verifier/Verifier/EnvironmentGuarantee.lean)
and [the proof boundary](docs/stream-copy.md#proof-boundary). The utility
imports the reviewed [stream history](libraries/streams/History.spec).
Build with `make linux-tools`, then `make check` in the sibling
`gnosis-linux-utilities` checkout. Its default build verifies the
program and compiles that AST. The separate replay command tests fixtures.

For every admitted finite session the composed source theorem covers
exact calls and status, descriptor cleanup, memory, write windows and
byte accounting. `Copied.allReturns` covers every return, even below
the sufficient fuel bound. `Emitted.entryAgreement` also compares the actual
entry path to successful interpreter execution for any supplied calls.
[Execution](libraries/Libraries/Execution.lean) checks all intermediate
states in SL. [Evaluation](libraries/Libraries/Evaluation.lean) threads
calls through nested operands and arguments. Lean checks every primitive
row against its environment. [Runs.exact](verifier/Verifier/StatementAgreement.lean)
covers the i32 stream fragment with tail returns and unit loop
continuations. The [audit](verifier/Tests/Axioms.lean) checks that
`Session.entryPath` avoids interpreter evaluation and that expression
steps still require the quoted SL queries.

The sibling `wc` utility uses [buffered scans](docs/byte-scans.md).
Run `make check-wc` there. Start at `Scan.Emitted.guarantee` in
[ScanWorkflow](verifier/Verifier/ScanWorkflow.lean). This proves counts
for the selected read loop using its four files. The path claim
composes the loop at stdin. The fold claim checks the driver, totals,
descriptor lifecycle, output failures and cleanup on nonempty inputs.
Both utilities declare commands in [Gnosis.Cli](libraries/cli/README.md).
See [Commands.impl](tests/integration/Commands.impl) for nested dispatch.
`Cli.Verified.emitted` ties the checked decision function and the scan
to the same program. `Cli.Verified.invoke_iff` and
`Cli.Invocation.accounting` cover the byte-string reference parser.
[Exits.Outcomes](verifier/Verifier/CliTreeProof.lean) checks early returns
and the rejected selection service. [Verified.arrival](verifier/Verifier/CommandWorkflow.lean)
recovers the linked parser frame for every admitted direct command.
[Verified.arguments](verifier/Verifier/CommandArguments.lean) recovers
operand ranges and byte lookup at this frame.
Keep compiler correctness and embedding correctness in Lean.

### Phase 1 regression guarantees

Read the [roadmap](docs/roadmap.md) and
[G4](docs/deepseek-plan.md#g4-build-the-first-program-and-its-proof).
Use `cat` as the reference application. [Session induction](docs/stream-copy.md#session-induction-in-r)
is checked in higher-order R. Read `Protocol.inductionProof`,
`Protocol.ground_iff`, then `Emitted.sourceGuaranteeR`. Each instance
now carries a [joint R proof](docs/stream-copy.md#joint-entry-proof-in-r).
Read `Joint.copyGoal`, `Joint.combined_iff` and `Emitted.combinedAgreement`.
[Uniform paths](docs/stream-copy.md#uniform-paths-and-induction) give
the same guarantee without choosing path tables. Read
`UniformCopy.combined_iff` and `Emitted.uniformAgreement`.
[SessionEntry.proof](verifier/Verifier/SessionEntry.lean) now binds the
session inside R. It connects the entire control path to memory,
descriptors and byte accounting. Lean checks local premises and the
link to the typed source. Read `SessionEntry.buffered` and preserve
the dependency audit in `verifier/Tests/Axioms.lean`.

[Write loop certificates](docs/stream-copy.md#write-loop-certificates)
check both recomputing the pending length and deriving the offset.
Read `WriteCertificate.Proof.laws` and `Guards.certify`. Outer loop
structure still comes from the library. The [prefix proof](docs/stream-copy.md#finite-prefixes-and-progress)
covers the sequential environment. A completed run is exactly a session.
Termination requires bounded input and responsive calls.

[Reviewed interfaces](docs/stream-copy.md#reviewed-interfaces) preserve
all exported stream contracts across fully checked replacements.
[Writer.Link.boundary](verifier/Verifier/WriterCaller.lean) checks the
inline client with an abstract borrowing writer. The standalone
[provider](verifier/Verifier/WriterModule.lean) and
[call site](verifier/Verifier/WriterCall.lean) are checked separately.
Handle 1 and the read loop's register roles are specific to this model.
See the [tests](verifier/Tests/Streams.lean) for both ML implementations.
[Writer.relink](verifier/Verifier/WriterReuse.lean) reuses the checked
client proof in memory for a replacement inline writer. The tests check
all three bindings and reject changed cleanup and mismatched writers.

G4 step 6 now covers [one imported service](docs/stream-copy.md#imported-writer).
Start with [Units.dispatch](verifier/Verifier/StreamUnits.lean).
The writer has [four files](libraries/streams/Writer.spec).
`Provider.correct` proves the parsed contract. `Linked.replacement`
checks every export after changing the provider, and `Linked.replay`
agrees with fresh checking. The CLI reruns both proofs. The separate
[Makefile test](tests/integration/imported-writer.sh) keeps the caller
object unchanged and checks both IR files. The sibling utility defaults
to the inline implementation.

Deferred compiler work is in [G5](docs/deepseek-plan.md#g5-generate-the-executable-from-the-checked-input).
[Dispatch.execution](compiler/Compiler/Dispatch.lean) covers the first
pass from embedded bodies to symbol lookup for every closed typed program.
[TargetContract](verifier/Verifier/MachineGuarantee.lean) now covers exact
requests and exit status through numbered blocks and finite local
frames. Read [Blocks.execution](compiler/Compiler/BlockAgreement.lean),
[Frames.execution](compiler/Compiler/Frames.lean) and
[the boundary with LLVM](docs/stream-copy.md#boundary-with-llvm).
Both `wc` entry proofs reach both target models.
Use `make test-utility-blocks` for exact call replay on the sibling
utility implementations. [Scalar.rendered](compiler/Compiler/ScalarFrame.lean)
covers each emitted scalar expression given a ready named frame.
[Scalar.correspondence](compiler/Compiler/ScalarAgreement.lean) preserves
the block temporary results through instruction selection.
[Scalar.ordered](compiler/Compiler/ScalarOrder.lean) proves independent
definition and type checks, even for unused results.
[Named.checked](compiler/Compiler/NamedAgreement.lean) proves whole-program
interaction tree equality for the module feeding the second printer.
[Named.safeEntry](compiler/Compiler/NamedSafety.lean) excludes faults
in that model under typed replies. It permits timeouts.
[Flat.printed](compiler/Compiler/FlatSafety.lean) connects exact LLVM
definitions to the checked control and frame layout.
[Flat.checked](compiler/Compiler/FlatSimulation.lean) gives two-way
execution agreement for every input of the right arity. Read
`Corresponds.complete`, `Flat.safeEntry` and `Verified.loopBuild`.
[FlatExecution](compiler/Compiler/FlatExecution.lean) uses independent
instruction dispatch and finite frames.
[IR.checked](compiler/Compiler/IRAgreement.lean) checks both directions
of completed trace agreement for the decoded subset. [ABI.linkage](verifier/Verifier/StreamABI.lean)
connects the service declarations to the C header. For eligible
protocols [Verified.included](verifier/Verifier/NamedTarget.lean)
checks completed file traces, legal prefixes between calls and the
existence of completed runs. Start with `Finished`, `Included` and
`Continuable` in [FileInclusion](verifier/Verifier/FileInclusion.lean)
and [FilePrefix](verifier/Verifier/FilePrefix.lean).
LLVM behavior, native object identity, Linux runtime refinement and
persistent proof reuse remain open.

For application proofs use [Gnosis](docs/stream-copy.md#which-proofs-belong-in-gnosis).
The two-module [Copy.proof](tests/integration/stream-client/Copy.proof)
supplies byte accounting and drainage without an application-specific
Lean proof. Finite loop protocols have a checked bridge. General
relational invariants and user-supplied call derivations remain open.

```sh
make check
make -C ../gnosis-linux-utilities check
```

Both checks passed, including the caller and provider dependency audit.
A separate build directory also passed `lake build` and
`lake build GnosisVerifier gnosis-workflow`. The new principal proofs
use only the allowed subset of `propext`, `Classical.choice` and
`Quot.sound`. Both imported writers passed all 14 recorded schedules,
native utility cases and fault tests with a temporary version of the
caller using the original utility spec and binding. Native testing does not establish trace refinement.

### Logical API checkpoint

Read [API adequacy](docs/api-adequacy.md) before continuing G4.
The working tree contains the following Lean-checked results.

- `Libraries.Api.Clauses` defines positive relational programs.
  `Api.adequate` and `Api.adequateMode` equate a finite evaluation
  with an SL derivation of a closed query, with or without cut.
  The proof covers mutually recursive calls. Use `Api.forward` to
  build a proof and `Api.inverse` to recover a run.
- `Libraries.Api.Services` supplies 18 slots including ten event
  forms, six recursive helpers, step and trace. The original direct
  allocation and draw proofs still build. The family now lives under
  `libraries/`. Use the generic theorem for new clauses.
- `Language.ApiHeap` proves that `Good` holds initially and survives
  every step. It includes unique heap keys. SL may choose any
  matching entry while the interpreter chooses the first.
- `ApiCorrespondence.step_iff` and `trace_iff` give both directions
  from a good starting state. `recoverStep` recovers typed hidden
  successors. `runWithFuel_SL` covers every interpreter API history.
- `Language.ApiReplay` proves exact replay for given typed events.
  `Verifier.VerifiedExecution.slTrace_iff` fixes the final state of an
  accepted case. This includes the allocator history.
- Independent families link without changing old queries. SL resource
  atoms have an exclusive map model. `ApiResources.frameTrace`
  checks the same passive frame throughout a trace. `Fits` reserves
  every future allocator ID. This model uses whole-service footprints
  and numeric keys. Shared names and finer permissions are open.

Reproduce with `lake build GnosisLibraries GnosisLanguage GnosisVerifier`
and `make check`. Both passed. A clean default `lake build` passed in
an isolated source copy. The library, language and verifier audits
print and enforce bounds. The forward proof uses `propext` and
`Quot.sound`. The final equivalences also use `Classical.choice`.

Start with the [working order](docs/roadmap.md#working-order).
**The propositional bridge is checked.** Read the
[proof map](docs/propositional-bridge.md). Higher-order R has closed
proofs of shared tensor with and without a bound. Both directions of
agreement with SL cover all 21 propositional rules in both modes.
The T04 grammar is an earlier, smaller checker. Preserve it.

The [quantified roadmap](docs/roadmap-quantified.md) separates
unbounded correspondence from height inversion, the binding invariant
and internal source elaboration. Keep the signature explicit.
`noUniformTable` explains why. A hidden cut can use a symbol absent
from the end sequent. Never populate the R declaration list with a
checker verdict or a prevalidated proof.

The `logic-check --quantified` command now accepts a finite signature
presentation. The interactive frontend is `gnosis-prove`. See G3 for the exact replay tests and G4 for the program tasks.

Use the live roadmap if it has advanced. Only the current section of this
handoff is needed to begin. The later proof history is for reference.

Gnosis uses Lean 4 to verify an independent linear specification logic
(SL). SL already has higher-order terms, predicate quantification,
nominal names, induction encodings, soundness, cut elimination and
a typed proof checker. Keep it working. Use the higher-order
intuitionistic reasoning logic (R19) to reason about SL contexts,
proofs and runs without writing Lean. Both kinds of definition will live in
[one specification](docs/two-level-logic.md#definitions-in-one-specification).

### Start a fresh session

1. Read [AGENTS.md](AGENTS.md), [the build loop](docs/roadmap.md#build-and-audit-loop)
   and the current task. Inspect local changes, including untracked
   files. Preserve previous work. Work from this checkout.
2. Read [higher-order R](docs/higher-reasoning.md) and the
   [quantified plan](docs/roadmap-quantified.md). Review the current
   Q results before extending the grammar.
3. Run `make check` from the root. Record the exact theorems, dependency
   bounds and next step.

### Checked results by task

1. The [Lean reference](docs/two-level-logic.md#first-reference-theorem)
   includes the shared tensor height bound in both modes.
2. R01 and R02 are checked in `logic/Logic/Reasoning/Syntax.lean`. They provide
   signature symbol identities and signatures, newest-first typed
   variables, weakening, typed terms and intuitionistic reasoning
   formulas. Its regressions and axiom bounds are in place.
3. R03 is checked in `logic/Logic/Reasoning/Renaming.lean`, with
   pointwise composition, lifting, terms, formula arguments and lists.
4. R04 is checked in `logic/Logic/Reasoning/Substitution.lean`. It gives
   capture-free term and formula substitution, binder opening and all
   composition, weakening and renaming interactions.
5. R05-R07 are checked in `Derivation.lean`, `Structure.lean` and
   `CutElimination.lean`. They give the full and free R judgments,
   context transport and syntax actions, simultaneous proof substitution,
   cut elimination and embedding between modes.
6. R08-R09 are checked in `Model.lean` and `Soundness.lean`. They give
   constant-domain Kripke semantics, persistence, semantic renaming,
   substitution and opening, independent soundness and consistency.
   The two-world test refutes excluded middle without using a decision
   procedure inside R.
7. R10 is checked in `Declarations/Syntax.lean`, `Expansion.lean`,
   `Semantics.lean` and `Checking.lean`. The ordered checker admits only
   nonrecursive calls to earlier data, proposition and resource definitions.
   Expansion commutes with renaming and substitution, preserves evaluation
   under an explicit table-agreement hypothesis, and rejects unresolved
   names and a reasoning proposition at the resource boundary. Recursive
   declaration admission remains closed and existing recursive SL
   definitions retain their own checkers. The separate non-kernel
   `Declarations.Specification` adapter exposes that unchanged existing check
   without adding it to the R kernel imports.
8. R11 is checked in `Declarations/Data.lean`, `DataInduction.lean`,
   `GeneratedDerivation.lean`, `GeneratedSoundness.lean`,
   `GeneratedCutElimination.lean` and `GeneratedExamples.lean`. Generated
   finite-tree induction is a separate extension: its soundness needs an
   explicit `DataRealization`, while ordinary R soundness is unchanged.
   Renaming, substitution, cut-preserving reduction, a natural-tree model,
   consistency in both modes and observations on motives beneath binders
   are checked.
9. R12 is checked in `Declarations/Recursion.lean`, `RecursionTheory.lean`,
   `RecursionEvaluation.lean`, `RecursionDerivation.lean`,
   `RecursionSoundness.lean`, `RecursionExamples.lean`,
   `ListRecursionExamples.lean`, `ListFunctionsExamples.lean`,
   `DataEquality.lean` and `RecursionBoundaries.lean`. It checks one
   structural recursive function with decreasing helper calls, total and
   unique evaluation, equation instances, conditional soundness and cut
   preservation. Addition, append, length and maximum have checked equations.
   Append associativity is proved inside R. Executable order compares
   generated finite-tree values and is not a decision procedure for R
   propositions. Arbitrary mutual recursion remains outside this grammar.
10. R13 is checked in `Reasoning/BoundedProof.lean`. It tests annotated
    finite trees for identity, exchange and tensor right. The executable
    checker is independent of the positive height relation. Valid trees
    map to exact height derivations; invalid child contexts and dropped
    occurrences are rejected. Trees are selected for T01. Full rule
    coverage, two-way permutation correspondence and an internal R
    encoding remain later proof obligations.
11. R14 is checked in `Reasoning/ScopedBinderTrial.lean`. It gives shallow
    raw terms and relations with free positions, named encoded binders and
    applications. Quotation commutes with opening for one encoded binder.
    Concrete tests show that opening replaces the bound occurrence of a
    sort while retaining an older free occurrence of the same sort.
    Nested encoded binders remain outside the trial.
12. R15 is checked in `Reasoning/ScopeHistoryTrial.lean`. It gives an
    ordered shared declaration history, strict-prefix substitution tests,
    checked binding contexts with unique keys, and split branches whose
    full histories agree. Later references to earlier names are accepted.
    An earlier substitution using a later name is rejected at the exact
    support premise. Local absence from a selected binding list is kept
    separate from global nominal freshness. No R inference rule is added.
13. R16 is checked in `Reasoning/UnifiedDataModel.lean`. One model
    interprets natural-number and list constructors and addition, append,
    length, maximum-combination and maximum on `Nat` and `List Nat`.
    Closed quotation agrees with evaluation for arbitrary inputs, four
    representative computations are checked, and ordinary R consistency
    is preserved. This is for ordinary R only. The model does not
    supply a joint R12 equation realization.
14. R17 is recorded in `docs/reasoning-trial-review.md`. It records the
    finite grammars, added rule constructors, rejected alternatives,
    independence bounds and standard models. It selects annotated finite
    trees for T01. T01 fixes the interface boundaries in
    `docs/tensor-interface.md`. T02 and T03 supply typed data, quotation,
    evaluation and the context operations needed by the tensor proof.
15. T03.3, T03.4, T03a and T03b are checked. `Declarations/JointRecursion.lean`
    defines finite joint families with one rank, disjoint function
    symbols, one shared data realization and one realization per
    equation family. `JointDerives` has transport, renaming,
    substitution, independent soundness, free substitution, cut
    elimination, embedding and conditional consistency.
    `PermutationJoint.lean` packages eight definitions and the branch
    projection inversions. `ContextJoint.lean` adds append and length,
    packages ten definitions, proves common-prefix and common-suffix
    transport and block rotation inside R, and uses the same joint
    induction for all of them. `EvidenceJoint.lean` extends the finite
    family to 16 definitions. `EvidenceSelection.lean` proves exact
    selection, residual permutation, membership transport, append
    decomposition and ordered partitions inside R. The Lean `Selection`
    results remain separate comparison targets. `EvidenceModel.lean`
    provides the common realization for the full family.
16. T04 verifies exact witness bounds in `ProofCheck/Bounds.lean`.
    R19 is independent of these first-order proofs. Its worked mutual
    induction and coinduction examples live in `Higher/Examples.lean`.
17. The closed R tensor proofs are in `Internal/Sharing.lean`. The
    independent bridge is in `Reasoning/Adequacy/Propositional/`.
18. `Reasoning/Adequacy/Quantified/` checks the mixed claim encoding,
    token replay and R obligations for typed certificates.

Do not restart SL, the earlier cut research or the parser.
The independent [Prover plan](prover/README.md)
reuses typed SL checking for external proof files.

## Project and scope

Gnosis is a formal verification toolkit guided by knowledge, freedom and power.
Lean 4 proves facts about Logic. Logic has its own formulas and proof rules.

| Component | Role |
| --- | --- |
| Logic | Logic, models, proofs and checking foundations; the only implemented component |
| Prover | Interactive construction and certificate export |
| Language | Future SML-like language with Hindley-Milner typing, recursion, mutable references and explicit memory management |
| Verifier | Future program verifier using Logic |
| Compiler | Future verified compiler to LLVM IR |
| Runtime | Future runtime implementing logical APIs |

Keep components independent. Language allows aliases; do not add linear types or
ownership restrictions to simplify verification. Allocation identity is separate
from addresses and typed views. Clang and LLVM's backend are initially unverified.

## What is already checked

Do not restart the initial propositional fragment. The development now includes
multiplicatives, additives, exponentials, typed higher-order terms, term and
predicate quantifiers, shared nominal histories, generic quantification
(`nabla`), equality/freshness and encoded positive inductive families.

The combined core has independent resource soundness, consistency and cut
elimination using Girard-style reducibility candidates. Inductive definitions
use predicate quantification. Old positive-calculus proofs translate into
cut-free core proofs. Source elaboration and positivity checking are checked.

Combined algebraic soundness and completeness give both equivalences below.

```text
Valid h g c <-> Provable h g c
Valid h g c <-> CutFree h g c
```

Model laws do not assume derivability. Completeness uses a canonical model
without soundness or cut elimination; only its cut-free corollary uses cut.
Dependency audits check this separation. Principal combined results use
`propext` and `Quot.sound`; some countermodels also use `Classical.choice`.

Important limits:

- Completeness covers the stated generalized algebraic models, not the earlier
  full pointwise resource models. Some older model classes are proved incomplete.
- Algebraic induction proves leastness against formula-denoted invariants only.
- The mathematical cut theorem proves existence. A separate algorithm
  returns a checked cut-free certificate. All orders of innermost cut
  elimination terminate. Termination of the guarded sweep without
  search remains open.
- Full reverse proof transport to the old positive calculus remains open.
- The specification parser is deferred. The logic is not declared finished.

## Latest architectural decisions

The user decided that **Language's operational semantics will be defined inside
Logic**, replacing the earlier plan to define it separately in Lean. Lean
must justify the generic machinery, its interpretation and the verification
and compiler proofs. Concrete implementations still need refinement proofs.

Logical APIs will be the common interface for memory, streams, files, sockets,
threads, synchronization, networks and devices such as GPUs. Verifier reasons
about their internal models; Compiler lowers calls through a specified ABI;
Runtime supplies implementations. Adding an API must not add kernel rules or
unproved axioms.

The proposed `Step : State -> Event -> State -> o` framework uses multisets of
linear facts. Transitions are not ordinary entailments. Separate asynchronous
submission, completion, cancellation and ownership transfer. Verify every
permitted execution, not one successful schedule. Start with sequential
consistency; safety does not imply fairness, termination or liveness.

Runtime behavior must refine its model. Label implementations as verified,
isolated/enforced or assumed conformant. All API/concurrency mechanisms are
unimplemented proposals, outside the current Logic milestone.

## Historical notes

Everything below records earlier stages of the specification calculus.
Earlier priorities, branch states and references to pending work apply
only to those stages. Use the [roadmap](docs/roadmap.md) for current
priorities and `git status --short --branch` for the working tree.

### Repository and pending work at the earlier handoff

- Local path: `/home/chaosape/Repos/gnosis`
- Public remote: <https://github.com/chaosape/gnosis>
- Branch: `main`, tracking `origin/main`
- Last commit: `9ecc649` (`Initialize Gnosis formal verification toolkit`)
- That commit is pushed. The architecture update is still uncommitted.
- Modified files: root README, `docs/architecture.md`, `docs/logic-design.md`,
  `docs/roadmap.md`, and READMEs for Language, Verifier, Compiler and Runtime.
- New untracked files: `docs/logical-apis.md` and this handoff.

Preserve these changes. A fresh GitHub clone lacks them; transfer the working
tree or arrange a commit/push. The subsequent conservativity investigation also
adds `docs/conservativity.md`, `Deep/ConservativityBoundary.lean`, its root import,
regression examples and axiom/dependency audits. These changes are uncommitted.
The latest full `make check` passed after the unrestricted-candidate work:
1426 build jobs, regressions, CLI tests and axiom/dependency audits. Of the
15 new candidate theorems, eight use no axioms and seven use only `propext`
and `Quot.sound`. The earlier nine boundary audits still pass. ASCII,
whitespace and local-link checks passed.

### Earlier starting point

Read [AGENTS.md](AGENTS.md) and the [roadmap](docs/roadmap.md) first. Older
documents describe earlier fragments, not always the newest core. Read
[combined completeness](docs/combined-algebraic-completeness.md) for exact
theorem limits and [logical APIs](docs/logical-apis.md) for the new design.

The main combined code is under:

```text
logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/
```

Start with `Derivation.lean`, `Soundness.lean`, `CutElimination.lean` and
`Algebraic/`. For legacy proof transport, inspect `Induction/Family/Deep/`,
especially `Syntax.lean`, `Rules.lean` and `Transport.lean`.

Separate unresolved research task: full conservativity. Does a core proof of a translated
old sequent imply an old-calculus proof? Read [the investigation](docs/conservativity.md).
Nine boundary theorems are now checked: a cut-free translated proof can use a
predicate invariant and an instantiated premise outside the literal translation
image. That example also has a direct old proof. It does not refute conservativity.
The old induction rule already allows arbitrary old-language invariants; deriving
it in the new core proves only forward transport. Unrestricted reverse transport
still needs an argument controlling arbitrary quantified invariants, or a
separating sequent. Neither has been established. The old represented-candidate
model does not already interpret every new invariant, and existing completeness
does not settle the question. No partial reverse theorem is assumed in the code.
The subsequent attempt adds `Positive/Phase/Unrestricted.lean` and
`UnrestrictedFamily.lean`. It checks the enlarged structural candidate domain,
fixed-point equations for actual signed families, reflection of candidate
membership into old proofs, and identity for constant families. General identity
membership and a sound interpretation of the entire quantified calculus in this
old proof model are still missing. These are candidate lemmas, not a theorem
translating arbitrary quantified proofs. Read the new section of the investigation
before continuing; do not repeat the literal-image counterexample as the new work.
The user has now selected the implementation order in `docs/roadmap.md`.
Complete beta/eta term checking is finished. `HigherOrder.BetaEta` supplies
compatible reduction, capture-safe binder pruning, strong normalization,
local confluence, confluence and a total executable normalizer. The checker
`checkBetaEta` accepts exactly `Convert`; false means no conversion exists.
Its 67 public theorem audits include exact axiom bounds and a transitive
separation check. Principal results use `propext`, `Classical.choice` and
`Quot.sound`, matching the existing term layer. The semantic bridge is
separate in `BetaEtaSoundness`. This result concerns term normalization.
Eliminating cuts from proof trees requires its own proof.

The latest `make check` passed after this increment: 1444 build jobs,
regressions, CLI tests and all axiom/dependency audits. Source and documentation
remain uncommitted. Preserve the earlier architecture and conservativity work.

The next increment completed full typed certificates. `Quantified.Certificate`
now covers all 37 core rule constructors with executable `Tree.check`,
`Tree.sound`, `complete` and `accepted_iff`. Finite fact, freshness, conflict
and instance certificates have soundness and coverage too. `Tree.hasCut`
inspects cuts; accepted free-mode trees have none. `Tree.valid` links
acceptance to the existing resource soundness theorem in a separate module.

The interface is intrinsically typed: indices fix the sequent and history.
It carries no arbitrary object proofs but does inherit syntax well-formedness
conditions. There is no checked decoder for untyped external data yet.
See [the exact boundary](docs/quantified-certificates.md).

At this stage `Tree.cutFreeExists` proved existence using core cut and
coverage. The later `Tree.eliminateCuts` algorithm computes an accepted
cut-free certificate with the same sequent and history.
The 24 certificate theorem audits
separate executable data from object proofs, and checking/coverage from cut
and resource models. That certificate milestone passed all 1458 build jobs,
regressions, CLI tests and dependency audits. New runtime cases comprise
16 accepted and five rejected typed certificates. All work remains
uncommitted. The parser remains deferred. Conservativity remains
separate from this agreed implementation sequence.

The current executable increment checks transport for all 37 certificate
rules and all four principal term/predicate instantiations. `Principal` now
reduces sixteen root patterns, including exponential weakening/contraction.
`Focus` tracks one occurrence through exchange and context splitting;
`Producer` and `Consumer` implement nonprincipal commutations, including
binder crossings and generic/pure-theory side contexts. Equal formulas at
different positions remain distinct. `Reusable` only weakens/contracts
contexts accepted by the existing box/pure-test check.

`Reduction` traverses trees and performs bounded passes. Successful
`Tree.eliminateCutsWithin` output is accepted, cut-free and has the same sequent
and history. The former `oneL`/`oneL` boundary example now terminates.
The former principal generic-block and pure-fact boundary cases now terminate.
`Generic` composes selected block bodies in one shared fresh history.
`FactSplice`, `PureConsumer` and `PureCut` compose finite evidence in fact,
contradiction and rewrite prefixes and handle pure weakening/contraction.
A factR producer's linear resources are consumed once, even during contraction.
Sixteen new declaration bounds and a transitive separation audit cover this
increment, with five generic and ten pure-cut runtime cases. Duplicate-fact
splicing is checked by position.

Producer rewriting now computes term congruence, exposes connectives even
inside captured predicate replacements, and pushes rewriting through right
introductions and nonprincipal left rules. Scope crossings preserve the
shared history. Equality/freshness producers transform finite evidence and
consume any factR resource proof once. Implication emits an argument cut;
its result must still be processed by the runner.

`IdentityExpansion` exposes one layer of every deep formula's identity with
checked acceptance and no cuts. `rewriteStep` expands only an identity
immediately under rewriting. Both `rewriteProducerBoundary` and
`rewrittenIdentityBoundary` now terminate; their direct cut-free proofs remain.
New tests cover 22 cut elimination cases, 13 identity-expansion shapes and
cut-free stability.

Residual testing found and fixed factR/promotion with a producer context of
`[one]`. `Tree.factorFactResource` retains that resource proof once outside
the consumer and passes only closed evidence inward. The runner also stops
once cut-free: `reduceCutFree`, `reduceAdd` and `reduceStable` prove literal
preservation, composition of bounded runs and stability with extra fuel.
A sweep itself can introduce cuts; its structural termination is not eventual
success of repeated sweeps.

Next: characterize residual cuts and prove progress of the actual strategy,
then prove that for every accepted `p` some finite `fuel` satisfies
`(p.reduce fuel).val.hasCut = false`. Fallback branches remain; do not infer
exhaustive progress from the listed cases or the passing tests. A fuel-free
runner requires a justified termination argument. Impredicative substitution
can increase formula size. This is now the main proof obligation, not another
syntax feature or a parser.
The candidate existence argument is in `Prop`; it does not compute output.
Do not use choice to pretend it does or assume formula size decreases under
impredicative substitution. Termination of every reduction sequence remains separate.

The commuting increment adds fourteen declaration bounds and a transitive
separation audit. They exclude object proofs, cut theorems, coverage and
resource semantics. Its runtime cases cover sixteen producer transformations
and nineteen consumer/exponential transformations, including duplicate
occurrences and a mixed box/fact contraction. See
[the exact status](docs/quantified-certificates.md).

Validation of the preceding shared-name and pure-fact increment: `lake build Logic`
and focused Lean regressions passed. `make check` passed all 1494 build jobs,
full regressions, CLI tests and axiom/dependency audits with warnings treated
as errors in test and audit files. The sixteen new audited declarations use
only the existing Lean axioms: four use none, one uses `propext`, and eleven
use `propext`, `Classical.choice` and `Quot.sound`. No project axiom or assumed
cut elimination result was added. `make ascii` and `git diff --check` passed.
All work remains local and uncommitted; preserve prior changes.

Latest validation, producer rewriting and runner stability: `lake build
Logic` and focused Lean regressions passed. `make check` passed all 1506
build jobs, full regressions, CLI tests and axiom/dependency audits. The
24 new audited declarations use only `propext`, `Classical.choice` and
`Quot.sound`; two need only `propext` and `Quot.sound`. The transitive audit
excludes object proofs, cut theorems, coverage, candidates and resource models.
`make ascii` and `git diff --check` passed. No project axiom, unchecked proof,
new toolchain or build configuration was introduced. Changes remain local.

## Latest increment: exact runner termination contract

`Certificate/Termination.lean` defines `Next q p` as the guarded actual sweep
and `Terminates p` as a finite fuel witness for cut-free `reduce` output.
It proves `Terminates p <-> Acc Next p`. Acceptance survives each step, and
the global accepted-input success goal is equivalent to well-foundedness of
`AcceptedNext`. No theorem proves that global well-foundedness yet.

The bounded API succeeds exactly when the input is accepted and the bounded
run is cut-free. Successful returned data is literally stable under extra
fuel. A rejected raw certificate has a proved infinite self-loop; the API
rejects it immediately. An impredicative self-instantiation regression passes
acceptance and bounded cut elimination. That runtime example is not a kernel
proof of eventual success for every accepted input.

Next prove progress and accepted-input accessibility for this actual strategy.
The main missing proof is a certificate-specific candidate argument, with
arbitrary admissible predicate families, substitution and constructor adequacy.
Existing continuation candidates forget the proof tree and cannot discharge
this goal merely by providing cut-free existence. Do not present the new
equivalence as completion of the termination milestone.

Latest validation, termination/API contracts: the focused Termination build,
`lake build Logic`, and `make check` passed. The full build had 1508 jobs;
regressions, CLI tests and all axiom/dependency audits passed. The sixteen
new theorem bounds allow only `propext`, `Classical.choice` and `Quot.sound`.
Their transitive audit excludes object proofs, cut theorems, candidates,
coverage and resource models. `make ascii` and `git diff --check` passed.
No project axiom or build configuration was added. Changes remain uncommitted.

## Latest increment: computational candidate reflection

`Certificate/Candidates.lean` keeps actual proof trees at a fixed history and
formula. Consumer tests must themselves terminate; their cuts with candidate
members must terminate too. Saturation of a terminating seed stays terminating.
Arbitrary intersections, including the pole-bounded empty intersection, and
identity membership in every candidate are checked. Accepted cut-free trees
supply concrete seeds. `terminatingCandidate` contains precisely the accepted
terminating inputs; this definition does not prove universal termination.

`IdentityTermination.lean` checks identity-cut equations. The runner now erases
identity cuts before traversing their premises. This prevents the identity test
from first rewriting a cut-free premise into one containing cuts. Preservation
is checked, and all prior regressions remain required.

`CandidateElimination.lean` runs without fuel on accessible accepted trees
and on candidate members. It proves agreement with a finite bounded run,
uniqueness relative to all successful bounded runs, and independence of the
candidate witness. It uses standard Lean `Acc.recOn'`, with its checked compiler
translation to recursion. It does not choose output from object cut existence.

Reduction compatibility and world transport are now checked. Captured
substitution for the formula interpretation and full adequacy remain open.
The identity case and reflection are checked; do not report the whole fundamental
lemma as done. Prove that every accepted input is a candidate member before
claiming an unconditional executable cut eliminator. A generic Girard closure law
is not implied by the name `Saturated`.

Latest validation for computational candidate reflection: focused module
builds and regressions, `lake build Logic`, and `make check` passed. The
full build completed 1514 jobs, followed by regressions, CLI tests and all
dependency audits. The 34 new audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`. Their transitive dependencies exclude
object proofs, old candidates, object cut, coverage and resource models.
`make ascii` and `git diff --check` passed. Changes remain local; preserve
all earlier uncommitted work. No build configuration or toolchain changed.

## Earlier work on reduction compatibility

At this stage the open goal was total executable cut elimination. See the
current snapshot below for the subsequent solution and the separate open
question about sweeps alone.

The strategy changed: evaluate a cut's producer, then consumer, before root
interaction. `SweepStability` proves every cut-free tree is a literal fixed
point. Rewrite exposure is demanded by a cut. Recursive exposure beneath nested
rewrites fixes an accepted exact self-loop discovered in this revision.
`RewriteDemand.nestedTerminates` checks that concrete repair.

`CutEvaluation` proves that sweeping a producer preserves and reflects whole-cut
termination; sweeping a consumer does so when the producer terminates. Whole-cut
termination reflects to both premises. `CandidateReduction` derives actual
forward reduction and accepted backwards expansion for arbitrary saturated
candidates and tests. Membership is invariant under any bounded accepted run.
No new closure axioms were added. Identity-cut termination equivalences remain
valid; literal one-step identity erasure now needs a cut-free premise.

All 26 unary and four binary non-cut constructors now preserve termination.
Their membership results target the maximal candidate, not an interpreted
connective. `ImpredicativeIdentity.chainTerminates` proves termination for every
finite self-instantiation chain of polymorphic identity. It includes active
arguments and instantiation at a quantified type, but only that operator.

The former `TransportBoundary` counterexample used eager rewriting. It is now
a repaired regression: both inputs terminate in one sweep and that sweep
commutes for this example. Do not cite its old negative theorem names or infer
universal transport from its new positive example.

The remaining proof is the world-indexed formula interpretation, full captured
candidate substitution, and cut/interpreted-constructor adequacy. See the
transport update below. No theorem places every accepted certificate
in the candidates. Do not use old object cut elimination or coverage to choose
an executable output, or assume arbitrary cuts terminate in a candidate field.

Validation: `make check` passed with 1532 build jobs, all regression and CLI
tests, and all dependency audits. The new suite includes six rewrite depths,
100 composed cuts and fuel-free evaluation at impredicative chain depth 24.
The 32 new audited declarations use at most `propext`, `Classical.choice` and
`Quot.sound`; their transitive graph excludes object proofs, old cut theorems,
old candidates, coverage and resource models. `make ascii` and
`git diff --check` passed. Preserve all prior uncommitted work. No build
configuration or toolchain changed.

## Interpreted connectives and certificate transport

At this stage the target for the guarded sweep was
`forall p, p.check = true -> Acc Next p`.
Do not report the new local rules as the full fundamental lemma.

New checked modules under `Certificate/`:

- `AdditiveCandidates`, `ImplicationCandidates`, `TensorCandidates` and
  `ExponentialCandidates` construct actual interpreted candidates over
  arbitrary saturated inputs. Their introduction and principal elimination
  tests are checked, including active premises and exponential contraction.
- `EvaluationContext` transports finite evaluation through the nested cuts
  and exchanges emitted by principal interaction. `ReusableTermination`
  handles executable reusable-context weakening and contraction.
- `QuantifierInteraction` proves all four principal sweep equations and
  exact termination equivalences for active quantified premises. The
  residual instantiates the cut-free body, not the original active body.
- `TransportInteraction` proves recursive consumer identity routing commutes
  with every legal world map (heterogeneous equality only handles context
  casts). `PureCut.pureStructuralCut` now recognizes a consumer identity
  after commuting, avoiding unnecessary producer-rewrite expansion.
- Fact and instance transport now handle the identity world map directly,
  and `IndexCast` proves that retyping along equal context and conclusion
  indices preserves checking, cuts, sweeping, bounded reduction and
  termination. Index casts still do not compare equality evidence.
  `TransportEvidence.identityPreservesEvidence` checks that the former
  freshness example is preserved literally. This removes the spurious
  history-map node but does not establish general identity or composition.

## Checked world transport

Step 1 of the executable cut elimination plan is complete. Start with
`Certificate/TransportLaws.lean`, `CandidateTransport.lean` and
`InstanceTransport.lean`. `Tree.Agrees` requires two accepted certificates
of the same indexed sequent with equal routing data. The data omit equality
evidence. Transport respects identity and composition after retyping.
`Tree.shape_transport` and `Tree.shape_sweep` imply matching guarded steps,
success at exactly the same fuel bounds, and equivalent termination.

`Saturated.push` saturates the image of an arbitrary candidate. Membership
and tests are preserved and reflected on transported inputs. For each of
the four eigenbody instances, use the corresponding `_iff` lemma to move
from the cut-free residual to the original instance. The next proof must
derive the target candidate of that original instance from the formula
interpretation. Keep the actual sweep independent of object cut and coverage.

The unresolved core work is the sequent fundamental lemma under reducible
assumption substitutions. Equality, rewriting, pure-fact cuts and the checked
generic block introduction and opened elimination test still need full
sequent membership in the closed formula interpretation.
Do not add a candidate field assuming the missing substitution theorem.
The new quantified equivalences isolate the obligation; they do not solve it.

Implementation detail: `Principal.reducePromotion` factors the existing
three exponential principal cases. This avoids Lean's equation-generator
heartbeat limit for the large dependent root matcher; no limit was disabled.
The helper preserves the old exponential cases and fallback. The existing
source/consumer evaluation strategy is unchanged except recursive identity
routing. All prior regressions remain required.

The new tests use interpreted connective candidates, reject promotion from
an arbitrary linear context, execute reusable contraction, and check active
premises in all four quantifier cases. Eighty-six new declarations have
explicit axiom bounds and a transitive dependency audit excluding object
proofs, old candidates, object cut, coverage and resource semantics.

Validation: `make check` passed (1552 build jobs, all regressions, CLI tests
and dependency audits). `make ascii` and `git diff --check` passed. The new
axiom bounds allow at most `propext`, `Classical.choice` and `Quot.sound`;
some declarations use none. No project axioms, unchecked proof shortcuts,
toolchain changes or build-configuration changes were introduced. All work
remains uncommitted; preserve the earlier local changes.

## Checked shared-name generic block pair

`Certificate.GenericCandidates` now closes the shared-name generic block
introduction and elimination pair. `Candidates.blockIntro` places a checked
`blockR` premise into the saturated block candidate. `Candidates.blockLeftTest`
proves that every terminating continuation tested against the opened body is
a test against `blockL` for the saturated block candidate.

The result uses arbitrary saturated inputs, side contexts and continuations.
Its proof follows the real reducer by reducing the `blockR` premise and the
`blockL` continuation, then proving termination of their principal
interaction. Supporting exchange, split, closure and routing lemmas preserve
the exact shared history and sequent. The module adds no rule or axiom and does
not prove full sequent adequacy or global sweep termination.

A concrete shared-name unit regression checks candidate membership for
`blockL`, termination of the resulting cut and bounded cut elimination through
the actual reducer. The focused module, regression, full Logic build and
complete axiom file pass. Root `make check` passed with 1,614 build jobs, all
regressions, CLI tests and the complete axiom report. The axiom file reports
180 bounds. The new
declarations use only `propext`, `Classical.choice` and `Quot.sound`, with a
transitive dependency audit excluding object proofs, cut theorems, old
candidates, certificate coverage and resource models.

## Closed generic formula interpretation

`Certificate.ClosedGenericCandidates` connects the shared-name generic block
pair to the actual closed formula interpretation. It proves that extending
the closed assignment by a fresh nominal still acts as the identity on the
opened body. `closedCandidate_nabla` identifies the closed interpretation of
`.nabla` with the saturated block candidate over the closed opened body.
`closed_blockIntro` places every member premise of `blockR` in that candidate.
`closed_blockLeftTest` turns every terminating one-step continuation test
against the opened body into a `blockL` test of the closed candidate.

The proofs cover arbitrary shared-name side contexts and continuations. They
use the existing block proof plus exact candidate and assignment retyping, so
they introduce no rule, axiom, candidate field or reducer step. Regressions
check the candidate equality, introduction membership, elimination test and
termination of a concrete shared-name cut at the empty closed history. This
closes the closed-interpretation wrapper for generic introduction and one-step
opened elimination tests. It does not establish full sequent membership,
arbitrary assumption contexts, general rewriting or total executable
cut elimination.

## Closed ordinary connective interpretation

`Certificate.ClosedConnectiveCandidates` proves that the closed formula
interpretation agrees exactly with the checked candidates for `one`, `**`,
`-o`, `&`, `+` and `!`. The proofs use the assignment cast through the formula
constructor and the existing saturated-candidate retyping laws. They add no
candidate field, inference rule or reducer case.

The module transports the unit, tensor, implication, additive and exponential
introduction rules to the closed interpretation. It also transports every
principal elimination test, including both additive projections, both
disjunction branches, the three exponential tests and reusable contraction.
Semantic premises remain explicit: implication introductions require a
`FunctionBody`, tensor tests require a `TensorTest`, and exponential tests
require terminating premises or a `TwoUseTest`. The wrappers do not derive those
premises from arbitrary assumptions or prove full contextual sequent adequacy.
Regressions check the tensor candidate identity, unit and tensor introduction,
the unit elimination test and closed exponential introduction.

## Quantified tests and fixed equality facts

`Certificate.UniversalCandidates` checks both universal quantified
elimination tests through the transported eigenbody candidate.
`Certificate.ExistentialCandidates` checks both existential tests while
keeping a per-witness consumer-test family as an explicit hypothesis. The
latter does not derive that family from the formula interpretation. Both
modules follow the actual reduction order and use the checked principal
termination equations. They do not prove captured candidate substitution or
full sequent adequacy.

`Certificate.FixedCandidates` proves that membership in a cut-free candidate
is equivalent to acceptance plus finite runner termination. It covers `facts`
and `factR` for the fixed equality and freshness leaves.
`Certificate.ClosedFixedCandidates` proves that the closed equality and
freshness candidates are respective retypings of the semantic pure-fact
candidate, and derives membership of checked `facts` evidence and `factR`
resources in the actual history-indexed closed formula interpretation.

`Certificate.PureFactCandidates` adds a semantic candidate for one pure fact.
Its seeds are checked `facts` evidence and `factR` evidence whose resource
belongs to the saturated unit candidate. It proves that these seeds terminate
and belong to the candidate. `factLeftTest` follows the actual reducer to
prove that `factL` is an elimination test of this semantic candidate, covering
both seed forms. `ClosedPureFactCandidates.closedCandidate_fact` identifies
the closed equality and freshness formula candidates with the corresponding
semantic candidates after the closed assignment cast.
`ClosedPureFactCandidates.closed_factLeftTest` proves that `factL` is an
elimination test of the actual closed formula interpretation.

`Certificate.PureFactContraction` defines `FactTwoUseTest` and proves
`factContractTest`. The test keeps two arbitrary members of the semantic fact
candidate as an explicit premise. Finite evidence supplies both uses. A
`factR` seed consumes its unit resource once and duplicates only the checked
evidence, following the actual pure-contraction reducer.
`ClosedPureFactCandidates.closed_factContractTest` carries the result to the
actual closed equality and freshness interpretation. The later
`FactTermination` theorem covers arbitrary accepted terminating producers
and consumers at these cut formulas.

`Certificate.AbsurdCandidates` proves the full constructor-adequacy law for
`absurdFacts`. Every accepting conflict certificate belongs to every saturated
candidate, with an arbitrary linear suffix and arbitrary conclusion. The
supporting induction covers every constructor of the checked consumer
traversal. It handles binder weakening, transported conflict evidence and the
exact resulting context casts. The final theorem reduces a terminating consumer and
uses the actual cut sweep to return to the original cut. This closes
the explicit-contradiction constructor.

## Additive zero constructor adequacy

`Certificate.ZeroConsume` supplies the operational proof for the additive-zero
left rule. `Tree.zeroConsumeInactive` proves that consuming an accepted
cut-free producer from a `zeroL` rule leaves an inactive skeleton. Its
tree-indexed proof covers every constructor, including binder transport,
pure facts, generic blocks, rewriting and structural cuts.
`Tree.zeroL_cutTerminates` proves that if an accepted consumer terminates
under the actual runner, then the cut with a `zeroL` producer also terminates.
The proof follows the real evaluation order and conditionally removes the
inactive final cut. It does not assume global sweep termination.

`Certificate.NullaryCandidates` interprets additive `zero` as the saturated
intersection of all saturated candidates. It also proves
`Candidates.Saturated.zeroLeftMember`: the cut-free `zeroL` producer belongs
to every saturated candidate. This general statement separates admissibility
of the rule from the interpretation of the zero formula.
`Certificate.ClosedNullaryCandidates` identifies this candidate with the
actual closed interpretation of `.fixed .zero` and transports the membership
wrapper. These results close the local semantic and operational account for
both nullary operators. They do not establish full sequent adequacy, arbitrary
assumption-context membership or executable cut elimination.

## Historical snapshot of executable cut elimination

Total executable cut elimination is checked for accepted quantified
certificates. Start with [the algorithm and proof](docs/quantified-certificates.md#total-executable-cut-elimination)
and [Total.lean](logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/Total.lean).
Use `Tree.tryEliminateCuts` on typed full trees. It rejects exactly when
the checker rejects. `Tree.eliminateCuts` takes an acceptance proof.
Both return a checked free tree with the same history, context and goal.

`Witness.eliminate` visits each original premise first. At a cut,
`Witness.join` tries one sweep and one search key per round. Search can
be extremely slow. `Witness.treeRoundTrip` and `trialComplete` cover every
certificate. `Witness.ready` uses checker soundness on the two cut-free
premises, mathematical cut admissibility and coverage to prove search
termination. `Tree.cutTotalAgreement` gives a finite replay of the result.
No fuel, candidate membership or accessibility argument is required at the
public interface. The dependency audit separates this bridge from the
executable code and its preservation proofs.

[InnermostTotal.lean](logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InnermostTotal.lean)
proves that every sequence of `Innermost.Reduces` steps terminates.
Choose any cut in `p` with two accepted cut-free premises. Replace it by
the entire `Tree.cutTotal` result to get `q`. Each step removes one cut.
`Innermost.maximalRun` proves exact length and literal agreement with
`Tree.eliminateCuts` for every maximal run from accepted input.
`Run.confluent` joins any two prefixes. The contraction regression in
`InnermostTests` shows why the count proof cannot apply to individual
sweeps. One sweep can replace one cut with two.

Proof checking accepts valid full certificates with cuts. No particular
proof order is required. [Eager inversion](docs/quantified-certificates.md#optional-eager-inversion)
is an optional transformation. `Tree.checkEager` checks the whole tree.
`Tree.invertThrough` arranges the proof through a given number of choices
per branch. `Tree.eagerWithin` returns only fully eager results. The
finite-depth theorem allows a different output at each depth. Existence
of a single fully eager proof for every derivable sequent remains open.
Neither this result nor a proof of sweep termination is required to check
certificates.

The work below concerns the original sweep strategy. A proof of its
termination would allow removal of exhaustive search. The parser is deferred.

The typed quantified certificate library covers all 37 core rule constructors.
Its checker soundness, coverage, transport, principal reductions, nonprincipal
commuting reductions, pure-fact cuts, rewriting, bounded runner, exact
termination contract and fixed-history candidate reflection are checked.

The history-indexed formula interpretation is checked over arbitrary
admissible predicate parameters. Captured term substitution, predicate
renaming, replacement-parameter generation and `interpretation_replace`
through every formula constructor and binder are checked. The related
dependency audit excludes object derivations, cut theorems,
old candidates, certificate coverage and resource models. These declarations
use only `propext`, `Classical.choice` and `Quot.sound`.

`ClosedQuantifierCandidates` now proves the exact closed `.all` and `.ex`
term candidate identities. `closedTermInstance` identifies explicit closed
term substitution with closed interpretation after instantiation, retaining
the exact formula cast. The module carries the term introductions and the
universal and existential test wrappers to the actual closed interpretation.
Universal tests retain the checked transported instance candidate, and
existential tests retain their per-witness testing family. These are
constructor wrappers, not full assumption-context membership.
`closedPredicateBody` supplies the formal-parameter interpretation.
`closedCandidate_allPred`, `closed_allPredIntro` and `closed_allPredTest`
close the exact universal-predicate identity, introduction and elimination
test. For existential predicates, `closedPredicateParameter` exposes each
arbitrary admissible parameter candidate, `closedCandidate_exPred` proves
the exact saturated existential identity, and `closed_exPredIntro` checks
every syntactic-witness introduction. `closed_exPredTest` is proved from
an explicit test family for every parameter; formula-only witness tests do
not imply that family. At replacement-generated parameters,
`closed_replacementParameter_candidate` recovers the closed formula
candidate and `closed_replacementPredicateTest` transfers the formula test.
This does not cover other admissible parameters. `terminatingParameter` is an
admissible parameter whose
candidate is the maximal terminating candidate. The arbitrary parameter
representation remains separate from syntactic formula witnesses.
`tests_of_terminatingCandidate` reduces any saturated parameter candidate to the
maximal terminating candidate. `closed_exPredTest_maximal` then removes the
parameter carrier from the test family and leaves only witness formulas.
`closed_exPredTest_of_terminatingCut` exposes the remaining premise as termination
of cuts between terminating producers and terminating witness consumers.
Instantiating a terminating predicate consumer preserves termination. The
terminating-producer cut-closure theorem is still open.

The immediate open obligation is the remaining constructor adequacy for the
fixed-history candidates under reducible assumption substitutions. The
closed shared-name generic introduction and one-step opened elimination test,
the closed ordinary connective introductions and principal tests, and all four
quantified elimination-test forms are checked. The closed equality and
freshness candidates are identified with the semantic pure-fact candidate,
their `facts` and `factR` introduction shapes belong to the actual closed
interpretation, and `factL` is a checked elimination test of that candidate.
Contraction is checked against the semantic and closed candidates for every
accepted, terminating continuation. The two cuts generated by contraction
use closed fact evidence. `ClosedValueCuts.cutTerminates` covers both.
Remaining work includes deriving the existential per-witness tests from the
formula interpretation, arbitrary reusable pure-fact assumption
contexts, arbitrary rewriting and
integration of every checked rule into full sequent membership. Constructor
adequacy must imply membership of every accepted certificate in its formula
interpretation.

Start with `CostElimination.lean` and `CostProgress.lean` in the quantified
`Certificate` directory. `Cost.MELL.accessible` covers arbitrary nested
cuts, all four quantifiers and open contraction when only multiplicative
and exponential rules occur and all promotion captures are boxed.
`Cost.fundamental` gives finite cost on all typed inputs. The proof of
descent is more restricted. In `CostTests`, `mask` refutes strict descent
through one disjunction branch, and `exposeBox` refutes nonincrease under
rewriting. `CostBranches.lean` proves that the new cuts in `mask` are
individually smaller. `Cost.accessible_iff_noObstruction` isolates failure
of that test with separately terminating operands. `Cost.LocalRoute`
handles exchange, `withR`, nonprincipal `plusL`, application, contraction
and dereliction. Extend it to the other routes and combine the local
comparison with structural descent for ordinary commuting steps. [Checked scope](docs/quantified-certificates.md#executable-cut-elimination-with-reusable-boxes)

Use `acceptedAccessible_iff_residualCuts` in
`Certificate/ResidualCuts.lean`. It reduces the global theorem to cuts with
two accepted cut-free operands outside both quantified fragments.
Three producer heads remain. They are
`lolliR`, `promote` and `rewrite`. A pending stack of rewrites must reach
`lolliR` or identity outside the unit and fact plans. `RewriteBound.lean`
proves the other cases decrease weighted height, even when exposure of
`factR` creates a live unit cut. Consumer size ignores exchanges.

`UnitTermination.lean` and `FactTermination.lean` prove termination
of any single cut at `one`, equality or freshness when both operands are
accepted and terminating. Both files prove `member_iff` for every
saturated candidate at these formulas. `OpenFactResource.lean` proves the
contextual `factR` rules. These theorems leave the types of subsequent
cuts into the producer's own captures unrestricted.

`EvidenceTermination.lean` handles every checked `facts` producer
against an accepted terminating consumer. `OpenEvidence.lean` proves
generator validity for evidence and identity at a fact. `OpenFunctions.lean`
proves application with substitutions into captures before the call and
after the continuation receives its result. It requires a valid body, a
permitted argument member and a continuation satisfying `Receives`.

A later cut can now fill a capture introduced by an earlier open supplier.
`CaptureSubstitution.lean` proves that contraction and weakening preserve
the same contextual validity assumed for their premises. This covers boxes
and pure facts. `CapturePromotion.lean` proves promotion under the same
schedules. At reusable inputs the supported cut-free shapes are identity, a
legal promotion and pure-prefix evidence. The result candidate may have
arbitrary observers.

Read `UnitIdentityCriterion.lean` before attempting the open identity case.
For the candidate of accepted terminating proofs, asserting contextual
validity of `one |- one` at every history would already give the global
theorem below. Instead, construct a witness that each open supplier can
take further substitutions into its captures. `identitySubstitution` uses
such a witness for the first supplied proof, regardless of its outer rule.
General function bodies, promoted suppliers and the remaining rewrites
still need a construction. [Detailed proof boundary](docs/quantified-certificates.md#substituting-into-the-captures-of-an-open-proof)

The accepted-input accessibility target is

```text
forall p, p.check = true -> Acc Next p
```

for the actual guarded sweep. This question remains open even with the
total algorithm above. Full conservativity and termination under arbitrary
proof reductions remain separate open investigations. Do not report
cut-free existence, local principal reductions or bounded regression success
as those stronger theorems.

With eager inversion, `make check` passed the 1,792-job Lake build,
Lean regressions, CLI tests and axiom audit. The 529-entry audit for
candidates and executable transformations includes the generic innermost
and inversion proofs. It excludes object cut, checker soundness and resource
models. The termination bridge and public API have 23 separate checks.
The principal results use `propext`, `Classical.choice` and `Quot.sound`. A temporary native build eliminated cuts from a
chain of 1,000 impredicative cuts and exercised search with sweeps disabled.
`opencode.json` is local editor configuration and is intentionally excluded
from version control.

## Working rules

- Standard English keyboard characters only: for example, write
  `A ** B`, `A -o B`, `A & B`, `A + B`, `!A` and `G |- C`.
- No `sorry`, `admit`, project axioms or assumptions of the desired theorem.
- Preserve the audited separation of syntax, semantics, soundness and cut.
- Add regressions in `logic/Tests/Regression.lean`; add `#print axioms` and
  checked dependency bounds in `logic/Tests/Axioms.lean` for principal results.
- Run `make check` from the root. Build changes also require a clean Lake build.
  Keep pinned Lean `leanprover/lean4:v4.37.1`; do not edit generated `.lake/` files.
- Report exact checked statements and limits. An example is not a general
  theorem. The user wants sustained proof work, not feature scaffolding.

```sh
cd /home/chaosape/Repos/gnosis
git status --short --branch
make check
```

Prior Codex session: `01a29f77-e2fd-7782-b775-884fd5b6c97b`.
