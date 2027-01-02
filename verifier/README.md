# Verifier

Start with the property the program must satisfy. Check which arguments,
initial resources, service replies, failures and returns the specification
includes. A proof checks the stated claims. An omitted refusal, read error
or partial write may leave a real behavior unspecified.

## Choose a tool

| Command | Input language | What success means |
| --- | --- | --- |
| `gnosis-workflow` | [ML](../language/README.md), specifications, typed bindings and proofs, or standalone R and API theories | The selected source obligations checked. Build modes can also emit IR |
| `gnosis-replay` | Review JSON, ML, proof and exact IR, or four memory files and IR | The supported source checks replay and the supplied IR matches the checked emission |
| `gnosis-file-check` | Specification, decoded LLVM subset and exported evidence | The selected section checks against that IR independently of the source implementation |
| `gnosis-verify` | [Scripted core invocation](../language/README.md#run-a-scripted-core-program), status and optional stdout | The individual run agrees with its expected result and cleanup |

Run commands from the repository root. `make tools` builds the tools.
All four accept `--help`. For a single logical sequent use the
[Prover](../prover/README.md).

## Verify a program

[Initial](../examples/initial/) writes the first byte of its last argument.
Its `.spec` defines three families of runs. A missing byte returns 1.
For the listed inputs starting with A, service acceptance returns 0
and refusal returns 2. The `.bind` attaches both conclusions to the
same entry. The `.impl` supplies the code. The `.proof` establishes
the three program facts and pairs two of them in R.

```sh
make tools
bin=.lake/build/bin
p=examples/initial/initial
work=$(mktemp -d)
"$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" > "$work/review.json"
"$bin/gnosis-workflow" --prove "$p.impl" "$p.spec" "$p.bind" "$p.proof" \
  --against "$work/review.json"
"$bin/gnosis-workflow" --build "$p.impl" "$p.spec" "$p.bind" "$p.proof" \
  "$work/initial.ll" --against "$work/review.json"
"$bin/gnosis-replay" "$work/review.json" "$p.impl" "$p.proof" "$work/initial.ll"
"$bin/gnosis-replay" --file-proof "$work/review.json" "$p.impl" "$p.proof" \
  "$work/initial.ll" > "$work/initial.cert"
"$bin/gnosis-file-check" --executions "$p.spec" "$work/initial.ll" "$work/initial.cert"
```

The last command prints `output = (accepted and refused)` and
`empty = missing`. Check that these names refer to the intended
cases. The example generates a fresh snapshot to illustrate the
format. In a release, compare against an independently approved
snapshot and review the imported files. Regenerating the baseline
during a build defeats that check.

## Accepted specifications and proofs

Each grammar has a separate parser. A namespace groups related declarations.
Use `bind CLAIM = FUNCTION : ARG -> RESULT` for an execution claim.
Multiple claims can select one function. Memory, scans, writers and
devices have their own binding constraints. A proof must discharge
the named conclusions of the corresponding specification.

| Contract family | Language and example | How to check |
| --- | --- | --- |
| R theory | [Definitions and theorem schemas](../libraries/reasoning/Flow.spec), [named proof terms](../libraries/reasoning/Flow.proof) | `--reason SPEC PROOF` |
| Entry executions | [Argument patterns, scheduled calls and status](../docs/reasoning-programs.md#write-an-execution-claim) with `establish` and `show` | `--prove` or `--build` |
| Protocol loops | [States, transitions, reply policy and loop induction](../docs/protocol-loops.md) | `make retry` or `make copy` |
| Reusable helper contracts | [Caller frames and abstract buffer handles](../docs/helper-contracts.md) | `make frames` |
| Buffer entry | [Resource invariants and partial correctness](../docs/buffer-workflow.md) | `make buffers` |
| Scan | [Counter definitions, read partitions, optional paths and operand induction](../docs/byte-scans.md) | `make pairs` |
| Copy | [Session predicates, linear judgments and byte accounting](../docs/stream-copy.md) | `--prove` or `--build`, with imports if needed |
| Heap | [Input cases, byte operations, results and cleanup](../docs/memory.md#checking-source-memory-functions) | `--memory IMPL SPEC BIND PROOF` with optional `--emit FILE.ll` or `--check FILE.ll` |
| Devices | [States, labeled steps, invariants and paths](../libraries/README.md#check-a-device-model) | `--api SPEC PROOF` or a bound provider check |

### Imports and exports

- For a program with a command declaration add `--cli IMPL SPEC BIND PROOF`.
  The executable declaration lives in ML. Its reviewed invocation policy
  belongs in the specification. See [Gnosis.Cli](../libraries/cli/README.md).
- Supply R libraries in dependency order with repeated `--lemmas SPEC PROOF`
  before `--against`. Copy interfaces can take repeated `--import FILE`
  after the review option. A [separate writer](../docs/stream-copy.md#imported-writer)
  uses `--writer` with its own files.
- Use [direct R export](../docs/reasoning-programs.md#define-and-reuse-lemmas)
  for a standalone R theorem. A program proof can also export a
  [section](../docs/proof-sessions.md#export-an-application-proof-section).
  Its program premises still require checking.
- For [portable evidence](../docs/proof-sessions.md#standalone-file-certificates),
  match the exported family to `--executions`, `--loops`, `--memory`,
  `--scan` or `--scan-cli`. The last mode takes optional `--argv`.
  [Driver replay](../docs/proof-sessions.md#check-a-complete-scan-driver)
  needs source and a review snapshot. Its existence guarantee for every
  bounded argument vector leaves undeclared replies open.
- `--replay-streams IMPL INPUTS REPLIES` runs finite
  [stream fixtures](Verifier/StreamReplay.lean). The first text file
  starts with `scenarios NAME capacity N` and named cases. The second
  starts with `replies NAME` and gives read chunks and write replies
  for the same cases in order. These are execution tests. A program
  proof uses the reviewed contract and its own proof grammar.

### Failure and scope

Only zero signals acceptance for a check. Diagnostic statuses include
1 for rejection, 2 for usage or unsupported input and 3 for recognized
budget errors. Classification still uses message text. Run
`gnosis-workflow --limits` or `gnosis-replay --limits` for budgets.
Replay accepts a leading `--fuel N` within the entry bound where supported.
A timeout gives no theorem about nontermination.

[The system review](../docs/system-review.md) explains why source replay,
checked file behavior and a deployed binary have different guarantees.

## Implementation guide

[WorkflowMain](WorkflowMain.lean) dispatches to
[workflow commands](Verifier/Workflow/). [CommandLine](Verifier/CommandLine.lean)
shares input handling with [release replay](ReplayMain.lean) and
[file replay](FileCheckMain.lean). Proof rules and transfer theorems
live in the library. Keep application properties in Gnosis and give
new general rules explicit correctness proofs.

### Protocols and service paths

[Independent loop replay](../docs/proof-sessions.md#replay-a-loop-from-ir)
checks protocol premises on decoded IR. The
[file theorem](Verifier/FileLoop.lean) covers finite paths and R claims.
The [service theorem](Verifier/LoopService.lean) recovers actual modeled
interactions and checks replacement for eligible buffer protocols.

[Command proofs](../docs/cli-exits.md) cover successful dispatch to the
selected option frame and named slices, help, usage, rejection and byte
write failures. [Protocol induction](../docs/protocol-loops.md) checks
client-defined finite states, reply coverage and all finite paths
through a loop. Run `make retry` and `make refusals` from the project
root. The second example proves a modular count across linked helper
calls and the SL release obligation. Run `make tallies` to check
independent event counts and their differences at every join.
Run `make frames` for [reusable contracts](../docs/helper-contracts.md)
with abstract handle arguments, retained caller buffers, SL cleanup
and coverage against the allocator and direct-output reply models.
Run `make relay drain` for [composed calls and input](../docs/helper-input.md).
[HelperChain](Verifier/HelperChain.lean) checks the resources available
at each invocation. [PoolInput](Verifier/PoolInput.lean) and
[HelperEffect](Verifier/HelperEffect.lean) account for arbitrary payloads
and changes to the input buffer. Run `make copy` for
[readable prefixes and byte conservation](../docs/byte-windows.md).
[WindowReplay](Verifier/WindowReplay.lean) relates an executable
buffer registry to the SL transfers in both directions.
[ChainRegistry](Verifier/ChainRegistry.lean) and
[TransferLoop](Verifier/TransferLoop.lean) extend this to the live
token list and finite interrupted read and write attempts.
[CommandArguments](Verifier/CommandArguments.lean)
discharges parser probes with the checked runtime argument model.
[NamedTarget](Verifier/NamedTarget.lean) transfers every exact script
to one selected module per checked build. For protocol loops the
guarantee includes the [decoded file](../compiler/README.md#decoded-file-execution)
with the same service events, payloads and result. [StreamABI](Verifier/StreamABI.lean)
checks the declarations against the runtime header.
[FileInclusion](Verifier/FileInclusion.lean) recovers the protocol path
from every completed modeled file execution under the
[buffer and byte service conditions](../docs/byte-windows.md#starting-from-the-file).
The build also establishes the existence of completed modeled runs.

### Entry and resource safety

[EntrySafety](Verifier/EntrySafety.lean) proves the [whole-entry
guarantee](../docs/entry-safety.md) from compositional safety evidence
at every depth. [Safety tests](Tests/Safety.lean) cover both outcomes
of allocation and refute implementations that skip work or leak memory.

[RequestSafety](Verifier/RequestSafety.lean) checks a closed R request
goal with a typed SL witness and universal reply obligations.
[RequestReplay](Verifier/RequestReplay.lean) accepts the witness and
response proof as data. [RequestContract](Verifier/RequestContract.lean)
carries R state invariants and return conditions through the interpreter
theorem. [ControlSafety](Verifier/ControlSafety.lean) replays R proofs
at sequence, branch, loop and return edges. [FiniteControl](Verifier/FiniteControl.lean)
discharges its block and guard premises by checking local variables,
caller frames, loops and [all service replies](Verifier/FiniteService.lean).
The Retry example in [Safety](Tests/Safety.lean) uses that checker.

[BufferWorkflow](Verifier/BufferWorkflow.lean) binds the exact ML entry
to a [reviewed buffer contract](../docs/buffer-workflow.md). It checks
the supplied control outline, generates and replays R proofs for its
edges, and verifies required executions. `Verified.returns_iff` gives
the precise set of reachable result and heap pairs across inputs.
[BufferTarget](Verifier/BufferTarget.lean) transfers complete source
runs to the two compiler models. Run `make buffers` from the root.

[PrefixEvidence](Verifier/PrefixEvidence.lean) retains the actual
request, consumed calls and safe resumption for interrupted executions.
[CliPolicy](Verifier/CliPolicy.lean) relates the reviewed argument
policy to reference parsing for all byte vectors.

### Source claims and statement agreement

[ReasoningProof](Verifier/ReasoningProof.lean) reads definitions and
theorems. The [shared prover](../prover/Prover/Reasoning.lean)
elaborates evidence for R replay. [ExecutionWorkflow](Verifier/ExecutionWorkflow.lean)
uses that prover for [program claims](../docs/reasoning-programs.md)
without a prescribed algorithm, loop shape or new application rule.
[EntryWitness](Verifier/EntryWitness.lean) checks the entry for every
argument matching the declared patterns. Non-argument replies are
assumptions. [LinkProof](Verifier/LinkProof.lean) supplies the additional
[CLI interface](../docs/linked-proofs.md). [OptionEntry](Verifier/OptionEntry.lean)
checks the actual leaf loop. [SelectorUniversal](Verifier/SelectorUniversal.lean)
interprets selection and run on the same program for all successful
inputs in range.

[StatementExecution](Verifier/StatementExecution.lean) connects a
recursive SL execution query to the interpreter. Both the CLI copy
and scan workflows [check coverage](Verifier/StatementCoverage.lean)
of all linked source functions. Their [program correspondence](../docs/statement-execution.md)
is separate from the application contracts described below.
[OperatorAgreement](Verifier/OperatorAgreement.lean) checks all pure
operators inside that query. [BufferEffects](Verifier/BufferEffects.lean)
links consumed buffer lifetime calls to linear memory transitions.
[TransferOwnership](Verifier/TransferOwnership.lean) adds reads, byte
access and partial writes. [CopyConservation](Verifier/CopyConservation.lean)
and [ScanObservation](Verifier/ScanObservation.lean) check every
compatible history of the copy entry and reader loop respectively.
[ArgumentEffects](Verifier/ArgumentEffects.lean) checks immutable
argument reads. [InputDriver](Verifier/InputDriver.lean) checks the explicit
calls in `gnosis_main`. [Selector](Verifier/Selector.lean) composes the
selector, modeled suffix change and copy session on the source and targets.
[SelectorOperands](Verifier/SelectorOperands.lean) proves when one
script covers arbitrary filenames of a fixed count after `--`.
See [checking a selector](../libraries/cli/README.md#checking-a-selector).

### Readers and command drivers

[ScanWorkflow](Verifier/ScanWorkflow.lean) checks the
[buffered scan contract](../docs/byte-scans.md) and case evidence
against an ML reader loop. The checked theorem covers per-input
counters under explicit entry and read-service assumptions.

[FileReader](Verifier/FileReader.lean) independently checks a reader's
empty argument paths using the supplied IR, spec and induction evidence.
[FileCommand](Verifier/FileCommand.lean) extends those R premises to
selected argument vectors. [ReaderReplacement](Verifier/ReaderReplacement.lean)
compares the modeled outcomes of two files even if initial probes differ.
[ReaderServices](Verifier/ReaderServices.lean) connects the same calls
to SL service paths and cleanup under compatible linear frames.
See [scan replay](../docs/proof-sessions.md#replay-a-buffered-reader-from-ir)
for the command and its limits.

[ReleaseDriver](Verifier/ReleaseDriver.lean) joins the source-backed
reader, operand and CLI exit claims. [DriverReplacement](Verifier/DriverReplacement.lean)
checks common behavior through the emitted files, including malformed
arguments. See [driver replay](../docs/proof-sessions.md#check-a-complete-scan-driver)
for coverage and assumptions.

### Copy contracts and separate compilation

[StreamWorkflow](Verifier/StreamWorkflow.lean) checks ML-style stream
programs against [multiple named contracts](../docs/stream-copy.md#multiple-bindings)
in one submission. Each binding requires its own proof. Multiple contracts
can share a function. [StreamInterface](Verifier/StreamInterface.lean)
resolves the reviewed inputs independently. The optional
[interface comparison](../docs/stream-copy.md#reviewed-interfaces)
pins all reviewed text and exports. `Verified.replacement` compares
fully verified providers using that shared interface.

[WriterCaller](Verifier/WriterCaller.lean) recovers the full inline
guarantee with an abstract [borrowing writer](../docs/stream-copy.md#borrowing-writer).
[WriterModule](Verifier/WriterModule.lean) checks a standalone ML
provider with its own return status and [WriterCall](Verifier/WriterCall.lean)
proves agreement with the inline read body. [WriterReuse](Verifier/WriterReuse.lean)
recovers all exported claims for a new inline source using the
previously checked client.

For an [imported writer](../docs/stream-copy.md#imported-writer),
[WriterInterface](Verifier/WriterInterface.lean) checks the four
provider files and [WriterClient](Verifier/WriterClient.lean) checks
the open caller against the signature alone. [WriterLink](Verifier/WriterLink.lean)
recovers every exported guarantee after resolving the call.
[StreamUnits](Verifier/StreamUnits.lean) checks independently emitted IR
and transfers source behavior to the symbol-based interpreter.
[MachineGuarantee](Verifier/MachineGuarantee.lean) connects those requests
and exit words to a structured machine with numeric slots. See
[which proofs belong in Gnosis](../docs/stream-copy.md#which-proofs-belong-in-gnosis)
for an example of extending a contract directly in the client.
Persistent proof reuse and execution of LLVM remain open.

[Emitted.sourceGuarantee](Verifier/StreamGuarantee.lean) states the
guarantee for a Linux build. The copy algorithm uses SL paths for control
and descriptors and SL sequents for memory and output, quoted in
higher-order R. Byte and flag formulas use first-order R.
[Session induction](../docs/stream-copy.md#session-induction-in-r) uses a
closed proof in higher-order R. Each session proof uses finite local
facts checked in Lean. `Protocol.ground_iff` proves agreement for every
slot and ground tree.

[Joint.copyGoal](Verifier/JointCopy.lean) combines the session, selected
entry, control and resource paths, descriptor trace and byte accounting
in one R formula per instance. R binds the paths. Lean checks local
tables and proves [Emitted.combinedAgreement](Verifier/StreamGuarantee.lean)
against the interpreter. [UniformCopy](Verifier/UniformCopy.lean)
checks an equivalent statement using fixed relations for individual
steps. [Uniform induction](../docs/stream-copy.md#uniform-paths-and-induction)
covers all five control layers. [SessionEntry.proof](Verifier/SessionEntry.lean)
binds the session in R and combines control, resources, descriptors and
accounting. Lean supplies the local premises and typed entry lookup.
[Generated obligations](../docs/stream-copy.md#generated-obligations)
cover arbitrary supported stream bodies in Lean. The four-file checker
checks `bufferedCopy peel` for a separated first iteration and
[writeLoop](../docs/stream-copy.md#write-loop-certificates) for checked
i64 update equations and both write outcomes. The outer loop proofs
still come from the library.
[Emitted.environmentGuarantee](Verifier/EnvironmentGuarantee.lean)
adds memory and byte accounting at every permitted prefix, agreement
with the interpreter on truncated replies, and progress for bounded
input when every call returns. See the [assumptions](../docs/stream-copy.md#finite-prefixes-and-progress).
`Copied.allReturns` fixes the status
and final interpreter state for every return on an admitted session.
`Emitted.entryAgreement` compares the
selected source entry to the interpreter in both directions on all
supplied call lists. Only admitted sessions carry the copy guarantee.

[Expression agreement](Verifier/ExpressionAgreement.lean) checks the
recursive SL queries at each depth, including the exact order of replies.
This standalone interface takes a finite table checked in Lean.
[Statement agreement](Verifier/StatementAgreement.lean) covers tail
returns and ML loops, including guards that consume calls. SL checks
each state join. The [audit](Tests/Axioms.lean) checks that `Session.entryPath` builds
the path without the interpreter's evaluators. The separate agreement
proof connects that path to execution. See the [proof boundary](../docs/stream-copy.md#proof-boundary).
[StreamReplay](Verifier/StreamReplay.lean) handles finite test fixtures
through a separate command.

### Embedding and scripted replay

[ApiEmbedding](Verifier/ApiEmbedding.lean) gives positive API families
a direct interpretation in higher-order R. [ProgramEmbedding](Verifier/ProgramEmbedding.lean)
proves this interpretation agrees with the full sequent embedding on
closed calls. `quotedRun_iff` relates the embedded SL execution query to
`ProgramMachine` execution for each step count and event list. The stream language has its own
[control theory](Verifier/StreamControl.lean) and a separate interpreter
agreement theorem.

[Execution](Verifier/Execution.lean) also checks evidence for individual
scripted executions. [ApiTrace](Verifier/ApiTrace.lean) proves the
[SL API theory](../docs/api-adequacy.md) determines a unique final state
for each accepted event list and supports compatible passive frames.
`gnosis-verify --impl FILE COUNT EXIT [--stdout FILE] [DRAW ...]`
checks one scripted u32 invocation. EXIT and each DRAW must fit i32.
Expected stdout defaults to empty. Supply a binary file for an exact
byte comparison, including newlines and embedded zero bytes. The tool
replays its own trace and checks exit, stdout and cleanup. It makes
no claim about other input scripts.
