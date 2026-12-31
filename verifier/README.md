# Verifier

[EntrySafety](Verifier/EntrySafety.lean) proves the [whole-entry
guarantee](../docs/entry-safety.md) from compositional safety evidence
at every depth. [Safety tests](Tests/Safety.lean) cover both outcomes
of allocation and refute implementations that skip work or leak memory.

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
argument reads. [Selector](Verifier/Selector.lean) connects successful
source and target replay to the selected copy operands.
[SelectorOperands](Verifier/SelectorOperands.lean) proves when one
script covers arbitrary filenames of a fixed count after `--`.
See [checking a selector](../libraries/cli/README.md#checking-a-selector).

[ScanWorkflow](Verifier/ScanWorkflow.lean) checks the
[buffered scan contract](../docs/byte-scans.md) and case evidence
against an ML reader loop. The checked theorem covers per-input
counters under explicit entry and read-service assumptions.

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
