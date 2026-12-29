# Verifier

[StreamWorkflow](Verifier/StreamWorkflow.lean) checks ML-style stream
programs against [multiple named contracts](../docs/stream-copy.md#multiple-bindings)
in one submission. Each binding requires its own proof. Multiple contracts
can share a function.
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
against the interpreter. The outer universal theorem is still in Lean.
`Copied.allReturns` fixes the status
and final interpreter state for every return on an admitted session.
`Emitted.entryAgreement` compares the
selected source entry to the interpreter in both directions on all
supplied call lists. Only admitted sessions carry the copy guarantee.

[Expression agreement](Verifier/ExpressionAgreement.lean) checks the
recursive SL queries at each depth, including the exact order of replies.
Lean validates the finite table of pure primitive results.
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
`gnosis-verify --impl FILE COUNT EXIT [DRAW ...]` tests one u32 invocation.
It obtains stdout from the run itself. Use the stream contract checker
for independent output obligations.
