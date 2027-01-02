# Gnosis roadmap

## Next priority for V08 and C06

**Open. Prove that every permitted service reply is covered.** For each
in-range invocation with enough capacity, the reviewed scan driver has
at least one modeled interaction that releases its buffer. It also
follows the required R claims for their declared replies. A proof of
those claims can still leave other replies unspecified. In a temporary
weaker contract, two versions of wc passed comparison while disagreeing
on the exit status of `wc -l` after allocation failure. The checked-in
contract caught the change. See the [system review](system-review.md)
for the exact assumptions, reproduction and other open cases.

The target is a statement a utility user can review. Start the decoded
file on any allowed argument vector in the stated initial service state.
Every reachable request must be legal. Every reply the environment may
give must preserve the contract on the resulting prefix. Every return
must have the required status, ordered observations and resource state.
Show that allowed starts exist. State when progress requires replies,
finite input or other bounds. No schedule supplied by the proof may
silently narrow the environment.

Work in this order. All four steps are open.

1. **Share one service contract.** Define legal requests and replies
   independently of both the client and its proof. Start with scalar
   output and reports. For a fixed typed call, prove that a step exists
   exactly when [the handle check](../verifier/Verifier/ServiceSchedule.lean)
   for the current view succeeds and [OutputTrace.Good](../verifier/Verifier/OutputTrace.lean)
   holds. Prove that it preserves handles and admits exactly the allowed
   observations, including partial output on failure. Keep the call
   alongside the observation since distinct operations can emit the same
   bytes. Retain the
   [one-call counterexamples](system-review.md#different-service-domains).
   Extend to argument probes, view changes, ownership, buffers and
   ordered effects. Prove the projections used by both checkers.
2. **Close the first missing reply.** At a reachable allocation request,
   derive success and refusal obligations whenever both are legal.
   Start from [Pool.Replies](../verifier/Verifier/PoolReplies.lean),
   which checks response coverage after each prefix in a protocol pool.
   Lift the argument to the driver and its actual service state. A
   complete claim must cover both outcomes, even if
   the proof supplies only successful schedules. Keep partial claims
   useful and label their scope. The [weakened wc contract](system-review.md#replacement-experiment)
   must fail a claim of full coverage. Then cover short transfers, EOF,
   errors, output prefixes, close and every exit. Keep application
   policies and proofs in Gnosis R and SL. Use Lean for the reusable
   coverage rule and its connection to execution.
3. **Prove the converse for whole drivers.** Start from actual decoded
   execution, using [C06](#9-connect-compiler-and-runtime) as the
   precedent. Derive the reviewed cases and invariants for every prefix
   and return. Check each outgoing request before composing the file
   with the service. Otherwise the service can hide an illegal request
   by admitting no transition.
   Discharge the service assumptions for both wc and cat. Connect
   cleanup to the registry for that same history. Show when a finite
   response policy suffices for termination.
4. **Check replacement against the user guarantee.** Under the same
   initial states and environment, show that every observable behavior
   of a replacement satisfies the client's contract. Require both
   inclusions for an equivalence claim. Check status, ordered accepted
   bytes, diagnostics, ownership and the stated progress conditions.
   Expose the exact quantifiers in review and replay output.

Do this before extending standalone scan replay or adding utility
features. Preserve existing A and B checks. Native refinement in D and
general language work in E remain separate obligations. The sections
below record existing results and dependencies.

## Milestone status

**Review milestones A through E.** The [review index](review-milestones.md#review-index)
maps all 30 issues to the five groups. Their letters are independent
of older task IDs below.

**A and B.** [Build, review and execution
guarantees](review-milestones.md) describes the checked scope and
remaining assumptions. Run `make check-all` with the matching utilities.
A covers entry ownership, publication, exact claim reporting, checked
inputs and reproducible review. B covers legal finite schedules, joint
resource paths and frames, EOF on successful copy, conditional progress,
file interpretation and runtime regressions. [Read shares](review-milestones.md#read-shares-and-aliases)
now lift every legal service path and recover the same byte for two
readers. General concurrent interference remains open. Runtime checks
supply test evidence. Human approval and native refinement are separate obligations.

**C.** [Proof sessions](proof-sessions.md) now support typed R and
quantified SL goals and independent tree replay. Application replay
includes the two utilities. [Two retry implementations](protocol-loops.md#two-programs-under-one-contract)
share a contract and replay their R induction compositions. Reordering
the wc reader declarations needs no proof or review change.
[Finite API bindings](logical-apis.md#finite-api-bindings) check model
trace inclusion. The [program link](logical-apis.md#check-a-program-against-a-device)
checks established schedules and [finite loop paths](logical-apis.md#check-every-finite-path-through-a-loop)
against [independent devices](logical-apis.md#compose-independent-devices)
and the emitted IR. Changing the read dispatch from two assignments to
nested branches also preserves the wc proof. A [supplied invariant](byte-scans.md#supplying-a-reader-invariant)
can now express which control flags are allowed before each read.
[Execution and memory exports](proof-sessions.md#export-an-application-proof-section)
carry ordered premise names and direct R trees. Replay reestablishes
the premises for the submitted program. [File certificates](proof-sessions.md#standalone-file-certificates)
also carry checked evidence for those premises. One certificate can
establish common behavior of two decoded files on the stated cases.
[Device replay](proof-sessions.md#check-service-paths-against-device-theories)
checks the same calls against one or more finite APIs, including
the stream part of mixed heap programs. [R and SL rewriting](proof-sessions.md#rewrite-using-equality)
exports ordinary proof trees. [Standalone loop proofs](proof-sessions.md#replay-a-loop-from-ir)
check the induction composition and each transition on decoded IR.
[Loop replacement](proof-sessions.md#compare-different-loop-invariants)
allows different guards and local layouts. For eligible buffer protocols
it preserves completed modeled interactions in both directions.
[Standalone scan proofs](proof-sessions.md#replay-a-buffered-reader-from-ir)
now check supplied control invariants and nested byte and read induction
on decoded IR. Empty argument paths reach the declared calls and return.
[Linear frames](byte-scans.md#checking-a-decoded-file) survive every
buffer operation with explicit freshness at allocation.
[CLI scan replay](proof-sessions.md#check-argument-dependent-scans)
checks concrete vectors for each flag set and operand domain, or a
specified invocation. Two files can use different initial argument
probes and still agree on modeled outcomes.
[Reviewed driver replay](proof-sessions.md#check-a-complete-scan-driver)
joins the R conclusions for stdin, ordered operands and early exits.
Each in-range argument vector has a modeled interaction through the
checked compiler and emitted IR given sufficient capacity. Two releases
can share the declared cases, including the offending argument index.
Independent file replay
still needs parser and repeated operand induction without source or
compiler input. Generalize driver invariants to predicates over SL
contexts and replace text-based checker diagnostics with typed errors.

**D.** Close the native execution gap. [C02](#9-connect-compiler-and-runtime)
now reaches an independent interpreter of the emitted LLVM subset.
[Readable windows and byte conservation](byte-windows.md) reach the
same file, the [C declaration table](../runtime/README.md#stream-interface)
and a model of the live token list with interrupted transfers.
[C06](#9-connect-compiler-and-runtime) now covers completed file traces
and [prefixes between calls](byte-windows.md#prefixes-between-calls)
with modeled buffer and single-byte services for eligible protocols.
[Registry execution](../verifier/Verifier/RegistryBytes.lean) now tracks
the head, links and token bytes across each accepted finite schedule,
ending with the [exact empty image](../verifier/Verifier/RegistryLifetime.lean).
[Release replay](reasoning-programs.md#what-release-replay-proves-about-cleanup)
and scheduled ML proofs carry this property into the R execution
claims, while preserving the original conclusions.
The [unlink interpreter](../verifier/Verifier/Unlink.lean)
checks the instructions used to generate the runtime free function.
The [integer model](../compiler/Compiler/IntegerModel.lean) checks
decoded scalar operations. Next relate those instructions to C pointer
semantics, check POSIX calls and relate the file interpreter to LLVM.

**E.** ML now supports scalar case analysis and typed memory calls.
The [memory workflow](memory.md#checking-source-memory-functions)
checks one straight-line ML function against SL allocator paths and
cleanup at declared inputs. Its interpreter agrees with the projected
operations even on rejection. [Scheduled functions](memory.md#mixing-memory-and-streams)
interleave heap operations and stream calls under branches, loops and
nested helper calls. [Checked lowering](memory.md#checked-heap-lowering)
now connects R claims to the decoded LLVM subset, with agreement on
ordered effects, results and cleanup for proved cases. Every accepted
ABI prefix has a linear heap path. Next prove translation for unlisted
inputs and relate the Linux implementation to the heap machine. General
ML features remain open in [E](review-milestones.md#e-source-language-and-heap).

## Language first

**General R proof mechanism checked.** Use
[theories and execution claims](reasoning-programs.md) for new clients.
The [Flow library](../libraries/reasoning/) is checked from Gnosis
source and imported by both utilities. Required link exports match by
expanded formula. Proof-only modules are replayed before use. The
buffer client now supplies its own R lemmas for control edges.
The [Initial example](../examples/initial/) verifies an unrelated ML
entry using the same reasoning layer with no application rules in Lean.

**Boundary.** `runs` quantifies over every argument vector matching its
patterns. The checker proves that initial reads are independent of
unspecified suffix bytes. It checks that the stated replies admit a
modeled resource path. Actual service choices remain external.
The execution proof must establish a positive claim. This excludes
vacuous implication-only evidence. Any protocol can still omit behaviors.
The general checker cannot infer a missing requirement.

**Implementation rule.** Keep new application statements, invariants
and proof composition in Gnosis. When a proof cannot be expressed,
extend the shared R interface and justify the extension once. Preserve
the established bridges to SL and compiler semantics. Do not add a
recognizer for the layout of the next application.

**Four-file milestone checked for finite buffer protocols.** Run
`make buffers` for the [client](../examples/buffers). On every legal
return the client releases all its allocations, including after refusal
of the second request. Both outcomes must be reachable. Permanent
refusal may prevent termination. This client needs no Lean source.

1. [EntrySafe.inspect](../verifier/Verifier/PrefixEvidence.lean)
   connects each depth and script to an R observation over the same
   SL path, service state and remaining calls. After a legal prefix,
   a pending operation retains its arguments and a safe continuation
   for every permitted reply.
2. [FiniteService](../verifier/Verifier/FiniteService.lean) checks
   availability and every allowed response. [FiniteControl](../verifier/Verifier/FiniteControl.lean)
   checks blocks, guards, local writes, bindings, calls, frames and
   finite loop invariants. [Control.Plan](../verifier/Verifier/ControlSafety.lean)
   replays R proofs of the connections. [Retry](../verifier/Tests/Safety.lean)
   now uses this checker and refutes a return before cleanup.
3. [BufferWorkflow](../verifier/Verifier/BufferWorkflow.lean) generates
   the checks from the bound entry, the reviewed specification and the
   proof outline. It also checks every required execution. The reachable
   status and heap pairs are exactly those specified, across inputs
   and legal scripts. This holds for every allocator limit at least
   as large as the declared limit. [Target transfer](../verifier/Verifier/BufferTarget.lean)
   covers complete runs in two compiler models.
4. [Regression tests](../tests/integration/buffers.sh) reject skipped
   work, missing cleanup, invalid control edges, wrong results, reliance
   on refusal above the declared limit and failure to realize required
   executions. Native tests force refusals. Native refinement is open.

**Linked application proofs.** [Gnosis R proofs](linked-proofs.md)
in the two utilities' proof files are required for leaf CLI
builds. The linked ML loop reaches the reviewed cursor and slots for
each successful invocation in range. The copy proof also composes
selection, view change, transfer, execution and operand order. Lean
checks the general soundness bridges. Keep individual program
derivations in Gnosis.

**Checked for stdin.** [Symbolic paths](symbolic-paths.md) compose
the R parsing proof, actual option projections, reader induction,
output, cleanup and return at the same entry. The wc proof covers
implicit stdin and a single dash. It quantifies over every matching
invocation, admitted read partition and declared reply choice.
Allocation refusal covers arbitrary operand suffixes. Each flag and
operand case has an admitted invocation. Two different drivers use
the same proof rules. The output model distinguishes accepted prefixes
from delivery. The transfer theorem requires canonical read errors.
Native conformance remains open.

**Checked for nonempty operand lists.** [Operand induction](stream-fold.md)
composes a scan and a label loop with separate inputs, replies and
results. The Gnosis proof identifies the outer invariant. It covers
every successful leaf invocation in range, repeated stdin, open, read
and close errors, arbitrary output failure positions and cleanup.
The SL services project the same calls, subject to canonical errors
and sufficient allocation capacity. Totals add modulo 2^64 and agree
with mathematical counts below 2^63. The skipped-operand mutation
passes the stdin proof and fails the fold. [Pairs](../examples/pairs/)
uses one column, a different invariant, a two-byte buffer and no flags.

**Checked for a required operand.** The symbolic length split uses
the lower bound proved by the linked parser. The pairs proof covers
successful invocations with at least one operand. Its separate entry
claims check missing input with and without `--`, both help spellings,
usage and a failed first output byte. Inserting an allocation in the
missing-input trace or returning success after that failure is rejected.

**Checked for early returns.** [Command exits](cli-exits.md) replay
nested dispatch, help, usage and diagnostics for every non-admitted
input in range and every combination of byte replies. The four-file
examples include the nested Commands client, pairs, cat and wc.
The reviewed policy fixes descriptors and statuses. The implementation
supplies presentation text. [Successful dispatch](cli-exits.md#successful-dispatch)
reaches the selected parser continuation with the correct cursor,
remaining count, last option values and named operand slices.
The client body needs its own proof.

**Checked for user-supplied finite invariants.** Run `make retry`.
[Protocol induction](protocol-loops.md) proves every finite path through
a client-defined transition graph, with no bound on retries. Each
declared reply must have a continuation preserving the preceding
calls. Removing one reply after an earlier failure is rejected.

**Checked for counted loops and helpers.** Run `make refusals`.
The [four source files](../examples/refusals/) prove an unbounded
logical count represented modulo 2^32 across calls to two helpers.
[Verified.loopBuild](../verifier/Verifier/NamedTarget.lean) ties R
conclusions and all established paths to a single safe instruction
module. The memory projection has a complete SL history and every
compatible history leaves no live buffer. [Mutations](../tests/integration/refusals.sh)
reject a lost update, an uncovered answer and a callee leak even
when the proposed trace leaks too. The service can refuse forever.

**Checked for independent counts.** Run `make tallies`. The
[proof](../examples/tallies/tallies.proof) tracks allocation attempts,
refusals, writes and failed writes. It retains the same live buffer
across helper calls. [Balance equations](protocol-loops.md#compare-counts-at-a-join)
hold before word conversion. [Tests](../tests/integration/tallies.sh)
reject swapped metrics, stale handles and incorrect failure results.

**Checked for framed helper calls.** Run `make frames`. The
[client](../examples/frames/) uses one checked contract from two
callers with different retained live buffers. The helper returns
its buffer on failure and releases it on success. The
[frame theorem](../verifier/Verifier/HelperAgreement.lean) preserves
arbitrary caller bytes. [Service coverage](../verifier/Verifier/PoolReplies.lean)
prevents omitting allocation and direct output failures from a pool.
[Tests](../tests/integration/frames.sh) reject stale handles and use
of a retained resource even with matching incorrect schedules.

**Checked for abstract handles.** The same proof covers any distinct
live handle arguments in range. The two callers pass different
identities. [Symbolic schedules](../verifier/Verifier/HelperSchedule.lean)
preserve reply coverage under substitution. [Frame.sequence](../verifier/Verifier/HelperFrame.lean)
checks exact resource accounting under exchange. Tests exercise
two parameters and reject aliasing, swapped arguments and substitution
of a retired identity.

**Checked for successive calls.** Run `make relay`. The
[client](../examples/relay/) cites two contracts on one edge. It
keeps one allocation private and transfers a returned handle to
the second call. [Composition](../verifier/Verifier/HelperChain.lean)
covers arbitrary finite chains. Each case requires the same earlier
outcomes. [Tests](../tests/integration/relay.sh) include repeated
silent calls, mismatched callees, missing replies and retired loans.

**Checked for reads into borrowed buffers.** Run `make drain`.
[Input effects](helper-input.md) cover full and short reads, EOF
and error at every checked capacity. [PoolInput](../verifier/Verifier/PoolInput.lean)
proves the exact byte change. [HelperEffect](../verifier/Verifier/HelperEffect.lean)
tracks capacities under composition. Every complete path admits an
SL replay for every supply of the reported byte counts. All such
paths end without live buffers. [Tests](../tests/integration/drain.sh)
also place the read between two other helper calls.

**Checked for reads, byte loads and buffered writes.** Run `make copy`.
The [four Gnosis files](../examples/copy/) use a borrowed input helper,
a byte helper and partial writes. [ProtocolWindow](../verifier/Verifier/ProtocolWindow.lean)
replays every complete control path for every payload supply. The actual
byte selects a checked continuation. [ByteFlow](../verifier/Verifier/ByteFlow.lean)
proves that accepted bytes equal received bytes on success and form a
prefix on error. [Tests](../tests/integration/copy.sh) include intervening
reads on other handles, stale aliases, omitted outcomes and a repeated
byte within a valid allocation. The claim stops at interface acceptance.
For this client [Verified.included](../verifier/Verifier/NamedTarget.lean)
also proves the converse from the decoded file and modeled services,
including completion of arbitrary prefixes between calls.

The input helper has an independently reusable contract. The caller
checks the observing helper body for every byte. Future extensions
should support exported contracts for payload-dependent replies,
branches on the observed byte, arbitrary request sizes via symbolic
ranges and multiple concurrent pending ranges. Preserve exact replay
of fixed scripts under `buffers` and universal supply coverage under
`windows`.

### Coverage and remaining language work

1. **V02a. Checked for stream statements.** [Statement execution](statement-execution.md)
   covers recursive control, lexical mutation, arbitrary early returns,
   effectful guards, arbitrary loop continuations and every result tag.
   The SL judgment chooses its own depth. Lean proves exact interpreter
   correspondence at each depth and for eventual success. The executable
   [coverage check](../verifier/Verifier/StatementCoverage.lean) covers
   every function of the linked cat and wc sources. Keep application
   correctness separate from agreement on what a program does.
2. **V02b. Checked for all pure operators.** [SL clauses](../libraries/Libraries/Operators.lean)
   derive all ten unary and eight binary operations. [Agreement](../verifier/Verifier/OperatorAgreement.lean)
   covers arbitrary raw rows, including malformed values and forged
   results. The bounded and unbounded statement queries take no external
   operator facts. Keep the older standalone expression interface separate.
3. **V02c. Connect services and ownership.** [Service composition](statement-execution.md#service-steps)
   checks the consumed prefix in SL. [Buffered transfers](statement-execution.md#buffered-transfers)
   cover allocation, refusal, release, reads, byte loads and partial
   writes with linear ownership. The [copy entry](stream-copy.md)
   replays after input selection with a descriptor check on the same
   calls. Every compatible run leaves no live buffer and conserves
   bytes up to its unsent suffix.
   The [wc reader](byte-scans.md) replays from a live buffer. Its loads
   identify the entire input. See the exact error-code conditions in
   both client documents.
   [Argument access](statement-execution.md#argument-access) checks
   immutable argByte calls and the ML argEquals expansion in SL.
   [Selector replay](../verifier/Verifier/Selector.lean) connects a
   successful invocation to the copy proof through an explicit ML driver.
   [MainRun](../verifier/Verifier/Selector.lean) includes the selector
   reads, view change and copy in one source and target schedule.
   [InputEffects](../verifier/Verifier/InputEffects.lean) proves the SL
   selection service is enabled and determines the exact reply and view.
   Successful invocation proofs include this service judgment in R.
   [AllOperands](../verifier/Verifier/SelectorOperands.lean) covers
   arbitrary filenames of the checked count after `--` when the
   selector reads only argument one. CLI builds check the implementation
   command against the [argument policy](../libraries/cli/README.md#reviewed-commands)
   in the specification. [Grammar.agreement](../verifier/Verifier/CliPolicy.lean)
   proves projection preserves all reference parser results. Both
   utilities support exact review snapshots.
   [Linked.parse](../verifier/Verifier/OptionEntry.lean) now
   checks the actual option cursor, remaining count and slots.
   [Checked.successful](../verifier/Verifier/SelectorUniversal.lean)
   interprets the Gnosis selection and run proofs for every successful
   leaf input and admitted copy session within the stated bounds.
   Remaining service obligations follow.
   - [Early returns](cli-exits.md) cover nested dispatch to display
     and rejection. [Arrival](cli-exits.md#successful-dispatch)
     covers the selected option loop and named operand ranges.
     [Verified.arguments](../verifier/Verifier/CommandArguments.lean)
     connects operand reads to the adapter. Keep the selector replay tests.
   - [Direct output](statement-execution.md#direct-output) characterizes
     all finite short-write outcomes in SL. The checked projections
     include every call on the stdin paths and the file fold with
     descriptor replay. Extend the independent states to cover stream
     aliasing. Prove runtime refinement,
     including decimal formatting, diagnostics and external delivery.
   - Extend the stream prefix result to legacy builtins. Retain the
     [API transition](api-adequacy.md) and frame hypotheses.
4. **V02d. Complete the language in stages.** Local unary i32 calls
   and local or imported two-argument i64 calls now have separate SL frame rules and
   checked target lowering. Internalize entry lookup, generalize call
   signatures and handle recursive calls by symbol without copying bodies.
   Add algebraic data, matching, functions and closures,
   polymorphism and references with the source typing and executable
   semantics. For each stage prove both directions of agreement and
   extend the coverage check. Keep general recursion separate from
   termination proofs.
5. **V08. Recheck whole utilities.** Both utility specs require
   [execution families](reasoning-programs.md). The proof explicitly
   derives each conclusion from the established families. Flag-specific
   skipping of the wc reader now fails the word-mode checks.
   Ordinary proof checking now rejects the reviewed [wc mutations](../tests/integration/utility-mutants.sh)
   that skip the reader, print the wrong count or leak the buffer. It
   also rejects the [cat selector](../tests/integration/copy-selector.sh)
   that always returns 1. [EntryCase.realize](../verifier/Verifier/EntryWitness.lean)
   gives an SL derivation and agreement with both target models for each
   required script. The separate symbolic proof covers arbitrary
   input bytes on stdin. It rejects wrong read status, dash routing,
   error handling and conditional leaks outside the script examples.
   Preserve the operand induction checks for wrong descriptors,
   skipped operands, incorrect totals and continuing after output failure.
   [Reply coverage](#next-priority-for-v08-and-c06) remains open even
   when these checks and release comparison succeed.
   Keep [C02](#9-connect-compiler-and-runtime) separate from source safety.

## Checked foundations and application milestones

**Milestone 3 is checked.** [Shared tensor](propositional-bridge.md)
has bounded and unbounded proofs inside higher-order R. All 21
propositional SL tags have two-way correspondence in each mode.
The bounded theorem keeps the original exchange cost.

**Quantified correspondence is checked.** [Q09](indexed-replay.md#full-correspondence)
covers all 37 rules at arbitrary mixed histories in both proof modes.
R binds the proof tree. Lean supplies a finite selection of declarations
from the signature. The checked transfers cover cut, resource soundness,
algebraic completeness and compiled induction rules. R itself has closed
proofs for term, predicate and shared generic introduction.

**Reference integration.** Use [cat](stream-copy.md#what-a-checked-build-guarantees)
as the reference application. The current Linux build proves the source
contract over admitted finite sessions and compiles the same typed AST.
[Emitted.entryAgreement](../verifier/Verifier/StreamGuarantee.lean)
proves that a checked path for that source entry exists exactly when
the interpreter returns the specified status and consumes the supplied
calls at all sufficiently large fuel values. This comparison applies
even to schedules outside the contract. It does not make them safe.
For each admitted session, `Copied.allReturns` also fixes the result
and final interpreter state of every return at any fuel value.

**Phase 1. General program verification.** Keep these earlier
guarantees as regression tests for the [active work](#language-first).

1. **Checked for the stream fragment.** SL handles recursive
   [expressions and arguments](../libraries/Libraries/Evaluation.lean)
   and [control with state joins](../libraries/Libraries/Execution.lean).
   [Expression depth](../verifier/Verifier/ExpressionDepth.lean) separates
   insufficient fuel from failure at every depth. [Statement agreement](../verifier/Verifier/StatementAgreement.lean)
   covers tail returns and loops with a unit continuation, including
   effectful guards. That older path interface uses Lean-checked rows.
   [Recursive statement execution](statement-execution.md) now checks
   the rows in SL. Preserve the [dependency audit](../verifier/Tests/Axioms.lean).
2. **Session induction checked.** [Five session predicates](stream-copy.md#session-induction-in-r)
   share a least fixed point in higher-order R. The closed induction proof
   drives control, descriptors, write bounds, memory and byte accounting.
   Lean checks local facts and composes the source theorem. The R
   judgments agree with the reference protocol for every ground tree
   and slot. The same contract admits successful inputs, allocation
   failures and a refused write after any accepted prefix.

   **Joint instances checked.** [Joint.copyGoal](stream-copy.md#joint-entry-proof-in-r)
   binds control and resource paths inside R. It checks the selected
   entry request, descriptor trace, memory, write bounds, cleanup,
   accounting and status. `Emitted.combinedAgreement` compares the
   result in both directions with admitted source executions.

   **Universal R entry checked.** [SessionEntry.proof](../verifier/Verifier/SessionEntry.lean)
   binds the session index inside R. The same conclusion covers the
   control result, two cursor paths and the observation invariant.
   [ControlPlan](../verifier/Verifier/ControlPlan.lean) handles all five
   layers, including successive reads, file order and cleanup. Memory and
   descriptors use disjoint cursor types in one model. Lean proves the
   local laws and connects the result to the selected typed program.
   [UniformCopy](stream-copy.md#uniform-paths-and-induction) and the
   table version agree for every ground request. The source guarantee
   uses the universal proof. The interpreter comparison stays separate.
3. **Generated obligations checked in Lean.** [Loop obligations](stream-copy.md#generated-obligations)
   relate entry and exit states at a decreasing natural rank.
   `conditions.copy_iff` covers arbitrary supported stream bodies under
   the same bounds, without matching the reference algorithm.
   [LoopAnnotations](../verifier/Verifier/LoopAnnotations.lean) checks
   the finite table domain. `annotated.copy_iff` preserves the full
   guarantee with one Lean predicate per loop. The four-file checker
   also accepts a separately executed first iteration
   via `bufferedCopy peel`. This changes control flow within the same
   algorithm.

   **Checked for write loops.** [writeLoop](stream-copy.md#write-loop-certificates)
   takes a read-size invariant, submission expressions and evidence for
   positive and blocked writes. The same contract covers recomputing
   the remaining length and deriving the offset from the pending count.
   The decoder attaches assertions to the submitted loop sites.
   The outer loops still use library proofs.
4. **Checked for the sequential environment.** [Environment.exact](../verifier/Verifier/EnvironmentCoverage.lean)
   connects completed local interactions to sessions in both directions.
   [Emitted.environmentGuarantee](../verifier/Verifier/EnvironmentGuarantee.lean)
   covers all finite prefixes, including interrupted writes. Each
   permitted reply preserves byte accounting and authorized storage.
   With responsive calls and bounded input, every branch finishes.
   Conformance of the native environment remains open.
5. **Interface checks for stream entries.** [Reviewed interfaces](stream-copy.md#reviewed-interfaces)
   resolve independently of code and proof. Two providers checked
   against the same snapshot satisfy all the same exported obligations
   and prefix guarantees. The CLI checks both in full. The Lean
   [reuse proof](stream-copy.md#reusing-a-checked-client) also supports
   one certified replacement block across all entries.
6. **Checked for the inline caller and one isolated call site.**
   [Borrowing writer](stream-copy.md#borrowing-writer) proves the
   caller's full guarantees using the writer contract. The standalone
   ML writer returns a status in a fresh frame. Its effect at a positive
   read agrees with the inline loop, including failures after short writes.
7. **Checked for a named writer import.** The
   [two-module build](stream-copy.md#imported-writer) preserves all
   exports and prefix guarantees using a separately checked writer.
   Both writer implementations work against one compiled caller.
   [Dispatch.execution](../compiler/Compiler/Dispatch.lean) proves
   preservation from embedded bodies to symbol lookup. The LLVM
   definitions in both modules agree with whole-program generation.
8. **Checked for the structured stream target.** [TargetContract](stream-copy.md#structured-target)
   preserves exact calls, replies and status with numeric frames and
   bit-vector operations. All three checked build paths compare the
   rendered definitions. The [two-module client proof](../tests/integration/stream-client/Copy.proof)
   also proves byte accounting by induction in Gnosis.
9. **Checked for [numbered blocks and finite frames](stream-copy.md#numbered-blocks-and-finite-frames).**
   Every local edge is in range and every temporary is defined before
   use. The block evaluator preserves requests, argument words and
   exit status through loops and internal calls. Scalar locals use
   finite arrays of little-endian cells. Opaque pointer identities
   and external buffer effects remain separate.
10. **File execution checked.** The [typed emitter](../compiler/Compiler/Scalar.lean)
    uses block operations. The [flat machine](../compiler/Compiler/FlatSimulation.lean)
    agrees with the selected program on every completed trace, in both
    directions. [File inclusion](byte-windows.md#starting-from-the-file)
    recovers a protocol path from every completed copy run with the modeled
    services. Continue [C02](#9-connect-compiler-and-runtime) with LLVM
    semantics and physical frame layout.
    Preserve the [C08-C09](#separate-compilation-and-verified-linking) tests.

**Second client.** [Byte scans](byte-scans.md) check the selected
reader loop in `wc` for every admitted partition below the signed i64
bound. The program supplies a byte class, three predicates and the
case proof in Gnosis. Lean proves the shared induction rule, the SL
execution connection and the lowering guarantee. The [binary scan](../tests/integration/byte-scan.sh)
uses different predicates and a different initial bit. This rule
supports reordered declarations and equivalent decision blocks while
retaining the surrounding loop and counter layout. The [ordered fold](stream-fold.md)
composes it with argument access, entry conditions, descriptor and
buffer lifetime, modular totals, formatting and output failures.

**Argument parsing.** [Gnosis.Cli](../libraries/cli/README.md) supplies
the option loop for `wc` and the startup selector for `cat`. Both
declare commands with named operands. A shared formatter derives
`--usage`, `--help` and error synopses from those declarations. The
[nested example](../tests/integration/Commands.impl) exercises groups,
leaf-local options and positional bounds.
[CliCopy.Checked.guarantee](../verifier/Verifier/CliCopy.lean) covers
copying in the linked program from the selected operands onward.
The [controller](../verifier/Verifier/Cli.lean)
has checked SL paths for every event and lookahead, interpreter agreement
and [structured and block target theorems](../verifier/Verifier/CliScan.lean).
The [reference parser](../verifier/Verifier/CliArguments.lean) agrees
with its grammar. `Verified.invoke_iff` and `Invocation.accounting`
cover calls to the selected leaf, including the exact command prefix,
declared option kinds, value order and operand bounds.

1. **Checked.** [Argv.exact](../verifier/Verifier/ArgumentEffects.lean)
   covers signed indices, offsets, empty and missing arguments.
   [Argv.compare](../verifier/Verifier/ArgumentMatch.lean) includes
   the end probe. [Checked.operands](../verifier/Verifier/Selector.lean)
   checks the declared command, selector result, operand range and
   ordered opens on a certified invocation. Run `make test-utility-blocks`
   to exercise the four-file proof and the extra-probe rejection.
2. **Lookup checked.** Every successful table specialization passes
   `Lookup.Ready`. The comparison and assignment functions agree with
   `Cli.classify` on long names, the terminator and short clusters.
   `Lookup.codes` recovers the event and key. `Lookup.longRun` checks
   one generated long comparison in SL.
3. **Checked for successful leaf parses.** [Generated code](../verifier/Verifier/OptionClassification.lean)
   implements the lookup and lookahead in the local store.
   [Loop execution](../verifier/Verifier/OptionLoop.lean) covers
   signed offsets in range, cursor position, remaining count and
   last-value selection. [Gnosis link proofs](linked-proofs.md)
   use the result in both clients. [Symbolic paths](symbolic-paths.md)
   check the scan driver after parsing on the declared entry domains.
4. **Checked for early exits.** [Tree.total](../verifier/Verifier/CliDispatch.lean)
   connects nested comparisons and leaf rejection to the generated
   execution. [Exits](../verifier/Verifier/CliTreeProof.lean) composes
   the selector with its caller, including the SL rejected-view step.
   [Arrival](../verifier/Verifier/CliArrival.lean) identifies the
   corresponding parser exit on every admitted path. [Named slices](../verifier/Verifier/CliProjection.lean)
   prove the subsequent indices, counts and word identity. [Verified.arguments](../verifier/Verifier/CommandArguments.lean)
   checks the corresponding reads against the argument adapter.
5. [Handoff](../verifier/Verifier/CliHandoff.lean) proves suffix
   selection and reindexing in the ABI model. [Driver.Linked.execution](../verifier/Verifier/InputDriver.lean)
   checks the ML driver given the selector result and service response.
   [Adapter.refinement](../verifier/Verifier/RuntimeArguments.lean)
   proves that all modeled `selectInputs` and `argByte` request lists
   produce SL service paths. The C source matches the checked programs'
   rendering. Prove the C translation, startup and stdin duplication
   for `-` under explicit platform assumptions. The wc entry proof now includes
   arbitrary file lists in range. Preserve the independent per-input
   scan and controller checks.

**Application proof boundary.** Write new client properties and
derivations in [Gnosis](stream-copy.md#which-proofs-belong-in-gnosis).
A client can supply a [protocol invariant](protocol-loops.md) with
independent counts, equations and [framed helper calls](helper-contracts.md).
The R and SL contracts admit abstract handles, [successive calls and reads](helper-input.md). Keep proofs of checker
soundness, semantic bridges and compiler passes shared across programs.

[R proof tokens](indexed-replay.md#checking-r-evidence-for-the-sequent-alone)
can certify a quoted SL sequent given a typed claim and validated
declarations.
[Q02, Q06a and Q10](roadmap-quantified.md) track height-aware inversion,
binding invariants and the distinction between external and internal
source checks.

Use the [implementation handoff](deepseek-plan.md) for stepwise tasks.
[G4 and G5](deepseek-plan.md#g4-build-the-first-program-and-its-proof)
use the same application, source contract and compiler input. The
[logical API adequacy proofs](api-adequacy.md) also cover a separate
service theory and exact replay of typed histories.

**Downstream checkpoint.** [Linux stream copy](stream-copy.md) now has
typed ML-style functions, a checked buffer interface, file operations,
LLVM lowering and a Makefile client. Four independent parsers feed a
specialized verifier. One [binding file](stream-copy.md#multiple-bindings)
can select several contracts for the same function or different functions.
The [resolver](stream-copy.md#namespaces-and-imports) checks the explicit
library graph. The Linux build generates LLVM text from the checked AST.
The [prefix theorem](stream-copy.md#finite-prefixes-and-progress)
covers the logical environment. The emission theorem identifies the
compiler input. General calls and native refinement remain open.

**Program plan.** Use the same application
to check [word sizes and stream calls](#word-sizes-and-function-signatures),
then [verify modules independently](#separate-verification) and
[compile and link them](#separate-compilation-and-verified-linking)
from [ordinary Makefiles](#makefile-builds).
The compiler also emits a caller and writer separately. General module
linking and semantics preservation through LLVM remain open.

| Stage | Checked now | Scope |
| --- | --- | --- |
| R01-R17 | First-order reasoning, generated data and realized finite recursive theories | The 16 context and 28 partial checker operations retain separate realizations |
| [R18](reasoning-binders.md) and [R19](higher-reasoning.md) | Context and trace schemas, higher-order terms, generic names, mutual induction and coinduction, soundness, consistency, explicit cut elimination and replay | The one-fresh-name theorem requires supported models |
| T01-T04 | Generated constructor equality, permutation transport and a partial first-order proof checker | General joint-theory transfer and conservativity remain open |
| [T05-T14](propositional-bridge.md) | Exact height, bounded and unbounded adequacy, both closed R tensor proofs | Token coverage by existence. Export actual large certificates in M03 |

**Admission guard.** The [R12 counterexample](roadmap-reasoning.md#r12-admit-terminating-definitions)
proves that a terminating declaration can conflict with a constructor.
Check distinct, fresh function symbols before combining definitions.
All four permutation functions pass this check. Retain the semantic
realization obligation.

**Build a small reasoning logic and test it on one linear theorem first.**
Keep the checked linear specification logic as the reference. Authors
should be able to state and prove properties of arbitrary sequents in
Gnosis without writing Lean. Lean remains the external metalogic for
both calculi, their checkers and the proof that they agree.

Plan for **one interactive theorem prover (ITP) and standalone checking
of two kinds of claims**. A direct linear proof should be checkable even
if the reasoning logic is absent. A proof about all contexts needs a
reasoning judgment. Neither path requires running an interactive session.

## Working order

The [handoff](../HANDOFF.md#current-plan) introduces the repository.
`SL` means the existing higher-order linear specification logic.
`R` means the intuitionistic reasoning logic. The tensor theorem uses its higher-order judgment. An SL
predicate binder is part of the syntax R can describe. See the
[definition boundary](two-level-logic.md#definitions-in-one-specification)
for `o` and `prop`. The surface language and parser can wait.

Resume [V08 and C06](#next-priority-for-v08-and-c06). The table records
dependency order. Each linked plan is ordered.
Use just the current task and the reference files it names. Avoid
reading the historical proof archive or entire audit file to start.

| Order | Work and prerequisites | Status | Evidence required before moving on |
| --- | --- | --- | --- |
| 1 | [Lean reference](#1-establish-the-reference-theorem-in-lean) | Checked | `Within.sharedTensor`, `within_iff`, `exchangeCost` |
| 2a | [R01-R04](roadmap-reasoning.md#r01-give-variables-and-symbols-sorts) | Checked | Sorted syntax and substitution through binders |
| 2b | [R05-R09](roadmap-reasoning.md#r05-define-the-actual-reasoning-judgment) | Checked | R derivations, structural laws, cut, independent soundness and consistency |
| 2c | [R10-R17](roadmap-reasoning.md#r11-introduce-data-with-justified-induction) | Joint finite integration checked | Maintain the finite joint models |
| 2d | [R18-R19](higher-reasoning.md) | Higher-order judgment checked | Preserve its proof and model boundaries |
| 3a | [T01-T06](roadmap-tensor.md#t01-fix-the-interfaces) | Checked in R19 | Reuse tests and all 21 propositional rules with exact heights |
| 3b | [T07-T09](roadmap-tensor.md#t07-prove-that-r-cannot-certify-a-spurious-bound) after T06 | Checked | Bounded and unbounded adequacy, both directions, both modes |
| 3c | [T10-T14](roadmap-tensor.md#t10-build-the-internal-proof-library) after T09 | Checked | Closed R proofs for arbitrary splits, with and without the original bound |
| 4a | [Q01-Q08](roadmap-quantified.md#q01-fix-the-target-and-representation) after T14 | All 37 tags checked in R | Retain malformed-index regressions. Height inversion and binding transport are separate |
| 4b | [Q09-Q10](roadmap-quantified.md#q09-establish-correspondence-and-demonstrate-reuse) after Q08 | Q09, internal binder proofs and Q10 core transfers checked | Connect source elaboration and certificate export to R queries |
| 5 | [L01-L07, M01-M05, I01-I05](#5-deliver-proof-checking-and-the-interactive-prover) | R19 replay, quantified SL token and file replay, interactive R and SL sessions | Finish file audits, context automation and loop premise export |
| 6 | [E01-E07](#6-define-execution-and-prove-a-termination-example) | Open | Operational adequacy and termination for every permitted choice |
| 7 | [V01-V08](#7-connect-language-libraries-and-verifier) | [Driver claims and one interaction per sized argv](../verifier/Verifier/ReleaseDriver.lean) checked with sufficient capacity | Prove coverage of every legal service reply and check imported calls |
| 8 | [S01-S09](#8-deliver-the-audited-source-workflow) | Multiple bindings and a separately checked writer | Preserve the link guarantee across more imported signatures and persistent evidence |
| 9 | [C01-C10](#9-connect-compiler-and-runtime) | [C06 modeled buffer traces and prefixes](../verifier/Verifier/NamedTarget.lean) checked | Extend inclusion to whole drivers, then connect to LLVM and native services |
| Builds | [B01-B04](#makefile-builds) alongside 8-9 | GNU Make builds the single-program example | Build and check independent modules with parallel, incremental and clean builds |
| APIs | [A0-A7](#future-logical-api-and-concurrency-program) alongside 6-9 | First synchronous fragment checked | One checked theory and refinement boundary per service |

The [API checkpoint](api-adequacy.md) covers the following parts of G4.

- **API-1 and API-2.** Every program of positive tree clauses compiles to
  an accepted SL family. Closed queries agree with finite runs in both
  proof modes. All ten event forms and finite traces in the 18-slot
  library agree with typed transitions from good states. Unique live
  keys and monotone allocation are preserved. General nominal and
  permutation laws remain open.
- **API-3 and API-4.** Independent families link conservatively. Exclusive
  ownership has a partial map model. The service footprint preserves
  compatible passive frames with future allocation IDs reserved.
  Fine-grained transfers, interference and concurrent safety remain open.
- **API-6.** The scripted interpreter produces SL API traces. Replay is
  exact for a given typed history. Each
  [VerifiedExecution](../verifier/Verifier/ApiTrace.lean) has a
  unique final API state for its submitted events. This does not
  prove source-level evaluation or native conformance.

- **G4 control.** [Resolved SL control](api-adequacy.md#from-a-program-instruction-to-an-api-call)
  checks the ten service event forms and projects finite runs to API
  traces. The stream proof uses the same scoped environments and a
  separate [control relation](stream-copy.md#proof-boundary).
- **Finite contexts.** [Linear execution](api-adequacy.md#the-finite-linear-context)
  tracks all local slots, service state and individual cells. Each change
  preserves the remaining multiset. `Walk` follows pointers independently
  of context order. Keep this interface in further program proofs.

- **Byte memory.** [Bounds and typed layouts](memory.md) cover arbitrary
  finite SL histories of allocation, zeroed allocation, read, write,
  free and resize. All six have checked finite-context footprints.
  The linked stdout query checks buffer reads, short writes, errors
  and the remaining readable suffix. Indexed value round trips and
  the byte representation of finite chains are checked. The stream
  proof accounts for the buffer across retries and cleanup. Establish
  native layout and lowering agreement before relying on the executable.

The table is the default sequence for one agent. The file interface can proceed independently. The R19 checker runs
independently. The [R18 investigation](reasoning-binders.md)
found that the two tested invariants can use schemas in first-order R.
The tensor proof uses R19 positive definitions. At Q01 compare explicit coding
with the R19 judgment for typed lambda terms and generic names.
Use the [adoption tests](reasoning-binders.md#adoption-tests) before
changing R. Exclude quantification over types containing `prop` from
this proposal.

### Reading plan for partitionable contexts

Read Gray and Nadathur, [Binding Contexts as Partitionable Multisets
in Abella](https://arxiv.org/abs/2407.06625), LFMTP 2024. The following
are proposed Gnosis adaptations. Use the relevant
sections at each task, especially Sections 3-4 before T03.

| When | Read | What to establish in Gnosis |
| --- | --- | --- |
| [R14-R15](roadmap-reasoning.md#r14-try-a-typed-binder), R18 | [Section 2](https://arxiv.org/pdf/2407.06625#page=2) | Test binding uniqueness and freshness with explicit scopes. Identify any missing R principle |
| [T03a-b](roadmap-tensor.md#t03a-select-one-occurrence) | [Sections 3-4.3](https://arxiv.org/pdf/2407.06625#page=5) | Remove one occurrence through exchange and recover ordered witnesses for arbitrary splits |
| [T10a-b](roadmap-tensor.md#t10a-lift-a-context-predicate) | [Sections 4.1-4.3](https://arxiv.org/pdf/2407.06625#page=6) | Prove membership transport, uniqueness and conditional inheritance by branches. Test invalid joins |
| [Q06a](roadmap-quantified.md#q06a-transport-binding-properties-with-a-fixed-history) | [Sections 2 and 4](https://arxiv.org/pdf/2407.06625#page=3) | Keep one ordered history while partitioning binding facts |
| [I02 and I04](#5c-interactive-theorem-prover) | [Section 6](https://arxiv.org/pdf/2407.06625#page=12) | Generate proof evidence for supported lemmas and replay it independently |
| [C02a](#c02a-coordinate-related-contexts) | [Section 5](https://arxiv.org/pdf/2407.06625#page=8) | Coordinate selection and splitting across related source and target contexts |

Keep the existing SL rules and proof-height accounting. The paper
describes the Forum embedding as [work in progress](https://arxiv.org/pdf/2407.06625#page=15).
The Gnosis proofs are independent of the paper. See the status table above.
The translation example can wait until the compiler work.

### Recording progress

Update the first line of this roadmap when the next task changes. Update the table with the last
checked ID and a link to the exact Lean declaration once it exists.
For an unfinished task, record the first failing statement, file,
reproduction command and smallest counterexample or unsolved case.
Include the next concrete lemma. A proposed name, a definition alone
or a successful example cannot close a general theorem.

A short progress entry can use this format.

```text
Task ID and status
Checked file and declaration names
Exact statement, scope and axiom dependencies
Commands and results
First open case or counterexample
Next task ID and first lemma
```

## Build and audit loop

Use the root Makefile and pinned Lean toolchain. Read the repository
[standards](../AGENTS.md#lean-standards). The paths below use the T03 common-head proof.
Use the actual module and file names for later tasks.

```sh
git status --short --branch
cat lean-toolchain
lake env lean --version
make check
```

Inspect existing edits and failures before changing anything. Preserve
work already present. If an earlier check fails, capture the exact first
error and compare it with the narrow check for the current task.

1. Build imports, then run the narrow check. The first pair below is
   for a module **after it exists**.

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true logic/Logic/Reasoning/Specification/Propositional/PermutationKeep.lean
lake build Logic.Reasoning.Specification.Propositional.PermutationKeep
```

2. Expose the completed module through `logic/Logic.lean` or a reachable
   component import. Avoid importing the umbrella module back into a
   leaf. A standalone successful file can still be missing from the build.
3. Add passing and failing examples to `logic/Tests/Regression.lean`.
   Use an impossibility theorem, a checked rejection or a precise
   expected diagnostic. Never leave deliberately ill-typed test terms
   in a passing module.
4. In `logic/Tests/Axioms.lean` add `#print axioms` and an enforced
   `Lean.collectAxioms` upper bound for each principal theorem. Find a
   recent example with the search below. Start from an empty allowance
   and inspect every dependency. Do not copy the largest allowance.
   Also check forbidden theorem dependencies for independent proofs.

```sh
rg -n 'Within.sharedTensor|Checked .*context, height' logic/Tests/Axioms.lean
make check
git diff --check
```

5. Run a clean `lake build` as well for build changes. Report the exact
   statements, test results, dependencies and remaining limits.
   No unchecked placeholders, project axioms, assumed adequacy or
   weaker substitutes for failed theorems. If a target is false,
   preserve the counterexample and revisit its definitions.

## Current completion boundary

Preserve the Lean development as an independent reference. The detailed
[record of checked results and open proofs](logic-milestones.md) retains the
previous milestones and proof plans. The order below supersedes that schedule.

- The [quantified core](quantified-core.md) has independent resource
  soundness, consistency and candidate cut elimination. It covers shared
  nominal histories, term and predicate binders, equality, freshness and
  [derived signed induction](quantified-families.md). The
  [source translation](signed-source-elaboration.md) and
  [positivity checks](quantified-positivity-checking.md) have precise domains.
- [Combined algebraic completeness](combined-algebraic-completeness.md)
  holds for the specified mixed-history doctrines. It does not imply
  completeness for the earlier pointwise resource semantics.
- [Typed certificate checking](quantified-certificates.md) covers all 37
  quantified rules. Full proofs may contain cuts. Executable cut elimination
  is total on accepted inputs using a possibly expensive search fallback.
  Whole innermost cuts terminate in any order and agree on the result.
  Proof checking requires neither cut elimination nor eager inversion.
- The R core is checked. Its induction and recursion extensions have
  explicit model hypotheses. The internal propositional theory and
  its adequacy are checked. The quantified sequent embedding has
  two-way agreement for all 37 rules. The surrounding client contract
  still needs to be elaborated in higher-order R.

## Foundation milestones

The [two-level design](two-level-logic.md) gives the first theorem and
the proposed correspondence. The [Prover plan](../prover/README.md)
defines what must be checked before a proof can be accepted.

### 1. Establish the reference theorem in Lean

**Checked for the propositional calculus.** [Proof heights](../logic/Logic/Certificate/CutElimination/Height.lean)
cover both modes. The results include erasure to ordinary derivability,
monotonicity, permutation cost, classification and the
[shared-context tensor theorem](two-level-logic.md#first-reference-theorem).
Regressions cover duplicate occurrences, illegal sharing and tight bounds.
A pair of permuted contexts separates provability from height-bounded proof
existence. No inference rule changed.

The [quantified result](context-shape.md#how-much-a-tensor-preserves)
establishes the object formula frame schema. Transferring the propositional
height bound to all quantified proof trees would be separate work.

### 2. Select and check a small reasoning logic

Follow the [R01-R18 implementation plan](roadmap-reasoning.md).
R uses natural deduction with explicit proof composition. Its cut
elimination result concerns that presentation. Its assumptions
are reusable. The data it describes can include a linear context with
two equal occurrences. Copying that description does not copy a resource.

1. Use the [sorted target](roadmap-reasoning.md#target-and-boundaries)
   from milestone 3. Define the syntax, scoping and substitutions of a
   many-sorted first-order candidate in Lean. Check identity, composition
   and capture avoidance. Keep the specification judgment out of its
   primitive rules.
2. Define R derivations with equality and independent semantics. Establish structural
   rules, substitution on derivations, soundness, cut admissibility or
   elimination and consistency. Supply a concrete model.
3. Add finite data, structural recursion and induction with
   checked admissibility conditions. Recheck the metatheory. Compare
   checking finite trees with a positive relation for bounded proofs.
   Test one typed binder and one shared fresh name before settling the
   representation. Record a specific failed obligation before adding
   stronger primitives.

**Finish when** the model supports the required data and definitions,
each primitive has a use and all the above results are checked. Keep
the choice provisional until the internal theorem works.

### 3. Prove the first internal metatheorem and adequacy

[T01-T14](roadmap-tensor.md) reached the exit criteria using
[positive relational definitions](propositional-bridge.md). The closed
proofs `sharedTensor` and `looseTensor` quantify over unknown contexts.
The external adequacy proofs include both SL modes and arbitrary
bounds. Retain the separate internal, semantic and replay audits.

### 4. Represent the full specification logic in R

See [Q01-Q10](roadmap-quantified.md) and the
[constructor inventory](roadmap-quantified.md#q08-check-the-rule-inventory).
[Full correspondence](indexed-replay.md#full-correspondence) now connects
the independent SL metatheory to R. Maintain the following checks.

| Increment | Required demonstration |
| --- | --- |
| Propositional metatheory | Internal inversion with a height bound, including reusable side conditions. Test theorem application using checked cut evidence |
| Typed terms and quantifiers | Capture-avoiding substitution and eigenvariable cases, scoped instantiation and beta/eta conversion |
| Shared names and pure facts | Ordered worlds, legal transport, generic blocks, reusable equality/freshness evidence and rewriting across linear splits |
| Predicate quantification | Captured replacement under all binders, arbitrary permitted witnesses and an adequate account of impredicative instantiation |
| Inductive theories | Signed positivity, simultaneous families, nesting, fold/unfold, invariant induction and source elaboration with their stated restrictions |

**Boundary.** All 37 rules and both modes have correspondence. The
binder results use R existential elimination on raw proof witnesses.
The separate derivation transfers use Lean for positivity checking,
compilation and metatheory. Transferring cut existence gives no height
bound or executable algorithm.

### 5. Deliver proof checking and the interactive prover

#### 5a. Standalone linear checker

The [indexed adapter](indexed-replay.md) proves exact decoding and
replay for the expected claim and all 37 typed certificate tags.
It covers the token layer of L01-L06 at a supplied signature. The
[`--quantified` file interface](indexed-replay.md#quantified-files)
uses explicit finite signature prefixes. Audit resource limits, malformed
inputs and the boundary between file handling and replay before closing L07.
Keep [logic-check](../logic/CheckMain.lean) and its existing propositional
and first-order file tests working. No source parser is needed.

| ID | Deliverable | Required check |
| --- | --- | --- |
| L01 | A finite claim with level, signature, nominal sorts, history, mode, context and goal | Supply the expected claim independently. Change one field at a time and require mismatch |
| L02 | Raw terms, formulas and scoped decoding into typed data | Prove successful decoding respects indices and prove round trips on representable inputs. Reject wrong sorts, arities and indices |
| L03 | Raw identity, permutation, tensor right and a predicate instance | Run the typed checker on decoded trees. Test duplicated occurrences and capture under a binder |
| L04 | Remaining [rule groups](roadmap-quantified.md#q08-check-the-rule-inventory) and all side evidence | Fill the external replay column separately. Reject wrong child counts, dropped resources, illegal promotion, missing equality arguments and cuts in free mode |
| L05 | A single acceptance theorem from raw claim and certificate to exact derivability | Compose decoding, index agreement, claim comparison and `Tree.sound`. No proof search or cut elimination in acceptance |
| L06 | Coverage, serialization and strict input handling | Construct representable witnesses for accepted typed claims. Prove round trips. Reject truncated, ambiguous or trailing data. State any byte-level trust assumptions |
| L07 | Standalone command and regression fixtures | Replay from disk in a fresh process. Distinguish rejection from input or resource errors. None of the failure paths may print acceptance |

#### 5b. Reasoning checker and theorem application

R19 has M01, M02 and M04 for its own rules. M03 has external
replay for that judgment. The token theorem covers the closed tensor
proofs by existence. Generate actual external evidence for them in M03.
Restrict each bridge to the fragment with proved correspondence.

| ID | Deliverable | Required check |
| --- | --- | --- |
| M01 | Finite R claim and proof evidence | Include theory, assumptions, rule, side data and open scopes. Exclude arbitrary Lean proofs from the evidence |
| M02 | Recursive checker for R rules and definitions | Prove acceptance soundness and certificate coverage. Reject escaped witnesses, malformed induction and forbidden recursion |
| M03 | External decoding and replay of R evidence | Apply L01-L07 standards. Check the closed shared tensor theorem, including all quantified variables |
| M04 | Checked instantiation and reference to earlier theorems | Validate levels, substitutions, side conditions and dependencies. Reject cycles, a stale theorem and one absent premise |
| M05 | A concrete linear result from a general lemma | First produce a certificate the linear checker accepts. Any direct acceptance of R evidence for SL needs an exact proved bridge. Reject a split that reuses one linear occurrence |

#### 5c. Interactive theorem prover

Use [gnosis-prove](proof-sessions.md) for both levels. I01, I02 and
I05 have working examples, including explicit sharing and certificate
import. I03 supports instantiation, fresh binders and replayable
goal rewriting in R and SL. I04 supports induction,
[term generalization and cases](proof-sessions.md#generalize-and-analyze-r-goals)
on conjunctions, disjunctions, existentials and generic hypotheses.
The interactive T11 proof and context automation remain open. The [Prover plan](../prover/README.md)
describes the user workflow.

1. **I01.** Show goals, scoped declarations, assumptions, mode and holes.
   Distinguish equal occurrences by position. Save and reopen a partial
   proof. A hole must prevent final acceptance.
2. **I02.** Add linear introduction, exchange and explicit splitting.
   Use T03a-b to show which positions went to each child and which
   occurrences remain. Replay an explicit permutation when the
   requested order differs. Preserve duplicate entries and charge
   each exchange. Show the reusable zone shared by both branches.
   Compare tensor right with additive conjunction right.
3. **I03.** Add application, instantiation, rewriting and fresh binders.
   Verify that two branches cannot silently rename a common nominal.
4. **I04.** Add R cases, inversion, induction and generalization. Replay
   T11 interactively. Check that a missing induction case is rejected.
   Then test [context automation](#i04a-derive-context-lemmas) against
   the manually proved T10 examples.
5. **I05.** Export complete evidence, undo a step and try an alternative
   tactic. Both successful sessions must replay without tactic code.
   Exercise a certificate supplied directly by an agent.

**Finish when** an agent and a human can each construct a proof and
a fresh process can check it without the ITP, proof search or access
to session state. Reject changed claims, illegal sharing, wrong levels,
missing premises and stale dependencies. See the
[acceptance tests](../prover/README.md#acceptance-tests).

#### I04a. Derive context lemmas

Adapt the [Section 6 proof procedures](https://arxiv.org/pdf/2407.06625#page=13)
as optional tactics. No new kernel command or specification keyword
is required. Start with a single context.

1. Transport a membership fact across a supplied permutation. Use
   the stronger T03a result when the goal asks for a residual context.
2. Accept a checked list lemma for a lifted predicate. Limit automatic
   lifting to hypotheses and conclusions where the context variables
   occur only in the designated list predicate and membership positions.
   Require the other terms, equalities and side conditions to be
   independent of the lists. Move memberships to the ordered witness,
   apply the lemma and move output memberships back.
3. For distribution, require an ordered partition theorem or construct
   and check one by induction on an admitted row definition. Start
   with an empty base and clauses adding one entry to each list in
   the relation. Permit side conditions about the entries. Require
   separate evidence for any condition depending on the remaining
   lists. Apply T03b and T10a. Leave unsupported cases open.
4. Test membership, unique keys and splitting. Reject lifting a claim
   about the head or a fixed proof height. Reject distribution inferred
   from permutation invariance alone. Keep the goal open on failure.
5. Export ordinary R evidence. Replay without the generator. A later
   extension can use C02a to handle more than one context.

## From Logic to programs

These are proposed dependencies across the [components](architecture.md).
Use one small end-to-end example before widening the language or device set.

### 6. Define execution and prove a termination example

The [abstract experiment](context-shape.md#checked-results-about-transitions)
is checked in Lean. It proves partial and total framing for passive resources
and gives two counterexamples to unrestricted framing. It leaves open the
interpretation of object formulas as states and the definition of operational
steps in the specification logic.

1. **E01.** State typed configurations, events, outcomes and
   `Step : State -> Event -> State -> o` in SL. Give admissible
   definitions for a counter, its final state and a passive resource.
   An ordinary entailment alone must not count as a step.
2. **E02.** Prove in both directions that the represented one-step
   relation matches the intended counter behavior. Cover zero,
   nonzero and ill-formed inputs. Define finite traces and projection.
3. **E03.** Relate composition to the abstract resource join. Prove the
   frame hypotheses, including projection of every extended step and
   preservation of outcomes. Reject overlapping exclusive resources
   and additional behavior enabled only by a larger state.
4. **E04.** Encode a finite table of links. In SL define lookup,
   successor choice, iteration and return at node 0. Give every
   permitted edge from a nonzero node a reusable clause. Prove a lookup
   succeeds exactly for a recorded edge. Prove control-step adequacy.
5. **E05.** In R define reachability and the well-formedness condition
   on the table. Every reachable nonzero node must have a successor.
   A natural number rank must decrease on every permitted reachable edge.
   Quantify over derivable steps. Rule out any extra step from zero.
6. **E06.** Use induction on rank to prove all maximal walks return
   zero. Cover stuck states and exclude infinite descent. Test an empty
   walk at zero, a fork with two exits, a missing successor, a choice
   between exit and a loop, and an unreachable cycle.
7. **E07.** Add a finite work queue and a reusable service. Prove a
   decreasing measure or supply a counterexample. State scheduling
   assumptions explicitly. Keep proof height separate from execution
   length and distinguish passive frames from active agents.

**Finish when** the rules and theorems can be checked without any
program-specific inference rule. A single successful run cannot establish
termination. Then extend to finite work queues and active agents with
explicit scheduler assumptions.

### 7. Connect Language, libraries and Verifier

Work from the typed program produced by the current parser.
The [stream contract](stream-copy.md) covers a complete entry call.
Prove general rules for building and discharging obligations against
this contract. Every short write consumes only the accepted prefix.
Release any owned buffer and discharge close obligations on every
return path. State blocking and progress assumptions separately.

| ID | Owner and work | Required check |
| --- | --- | --- |
| V01 | Language defines typed syntax for values, functions, calls, sequencing, results and errors | Reject an ill-typed invocation independently of any specification. Extend the prototype with V01a below |
| V02 | Define evaluation over the typed AST inside SL | [V02a and V02b](#language-first) cover stream statements and pure operators. V02c checks buffered transfers, argument reads, output acknowledgments, selected copy invocations, stdin paths, nonempty stream folds, nested dispatch and CLI exits. Named operand slots and byte lookup are checked. Shared stream state, internal R prefix reasoning and V02d remain open |
| V03 | Libraries model bytes, explicit allocation, buffer contents, aliases, typed views and release | Prove ownership and freshness invariants. Test reuse of an address with a fresh allocation identity |
| V04 | Libraries model named streams and accepted-byte events | Exercise two handles for one stream. Check the buffer and event cases in V04a below |
| V05 | Bind logical values to typed representations | Check construction and observation. Use empty lists and cons cells as a structural example. Keep storage ownership separate |
| V06 | Verifier defines the program judgment and proves rules against all allowed steps | [Entry safety](entry-safety.md) checked for stream statements. Finite local frames and R control edges checked. General resource framing, internal R rules and progress remain open |
| V07 | Verifier generates conditions from the exact typed program and audited bindings | [Four-file replay](buffer-workflow.md) covers finite buffer protocols. [Symbolic paths](symbolic-paths.md) check entry to return with an inductive block. [Folds](stream-fold.md) check repeated blocks. [Protocols](protocol-loops.md) check independent counts, join equations and multi-buffer lifetimes. [Helper contracts](helper-contracts.md) support abstract handles, [sequential composition and reads](helper-input.md). Check byte loads |
| V08 | Check the complete stream function | The scan checks stdin and file operands, totals, status, descriptor and buffer cleanup under declared replies. [Exit proofs](cli-exits.md) cover CLI errors and display paths. Keep safety, partial correctness, termination and leak freedom separate |

Keep ownership in specifications. Failure tests should distinguish
a rejected certificate, an unproved condition and a program counterexample.

Expand Language toward Hindley-Milner inference, algebraic data types,
pattern matching, higher-order functions, general recursion and mutable
references. Justify polymorphic generalization in the presence of mutation.
Start with explicit imports and exports for separate compilation. Defer
structures, signatures and functors as a full SML-style module system.
Grow the [libraries](../libraries/README.md) for
integers, floats, strings, lists, sets and references alongside their bindings.

#### Word sizes and function signatures

**V01a. Planned first target.** Use a 64-bit data model. Keep the
stream ABI's explicit widths, including its 32-bit descriptors and
64-bit offsets. Check each conversion at the binding and ABI boundaries.

| Language type | First representation | Required check |
| --- | --- | --- |
| `byte` | `u8` | Byte encoding round trip |
| `int`, `offset` | `i64` | Signed arithmetic, negative seeks and overflow policy |
| `word`, `size` | `u64` | Bounds on lengths, products and range ends before conversion |
| `ptr` | 64-bit target pointer | Preserve live allocation identity, offset, bounds and alignment |
| `handle` | Opaque, mapped by the binding | Check identity, access mode, lifetime and native descriptor conversion |

Keep explicit signed and unsigned widths of 8, 16, 32 and 64 bits.
Use mathematical integers and naturals in specifications. Prove that
each machine value represents its logical value. Test the extrema,
one past each bound, narrowing and a length that fits `size` but exceeds
a native signed count. Specify whether such a call fails or is split
and account for all observable events.

Write multi-argument signatures with right-associative `->`. Check
partial application, evaluation order and closure lifetime. For a
curried stream operation, supplying a handle alone must produce no I/O.
Check the authority to use the handle and buffer when the call executes.
Copying a closure cannot duplicate a linear permission.

#### Shared stream operations

**V04a. Planned public interface.** The original external operations are
`rngOpen`, `rngDraw`, `rngClose` and `stdoutWrite`. Keep those regression
cases and the new [bootstrap stream ABI](stream-copy.md#implementation-language).
Use the [checked buffer query](memory.md#output-from-a-buffer)
as the first instance of the following design. These are proposed
signatures, outside the current parser.

```text
open  : path -> mode -> result handle
read  : handle -> ptr -> size -> result size
write : handle -> ptr -> size -> result size
seek  : handle -> offset -> origin -> result offset
close : handle -> result unit
```

1. Model stdin, stdout and stderr as inherited handles. Track shared
   stream identities, redirection and ordered events. Test two aliased
   handles and a closed handle. Keep RNG acquisition explicit.
2. Connect the actual stdout loop to `Send.remaining`. Prove that
   output borrows initialized bytes and retries only the unsent suffix.
   Distinguish acceptance from delivery and state progress assumptions.
3. Prove that input needs writable storage and initializes only the
   received prefix. Preserve the suffix and the frame. Define zero-length
   calls, EOF, blocking, short transfers and errors explicitly.
4. Extend to files with open, seek and close. Restrict seeking to
   capable handles. Reuse read, write and close for sockets where
   justified. Leave connection setup and asynchronous transfers to A2-A4.

### 8. Deliver the audited source workflow

Extend the current single-program parser and structural checks using
the [four file roles](architecture.md#gnosis-source-files-and-review)
and the [stream example](logical-apis.md#example-of-an-audited-stream-operation).

1. **S01.** The stream subset supports ASCII namespaces, explicit
   specification dependencies, qualified names and rejection of cycles.
   Extend the resolver to published modules and stable audited interfaces.
   Add dependency metadata for separate builds.
2. **S02.** Elaborate `.spec` with [level checks](two-level-logic.md#definitions-in-one-specification).
   Show human reviewers the resolved terms, definitions, logical level,
   assumptions and theorem statements. Check elaboration against them.
3. **S03.** Elaborate `.bind` into the exact signatures, representation
   relations and obligations. Reject missing public bindings and
   incomplete outcome mappings. The stream subset checks named bindings,
   complete coverage of functions and contracts, and independent proofs
   at `i32 -> i32`. Generalize this to typed R obligations, retaining each
   contract's own preconditions. Audit effective imports with both files.
4. **S04.** The checked stream build elaborates `.impl` once, checks
   the claims and passes the same typed syntax to Compiler. Extend this
   to general R evidence and imported implementation interfaces.
5. **S05.** Permit an agent to change implementation and proof under
   unchanged approved inputs. Recompute affected claims. Reject a
   weakened claim, renamed dependency, stale proof or unverified helper.
   Require renewed review for changed contracts or bindings.
6. **S06.** Reproduce the entire check from a fresh workspace. Accept a
   correct replacement stream implementation. Reject an implementation
   that writes extra bytes to a second stream even if its count is right.

#### Separate verification

The first [interface](../verifier/Verifier/StreamInterface.lean)
covers whole stream entries. The [writer workflow](stream-copy.md#imported-writer)
adds one imported service with a fixed borrowing contract.

1. **S07. Checked for these interfaces.** `--interface` records both
   specifications, bindings, ordered caller imports and the resolved
   exports. `--against` checks the exact inputs and metadata. A trusted
   review must still identify the approved snapshot and tool version.
2. **S08. Checked for the writer.** [Provider.correct](../verifier/Verifier/WriterInterface.lean)
   checks the declared handle, status, writes, replies and SL path.
   [checkCaller](../verifier/Verifier/WriterClient.lean) uses the
   imported signature and contract without the writer source or proof.
   [connect](../verifier/Verifier/WriterLink.lean) discharges the
   assumption and recovers every export, nonvacuity witnesses,
   `Copied` and `Boundary`. The call requires allocation 1 and the
   supported read loop. General contracts, multiple imports and
   recursive dependencies remain open.
3. **S09. In-memory replacement checked.** `Linked.replacement`
   covers both providers against the same checked caller.
   `Linked.replay` proves agreement with a fresh full replay of the
   same texts. The [regressions](../verifier/Tests/Imports.lean)
   reject swapped arguments, premature frees, duplicate sends,
   mismatched evidence and stale IR. The CLI replays proofs in full.
   A persistent evidence format with checked identity remains open.

| Changed input | Required work when other inputs stay fixed |
| --- | --- |
| `.impl` | Rebuild and reverify the changed module, then relink. Reuse callers only if the audited interface and ABI still match |
| `.proof` | Replay changed evidence and affected proof dependencies. Keep unchanged code |
| `.spec` | Review changed obligations and recheck affected proofs, including callers. Reuse code if typed inputs and ABI are unchanged |
| `.bind` | Review changed mappings and recheck affected claims. Rebuild code that depends on changed signatures, layouts or calling conventions |
| Target, toolchain or imported interface | Invalidate dependent artifacts and evidence according to their recorded inputs. Fall back to a clean check if identity is uncertain |

### 9. Connect Compiler and Runtime

The [Linux client](stream-copy.md#build) generates LLVM IR from the
same typed program used by the verifier. Prove lowering preserves the
source guarantee and the linked runtime implements the declared calls.

1. **C01.** State source observations, failures, allowed external calls
   and initial state assumptions. Define a target LLVM IR subset and
   identify undefined behavior that must be ruled out.
2. **C02. Checked through decoded file execution.** [Dispatch](../compiler/Compiler/Dispatch.lean)
   erases embedded callee code and formal names at call sites. Execution
   agrees for all closed typed programs, scripts, arguments, fuel and
   replies. [Units.dispatch](../verifier/Verifier/StreamUnits.lean)
   carries the boundary to that evaluator. [MachineAgreement](../verifier/Verifier/MachineAgreement.lean)
   preserves successful stream runs at the word and slot level.
   [Units.targetGuarantee](../verifier/Verifier/StreamUnits.lean) connects
   the source and its checked renderings. [Blocks.execution](../compiler/Compiler/BlockAgreement.lean)
   extends each structured trace through numbered control flow for all
   replies. [Frames.execution](../compiler/Compiler/Frames.lean) gives
   exact trace agreement for private finite frames at every budget.

   Work toward a relation with the emitted LLVM subset.

   1. **Checked.** [Scalar](../compiler/Compiler/Scalar.lean) selects
      typed operands, named loads and results from block operations.
      Constants stay inline. Void requests have no printed result.
      Checked builds compare the whole text to the AST printer.
   2. **Checked for straight-line code.** [Correspondence](../compiler/Compiler/ScalarAgreement.lean)
      preserves every block temporary and the full request tree,
      including error replies. [Order](../compiler/Compiler/ScalarOrder.lean)
      independently checks definition before use, operand widths and
      fresh contiguous result names. [Rendered](../compiler/Compiler/ScalarFrame.lean)
      connects successful scalar printing to both theorems.
   3. **Checked for abstract named cells.** Typed arguments initialize
      distinct cells. Assignment, extension and scope exit preserve
      the live relation. [Named.checked](../compiler/Compiler/NamedAgreement.lean)
      now gives whole-program interaction tree equality for the module
      feeding the LLVM printer. It covers faults, timeout, calls, loops
      and arbitrary replies. [EntryCase.emitted](../verifier/Verifier/NamedTarget.lean)
      carries every exact client script to that same module.
   4. **Checked for typed replies.** [Named.safeEntry](../compiler/Compiler/NamedSafety.lean)
      excludes target model faults for the i32 entry at every budget.
      Each executed load uses an initialized named cell. All requests,
      arguments and returns have the required widths. This assumes
      typed service answers and permits timeouts. Model physical
      allocas, bounds, alignment, lifetime, aliasing and pointer validity. Use [C02a](#c02a-coordinate-related-contexts)
      where needed.
   5. **Checked for the emitted layout.** [Flat](../compiler/Compiler/Flat.lean)
      independently lays out each definition, including real branch targets,
      fall-through, loop back edges and early returns. Checked builds
      compare the entire definition text. [FlatSafety](../compiler/Compiler/FlatSafety.lean)
      proves unique target resolution, block termination, typed local
      accesses and a bounded aligned frame layout. Assignment preserves
      its correspondence with named memory. This layout witnesses a possible
      placement. The backend chooses the physical addresses.
   6. **Checked for individual segments.** [FlatControl](../compiler/Compiler/FlatControl.lean)
      runs scalar instructions with a finite frame. A selected conditional
      enters its actual branch suffix. A live join and a loop back edge
      target the correct continuation. A return reads its operand and a
      store updates the corresponding slot. Each statement assumes its
      segment is present in the flat function and the current frame
      represents the named memory.
   7. **Checked for argument preparation and return storage.**
      [FlatEntry](../compiler/Compiler/FlatEntry.lean) executes the actual
      parameter stores for typed inputs with distinct parameter slots.
      [FlatCall](../compiler/Compiler/FlatCall.lean) proves that adjacent
      selected argument chunks preserve the first result in a shared
      register bank. It checks the call boundary and stores the returned
      word in the caller's frame for an arbitrary callee continuation.
   8. **Checked for whole programs.** [FlatExecution](../compiler/Compiler/FlatExecution.lean)
      runs the actual instruction suffix. Internal calls retain the caller
      frame and continuation and initialize a fresh frame for the callee.
      [Flat.checked](../compiler/Compiler/FlatSimulation.lean) connects a
      successful checked build to matching finite interaction trees in both
      directions for every input of the declared arity. Timeouts may resolve
      with extra fuel. [Flat.safeEntry](../compiler/Compiler/FlatSimulation.lean)
      rules out model faults at the i32 entry under typed answers.
      [Verified.loopBuild](../verifier/Verifier/NamedTarget.lean) carries the
      same path, payloads and result through this runner.
   9. **Checked for the emitted instruction subset.** The
      [reader](../compiler/Compiler/IRReader.lean) parses the actual file.
      [Validity](../compiler/Compiler/IRSafety.lean) proves each register
      use has an earlier definition of the right type, each target resolves
      once and supported scalar operations are defined on ordinary typed
      inputs. [IR.checked](../compiler/Compiler/IRAgreement.lean) proves
      both directions of complete trace agreement between the input
      machine and the file interpreter for an i32 entry. The entry name
      comes from the program. The private prelude and decimal helper are
      matched literally. The checker does not interpret their bodies.
   10. **Open.** Relate this [restricted semantics](../compiler/README.md#decoded-file-execution)
       to an independent LLVM semantics. Start with the integer fragment,
       then memory and branches. Handle poison, undef, provenance, physical
       allocation, alignment, lifetime and the target layout. Preserve the
       text check across any future linking or optimization.
3. **C03. Checked for stream declarations.** [ABI.linkage](../verifier/Verifier/StreamABI.lean)
   connects every external stream call in decoded code to the typed C
   declaration table and the exact header compiled into the runtime.
   Check native calling conventions, foreign data layouts, lifetimes,
   marshalling and error behavior separately. Entry and service
   implementations still need behavior proofs.
4. **C04.** Prove preservation for each lowering step, then compose.
   Test both successful calls and error paths. Keep optimizations
   outside the verified path until individually justified.
5. **C05. Checked for the buffer simulator.** [WindowReplay](../verifier/Verifier/WindowReplay.lean)
   proves refinement and replay of the SL buffer projection, including
   arbitrary external bytes, partial writes, failures and release.
   [WindowAdapter.source](../verifier/Verifier/RuntimeWindow.lean) checks
   the guard header included by the Linux runtime.
   [Linked.agreement](../verifier/Verifier/ChainRegistry.lean) preserves
   success, rejection, calls, history and live slots through the linked
   list model. Empty final slots imply an empty list. The allocation
   check covers header size and token exhaustion.
   [TransferLoop](../verifier/Verifier/TransferLoop.lean) checks the
   literal retry header, erases interrupts from accepted runs and
   preserves outcomes when arbitrary finite retries are inserted.
   [Physical](../verifier/Verifier/Physical.lean) now relates the list
   to disjoint ranges. It proves interior bypass and preservation of all
   other readable bytes. [PointerLinks](../verifier/Verifier/PointerLinks.lean)
   checks the field-level search and single incoming link update, including
   removal of the head. [PointerBytes](../verifier/Verifier/PointerBytes.lean)
   checks little-endian link updates and rejection of a second free.
   [Schedule.checkedRegistry](../verifier/Verifier/RegistryBytes.lean)
   carries the byte image through all memory calls. Each release executes
   the [generated unlink instructions](../verifier/Verifier/Unlink.lean).
   [Schedule.checkedLifetime](../verifier/Verifier/RegistryLifetime.lean)
   rules out orphan headers in the model. Next relate the rendering
   and pointer lifetimes to C. Reproduce the native
   case with `make test-streams`. Check actual read and write calls against the attempt model,
   including errno, partial results and failures. C execution, the OS
   and delivery remain trusted.
6. **C06. Checked for buffer and byte interactions in the file
   model.** [Inclusion.inclusion](../verifier/Verifier/FileInclusion.lean)
   reconstructs the protocol path, SL execution, cleanup, status and
   byte guarantees from the decoded program and modeled services.
   [Verified.included](../verifier/Verifier/NamedTarget.lean) also proves
   the set of executions is inhabited. See [conditions](byte-windows.md#starting-from-the-file).
   [Inclusion.continuation](../verifier/Verifier/FilePrefix.lean) proves
   that every legal finite prefix between calls has a completion from
   the same live list, preserving the input and interruption history.
   An in-flight syscall, divergence and delivery are outside this result.
   Extend the converse to [whole drivers](#next-priority-for-v08-and-c06)
   with descriptor and argument services, then separately compiled modules.
   Prove the native
   implementation refines the modeled service before lifting inclusion
   to Linux. Track callback, cancellation and cleanup behavior for
   asynchronous extensions.
7. **C07.** Publish the verified boundary per service. Distinguish
   machine-checked refinement, enforced limits and assumed conformance.
   Include hardware, firmware, OS, native libraries, Clang and the LLVM
   backend. Compare linked traces with the audited stream contract.

**Finish the stream example when** every observable trace of the linked
program at the verified boundary is allowed by the audited model under
the listed assumptions. Verify accepted bytes, cleanup and error paths.
Delivery and progress require separate guarantees. Expand the language,
targets and services only with corresponding evidence.

#### Separate compilation and verified linking

1. **C08. Tested for two stream modules.** The
   [Makefile test](../tests/integration/imported-writer.sh) compiles the
   caller before the writer is present. It reuses that object with two
   writers. [Compiler.separate](../compiler/Compiler/Modules.lean)
   proves the generated definitions agree exactly. Broaden this after
   C03 to more signatures and modules.
2. **C09. Checked through IR identity.** `--check-link` checks the
   sources, proofs, exact imported body and both LLVM texts. It does
   not inspect native object files. Next match each import to one export with the
   required type, ABI, contract and evidence for the actual implementation.
   Reject missing or duplicate symbols, incompatible layouts, stale
   objects and undisclosed foreign dependencies. Compose S08 with C04
   and C06. Prove that discharging the import assumptions preserves
   the caller's guarantees and that every linked observable trace is
   allowed by the entry contract, under the stated runtime assumptions.
   State this theorem at the modeled IR boundary. Native linking, Clang
   and the LLVM backend remain explicit trust assumptions.
3. **C10. Extend the calling convention.** Specify partial application,
   closure environments and their lifetimes across modules. Compare a
   uniform representation with specialization for polymorphic exports.
   Test one imported function at two types and a partially applied
   function crossing a module boundary. Prove representation and call
   preservation before claiming these cases support independent builds.

#### Makefile builds

An application developer should be able to write a small GNU Makefile
using installed command-line tools. Keep the root Makefile as the
toolkit entry point. Lake builds the tools themselves. The current
[single-program client](stream-copy.md#build) already
builds with an application Makefile. The [two-unit test](../tests/integration/stream-client/Makefile)
has explicit prerequisites, out-of-tree builds, separate code and proof
targets, atomic IR publication and a no-work second build. It always
checks IR contents at verification time. The remaining work includes
generated dependencies, tool and flag tracking and release validation.

1. **B01. Expose file inputs and outputs.** Provide noninteractive
   commands for interface generation, type checking, obligation
   generation, proof checking, compilation and link checking. Accept
   explicit paths, support out-of-tree builds and return nonzero on
   failure. Publish outputs atomically. Give each target one writer.
2. **B02. Generate Make dependencies.** Use the same import resolver
   as S07 to emit Make-compatible `.d` files. Load them with
   `-include`. Ensure Make discovers imports on the first parallel
   build and refreshes them when resolution changes. Track tool versions,
   target and flags as explicit prerequisites. Preserve timestamps on
   unchanged public interfaces so private edits stay local.
3. **B03. Separate code and proof targets.** Let `make` build the program
   and `make check` validate its obligations, provider evidence and link
   assumptions. A verified release must satisfy both. Check artifact
   identities even when Make considers a target current. A timestamp
   or an empty success file cannot establish correctness.
4. **B04. Exercise a real client Makefile.** Run a clean `make -j` with
   installed tools outside the Gnosis checkout. Require a second build
   to do no work. Apply each S09 edit, record which commands run and
   compare the results with a clean build. Delete a dependency, change
   an import, interrupt compilation and submit a bad proof. A failed
   check must never publish a verified release.

Example prerequisites for a caller that imports a writer follow below.
These names are illustrative generated artifacts under `build/`. The
four source file roles stay unchanged. The dependency generator supplies
imported prerequisites. The application Makefile supplies recipes.

```make
build/caller.typed: caller.impl build/caller.types build/writer.types
build/caller.ll: build/caller.typed build/caller.abi build/writer.abi
build/caller.o: build/caller.ll
build/caller.claims: build/caller.typed build/caller.contract build/writer.contract
build/caller.checked: caller.proof build/caller.claims
build/app: build/caller.o build/writer.o build/runtime.o
build/app.checked: build/app build/caller.checked build/writer.checked build/link.inputs
```

Generate `.types`, `.abi` and `.contract` from the same resolved
interface. Record selected objects, providers, foreign assumptions and
tool settings in `link.inputs`. The caller never needs `writer.impl`
or `writer.proof` to produce its own object or conditional proof.

#### C02a. Coordinate related contexts

Use this experiment when C02 needs a relation between environments.
Start with a one-to-one toy renaming. Use [Section 5](https://arxiv.org/pdf/2407.06625#page=10)
and [T03b](roadmap-tensor.md#t03b-recover-ordered-partitions).
This example does not require linear typing in Language.

1. Define a list relation that adds aligned rows `bind(x,t)`,
   `maps(x,y)` and `bind(y,t)` to source, mapping and target lists.
   Check fresh keys in each namespace. Lift the relation by one
   permutation per list with a common witness of row alignment.
2. From selection of a mapping, recover matching selections in both
   other contexts and prove their remainders are still related.
3. Given a split of one context, recover its ordered partition. Route
   whole rows together, then convert the two other partitions back to
   permutations. The target for a source split is

```text
Related(S,M,T) -> Split(S,S1,S2) ->
  exists M1 M2 T1 T2.
    Split(M,M1,M2) and Split(T,T1,T2) and
    Related(S1,M1,T1) and Related(S2,M2,T2)
```

4. Permute all three inputs differently in a positive test. For
   `x -> u` and `y -> v`, splitting off `x` must allow a matching
   split with `u`. A separately supplied split pairing `x` with `v`
   need not work. Prove an alignment condition before using two fixed
   splits. See [Section 5, note 3](https://arxiv.org/pdf/2407.06625#page=11).
5. Identify the actual compiler relation. If a source variable maps
   to several locations or disappears, revisit the row definition
   and prove the corresponding selection and split laws. Record the
   simulation and preservation proofs separately.

## Future logical API and concurrency program

These tracks refine milestones 6 through 9. See the [API obligations](logical-apis.md#required-metatheorems-and-acceptance-gates)
for API-1 through API-8. The [checked subset](api-adequacy.md) covers parts of A0, A1 and A5. A first stream implementation
can proceed independently of device and weak-memory research.

| Track | Work and evidence | Depends on |
| --- | --- | --- |
| A0 | Review internal definition, typing, positivity, support and adequacy requirements | Checked interpretation of the selected theories and their proof interfaces |
| A1 | Typed transitions, finite runs, permutation and fresh-name laws, conditional framing | A0, API-1 through API-4 |
| A2 | Extend the [shared stream operations](#shared-stream-operations) to submission, pending ownership, completion, cancellation and failure. Return buffer permissions only after further device access is ruled out | A1, V04a, API-3 and API-4 |
| A3 | Language evaluation, spawn/join/yield and result ownership under nondeterministic sequential consistency. Prove all-schedule safety | A1 and A2, API-2 through API-5 |
| A4 | Synchronization, invariants, fractional permissions, atomics, channels, shared memory, accelerators and networks. Study weaker memory models separately | A3, API-3 through API-5 |
| A5 | Prove interpreter correctness for a stated executable subset. Provide simulation and record/replay tests | A1 and the selected API, API-6 |
| A6 | Native, remote or composed implementations, ABI and compilation, refinement over states, events, failures and resources | Selected APIs and concrete targets, API-7 |
| A7 | Maximal runs, deadlock, fairness, termination and liveness under stated assumptions. Prove progress-sensitive refinement when required | Relevant transition and implementation theories, API-8 |

Reject duplicate collection and join, early release of in-flight buffers,
cancellation confused with cleanup, blocked input confused with EOF,
acceptance confused with delivery, conflicting frames and lost cross-stream
order. A single successful schedule cannot establish universal safety.

## Separate research and verification

Reopen each investigation when a concrete goal depends on it.

- [Guarded sweep termination](logic-milestones.md#remaining-goal-for-the-original-sweep-strategy)
  would remove the exhaustive search fallback. The candidate and cost
  arguments have separate outstanding obligations.
- [Eager inversion](quantified-certificates.md#optional-eager-inversion)
  through any fixed depth is checked. A fully eager proof for every
  derivable sequent remains open.
- [Reverse conservativity](conservativity.md) for the old positive calculus
  remains open. It concerns a different translation from milestone 3.
- Nominal-set representation, stronger resource completeness, unrestricted
  invariant leastness, proof-size bounds and practical performance require
  their own statements and evidence.

For every proof milestone run `make check`. Add positive and negative
regressions, `#print axioms` and checked dependency bounds. Follow the
[verification standards](../AGENTS.md#verification). Update this schedule
with the exact checked statement, assumptions and unresolved cases.
