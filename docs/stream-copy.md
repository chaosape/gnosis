# Building a Linux stream program

## What a checked build guarantees

For `cat`, start with the [Gnosis selection and run proofs](linked-proofs.md)
and their [shared soundness theorem](../verifier/Verifier/SelectorUniversal.lean).
These cover every successful leaf invocation within the argument
bounds and every compatible finite session within the copy limit.
The Linux entry `gnosis_main` calls the [Gnosis.Cli](../libraries/cli/README.md)
selector `gnosis_inputs` on the original arguments. It handles help,
requests the suffix with `selectInputs` and passes its count to `copyInputs`. The [reviewed policy](../libraries/cli/README.md#reviewed-commands)
in the specification must match the reference behavior of the command.
The implementation generates help and usage. Display requests and rejected invocations exit
before copying and are outside this theorem. The checker replays the
copy proof with the selector and CLI controller in the same function
table used to generate LLVM. The binding names `copyInputs`, whose
argument counts selected operands. The checker also validates the
driver calls, branches, arguments and return against the resolved AST.

Both utility specifications also require [entry executions](../libraries/cli/README.md#required-entry-executions)
in ordinary proof checking and builds. The cat cases exercise a
dash-prefixed filename after `--` with a short write, and allocation
failure on stdin. The wc cases exercise a word across reads, failed
output with cleanup and allocation failure. These checks assume the
non-argument service replies and cover only the listed scripts.

To inspect one particular invocation as well, append `--` and the
program arguments to [the CLI proof command](../libraries/cli/README.md#checking-a-selector).
[CliCopy.Checked.operands](../verifier/Verifier/Selector.lean) checks
the selector in SL against the declared command. The
[driver theorem](../verifier/Verifier/InputDriver.lean) composes its
reads, the modeled suffix selection and the copy session into a single
SL execution of `gnosis_main`. The interpreter, structured machine and
finite-frame block machine follow this same schedule and return the
copy status with sufficient fuel. For every admitted
session with the write restrictions below, attempted opens name an
ordered prefix of the operands. Success visits every position. This
counts failed opens and repeated names and permits an empty prefix
on allocation failure. No operands means implicit stdin.

[Invocation.allOperands](../verifier/Verifier/SelectorOperands.lean)
covers all NUL-free filenames at one checked count when a leaf
invocation starts with `--` and every probe reads that argument.
[Command exits](cli-exits.md) cover help, usage and rejection
through the input selector and its caller. Native startup, descriptor
duplication for `-` and file lookup remain open.

[CliCopy.Checked.transfers](../verifier/Verifier/CliCopy.lean) identifies
the same compiler input and bound entry. For each session in range it
constructs a [linked SL execution](../verifier/Verifier/CopyTransfers.lean)
starting with an empty private heap. The return status, descriptor
protocol and buffer path agree on every call. Input and accepted output
match the session. The final heap is empty or contains one retired slot.
This includes allocation refusal, missing files and read and close errors.
If a write stops the copy, its result must be zero or -1. The older
session relation permits any negative write error. `Buffer.possible`
proves the exact restriction for replay with positive capacity below 2^63.

The count in a read reply does not identify its bytes. The existence
proof above chooses the session's bytes. Independently,
[Buffer.preserves](../verifier/Verifier/CopyConservation.lean) covers
every linked execution with those calls. Its own accepted bytes followed
by a suffix of the specified pending length equal its own received bytes.
On success, the two histories have identical byte sequences. This concerns
acceptance, with no guarantee of external delivery.
[Buffer.guarantee](../verifier/Verifier/CopyCleanup.lean) also proves
that every compatible execution from an empty heap ends with no live
buffer. The calls determine allocation identities and capacities even
when different byte contents are possible. `stdinTransfers` and
`fileTransfers` construct successful examples for arbitrary finite stdin
and every nonempty file list below the count limit.

For a standalone copy see [Emitted.sourceGuarantee](../verifier/Verifier/StreamGuarantee.lean).
For the bound Linux entry, every admitted finite session below the argument
limit has a terminating source execution with exactly the required calls
and exit status. Every run with enough interpreter fuel returns.
`Copied.allReturns` also covers any earlier return. It has that same
status, consumes the entire schedule and preserves all other interpreter
state. Lower fuel can still cause an interpreter error.
On success stdout accepts all received bytes in order.
On failure the accepted bytes are a prefix and the rest are accounted for.
The same calls respect the input descriptor protocol, release the buffer
and request only the unwritten suffix of the latest read. The theorem
also identifies the typed program supplied to the LLVM generator.

`Emitted.entryAgreement` covers the actual bound
entry even outside the session protocol. For any count, finite list of
calls and i32 status, the checked path exists exactly when the source
interpreter returns that status and finishes with the empty reply list
and otherwise initial state at every sufficiently large fuel value.
The count is converted to i32. Both sides can reject a schedule.
Only the admitted sessions have the copy guarantee above.

For example, after a three-byte read followed by a one-byte write, the
client can request the two remaining bytes at offset one. Asking for
three bytes at that offset would fit in the allocation but violate the
[latest-read bound](../verifier/Verifier/StreamWindow.lean). The theorem
covers every prefix of each admitted finite session.

The input bytes are supplied by the session. The source interpreter
checks call arguments and replies, including byte counts. The SL memory
model connects those same calls to the byte contents. The
[structured target](#structured-target) and
[block target](#numbered-blocks-and-finite-frames) also make these
requests and return the same status. See the [proof boundary](#proof-boundary)
before drawing conclusions about native execution.

## Which proofs belong in Gnosis

Use SL to describe execution and consumption of resources. Use R to
reason about those judgments and about properties of all inputs.
The logic in which a proof is checked and the language used to write
the proof are separate choices. For example, [SessionEntry.proof](../verifier/Verifier/SessionEntry.lean)
constructs a derivation in higher-order R using Lean syntax. A theorem
about what every accepted derivation guarantees is a Lean metatheorem.

For an example written directly in Gnosis, see the two-module caller's
[Copy.spec](../tests/integration/stream-client/Copy.spec) and
[Copy.proof](../tests/integration/stream-client/Copy.proof). The client
proves this claim before either writer implementation is available.

```text
ensures drained : not stopped io -> accepted io = received io
```

A read or close error can set the failure flag after bytes have been
accepted. The claim still applies if writing did not stop. A failed
write may leave a suffix, so failure alone cannot imply this claim.

The client supplies a five-case induction for `accounted`. Its join
case uses the running premise for the earlier input to remove that
input's pending suffix. The last two lines of reasoning substitute the
empty suffix into the balance equation and remove the trailing empty
list. The checker checks the branches in the byte-sequence fragment
of R. The generic induction bridge applies to every admitted session.
Neither this invariant nor its proof needs a new Lean theorem.

Today the four-file language exposes only part of R. The execution
obligation still uses `copyWith` or a supported inline strategy.
A new program with unrelated control flow needs more support. The
next proof-language task is to expose general loop and call obligations
so the client can supply the derivations, keeping the soundness of the
translation and the checker in Lean.

## Finite prefixes and progress

[Emitted.environmentGuarantee](../verifier/Verifier/EnvironmentGuarantee.lean)
covers the same bound source, compiler input and contract. Start the
[environment](../verifier/Verifier/StreamEnvironment.lean) at the actual
argument count. Each step picks just one call and reply. A read includes
the supplied bytes. A positive write observes exactly the accepted bytes.
The next request depends on the current state, including the outstanding
suffix and the file still owed a close attempt. A prefix can end anywhere.

[Environment.exact](../verifier/Verifier/EnvironmentCoverage.lean)
proves both directions. Complete interactions give precisely the finite
sessions, with the same calls, received and accepted bytes, pending suffix
and flags. Neither the step relation nor its progress proof consults the
session predicate or interpreter.

For every permitted prefix within the argument bound, `Boundary` gives
the following guarantees.

- Concatenating accepted bytes, bytes left unsent on failure and the
  live write suffix recovers all input so far, in order. These are
  independent projections of the [events](../verifier/Verifier/EnvironmentPrefix.lean).
  For example, after reading [65,0,66] and accepting [65], the live
  suffix is [0,66]. A zero write moves it to the unsent history.
- [Run.memory](../verifier/Verifier/EnvironmentMemory.lean) constructs an
  authorized path for exactly those calls from empty storage. A buffer
  can still be live. In a writing state its unread slice contains exactly
  the pending bytes. This proof needs no completion. The write windows
  also hold. That separate proof extends the prefix, then restricts safety.
- Given any permitted next event, the interpreter on just the prefix
  eventually consumes every supplied reply and reports missing evidence
  for that next operation. [ReplyPrefix.truncate](../verifier/Verifier/ReplyPrefix.lean)
  proves this at every fuel level where a chosen completion succeeds.
  This diagnostic names the operation. Exact arguments are checked
  when the next reply is supplied. It does not represent a native error.
- A terminal prefix has the full `Copied` guarantee. For a nonterminal
  prefix, at least one next reply is possible without more input.
  [Run.finishes](../verifier/Verifier/EnvironmentProgress.lean) proves
  termination for every choice if each call returns a permitted response
  and the remaining number of input bytes has a finite bound. Starting
  with n arguments and B bytes read, at most 6 * (n + 1) + 1 + 2 * B
  completed calls are possible. No bound on elapsed time follows.

This models the stated sequential interface. An OS or native adapter
still needs to establish conformance. Blocking forever, unbounded input
and delivery beyond the output interface have no termination or delivery
guarantee here.

## Build

The first downstream client is `gnosis-linux-utilities/cat`. Its
Makefile uses the Gnosis checkout next to it. The utility supplies no
Lean code, C entry point or handwritten LLVM.

```sh
make linux-tools
cd ../gnosis-linux-utilities
make -j4
printf 'hello\n' | ./build/cat
make check
```

`make linux-tools` builds `gnosis-compile`, `gnosis-workflow` and
`build/libgnosis-linux.a`. A client can also invoke these tools directly.

```sh
cli=../gnosis/libraries/cli/Cli
gnosis-workflow --build cat/cat.impl cat/cat.spec cat/cat.bind cat/cat.proof build/cat.ll \
  --cli "$cli.impl" "$cli.spec" "$cli.bind" "$cli.proof" \
  --import ../gnosis/libraries/streams/History.spec
clang -c build/cat.ll -o build/cat.o
cc build/cat.o ../gnosis/build/libgnosis-linux.a -o build/cat
gnosis-workflow --prove cat/cat.impl cat/cat.spec cat/cat.bind cat/cat.proof \
  --cli "$cli.impl" "$cli.spec" "$cli.bind" "$cli.proof" \
  --import ../gnosis/libraries/streams/History.spec
```

## Reviewed interfaces

Resolve the reviewed texts independently, before choosing code or
proof. From the utilities checkout, generate a candidate for review.

```sh
wf=../gnosis/.lake/build/bin/gnosis-workflow
lib=../gnosis/libraries/streams/History.spec
cli=../gnosis/libraries/cli/Cli
mkdir -p build
"$wf" --interface cat/cat.spec cat/cat.bind --import "$lib" > build/candidate.json
```

[Interface.resolve](../verifier/Verifier/StreamInterface.lean) checks
the dependency graph, contract and binding names, bounds, presence of
an execution claim and both directions of the session policy. Binding
syntax fixes the current representation to an i32 argument count and
an i32 status. Resolving alone says nothing about an implementation.

The generated JSON records the qualified targets, contract names,
bounds and claim names alongside the full specification, binding and
ordered dependency texts. Review those texts, including the definitions
behind the labels. Keep the approved copy separately from candidate
output. For example, given an approved copy at `review/cat.json`, run

```sh
"$wf" --prove cat/cat.impl cat/cat.spec cat/cat.bind cat/cat.proof \
  --cli "$cli.impl" "$cli.spec" "$cli.bind" "$cli.proof" \
  --against review/cat.json --import "$lib"
"$wf" --build cat/cat.impl cat/cat.spec cat/cat.bind cat/cat.proof build/cat.ll \
  --cli "$cli.impl" "$cli.spec" "$cli.bind" "$cli.proof" \
  --against review/cat.json --import "$lib"
```

The snapshot covers the copy interface. Review the CLI files separately.
Pass `--against` before any imports. The [comparison](../verifier/Verifier/InterfaceReview.lean)
checks both the decoded inputs and the regenerated text. Even a changed
comment or reordered dependency invalidates this exact snapshot. The
checker still resolves the real inputs, checks every submitted proof and
compiles the actual checked program. Existing builds without this option
verify their current inputs without comparing them to an earlier review.

[Verified.replacement](../verifier/Verifier/StreamReplacement.lean)
proves that two successful providers matching one snapshot have the
same resolved exports. For each export, both meet its signature, full
contract and prefix guarantees. The theorem compares checked sources
in one version of the semantics. The snapshot is generated metadata.
It cannot authenticate its own approval, freeze the toolchain, establish
native conformance or justify skipping verification. The separate
[reuse theorem](#reusing-a-checked-client) requires the actual proof
of the client.

## Implementation language

[ML](../language/Language/ML.lean) parses one or more typed functions with
`let`, `val`, local `ref` cells, dereference, assignment, sequencing,
conditionals, while loops, integer addition and subtraction, selected
comparisons and nested comments. Applications use space-separated
arguments and must supply all parameters. Place consecutive `fun`
declarations in one file. The entry is `gnosis_main` if declared, otherwise
the first function. An earlier local `i32 -> i32` function can be called
in a `val` binding or in statement or return position. The stream
operations are built in. A caller can also bind the i32 result of a [qualified writer call](#imported-writer)
with two i64 arguments. The initial subset has no
escaping references, higher-order closures, partial application, user
defined modules or general type inference. It elaborates to the existing
typed imperative AST. The older example syntax remains supported.

[Core](../language/Language/Core.lean) supplies a single table of stream
signatures to the parser, type checker and LLVM generator. In the first
Linux ABI, `gnosis_main : i32 -> i32` takes the raw argument count
without the program name and returns a process status. Only an explicit
`selectInputs` call changes the [runtime](../runtime/README.md) view.

| Operation | Meaning |
| --- | --- |
| `bufferNew : i64 -> i64` | Allocate a positive capacity. Return a fresh positive token or a negative error |
| `bufferFree : i64 -> unit` | Retire a live buffer token |
| `selectInputs : i32 -> i32` | Select a one-based suffix once. Return the new count or -1 on rejection |
| `openInputArg : i32 -> i32` | Open the file at a one-based argument index. In the selected input view, `-` duplicates stdin |
| `streamRead : i32 -> i64 -> i64 -> i64` | Read from a descriptor into a buffer up to a positive limit. Return a count, zero for EOF or a negative error |
| `streamWrite : i32 -> i64 -> i64 -> i64 -> i64` | Borrow the latest read at a checked offset and count. Return the accepted count or a negative error |
| `streamClose : i32 -> i32` | Close an opened descriptor once |
| `reportError : i32 -> unit` | Request a diagnostic on stderr. A positive argument identifies the path |

These are bootstrap ABI widths. Opaque language handles, general typed
results and unsigned sizes from the [target plan](roadmap.md#word-sizes-and-function-signatures)
remain open. Native buffers are single-threaded. The
[adapter](../runtime/platforms/posix/streams.c) checks tokens, capacity
and the latest readable range. A short read invalidates the previous
tail for output. The [launcher](../runtime/platforms/posix/entry.c)
keeps file descriptors separate from inherited standard streams.

## Four source roles

Run `make prove-cat` in the utilities checkout. It reads the
four client files and their explicit dependencies and invokes `gnosis-workflow --prove`. The files share
[ASCII tokens](../language/Language/Tokens.lean). Each grammar has its
own parser and result type. Each parser must consume the entire file.

| Input | Parser | Checked use |
| --- | --- | --- |
| .spec | [parseSpecifications](../verifier/Verifier/StreamSpecification.lean) | Named contracts, numeric bounds, named postconditions, quoted SL sequents |
| .bind | [parseBindings](../verifier/Verifier/StreamBinding.lean) | Contract and function names at the current i32 to i32 ABI |
| .impl | [parseProgram](../language/Language/Source.lean) | The same typed syntax used for compilation. The ML grammar lives in [ML](../language/Language/ML.lean) |
| .proof | [parseProofs](../verifier/Verifier/StreamProof.lean) | Named proofs, induction cases, equality calculations and SL proof trees |

### Namespaces and imports

An optional file header declares one dotted namespace and its direct
imports. For example, the utility specification begins with

```text
namespace Linux.Cat
import Gnosis.Stream
import Streams.History
```

The binding uses fully qualified names.

```text
import Linux.Cat

bind Linux.Cat.cat = Linux.Cat.copyInputs : i32 -> i32
```

The namespace identifies the source function. The Linux entry
`gnosis_main` calls the bound `copyInputs` function on successful selection.
ML imports the built-in stream operations. The proof
imports the checked stream theorems. The same built-in namespace provides
the specification vocabulary. Headerless files retain the bootstrap
syntax.

Supply each external definition file with `--import FILE` and list it as
a Make dependency. The [resolver](../verifier/Verifier/StreamModules.lean)
uses these explicit inputs. Each library has a namespace, optional
imports and ordered definitions. For example,
[Streams.History](../libraries/streams/History.spec) supplies the condition
on stopped transfers. Definitions capture their own module environment.
A direct import exposes qualified names and unambiguous short names.
Transitive dependencies are private. Missing, cyclic, duplicate and
unreachable libraries fail. The accepted submission retains the parse
equation for the actual imported texts. Review them alongside the root
specification. Automatic discovery, package version locks and linking
separately compiled implementation modules remain open.

### Multiple bindings

Repeat the existing declaration once for each contract in the same
`.bind` file. For example, a client can require a general contract and
a separate stdin contract for one function, and bind a third contract
to a function that uses a smaller buffer.

```text
bind cat = gnosis_main : i32 -> i32
bind stdinOnly = gnosis_main : i32 -> i32
bind smallCopy = copySmall : i32 -> i32
```

Put three complete `spec NAME ... end` blocks in the `.spec` file and
three `proof NAME ... end` blocks in the `.proof` file. The command
stays the same. Each name must occur exactly once in each role. Block
order is independent. Inside a proof the claims follow their declared
order, so later deductions can cite earlier ones. Definitions and lemmas
are local to a block. Each contract keeps its own bounds, session policy
and required execution claim. For instance, `stdinOnly` can require
`count < 1` without restricting the sessions checked for `cat`.

The [linker and checker](../verifier/Verifier/StreamWorkflow.lean)
type checks the program and requires at least one binding for every
function. It selects each target in the same function table and rejects
the whole submission if any proof fails. `Verified.sound` checks the
four parse results, typing, target signature and contract for each
binding. `Verified.everyContract` gives the converse coverage guarantee
that every supplied contract has a checked target. The
[regressions](../verifier/Tests/Streams.lean) include reordered blocks,
shared functions, mismatched targets and missing proofs.

## What the contract quantifies over

`orderedStreams count calls io` is a client definition. It admits
allocation failure, one stdin session when count is zero, or ordered
operands starting at one when count is positive. The client defines
`capacity` separately. [StreamPolicy](../verifier/Verifier/StreamPolicy.lean)
checks both directions against the library's inductive
[Session](../verifier/Verifier/CopyProtocol.lean) relation. Dropping a
failure case would invalidate that comparison. The contract ranges
over all its finite derivations. The program does not supply a list
of test cases or choose its replies. The outer binders are fixed. Local definitions have typed parameters
and client-chosen names. A natural count less than 2147483647 leaves room for the
one-past-last index. Capacity is positive and fits a signed 64-bit count.

- `Inputs` selects stdin at index zero or visits the file arguments in
  order. Open failures issue a diagnostic and allow later files. Each
  successful open has a close attempt. Stdin is borrowed.
- `Reads` admits every positive read length up to capacity, EOF and
  read error. Each chunk supplies actual bytes. Input errors and close
  failures set a sticky failure flag.
- `Drain` permits every positive prefix of the remaining request.
  Only a fully drained chunk permits another read. A zero or negative
  write stops the copy and leaves the unsent suffix as a logical value.
- Allocation failure reports an error. Successful allocation issues
  token 1 and requires a final release, even on an output error.

`calls` gives the exact required requests and replies. `io` records
bytes received, bytes accepted, the pending suffix and the two flags.
The named obligations of cat cover the following results.

1. `execution` requires the interpreter to return the indicated status
   after consuming precisely those calls, with no leftover script or
   legacy events. The [execution proof](../verifier/Verifier/CopyExecution.lean)
   uses [control rules](../verifier/Verifier/StreamControl.lean)
   and induction for [writes](../verifier/Verifier/CopyWrites.lean),
   [reads](../verifier/Verifier/CopyReads.lean) and
   [files](../verifier/Verifier/CopyFiles.lean). Every finite session has
   its own sufficient fuel bound. All larger bounds work too.
2. `resources` constructs a [memory path](../verifier/Verifier/StreamMemory.lean)
   from empty storage and empty histories to the specified received and
   accepted bytes with no live allocation. The path follows those same
   calls. Successful allocation, filling a buffer from a read, sending a
   slice to stdout and releasing memory each require both SL derivations
   below. Other calls are control events in this projection.
3. `descriptors` requires `{ [] ; [] |- descriptorTrace calls }`. The
   [SL clauses](../libraries/Libraries/Streams.lean) track allocation,
   borrowing stdin, opening and reading the selected file, close attempts
   and buffer release. A close error consumes the modeled capability.
   The [projection](../verifier/Verifier/StreamDescriptors.lean) preserves
   descriptor identity and deliberately forgets byte counts.
4. `balance` gives equality of byte sequences, including order and duplicates.
5. `drained` excludes pending bytes whenever output has not stopped.
6. `success` gives exact equality of accepted and received bytes on success.

The [coverage proof](../verifier/Verifier/StreamCoverage.lean) constructs
a successful session for each finite stdin string and each nonempty
list of finite file contents in the argument bound. It uses one-byte
chunks as witnesses. The universal obligations apply to all admitted
partitions, including failed sessions. `Emitted.sourceGuaranteeR` also
provides `Witnesses` for that same checked entry and contract. Allocation
can fail for any allowed argument count. After any accepted byte prefix,
a final nonempty chunk up to capacity can encounter a zero or negative
write reply. The witness retains that chunk as pending, reports the
failure and releases the buffer.

## Session induction in R

For example, consider reading two bytes, writing the first byte and
receiving zero on the retry. The second write has offset one and length
one. The final report and release are part of the call list. The
[regression](../verifier/Tests/Streams.lean) builds this proof directly
and rejects a claim that the zero reply drained the bytes.

[SessionLogic](../verifier/Verifier/SessionLogic.lean) defines five
predicates in one least fixed point of higher-order R. Their arguments
encode the entire local judgment, including residual calls. The
[encoding](../verifier/Verifier/SessionCode.lean) is injective.

| Predicate | What the proof accounts for |
| --- | --- |
| Drain | Offset, remaining bytes, each reply, accepted bytes and unsent suffix |
| Reads | Capacity, input index, descriptor and all chunks through EOF or failure |
| Input | Borrowed stdin or one open, reads and a close attempt on the same descriptor |
| Inputs | Ordered inputs, stopping on output failure and joining only while running |
| Session | Allocation failure or allocation, the chosen inputs and release |

Each R derivation may use a finite list of ground facts. Lean validates
each [local edge](../verifier/Verifier/SessionEdges.lean). For example,
a positive write of k bytes must fit the request, advance the offset by
k and leave the corresponding byte and call suffixes. This supplies
only the link to the next judgment. R must prove that judgment. No
assumption may assert the invariant, a recursive premise or a whole
execution. The ground facts are reusable reasoning hypotheses. Linear
ownership is checked by the separate SL resource judgments.

[Protocol.inductionProof](../verifier/Verifier/SessionLogic.lean) is a
closed, cut-free R derivation for each unary R formula I and each slot.
It proves that closure under five cases implies I for every index
satisfying the predicate. The choice of I is made in Lean. In the
[interpretation](../verifier/Verifier/SessionEvidence.lean), the five
cases are empty, blocked, emit, fault and join. A step with no byte
change can emit an empty prefix. A fault before any data starts from
an empty drain. Joining chunks requires an empty write remainder.
Joining inputs requires the earlier input to be running.

[Protocol.ground_iff](../verifier/Verifier/SessionDerivation.lean)
relates every ground tree and slot to the exact original protocol
judgment. It excludes malformed trees and wrong slots. Reflection
also handles arbitrary closed lambda witnesses through their observed
trees. [SessionElimination](../verifier/Verifier/SessionElimination.lean)
derives the earlier layer-specific case rules. The combined entry
uses closed R inductions for control, resources, descriptors and
accounting. The
[dependency audit](../verifier/Tests/Axioms.lean) checks that these
proofs and the client invariant checker use R induction without
falling back to the reference Lean induction or recovering the old
protocol first.

## Joint entry proof in R

[Joint.copyGoal](../verifier/Verifier/JointCopy.lean) is one R formula
for a given session and a proposed entry request. The checked source
theorem now includes its derivation in `Copied.joint`. For the bound
program, [VerifiedContract.joint_iff](../verifier/Verifier/StreamGuarantee.lean)
says exactly when this proof exists below the contract's argument limit.
The session must be admitted and the request must match all five fields.

| Request field | Required value |
| --- | --- |
| Entry | Name selected by the binding |
| Count | Original natural number, before conversion to i32 |
| Calls | Entire list of requests and replies, in order |
| Status | 1 on failure, 0 otherwise |
| Remaining calls | Empty |

[JointEntry](../verifier/Verifier/JointEntry.lean) links that request
to the descriptor trace and the initial and final control states.
The [path witness](../verifier/Verifier/PathWitness.lean) is an R
existential. Two SL predicates inspect the same tree.

1. [ExecutionEvidence](../libraries/Libraries/ExecutionEvidence.lean)
   checks that each leaf is a locally justified step and each intermediate
   state is represented. A table contains no branch choices or joins.
2. [Execution](../libraries/Libraries/Execution.lean) checks that the
   tree follows the selected script, starts and ends at the requested
   states and connects every intermediate state.

A second existential binds the [resource path](../verifier/Verifier/ResourceWitness.lean).
It starts with the same call list and empty heap and histories. Each
access consumes the next call, carries the required local authorization
and advances the latest-read window. The final marker requires no calls
left, the exact received and accepted byte histories, and either an
empty heap or the retired allocation. `Resource.exact` proves both
directions against the memory and write-window judgments. The accounting
formula checks the SL append relation on byte sequences, the empty
pending suffix while running, failure on stop and equality on success.

For the emitted source at any capacity below 2^63,
`Emitted.combinedAgreement` relates the entire proof to session admission,
the exact request and successful interpretation with the specified status.
Successful interpretation here includes returning an error status from
the program. This comparison uses the source semantics. It does not
assert that all external executions obey the protocol.

## Uniform paths and induction

[UniformCopy.statement](../verifier/Verifier/UniformCopy.lean) uses the
same local relations across schedules at a fixed program, body, capacity
and authorization check. `Copied.uniform` carries its proof. Its session,
request, descriptor trace and accounting are shared with the table
version. Symbols 0 through 10 are reserved for the protocol, including
its protected invariant. Symbol 11 checks a single source instruction
and 12 checks a single resource step. `Protocol.conservative` proves that
even arbitrary extra relations cannot admit another session.

[UniformPath](../verifier/Verifier/UniformPath.lean) defines a least
fixed point over the script, starting state and ending state. A leaf
requires a row. Sequence and loop extension use one shared middle
state, including the full remaining call list. The zero-iteration rule
preserves its input. `Flow.Uniform.composition` quantifies over these
terms inside R. `row_iff` characterizes exactly the available leaf rows.
[UniformAgreement](../verifier/Verifier/UniformAgreement.lean) proves
equivalence with the two SL queries for scripts with separated labels
and an injective state encoding. Reflection covers arbitrary lambda
witnesses for intermediate points.

`UniformCopy.combined_iff` proves both directions for the whole joint
statement. `Emitted.uniformAgreement` recovers the interpreter comparison.
A particular proof can cite finitely many local facts. The definitions
of the relations and path predicate do not depend on that choice.

### Resource and descriptor induction

[ResourcePlan.entryProof](../verifier/Verifier/ResourceInduction.lean)
is a closed R proof. In simplified notation its conclusion is

```text
localLaws ->
  forall a x z, Session(a) -> boundary(a,x,z) -> travel(x,z)
```

`boundary` requires the initial state and a final marker step from
every permitted final cursor to z. Each local plan can spend individual
steps, branch and invoke immediate children. A child call must satisfy
the child's precondition, and the rest must work for every state
satisfying its postcondition. The induction preserves an arbitrary
continuation to z. This lets two children share a state even when the
final contents of the first child's buffer are unknown. The local laws
contain no recursive session or path premise.

[SessionMachine](../verifier/Verifier/SessionMachine.lean) applies the
same proof to two cursor types. Symbols 12, 13 and 14 mean step,
precondition and postcondition. Lean proves all five
local laws for every edge, even without proofs of the child judgments.

- [ResourceLaws](../verifier/Verifier/ResourceLaws.lean) tracks the
  exact call suffix, heap, write window and byte histories. It requires
  a capacity below 2^63 and a check that accepts the authorized SL
  actions. The final marker checks release and both histories.
- [DescriptorModel](../verifier/Verifier/DescriptorModel.lean) tracks
  the call suffix and descriptor state. The final marker requires the
  terminal state and no calls. `Descriptor.exact` relates this traversal
  in both directions to the SL descriptor trace. Borrowed stdin and
  an acquired descriptor numbered zero have different close obligations.

### Write control induction

[WriteInduction.inductionProof](../verifier/Verifier/WriteInduction.lean)
derives the loop iterations for every drain index and starting point
satisfying the precondition. An empty drain preserves its point. A
refusal executes the reporting branch. A positive write advances the
offset and passes the exact remaining calls to the child. The
[instruction expansion](../verifier/Verifier/InstructionBlock.lean)
uses symbol 11 for individual instructions and rejects nested loops.
Symbols 16 and 17 check the start and finish data in this model.
[WriteModel](../verifier/Verifier/WriteModel.lean) proves the local
premises at arbitrary frames, descriptors and read results.

[ReadComposition](../verifier/Verifier/ReadComposition.lean) places the
write induction between the two straight-line blocks of the read body.
One label assignment covers all three parts. The read and local
initializations reach the exact starting point of the write. For every
permitted final point, the suffix must check the false write guard and
leave three scopes. `composeProof` supplies the nested proof for a
positive read. `skipProof` joins the blocks at an unchanged point on
EOF and error. `WriteInduction.grouping` proves the staged script
agrees with the source up to sequence association. The earlier proof
using layer-specific eliminators remains as `Protocol.Admitted.bodyByCases`.

### Universal entry theorem

[SessionEntry.proof](../verifier/Verifier/SessionEntry.lean) is the
closed R derivation used by `Emitted.sourceGuarantee`. For fixed
control plans its simplified statement is

```text
controlLaws and cursorLaws and observationLaws ->
  forall a, Session(a) ->
    (forall k x, pre(session,a,k,x) ->
       exists y, post(session,a,k,y) and run(main,x,y))
    and (forall u v w z,
       boundary(a,u,v) and boundary(a,w,z) ->
       travel(u,v) and travel(w,z))
    and observe(a)
```

The one index a encodes capacity, the original argument count, the
call list and the result. The laws are premises of the R theorem.
[SessionEntry.localValidity](../verifier/Verifier/SessionEntryModel.lean)
checks their interpretations together. The entry precondition checks
capacity, integer bounds and the initial environment. The postcondition
requires the exact status and an empty call suffix. The observation
invariant at symbol 5 records byte balance, drainage when running and
failure on stop. The ground protocol evidence cannot supply symbol 5.

[ControlPlan](../verifier/Verifier/ControlPlan.lean) defines a route
through one part of the source script. Blocks expand into individual
instruction checks. A recursive call chooses the child's parameters
and proves its precondition at the current point. Its continuation must
work for every point satisfying the child's postcondition. The proof
uses the child's induction hypothesis to obtain a path and such a
point. The layout proof checks the branches, sequence and loop structure
when it assembles the paths. Tests 20 through 24 check the five entry
conditions and 30 through 34 check the exits.

[CopyControl](../verifier/Verifier/CopyControl.lean) specifies routes
for one protocol constructor at a time. The script agrees with the
source up to sequence association. A key preserves the frame, input
descriptor and original read result across partial writes. The next
read can return a different size. The instructions check the true
guards and the final false guards, preserve the exact remaining calls,
close owned descriptors, advance the argument cursor, release an
allocated buffer and return the accumulated status. Allocation failure
reports an error and returns without a release. Lean discharges these
cases in [CopyReadLaws](../verifier/Verifier/CopyReadLaws.lean),
[CopyFileLaws](../verifier/Verifier/CopyFileLaws.lean) and
[CopySessionLaws](../verifier/Verifier/CopySessionLaws.lean).

[CursorSum](../verifier/Verifier/CursorSum.lean) embeds the two cursor
machines with disjoint tags. Both use the same traversal rules. A step
cannot turn a memory cursor into a descriptor cursor or vice versa.
[SessionEntry.buffered](../verifier/Verifier/BufferedEntry.lean) uses the
two pairs of endpoints for memory and descriptors. They share the
session's calls. This does not assert a lockstep simulation between
the two machines. The [audit](../verifier/Tests/Axioms.lean) rejects
dependencies on separately established whole paths, the interpreter
or the earlier proof by cases in this construction.

### Generated obligations

[Obligations](../verifier/Verifier/Obligations.lean) generates Lean
goals from a typed control script. A leaf must justify its instruction.
A sequence needs the same intermediate point on both sides. An
alternative needs one branch with its guard. A loop annotation
`I(address,body,n,x,y)` relates entry x to exit y at rank n. For every instance
one must show either x equals y or a body step to an intermediate point
and the same annotation at a strictly smaller rank. The final guard is
a separate instruction in the source script. The rank need not bound
the total number of steps in nested loops.

[LoopAnnotations](../verifier/Verifier/LoopAnnotations.lean) assigns
each loop a path in the original script. Start at the root with an
empty address. Follow `left` or `right` in a sequence or choice and
`body` to enter a loop. Two identical loops can have different
invariants. The executable domain check requires exactly one entry
per loop in any order. `sites_iff` proves the list covers precisely
the loop addresses. `restrict` proves that recording an assignment
at just those addresses preserves every generated goal and validity
condition. A valid domain alone says nothing about the predicates.

[conditions.exact](../verifier/Verifier/StreamObligations.lean) proves
that one valid annotation covering all requested entries exists exactly
when the supported interpreter satisfies those requests. Exact finite
iteration counts witness completeness. The theorem does not compute
useful invariants or decide termination. [conditions.copy_iff](../verifier/Verifier/StreamGuarantee.lean)
specializes this result to the full `Copied` guarantee, including the
resource and descriptor evidence. It needs a typed entry, the stream
fragment and capacity bound. Its statement allows any implementation.
`annotated.copy_iff` proves the same equivalence with a finite table of
Lean predicates. The predicates themselves need not be computable.

An author can separate the first iteration with the following proof.

```text
show execution by apply Gnosis.Stream.bufferedCopy peel
```

[LoopPeeling](../verifier/Verifier/LoopPeeling.lean) recognizes
`if c then (body; while c do body) else ()` as an implementation of
`while c do body`. Both tests and both bodies must match after
recursively checking inner loops. The proof handles the zero-pass
case and the first pass separately. A guard that consumes a call
still consumes it exactly once per test. The compiler receives the
submitted implementation. Omitting `peel` keeps the original comparison.

### Write loop certificates

For a different positive-write branch, change the two assignments in
`cat.impl` to

```text
offset := !offset + k;
pending := n - !offset
```

Replace the execution proof in `cat.proof` with

```text
show execution by apply Gnosis.Stream.writeLoop
  invariant n = offset + pending
  submit offset = offset length = pending
  case positive => offset := offset + k
                   pending := n - offset
  case blocked => pending := 0
end
```

A second algorithm computes the position from the read size and pending
count. Use `streamWrite 1 buffer (n - !pending) (!pending)` and just
`pending := !pending - k` on success. Keep the original read setup,
including the unused zero offset slot. Here `sent` is the number of
bytes of the current read already accepted, a proof-only index.

```text
show execution by apply Gnosis.Stream.writeLoop
  invariant n = sent + pending
  submit offset = n - pending length = pending
  case positive => pending := pending - k
  case blocked => pending := 0
end
```

The [checker](../verifier/Verifier/WriteCertificate.lean) reconstructs
the exact block and compares it with the typed code under the selected
entry. Use `writeLoop peel` to combine either proof with loop peeling.
In the invariant, `n` is the original read size. Its right side can use
`sent`, `offset` and `pending`. Submission uses program locals only.
The branches can also use the reply `k`. An optional offset update
precedes the pending update, so the latter sees the new offset.
Expressions support parentheses, addition, subtraction and nonnegative
i64 literals. [Term.calculates](../verifier/Verifier/WriteArithmetic.lean)
connects coefficient calculations to the actual wrapping i64 semantics.

The proof checks initialization, both call arguments, cursor movement,
the restored invariant for each positive result and a zero counter for
every nonpositive result. The error branch must still report, set
failure and stop further reads. The protocol retains the unsent bytes.
A matching implementation and certificate can both be rejected when
their arithmetic is wrong.

[Strategy.Laws](../verifier/Verifier/DrainStrategy.lean) separates the
local proof from session induction. The outer loops retain library
assertions. [Guards.certify](../verifier/Verifier/GuardObligations.lean)
attaches the assertions at the actual source addresses, including after
peeling. Each positive rank checks the successful header in its entry
state and leaves a strictly smaller obligation. The final false test
remains a separate instruction. `conditions.combine` joins this path
with the memory, descriptor and accounting results from the R theorem.

The file language covers this family of write loops. Read initialization,
file selection, allocation, diagnostics and cleanup still have fixed
structure. Arbitrary user predicates and branch derivations at those
sites remain open.

## Borrowing writer

The [caller proof](../verifier/Verifier/WriterCaller.lean) uses one
[contract](../verifier/Verifier/WriterContract.lean) for every writer.
A caller supplies a slice of length n at the start of live buffer 1.
The current protocol uses this fixed identity. The slice must be
initialized to use the memory result. Its size fits the allocation
and the signed i64 count. The writer borrows the bytes for the call.

For every permitted sequence of replies, including arbitrary short
writes, the contract gives the following results.

- The accepted prefix followed by the unsent suffix equals the slice.
- Only writes occur before return, except for exactly one final
  `reportError 0` if a write stops with data pending. The caller's
  remaining replies are untouched.
- The heap and input history are unchanged. The authorized SL path
  appends just the accepted bytes to the existing stdout history.
- The inline loop may use a private cursor. On success the caller
  keeps its status and continues reading. On failure the caller
  stops reading, records failure and proceeds to cleanup.

For example, with [65,66] and replies 1 then 0, the writer appends
[65], reports the output error and leaves [66] unsent. The caller
still owns the whole buffer, including both bytes. The pending count
inside the loop can be zero on exit even when a suffix is unsent.

`Writer.Link.copy` and `Writer.Link.boundary` recover the full source
guarantees for the inline caller using only this contract, syntactic
scope and the link to the selected body. The [dependency audit](../verifier/Tests/Axioms.lean)
checks that the caller uses the imported control and borrowing premises
without consulting a writer implementation. The [export proof](../verifier/Verifier/WriterExports.lean)
covers every strategy accepted by the current control checker.
`Writer.Export.replace` preserves both guarantees when swapping in a
different certified block. `Writer.rejectDiscard` proves a block that
just clears the pending count violates the contract on a one-byte read.

### Standalone function

A second [provider proof](../verifier/Verifier/WriterFunction.lean)
uses the curried signature `i64 -> i64 -> i32`. The arguments are the
buffer handle and the valid byte count. It runs in a new frame with
no access to the caller's status, descriptor or file count. Its result
is 0 for a complete write and 1 for a stopped write. The function
itself issues the diagnostic. Only the caller may close or free.

[Standalone.check](../verifier/Verifier/WriterModule.lean) is a Lean
function for checking one independent ML source and one proof against
this fixed contract. It checks the qualified target, exact signature,
typed body, loop certificate and absence of extra functions. The
[tests](../verifier/Tests/Streams.lean) contain two complete examples.
`Checked.guarantee` fixes the returned status and unused replies for
every successful interpreter return. It also proves return for all
sufficient fuel, byte accounting and preservation of the borrowed heap.

[Checked.inline](../verifier/Verifier/WriterCall.lean) proves a local
equivalence. After a positive read, executing the standalone writer
and resuming according to its status gives exactly the same possible
caller locals and remaining replies as executing the inline read body.
This holds for each permitted drain, including a stop after a partial
write. The relation uses the source interpreter with the supplied
reply list. It does not model native stack frames or call overhead.

The inline workflow remains available. The imported workflow below
checks a caller with an actual call and a separate writer.

### Reusing a checked client

[Writer.client](../verifier/Verifier/WriterReuse.lean) extracts a proof
from a previously verified submission. It is indexed by the resolved
interface, including the exact reviewed inputs. For each binding the
proof has one premise. The selected entry must execute the copy protocol
for all supported counts and sessions. [Checked.reuse](../verifier/Verifier/StreamWorkflow.lean)
uses the new path for execution claims. The descriptor, SL resource
and assertion proofs refer only to the protocol, so they still apply.

`Writer.relink` takes this proof, one certified inline writer and a new
implementation text. It parses and type-checks that text, rejects
unbound functions and matches every entry against the caller with the
supplied writer at the specified capacity. Sequence regrouping and
checked peeling are allowed. `Relinked.replacement` proves the full
contracts, signatures and prefix guarantees for both versions at
every export. The audit excludes the old proof parser, the whole-program
verifier and the provider checker from the relinking step.

The [tests](../verifier/Tests/Streams.lean) supply the block from each
standalone certificate to a client with three bindings. A different
writer at even one entry, a changed capacity or a missing cleanup fails.
This is in-memory proof reuse in Lean. The production CLI still does a
full check. There is no trusted cache or serialized caller proof.

## Imported writer

[Units.dispatch](../verifier/Verifier/StreamUnits.lean) applies to a
successful two-module check. For every permitted finite prefix it gives
the same balance, storage, reply and progress guarantees as the source.
Execution of the symbol-based program reports missing evidence for the next
operation at an unfinished boundary and the specified status on completion,
for all sufficiently large fuel values. Its result and runtime state
agree with source execution at every fuel, even outside the protocol.
The program still uses the modeled stream operations. The emitted LLVM
definitions agree with the whole-program generator. LLVM behavior,
object identity, native linking and runtime refinement remain open.

### Files and obligations

Read the [spec](../libraries/streams/Writer.spec) and
[binding](../libraries/streams/Writer.bind) together. They declare a
borrow of allocation 1 and bind `Streams.Writer.drain` to
`Streams.Writer.send : i64 -> i64 -> i32`. The second argument is the
length of the initialized slice. The
[implementation](../libraries/streams/Writer.impl) and
[proof](../libraries/streams/Writer.proof) supply the loop and its
invariant, both updates, byte accounting and two SL derivations.
[Provider.correct](../verifier/Verifier/WriterInterface.lean) proves
the parsed contract for the actual typed function.

The writer parser accepts one quantified schema with fixed binders.
It parses both endpoint formulas with the stream formula parser and
checks the handle, result codes and exact goals. It rejects other
schemas. The logical meaning is `Description.holds`.

- `drains` is [Protocol.Drains](../verifier/Verifier/SessionElimination.lean),
  the R proof of a write schedule starting at offset zero. Positive
  replies advance the cursor. A nonpositive reply with bytes pending
  stops the drain.
- `runs` constrains the status and the unused suffix of the same calls.
  Every return agrees, and enough fuel suffices for a return.
- `onlyWrites` restricts the consumed prefix to writes, followed by
  exactly one diagnostic on failure. [Accounting](../verifier/Verifier/WriterContract.lean)
  proves that accepted bytes followed by pending bytes give the input.
- `path` takes the caller's heap and histories through the SL-authorized
  steps. The heap and received history are unchanged. Only the accepted
  prefix extends stdout. The caller closes its input and frees the buffer.

The [client](../tests/integration/stream-client/Copy.impl) imports
`Streams.Writer`. Its positive-read branch contains

```text
val rc = Streams.Writer.send buffer n
```

The [client proof](../tests/integration/stream-client/Copy.proof)
imports the same namespace and applies
`Gnosis.Stream.copyWith Streams.Writer.drain`. It must prove each
remaining claim separately. [checkCaller](../verifier/Verifier/WriterClient.lean)
checks the actual open caller against the supported loop and cleanup
shape. It admits an unresolved writer only as a conditional obligation.
The client can have multiple bindings. Only one imported service is
supported. The writer itself is closed and cannot import the caller.

[Linking](../language/Language/Linking.lean) fills the call with the
certified body and installs it under the same qualified name.
[Resolution](../language/Language/Resolution.lean) proves that all
invocations in a closed typed program agree with the function table.
[StreamControl](../verifier/Verifier/StreamControl.lean) evaluates the
arguments in order, saves the caller, executes the callee in a
fresh frame and restores the caller with just the result bound.
The resource and control proofs share the reply suffix.

[Linked.replacement](../verifier/Verifier/WriterLink.lean) reuses the
checked caller in memory. It recovers every exported contract, the
nonvacuity witnesses, `Copied` and `Boundary` for both providers.
`Linked.replay` proves equality of the linked programs for the same
submitted texts. The [tests](../verifier/Tests/Imports.lean) compare
replacement with fresh full verification and emission.

### Separate builds

From the Gnosis root, after `make linux-tools`, try the following.

```sh
wf=$PWD/.lake/build/bin/gnosis-workflow
lib=$PWD/libraries/streams
out=$PWD/build/example
mkdir -p "$out"
cd tests/integration/stream-client
set -- "$lib/Writer.spec" "$lib/Writer.bind"
"$wf" --interface Copy.spec Copy.bind --writer "$@" > "$out/candidate.json"
"$wf" --check-caller Copy.impl Copy.spec Copy.bind Copy.proof --writer "$@"
"$wf" --check-writer "$lib/Writer.impl" "$@" "$lib/Writer.proof"
"$wf" --emit-caller Copy.impl "$@" "$out/client.ll"
"$wf" --emit-writer "$lib/Writer.impl" "$@" "$out/writer.ll"
"$wf" --check-link Copy.impl Copy.spec Copy.bind Copy.proof \
  "$out/client.ll" "$out/writer.ll" \
  --writer "$lib/Writer.impl" "$@" "$lib/Writer.proof"
```

For a combined module use `--build` with the caller's four paths and
one output path, followed by the same four writer paths after
`--writer`. Use `--prove` without the output for proof replay. For
finite test schedules, append the same writer option to
`--replay-streams IMPL INPUTS REPLIES`. Pass any `--against` and
`--import` options after the writer arguments for the proof commands.
The combined snapshot includes both reviewed interfaces and the
ordered caller dependencies. Keep a separately reviewed copy for
`--against`. Generating a candidate grants no approval.

Each emit command type-checks its own source and reads the two writer
interface files. Neither takes a proof. The
[Makefile](../tests/integration/stream-client/Makefile) builds separate
objects. Its `check` target verifies both proofs, closes the import and
compares both IR files with fresh emission on every invocation.
[Compiler.separate](../compiler/Compiler/Modules.lean) checks that the
function definitions combine exactly, apart from the shared module
preamble and caller's import declaration. A changed proof can be checked
without rebuilding the code. An object file supplied independently of
the checked IR remains unverified.

[Dispatch.execution](../compiler/Compiler/Dispatch.lean) covers all
programs passing the closed type checker. Its interpreter erases the
callee body and formal names at each call and obtains both from the
function table. Expressions, local values and primitive services still
use the source model. This first pass has no LLVM memory or control-flow
semantics. In particular it cannot rule out undefined behavior in LLVM.

## Structured target

[Lowering.execution](../verifier/Verifier/MachineAgreement.lean) applies to
any closed type-checked program with a supported stream entry. If the
source returns with the supplied calls consumed and the rest of the
state initial, the target follows that exact list of symbols, argument
words and replies and returns the encoded result at the same budget.
This direction assumes successful interpreter evaluation. Returning an
error status is a successful evaluation.

[Machine](../compiler/Compiler/Machine.lean) resolves internal calls by
symbol. Each call receives a fresh frame. The first formal of a
two-argument function is at slot 1, the second at slot 0. A new local
uses the next free index. A store changes one slot. After leaving a
scope only the live prefix of the frame must agree. [Words](../compiler/Compiler/Words.lean)
gives the selected instructions bit-vector semantics, including signed
extension, unsigned comparison and modular arithmetic. Conditionals
and loops use structured branches. External requests reveal the symbol
and argument words before receiving an answer.

[Emitted.targetGuarantee and Emission.targetGuarantee](../verifier/Verifier/MachineGuarantee.lean)
cover ordinary and linked `--build`. [Units.targetGuarantee](../verifier/Verifier/StreamUnits.lean)
covers `--check-link`. For every admitted finite session within bounds,
the machine returns the specified status for all sufficiently large
budgets. At any smaller budget it can only follow the same path or
time out along it. For any permitted next event the machine requests
its symbol and arguments after the preceding prefix. The proof uses
a permitted completion as a witness. The execution consumes only the
replies already supplied. No fairness or eventual reply is assumed.

The build compares [rendering from numeric slots](../compiler/Compiler/Render.lean)
with the compiler's actual LLVM text. For separate files this compares
the combined definitions after checking the wrappers. The printers
share scalar operations, branch layout and function formatting. A defect
in shared code could affect both. Slot indices identify live logical
locations, not LLVM temporary names or addresses. Target service replies
come from the admitted schedule. Conformance of actual service replies,
memory accesses, LLVM block execution, absence of undefined behavior,
ABI correctness, native linking and delivery remain outside the result.

## Numbered blocks and finite frames

For each admitted copy session, start the [block evaluator](../compiler/Compiler/Frames.lean)
at the selected entry with the count of file operands. Give it the
session's replies in order. With sufficient fuel it requests those same
operations, with exactly the same argument words, and returns the same
status. An early timeout can truncate the session. It cannot introduce a
fault, change a request or return a different status. This includes
sessions that report a read error or a refused write.

[TargetContract](../verifier/Verifier/MachineGuarantee.lean) carries
this result to the ordinary, imported writer, separate module and CLI
copy checks. The fields `blockTrace` and `blockSafe` are part of each
session's `TargetRun`. The field `blockRequest` predicts the next
request on every admitted prefix, before receiving its reply. The
argument selector for `cat` has a [separate target theorem](statement-execution.md#selecting-a-suffix).
For a checked
[reader](byte-scans.md) or CLI controller, [Lowering.preserve](../verifier/Verifier/MachineAgreement.lean)
instead starts an isolated statement with its supplied locals. It
preserves live results and the unused call suffix. It makes no claim
that the file driver establishes the initial state.

### How the lowering works

1. [Temporaries](../compiler/Compiler/Temporaries.lean) emits a straight
   list of operations per block. Each position defines one temporary.
   The proof tracks earlier values across right operands and later
   arguments. It gives equality of expression interaction trees for
   arbitrary replies, including faults.
2. [Blocks](../compiler/Compiler/Blocks.lean) assigns a numeric label
   to every block within its procedure. Each block ends in an explicit
   transfer. Both arms of a conditional use the same continuation. A
   live loop body jumps back to the guard. A return bypasses the
   continuation. Internal calls resolve a symbol, run in a new frame
   and write the returned word in the caller. The evaluator faults on
   a missing label or symbol, an unavailable operand or a non-Boolean
   guard. Falling off a procedure without a return also faults.
3. [BlockValidation](../compiler/Compiler/BlockValidation.lean) proves
   that each generated procedure has an entry, every local jump and
   call continuation lands in that procedure, and temporary uses refer
   to earlier definitions in the same block. This covers unreachable
   code too. It does not resolve foreign symbols or check operand types.
4. [BlockAgreement](../compiler/Compiler/BlockAgreement.lean) proves
   simulation even for a fragment inside a larger table. The proof
   accounts for both the fragment and its continuation. Given any
   structured budget `f`, the block trace at any budget at least
   `Blocks.cost f` extends the structured trace. It can only replace a
   timeout. It preserves every earlier request, response branch, return
   and fault. This bound is deliberately loose. It is neither a runtime
   cost estimate nor a fuel value required by the executable.
5. [Frames](../compiler/Compiler/Frames.lean) reserves a finite array
   covering the parameters and every possible store destination in a
   procedure, including call results. Cells start uninitialized. Loads
   from an empty or out-of-range cell fail. The allocation bound covers
   every write. A scalar occupies one, four or eight little-endian bytes.
   Pointer identities are opaque. `Frames.execution` gives equality of
   traces with the abstract block machine at the very same fuel, for
   any block program, entry words and external answers.

### Running the block evaluator

Run `make test-utility-blocks` with the utilities in the sibling
`gnosis-linux-utilities` directory or set `UTILITIES` to its path.
[StreamBlocks.lean](../tests/integration/StreamBlocks.lean) lowers
each utility with the shared CLI library. It checks exact request
words, order and return status across the finite block, selected, flat
and decoded file runners, including empty argument lists and an explicit file. Cases include
an allocation failure, a refused suffix after a short write, a word
split across two reads, and a failed final output byte.
[The invocation test](../tests/integration/copy-selector.sh) also
checks the copy proof on the selected operands. Adding a probe of a
filename blocks reuse of a single script across filenames. The R
link proof still allows different scripts when both branches of the
probe return the right index. A wrong return on an untested argument
count fails the link check.

The main `make check` needs no separate client checkout. It exercises
[branch, register and memory cases](../compiler/Tests/Blocks.lean)
and [both writer implementations](../verifier/Tests/Imports.lean).
These examples supplement the theorems above.

### Boundary with LLVM

The [scalar emitter](../compiler/README.md#scalar-emission) consumes
the same numbered operations as the block evaluator. Its proof maps
block results to inline literals, named results and conceptual void
replies. [Scalar.ordered](../compiler/Compiler/ScalarOrder.lean) checks
definition order, operand types and fresh names before execution. It covers the typed instructions used to produce the actual
lines. [Named cells](../compiler/Compiler/ScalarFrame.lean) preserve
initialized live slots under extension, assignment and scope exit.

[Whole-program selection](../compiler/README.md#whole-program-instruction-selection)
now preserves the interaction tree at every fuel value. The module
contains the actual selected scalar chunks and named storage cells.
It prints the agreed IR. [Target safety](../compiler/Compiler/NamedSafety.lean)
also excludes execution faults for the i32 entry with typed service
answers. This includes initialized local loads and the actual linked
call signatures. The model still permits timeout.

The [flat execution proof](../compiler/README.md#flat-layout) follows
the printed branch labels, private frame slots and calls. It proves
agreement on observable prefixes in both directions and equality of
the sets of completed scripts. The two runners can time out at
different budgets. Protocol loop builds now carry each exact execution
through both models.

The [decoded file theorem](../compiler/README.md#decoded-file-execution)
also reaches the actual text of the checked module. The reader parses
the instructions and the service declarations. The file interpreter
has the same completed traces as the input machine for an i32 entry.
The [C header](../runtime/README.md#stream-interface) agrees on each
stream call. Actual stack placement, pointer provenance, stack
exhaustion, cross-slot access and LLVM undefined behavior remain open.
The service model still supplies all external buffer effects.
The result does not establish execution of the LLVM text, conformance
of the OS or runtime, or delivery of accepted output.

## Where the derivations are

For each projected operation, G is the finite context before the
operation and H is the context after it. Each includes the allocator
frontier, live allocation and byte facts, if any, and the stdout history.
The reusable context is empty. The spec asks for two cut-free SL sequents.

```text
{ G ; [] |- action ** pack G } and
{ H ; [] |- action ** pack H }
```

The action is a closed SL query in the [allocator](../libraries/Libraries/Memory/Step.lean)
or [output](../libraries/Libraries/Memory/Output.lean) theory. The same
query mentions both endpoints of the operation. For example the output
query must fetch the requested bytes at the supplied offset from the
live buffer and use those exact bytes in a stdout step. The call
authorizes the change. There is no axiom deriving H from G.

```text
tensorR [] (action) (collect G)
tensorR [] (action) (collect H)
```

[Tree.derive](../verifier/Verifier/StreamSequent.lean) constructs actual
SL derivations. `Derived.quoted` uses `Sequent.holds_iff` to establish
the full higher-order R query for each endpoint. The first premise of
tensor right uses the closed action proof with no resources. The other premise uses each fact once to
derive its packed tensor by identity, tensor right and the unit rule.
A derivation that substitutes G for H fails to match the audited sequent.

The client defines an invariant as the conjunction of balance, the
drained condition and the implication from stopped to failed. Its proof
supplies five [induction cases](../verifier/Verifier/StreamInduction.lean).
The case names are `empty`, `blocked`, `emit`, `fault` and `join`.
[ReasonProof](../verifier/Verifier/ReasonProof.lean) checks the client
terms. The byte equations and flags translate to first-order R. The
[interpretation](../verifier/Verifier/StreamEquations.lean) proves
the three explicit list laws for actual byte sequences.

For example, `emit` adds the same byte prefix to both histories. The
client writes `rewrite [assoc, first ih]`. Here `first ih` projects
balance from the induction hypothesis.

```text
(bytes ++ accepted) ++ pending
= bytes ++ (accepted ++ pending)
= bytes ++ received
```

The join case uses the earlier stream's running condition to discharge
its empty suffix. The success case cites previously proved claims and
uses the stopped-to-failed implication to establish that output is
running. The proof may introduce named lemmas and projections.

## Proof boundary

[Copied.statement](../verifier/Verifier/StreamGuarantee.lean) supplies
the recursive [SL execution judgment](statement-execution.md) at the
selected entry. SL defines lexical access, control, scope exit and
the order of expression calls. It derives all pure operator results.
The CLI workflow also checks coverage of every linked function.
`Emitted.statementAgreement` connects the copy entry path to this
judgment. The proof below still constructs the path using the earlier
instruction interface.

[Execution](../libraries/Libraries/Execution.lean) checks a structured
program against a finite tree of primitive steps. Each leaf has evidence
for its own instruction and endpoints. SL checks the two endpoints of
the whole tree and each intermediate state. In a sequence, the finish
of the first statement must be the start of the second. A branch selects
one side. A loop supplies a finite number of iterations and a stop that
preserves state. A guard can consume replies, even on the final test.

[Flow.linked_iff](../verifier/Verifier/Control.lean) establishes the
quotation in higher-order R for all labelings. The joint proof uses
`Execution.selected` to justify one concrete labeling. Instructions
are numbered by their first occurrence in the selected script. An
absent instruction cannot have an in-script number. State encodings
are injective, including scoped names and the residual calls.
`Flow.run_iff` proves equivalence to the earlier separate path and
state checks.

[StreamControl](../verifier/Verifier/StreamControl.lean) lowers a typed
statement to these instructions. Each expression step requires an SL
derivation quoted in R. [Evaluation](../libraries/Libraries/Evaluation.lean)
defines mutually recursive rules for expressions and argument lists.
An operand passes its remaining calls to the next operand. The call
rule checks the next operation, the computed argument values and the
reply tag before consuming that record. An error return such as -1
is a value. A missing or mismatched reply cannot justify the step.

[ExpressionAgreement](../verifier/Verifier/ExpressionAgreement.lean)
proves both directions at each depth. The SL trees for intermediate
values and states must decode to real results. Only a prefix of calls
can be consumed. All other runtime state is preserved. The input table
of pure results is finite. Lean checks every row against the same
environment using `Embedded.Valid`. The SL evaluation query alone
would accept a forged lookup in an unchecked table. The recursive
statement query discharges that check internally in SL.

[ExpressionDepth](../verifier/Verifier/ExpressionDepth.lean) gives the
exact depth needed for a successful derivation. At or above that depth,
an interpreter error rules out a successful derivation at any depth.
At lower fuel even a valid expression can fail. This result covers
stream expressions only. Non-stream builtins are excluded recursively.
The success judgment does not classify failure messages or describe a
blocked external call.

[StatementAgreement](../verifier/Verifier/StatementAgreement.lean)
proves that, for the stream fragment, any one successful interpreter
run gives a checked path. The path determines a unique result and
remaining calls and predicts success at all sufficiently large fuel
values. The fragment has an i32 result, only tail positions may return,
and loops have the ML unit continuation. The statement comparison
does not turn a timeout into evidence of divergence.
[EntryAgreement](../verifier/Verifier/EntryAgreement.lean) lifts this
to the selected entry. [StatementShape](../verifier/Verifier/StatementShape.lean)
preserves the required fragment under sequence regrouping.

The copy proof uses [direct rules](../verifier/Verifier/ExpressionRules.lean)
at arbitrary finite depth. The [dependency audit](../verifier/Tests/Axioms.lean)
traverses `Session.entryPath` and rejects dependencies on the interpreter's
evaluation functions. `EntryPath.sound` separately proves agreement with
the interpreter.

[Scoped locations](../verifier/Verifier/StreamLocals.lean) use SL
variable lookup and assignment, including shadowing. The
[primitive clauses](../libraries/Libraries/Primitives.lean) classify signed
magnitudes and consume one matching stream reply. [Word addition](../libraries/Libraries/Word.lean)
checks each bit using a carry, discarding only the final carry. The
[width proofs](../verifier/Verifier/StreamWord.lean) identify the 32-bit
and 64-bit results with the interpreter, including subtraction and
wraparound. These SL queries are quoted in higher-order R. Lean still
checks the primitive evidence, slot types, scope changes and some
operators such as conversions. Lean also supplies the instruction and
state labelings.

`Gnosis.Stream.bufferedCopy` specializes the source proof to the
[copy algorithm](../verifier/Verifier/CopyProgram.lean). The
[refinement proof](../verifier/Verifier/StreamRefinement.lean) allows
regrouping sequences. An effect followed by a body has the same script
as discarding the expression and then running the body. The operands,
local names and operations still have to match after the selected
[loop proof](#generated-obligations).

The [universal R theorem](#universal-entry-theorem) binds the session
and derives all three paths and the observation invariant. Lean selects
the typed entry, checks the local premises and connects this result to
the submitted implementation. Each admitted instance carries equivalent
joint R proofs with and without path tables. The interpreter comparison,
the proof for all returning fuel values and the quantification over
source submissions remain in Lean.

The abstract protocol permits nonnegative acquired descriptor numbers.
The Linux launcher moves opened files above the standard descriptors.
An abstract close obligation means one attempt, even if the OS reports
an error. The theorem assumes the finite call protocol. It does not
establish that every OS behavior is covered, that blocking calls return,
that accepted bytes reach an external destination, or that the compiler,
LLVM, linker and C runtime preserve the model. Native tests exercise
that path separately.

## Regression tests

`make replay-cat` invokes `gnosis-workflow --replay-streams` on the
implementation, `tests/cat.inputs` and `tests/cat.replies`. The
[replay checker](../verifier/Verifier/StreamReplay.lean) checks 14
selected call sequences, including forced failures. It cannot discharge
any proof obligation. `make check` runs the proof, replay, executable
tests, fault injection and negative checks on all four grammars.
