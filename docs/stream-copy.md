# Building a Linux stream program

## What a checked build guarantees

Start with [Emitted.sourceGuarantee](../verifier/Verifier/StreamGuarantee.lean).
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
model connects those same calls to the byte contents. The theorem stops
at source behavior and the identity of the compiler input. See the
[proof boundary](#proof-boundary) before drawing conclusions about native
execution.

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
gnosis-workflow --build cat/cat.impl cat/cat.spec cat/cat.bind cat/cat.proof build/cat.ll \
  --import ../gnosis/libraries/streams/History.spec
clang -c build/cat.ll -o build/cat.o
cc build/cat.o ../gnosis/build/libgnosis-linux.a -o build/cat
gnosis-workflow --prove cat/cat.impl cat/cat.spec cat/cat.bind cat/cat.proof \
  --import ../gnosis/libraries/streams/History.spec
```

## Implementation language

[ML](../language/Language/ML.lean) parses one or more typed functions with
`let`, `val`, local `ref` cells, dereference, assignment, sequencing,
conditionals, while loops, integer addition and subtraction, selected
comparisons and nested comments. Applications use space-separated
arguments and must supply all parameters. Place consecutive `fun`
declarations in one file. The entry is `gnosis_main` if declared, otherwise
the first function. This fragment supports calls to stream operations.
Calls between ML functions remain open. The initial subset has no
escaping references, higher-order closures, partial application, user
defined modules or general type inference. It elaborates to the existing
typed imperative AST. The older example syntax remains supported.

[Core](../language/Language/Core.lean) supplies a single table of stream
signatures to the parser, type checker and LLVM generator. In the first
Linux ABI, `gnosis_main : i32 -> i32` takes the number of file arguments
and returns a process status. An application chooses how to use those
arguments. The runtime does not implement the application's copy loop.

| Operation | Meaning |
| --- | --- |
| `bufferNew : i64 -> i64` | Allocate a positive capacity. Return a fresh positive token or a negative error |
| `bufferFree : i64 -> unit` | Retire a live buffer token |
| `openInputArg : i32 -> i32` | Open the file at a one-based argument index for reading |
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

bind Linux.Cat.cat = Linux.Cat.gnosis_main : i32 -> i32
```

The namespace identifies the source function. Its Linux ABI symbol is
still `gnosis_main`. ML imports the built-in stream operations. The proof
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
derives the induction and case rules used to build execution, descriptor,
write-window and memory paths from the same R session. The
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
would accept a forged lookup in an unchecked table.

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
local names and operations still
have to match. A different algorithm needs its own proof.

Lean selects the typed entry, validates the tables and local facts,
and interprets the induction premises. For every admitted instance
it constructs a joint R proof and recovers the paths and observations
from that proof. The tables may differ across instances. The outer
quantification over sessions and tables, the interpreter comparison
and the proof for all returning fuel values remain in Lean. A single
uniform R proof for arbitrary sessions and automatic generation of
loop obligations remain open.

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
