# Statement execution in SL

See [entry safety](entry-safety.md) for universal service obligations,
effects before errors, cutoffs and rejected evidence.

## What the theorem says

Fix the program, initial locals and a list of stream requests with their
replies. For a supported statement, a proof of
`Statement.Finishes ty body env calls result rest` exists exactly when
the interpreter succeeds at all sufficiently large fuel settings with
that result and those unused calls. The result is either the updated
locals or a returned value. Both the result and the unused suffix are
unique.

[Statement.entry_iff](../verifier/Verifier/StatementExecution.lean)
lifts this to a selected function with its actual arguments. The entry
wrapper looks up the function and checks arity in Lean. The raw relation
assumes typed actuals. The checked runner and EntrySafe require them. A missing entry,
wrong arity or fall-through yields no successful return. The theorem
works for arbitrary supplied call lists. It does not say that a device
could produce those replies or that the program owns the resources
required to make those requests.

[Statement.exact](../verifier/Verifier/StatementCompleteness.lean)
compares the two executions at the same fuel for arbitrary initial and
final runtime states. A successful execution consumes a prefix of the
calls and preserves every other field, including heap history and
allocation counters. [Statement.sound](../verifier/Verifier/StatementReflection.lean)
reflects a proof without assuming a source shape. The converse requires
[Supported](../verifier/Verifier/StatementCode.lean) throughout the tree,
including unvisited branches.

A device returning an error status can be a successful evaluation.
`Statement.failure` links absence of any result at one depth to an
interpreter error at that depth. It includes fuel exhaustion. It does
not classify the error, recover effects before failure or show divergence.
These are results about a specified reply sequence. A progress theorem
needs hypotheses about how the environment responds.

## What SL checks

The [statement family](../libraries/Libraries/Statements.lean) is a
positive recursive definition using existing SL connectives. The
[completion query](../libraries/Libraries/Completion.lean) binds and
checks a unary natural in SL, then asks for the bounded run at that
depth. [Quotation](../verifier/Verifier/ProgramEmbedding.lean) uses the
full SL sequent embedding in higher-order R. The depth measures source
evaluation, independently of proof height or compiler cost.

- Expressions and arguments share the [SL evaluator](../libraries/Libraries/Evaluation.lean).
  A call matches the next request, evaluated operands and reply type.
  Only that call consumes the record.
- [Lexical access](../libraries/Libraries/Lexical.lean) compares names as
  constructor trees. Every skipped name must differ. A write replaces
  the nearest binding and preserves the rest. Scope exit drops one slot
  from a continuing result and preserves a return. Lexical order matters
  for shadowing. It does not impose order on the linear resource context.
- A sequence executes its second statement only after continuation.
  A branch checks a Boolean guard. Each loop test can consume replies.
  A true test runs the body. A return escapes immediately. A false test
  runs the supplied exit statement. Iterations decrease a separate
  counter while each child keeps its allotted depth.
- An internal call evaluates its operands in order, enters a fresh
  frame and requires an i32 return. A unary i32 call has one binding.
  Its unused expression slot must be the unit literal in a typed program.
  Imported calls bind two i64 formals. The caller binds the
  result and resumes in its saved environment. The resolved body is part
  of the AST. Checking that the named provider matches that body belongs
  to [resolution](../language/Language/Resolution.lean).

For example, a loop can return true on a failed close. Otherwise it
reports the descriptor and returns false. If the first reply reports
a failed close, the proof must leave the following report record unused.
The [regressions](../verifier/Tests/Statements.lean) check both outcomes,
a skipped effect by direct SL derivation, shadowing, insufficient fuel,
forged operator rows, wrong reply order and missing returns.

## Pure operators

Both `Derives` and `Finishes` are single quoted SL queries. The
[lexical family](../libraries/Libraries/Lexical.lean) chooses a finite
table for each expression inside SL. Every row must be a lookup of the
nearest binding or follow from the [operator family](../libraries/Libraries/Operators.lean).
No operator can read a call list. The separate standalone expression
interface still accepts a table with an external validity condition.

[Statement.accept_iff](../verifier/Verifier/OperatorAgreement.lean)
characterizes the entire operator relation on an arbitrary tree. It
covers all ten unary and eight binary operations, including invalid
tags, wrong operand types and arbitrary result trees. The
[scalar clauses](../libraries/Libraries/Scalar.lean) check the sign
and unary magnitude against the width and construct the corresponding
bits. For a signed value with n positive magnitude bits, the negative
range includes -2^n and excludes negative zero. Addition uses the
existing [adder](../libraries/Libraries/Word.lean). Subtraction checks
that the proposed result plus the subtrahend gives the original word.
Signed negation checks that the sum is zero at the same width. Unsigned
comparison uses the unsigned magnitude of the full word. These are
logical definitions. A unary representation can be impractical to run.

## Service steps

A list of replies alone can make a double free appear successful.
[WithEffects](../verifier/Verifier/StatementEffects.lean) combines
the statement and a selected API in one [SL query](../libraries/Libraries/Effects.lean).
Both parts share the original calls and the exact unused suffix.
Each consumed record must take the service from one state to the next.
A skipped call requires no transition. An empty consumed prefix preserves
the service state.

For a typed comparison, prove that the state encoding is injective and
invert a single SL step for every raw successor tree. This excludes
paths through invalid intermediate states. `Agreement.eventual` then
gives both directions for the interpreter result and a path over precisely
the consumed calls. It requires a supported statement. It makes no
assumption of determinism or progress by the service.

The first [instance](../verifier/Verifier/BufferEffects.lean) checks
[buffer allocation and release](../libraries/Libraries/Memory/Buffer.lean).
The service heap is separate from the interpreter's scripted state.
`Buffers.exact` recovers an ownership transition at every step for
any permutation of the endpoint contexts. A successful request must
have positive capacity within the configured per-allocation limit.
It issues the next fresh signed i64 handle and creates the allocation
extent and uninitialized bytes. Refusal returns -1 without changing the
heap, even when success was possible. Release consumes the live block.
The retired slot remains in the history. `Buffers.noReuse` rules out
a second release of the same token after any intervening buffer path.
`Buffers.noDoubleFree` lifts this to the consumed calls of any statement.

The [tests](../verifier/Tests/Statements.lean) exhibit both a successful
scripted double free and its rejection by the combined judgment. They
check refusal, successful cleanup, an unused suffix, an oversized
allocation and a forged handle. The [audit](../verifier/Tests/Axioms.lean)
checks that the queries use the SL families independently of the
interpreter and the external comparison relations.

## Buffered transfers

[Statement.IO.Runs](../verifier/Verifier/TransferEffects.lean) is a
single SL query for a statement and its buffer operations. For supported
statements, [IO.exact](../verifier/Verifier/TransferOwnership.lean)
proves an equivalence with eventual interpreter success and a path of
owned transitions. Both use exactly the consumed calls. The service
starts from the supplied heap and history. The interpreter still uses
a script. Its state alone cannot tell which bytes arrived.

The [SL transfer rules](../libraries/Libraries/Memory/Transfers.lean)
extend allocation and release. The [history](../libraries/Libraries/Memory/Channel.lean)
stores input and accepted output events newest first. Each event has
a descriptor, handle and bytes. Counts and statuses remain in the
paired call sequence. The history and heap form a single state. A
linear history fact has a key disjoint from all heap facts. Each step
replaces its footprint under exchange. A passive frame must still be
compatible at each state.

- A read requires a positive request within the live capacity. It
  writes the chosen bytes at offset zero. EOF and -1 both clear the
  readable prefix. Storage outside the new prefix is unchanged.
- [Range checks](../libraries/Libraries/Memory/ChannelAccess.lean)
  compare storage with the latest read on this handle. All aliases
  see that same read. Events on another handle and intervening writes
  cannot change it. A byte reply must equal the stored byte.
- A write requires the entire nonempty offer to be readable, even on
  failure. The result selects an accepted prefix. Zero and -1 accept
  nothing. The history records acceptance at the interface. Delivery
  to an external destination needs a separate guarantee.
- Release retires the handle. Retaining an old history entry grants
  no access to retired storage.

For example, reading [1,2,3,4] and then [65,66] leaves [65,66,3,4]
in storage. Offset 2 is inaccessible. A write of both visible bytes
that returns 1 records [65]. A retry of the remaining byte starts at
offset 1. [IO.validByte and IO.validWrite](../verifier/Verifier/TransferSafety.lean)
locate the events by position in the final history even when two payloads
are identical. The [regressions](../verifier/Tests/Transfers.lean)
also check aliases, invalid ranges, forged replies, error codes and
interrupted file copies.

The [copy extension](../libraries/Libraries/Memory/Buffered.lean)
checks the signatures of open, close and report. These preserve the
buffer state. The separate SL descriptor protocol checks the same
calls for acquisition and release. The underlying transfer theory
alone imposes no descriptor policy. The protocol does not specify
diagnostic text or the file system.

## Argument access

[Arguments](../libraries/Libraries/Arguments.lean) describes a read-only
vector of byte strings without NUL. It omits the executable name.
Argument indices are signed i32 and start at one. Byte offsets are
signed i64 and start at zero. A read returns the unsigned byte as an
i64, or -1 for a missing argument, a negative offset or the end of a
word. The number of arguments still includes empty words.

`Arguments.exact` characterizes every accepted call and successor
tree from an encoded vector. In particular the vector cannot change.
[Argv.exact](../verifier/Verifier/ArgumentEffects.lean) equates the
linked SL judgment with statement completion and correct replies on
exactly the consumed prefix. The suffix can contain unrelated calls.
`Argv.eventual` gives the interpreter comparison on supported statements.
The dependency audit excludes the interpreter, reference byte lookup
and CLI parser from the SL query.

[Argv.matchRuns](../verifier/Verifier/ArgumentMatch.lean) covers the
actual `argEquals` expansion for a literal index or an unaffected
variable. It reads once per ASCII character and once more to check
the end of the word. A mismatch still consumes all probes. The literal
length must fit positive signed i64 offsets, and both continuations
must meet the path fragment conditions. An invalid index matches an
empty literal. Use the argument count to establish existence first.

### Option lookup

[Lookup.specialized](../verifier/Verifier/OptionLookup.lean) proves
that every successful table specialization has distinct spellings and
keys, representable positive keys and agreement between name bytes
and character codes. The [specializer](../language/Language/Cli.lean)
shares the long literal, short code and kind code with the proof.

- `route_spec` covers empty words, a lone dash, operands and both
  option forms. `longClassify` gives `--` priority. `longRun` relates
  one generated comparison in SL to the reference name bytes.
- `shortClassify` checks any position within a short cluster whose
  following offset fits signed i64. It agrees with the reference
  symbol and lookahead. The sentinel 256 for a long-only declaration
  cannot match any byte.
- The template overwrites the event and key on every match. The
  reference parser takes the first match. `first` proves these choices
  agree on disjoint tables. `codes` gives the numeric event and key,
  including key zero for an unknown option.

[OptionCode](../verifier/Verifier/OptionCode.lean) derives the fold
from the two specialized AST scans. [Classification](../verifier/Verifier/OptionClassification.lean)
connects event, key and lookahead to the current symbol. Each
[iteration](../verifier/Verifier/OptionIteration.lean) invokes the
checked controller. [parseLoop](../verifier/Verifier/OptionLoop.lean)
follows an arbitrary successful parse, maintaining the unconsumed
suffix, position in the current short cluster and last occurrence
of each option. [Linked.parse](../verifier/Verifier/OptionEntry.lean)
includes the actual entry frame and a joint SL derivation on one
immutable argv. The [client R proofs](linked-proofs.md) use this
rule for leaf commands with representable counts and offsets.

### Selecting a suffix

[Selector.check](../verifier/Verifier/Selector.lean) checks a proposed
script for a successful `gnosis_inputs` call. It uses the command saved
at specialization, the reference invocation policy, the linked source
and the structured target. Only argument reads are admitted. It checks
all replies, an empty remaining script, and the index of the first
operand. [Trace generation](../verifier/Verifier/SelectorTrace.lean)
can fail or time out without establishing anything about the program.
The checker accepts scripts from any producer.

For an accepted script, `SourceRun.execution` proves eventual source
execution. `Evidence.targets` proves eventual replay on the structured
and block targets and safe prefixes at smaller budgets. `Evidence.unique`
fixes the complete reads and result of any finished run of either
target on legal argument replies. The targets here are Lean models.

[Handoff](../verifier/Verifier/CliHandoff.lean) models the driver's
decision and the suffix arithmetic in [entry.c](../runtime/platforms/posix/entry.c). Assume successful startup
and an unchanged argv with a program name and total argc below 2^31.
Index -1 exits with status zero. Other out-of-range indices exit with
status one. A valid index selects a unique suffix and count, including
the empty suffix. `shifted` relates the original and renumbered byte
reads where the original index is representable.

[InputView](../libraries/Libraries/InputView.lean) defines the
one-shot service in SL. Its rules skip one argument at a time and count
the remaining words. [Driver.permits_iff](../verifier/Verifier/InputEffects.lean)
characterizes the embedded R judgment for every signed i32 index, reply
and successor tree on a bounded view. The request is always enabled.
An invalid index or repeated request returns -1 without changing the
view. A successful request changes the tag and returns the exact count.
`selection_iff` identifies these successes with the start branch of
`launch`. The selector's display result -1 bypasses the service.

[Driver.Linked.execution](../verifier/Verifier/InputDriver.lean) checks
the driver from the actual call to `gnosis_inputs`. A completed selector
can be replayed with the remaining service calls appended. Help returns
zero immediately. Rejection consumes a failed `selectInputs` and returns
one. A valid selection consumes the response with the exact suffix count
and runs the bound stream function. These claims assume the indicated
selector result and service response. The proof uses the ordinary SL
rules for calls, binding and branches. The [exit proof](cli-exits.md)
now supplies the selector result for terminal invocations. Its
`ViewStep` checks the failed view change in SL when the selector
returns zero.

[Checked.throughMain](../verifier/Verifier/Selector.lean) applies this
composition to a certified selection and a compatible copy session.
`Checked.operands` also proves the SL service judgment for that change of
view. The SL return, interpreter, structured target and finite-frame target
agree on the complete sequence and status. The LLVM printers agree on
text. The C adapter and native execution remain outside the theorem.

[AllOperands](../verifier/Verifier/SelectorOperands.lean) extends a
checked copy invocation to arbitrary NUL-free operands of the same
count when the leaf command starts with `--` and the selector only
probes argument one. The proof reuses the same reads, program and IR,
reestablishes the reference policy, and checks every admitted copy
session on the new names. See the [CLI examples](../libraries/cli/README.md#checking-a-selector).
General dispatch, display and error paths and
refinement of the C adapter remain open.

## Direct output

[Output](../libraries/Libraries/Output.lean) defines two recursive SL
relations. One selects a strict prefix of a nonempty payload. The other
processes a sequence of offers and diagnostics in order. Success requires
every byte. Failure permits any strict prefix. A diagnostic records the
supplied argument index. [Agreement](../verifier/Verifier/OutputAgreement.lean)
characterizes every derivable reply tree and proves that each allowed
short-write outcome has a derivation.

[ServiceTrace.complete](../verifier/Verifier/ServiceTrace.lean) applies
to the full script, including the argument reads before the driver.
The same script supplies each SL query. It must account for every
request. Argument reads see the original vector. Buffer transfers
start from an empty heap. The output projection formats signed numbers
as decimal bytes and retains descriptor order. The three services have
independent state. The [entry claim](symbolic-paths.md) requires this
joint result for canonical transfers.

## Remaining external checks

Lean translates the AST, values and endpoints. The stream subset covers
every resolved statement constructor and all result tags. It excludes
non-stream builtins recursively. Native formatting, diagnostic contents,
stream aliasing and external delivery remain outside the output proof.
Invalid buffer requests have no transition. The C adapter can return
an error or abort on invalid use. Its conformance remains unproved.
General cleanup, effects before errors, the full planned ML language,
general recursive calls and general application proofs in R remain open.
The new results establish no conformance guarantee for native code.

## Application connections

[Statement.coveredEntry](../verifier/Verifier/StatementCoverage.lean)
proves the return comparison for every choice of entry in a program
that passes the coverage check. The executable check traverses all
functions, inactive branches and nested arguments of the linked AST.
It is exact for the supported syntax and independent of type checking.
[CliCopy.Checked.correspondence](../verifier/Verifier/CliCopy.lean)
and [Scan.Verified.correspondence](../verifier/Verifier/ScanWorkflow.lean)
apply it to the linked sources, including the selector and driver.
Run `make test-utility-blocks` with the sibling utilities checkout to
check coverage on both program trees and replay the block examples.

[Runs.statement](../verifier/Verifier/EntryAgreement.lean) compares the
earlier path judgment with this one on their common domain via interpreter
agreement. Existing proofs can keep using path induction. For each
admitted session, [Copied.statement](../verifier/Verifier/StreamGuarantee.lean)
now supplies the recursive SL return judgment for the selected copy
entry. [Copy.Buffer.preserves](../verifier/Verifier/CopyConservation.lean)
checks byte conservation for every compatible linked run, including
when the reply counts allow different inputs. The [scan reflection
theorem](../verifier/Verifier/ScanObservation.lean) recovers every
received byte from the loads in the reader schedule.
[Scan.Simulated](../verifier/Verifier/ScanReads.lean) and
[Cli.Lowered](../verifier/Verifier/CliScan.lean) include the judgment
for the reader and decision function. The wc entry claims cover
stdin, allocation refusal and the [operand fold](stream-fold.md).
`ServiceTrace.compose` joins these projections with an additional
protocol on the complete call list. The operand proof uses this to
check descriptor ownership and routing, including parser reads. Native
Linux startup and service conformance remain open.
