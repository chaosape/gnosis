# Checked logical API fragment

Gnosis needs to answer three different questions.

1. Which calls do the clauses permit?
2. Do those calls describe the intended typed state changes?
3. Does a particular implementation conform?

Lean now answers the first question for a class of positive definitions.
It answers the second for the initial memory, RNG and stdout theory.
For the third it checks API histories from the scripted interpreter.
The [stream theorem](stream-copy.md) covers admitted finite source sessions.
The [direct output service](statement-execution.md#direct-output) checks
ordered acknowledgments and diagnostics. The verifier relates every
derivable output tree to a permitted sequence of short writes. The
argument, memory and output queries use a single source history.
Native runtime conformance and LLVM lowering still need proofs.

## Write an API once

Use [Libraries.Api.Clauses](../libraries/Libraries/Api/Clauses.lean).
An API is a finite family of clauses. A query calls a relation slot
with one tree. A tree is either a leaf or a pair. Pack a transition as
the pair of a state and a pair of an event and a successor state.
An event tag distinguishes operations. The library uses typed slots and
scoped variables. The tree sort alone does not distinguish bytes, handles
or valid heaps.

A clause can succeed, fail, test equality, require both subclauses,
choose a branch, bind a witness or invoke another unary slot. Recursive
and mutually recursive calls require finite subruns. A clause that only
calls itself has no successful run.

`Program.equations` compiles the clauses into SL. Both becomes tensor,
choice becomes additive disjunction, witnesses become existential
quantification and calls become family references. `Program.accepted`
proves the existing positivity check always succeeds on this grammar.
The kernel and its inference rules are unchanged.

For every program, unary slot and ground tree, the following are equivalent.

- The independent relation `Holds` has a finite evaluation.
- SL proves the compiled call in empty history and empty context.
- SL proves it there without cut.

[Forward](../libraries/Libraries/Api/Forward.lean) builds a cut-free proof
by induction on evaluation, including substitution under witnesses.
[Adequacy](../libraries/Libraries/Api/Adequacy.lean) proves the converse.
Interpret every recursive slot by its own finite evaluations at the
resource unit. Each compiled body preserves this family. Semantic leastness
puts every interpreted call inside it. SL soundness then recovers a run.
The main statements are `World.meaning`, `adequateMode` and `adequate`.

New clauses in this class reuse this theorem without a separate device
interpreter in Lean. Relating them to a typed binding, physical device
or executable implementation still requires evidence. This result does
not decide proof search, generate executable certificates or cover
arbitrary SL formulas.

[Composition](../libraries/Libraries/Api/Composition.lean) links independent
families by renaming references to disjoint slots. `linkLeft` and
`linkRight` preserve and reflect closed query provability. Equal slot
arities do not merge the relations. Linking does not establish
noninterference between concurrent agents.

## The first service bundle

[Services](../libraries/Libraries/Api/Services.lean) defines 18 slots.
Ten describe opening the RNG, allocation, draw, storing a value or link,
loading a value or link, release, close and stdout write. Six helpers
handle lookup, the two heap updates, removal, taking a prefix and
appending bytes. Two more define dispatch and ordered finite traces.
[Language.ApiLogic](../language/Language/ApiLogic.lean) exposes these
same equations to the earlier allocation and draw derivations.

The typed correspondence is in `Gnosis.Language.ApiCorrespondence`.

| Statement | Scope |
| --- | --- |
| `family_iff` | Every original SL slot agrees with finite clause evaluation at every packed input |
| `allocation_iff` | Allocation agrees with `ApiStep` under `allocatorSound` |
| `draw_iff`, `write_iff` | Exact draw and write agreement for arbitrary typed states |
| `initial`, `preserves` | The initial state is good and every `ApiStep` preserves this invariant |
| `recoverStep` | Given a good state and typed event, any accepted output tree encodes a typed successor, and conversely |
| `step_iff`, `trace_iff` | SL step and finite trace derivability agree with `ApiStep` and `ApiTrace` from a good state |
| `runWithFuel_SL` | Every fuel-bounded interpreter run has a cut-free SL trace to its recorded final API state |

[Good](../language/Language/ApiHeap.lean) requires a positive next identity,
all issued identities below it, unique live heap keys and all live keys
below it. The SL heap helpers may select any matching key. The interpreter
takes the first. A heap with two entries for key 1, first raw and then
initialized, can satisfy a lookup of the later value. Uniqueness rules out
this disagreement. New allocations use the next identity. Updates and
release preserve a sublist of the old keys.

[Step recovery](../language/Language/ApiSteps.lean) takes an arbitrary
output tree. This matters because [trace adequacy](../language/Language/ApiTrace.lean)
must recover every hidden intermediate state. It cannot assume that the
existential witnesses in an SL derivation are well typed. The interpreter
corollary uses `runWithFuel_apiTrace`. Its companion
`runWithFuel_stateAgrees` connects the history to the returned run.

For example, a write of bytes [49, 52, 10] returning 1 appends only 49.
If the next write of [52, 10] returns -1, the history stays [49].
Returning 2 for a one-byte request has no trace. This models acceptance,
with no guarantee of external delivery.

## Executable replay

[ApiReplay](../language/Language/ApiReplay.lean) proves `replay_iff`.
Given a good state, `replayTrace s es = some t` holds exactly when SL
proves the encoded trace from s to t. `replayAgreement` covers the
proof-producing checker too. The fixed list includes every environmental
reply. `traceUnique` determines the final state for that list. It
does not require the environment to be deterministic.

`runHasValidApiTrace_iff` characterizes the Boolean check as existence
of an SL trace from the initial state with matching heap, RNG and
stdout. It ignores the program and exit status. `runWithFuel_replays`
proves that every interpreter result passes this check.

[Verifier.ApiTrace](../verifier/Verifier/ApiTrace.lean) proves the
stronger statement for an accepted listed execution. The submitted
event list has an SL trace to t exactly when t equals the recorded
final API state, including the allocator history. A separate theorem
lifts that execution to each permitted passive frame. This replay theorem concerns individual executions.

## Resource interpretation and framing

[World](../libraries/Libraries/Api/Adequacy.lean) takes a partial
commutative monoid and a resource per predicate name. Its nominal action
is trivial and only the unit can be discarded. A successful call holds
exactly at the unit. A query about a transition does not by itself confer
permission to perform it.

[Resources](../libraries/Libraries/Api/Resources.lean) gives exact
ownership atoms. `World.withClaims` interprets the SL formula
`call ** (token 0 ** token 1)` as a finite evaluation plus a valid split
into the two claims. For disjoint partial maps, overlapping keys conflict
even if the values agree. `Store.noCopy` and `Store.noDiscard` rule out
the corresponding SL sequents in either proof mode.

[Frame](../libraries/Libraries/Api/Frame.lean) interprets a labeled step
by checking the query with the local footprint at each endpoint and
the same passive frame. `guarded_iff` recovers the exact resource joins
and a cut-free query. `guardedFrame` extends both endpoints by another
compatible piece. `framePath` requires compatibility at each intermediate
state. A step can allocate and later release a cell, so checking the two
ends of a trace alone would miss conflicts.

[ApiResources](../language/Language/ApiResources.lean) assigns exclusive
keys for each live cell, the allocator, the RNG interface and stdout.
An empty heap has no cell claims. The closed RNG interface records
absence of a handle. These bookkeeping keys describe the service state.
They do not give a program an open session at launch.

`Fits` reserves those service keys, the currently live cells and every
future identity of the monotone allocator. An external claim can persist
unchanged. `preserved` proves that every typed step keeps the frame valid.
Under `Good` and `Fits`, `frameTrace` equates a cut-free SL trace to an
ordered path checking both ownership claims at each step.
`runWithFuel_framed` specializes this to the interpreter. This is a
whole-service footprint. Smaller client permissions, shared nominal
identities, address reuse, asynchronous transfer and interference remain open.

## From a program instruction to an API call

The [resolved machine](../language/Language/ProgramMachine.lean) adds
positive clauses to the service family. It leaves the logical kernel
unchanged. The initial two-instruction encoding in `ProgramLogic` has
separate tags. Use `statementControl` for the actual program.

1. Resolve names against a stack of lexical bindings. Keep the name and
   value in each entry. [ProgramEnv](../language/Language/ProgramEnv.lean)
   proves that a resolved index reads and updates the same entry as
   lookup and assignment by name, including shadowed names. On normal
   exit, pop each temporary binding and retain writes to outer locals.
   Return bypasses the pending continuations.
2. [ProgramRules](../language/Language/ProgramRules.lean) gives both
   directions of the step clauses for all eight statement forms and
   for continuations. These equations still require the indicated
   expression evaluations. They do not prove total evaluation.
3. [ProgramRequests](../language/Language/ProgramRequests.lean) relates
   requests to the ten typed event forms. In
   [ProgramCalls](../language/Language/ProgramCalls.lean), `bindEvent`
   and `effectEvent` characterize a step from a good API state. The
   instruction and evaluated operands must match the event. A service
   step must justify the reply and successor. `noSilentService` rules
   out skipping the service by using pure evaluation. Tests reject both
   an allocation at an open instruction and a draw with a different
   handle, even when the API allows the submitted event.
4. [ProgramProjection](../language/Language/ProgramProjection.lean)
   covers every step. A silent step preserves the API state. Each
   emitted label has a matching service transition.
   [ProgramRuns](../language/Language/ProgramRuns.lean) defines an SL
   execution query indexed by the exact number of control steps.
   `run_iff` relates its cut-free derivability to finite execution,
   retaining all typed events in order and omitting silent steps from
   the event list. From a good initial API state, `traceOfRun` recovers
   a good final API state and an SL trace. `frameOfRun` preserves a
   compatible passive frame under the same reservation policy as above.

## The finite linear context

The control instruction and continuation determine what may happen.
The finite context records what the program has. Duplicating a pointer
value is allowed. Duplicating an exclusive claim on a cell is invalid.

[ProgramContext](../language/Language/ProgramContext.lean) uses the SL
context type. Every entry is a linear predicate atom. Its name selects
a key and its argument carries the current contents. Allocator history,
the RNG interface, stdout, each live cell and each lexical slot have
separate keys. Slot numbers count from the bottom of the stack, so
entering a scope never renumbers an outer slot. The program can have
two variables pointing to the same cell. `Unique` rules out two cell
claims with that identity, even with different contents.

[ProgramServiceContext](../language/Language/ProgramServiceContext.lean)
checks the resource changes for all ten service events.
[ProgramLocalContext](../language/Language/ProgramLocalContext.lean)
checks local changes for every control clause. A read requires and
returns the same cell. A store replaces that cell with its updated
contents. Free consumes it. Allocation updates the allocator and adds
one raw cell on success. A draw uses the open handle and records the
reply in the trace. The current RNG model has no private seed state.
A write appends only the accepted prefix to the stdout fact. Assignment
updates one lexical slot. Binding introduces a slot, and normal scope
exit removes it. Terminal configurations keep the final local snapshot.

[ProgramLinear](../language/Language/ProgramLinear.lean) defines the
context-indexed execution judgment. Each transition identifies the old
and new facts and the same remaining multiset at both endpoints.
`Fires` requires cut-free SL sequents in both actual contexts, pairing
the instruction query with the corresponding split of resources.
A labeled transition relates these sequents. There is no inference
rule authorizing arbitrary resource replacement. `Run.exchange` and
`Transition.exchange` permit reordering. `Run.endpoints` proves key
uniqueness. `linear_iff` proves equivalence with the packed execution
query for matching good endpoints. Packed state is still the data
format of the instruction query. The finite contexts account for that
same state at every step. These correspondence proofs are in Lean.
An internal R proof of general program properties is still open.

## Quoting an API call in R

[ApiEmbedding.sequent_iff](../verifier/Verifier/ApiEmbedding.lean)
relates the direct R translation of a closed positive API call to the
SL call. [ApiEmbedding.agreement](../verifier/Verifier/ProgramEmbedding.lean)
proves the same answer via the [full SL embedding](indexed-replay.md#full-correspondence).
Both directions hold for every call in the supported API grammar.

`ProgramEmbedding.quotedRun_iff` applies that embedding to the machine's
SL run query. At each given step count, start state, observable event
list and final state, the R query holds exactly when `Execution` holds.
Silent steps count toward the bound. The theorem covers the current
machine. General program verification still needs a proof relating
source execution to those states and transitions.

The stream checker uses the full R query for structured control,
descriptor traces and each memory and output endpoint. It uses a distinct
SL control theory for the stream language. Higher-order R handles
[session induction](stream-copy.md#session-induction-in-r). Lean checks
the local tables. The [joint R goal](stream-copy.md#joint-entry-proof-in-r)
binds both paths and uses the direct API translation. `ApiEmbedding.reflectAt`
recovers actual SL clause evaluations for arbitrary witnesses in any R
model over closed syntax. The interpreter comparison and quantification
over sessions remain in Lean.

## What the program proofs establish

The [stream statement family](statement-execution.md) checks the whole
statement, including reads, assignments and all pure operators.
[Service composition](statement-execution.md#service-steps) now
validates the same prefix of calls against a selected API. The buffer
instance recovers linear transitions on allocation, release, reads,
byte access and writes. The [transfer proof](statement-execution.md#buffered-transfers)
checks both live storage and the prefix visible after the latest read.
The earlier service machine covers other effects. A shared judgment
for all of these services remains open.

For [buffered stream copy](stream-copy.md), the source theorem combines
a control path, descriptor protocol, byte memory and output order over
one finite session. The program is the checked compiler input.

[Local reads and writes](../verifier/Verifier/StreamLocals.lean) use
the existing machine's variable and update slots. Resolution selects the
nearest binding, even with shadowing. The [primitive clauses](../libraries/Libraries/Primitives.lean)
test signed magnitudes and remove exactly one matching request and reply
from the front of the history. [Expression proofs](../verifier/Verifier/StreamExpression.lean)
connect these queries to the interpreter for each depth and for eventual
success. The path proofs use the R session judgment directly.

The [node layout](memory.md) is independent of this application.
`Chain.resultWalk` and `chainBytes` cover pointer traversal and the byte
representation of chains. Context permutation tests check that traversal
follows links independently of storage order.

## Reproduction and next proof

Run `make check` in the toolkit and in the sibling utilities checkout.
The [program plan](deepseek-plan.md#g4-build-the-first-program-and-its-proof)
tracks the remaining internal judgments and environment coverage.
