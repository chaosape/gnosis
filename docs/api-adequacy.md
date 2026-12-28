# Checked logical API fragment

Gnosis needs to answer three different questions.

1. Which calls do the clauses permit?
2. Do those calls describe the intended typed state changes?
3. Does a particular implementation conform?

Lean now answers the first question for a class of positive definitions.
It answers the second for the initial memory, RNG and stdout theory.
For the third it checks API histories from the scripted interpreter.
The native runtime, LLVM lowering and program control still need proofs.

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
lifts that execution to each permitted passive frame. The workflow
still checks individual executions.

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

## Reproduction and next proof

Run `lake build GnosisLibraries GnosisLanguage GnosisVerifier` and `make check` from the
root. The library, language and verifier tests print and bound theorem dependencies.
Construction uses at most `propext` and `Quot.sound`. Semantic reflection
and the final trace theorems also use `Classical.choice`.

Next define labeled evaluation of the typed program in SL. A program
configuration must determine the next allowed instruction, its operands,
control successor and any API event. Prove that an API call consumes one
matching `stepSlot` transition and that internal steps leave the API state
unchanged. Show that projecting executions gives exactly the recorded API
history for the interpreter. An arbitrary legal history can include events
the program would never request. Trace adequacy alone cannot exclude them.
See [G4](deepseek-plan.md#g4-build-the-first-program-and-its-proof).
