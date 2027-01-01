# Entry safety for stream programs

## What the theorem guarantees

Fix a checked program, the actual arguments to its entry, an initial
service state, a service protocol, a state invariant and a postcondition.
Given an [EntrySafe proof](../verifier/Verifier/EntrySafety.lean) and
agreement of the protocol with its SL theory, `EntrySafe.execution`
covers **every interpreter depth and every supplied stream script**.

The interpreter consumes a prefix and leaves the exact remaining calls.
For every service path that permits the consumed prefix, the invariant
holds at the resulting state. If the entry returns, the return value and
state satisfy the postcondition. The same calls, entry body, initial
locals, result and suffix have a joint [SL execution and service
derivation](statement-execution.md#service-steps) via the R embedding.

A failed execution keeps the effects of its consumed prefix. It has one
of three explanations.

- A statement, loop, expression or argument evaluation exhausted fuel.
- The interpreter needs evidence for an enabled service request.
- The remaining script begins with a record rejected by the interpreter.

The third case is impossible when all supplied evidence has been
consumed. A negative service reply can be an ordinary successful
interaction. For example, an allocation refusal gives the program an
opportunity to return an error code.

## Where the obligations come from

[EntrySafe](../verifier/Verifier/EntrySafety.lean) checks the function
table lookup, source type check, argument types and supported syntax.
Its body obligation starts with the actual parameter bindings. Every
return must satisfy the client contract. Falling off the end is forbidden.

[Safe](../verifier/Verifier/PrefixSafety.lean) describes finite interactions
at a particular evaluation depth. Its request rule requires at least one
permitted answer before proceeding. Every permitted answer must have the
right type, and every possible successor must satisfy the continuation.
The invariant holds before each request, on return and at cutoffs.

[Statement rules](../verifier/Verifier/StatementSafety.lean) establish
this property at all depths. Sequencing sends only a continuing result
to the next statement. Loop guards may change the service state. A
continuing iteration has to restore the loop invariant. A return must
satisfy the function's postcondition immediately. Calls get separate
local frames and preserve service changes across the return.

## Service obligations in R

[Request.goal](../verifier/Verifier/RequestSafety.lean) combines two
claims about the same service, state, operation and argument values.

1. [Requests.enabled](../libraries/Libraries/Requests.lean) has an SL
   derivation. It exhibits a successor and a reply with the required
   type. This covers unit, signed i32 and signed i64 results.
2. For every reply and successor, the SL transition implies the R
   response condition. [Request.contract](../verifier/Verifier/RequestContract.lean)
   takes that condition to be the conjunction of the state invariant
   and a relation on reply and state. The service supplies an agreement
   proof and a proof that all its transitions return typed values.

There are two replay formats. One accepts a complete R proof tree.
[Request.replay](../verifier/Verifier/RequestReplay.lean) also supports
a pair of witnesses. The caller gives one typed reply, a successor tree,
a [finite clause derivation](../libraries/Libraries/Api/Replay.lean)
and a universal R proof. The checker reconstructs the service query and
all recursive calls. The universal goal does not depend on the chosen
witness. For a service satisfying agreement, existence of accepted
evidence in this format is equivalent to R provability of the same
request goal. Clients still have to establish the starting invariant.

## Control flow

[Control.Plan](../verifier/Verifier/ControlSafety.lean) annotates blocks,
sequences, branches and loops. The checker requires the reconstructed
statement to equal the requested AST. It generates one R goal for the
connections between contracts. Both the normal exit and the return
condition come from the enclosing statement.

- On continuation, the next precondition must follow for the actual
  locals and service state. A return sends the value and service state
  directly to the enclosing return condition.
- A guard can perform effects. Each Boolean result has its own condition
  on the state after evaluation. The condition must establish the
  precondition of the corresponding branch.
- A loop must restore its invariant on every continuing iteration.
  Returning from the body skips the next test and the code after the loop.
- The entry uses false as its normal exit condition. Reaching the end
  without returning a result is inadmissible.

`Plan.check` replays only these connections. `Plan.entry` additionally
requires independent safety proofs for each block and guard, the initial
assertions, the program type check, entry lookup and supported syntax.
A proof author cannot make an unsafe leaf safe by choosing its annotations.

## Interrupted runs

[Scripted.site](../verifier/Verifier/Scripted.lean) locates a failed
request or a failure independent of the remaining script.
[EntrySafe.inspect](../verifier/Verifier/PrefixEvidence.lean) applies
this result to a safe entry after a legal prefix. A missing or rejected
reply leaves the actual operation pending with its original arguments.
The suffix remains unused. For every legal reply and successor the
continuation is safe. Replacing the suffix after a cutoff leaves the
cutoff unchanged.

[Request.execution](../verifier/Verifier/RequestContract.lean) gives
an R report at every such boundary. It includes the SL service path
and invariant. A return also includes the SL execution and client
postcondition. An interruption records the cutoff or enabled request.
The Lean theorem ties the report to the actual interpreter outcome.
An isolated R proof of an enabled request cannot establish that the
program reached it.

## Checks against vacuity

A supplied script can contain a well-typed reply that the service forbids.
The interpreter alone cannot establish legality. A script with no legal
path for its consumed prefix gives no service postcondition.
`EntrySafe.possible` separately proves that every depth has a legal
interaction reaching a return or a cutoff. The safety proof branches
over all permitted replies. Supplying one desirable script cannot prove it.

[Safety tests](../verifier/Tests/Safety.lean) check a program that
requests one byte from an empty heap. It must return 1 and leave the
heap unchanged on refusal. On success it must release the allocation
and return 0. The heap then has one retired identity and no live cells.
Both paths have SL witnesses. Lean proves that omitting the release or
returning success immediately cannot satisfy the contract. Tests also
cover a disabled operation, a type fault, an invalid remaining reply and
a loop that can run forever.

The allocation example states reachability and both return cases in R.
Its executable replay uses refusal to witness availability. Lean proves
that every accepted allocation condition must cover success as well.
Changing the requested size, result type, successor, derivation or
postcondition invalidates the test evidence. After allocation of
handle 1, a record releasing handle 2 leaves the live heap intact
and the program waiting for release of handle 1.

The second example, `Retry`, uses the same one-byte service from the
empty heap. Its branch guard attempts allocation. Refusal restores the
loop invariant. Success gives handle 1 in this model. The program releases
it and returns immediately. [FiniteControl](../verifier/Verifier/FiniteControl.lean)
checks the blocks and guards from the supplied annotations. It replays
the R proof tree for the control flow. Lean proves the following results.

- `Retry.returns` covers every interpreter depth, initial count, legal
  path and unused suffix. Every return has status 0 and the exact heap
  with one retired identity. A concrete run returns after two refusals.
- `Retry.reject` rules out any entry safety proof for the same return
  contract if the success branch returns before releasing the handle.
  A single legal allocation suffices to refute that program for every
  possible choice of invariant.

## Limits

These results concern the stream interpreter. The [buffer workflow](buffer-workflow.md)
now derives the entry proof from four client files. It checks blocks
and guards using a Lean-verified procedure for finite sets of known
local values, loop heads and service states. Its R proofs cover control
connections. The link to the interpreter remains a Lean theorem.
The copy and scan workflows retain their documented scopes.

Safety permits divergence. A depth cutoff gives no guarantee of eventual
return. A missing reply gives no guarantee of eventual readiness. A client
must state cleanup, trace ordering and output obligations in its contract.
The theorem does not certify native execution, runtime service conformance,
the compiler backend or operating system behavior.
