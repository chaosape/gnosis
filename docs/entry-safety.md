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

[Scripted.replay and Scripted.stopped](../verifier/Verifier/Scripted.lean)
justify the split into consumed and unused replies. They are independent
of any particular program contract. On successful runs any replacement
suffix gives the same result. On failure removing a malformed suffix
can expose a request for the first missing reply.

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

## Limits

This is a Lean metatheorem for the stream interpreter. The service and
successful execution queries use the existing SL embedding in R. The
safety rules, arbitrary invariants and prefix classification are still
in Lean. The parser smoke test compares an ML example to the explicit
AST used by the proof. No general external safety proof decoder exists
yet. The existing copy and scan workflows retain their documented scopes.

Safety permits divergence. A depth cutoff gives no guarantee of eventual
return. A missing reply gives no guarantee of eventual readiness. A client
must state cleanup, trace ordering and output obligations in its contract.
The theorem does not certify native execution, runtime service conformance,
the compiler backend or operating system behavior.
