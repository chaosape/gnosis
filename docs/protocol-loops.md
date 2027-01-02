# Proving loops with finite control and event counts

A checked loop claim guarantees the exact calls and status of the
bound entry for every finite path from the initial state to the final
state, at every argument count in range. The path can revisit a state
any number of times. Each permitted reply inside an iteration has a
continuation that can finish. The environment can still refuse forever.

Run `make retry` and `./build/retry`. The [program](../examples/retry/retry.impl)
writes OK and a newline, retrying only the current byte. The application
has four Gnosis files and needs no application theorem in Lean.
An optional [device contract](logical-apis.md#check-every-finite-path-through-a-loop)
checks every finite path against the same output service, including
the retry edges that a successful run never visits.

## File invariants

[Standalone replay](proof-sessions.md#replay-a-loop-from-ir) checks the
decoded file without opening the implementation, binding or source
proof. The source verifier looks up locals by name. Source invariant
rows may be reordered. The exporter orders mutable locals by their
declarations, newest first, and proposes the first unconditional jump
target as the loop header. A certificate can supply another label.

For example, the retry entry declares `phase` and then `running`. Its
first row reads `[running = true, phase = i32 0]`. The
[frame check](../verifier/Verifier/LoopFrame.lean) reads rows from
right to left starting at slot 2. The entry reserves slots 0 and 1 for
scratch and argument storage. Slot 2 must hold zero and slot 3 must
hold true. Local names in the certificate are explanatory. Reading a
slot whose value was neither claimed nor written in the current
segment fails. The checker assumes no register contents at a visit.

The [instruction check](../compiler/Compiler/IRSlice.lean) accepts
concrete tests and service requests, literal scalar operations, and
wrapping i32 counters shifted by constants. It follows branches and
checks helper bodies against the same ordered calls. Helper contracts
also describe resource footprints. They cannot make a mismatched
instruction or missing service call pass. Unsupported arithmetic,
unresolved tests, mismatched layouts and exhausted local fuel can
reject valid files. The file result concerns `gnosis_main` and the
selected protocol claims. Use release replay to establish the source
relationship.

## Specify the protocol

Keep a positive [execution claim](reasoning-programs.md) for a required
example. Follow it with a loops section in the [spec](../examples/retry/retry.spec).
The example defines four states.

```text
  def writes = before [] start first
    replies streamPutByte [~1, 0]
    step first  [streamPutByte 1 79 = ~1] to first
    step first  [streamPutByte 1 79 = 0] to second
    step second [streamPutByte 1 75 = ~1] to second
    step second [streamPutByte 1 75 = 0] to newline
    step newline [streamPutByte 1 10 = ~1] to newline
    step newline [streamPutByte 1 10 = 0] to done
    finish done after [] returns 0
  end
  ensures retries : writes
```

- Before and after are fixed schedules outside the loop. Each edge
  gives the exact request and reply list of one iteration. An edge
  can contain zero, one or several calls.
- Declare the allowed integer replies once per service inside the loop.
  Unit results are implicit. Values have the width in the service
  signature. Every declared service must occur. Every response on
  an edge must be permitted.
- Every source of an edge must be reachable from the start. Every
  destination needs a route to the exit. For each call, every permitted
  answer needs a matching edge from the same state, preserving all
  earlier calls and answers and the current operation and arguments.
  Only the suffix and destination may differ. An application cannot
  remove a failure edge and keep the same reply policy.
- The [binding](../examples/retry/retry.bind) associates each claim
  with the same i32 entry. The [proof](../examples/retry/retry.proof)
  supplies the representation of the abstract states.

```text
loops
  induction running
  invariant first   [running = true,  phase = i32 0]
  invariant second  [running = true,  phase = i32 1]
  invariant newline [running = true,  phase = i32 2]
  invariant done    [running = false, phase = i32 2]
  by mp (mp frame input) (mp induct (pair step exit))
  cases
    establish [writes]
    show retries by writes
  end
end
```

Use `induction running` for a unique loop with a named Boolean guard.
Use `induction while` for the only loop in the entry when the guard is
an expression. A helper's loops belong to the helper. An ambiguous
selection fails. Each row lists the live local bindings being tracked.
The order may differ across rows and from the ML declarations. Supply
each name once. Supported values include booleans, i32 and i64 literals,
the symbolic argument count `argc`, the accumulated event count `count`
and additional counts written as `measure name`.

### What the induction checks

1. The outer proof checks entry, initialization, use of the summary,
   any calls after the loop and the return. An invariant with the
   wrong starting value fails here.
2. For each edge, the actual guard must evaluate to true at its
   source. The actual body must consume exactly the listed calls and
   establish the destination row. This includes failure and retry
   edges. The guard must evaluate to false at the final row. Guard
   evaluation must preserve every possible suffix of service replies.
3. The [exchange proof](../verifier/Verifier/FrameExchange.lean)
   permits adjacent, differently named bindings to change places
   together with their values. The checker applies the same exchanges
   to the initial and final rows. This preserves assignments, scope
   exit, the caller's remaining locals and the exact service suffix.
   No exchange of shadowing occurrences of the same name is allowed.

The optional `by` line is an R derivation. Its [rule](../prover/Prover/LoopRule.lean)
has the following premises, instantiated for each finite path.

    input    the entry satisfies its argument assumptions
    step     every edge has a true guard and a checked body transition
    exit     the final guard is false
    induct   (step and exit) -> summary
    frame    input -> summary -> result

`pair step exit` supplies the two premises for induction. Applying `frame`
to the input and summary yields the execution of the enclosing
program. Omitting `by` elaborates the same direct term shown above.
Both forms undergo R replay. Lean justifies the induction implication
by path induction and the frame implication by symbolic execution.
The R term composes the premises. It cannot supply a missing transition.
The `cases` section then proves the named contract conclusions.

### Two programs under one contract

The [countdown implementation](../examples/retry/countdown.impl)
uses a single counter. It tests `!remaining > 0` and decrements the
counter only on success. Its [proof](../examples/retry/countdown.proof)
uses `induction while` with remaining values 3, 2, 1 and 0. It shares
the original specification and binding. Run from the repository root.

    make tools
    bin=.lake/build/bin
    p=examples/retry/retry
    other=examples/retry/countdown
    "$bin/gnosis-workflow" --prove "$other.impl" "$p.spec" "$p.bind" "$other.proof"

To replay the R composition alone, run the following after `make logic`.

    work=$(mktemp -d)
    "$bin/gnosis-workflow" --loop-claim > "$work/claim"
    "$bin/gnosis-workflow" --loop-proof "$other.impl" "$p.spec" "$p.bind" "$other.proof" > "$work/tree"
    "$bin/logic-check" --reasoning "$work/claim" "$work/tree"

This export checks the implication from the five premises. The
[application replay](proof-sessions.md#replay-a-checked-program) checks
the premises against the program and protocol. The R composition
certificate alone cannot identify or verify an executable.

## Count events across helper calls

Run `make refusals`. The [implementation](../examples/refusals/refusals.impl)
calls a helper to try an allocation and a second helper to increment
a local word. Its [contract](../examples/refusals/refusals.spec) says
exactly which events count.

```text
  def retry = before [] buffer 8 start waiting
    replies bufferNew [~1, 1]
    step waiting [bufferNew 8 = ~1] to waiting
    step waiting [bufferNew 8 = 1, bufferFree 1] to done
    finish done after [] returns count bufferNew = ~1 mod i32
  end
```

The [proof](../examples/refusals/refusals.proof) gives the interpretation
of the two states.

```text
  invariant waiting [waiting = true, attempts = count] owns empty
  invariant done [waiting = false, attempts = count] owns retired
```

The logical count is a natural number. It counts matching calls in
the concatenated edge labels. Omitting `= ~1` counts every call of
that service. Neither the before nor the after schedule contributes.
[Result.append](../verifier/Verifier/ProtocolCounter.lean) proves
additivity. Each edge must advance the representation by exactly its
contribution for every prior count. The proof starts at zero and
checks the full return word modulo 2^32. `Result.exact` recovers the
ordinary signed result below 2^31. A shell exit code can truncate it.

[Symbolic execution](../verifier/Verifier/SymbolicStatement.lean)
checks both supported call signatures. It evaluates arguments in
order, runs the linked callee in its own frame, then restores the
caller with the returned value and remaining calls. These calls
must fit the proof construction budget within a single iteration.

The optional `buffer 8` adds an independent
[resource obligation](../verifier/Verifier/ProtocolResource.lean).
For every allocator limit at least eight, the memory projection of
each completed path, including before and after, has an SL transfer
history. Every such history ends without a live buffer. The checked
fragment admits refusals and one fresh allocation with handle 1.
It tracks `empty`, `live` and `retired` across edges. Omitted rows of
ownership default to empty. The checker rejects an unpaired release,
a second success or a live allocation at return. Without a buffer
declaration the loop claim makes no heap guarantee.

[Tests](../tests/integration/refusals.sh) drop an increment that the
immediate success example cannot observe. A second mutation drops the
release from both the implementation and the trace. Both are rejected.
Another version counts both replies and carries the live handle past
the loop. It rejects release of the wrong handle after the loop. A
native test provider refuses up to 65537 requests and observes the
full return word and release count.

Use [framed helper contracts](helper-contracts.md) and `buffers` for
several live allocations, checked failure policies and reuse across
call sites with distinct handle arguments.
[Successive calls and input](helper-input.md) cover repeated transfers
on one edge and the effects of short reads into borrowed buffers.
The `buffer` form above retains its single-handle semantics.

## Compare counts at a join

Run `make tallies`. The [client](../examples/tallies/tallies.impl)
first acquires a buffer. It then calls a helper to write a newline,
retaining ownership through every retry. It frees the buffer and
returns the number of failed writes. Allocation refusals do not
contribute to the status. Either operation can fail indefinitely.

The [specification](../examples/tallies/tallies.spec) names extra
measures before the finish line. The name `count` refers to the
counted return value. All counts describe the same edge history.

```text
    measure requests = count bufferNew mod i32
    measure refusals = count bufferNew = ~1 mod i32
    measure writes = count streamPutByte mod i32
    finish done after [bufferFree 1] returns count streamPutByte = ~1 mod i32
    balance requests = refusals + 1
    balance writes = count + 1
```

Each balance is an equation on the logical counts at exit. Its right
side is a sum of measure names with an optional signed constant.
For example, with an additional success count one can instead prove
`balance writes = count + successes`. Every name must resolve. Use a
distinct left side for each equation. The word representation wraps,
but the equations hold over the integers before conversion.

The [proof](../examples/tallies/tallies.proof) supplies the difference
between the left count and the sum of right counts at each state.
Omitted offsets are zero. At the output state exactly one allocation
has succeeded and all preceding writes have failed.

```text
  invariant emit [running = true, handle = i64 1,
    errors = count, attempts = measure writes,
    denied = measure refusals, allocations = measure requests] owns live
    offsets [requests = 1]
```

[Induction](../verifier/Verifier/ProtocolLoop.lean) checks that the
initial differences are zero and every edge preserves the declared
offsets. It checks the local words independently against each named
event count. At exit the differences must equal the constants in the
specification. The R atom includes the equations for every completed
path. `Holds.join` also proves that any two histories reaching the
same state have the same differences. Both histories can take a common
suffix to the exit. Subtracting its contribution gives the result.
The [tests](../tests/integration/tallies.sh) reject swapped measures,
a wrong intermediate offset, stale ownership and an incorrect result
after failure. The native harness varies both failure counts independently.

## Audit the guarantee

Start with [Verified.loopBuild](../verifier/Verifier/NamedTarget.lean).
It gives one module that prints the agreed text for the entire build,
preserves every established protocol path and excludes instruction
model faults under typed service replies. Each complete path has
the declared balances and, when a buffer is declared, the SL
allocation and cleanup guarantee for that very script. The same
certificate yields the R conclusions and at least one established
protocol with a complete path. A disjunction need not establish each of its alternatives.
[Verified.loopClaims](../verifier/Verifier/ExecutionWorkflow.lean)
also exposes both rendering equalities directly.
[ProtocolLoop.Holds](../verifier/Verifier/ProtocolBase.lean) requires
a complete path. Its `prefixes` theorem extends any finite walk to a
complete execution. Its `answers` theorem extends a prefix ending at
any call inside an edge with any declared answer. The continuation
can depend on that answer. These are existence statements about
completing prefixes, with a universal claim for all complete paths.

For eligible window protocols, [Verified.included](../verifier/Verifier/NamedTarget.lean)
also starts at the file interpreter. Every completed interaction with
the modeled buffer and single-byte services recovers an established
path. Every finite prefix between calls admits a legal completion
from the same registry. See the [conditions and scope](byte-windows.md#starting-from-the-file).

[EntryCase.Exact](../verifier/Verifier/EntryWitness.lean) requires
the entire script to be consumed in SL, the interpreter and both
compiler models, with sufficient fuel. It permits no hidden argument
probes. The number of arguments plus one must be below 2^31. Search
for routes through the finite graph and the outer symbolic checker
have finite budgets. These budgets do not limit runtime path length.

The reviewer must still check the reply domain, the fixed schedules
and whether the protocol describes the intended service. This rule
checks only the stated buffer projection for ownership. Other service
legality, fairness, delivery and native refinement remain separate
obligations. The optional progress proof below covers termination
under a stated bound on environment events. General arithmetic invariants, recursive call
induction and arbitrary resource relations are outside this syntax.

[Regression tests](../tests/integration/retry.sh) reject a missing
reply after a prior failure, unreachable edges, trapped states,
incorrect invariant rows and a skipped retry that passes the
successful execution example. They also check a native failure
and compare the two LLVM outputs. Removing both the failure replies
and their edges leaves a provable but weaker specification. Checking
against the prior review snapshot rejects that change.

To pin the specification and binding, keep the review file under
human control. From the project root, save it after review and pass
it back on each later check.

```sh
c=examples/retry/retry
wf=.lake/build/bin/gnosis-workflow
"$wf" --interface "$c.spec" "$c.bind" > build/retry-review.json
"$wf" --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof" \
    --against build/retry-review.json
```

For payload-dependent observations, buffered writes and interleaved
direct offers, see [readable buffers and ordered output](byte-windows.md).

## Conditional progress

A loop may name environment replies in its specification. The proof
orders the invariant states from lowest to highest rank. For example,
[copy](../examples/copy/) uses the following declarations in its
specification and proof respectively.

```
progress [bufferNew = ~1, streamRead = 1, streamRead = 2]
rank [done, read, single, tail, both, reserve]
```

List every invariant state once. Each edge must either contain a named
event or go to a strictly lower rank. In this example allocation refusal
can repeat and a nonempty read can start another write cycle. Once those
events stop, all remaining edges decrease the rank.

[Holds.noInfinite](../verifier/Verifier/ProtocolBase.lean) rules out an
infinite path with bounded cumulative event count. The count uses
natural numbers. The bound can depend on the execution. `Holds.maximal`
places a finite path with no outgoing step at the declared exit. Both
statements concern the declared graph. A blocked read, permanent
refusal or infinite input can still prevent the program from returning.
