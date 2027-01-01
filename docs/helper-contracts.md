# Reusing a helper with caller-owned buffers

Run `make frames` and `./build/frames`. The normal output is an A and
a newline. The client writes a newline even when the A fails. It
retries failed allocations and failed newlines. It can run forever.

## What is checked

For every complete path through the [protocol](../examples/frames/frames.spec)
and every argument count in range, the entry consumes exactly the
specified calls and returns zero. There is a compatible SL memory
history. Every compatible history leaves every handle unavailable.
On a failed newline write the helper returns its buffer unchanged so
the caller can retry. On acceptance it releases the supplied buffer.
Both callers release their retained buffer after success.

| Caller | Released before call | Passed to helper | Retained by caller |
| --- | --- | --- | --- |
| primary | 3 | 1 | 2 |
| alternate | 2 | 3 | 1 |

The helper theorem holds for every distinct assignment of positive
signed i64 handles to its inputs, including identities that neither
caller uses. Its memory conclusion requires live input allocations.
The loop proof discharges that requirement at each use.

[Verified.loopBuild](../verifier/Verifier/NamedTarget.lean) combines
the exported helper judgments, R conclusions, caller frames and the
entry and target results for the same build. At least one established
protocol has a complete path. A conjunction of required executions in
this example also checks that each caller can actually run. Users
must review the domain, entry claims and possible omitted behaviors.

## Four source files

The specification gives arguments, ownership and all outcomes.

```text
helpers
  def send = arguments h 10 takes [h]
    replies streamPutByte [~1, 0]
    case failed [streamPutByte 1 10 = ~1] returns ~1 leaves [h]
    case accepted [streamPutByte 1 10 = 0, bufferFree h] returns 0 leaves []
  end
end
```

The parameter `h` stands for an allocation identity. The byte is fixed
at 10. The order of function arguments matters. The order of handles
in `takes` and `leaves` is irrelevant. Each handle parameter must occur
in `takes`. Handles outside this list stay with the caller. The helper
can release any subset of its input handles. In this example there are no input reads.
Every returned handle therefore keeps its exact contents. All non-memory requests remain in the execution
trace. A helper can also take no handles.

The [binding](../examples/frames/frames.bind) supplies the function.

```text
bind send = finish : i64 -> i64 -> i32
```

An `argument n` declaration selects the unary `i32 -> i32` signature.
Unary arguments and numeric arguments in binary declarations are
fixed. Either or both binary arguments can be named handle parameters.
A call supplies just the named arguments in declaration order.
For example, `arguments h k takes [h, k]` permits `send(3, 1)` and
rejects `send(1, 1)`. The same check rejects aliasing with a fixed
handle in the footprint. This restricts ownership transfer. The
language can still have several references to one allocation.

The [implementation](../examples/frames/frames.impl) passes the actual
tokens received from the allocator. The ML calls have private frames.
The [proof](../examples/frames/frames.proof) establishes the contract
from the actual body and exports it through R.

```text
helpers
  establish [send]
  show send by send
end
```

The premise named `send` exists only after checking the declared
branches. The conclusion has the same name. Removing the establishment
or rebinding to a function with different behavior fails. The checker
verifies each branch once and imports its proof for arbitrary remaining
calls. The implementation can contain other local functions. At a
contracted call the checker requires the exact linked body, target,
arguments and branch. Copying the trace into a different function
cannot discharge a reference to the contract.

Caller edges name an outcome and optionally append their own calls.

```text
    step primary via send(1).failed to primary
    step primary via send(1).accepted [bufferFree 2] to done
    step alternate via send(3).failed to alternate
    step alternate via send(3).accepted [bufferFree 1] to done
```

Every use at a state must include all outcomes for the same tuple.
A failure with no release still checks the actual handle argument. The loop
checker expands the service schedules for counting and reply coverage.
The call itself consumes a separate marker during symbolic checking.
The caller cannot consume it with ordinary service instructions.
The helper's code is checked independently of the loop invariant.

See [composing calls and reading input](helper-input.md) for repeated
`via` clauses and the effects of returning a buffer after a read.

## Memory and reply coverage

`buffers 16` requires a per-allocation limit of at least 16.
An invariant with `owns [8, retired, 16]` describes live allocations
1 and 3 of the stated sizes. Allocation 2 has been released. These
positions are indexed by identity. They impose no ordering on the
linear resources. Releasing a handle does not renumber later handles.

The allocator starts empty and issues consecutive identities.
`at third replies bufferNew [~1, 3]` specifies the two outcomes at
the third allocation. Global replies apply unless overridden at a
state. The pool checker computes the next identity from the entire
issued prefix, including retired positions. It requires the allocator
and direct-output choices, along with all permitted read counts, even
if an author deletes a failure from both the protocol and its stated
policy. Fixed schedules outside the
loop still assume the listed responses.

- [HelperSchedule](../verifier/Verifier/HelperSchedule.lean) interprets
  the same substitution in the function arguments and service calls.
  An alternative for a reply must preserve the symbolic request prefix.
  This proves coverage for every substitution. The symbolic verification
  of each function branch quantifies over all substitutions and all
  remaining calls.
- [Frame.sequence](../verifier/Verifier/HelperFrame.lean) checks a
  permutation. Released handles followed by returned handles must
  account for all input handles exactly once. Mapping that permutation
  through any legal substitution gives the concrete frame proof.
- [Frame.drop](../verifier/Verifier/HelperFrame.lean) proves existence
  and the result for every compatible memory run over arbitrary initial
  bytes. Release consumes a live identity. Every other lookup is equal
  before and after the operation.
- [Holds.meaning and Holds.framed](../verifier/Verifier/HelperAgreement.lean)
  use the SL statement and memory queries. The statement judgment
  preserves any suffix. The heap judgment concerns the memory projection
  of the same script. At every reachable caller state the helper
  receives live resources in every compatible heap.
- [Pool.clean](../verifier/Verifier/ProtocolPool.lean) proves existence
  of a full SL memory path and absence of live handles on every such
  path. The checker uses lengths and retirement markers. It does not
  build byte arrays of user-specified sizes.
- [Holds.service](../verifier/Verifier/ProtocolLoop.lean) extends any
  reachable request prefix with any [allocator, input or direct-output reply](../verifier/Verifier/PoolReplies.lean)
  allowed by the corresponding model. At least one complete continuation
  exists for each such reply. Every complete path must satisfy the
  entry result. Output guarantees describe acknowledged prefixes.

## Limits and tests

Each branch has a finite schedule. Only handles are abstract. A
contracted helper may read into an owned allocation at the start
of a case, release handles and retain others. Allocation belongs to
the surrounding pool. An edge may cite a finite sequence of helper
calls followed by caller actions.
Nested proof imports and recursive summaries remain open. Other
service domains still need their own model coverage. Delivery,
fairness, termination, C execution and LLVM binary correctness
are separate obligations.

[Regression tests](../tests/integration/frames.sh) change the ownership,
function, proof, argument, policy and result. Some tests change both
the executable and the proposed trace to agree on an illegal release.
One test supplies handle 1 from both callers and hardcodes
`bufferFree 1` in the helper. This implementation passes both required
executions. The universal contract rejects it. Specializing the contract
to handle 1 lets the proof pass. Another test places a second output
request after the symbolic release and checks that omitting its failure
branch breaks coverage.

A [native harness](../tests/integration/frames.c) varies each of three
allocation delays, the first output result and the newline delay. It
checks identities and the order of releases across 512 combinations.
The tests also substitute two handles, exchange their order in the
returned resources and reject swapped arguments, aliases and retired
identities. They recheck the independent counters example with a unary
helper. Its caller retains all buffers. Claiming even an unused handle
on loan requires evidence that the handle is live.
