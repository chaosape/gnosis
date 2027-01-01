# Composing calls that own buffers

Run `make relay drain` from the Gnosis root. Both clients have an ML
implementation, a specification, bindings and an R proof. The checker
verifies their contracts against the actual functions before importing
any helper result. Neither client needs a Lean proof of its own.

## Two calls and a private allocation

[Relay](../examples/relay/) allocates three buffers. It retries failed
allocations. It offers an A and a newline to standard output. It returns
the number of failed byte requests. A failure on the first request
still leads to the second request. Running `./build/relay` normally
prints an A and a newline and returns zero.

The caller gives handles 1 and 2 to `offer`. It keeps handle 3 private.
The first helper returns handle 1 on both branches. The second helper uses
that handle. The caller releases any remaining loans after both calls.

| First reply | Second reply | Released by helpers | Released by caller before exit | Status |
| --- | --- | --- | --- | --- |
| accepted | accepted | 2, 1 | 3 | 0 |
| accepted | failed | 2 | 1, 3 | 1 |
| failed | accepted | 1 | 2, 3 | 1 |
| failed | failed | none | 2, 1, 3 | 2 |

The [specification](../examples/relay/relay.spec) writes each sequence
in execution order. This edge covers a successful first request followed
by a failed second one.

```text
step emit via offer(1, 2).accepted via finish(1).failed [bufferFree 1] to done
```

The edge ends with handle 3 live. The final suffix releases it.
Each `via` cites a specific case on one checked function with a specific
argument tuple. The optional list at the end belongs to the caller.
There can be any finite number of citations, including repeated calls
that make no service requests. Each consumes one call marker. Helper
coverage checks each case after the same earlier outcomes and arguments.
The service check independently requires every permitted reply for the
full preceding request trace.

[HelperChain](../verifier/Verifier/HelperChain.lean) computes which
handles must be live at entry. An identity used by two calls occurs once
in that initial set. The proof walks the calls in order, removing
released identities and passing returned ones on. Extending a
contract to the caller's larger set preserves unrelated allocations.
`Frame.append` composes the exact byte guarantee for calls without
reads. `Footprint.append` also accounts for reads.

[Linked.atCalls](../verifier/Verifier/HelperAgreement.lean) requires
each next precondition in every intermediate heap allowed by SL.
`Holds.framed` gives both the individual and combined guarantees for
every reachable use. An existential run alone would allow a lucky
choice of input to hide a broken continuation.

## Reading into a borrowed buffer

[Drain](../examples/drain/) consumes standard input in requests of
two bytes. It retries allocation failures. Both full and short reads
continue the loop. EOF returns zero and a read error returns one.
Every completed path frees the buffer. Try
`printf 'abc' | ./build/drain`. This client produces no output.

```text
def receive = arguments h 2 takes [h]
  replies streamRead [~1, 0, 1, 2]
  case full [streamRead 0 h 2 = 2] returns 1 leaves [h]
  case short [streamRead 0 h 2 = 1] returns 1 leaves [h]
  case eof [streamRead 0 h 2 = 0] returns 0 leaves [h]
  case error [streamRead 0 h 2 = ~1] returns ~1 leaves [h]
end
```

Here `leaves [h]` returns ownership of the same allocation. The
service response determines the memory change. A positive count
writes exactly that many input bytes starting at offset zero. Later
bytes and other allocations are unchanged. EOF and error write no
bytes. A caller cannot infer that the old suffix belongs to the new
input.

- [PoolInput](../verifier/Verifier/PoolInput.lean) proves the exact
  overwrite, readback, service history and preservation of other
  allocations for every compatible read. `Supply` chooses arbitrary
  bytes of the reported length using the prior transfer history,
  descriptor and handle. The device can vary the payload at each read.
- [HelperEffect](../verifier/Verifier/HelperEffect.lean) checks input
  ownership and sizes, proves that read effects compose and preserves
  the previous exact frame guarantee when there are no reads.
  A helper branch may start with a finite sequence of reads before
  its other operations. Each read targets a handle in `takes`.
- [PoolReplies](../verifier/Verifier/PoolReplies.lean) checks failure,
  EOF and every positive count up to the requested size. Removing
  the same outcome from both the protocol and the reply declaration
  still fails. The checker compares policy length to the request
  size before constructing a range of counts.
- [ProtocolPool](../verifier/Verifier/ProtocolPool.lean) validates
  the request against the actual live allocation, even for a script
  expecting EOF or failure. Every complete pool path admits an SL
  memory run for every supply. All compatible runs leave no live
  allocation. [Verified.loopBuild](../verifier/Verifier/NamedTarget.lean)
  combines these guarantees with R replay and the source and modeled
  target executions for the emitted program.

## Limits

The [input regressions](../tests/integration/drain.sh) cover two
reads in one helper and a read between two other helpers. Deleting
one of the nine possible pairs of replies for two one-byte reads
breaks the proof, even if that reply exists after another prefix.

The pool rule enumerates read counts. Large request sizes need a
symbolic range rule. [Byte windows](byte-windows.md) justify
`bufferByte` and `streamWrite` in the caller, including an observing
helper checked through its body. Independently reusable helper
contracts for payload-dependent responses remain open. Allocation
belongs to the caller. Nested contract imports and recursive summaries
remain open. Fixed requests before and after a loop still assume the
stated replies. The protocol permits unbounded retries. It gives no
termination or fairness guarantee.

These theorems concern the source, SL services and checked compiler
models. The [native tests](../tests/integration/drain.sh) exercise
the compiled programs separately. They do not establish semantics
for the LLVM text, runtime conformance, descriptor availability or
physical delivery.
