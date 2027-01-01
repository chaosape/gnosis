# Readable buffers and ordered output

Run `make copy` and then `printf 'hello' | build/copy`.
The [specification](../examples/copy/copy.spec) declares a protocol
for copying stdin to stdout. Its [binding](../examples/copy/copy.bind)
selects the ML entry and input helper. The [proof](../examples/copy/copy.proof)
gives the loop invariant and derives the R claims. The
[implementation](../examples/copy/copy.impl) uses the same buffer for
every read.

## What follows

For every finite path to the declared exit, fix the allocation decisions,
read counts, write counts and failures. Choose any supply of input bytes
with the reported lengths. Each choice may depend on the earlier transfer
history, descriptor, handle and count. For every argument vector in range
and every allocation limit of at least two, the build theorem gives a
compatible execution.

- A byte load returns the actual byte at that offset in the latest input.
  The same value is used by the linked output request.
- Every compatible SL heap is empty of live buffers at return.
- Status 0 requires a final read of zero bytes (EOF) on descriptor 0
  before cleanup. All bytes received on descriptor 0 were accepted
  on descriptor 1, in order, with exactly the same multiplicity.
- Status 1 implies that the accepted bytes form a prefix of the received
  bytes. The prefix may be empty or the entire input. The status is the
  actual count of terminal errors in this protocol, which is at most one.
- The same calls and status occur in SL, the named and flat models,
  and the interpreter reading the emitted LLVM subset.
- The registry simulator and the linked list model reproduce the same
  memory calls and transfer history. Every slot is empty and there are
  no live list nodes at exit. Each buffered transfer may be interrupted
  any finite number of times before its final result.

See [Verified.loopBuild and Replayed](../verifier/Verifier/NamedTarget.lean).
The guarantee concerns bytes already read. It does not say that an
external input ever ends, an allocation eventually succeeds or a peer
receives the accepted bytes. A failed read may follow complete delivery
of the preceding input to the output interface. Fixed calls outside the
loop assume their declared responses. The theorem does not quantify
over arbitrary native executions.

## Starting from the file

The [converse theorem](../verifier/Verifier/FileInclusion.lean) starts
with an execution of the emitted text in the Gnosis file interpreter.
It takes no protocol path as input. The argument count including the
program name must be below 2^31. The allocation limit must meet the
declared capacity. For copy this is two bytes.

The interpreter must finish on exactly the supplied events. The buffer
calls must be produced by the [retry and registry model](../runtime/README.md#buffer-adapter)
from an empty initial list. The only other allowed calls are valid
single-byte offers that succeed or fail. The service model determines
loaded bytes. It permits arbitrary input, short transfers, allocation
refusals, errors and EOF. It does not assume the protocol's ordering,
exit code or cleanup.

For every such completed execution, the proof recovers a walk in the
declared protocol with the same calls, replies and return word. The
source entry has an SL derivation for this script. The final buffer
list is empty. The byte comparison uses the actual transfer history,
with direct offers interleaved in call order. Thus a completed modeled
run of copy cannot escape the success or error cases above.

The proof compares the next request on two traces with the same past.
If a service supplies a different answer, the checked reply policy
provides a continuation preserving the entire past. Induction on the
completed trace allows this change at any number of positions. A
second proof shows at least one run finishes for every in-range
argument vector and sufficient capacity, even with arbitrary finite
interruptions. Some environments can still refuse or block forever.

[Verified.included](../verifier/Verifier/NamedTarget.lean) supports the
additional build message when every loop atom has `windows` and
`conserves`, an empty prelude, signed integer arguments and only
releases after the loop. Signed arguments matter because the target
erases the distinction between i32 and u32. For a disjunction the
guarantee applies to at least one established atom. The copy example
has a single loop atom.

## Prefixes between calls

Stop the interpreter after any finite sequence of calls answered by
the modeled services. The [prefix theorem](../verifier/Verifier/FilePrefix.lean)
gives a possible completion from that exact registry. It preserves
the calls and replies already seen, all earlier attempts, the buffers
and the input bytes. If the interpreter already requested the next
operation, the completion starts with that symbol and those arguments.
If its fuel ran out, the proof can use more fuel. No fault state
satisfies the continuation condition.

The [supply proof](../verifier/Verifier/PrefixSupply.lean) recovers a
source of bytes from the existing history. The position in the log
distinguishes repeated reads of the same size on the same descriptor
and handle. Replaying a continuation on that supply must retain every
previous observation. It may choose new bytes on future reads.

This applies at call boundaries. It does not require an interrupted
system call to finish. Existence of a legal continuation gives no
guarantee that a particular external device will choose it.

## Use the rules

In the specification, `windows 2` requests a pool with arbitrary input
payloads. Each state has an allocation row in the proof. An entry
`owns [2] readable [1 = 1]` means handle 1 has capacity two and its most
recent read supplied exactly one byte. A proof can forget a readable
range. It cannot restore that range from capacity or old initialized
storage. A second read replaces the fact even through an alias.
EOF and error reset the length. Release removes it. Other handles keep
their facts through intervening helper calls.

An observation stands for a family of edges.

```text
observe single bufferByte 1 0 as b [streamPutByte 1 b = 0] to read
observe single bufferByte 1 0 as b [streamPutByte 1 b = ~1] to done
```

These edges check the actual ML helper body for every byte from 0
through 255 and each permitted output response. The caller uses
`via receive(1).short` to reuse the input helper contract. It checks
`emit` through ordinary symbolic function execution. The observation
syntax currently covers a load followed by zero or more direct offers
of that byte. These edges may choose a destination by output status.
A single observation template retains the same destination for every
byte. A literal reply is insufficient for arbitrary input.

The ordinary `buffers` discipline still realizes each fixed script for
every payload. The [window checker](../verifier/Verifier/ProtocolWindow.lean)
instead proves the existence of a compatible path for each supply.
[SameSchedule](../verifier/Verifier/ProtocolBase.lean) allows variation only
in a loaded byte and its dependent output arguments. The checker also
requires every service reply at its original position in the path.
A write must offer a nonempty range within the latest prefix, even when
it ultimately fails. It records only the accepted part.

## Compare sequences

In the specification `conserves 0 to 1` requires
an EOF observation on success as well as a sequence comparison.
It restricts the services and descriptors of the whole path. A counted
return identifies failures. A list of counted events counts a matching
call once. The checker proves the result before word conversion.

The proof annotation `pending 1 1 1` means one byte remains at offset
one on handle 1. At a running state, the received sequence equals the
accepted sequence followed by the pending suffix. Without a pending
annotation those sequences must agree. An output advances by the
acknowledged count. A short write cannot skip or resend a byte.
The full read branch sends two bytes together. After a one-byte write,
only the second byte remains. The short read branch loads and offers
the first byte. A zero write, output error or read error closes the
flow with status 1. An ordinary exit requires an empty suffix.

[ByteFlow](../verifier/Verifier/ByteFlow.lean) relates the interleaved
output log to the same SL memory path in both directions. Its generic
rules currently cover silent allocation or release, a single read or
write, and one load followed by one direct byte offer. A flow can have
an arbitrary number of these edges. [ProtocolFlow](../verifier/Verifier/ProtocolFlow.lean)
checks each edge and proves the invariant by path induction.
The [tests](../tests/integration/copy.sh) also check a second client
that borrows a different buffer between a read and a load. It makes
no equality claim for the additional input.

## Trust boundary

The [registry model](../runtime/README.md#buffer-adapter) checks replay
and refinement of buffer calls. The [compiler check](../compiler/README.md#flat-layout)
connects the file interpreter to the verified flat runner. Executing that
text with LLVM, compiling C, token lookup in native memory, platform
I/O and external delivery remain separate obligations.
