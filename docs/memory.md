# Byte memory and typed views

## Contract

An address contains an allocation identity and a byte offset. For a
write of n bytes at offset i, look up that identity in the live heap
and require `i + n <= allocationSize`. The entire range must fit.
A bad access has no successful transition and writes no prefix.
An empty access can start at the end of a live block. It still needs a
live identity and cannot start beyond that point.

For a four-byte allocation b, these are the expected results.

| Request | Result |
| --- | --- |
| Write [10, 20, 30, 40] at (b, 0) | All four bytes replaced |
| Write [50, 60] at (b, 3) | Rejected |
| Call calloc(2, 3) | On success, a fresh identity c with six zero bytes |
| Retry the two-byte write at (b, 3) | Still rejected |
| Write [50, 60] at (c, 3) | Accepted |
| Resize b to five bytes | On success, a new identity d with four retained bytes and one uninitialized byte |
| Write at (b, 0) after that resize | Rejected, including through old aliases |
| Write [50, 60] at (d, 3) | Accepted |

A contiguous array can occupy one allocation. A link from b to c does
not extend b. To access the next node, read its address and use the
appropriate ownership for that allocation.

## Model and checked results

[Heap](../libraries/Libraries/Memory/Heap.lean) uses a finite table.
Identity zero is reserved. Each allocation gets a new positive identity.
Free leaves a retired entry, so earlier identities retain their meaning.
An uninitialized position is distinct from a byte containing zero.

- `malloc` reserves uninitialized space. `calloc` computes count times
  width with natural numbers, checks the target limit and zeroes the
  new block. In this model a zero-size request can return a fresh,
  empty allocation.
- `read` requires a live, in-bounds range containing initialized bytes.
  `write` allows uninitialized destinations. `write_safe` establishes
  the bound, unchanged size, readback and preservation of all other
  allocation identities. `split_write` preserves both surrounding
  regions, including their initialization state.
- `free` and `realloc` require a live base address. Successful resize
  preserves the shorter prefix, leaves any extra bytes uninitialized
  and retires the old identity. A rejected request returns no successor.
  The caller retains the old state.
- [Lifetime](../libraries/Libraries/Memory/Lifetime.lean) proves
  `outside_after` and `stale_after`. No finite sequence of modeled
  changes can make a previously out-of-bounds write to a live identity
  legal at that identity, or revive a freed identity.

[Bytes](../libraries/Libraries/Memory/Bytes.lean) defines the bounded
overwrite as a positive recursive SL relation. A skip consumes one
existing position. A put consumes one old position and one payload byte.
Finishing preserves the entire suffix. `patch_exact` characterizes even
the raw result tree. `patch_iff` characterizes cut-free derivability at
typed inputs. The executable overwrite agrees in both directions.

[Clauses](../libraries/Libraries/Memory/Clauses.lean) extends this SL
family with arithmetic, sizing, identity selection, reading, six requests
and finite histories. The limit bounds each new block. It is fixed for
the history. It does not bound the sum of all live sizes.

- [Step](../libraries/Libraries/Memory/Step.lean) proves `step_exact` for
  arbitrary result trees at typed requests. A successful SL query
  determines both the successor heap and the reply. `step_iff` agrees
  with `perform` for malloc, calloc, free, realloc, read and write.
  `rejected` excludes even a malformed raw answer on failure.
- [Trace](../libraries/Libraries/Memory/Trace.lean) recovers every hidden
  intermediate heap. `trace_iff` equates cut-free SL derivability with
  replay of all requests and claimed replies. `after_free` and
  `no_overrun` transport the lifetime guarantees to those queries.

## Ownership and mutation

[MemoryContext](../language/Language/MemoryContext.lean) represents the
allocator frontier, each live extent and each byte as separate atoms
in the finite SL context. The identity and offset determine the byte
key. `unique_context` proves that these keys cannot collide.
`region_append` permits splitting a range and recombining its parts.
Aliasing an address grants no second exclusive claim.

[MemorySteps](../language/Language/MemorySteps.lean) checks replacement
of the affected facts with exactly the same remaining multiset on both
sides. A read keeps the range. A write changes just the requested byte
facts. Allocation issues the extent and initial contents. Free consumes
all the facts for that block. Resize composes retirement and fresh issue.
`write_adequate` relates the finite-context write judgment to execution
in both directions, for either ordering of the respective heap facts.
The ground SL overwrite query and the context replacement are separate
requirements. The model adds no logical axiom licensing mutation.

[MemoryAllocator](../language/Language/MemoryAllocator.lean) gives all
six operations a footprint. `transition_iff` and `path_iff` establish the
correspondence between steps, histories and their finite-context
replacements at endpoints representing the specified heaps. Resize
consumes the old block and frontier in one transition. Its intermediate
retired table is private. These are whole-heap results. An arbitrary
client still needs the appropriate permissions.

## Output from a buffer

[Output](../libraries/Libraries/Memory/Output.lean) links the allocator
and service theories and adds one positive SL clause. A request gives
an address and length. The clause hides a byte sequence shared between
a read with an unchanged heap and a stdout event. The caller cannot
choose a different sequence to send. The service sees just the stream
state, with its legacy node table empty.

[MemoryIO](../language/Language/MemoryIO.lean) proves `send_iff` for the
existing nonempty stdout interface. Every requested byte must be live,
in bounds and initialized, even if the interface accepts only a prefix
or returns an error. For example, given [90, 65, 66, 67] at b, requesting
three bytes at offset one and receiving a count of two appends [65, 66].
All four bytes stay in the heap. A retry can read [67] at offset three.
A return larger than the request has no derivation. A negative return
leaves the history unchanged.

- `Send.frame` accounts for the buffer and stdout facts together, with
  any compatible extra context and exchange. The caller retains the
  byte facts. The only change is the stdout history.
- `Send.remaining` proves that advancing the pointer by the accepted
  count gives a readable suffix. History followed by that suffix equals
  the old history followed by the original request. Zero progress is
  possible. Acceptance does not guarantee eventual delivery.
- `send_store` relates a typed store to output of its exact encoded
  bytes. Integer formatting is a separate operation.

## Indexed language values

[MemoryLayout](../language/Language/MemoryLayout.lean) defines a layout
for a family D indexed by I. At index i the encoder consumes a D i and
the decoder returns an optional D i. A layout must prove that decoding
an encoded value at the same index recovers that value. The index is
supplied by the caller. The typed load also takes the width of its view.
The same bytes may have multiple interpretations.

The checked `Input` GADT covers all eight current language types.
`fromValue_exact` checks the translation from existing runtime values,
including type mismatches. Pointer identities outside 64 bits are
rejected. Numbers use little-endian bytes. The draw result uses a
one-byte constructor tag and a four-byte payload only for success.
`typed_write` proves finite-context replacement and typed readback
for every supplied layout on successful stores. A raw write can
invalidate an earlier typed view.

[MemoryNodes](../language/Language/MemoryNodes.lean) gives the following
abstract view for the current program.

| Offset | Width | Meaning |
| --- | --- | --- |
| 0 | 4 | Signed 32-bit value |
| 4 | 4 | Uninitialized padding |
| 8 | 8 | Unsigned encoding of a logical pointer identity |

`initializeNode` proves the two writes and typed reads after allocation.
`chainBytes` relates a chain of values from the empty heap to byte
allocations with unique keys, subject to the pointer width. Every node has a
matching byte allocation and every live allocation has a matching node.
The node facts and byte facts are alternative descriptions of the same
memory. They must never be granted as two independent permissions.

## Scope

The [source proof](stream-copy.md#proof-boundary) connects the buffer
query to the copy loop for admitted finite sessions. The session
supplies the bytes. The interpreter sees the calls and counts.
The Linux runtime uses an opaque buffer token. Agreement between its
native representation and this byte model remains open.
An asynchronous API would need to hold permissions through completion
or confirmed cancellation. Those rules, coverage of all external
behaviors, concurrent permissions, physical pointer representations,
alignment and compiler/runtime refinement remain open. User-defined
GADT declarations and automatic layout generation also remain open.

Run `make check` at the repository root. The focused regressions are in
[libraries](../libraries/Tests/Memory.lean) and
[language](../language/Tests/Memory.lean). Both components print and
bound the dependencies of their principal theorems.
