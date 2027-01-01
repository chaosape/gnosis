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

## Checking source memory functions

Run the following from the root.

    make tools
    p=examples/views/views
    .lake/build/bin/gnosis-workflow --memory "$p.impl" "$p.spec" "$p.bind" "$p.proof"

The [implementation](../examples/views/views.impl) takes a signed i64.
It reads the upper four bytes through an alias, writes them into the
upper half of a zeroed allocation, frees the first allocation and
resizes the second. It overwrites the low two bytes with [1, 2], reads
an i64, frees the resized allocation and returns the result. The low
four bytes represent 513. The [specification](../examples/views/views.spec)
requires exact results and cleanup at two inputs. The
[binding](../examples/views/views.bind) selects the implementation by
qualified name and signature. The [proof](../examples/views/views.proof)
requires both cases.

Use `import Gnosis.Memory` to enable memory calls and local annotations
such as `val p : ptr = malloc 8` and `val b : bytes = readBytes p 2`.
The latter read requires two initialized bytes. A `val _` binding
executes its operation without introducing a local name.

[MemorySource](../language/Language/MemorySource.lean) uses the common
ML parser and type checker. It accepts one straight-line function of
type `i64 -> i64` and checks that rebuilding the projected operations
recovers the exact ML statement tree. The workflow starts on an empty heap.
Bindings may refer to previous values. Sizes and offsets are literals.
Use `offset p n` to make another address into the same allocation.
Creating that address grants no permission. Access checks happen on
the actual read or write. A store through one view changes subsequent
loads through every alias. No allocation identity can be forged from
an integer. Operations include malloc, calloc, realloc, free, readBytes,
writeBytes, load32, store32, load64 and store64. The signed views use
the common little-endian layout. Unaligned views are modeled bytewise.

`Source.agreement` compares the fragment interpreter on ML statements
with evaluation of the projected operations. For any starting heap and
local environment they agree on rejection, result, heap and ordered
events. Both use the same operation semantics. The general stream
interpreter and LLVM compiler explicitly reject these memory calls.

A successful evaluation produces an SL allocator trace. For every
accepted `runs X returns Y clean` atom, the actual parsed function at
X returns Y, the same trace is a finite-context path for every exchange
of the endpoint contexts, and every allocation lookup at return is
empty. The frontier and retired identifiers may remain. The
[workflow theorem](../verifier/Verifier/MemoryWorkflow.lean)
`Verified.program` ties the R conclusions to the parsed and typed ML
body, the selected binding and at least one realized case. A proof
of a disjunction need only establish one alternative.

The spec limit bounds each allocation. The checker also limits the
number of bindings and the sum of explicit allocation and read sizes.
Invalid requests and ill-typed operands cannot establish a successful
execution. There is no proof here for unlisted inputs, native allocation
failures or LLVM execution. This function fragment uses its own entry
point, separate from the stream program compiler.

## Mixing memory and streams

    make tools
    p=examples/emit/emit
    .lake/build/bin/gnosis-workflow --memory "$p.impl" "$p.spec" "$p.bind" "$p.proof"

[Emit](../examples/emit/emit.impl) stores a count in a cell, reads it
through an alias and writes the count to stdout. Each accepted write
decrements the cell. The loop stops on refusal or at zero. The function
loads the remaining count through the alias and frees the cell.
The [specification](../examples/emit/emit.spec) uses explicit service
schedules. For example,

    def refused = runs 2 [streamPutInt 1 2 = 0, streamPutInt 1 1 = ~1] returns 1 clean

The [proof](../examples/emit/emit.proof) establishes this case, two
accepted writes, and no output at zero. Put brackets on every case in
a scheduled specification. Use `[]` for a case with no service calls.
Omitting brackets on every case selects the straight-line checker above.

[Mixed.Verified.program](../verifier/Verifier/Effects.lean) connects
the R conclusions to the named, typed ML function. For each established
case, execution from an empty heap consumes exactly the listed calls
with the given replies, returns the declared i64 and leaves no live
heap allocation, buffer or acquired input. One ordered path interleaves
allocator and service transitions. Each step preserves the other state.
The heap projection is also an SL allocator path for every permutation
of the endpoint contexts. The service schedule has zero arguments.
The two stores have distinct identities. Stream buffers do not alias
explicit heap allocations. `Mixed.Verified.resources` also discharges
the same R conclusions with the [registry restoration guarantee](reasoning-programs.md#what-release-replay-proves-about-cleanup)
on each schedule. An integration test holds both kinds of allocation
at once. Omitting either release fails even after adjusting the
schedule to match the changed implementation.

[Effects.Returns](../language/Language/Effects.lean) gives the source
execution judgment for scoped locals, updates, branches and loops.
For a fixed starting state a completed run has unique events, result
and heap, and the checker reproduces them with sufficient statement
fuel. The workflow uses 10000 steps and scalar expression depth 1024.
The specification limits individual allocations. A separate 1048576
byte budget charges allocations and memory transfers. Exhausting a
budget fails checking and gives no evidence of divergence.

The binding selects an `i64 -> i64` function by qualified name.
It can call earlier ML helpers of type `i32 -> i32` or
`i64 -> i64 -> i32`. Arguments evaluate left to right. Each callee
gets a fresh frame. Return restores the caller's locals and continues
with the i32 result. The heap, memory budget and stream suffix pass
through every call. The [regression](../tests/integration/release.sh)
runs the same proof with a helper allocating its own cell and calling
a second helper. Removing the inner free fails cleanup. Function
lookup, statement type checking and resolution are part of the program
theorem. General recursion, pointer arguments, unlisted cases and
LLVM execution of heap operations are outside this result.

## Checked heap lowering

    make views emit
    build/views 4294967299
    build/emit 2
    make test-heap

The launcher takes one signed decimal i64. It prints the function
result on stderr. For the first input that is 4294967809. With both
writes accepted, the second invocation writes 21 to stdout without a
newline and returns 0. The launcher exits 0 after a normal return,
2 for invalid input and 125 for a detected heap failure. The result
line is a launcher diagnostic outside the modeled stream history.
The launcher accepts inputs beyond the proof cases.

For a four-file program, generate a module or check an existing one.

    p=examples/emit/emit
    set -- "$p.impl" "$p.spec" "$p.bind" "$p.proof"
    wf=.lake/build/bin/gnosis-workflow
    "$wf" --memory "$@" --emit build/emit.ll
    "$wf" --memory "$@" --check build/emit.ll

Both commands apply the source acceptance policy above. The emitter
also asks Clang to compile a temporary file before publication.
The read-only check requires exact text equality and needs no Clang.
The usual stream entry still rejects allocator operations.

### What the proof establishes

[Artifact.guarantee](../verifier/Verifier/HeapBuild.lean) connects
the parsed and typed ML, bound entry, specification, submitted proof,
generated text and decoded module. The checker discharges each selected
fact against both machines and checks the R proof under this stronger
interpretation, including claims with implications. A positive claim
ensures at least one actual case. An unused definition need not hold.

For each proved execution fact, both machines start with an empty heap
and the same listed stream replies. The independent [file interpreter](../compiler/Compiler/IRExecution.lean)
asks for each service by name and argument words. The [heap machine](../compiler/Compiler/HeapMachine.lean)
computes allocator replies and consumes the matching stream schedule.
It never reads the source trace to choose a reply. The checker compares
the full interleaving of allocator requests and replies with stream
calls, the returned i64 and the final heap including retired slots.
Address arithmetic and temporary byte vectors are local ABI operations.
The run closes the heap, releases its vectors and exhausts the schedule.

- [Holds.agreement](../verifier/Verifier/HeapBuild.lean) compares
  arbitrary completed runs at a proved case. [Runs.unique and
  Executes.stable](../compiler/Compiler/HeapReplay.lean) give one
  transcript across completing fuel choices and preserve its result
  with more fuel. The checker uses 10000 units each for IR execution
  and ABI replay. A failed check supplies no termination result.
- [Prefix.resources](../compiler/Compiler/HeapSafety.lean) works for
  every accepted prefix from the initial ABI state, even without a
  source proof. Its heap events have an SL path for every permutation
  of the endpoint contexts. Reaching the closed phase implies cleanup.
  [Executes.prefixes](../compiler/Compiler/HeapSafety.lean) places
  every accepted prefix at any fuel within the completed transcript.
  This does not require that arbitrary IR will close or even make a
  valid next request.

### Native interface and limits

[HeapABI](../runtime/Runtime/HeapABI.lean) generates [heap.h](../runtime/heap.h).
The exported entry is gnosis_heap_main. The stream services that
depend on process arguments are excluded. The [reader](../compiler/Compiler/HeapIR.lean)
checks the declaration table, call signatures, control flow and local
operands. The [Linux build](../compiler/linux-entry.sh) localizes helpers.
Heap tokens pack a positive 31-bit allocation identity above a 32-bit
offset. [roundTrip](../compiler/Compiler/HeapMachine.lean) proves that
successful packing recovers both fields. Each invocation has its own
table. Reallocation retires the original identity. The byte-vector
table is separate. Reads snapshot bytes and writes require a complete
vector. Typed accesses allow unaligned little-endian views.

Allocation sizes use unsigned 64-bit bit patterns. For calloc either
zero factor yields a zero-sized allocation, even if the other factor
has its high bit set. The runtime checks the product against the
limit before multiplication to avoid wraparound.

The lowering accepts per-block limits up to 1048576 bytes and charges
a separate 1048576-byte total for new block sizes, reads and writes.
This budget does not account for metadata, execution time or the
entire host memory footprint. The model assumes successful host
allocation for admitted requests. The [C implementation](../runtime/platforms/posix/heap.c)
checks bounds, byte initialization, lifetime and release at runtime.
[Native tests](../tests/integration/heap.sh) exercise these checks and
inject a refused write. Conformance of the C code, Clang, LLVM, linker,
launcher, stream services and operating system remains unproved.
The proof concerns the Gnosis interpretation of the emitted subset.
It gives no general translation theorem for arbitrary source inputs.

### Comparing native calls

`make test-heap` also compares the Linux ABI boundary to the file
machine on all five selected cases. The [test adapter](../tests/integration/HeapTrace.lean)
generates C observers from the service signatures. The test relinks
the compiled application object with these observers and compares
each service name, signed argument, reply and the final return value
against the decoded run. This includes the temporary vector operations
that disappear from the abstract history. The refusal test fails
the second stdout write inside the real stream implementation.

For the uninstrumented executables, [check-link.sh](../compiler/check-link.sh)
recompiles the emitted module, checks the sole application export,
checks the runtime archive members and relinks against the local
launcher and heap objects. The test compares the reproduced bytes.
The observers, system toolchain and local runtime objects remain
trusted for these comparisons. Matching these runs leaves all other
inputs, schedules and deployed environments unchecked.
