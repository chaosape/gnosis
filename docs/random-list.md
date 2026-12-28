# First program to run and verify

## Start with nothing owned

**Required behavior.** At process startup the program heap is empty.
There is no RNG handle, open session, list, seed in program memory or
preallocated cell. Initialization opens the RNG interface. It allocates
and initializes each list cell in the heap as construction proceeds.
The worker starts only after the entire list has been built. After
computing the sum, release the list and write the signed decimal sum
followed by exactly one line feed to standard output.

This is the target for [the implementation plan](deepseek-plan.md).
A [handwritten LLVM example](../examples/random-sum/random-sum.ll)
runs on x86-64 Linux. Its behavior is covered by tests. Its logic
specification, correctness proof, source compiler and runtime
refinement are still open.

## Build and run

From the repository root, use GNU Make, a C11 compiler and Clang with
opaque pointer support. Make falls back to the pinned Lean toolchain's
Clang when there is no `clang` on PATH. Override with `CLANG=/path/to/clang`.

```sh
make random-sum
./build/random-sum 3
make test-random-sum
./build/random-sum-test 3
```

The first executable reads from `/dev/urandom`. The second uses the
scripted sequence 7, 2, 5 and prints `14` followed by LF. Both link
the same LLVM object. The [C entry point](../examples/random-sum/main.c)
accepts one unsigned decimal count. Exit status is 0 on success, 1 on
a runtime failure and 2 on invalid arguments. The exit status never
encodes the sum.

Clang emits the machine code for list construction, sum, cleanup,
decimal formatting and the output loop. The C compiler links that
object with the [POSIX services](../runtime/platforms/posix/services.c)
or the [test services](../runtime/testing/scripted.c). See the
[ABI](../runtime/gnosis.h) and [integration tests](../tests/integration/random-sum.sh).
The process entry point, services, C and LLVM tools, OS and hardware
are outside the checked proof boundary.

## Initial state and bounds

The initial control instruction, input length and declarations of the
available operations are distinct from resources owned by the program.
The environment may reject an open or allocation request. An interface
definition does not supply an open handle. If a machine model carries a
heap map from the start, its initial value is the empty map.

- Model sums as mathematical integers. The executable accepts n from
  0 through 4294967295. Each draw is a signed 32-bit integer. Every
  partial sum has magnitude at most (2^32 - 1) times 2^31, below 2^63.
  Prove that sign extension and 64-bit addition preserve the model.
- Model a finite, acyclic, singly linked list. Null represents the empty
  list and requires no allocation. One node occupies one allocation.
  A pointer alone confers no read, write or release permission.
- Prepend each initialized node. Draws in order [7, 2, 5] yield [5, 2, 7].
  Use the order in the postcondition even though addition commutes.
- Close the RNG after construction and before entering the worker.
  For n = 0 still open and close it, perform no draws or allocations,
  then call sum on null.
- Return the integer from the worker. Free all nodes before output,
  so even a blocked or failed write holds no list or RNG resources.
- Standard output is an inherited endpoint (descriptor 1 on this
  platform). Model a temporary stream permission granted by the
  environment for output. It neither allocates a list node nor opens
  an RNG. Return the permission after use. Do not close stdout.
- Use synchronous calls. Release on a valid owned allocation succeeds.
  A close error stops the program after list cleanup. Do not retry
  close blindly. The OS adapter must justify the handle's final state
  before claiming unconditional leak freedom for a close error.

## Proposed control flow

This is pseudocode for the first example. Keep setup, the worker and
cleanup in the program being verified. The test harness supplies
environment replies only. It must never build the list on the host and
pass it to the worker as though initialization had been proved.

```text
launch(n):
    p <- null
    r <- openRng()                         on failure return OpenError
    repeat n times:
        a <- alloc(Node)                   on failure clean(p, r, AllocError)
        x <- draw(r)                       on failure freeRaw(a), clean(p, r, DrawError)
        storeValue(a, x)
        storeNext(a, p)
        p <- a
    closeRng(r)                            on failure freeList(p), return CloseError
    m <- sum(p)
    freeList(p)
    pending <- decimal(m) followed by LF
    while pending is not empty:
        k <- write(stdout, pending)        on failure return WriteError
        if k <= 0 or k > length(pending): return WriteError
        pending <- drop(k, pending)
    return Ok

sum(p):
    acc <- 0
    q <- p
    while q != null:
        acc <- acc + loadValue(q)
        q <- loadNext(q)
    return acc

freeList(p):
    while p != null:
        next <- loadNext(p)
        free(p)
        p <- next

clean(p, r, error):
    freeList(p)
    closeRng(r)                            record any close failure
    return error from launch
```

The stores are total on an owned, correctly sized and aligned node in
this first model. If initialization can fail, add a branch to release
the partially initialized node without following its uninitialized
link. Reading the next pointer after free is an error.

## Model each step

Define the API and program transitions inside SL. The executable
interpreter must be justified against those definitions. A label below
describes a transition with preconditions and an outcome. It is never
an axiom of the form `P -o Q`.

| Phase | Required before | Update on success |
| --- | --- | --- |
| Start | Empty heap, no handles | Control at open with null head |
| Open | Interface available for a request | Introduce one fresh handle r and one linear RNG resource |
| Allocate | Open session, completed prefix | Reserve a fresh allocation a with value and link unset. Retain the earlier nodes |
| Draw | Open handle, owned raw node | Choose an allowed integer x, advance the session once and record the returned value |
| Write value | Raw node a | Set its payload to x. Its next field remains unreadable |
| Write link | Payload initialized | Store the previous head, which is null or a live node of the completed prefix |
| Publish | Both fields initialized | Transfer the new node and old prefix into the longer list. Only now change the head |
| Ready | n successful publications, no outstanding raw nodes | Close the session, transfer exactly the list resources to sum |
| Read | Permission for the current node | Obtain its value and link while preserving the node and all other resources |
| Release | Ownership and no conflicting borrowers | Remove exactly that allocation from the live heap, retiring its identity |
| Format | List released, RNG closed, sum m | Encode m as canonical signed decimal ASCII followed by byte 10 |
| Write | Permission for stdout and a nonempty pending suffix | Record only the accepted prefix and advance by its length |
| Exit | No owned cells or RNG handles and no pending bytes | Return success and retain the observable trace |

Use a single ordered history of names. Identity a denotes an allocation,
not a reusable numeric address or a typed view. Distinct live allocations
must be compatible and disjoint. Reusing an address after release must
introduce a fresh identity. A stale alias never regains authority.

Keep control, heap contents, live handles and the event trace explicit.
Relate each logical footprint to the actual heap. The linear facts are
a description of the owned cells, never a second set of independent
copies of the contents. The closed-program relation must account for
every live cell and handle in both directions. In a subroutine allow
a disjoint frame for the caller.

### Concrete trace to test first

For an input length of 3, let the successful draws be 7, 2 and 5.
The letters denote fresh identities. Each row retains all earlier
live cells. Every allocation also has a raw state before either store.

| After | Open RNG | Head | Program heap |
| --- | --- | --- | --- |
| Start | none | null | empty |
| Open | r | null | empty |
| Allocate a | r | null | a = (unset, unset) |
| Draw 7 and store value | r | null | a = (7, unset) |
| Store link and publish a | r | a | a = (7, null) |
| Publish b | r | b | a = (7, null), b = (2, a) |
| Publish c | r | c | a = (7, null), b = (2, a), c = (5, b) |
| Worker entry | none | c | a = (7, null), b = (2, a), c = (5, b) |
| Worker returns 14 | none | c | unchanged |
| Release c, b, a | none | null | empty |
| Accept bytes [49, 52, 10] on stdout | none | null | empty |

A short write accepting just [49] leaves [52, 10] to send. Retrying
the whole line would duplicate the first digit. On a subsequent error
the run fails with [49] already observable. Output acceptance makes no
promise about eventual delivery to a terminal, file or remote reader.

For failure on the second draw, b still has two unset fields. Release b
directly, release a through the published head, close r, return DrawError
and do not enter sum. This is different from failure on the second
allocation, where b never existed.

## What the proofs must establish

### Ownership in the linear context

Use one list definition that relates a pointer to a mathematical list.
For a null pointer it owns the empty footprint. For a nonempty list it
owns one fully initialized node and the tail under tensor. State the
nonnull, field layout, disjointness and representation conditions. Prove
fold, unfold and exact footprint lemmas. Folding changes the description
of existing cells. It does not allocate anything.

These are proposed contract shapes. `D` is the reusable zone. Braces
denote a derivability claim in R. `wp` requires a justified program
logic. Its postcondition sees the observed events of this call. The
entry contract covers errors as well as success.

```text
{ [] ; D |-
    wp(launch(n), fun result events => LaunchOutcome(n, result, events)) }

{ [OwnList(p, xs)] ; D |-
    wp(sum(p), fun m events =>
        OwnList(p, xs) ** Sum(xs, m) ** NoExternalIO(events)) }
```

`LaunchOutcome` on success requires exactly n successful draws, a
closed RNG, an empty final heap and exit status 0. Concatenating the
bytes accepted from this program on stdout must give exactly the
decimal sum of those draws followed by LF. Require no writes to other
streams. Failures before output must emit nothing. A write error may
leave an accepted prefix. Preserve both the failure and cleanup events.
`Sum` and `NoExternalIO` are pure relations with empty footprints.
The worker's `OwnList` assumption comes from proving
construction, and the returned occurrence is consumed by cleanup.

A frame rule must recover a compatible linear frame G unchanged when
the worker claim is applied in a larger context. If the library exposes
read permissions instead,
prove how the owner lends one and recovers full ownership before free.
Do not duplicate ownership or assume read permission suffices to free.

For launch, the initial linear resource context is empty. The operational
semantics provides the control state. If control itself is encoded as a
linear fact, the initial configuration contains only that control fact.
Neither D nor the precondition may contain a ready RNG or a list. The
availability of an allocation operation is distinct from ownership of
heap cells.

### Proof order

1. Prove that allocation adds exactly one fresh, uninitialized object
   and that stores update only that object. Prove that open introduces
   the handle and that a draw requires it.
2. After k publications, prove a single open handle, exactly k live
   initialized cells, an acyclic list of length k, and list contents
   equal to the reverse of the k accepted draws. Between allocation
   and publication, account separately for the one additional raw or
   partially initialized cell. No other live cells are allowed.
3. Prove that the worker cannot be entered early. At entry all n cells
   are readable, the RNG is closed and there are no raw cells.
4. Prove sum with a traversal invariant. Split xs into a visited prefix
   and the remaining suffix. The accumulator sums the prefix. The
   cursor points to the suffix. A segment and the suffix together
   account for the entire original list without duplicating it. Each
   iteration shortens the suffix, and the heap is unchanged on return.
5. Prove the cleanup loop releases one owned node per iteration and
   preserves the remaining list. Cover every failure point separately.
   Prove that successful cleanup leaves no resources unaccounted for.
6. Prove decimal formatting for zero and both signs. The stack buffer
   has space for 19 digits, a possible minus and LF. Prove each write
   preserves the invariant that accepted bytes followed by pending
   bytes equal the intended line. Progress strictly shortens the suffix.
7. Compose the lemmas in R with the same intermediate state, identities
   and trace. Cover all draws and all permitted write partitions.
   Prove the error, trace prefix and cleanup policy for each failure.
   Prove the lowering and runtime implementations preserve these events.
8. Separate safety and partial correctness from termination. A rank can
   combine remaining publications, phase within the current operation,
   unread cells, cells left to free and pending bytes. An environment that can block
   forever requires explicit progress assumptions. Nondeterministic
   choices alone do not establish any probability distribution.

The logical list depends on the run. Never existentially choose one
favorable trace for the theorem. A leaking live object that has been
lost from the linear context must falsify the state relation.

## Required tests

- Run the trace above, n = 0, a singleton, duplicate integers, negative
  integers and different draw sequences for the same n.
- Compare stdout byte for byte, including the final LF. Test sums
  beyond both signed 32-bit limits, short writes, zero progress, closed
  stdout, close failure and output failure after one accepted byte.
  Reject a stale proof for an omitted LF or duplicated prefix.
- Force open failure, allocation failure before the first and last
  cell, and draw failure immediately after each allocation. Verify
  exact events, live sets and whether the worker was entered.
- Reject a draw before open or after close, a read before both stores,
  early publication, a cycle, a dangling link, duplicate ownership,
  a double free, a stale alias after address reuse and an unclosed RNG.
- Mutate the worker to skip the last element. Mutate cleanup to omit
  one release. A proof about the original implementation must fail for
  either changed program. A witness for one successful trace cannot
  discharge the all-executions theorem.
