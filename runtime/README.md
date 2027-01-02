# Runtime

The runtime links a compiled application to Linux services. Use it
after [compilation](../compiler/README.md) or a [checked build](../verifier/README.md).
It consumes a native object with a C calling convention. It has no
parser for Gnosis source, proof certificates or LLVM text.

## Choose the interface

| Header | Entry or service | Input and result |
| --- | --- | --- |
| [streams.h](streams.h) | `gnosis_main` | Argument count as i32, process status as i32. Read argument bytes using the service calls |
| [heap.h](heap.h) | `gnosis_heap_main` | A signed i64 argument and i64 result. The separate launcher prints the result to stderr, preserving program stdout |
| [gnosis.h](gnosis.h) | Core allocation, RNG and output services | C functions with the types in the header |
| [Runtime.lean](Runtime.lean) | Models and header generators | Lean declarations used to check ABI tables and generate adapter code |

## Run a stream program

From the repository root on x86-64 Linux, build a module, prepare the
entry object, then link the runtime archive after the object.

```sh
make linux-tools
work=$(mktemp -d)
p=examples/initial/initial
export CLANG="$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")"
.lake/build/bin/gnosis-workflow --build "$p.impl" "$p.spec" "$p.bind" "$p.proof" "$work/initial.ll"
sh compiler/linux-entry.sh "$work/initial.ll" "$work/initial.o"
cc "$work/initial.o" build/libgnosis-linux.a -o "$work/initial"
"$work/initial" Alice
```

Expect one byte, `A`, with no newline and exit status zero. With no
argument this program returns 1. The runtime supplies `main` and the
application supplies `gnosis_main`. [Entry preparation](../compiler/linux-entry.sh)
keeps other definitions private to the object. For a reusable build
recipe see [the top-level Makefile](../Makefile).

Use `make linux-runtime` to build only the archive. `make test-streams`
exercises bounds, stale tokens, partial reads and interruptions. The
interceptors under [testing](testing/) are linked only into fault tests.
These tests exercise the host implementation. The formal guarantees
of the emitted file end at the modeled services.

## Heap interface

Run `make views` and then `build/views 0`. The heap launcher takes
one decimal integer. This example overwrites the low bytes with 1 and
2 and prints 513 on stderr. Invalid arguments produce status 2.
See [the launcher](platforms/posix/heap-main.c) and [example source](../examples/views/views.impl).

The separate [heap ABI](heap.h) serves unary i64 functions and uses
[checked heap lowering](../docs/memory.md#checked-heap-lowering).
Run `make test-heap` for the launcher, allocator, initialization,
failure and stream tests. The implementation keeps retired identities
until return and uses temporary vector handles for byte snapshots.
The Lean proof covers the abstract machine. The native checks are
tests of the C implementation.

## Stream interface

[Runtime.StreamABI](Runtime/StreamABI.lean) defines the public entry
and service declarations and generates [streams.h](streams.h).
[ABI.linkage](../verifier/Verifier/StreamABI.lean) checks the literal
header and matches decoded stream calls with the declaration table,
including argument order, widths and void results. The C implementation
includes the same header. Native calling conventions, the linker and
the behavior of the implementations remain separate obligations.
Run `make check` to compare all generated headers with their sources.

The launcher calls `gnosis_main : i32 -> i32` with the raw argument
count, excluding the program name. It never looks up a selector.
[Input selection](../libraries/cli/README.md#file-input-selection)
is an explicit call to `selectInputs first`. The first accepted index
in 1 through count + 1 selects that suffix and returns its size.
The last index selects no operands. Invalid indices and a second
selection return -1 and leave the current view unchanged. The
[SL model](../libraries/Libraries/InputView.lean) and its
[agreement proof](../verifier/Verifier/InputEffects.lean) specify the
reply and successor view for every signed index on bounded arguments.

The runtime preserves the program name for diagnostics and numbers
selected operands from one. In this mode opening `-` duplicates stdin
above descriptor 2. Closing the duplicate leaves stdin open. Before
selection, `openInputArg` treats the argument as a literal path.
Descriptor operations and startup remain trusted.
Rebuild older selector programs with an explicit driver and the matching
runtime. Linking an old object against this launcher skips selection.

## Argument adapter

[Runtime.Arguments](Runtime/Arguments.lean) defines a small executable
instruction language with checked signed subtraction, pointer shifts,
short-circuit rejection, string length and unsigned byte access. Its
two programs print the [C header](platforms/posix/argument_view.h)
included by the launcher. [Adapter.refinement](../verifier/Verifier/RuntimeArguments.lean)
checks literal source agreement in the Lean kernel. It proves that
every finite sequence of selection and byte probes from a supported
initial view produces a response to every request and a path of
quoted SL service steps. The state relation keeps the original
vector, a pointer offset, remaining count and one-shot flag. Invalid
selection sets the error indicator and leaves the view unchanged.
[Adapter.handoff](../verifier/Verifier/CommandArguments.lean) connects
successful parsing, the original reads and the selected suffix.

The model assumes a single thread, a valid original argument array
with a reserved program-name slot, immutable NUL-terminated storage
and the Linux integer widths. The count including the program name
is below 2^31. Each word is NUL-free and its length plus two is below
2^63. The model treats strlen as the length of that word. It does
not verify the C printer, C semantics, preprocessing, the compiler,
process startup, signal handling or system calls. Treat native
conformance as an assumption. The [native test](testing/argument_view.c)
exercises empty input, signed extremes, repeated selection, high bytes
and duplication of stdin without closing the original.

After changing the adapter, compare the rendered header with the one
the launcher includes. Review changes before replacing the header.
`make check` also compares the source when the Lean build is cached.

```sh
lake build GnosisRuntime
work=$(mktemp -d)
lake env lean --run runtime/PrintArguments.lean > "$work/argument_view.h"
diff -u runtime/platforms/posix/argument_view.h "$work/argument_view.h"
```

## Native behavior and assumptions

The single-threaded adapter caches the length of the last immutable
argument. Consecutive byte queries on that word share one length scan.
Alternating between different words can still cause repeated scans.

Each initialized input window records the source device and inode.
Before writing that window, the adapter checks the output descriptor.
For the same regular file it fails with EINVAL before writing. This
covers hard links and redirected stdin. A shell can still truncate the
destination before program startup. The check assumes stable descriptors
during each operation. Failed metadata queries fail the operation.

Successful scalar writes preserve the previous errno, including after
an interrupted attempt. This permits a later diagnostic to report a
failed field even when the caller finishes the row. Another failure
can replace that error. These C behaviors have native tests. The C
implementation and system calls still require refinement proofs.

## Other services

`bufferByte` reads a single unsigned byte within the latest successful
read. It returns -1 on a stale token or invalid index. `argByte` returns
-1 past the end of an argument. `streamPutByte` and `streamPutInt`
return 0 on success and -1 on error. Both retry EINTR and advance past
accepted bytes on short writes. Integer output uses signed decimal.
These services support [buffered scans](../docs/byte-scans.md).

The [service ABI](gnosis.h) supports heap allocation, RNG and stdout.
The [native adapter](platforms/posix/services.c) uses malloc, free,
`/dev/urandom` and writes to descriptor 1. Its conformance and that of
the stream adapter remain assumptions.

For proposed APIs and the evidence needed to trust a provider, see the
[logical API design](../docs/logical-apis.md).

## Buffer adapter

[Runtime.Window](Runtime/Window.lean) defines the short-circuit guards
for reading, loading one byte and writing a slice. It renders
[window.h](platforms/posix/window.h), included by the Linux runtime.
The [agreement proof](../verifier/Verifier/RuntimeWindow.lean) checks
the literal header, signed guard outcomes, payload replacement, failure
and the accepted output prefix. A failed read clears the view, including
when the remaining memory still holds earlier data. The proof of the
range check covers signed offsets and counts, including rejection
before unsigned subtraction.

[WindowReplay](../verifier/Verifier/WindowReplay.lean) provides an
executable simulator. A command supplies an allocation decision, input
bytes or an external transfer result. The registry issues fresh tokens,
rejects stale accesses and computes the contents of each output. It
uses a signed 64-bit count ceiling. From an empty registry, every
successful command sequence yields the same calls and history in SL.
Conversely, every SL buffer path has a simulator replay. Run
`make check` for the [registry regressions](../verifier/Tests/Window.lean),
the header comparison and native tests.

[Runtime.Registry](Runtime/Registry.lean) models the list of live
tokens. [Linked.agreement](../verifier/Verifier/ChainRegistry.lean)
proves agreement with the token table on rejection, calls and final
state. Release can unlink an interior node. Issued tokens are never
reused. [registry.h](platforms/posix/registry.h) checks the 64-bit
Linux layout at compile time. The allocation guard covers the 56-byte
header, the requested payload and the signed token limit.

[PhysicalWitness](../verifier/Verifier/PhysicalWitness.lean) constructs
an address layout for every accepted finite schedule. For an arbitrary
legal sequence with disjoint allocation grants, the same proof works
with the supplied layout. [PointerLinks](../verifier/Verifier/PointerLinks.lean)
models id and next fields at those addresses, plus the separate head
variable. On a successful free, searching by token updates one incoming
link and removes the header. All other readable ranges survive. The
generated header checks that next starts at offset 0, id at offset 8
and the struct alignment is 8. [RegistryBytes](../verifier/Verifier/RegistryBytes.lean)
tracks the little-endian link and id bytes across the memory calls of
each accepted schedule. The same instruction list generates
`gnosis_buffer_free` in the header and drives the
[unlink interpreter](../verifier/Verifier/Unlink.lean). It follows
the incoming link, checks for null before reading the id, updates
the link and retires the header. A missing token aborts on a valid
chain with sufficient search fuel. [RegistryLifetime](../verifier/Verifier/RegistryLifetime.lean)
proves that an image created from the empty registry only has headers
at live addresses. Each accepted schedule finishes with the exact
initial header image. Payloads have a separate model.
C rendering, pointer lifetimes, compilation and the native allocator
still need conformance proofs.

[Runtime.Transfer](Runtime/Transfer.lean) generates the retry loops
in [transfer.h](platforms/posix/transfer.h). They retry only negative
results with EINTR. [TransferLoop](../verifier/Verifier/TransferLoop.lean)
checks finite attempt histories for buffered reads and writes. Each
interruption has result -1 and carries no bytes. The next attempt must
retain the operation, descriptor, token, offset and size. An unfinished
retry cannot count as a completed history. Removing interruptions from
a successful replay preserves all calls and the final list. Inserting
any finite number before each transfer also preserves rejection.
The [native test](testing/interrupts.c) forces repeated interruptions,
success with stale errno and terminal errors.

The model covers the buffer projection. It assumes interrupted calls
transfer no bytes. The direct output helpers use the same write loop
in C. Their logical interface observes the final reply. Execution of C,
physical allocation, pointer validity, native list traversal, libc
and operating system conformance remain trusted. The proofs give no
bound on blocking or interruptions.
