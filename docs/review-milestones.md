# Review milestones A through E

## What a checked build establishes

For a checked execution claim, take an argument vector matching the
claim and the modeled replies it specifies. The emitted file, run in
the Gnosis interpreter for its LLVM subset, requests the prescribed
operations in order and returns the specified status with enough
evaluation fuel. Any completed file run that answers identical requests
identically after the same history has those same calls and status.
The claim can be an R formula. For example, proving that one of two
outcomes holds does not prove both.

This guarantee concerns the stated cases. A client can specify only
a refusal, omit an important input, or model a peer that never fails.
Read the printed conclusions and the definitions they reference.
Separate loop, path, operand and CLI claims extend coverage according
to the quantifiers and policies in their specifications. The proof
ends at the file interpreter. Native execution remains conditional on
the toolchain, launcher, runtime, OS and environment.

The [system review](system-review.md) traces these quantifiers through
the scan driver, copy session and release comparison. It reproduces a
case where a reduced contract permits the wrong exit status and shows
why the scan and finite service models need an explicit bridge.
The next [V08 and C06 work](roadmap.md#next-priority-for-v08-and-c06)
addresses these gaps before further standalone replay work.

## A. Build and review

- The [shared name check](../language/Language/NativeNames.lean)
  reserves launcher, intrinsic and service names during source checking
  and emission. The Linux application supplies gnosis_main. The runtime
  supplies main. [Object preparation](../compiler/linux-entry.sh) makes
  helpers local and checks the sole defined global symbol before replacing
  the object. This assumes a single closed application object.
- Both compiler frontends check for output paths that coincide with
  source inputs, including resolved symbolic links. A temporary file
  must pass Clang before publication.
- The [certificate reader](../logic/Logic/Certificate/Ascii.lean)
  checks decoded propositional and first-order JSON against its canonical
  structure. Extra fields in claims and proof nodes fail. Whitespace and
  object key order have no significance.
- The workflow reports actual R conclusions by name and formula. It
  displays a progress assumption only for a selected loop fact. An
  interface snapshot lists the supplied sections. A section title alone
  makes no claim about the cases proved.
- Ordinary cat and wc builds and proof targets compare the exact
  specification, binding, resolved imports and generated help to versioned
  files in the utilities repository. Use `gnosis-workflow --pages IMPL
  --cli Cli.impl` to inspect a leaf command without running it.
  Tests also compare actual help output. Treat a baseline change as a
  human review decision. A file comparison cannot establish approval.
- Run `make check-all` with the utilities alongside the toolkit, or set
  `UTILITIES=/path/to/gnosis-linux-utilities`. It runs the toolkit tests
  and axiom audits, the cross-repository block checks, and the utilities'
  proof and native suites.

## B. Legal executions and file behavior

### Finite schedules

An established `runs` fact uses a nonempty collection of inhabited
argument patterns. For each matching vector the initial argument probes
are checked against its immutable bytes. The remaining calls must satisfy
[Schedule.Legal](../verifier/Verifier/ServiceSchedule.lean).
The finite replay check also requires fewer than 2^32 - 1 memory
commands so the placement witness below fits in 64 bits.

- The argument view can be selected once. Opens must use an in-range
  index. A successful open yields a new live descriptor above 2. Reads
  need stdin or a live input. Close consumes a live input even on error.
  Buffered and scalar output use stdout or stderr. Reports require a
  valid index, with zero reserved for a general diagnostic.
- The same calls must replay on the linked buffer model, starting empty.
  The checker constructs possible input bytes from observed loads and
  checks all loads and write ranges against that execution. The model
  chooses file contents and replies. It makes no claim that a given
  path exists on disk. The executable replay limits each materialized
  allocation and read payload to 1048576 bytes.
- Scalar requests have a possible acceptance history. At return no
  acquired input or allocated buffer remains. The proof connects the
  buffer transitions to the SL memory model.
- [Legal.linear](../verifier/Verifier/ServiceContext.lean) constructs
  one labeled path for the ordered calls. Its resource keys distinguish
  the argument view, token supply, history, inputs and buffers.
  `frame` and `framePath` preserve disjoint resources. A frame must fit
  every intermediate state, including freshly acquired resources.
  Disjoint endpoints alone would permit a collision during a call.

### Read shares and aliases

[Shares](../libraries/Libraries/Api/Shares.lean) partitions a key into
labeled pieces. For instance, use two Boolean labels for two readers.
A resource is a partial map from a key and a label to a value. All
pieces of the same key must agree. The partial commutative monoid
forbids copying a piece. Any nonempty piece permits observation and
prevents an independent resource from owning the full key. Recombining
the two parts of a partition gives the original resource. The
`whole_iff` theorem preserves and reflects the old exclusive join
for any inhabited label type.

[SharedContext](../verifier/Verifier/SharedContext.lean) lifts every
legal schedule to this model with the same calls, history and cleanup.
For a successful linked buffer load, `borrowedLoad` constructs two
readers of the same allocation. Both see exactly the byte returned by
that operation. Neither receives an extra history or a fresh buffer
identity. A framed step owning the full key cannot simultaneously
leave a reader of that key in its frame.

This result supports splitting, observing and recombining around a
modeled operation. The lifted service steps still use full resources.
Program rules for concurrent readers, nested calls with outstanding
loans, interference and atomic ownership transfer remain open.

### Loops and progress

For `conserves` a successful modeled copy requires EOF on the declared
source at the end of the loop, along with equality of received and
accepted bytes. On error the accepted bytes form a prefix. Equality
alone could accept an implementation that stops after its first block.
[ProtocolFlow](../verifier/Verifier/ProtocolFlow.lean) checks terminal
edges against the actual status calculation.

The optional [progress proof](protocol-loops.md#conditional-progress)
excludes infinite paths when the named events occur only finitely
often. A maximal finite path reaches the declared exit. These claims
are about the permitted transition graph. It does not force a service to reply. Outside this proof, finite
path induction alone gives no termination guarantee.

### Transfer to the emitted file

[ServiceInclusion](../verifier/Verifier/ServiceInclusion.lean) proves
`File.transfer` once for checked programs with an i32 entry. Each source
history established for every sufficiently large budget has three
properties in the interpreter reading the emitted text.

1. Every budget allows the expected behavior up to timeout or completion.
   A fault is excluded along that history.
2. A sufficient budget exists and every larger budget finishes.
3. A completed run with compatible answers agrees exactly. Compatibility
   compares replies after a common history when the next requests match.
   It does not assume equality of requests, lengths or status.

`File.checkedClaims` and both `Emitted.executionClaims` results keep
the original execution formulas. `Scan.Emitted.filePaths`, `fileFold`
and `fileExits` carry the quantified path, operand and exit claims to
the same file. `CliCopy.Emitted.session` transports the full selected
session including argument probes and the view change. Its `fileExits`
covers the declared early exit formulas. These are general translations
of evidence supplied by Gnosis programs. No application rule was added
to the kernel. The stronger reverse inclusion for arbitrary modeled
service choices has [separate eligibility conditions](byte-windows.md#starting-from-the-file).

### Native evidence and exclusions

[Runtime notes](../runtime/README.md) describe regular-file identity,
argument access and error reporting. Native tests exercise redirected
stdin, hard links, interrupted operations, short transfers and exact
diagnostics. The self-copy check guards a write from the current buffer
back to its source. Shell truncation before startup and other writers
are outside its scope. wc counts use signed i64 output and modular
totals. A total beyond the signed range may print negative.

Open obligations include refinement of the C operations and physical
storage, agreement of the file interpreter with LLVM, and coverage of
external interactions beyond the declared policies. No delivery,
fairness or unconditional liveness result follows from these checks.

## Review index

The numbers below refer to the 30-issue review. These lettered groups
are separate from the older roadmap task IDs such as C05.

| Group | Review items | Acceptance boundary |
| --- | --- | --- |
| A | 1, 3, 5, 6, 23, 25, 28, 30 | Implemented for the closed Linux builds, reviewed snapshots and input formats above. Human approval remains external. |
| B | 2, 4, 7, 16, 17, 18, 20, 29 | Implemented for declared schedules, compatible frames, success criteria and conditional file behavior. General interference and arbitrary environment behavior remain open. |
| C | 11-15, 21, 22, 24 | In progress. Proof sessions, file certificates for executions, memory, loops and scans on selected argument vectors, and finite device theories work. Several program rules still inspect implementation structure. |
| D | 8-10, 19 | In progress. Integer and allocation models have checked results. Native binaries have reproducibility tests. The native refinement theorem remains open. |
| E | 26, 27 | In progress. The common ML front end supports scalar patterns and typed memory calls. Heap cases reach decoded IR. General ML and native refinement remain open. |

## C. Application reasoning and replay

Use the [proof session guide](proof-sessions.md) for examples and
commands. The important distinction is what each checker can confirm.

- `gnosis-prove` constructs ordinary R and quantified SL evidence
  against a separate claim. `logic-check` can check that evidence
  without the tactics. This includes typed higher-order terms, shared
  generic names, predicate substitution, and mutual induction
  obligations. [Goal rewriting](proof-sessions.md#rewrite-using-equality)
  replays equality under binders. SL preserves every unselected
  occurrence. These sessions do not automatically extend the program
  specification parser or establish new program verification rules.
- `gnosis-replay` checks supported releases including both utilities
  in a separate process. [Receipt.artifact and Receipt.transfers](../verifier/Verifier/Release.lean)
  connect the exact file to the compiler and conditional file theorem.
  This still depends on the workflow libraries and supplied providers.
- [Driver replay](proof-sessions.md#check-a-complete-scan-driver)
  joins the required R conclusions for a leaf command. Each argument
  vector within the bounds has a modeled source and file interaction
  ending without a live buffer. The branch claims cover all declared
  schedules. Comparing two implementations with the same reviewed
  interface and command preserves the common service rows, including
  diagnostics for the same rejected argument. This uses source proofs.
- [Application exports](proof-sessions.md#export-an-application-proof-section)
  carry all execution or memory goals as R trees with their selected
  premise names. The standalone checker verifies each conditional
  conclusion. Program replay checks the actual premises again, including
  the exact IR. The utility tests replace complete execution sections
  with the exported evidence and recheck both releases.
- [File certificates](proof-sessions.md#standalone-file-certificates)
  discharge the execution or memory premises directly on decoded IR.
  `gnosis-file-check` needs only the spec, file and certificate.
  It checks a transcript per selected input pattern or memory case,
  reconstructs each R goal and proves the claims under the resulting
  interpretation. [Replacement](../verifier/Verifier/FileReplacement.lean)
  uses a common transcript and proof for two files. Optional
  [device checks](proof-sessions.md#check-service-paths-against-device-theories)
  establish a joint path through the supplied API models for each
  selected service schedule. The scope excludes source identity,
  other sections and native conformance.
- [Standalone loop certificates](proof-sessions.md#replay-a-loop-from-ir)
  discharge each edge, entry and exit on the file itself. They retain
  the R induction proof, permitted replies, resource accounting and
  declared progress obligations. Each linked device must occur on a
  complete path. Two files can use different invariants under the same
  spec and premise selection. [Checked.sameService](../verifier/Verifier/LoopService.lean)
  proves both directions of completed interaction inclusion for eligible
  buffer protocols. This includes the modeled registry and finite
  interruptions. The native service implementation remains outside
  the proof.
- [Protocol proofs](protocol-loops.md#what-the-induction-checks) use
  named local bindings in any order. Guard expressions must be proved
  true at every step source and false at the exit, preserving every
  service suffix. The original retry program and the countdown program
  share one specification and binding. Their R proofs compose the
  checked transitions, exit test and enclosing context. Both export
  the R composition to `logic-check`. This is a propositional R
  implication over premises justified by the verifier. Arbitrary
  user-defined R predicates over SL execution contexts remain open.
- [Scan file proofs](byte-scans.md#checking-a-decoded-file) check
  every byte and previous class and compose arbitrary short reads.
  The empty argument case covers refusal, EOF, failure, output replies,
  cleanup and return as specified by the selected premises. At least
  one premise must exercise the reader for both terminal outcomes
  and all declared choices. [TransferFrame](../verifier/Verifier/TransferFrame.lean)
  proves a general frame rule through buffer lifetimes. It checks
  initial compatibility and freshness of new allocation keys.
  A proof of resource accounting still needs the stated service model.
  [Argument replay](byte-scans.md#argument-dependent-paths) extends
  these obligations to representative vectors for each flag set and
  operand domain or a specific vector. Replacement preserves the set
  of modeled service outcomes even when initial probes differ.
- [Frame exchange](../verifier/Verifier/FrameExchange.lean) justifies
  reordering live bindings in block summaries. It preserves the exact
  local values, calls and returned frame order under the chosen swaps.
  The [utility regression](../tests/integration/utility-replay.sh)
  reverses all six wc reader declarations and replays the same proof
  under the original review. Changing a counter seed still fails. A
  scan binding must name exactly one Boolean guard. The scanner still
  checks the six roles, surrounding loops and classifier. It now proves
  the [read dispatch](byte-scans.md) correct by its effect for all signed
  read results. The regression replaces straight-line assignments by
  nested branches and rejects incorrect transitions on all three signs.
  A [supplied R formula](byte-scans.md#supplying-a-reader-invariant)
  may change the allowed states of the control flags. The verifier
  checks entry, preservation and both exits. The copy driver still
  uses a specialized control check.
- [Finite API bindings](logical-apis.md#finite-api-bindings) check a
  complete signature mapping. Each provider transition needs a matching
  contract step under the state and operation maps. The provider may
  omit allowed behaviors, including progress. The poller example uses
  two provider states for one pending request state. An external binding
  to a stream operation requires an explicit conformance assumption.
  [Program linking](logical-apis.md#check-a-program-against-a-device)
  checks complete service paths for the execution facts used by the
  program proof, including at least one actual invocation in the source
  and file models. A [checked simulation](logical-apis.md#check-every-finite-path-through-a-loop)
  covers every finite path to exit for established loop facts. The
  proof requires one matching device path per protocol path.
  [Independent devices](logical-apis.md#compose-independent-devices)
  can share one execution under disjoint operation bindings. Each
  established call moves its owner in order and preserves every other
  device state. Native behavior remains an external assumption.

For items 11-14, first prove coverage of legal replies from each
reachable request, then generalize the invariant and transition proofs
beyond the supported layouts. Keep the existing conditional progress
results and negative tests. For item 15, extend the program link
to SL definitions and shared operations. For 21, 22 and 24, extend
standalone evidence to arbitrary command lines, repeated operands
and the copy driver without source replay. Replace diagnostic string matching with typed
errors. Input limits still leave
the cost of elaboration and conversion open.

## D. Native refinement

[IntegerModel](../compiler/Compiler/IntegerModel.lean) interprets all
15 decoded operations over unbounded magnitudes and mathematical
integers. It checks modular addition and subtraction, signed and unsigned
comparisons, equality, sign extension and one-bit xor. A loaded pair of
operands produces exactly the specified result in the IR interpreter.
For i32 and i64 the compiler frame and typed heap encoders agree byte
for byte. Pointer equality compares abstract tokens. LLVM provenance,
poison, real stack lifetimes, calling conventions and optimizations
remain outside this theorem.

[Physical](../verifier/Verifier/Physical.lean) assigns addresses to
live registry nodes. The required storage has a 56-byte header, an
aligned nonzero base, room in the 64-bit address space, a valid readable
prefix and disjoint live ranges. The load theorem identifies the
modeled byte at its address. Freeing a node removes its readable bytes
and preserves all readable bytes outside that range, even for a node
in the middle of the list. The proof supports reuse after retirement.

[PointerLinks](../verifier/Verifier/PointerLinks.lean) gives the head
variable its own location. It stores an identifier and next pointer
at each physical node address. Every placed chain has such a store.
The executable search takes a token and follows pointer fields with
bounded fuel. It never receives the abstract list. For any consistent
store and a successful modeled free, the length of the list suffices.
The update changes the head or one predecessor's next pointer, retires
the target header and preserves all unrelated locations. The post-state
represents exactly the list after removal. The payload theorem uses
the same layout. The [generated C assertions](../runtime/platforms/posix/registry.h)
check header size, alignment and offsets.

[PointerBytes](../verifier/Verifier/PointerBytes.lean) represents the
head and each header by separate byte arrays. The first eight bytes
encode a little-endian pointer. The next eight bytes of a node encode
its token. Unlinking rewrites the incoming pointer, preserves the rest
of that array and removes the victim. A second release of that token
in the resulting image fails at every search budget.

[Schedule.checkedRegistry](../verifier/Verifier/RegistryBytes.lean)
constructs a single run for every accepted finite schedule. It starts
and ends with a null head. Each allocation installs a header and each
free searches the image left by the preceding steps. The memory calls
and history agree with the SL transfer. The proof models payloads
separately and leaves other header fields opaque.

[Unlink](../verifier/Verifier/Unlink.lean) executes the instructions
used to generate `gnosis_buffer_free`. Search checks for null before
reading an id. Success updates the incoming link before retirement.
A missing token in a valid chain aborts with enough search fuel.
The interpreter distinguishes abort, malformed access and timeout.
The checked schedule carries this instruction run at each release.
The native build compares the generated header with the included file.
The proof does not validate the C renderer or C pointer provenance.

[Schedule.checkedLifetime](../verifier/Verifier/RegistryLifetime.lean)
strengthens the final null head to equality of the entire header image
with its initial value. A null head alone would allow orphaned headers.
For every modeled step from an owned image, every stored header remains
accounted for by a live allocation or is removed. Every live node has
a header, and a granted address has no old header. This holds under
the placement conditions even when an allocator reuses a retired base.
The schedule proof supplies one such execution from an empty image.

[Receipt.lifetime](../verifier/Verifier/Release.lean) carries restoration
into execution claims for reviewed releases, including the utility
workflows. [The paired R proof](reasoning-programs.md#what-release-replay-proves-about-cleanup)
retains the ordinary conclusions as well. The quoted SL path and modeled
registry have the same calls and final device history. This guarantee
is scoped to the finite execution section. It leaves the coverage of
the separate path, loop and exit claims unchanged.

There are two different placement results.

- `Legal.physical` works for any layout satisfying the allocation grants
  along a legal execution.
- [checkedPlacement](../verifier/Verifier/PhysicalWitness.lean)
  constructs a witness for every successful finite schedule check.
  A token i gets base i times 2^32. The checker bounds command count
  and successful allocation sizes. The witness supplies all required
  grants and connects the same memory projection and history to SL.
  It leaves no nodes on return. This sparse construction proves existence.
  It is independent of how the native allocator chooses addresses.

[check-link.sh](../compiler/check-link.sh) recompiles the file, compares
the application object, checks the runtime archive members against the
local runtime objects, relinks and compares the executable bytes. It
also checks the two entry symbols. A different toolchain or
nondeterministic linker can fail this reproducibility check. The host
tools, local runtime objects and execution environment remain trusted.
For unary [heap programs](memory.md#comparing-native-calls), the
same test localizes all helpers except gnosis_heap_main and relinks
with the heap launcher. Instrumented builds also check each native
service call and reply against decoded IR on the example cases.
There is no checked general linker for independently compiled modules.

Next relate the interpreted instructions to their C rendering,
including actual loads, stores, pointer lifetimes and free. Connect the POSIX calls and
their errors to the attempt model. Separately establish the LLVM
correspondence and compose the entry, link, service and file theorems
before claiming native trace inclusion.

## E. Source language and heap

[ML](../language/Language/ML.lean) accepts case analysis of booleans
and signed i32 and i64 expressions. A boolean case covers both values.
Integer cases require a final wildcard. Repeated and out-of-range
patterns fail. A temporary holds an effectful integer subject, so the
branches do not repeat the call. Existing program checking and emission
use the resulting typed statements.

[Typed memory functions](memory.md#checking-source-memory-functions)
use the same ML parser, program tree and type checker as stream programs.
The memory workflow checks exact reconstruction of a straight-line
function and proves agreement with its fragment interpreter, including
rejection. Its R claims cover the parsed function at the declared inputs.
[Mixed functions](memory.md#mixing-memory-and-streams) use the same
source tree. Each established case has one ordered sequence of heap and
service events through branches and loops. At return the heap, buffer
and acquired input lookups are empty. The checked example covers
successful output, refusal after one acceptance and the empty schedule.
The binding selects the checked function by name. Nested calls to
earlier ML helpers have private locals and share one heap, service
schedule and budget. A helper leak fails the entry cleanup check.

[Checked heap lowering](memory.md#checked-heap-lowering) replays the
same R claims on a shared source and decoded IR history. The ABI
machine justifies SL paths for arbitrary accepted prefixes. Both
examples build and run on Linux. The per-case proof leaves translation
at unlisted inputs and native conformance open. ADTs, general pattern
matching, inference, polymorphism, recursion, higher-order functions,
first-class references and modules still need implementation.
