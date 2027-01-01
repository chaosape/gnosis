# Review milestones A and B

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
  proof and native suites. Use `make check-pinned` to test the exact
  client revision in [UTILITIES_REVISION](../ci/UTILITIES_REVISION).
  It reads the local Git object into a temporary directory and leaves the
  client working tree untouched. Each repository includes an inactive
  CI template at `ci/verify.yml`. The host toolchain and generated
  binaries are outside the source pin.

## B. Legal executions and file behavior

### Finite schedules

An established `runs` fact uses a nonempty collection of inhabited
argument patterns. For each matching vector the initial argument probes
are checked against its immutable bytes. The remaining calls must satisfy
[Schedule.Legal](../verifier/Verifier/ServiceSchedule.lean).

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

### Loops and progress

For `conserves` a successful modeled copy requires EOF on the declared
source at the end of the loop, along with equality of received and
accepted bytes. On error the accepted bytes form a prefix. Equality
alone could accept an implementation that stops after its first block.
[ProtocolFlow](../verifier/Verifier/ProtocolFlow.lean) checks terminal
edges against the actual status calculation.

The optional [progress proof](protocol-loops.md#conditional-progress)
excludes infinite paths when the named events occur only finitely
often. It does not force a service to reply. Outside this proof, finite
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
