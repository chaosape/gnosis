# Libraries

Use these modules to share definitions, checked lemmas and logical APIs.
Import the sources that define the interface. Include implementation
and proof files only for the roles the selected workflow requires.

## Accepted languages

| Library | Files and consumer |
| --- | --- |
| [Flow](reasoning/) | R theorem schemas in `.spec` and proof terms in `.proof`. Load with `--lemmas` |
| [Gnosis.Cli](cli/README.md) | Command declarations in application ML. Supply the four library files with `--cli` |
| [Streams](streams/) | Copy predicates in [History.spec](streams/History.spec) and a separately [bound writer](streams/Writer.bind). Use `--import` and `--writer` as appropriate |
| [Devices](devices/) | Finite labeled transitions, invariants and paths. Bind to external operations or a provider model |
| [Lean library](Libraries.lean) | Import `Libraries` or a specific `Libraries.*` module for SL definitions and adequacy proofs |

## Check an R library

Run from the repository root. The `sequence` theorem composes two
implications. Its proof depends only on its stated hypotheses.

```sh
make tools
bin=.lake/build/bin
p=libraries/reasoning/Flow
work=$(mktemp -d)
"$bin/gnosis-workflow" --reason "$p.spec" "$p.proof"
"$bin/gnosis-workflow" --r-claim "$p.spec" sequence > "$work/claim"
"$bin/gnosis-workflow" --r-proof "$p.spec" "$p.proof" sequence > "$work/cert"
"$bin/logic-check" --reasoning "$work/claim" "$work/cert"
```

[Import the theorem](../docs/reasoning-programs.md#define-and-reuse-lemmas)
by its qualified name. Supply earlier libraries first. A proof term
can refer to local hypotheses and previously checked results.

## Check a device model

[Request.spec](devices/Request.spec) describes submission, polling and
collection. The [binding](devices/Request.bind) maps provider states and
operations to the abstract model. Two concrete states can represent one
abstract state.

```sh
wf=.lake/build/bin/gnosis-workflow
d=libraries/devices
"$wf" --api "$d/Request.spec" "$d/Request.proof"
"$wf" --api "$d/Request.spec" "$d/Request.bind" "$d/Request.proof" \
  --provider "$d/Poller.spec" "$d/Poller.proof"
"$wf" --api "$d/Newline.spec" "$d/Newline.bind" "$d/Newline.proof"
```

The provider check proves inclusion of finite modeled traces. The last
command checks an external operation signature. It leaves conformance
of the concrete service open. See [finite bindings](../docs/logical-apis.md#finite-api-bindings).

## Library implementation

[Libraries.Api](Libraries/Api/) defines positive recursive clauses,
proves their agreement with SL, links independent families and checks
resource framing. [Services](Libraries/Api/Services.lean) defines the
first memory, RNG and stdout operations. Read the
[API proof map](../docs/api-adequacy.md) for the precise coverage.

[Libraries.Memory](Libraries/Memory/) defines six SL byte memory operations,
checked trace replay, lifetime proofs and a linked stdout query. See the [memory model](../docs/memory.md)
for the allocation, initialization and resize rules.

[Output](Libraries/Output.lean) checks the order, descriptor and accepted
prefix of each direct output request. It preserves diagnostic indices.
[Service composition](../docs/statement-execution.md#direct-output)
relates these SL clauses to the same calls as argument and buffer access.

[Primitives](Libraries/Primitives.lean) defines SL queries for the sign
of an integer and the next reply in a stream history. [Word](Libraries/Word.lean)
defines addition with carry and proves agreement with modular addition
at every bit width.
[Evaluation](Libraries/Evaluation.lean) threads stream replies through
recursive operands and argument lists. Its pure results come from a
table. [Statements](Libraries/Statements.lean) combines it with
[lexical access](Libraries/Lexical.lean) and recursive statement rules.
SL checks every row using local access and [operator clauses](Libraries/Operators.lean).
[Effects](Libraries/Effects.lean) links a statement to an API. The
[transfer instance](Libraries/Memory/Transfers.lean) links the byte
allocator to a history of reads and accepted writes. The [copy
extension](Libraries/Memory/Buffered.lean) checks open, close and
report signatures while preserving the buffer state.
[Arguments](Libraries/Arguments.lean) defines immutable argument
access with signed indices. The SL rules check the returned byte or
end marker and preserve the argument vector.
[Completion](Libraries/Completion.lean) quantifies over evaluation
depth. See [statement execution](../docs/statement-execution.md).
[Execution](Libraries/Execution.lean)
joins primitive steps in sequences, alternatives and finite loops.
[ExecutionEvidence](Libraries/ExecutionEvidence.lean) checks the same
path against tables of individual steps and states. The verifier binds
the shared path in R.

Run `lake build GnosisLibraries` from the repository root.
`make check` runs `Tests/Regression.lean`, `Tests/Memory.lean` and `Tests/Axioms.lean`.

## Boundaries

The `logic/` component defines valid reasoning and proves its metatheory.
Libraries use the existing logic without adding API axioms.
Existing Lean models, metatheorems and regression examples remain in `logic/`.

The `language/` component owns the programming language's syntax, types and
operational theory expressed inside the logic. Reusable library contracts
belong here. Platform implementations and their refinement evidence belong
under `runtime/`, with explicitly stated hardware and native-code assumptions.
A specification alone does not establish implementation conformance.

Library tests stay with their library. Checks spanning multiple toolkit
components belong in root `tests/integration/`.

See [architecture](../docs/architecture.md),
[logical APIs](../docs/logical-apis.md) and [roadmap](../docs/roadmap.md).
