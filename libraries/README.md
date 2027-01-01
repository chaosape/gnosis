# Libraries

This directory holds reusable theories and logical APIs.

[Flow](reasoning/Flow.spec) supplies [checked Gnosis proofs](reasoning/Flow.proof)
for composing implications, combining consequences and handling
alternatives. See [R libraries](../docs/reasoning-programs.md).

[Gnosis.Cli](cli/README.md) supports command trees, generated help,
named operands and a shared ML option loop. Linux `cat` and `wc` use
the library and check its decision function during their builds.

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

## Organization

Group libraries by purpose and introduce directories when they have content:

| Planned directory | Contents |
| --- | --- |
| `foundation/` | Basic mathematical theories and contracts for integers, floats, bytes and strings |
| `collections/` | Lists, sets and other reusable data structures |
| `memory/` | Allocation, deallocation, references and ownership specifications |
| `io/streams/` | Generic streams, including standard input, output and error |
| `io/files/` | File operations and their logical models |
| `io/sockets/` | Socket operations and their logical models |
| `concurrency/` | Threads, synchronization and ownership transfer |

Keep related source roles together. For example, a future list library could
contain `list.spec`, `list.bind`, `list.impl` and `list.proof`. These names are
illustrative; no source parser or library implementation is supplied here.

- `.spec` defines mathematical concepts, contracts and permitted behavior.
- `.bind` relates language types and function signatures to those specifications.
- `.impl` supplies executable code where the library needs it.
- `.proof` establishes the required properties.

A theory may need only specifications and proofs. Several implementations may
share a specification when their bindings and proofs justify the relationship.
Humans audit specifications, bindings and their effective dependencies. Agents
may revise implementations and proofs subject to the planned verification gate.

## Boundaries

The `logic/` component defines valid reasoning and proves its metatheory.
Libraries use that logic; they do not extend its trusted kernel with API axioms.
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
