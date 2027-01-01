# Language

Planned SML-inspired language with Hindley-Milner inference, recursion,
references and explicit memory management. Its authoritative abstract
semantics is intended to live inside SL using the common execution and
logical API framework.

The [ML front end](Language/ML.lean) supports multiple typed functions,
local references, loops, branches and fully applied stream calls.
A `case` can match a bool, i32 or i64 subject. For example,
`case n of ~1 => 1 | 0 => 2 | _ => 0` evaluates n once. Boolean
patterns may appear in either order. An integer match must end with
a wildcard. Patterns must be distinct and fit the subject type.

With `import Gnosis.Memory`, the same front end accepts typed heap
operations and local `ptr` and `bytes` annotations. The
[memory workflow](../docs/memory.md#checking-source-memory-functions)
checks one straight-line i64 function using the SL allocator, aliasing
and overlapping views. A [scheduled case](../docs/memory.md#mixing-memory-and-streams)
can also mix stream operations and heap accesses in branches, loops
and nested local helper calls. The binding selects a function by name.
Use [checked heap lowering](../docs/memory.md#checked-heap-lowering)
for these functions. The ordinary stream entry rejects heap calls.

Use `#"x"` for a printable ASCII character code. The forms
`if argEquals index "--name" then ... else ...` and
`streamPutText 1 "literal"` expand to typed calls to `argByte` and
`streamPutByte`. They require a variable or literal argument index
and a literal descriptor, respectively. These literals are printable
ASCII without escapes. They introduce no runtime string type.
Use `~1` for negative one. An earlier local function of type
`i32 -> i32` or `i64 -> i64 -> i32` can be called in a `val` binding
or as a statement, including the return position. A call uses a fresh frame. Recursive calls and calls
nested inside expressions remain open.
[Qualified writer calls](../docs/stream-copy.md#imported-writer)
use two i64 arguments and return i32 in a local binding.
[Resolution](Language/Resolution.lean) proves that the closed type
checker requires the exact callee at every call site. The verifier's
stream control paths cover this extension. The separate legacy
ProgramMachine fragment rejects imported calls.
It shares the typed AST with the core S-expression syntax. See the
[Linux stream workflow](../docs/stream-copy.md) for the supported
fragment, source execution proof and native assumptions.

The typed core has a type checker and a scripted interpreter.
`gnosis-run --impl FILE COUNT [DRAW ...]` is a test harness for programs
taking a single u32. Both scripted tools check argument types even
for unused formals. The raw execution relation still checks only arity. Use `gnosis-workflow --replay-streams` for stream tests.
`Language.Operational` models external API transitions and constructs `ApiTrace`
proofs for recorded runs. [API adequacy](../docs/api-adequacy.md) proves
that these steps and traces agree with the SL library from good states.
The interpreter uses a deterministic script. Every
event record uses the proof-producing transition checker. `runWithFuelHistory`
returns the resulting checked history, and `runWithFuel_apiTrace` proves that
the recorded events trace from the initial API state to the returned final
state. This also holds for a failed run that already performed effects.
`ApiCorrespondence.runWithFuel_SL` gives the SL trace proof.
`replay_iff` establishes exact executable replay. The scripted execution
checker re-executes the program with this interpreter. The native
executable runs the compiled code.

[ProgramMachine](Language/ProgramMachine.lean) defines SL control over
resolved statements. [ProgramLinear](Language/ProgramLinear.lean)
checks each resource change in the finite SL context. A pointer is a
value. Each owned cell, local slot and service state has its own fact.
[ProgramValues](Language/ProgramValues.lean) proves that SL codes
distinguish values, names and whole environments. These encodings
are shared with the [stream expression rules](../libraries/Libraries/Evaluation.lean).
[Statement agreement](../verifier/Verifier/StatementAgreement.lean)
relates the SL control proof to successful source execution in both
directions for the i32 stream fragment.
The [recursive SL statement family](../docs/statement-execution.md)
also covers early returns, nontrivial loop continuations and arbitrary
result tags. SL checks shadowing, scope exit, call frames and reply
order. SL derives all pure operator results internally. The
[coverage check](../verifier/Verifier/StatementCoverage.lean) excludes
legacy builtins and unresolved calls. See the [proof map](../docs/api-adequacy.md#what-the-program-proofs-establish).

[MemoryLayout](Language/MemoryLayout.lean) translates indexed language
values into [byte memory](../docs/memory.md). [MemoryNodes](Language/MemoryNodes.lean)
relates abstract node chains to byte allocations.
[MemoryAllocator](Language/MemoryAllocator.lean) checks the finite
context for each memory step and history. [MemoryIO](Language/MemoryIO.lean)
connects a readable byte range to the stdout history. General lowering from typed layouts to native memory remains open.

The programming language's type system remains independent of linear ownership
in specifications. See the [architecture](../docs/architecture.md) and
[logical API design](../docs/logical-apis.md).
