# Language

Write applications in the typed ML subset. The language checks types
separately from resource ownership. A `ref` local changes a value in
the current frame. A `ptr` can name storage shared through several
aliases. A program proof must justify access to that storage.

## Accepted languages

[Source.parseProgram](Language/Source.lean) selects the core S-expression
reader for a leading `(` after whitespace, except an ML comment `(*`.
Otherwise it uses [ML](Language/ML.lean). Both produce a
[typed program](Language/Core.lean). The command then checks the entry
and operations supported by its execution model.

| Input | Consumer | Boundary |
| --- | --- | --- |
| ML `.impl` with a stream entry | `gnosis-compile` or `gnosis-workflow --build` | Linux calls `gnosis_main : i32 -> i32` with the argument count |
| ML with `Gnosis.Cli` | The same tools with the corresponding `--cli` provider | [Command declarations](../libraries/cli/README.md) are resolved before ordinary ML checking |
| ML with `Gnosis.Memory` | `gnosis-workflow --memory` | The binding selects a unary i64 function for the heap workflow |
| Core S-expression `.impl` | `gnosis-run` and `gnosis-verify` for scripted inputs, or `gnosis-compile` on supported programs | The scripted harness passes a u32 argument. It does not launch the Linux stream entry |

## Write a stream program

This is [Initial](../examples/initial/initial.impl). The last argument
has index `count`. Index zero is reserved. A negative byte result means
that the requested byte was unavailable.

```sml
namespace Examples.Initial
import Gnosis.Stream

fun gnosis_main (count : i32) : i32 =
  if count = 0 then 1
  else
    let val byte = argByte count 0 in
      if byte < 0 then 1
      else if streamPutByte 1 byte < 0 then 2 else 0
    end
```

From the repository root, compile the checked-in source.

```sh
lake build gnosis-compile
work=$(mktemp -d)
.lake/build/bin/gnosis-compile examples/initial/initial.impl "$work/initial.ll"
```

Use the [Verifier](../verifier/README.md#verify-a-program) to require
a proof and the [Runtime](../runtime/README.md#run-a-stream-program)
to execute the result.

## ML reference

- Put the namespace and imports before `fun` definitions. Give each
  parameter and result an explicit type. Function headers accept
  `i32`, `i64`, `bool` and `unit`. Use a separate `(name : type)`
  for each argument. A binding uses arrows, such as `i64 -> i64 -> i32`.
- Use `let val x = value in body end` for a local, `val x = ref 0`
  for a mutable slot, `!x` for its value and `x := value` for an update.
  References stay local. Use `if ... then ... else ...`, `while ... do ...`
  and parenthesized sequences for control.
- Integer expressions support addition, subtraction, equality and
  comparisons with zero. Use `~1` for negative one. Parenthesize a
  compound expression used as a call argument. See the
  [counter example](../examples/tallies/tallies.impl).
- A `case` on bool, i32 or i64 evaluates the subject once. Integer
  patterns must be distinct, in range and end with a wildcard.
  For example, `case n of ~1 => 1 | 0 => 2 | _ => 0`.
- `import Gnosis.Stream` makes [stream operations](../runtime/README.md#stream-interface)
  available to a named module. Use `#"x"` for a character code.
  `argEquals index "--name"` in an if condition and
  `streamPutText 1 "literal"` expand to byte calls. Strings here
  are printable ASCII without escapes. The index must be a variable
  or literal and the output descriptor a literal.
- `import Gnosis.Memory` adds typed heap operations and local `ptr`
  and `bytes` annotations. [Views](../examples/views/views.impl)
  illustrates overlapping byte ranges. [Emit](../examples/emit/emit.impl)
  interleaves heap and stream operations. The ordinary stream backend
  rejects heap operations.
- Earlier local functions of type `i32 -> i32` or `i64 -> i64 -> i32`
  can be called in a declaration or as a statement, including a return.
  [Imported writers](../docs/stream-copy.md#imported-writer) use the
  two-argument form. General recursion, closures, polymorphic inference
  and arbitrary nested function calls remain open.

### Built-in calls

Apply all arguments in order, as in `streamWrite 1 buffer offset count`.
The tables follow [StreamOp.signature and MemoryOp](Language/Core.lean).
The type `i64` alone does not establish that a buffer token is live.

| Gnosis.Stream call | Type | Arguments in order |
| --- | --- | --- |
| `argByte` | `i32 -> i64 -> i64` | Argument index and byte offset |
| `selectInputs` | `i32 -> i32` | First argument of the selected suffix |
| `openInputArg` | `i32 -> i32` | Index in the current argument view |
| `streamClose` | `i32 -> i32` | Owned file descriptor |
| `reportError` | `i32 -> unit` | Argument index, or zero for a general diagnostic |
| `bufferNew` | `i64 -> i64` | Capacity in bytes |
| `bufferFree` | `i64 -> unit` | Buffer token |
| `bufferByte` | `i64 -> i64 -> i64` | Buffer token and byte offset |
| `streamRead` | `i32 -> i64 -> i64 -> i64` | Descriptor, token and maximum count |
| `streamWrite` | `i32 -> i64 -> i64 -> i64 -> i64` | Descriptor, token, offset and count |
| `streamPutByte`, `streamPutInt` | `i32 -> i64 -> i32` | Descriptor and byte or signed decimal value |

The [runtime manual](../runtime/README.md#stream-interface) describes
short transfers, end markers, failures and cleanup. Use a heap pointer
for typed loads and stores. A stream buffer token cannot be passed to
`load64` or `free`.

| Gnosis.Memory call | Type | Arguments in order |
| --- | --- | --- |
| `malloc` | `i64 -> ptr` | Byte count |
| `calloc` | `i64 -> i64 -> ptr` | Element count and element size |
| `realloc`, `offset` | `ptr -> i64 -> ptr` | Pointer and new size or byte displacement |
| `free` | `ptr -> unit` | Allocation base |
| `load32`, `load64` | `ptr -> i32`, `ptr -> i64` | Address to read |
| `store32`, `store64` | `ptr -> i32 -> unit`, `ptr -> i64 -> unit` | Address and value |
| `readBytes` | `ptr -> i64 -> bytes` | Address and byte count |
| `writeBytes` | `ptr -> bytes -> unit` | Address and bytes, for example `writeBytes p [0,255]` |

The ML reader requires literal sizes and offsets in memory operations.
Array literals use decimal bytes from 0 to 255. The [memory model](../docs/memory.md)
specifies the bounds and initialization obligations.

## Run a scripted core program

Core input uses explicit constructors and type tags. The program below
returns zero when given 7. The second command checks a different run
where the expected exit is 1. All commands start at the toolkit root.

```sh
lake build gnosis-run gnosis-verify
work=$(mktemp -d)
cat > "$work/check.impl" <<'PROGRAM'
(program (entry checkInput)
  (fn checkInput ((n u32)) i32
    (ite (binary u32Eq n (u32 7)) (return (i32 0)) (return (i32 1)))))
PROGRAM
.lake/build/bin/gnosis-run --impl "$work/check.impl" 7
.lake/build/bin/gnosis-verify --impl "$work/check.impl" 6 1
```

`gnosis-run --impl FILE COUNT [DRAW ...]` uses decimal u32 COUNT and
signed i32 draw replies. It returns the program status, 99 on a modeled
failure or 98 for a non-i32 result. It writes the accumulated stdout
only if the modeled heap and RNG handle have been released.
`gnosis-verify --impl FILE COUNT EXIT [--stdout FILE] [DRAW ...]`
compares exit status, exact stdout bytes and cleanup for one run.
Expected stdout defaults to empty. Use the
[scripted tests](../tests/integration/explicit-input.sh) for more examples.

## Execution semantics

[`Language.Operational`](Language/Operational.lean) models external API transitions and constructs `ApiTrace`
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

[ProgramLogic](Language/ProgramLogic.lean) provides the initial clauses
for local initialization and opening an RNG. [ProgramMachine](Language/ProgramMachine.lean)
extends these slots to define SL control over resolved statements.
[ProgramLinear](Language/ProgramLinear.lean)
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
