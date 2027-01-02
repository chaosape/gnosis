# Compiler

Use `gnosis-compile` for type checking and LLVM IR emission. Use
[the verifier](../verifier/README.md) to require proof of a contract
before publishing IR. Both tools leave native linking to a separate step.

## Accepted languages

| Input | Command | Output |
| --- | --- | --- |
| [Typed ML or core S-expression](../language/README.md) implementation | `gnosis-compile IMPL OUTPUT.ll` | One textual LLVM module |
| ML using a command declaration | `gnosis-compile IMPL OUTPUT.ll --cli libraries/cli/Cli.impl` | IR with the CLI provider resolved |
| Four program files | `gnosis-workflow --build IMPL SPEC BIND PROOF OUTPUT.ll` | IR after the selected program proof checks |
| Four files using the heap API | `gnosis-workflow --memory IMPL SPEC BIND PROOF --emit OUTPUT.ll` | IR for the [heap ABI](../runtime/README.md#heap-interface) |

The ordinary entry `gnosis_main` must take one i32 and return i32.
The compiler can emit a named function with a different entry, as in
the scripted core examples. That alone does not provide a Linux entry.
[Validate](Compiler/LLVM.lean) checks the accepted program fragment.
The [file interpreter](#decoded-file-execution) decodes the supported
IR subset. It has no general LLVM frontend.

## Emit a module

Run from the repository root. Use separate input and output paths.

```sh
lake build gnosis-compile
work=$(mktemp -d)
ccgn=.lake/build/bin/gnosis-compile
"$ccgn" examples/initial/initial.impl "$work/initial.ll"
"$ccgn" examples/pairs/pairs.impl "$work/pairs.ll" --cli libraries/cli/Cli.impl
grep 'define .*@gnosis_main(' "$work/initial.ll"
```

[Publication](Compiler/Publish.lean) checks a temporary file with Clang
before replacing the destination. Set `CLANG` to the executable path
to override the default. A successful compile does not check a
specification. Follow the [runtime example](../runtime/README.md#run-a-stream-program)
to produce a Linux executable.

For a caller and a separately compiled writer, use the
[example Makefile](../tests/integration/stream-client/Makefile).
`--emit-caller` and `--emit-writer` take the writer's interface.
`--check-link` compares both emitted files to the reviewed linked source.
This specific interface has a proof of agreement. Arbitrary object files
and general separate compilation remain outside it.

## What is checked

[IntegerModel](Compiler/IntegerModel.lean) proves that the decoded
scalar evaluator agrees with arithmetic on unbounded magnitudes,
including two's complement interpretation and modular overflow. The
i32 and i64 frame encodings agree with the language's typed memory
views. The model treats pointers as abstract tokens.

[IRPattern](Compiler/IRPattern.lean) and [IRSlice](Compiler/IRSlice.lean)
check a decoded segment for all values of its symbolic counters. Each
successful check proves the effect on the actual IR evaluator up to
return or the chosen label, retaining enough fuel for a continuation.
[Loop replay](../docs/proof-sessions.md#replay-a-loop-from-ir) uses this
result without a compiler certificate.

Run `make check-all` to [rebuild and compare](check-link.sh) both
utilities from the IR, local objects and runtime archive. This checks
reproducibility with the host toolchain. See the [native proof
boundary](../docs/review-milestones.md#d-native-refinement).

Legacy bytesDrop uses the smaller of the requested count and the byte
length before advancing the pointer. A negative count is a source fault
and triggers a native trap. Exact failure behavior across these layers
remains unproved.

[Dispatch.execution](Compiler/Dispatch.lean) proves the first lowering pass.
For every program passing the source checker, erase callee bodies and
formal names from call sites and look up each function by symbol.
The slot and block machines retain the call arity. A local unary i32
call installs its sole argument at slot zero. The two i64 operands
of an imported call occupy slots one and zero in that order.
The returned or failed outcome and full runtime state agree for all
arguments, fuel limits, scripts and stream replies. Expression semantics
and local values are still shared with the source interpreter.

[Machine](Compiler/Machine.lean) lowers the stream fragment to numeric
slots, fresh call frames and explicit requests. [Words](Compiler/Words.lean)
shares the instruction selector with the LLVM printer. [Replay](Compiler/Replay.lean)
checks requests against answers and [Fuel](Compiler/Fuel.lean) shows how a
smaller budget can truncate a trace. [Render](Compiler/Render.lean) prints
the target directly. Checked builds require agreement with the source
printer. See the [guarantees and assumptions](../docs/stream-copy.md#structured-target).

[Numbered blocks and finite frames](../docs/stream-copy.md#numbered-blocks-and-finite-frames)
preserve each admitted session and its next request through a second
executable lowering. The following modules implement and prove the pass.

- [Temporaries](Compiler/Temporaries.lean) stages expressions in order.
- [Blocks](Compiler/Blocks.lean) lays out procedure tables and executes
  explicit transfers, including calls and loop back edges.
- [BlockValidation](Compiler/BlockValidation.lean) checks local branch
  bounds and definition before use, including unreachable blocks.
- [BlockAgreement](Compiler/BlockAgreement.lean) proves simulation for
  arbitrary answers to external requests with a larger fuel budget.
- [Frames](Compiler/Frames.lean) replaces logical local slots by finite
  arrays with little-endian scalar cells. It proves equal traces at
  every budget. Pointer identities remain abstract.

Run `make check` for the compiler regressions. With the separate
utilities checkout, run `make test-utility-blocks` to replay the real
`cat` and `wc` implementations on the finite-frame evaluator. Set
`UTILITIES=/path/to/gnosis-linux-utilities` to change the directory.

## Scalar emission

For every successfully rendered scalar expression and ready named
frame, [Scalar.rendered](Compiler/ScalarFrame.lean) gives the exact
emitted lines and a typed instruction sequence with the same result
and interaction tree as the structured expression. It holds for
arbitrary initial temporary contents and every service reply.

[Scalar](Compiler/Scalar.lean) selects instructions from the block
operations. It checks operands, widths and signatures, emits no code
for literals and reserves no printed name for void calls. An internal
effect key retains even a malformed abstract reply for trace comparison.
[Scalar.ordered](Compiler/ScalarOrder.lean) proves that every operand is
a valid literal or an earlier definition of the specified type. Loads
use live cells, calls match their signatures and every result has
a fresh key. Printed results are numbered consecutively from the
supplied starting index. This proof is independent of execution.
[Scalar.correspondence](Compiler/ScalarAgreement.lean) relates each
block position to its constant or fresh result in the selected code.
The instruction evaluator reads registers and named cells directly.
The audit checks that the printer uses the pass and that the evaluator
does not delegate to an earlier machine.

[Ready](Compiler/ScalarFrame.lean) requires distinct names, initialized
values of matching widths and agreement with live logical slots. Typed
arguments establish this relation in reverse slot order. Assignment
updates the intended cell. Local extension checks distinctness. Leaving
a scope drops a suffix while retaining writes to outer slots.

## Whole-program instruction selection

[Named.checked](Compiler/NamedAgreement.lean) applies to every successful
`Machine.checked` build. One module prints the agreed LLVM text and has
the same interaction tree as the structured word machine for every
argument list and fuel budget. Equality includes the next operation
and argument words, every possible reply continuation, timeouts,
faults and returns. [EntryCase.emitted](../verifier/Verifier/NamedTarget.lean)
transfers all exact execution claims to that same module.

[Selection](Compiler/Named.lean) records each scalar chunk, named cell,
branch, loop and call. [Execution](Compiler/NamedExecution.lean)
reads named cells and runs the selected instructions directly. The
simulation establishes live cell agreement from parameter entry
through writes, joins, early returns and fresh callee frames. The
relation permits arbitrary answer words.

[Named.safeEntry](Compiler/NamedSafety.lean) supplies a separate safety
guarantee for checked i32 entries. Every i32 argument word and every
fuel budget are in scope. Each request uses the declared service symbol
and argument widths. For every reply of the declared type, the execution
remains safe. A return must be i32. Timeouts are allowed.
[Safe.noFault](Compiler/NamedSafety.lean) excludes a fault after any
matching sequence of typed replies. This does not impose the service's
functional contract or imply termination. For protocol proofs,
[Verified.loopBuild](../verifier/Verifier/NamedTarget.lean) gives both
the safety result and every established path on the same module.

The proof establishes `Ready` at each executed load and checks the
[register widths](Compiler/ScalarSafety.lean) of every executed scalar
instruction. Bodies that can fall through, missing symbols, mismatched
call signatures, store widths and return types fail the printer check.
A malformed reply outside that policy still has the same behavior in
both models by agreement, but safety no longer follows.

The second [printer](Compiler/Render.lean) consumes only the selected
module. It checks the name supply at each chunk and the actual cell
names at allocation.

## Flat layout

[Flat](Compiler/Flat.lean) constructs a separate instruction list with
the actual entry declarations, parameter stores, named instructions,
calls, branches, labels and returns. It skips unreachable statement
tails, leaves out a join after two returning arms and emits a loop
back edge only for a falling-through body. Checked builds compare its
entire text with the structured printer. The two share scalar spelling
and the module header.

[Flat.printed](Compiler/FlatSafety.lean) proves exact definition text
and structural safety for each selected function. A terminator must
be followed by a label or the end. Every jump selects a unique label
followed by an instruction. Each local access resolves to a distinct
declaration of the required width. A possible private layout assigns
eight bytes per slot. It gives bounded, aligned, disjoint ranges for
the modeled sizes. A finite bank with little-endian scalar cells
represents named memory under initialization, loads and stores.
Pointer identities are opaque in that bank.

[FlatControl](Compiler/FlatControl.lean) executes scalar segments on
the finite bank. The conditional, loop, return and store theorems use
the actual suffix of the enclosing function. For a falling-through
loop body the initial jump and the back edge select the same guard.
These local simulations assume a matching frame and the occurrence
of the segment. They take continuations for the code that follows.
They permit arbitrary replies to scalar service calls.

[FlatEntry](Compiler/FlatEntry.lean) executes the scratch and parameter
stores on a new bank for typed arguments and distinct parameter names.
[FlatCall](Compiler/FlatCall.lean) checks two adjacent scalar chunks
compiled with consecutive name supplies. The first argument is non-void
and its result survives the second chunk. The theorem accepts a callee
continuation and checks the caller's destination slot on return.

[FlatExecution](Compiler/FlatExecution.lean) runs the flat instruction
list. A jump resolves a label in the current function. An internal call
uses a new frame and keeps the caller's frame and remaining instructions.
The result store runs before the caller resumes. Adjacent expressions
share registers. A branch, store or call return starts a new segment.

[Flat.checked](Compiler/FlatSimulation.lean) identifies the actual selected
image and the exact emitted text after a successful checked build. For
every list of arguments of the declared length, execution agrees with
the named model in both directions. Each finite request has the same
symbol and argument words, with a matching continuation for every reply.
Only a timeout can hide more behavior. Returns and faults must agree.
`Corresponds.complete` gives the same completed event lists and results.

The models count different steps. The simulation bounds a named budget
`f` by `cost f` flat steps. In reverse, a flat budget `j` is covered by
`(j+1) * stride q` named steps. The stride exceeds every procedure's
syntactic depth, including statements that need no separate flat step.
These are proof bounds. Tests use much smaller budgets.

`Flat.safeEntry` excludes model faults under typed replies for the
single i32 argument and i32 result interface. [Verified.loopBuild](../verifier/Verifier/NamedTarget.lean)
transfers protocol executions to that same image.

## Decoded file execution

For a successful `Machine.checked` build with an `i32 -> i32` entry,
[IR.checked](Compiler/IRAgreement.lean) proves that a complete event
list and result occur at the input machine exactly when they occur in
the interpreter reading the returned text. This quantifies over every
32-bit argument, event list and result word. Each side may need a
different amount of fuel. The entry symbol is supplied by the linker.
`IR.replay` proves equality with flat execution at identical fuel for
non-void entries, including all possible reply words, faults and timeouts.
`IR.Certified.safe` excludes faults for the stream entry under typed replies.

[IRReader](Compiler/IRReader.lean) parses the file independently of the
two printers. It reads function signatures, stack declarations, labels,
loads and stores, immediate operands, calls, returns and the 15 scalar
opcodes. The fixed prelude and private decimal helper must match exactly.
The service declarations must decode to the reviewed runtime interface.
The function reader supports the quoted names used for ML primes and
leading digits. It rejects collisions with runtime symbols.

[IRValidation](Compiler/IRValidation.lean) checks that each temporary
is available and has the expected width. A temporary cannot cross a
label. The same rule applies across stores. [IRSafety](Compiler/IRSafety.lean)
proves that each use has a unique earlier definition in its segment.
This is a sufficient local discipline for this generator. General LLVM
has a [dominance requirement](https://llvm.org/docs/LangRef.html#well-formedness).

[IRRegion](Compiler/IRRegion.lean) proves execution from one label to
another with a partial frame, symbolic service requests and a write
set. A checked region preserves every unlisted slot and leaves enough
fuel for an arbitrary continuation. Regions compose at a shared label.
[Reader induction](../docs/byte-scans.md#checking-a-decoded-file) uses
these facts directly on a decoded module.

[IRProjection](Compiler/IRProjection.lean) separately constructs instruction
data from the selected module. Validation compares the entire decoded
module with this projection. Signed and unsigned 32-bit values share a
bit pattern. Void calls define no register. Non-void procedures cannot
read an erased result. [IRExecution](Compiler/IRExecution.lean) runs
the decoded data with finite private frames and explicit service events.
The [dependency audit](../verifier/Tests/Axioms.lean) checks that this
runner uses neither the original evaluators nor their opcode printers.

The fragment uses unflagged integer arithmetic and rejects overflow
promises such as `nsw`. See the [LLVM add instruction](https://llvm.org/docs/LangRef.html#add-instruction).
`IR.defined` assumes ordinary typed operands. The model has no poison or
undef values, physical addresses, stack limit or pointer provenance. The
proof does not establish agreement with LLVM's parser or semantics, with
Clang optimizations or with a linked binary. A changed valid instruction
can still decode. It has to agree with the selected program to pass the
checked build.

[Modules](Compiler/Modules.lean) proves that independently generated
caller and writer definitions agree with whole-program generation.
The [workflow](../docs/stream-copy.md#separate-builds) checks both IR
files. The current signature is `i64 -> i64 -> i32`. LLVM block
semantics, ABI preservation, object identity and runtime conformance
need separate proofs.

Clang and the LLVM backend are outside the initial verification boundary.
See the [logical API design](../docs/logical-apis.md).

See the [compiler handoff](../docs/deepseek-plan.md#g5-generate-the-executable-from-the-checked-input)
for the remaining preservation work.
