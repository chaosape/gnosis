# Compiler

For Linux applications, [the stream workflow](../docs/stream-copy.md)
uses one typed ML-style entry point and a static runtime archive.
The compiler checks the bootstrap entry signature and emits direct
calls for the stream operations declared in Language.

`gnosis-compile IMPLEMENTATION OUTPUT` requires an explicit source.
It checks types and emits textual LLVM IR. Use `gnosis-workflow --build`
to require checked contract evidence before emission.

Both commands compile the temporary IR with Clang before publishing it.
Set CLANG to the compiler executable or use the Clang bundled with Lean.
An error leaves the previous artifact in place. Parameters use numeric
slots and primed function names use LLVM quoting. This catches malformed
modules without establishing preservation of source behavior.

Legacy bytesDrop uses the smaller of the requested count and the byte
length before advancing the pointer. A negative count is a source fault
and triggers a native trap. Exact failure behavior across these layers
remains unproved.

[Dispatch.execution](Compiler/Dispatch.lean) proves the first lowering pass.
For every program passing the source checker, erase callee bodies and
formal names from call sites and look up each function by symbol.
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

The LLVM printer currently works from the structured model. The new
block evaluator is independent of printed text. Connecting LLVM loads,
stores, temporaries and branch targets to it remains open.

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
