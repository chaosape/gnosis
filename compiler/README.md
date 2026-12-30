# Compiler

For Linux applications, [the stream workflow](../docs/stream-copy.md)
uses one typed ML-style entry point and a static runtime archive.
The compiler checks the bootstrap entry signature and emits direct
calls for the stream operations declared in Language.

`gnosis-compile IMPLEMENTATION OUTPUT` requires an explicit source.
It checks types and emits textual LLVM IR. Use `gnosis-workflow --build`
to require checked contract evidence before emission.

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
