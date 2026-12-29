# Compiler

For Linux applications, [the stream workflow](../docs/stream-copy.md)
uses one typed ML-style entry point and a static runtime archive.
The compiler checks the bootstrap entry signature and emits direct
calls for the stream operations declared in Language.

`gnosis-compile IMPLEMENTATION OUTPUT` requires an explicit source.
It checks types and emits textual LLVM IR. Use `gnosis-workflow --build`
to require checked contract evidence before emission.

This lowering has no semantics-preservation theorem. It is not yet the planned
verified compiler from the full Gnosis language. The source semantics must first
be defined in SL, and each lowering step must then be related to it. Typed
logical API invocations still need an ABI model, runtime entry points and full
ownership transfer semantics. Compiler preservation and runtime conformance are
separate proof obligations.

Clang and the LLVM backend are outside the initial verification boundary.
See the [logical API design](../docs/logical-apis.md).

See the [compiler handoff](../docs/deepseek-plan.md#g5-generate-the-executable-from-the-checked-input)
for the remaining preservation work.
