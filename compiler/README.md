# Compiler

The current compiler lowers the initial typed imperative AST to textual LLVM IR.
`gnosis-compile` parses and type-checks `.impl` source before lowering it. The
generated `randomSum` target passes the native and scripted integration tests.

This lowering has no semantics-preservation theorem. It is not yet the planned
verified compiler from the full Gnosis language. The source semantics must first
be defined in SL, and each lowering step must then be related to it. Typed
logical API invocations still need an ABI model, runtime entry points and full
ownership transfer semantics. Compiler preservation and runtime conformance are
separate proof obligations.

Clang and the LLVM backend are outside the initial verification boundary.
See the [logical API design](../docs/logical-apis.md).

The [handwritten target](../examples/random-sum/random-sum.ll) and the generated
target are separate. Run `make test-random-sum` and
`make test-random-sum-generated` to test both. The
[compiler handoff](../docs/deepseek-plan.md#g5-generate-the-executable-from-the-checked-input)
describes the remaining preservation work.
