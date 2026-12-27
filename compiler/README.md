# Compiler

Planned semantics-preserving compiler from the Gnosis language to LLVM IR.
The source semantics will be defined inside the logic and interpreted through
Lean-justified generic machinery. Typed logical API invocations will lower to runtime entry points
through a specified ABI, including asynchronous completion and ownership transfer.
Compiler preservation and runtime conformance are separate proof obligations.

Clang and the LLVM backend are outside the initial verification boundary. No
compiler is implemented yet. See the [logical API design](../docs/logical-apis.md).
