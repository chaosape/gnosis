# Language

Planned SML-inspired language with Hindley-Milner inference, recursion, references
and explicit memory management. Its operational semantics will be defined inside
the logic using the proposed common execution and logical API framework. Lean will
justify that framework's interpretation and adequacy; there will not be a second
authoritative language semantics defined directly in Lean.

The programming language's type system remains independent of linear ownership
in specifications. No programming-language semantics is implemented yet. See the
[architecture](../docs/architecture.md) and [logical API design](../docs/logical-apis.md).
