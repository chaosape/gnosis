# Language

Planned SML-inspired language with Hindley-Milner inference, recursion,
references and explicit memory management. Its authoritative abstract
semantics is intended to live inside SL using the common execution and
logical API framework.

The present implementation is an initial typed imperative fragment. It has an
executable type checker, a typed `randomSum` AST and a scripted interpreter.
`Language.Operational` models external API transitions and constructs `ApiTrace`
proofs for recorded runs. [API adequacy](../docs/api-adequacy.md) proves
that these steps and traces agree with the SL library from good states.
The interpreter uses a deterministic script. Every
event record uses the proof-producing transition checker. `runWithFuelHistory`
returns the resulting checked history, and `runWithFuel_apiTrace` proves that
the recorded events trace from the initial API state to the returned final
state. This also holds for a failed run that already performed effects.
`ApiCorrespondence.runWithFuel_SL` gives the SL trace proof.
`replay_iff` establishes exact executable replay. Program control in
SL and general proofs over all permitted outcomes remain open.

The programming language's type system remains independent of linear ownership
in specifications. See the [architecture](../docs/architecture.md) and
[logical API design](../docs/logical-apis.md).
