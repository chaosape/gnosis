# Logic

This component contains Gnosis's deeply embedded logical calculi, models,
metatheory and checked certificate machinery in Lean 4. The public Lean
namespace is `Logic`. Import `Logic` for the public library, or a narrower
`Logic.*` module to preserve dependency boundaries.

Run commands from the repository root:

```sh
make logic       # build the Lean library and certificate checker
make check       # ASCII, build, regressions, CLI checks and axiom audit
lake build       # build with the pinned Lean toolchain
lake exe logic-check --help
```

`Logic.lean` is the entry module, `Logic/` holds the source modules,
`Tests/` holds regressions and dependency audits, and `Examples/` holds
certificate fixtures. The interactive prover lives in the planned `prover/`
component. Reusable application theories and APIs will live in `libraries/`.

The [context investigation](../docs/context-shape.md) includes the checked
[height theorem](../docs/two-level-logic.md#first-reference-theorem),
quantified frame equivalence and an independent abstract transition study.
See the [active roadmap](../docs/roadmap.md) and
[proof record](../docs/logic-milestones.md) for priorities and checked scope.
The specification parser remains deferred.
