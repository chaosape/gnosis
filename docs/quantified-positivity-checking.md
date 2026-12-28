# Exact quantified positivity checking

`Induction.Check` provides an executable signed-variance test for every
`Binding.Formula` constructor. Unlike the legacy source grammar, this syntax
already includes object predicate quantification and permits general signed
local recursive operators. The checker adds no parser or inference rule.

`checkVarianceExact` proves that acceptance is equivalent to the existing
`Variance mask sign formula` judgment. `checkVarianceRejected` proves that
rejection means no such certificate exists. This is exactness for the stated
syntactic occurrence criterion, not a decision procedure for semantic
monotonicity. A semantically constant expression can still contain forbidden
syntactic occurrences.

The mask identifies recursive slots; captured slots are inactive. Implication
reverses polarity in its domain. Every predicate binder extends the mask with
one inactive slot and shifts the preceding mask. Thus a bound predicate may
occur negatively without concealing a negative use of an outer recursive
predicate. Term substitution leaves the check unchanged.

`Induction.Family.Check` checks every equation of a finite heterogeneous family.
Its `compile` returns the existing impredicative encoding precisely when the
family has the existing positivity certificate. Both predicate and ordinary
captures are retained. This interface accepts direct quantified bodies, while
`Induction.Source` accepts the older Template/Definition source language.
Every positive old source System also passes the new direct family check after
source elaboration.

`compiledFold`, `compiledUnfold` and `compiledInduction` are cut-free derived
rules for the actual returned formulas. Their hypotheses include the compiler
success equation. Induction retains the existing reusable-prefix condition
and closure obligations for every component. Principal and commuting cuts
remain cases of the checked quantified core theorem; no new cut reduction is
assumed. `compiledLeastness` proves that the returned family denotes the least
prefixed family in the supported resource models, under the explicit legal
mixed-environment hypothesis.

The tests include shadowed predicate binders, accepted double-negative local
self-recursion, negative captured parameters, a rejected negative recursive
occurrence under a predicate binder, and rejection in a later family equation.
They also compose fold and unfold with checked cut elimination, exercise all
term/nominal/predicate binders together, and compare both compiler routes on
arbitrary finite signed source towers.

There are five modules, 45 individually printed and bounded declarations and
14 regression examples. Checker and compiler code have no axioms; exactness
uses `propext`, and the largest proof and semantic bounds are `propext` and
`Quot.sound`. Dependency-graph checks keep acceptance independent of object
proofs and resource interpretations, and derived rules independent of resource
semantics and legacy cut. This checking increment does not itself establish semantic completeness,
termination of every reduction sequence or an executable cut elimination procedure. The subsequent
[combined algebraic layer](combined-algebraic-completeness.md) now establishes
completeness for the entire encoded judgment in its stated model class.

## Verification

From the repository root, `lake clean` followed by `lake build` passed all
1,394 jobs. The final `make check` passed the ASCII scan, full build, regression
proofs, CLI tests, individual axiom bounds and transitive dependency audits.
Warnings remained enabled and were treated as errors. No proof placeholder,
project axiom or unchecked proof shortcut was introduced.
