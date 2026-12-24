# Supported higher-order nominal models

The full function-space obstruction now has a checked mitigation. Lucifer
interprets all simple types in nominal sets whose arrow values are finitely
supported functions. This interpretation is separate from the earlier full
function-space semantics; both model classes remain available.

## Checked construction

`Nominal.Sets.Permutation` defines finite permutations as bijections of names
with finite moved support. Equality is extensional. Actions satisfy identity
and composition laws for those permutations, so different swap presentations
cannot give different identities. `Space` requires every element to have a
finite support. Support need not be minimal or algorithmically computed.

`Space.arrow X Y` contains exactly the finitely supported functions from X
to Y, with conjugation action. It contains functions with nonempty support,
such as a function constantly returning one captured name. Restricting arrows
to equivariant functions would wrongly exclude these closures. Application,
composition, pairing, currying and uncurrying are checked. The old even-name
predicate has no representation in the new supported arrow domain.

`HigherOrder.Nominal` interprets the existing polymorphic signatures and
simply typed lambda terms in these spaces. Evaluation has checked renaming,
substitution, beta/eta conversion and finite-support laws. A concrete model
for every signature interprets base and constructor types as names and
arrows as supported functions. Constants may carry nonempty support.

`HigherOrder.Nominal.Quantified` checks every existing quantified linear
inference rule against this interpretation. Quantifiers range over all
supported values of the selected type, including supported functions.
The existing syntactic cut-admissibility and cut-elimination proofs apply
unchanged because no inference rule changes. Name/token models refute
copying, discarding and unrestricted promotion, including quantified cases.
This establishes soundness for the new model class. A checked additive
distribution separation proves that both this model class and the narrower
supported-observation subclass remain semantically incomplete. Indexed
linear algebras are still needed for the existing completeness theorem.

## Freshness and ordered histories

`Fresh X a x` means that some finite support of x excludes a. Lean proves
cofinite availability, equivariance, product freshness and preservation
through application. On names this is exactly inequality. Equality and
freshness themselves are supported operations on higher-order values.

For arbitrary history substitution, `ParameterModel` requires one finite
parameter set supporting every signature constant. This is a model law
with concrete inhabitants, not an axiom or a finite-support theorem assumed
for all functions. The weaker term model still permits separately supported
constants. A fresh declaration must avoid the signature parameters as well
as the preceding environment. Under those conditions, evaluation cannot
introduce that name. Constants with an unbounded union of supports would
otherwise invalidate this uniform history argument.

`HigherOrder.Nominal.Scoped.History` is a syntactic declaration order shared
by the entire prospective linear context. Legal maps preserve fresh entries
and may assign arbitrary lambda terms to ordinary entries. Later ordinary
variables can denote earlier names. Lean checks preservation of legal
environments under these maps and soundness of the syntactic `Apart`
judgment, including higher-order values. Concrete inhabited histories refute
self-freshness. These side judgments now support the [combined linear calculus](higher-order-nominal-logic.md).

`HigherOrder.Nominal.Equational` now adds reusable typed equality and freshness
facts for these histories. Equality includes beta/eta conversion and rewriting
in any well-typed lambda term context. Lean checks assumption replacement,
side-theory cut, legal substitution, semantic soundness and consistency.
With no assumptions, provable equality is exactly beta/eta conversion.
Worlds combine a history with facts; world maps transport proofs of every
fact and preserve legal environments. Adding and discharging proved facts
are checked operations. The combined linear cut theorem is proved separately from this side-theory result.

## Resources and generic quantification

`ResourceAction` extends an existing resource model with a coherent finite
permutation action on resources, equivariant joins and equivariant
discardability. Stable, supported resource predicates form a nominal space
of assertions. Tensor, residual, additives, bang, universal, existential and
cofinite quantification are supported operations on assertions. In particular,
bang equivariance is proved from its definition as the union of persistent
subpredicates; it is not an extra model law.

Cofinite quantification can be tested at a name outside a support of the
predicate after fixing its resource. Both the formula parameters and the
resource can contribute support. There is no formula-local renaming of a
shared resource. The existing name-bag PCM now has a finite-permutation
action and a supported ownership observation. Observing n means owning
exactly one token named n. Its no-copy and no-discard countermodels are checked.

`SupportedInterpretation.formula` interprets all existing higher-order
quantified formulas as supported maps from one environment to assertions.
Its pointwise interpretation agrees with the checked resource semantics.
Soundness and joint equivariance in environments and resources follow.
A concrete instance connects higher-order name terms to name-bag ownership.

## Boundary of the result

The [combined higher-order nominal calculus](higher-order-nominal-logic.md)
now has checked inference rules, full equality transport, synchronized generic
blocks, soundness, cut elimination and consistency. Its supported formula
interpretation includes typed equality, freshness and cofinite quantification.
A cofinite semantic operation alone is not used as an inference rule.

Impredicative formula/predicate binding, inductive definitions inside general
formulas, and completeness for the final combined calculus remain open.
The parser and other toolkit components remain outside this increment.

## Verification and trust

The root build imports these modules. Regression tests exercise captured
names, beta/eta interpretation, name-bag ownership, higher-order freshness,
legal later aliasing and negative linear sequents. Axiom audits print and
enforce bounds for every public definition and theorem introduced here.
Dependencies are Lean's `propext`, `Quot.sound` and, in some bag-model support and
existing conversion results, `Classical.choice`. There are no project
axioms, admitted proofs or disabled warnings.

Validation passed: `lake clean`, clean `lake build` (528 jobs), and root
`make check`. The increment adds 46 regression examples and printed/enforced
dependency bounds for 283 public declarations. Proof and runtime regressions,
certificate CLI tests and ASCII checks pass with warnings treated as errors.
This records validation of the original semantic increment. See the
combined-calculus documentation for the subsequent inference and cut results.
