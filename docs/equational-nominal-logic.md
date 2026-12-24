# Equality and freshness inside nominal linear formulas

`Lucifer.Nominal.Equational` integrates typed equality rewriting and
freshness-constraint reasoning with every first-order linear connective,
ordinary quantifier and generic binder. Lean checks soundness, cut
admissibility, cut elimination, consistency and conservativity over the
synchronized test-free calculus. General formula transport along equality
is a derived cut-free theorem. It is not a semantic-validity rule.

This closes the equality/constraint gap identified by the earlier
[scoped test calculus](scoped-nominal-logic.md). It does not complete the
higher-order, predicate-binding, nominal-set and inductive integration
required for the full Lucifer logic.

## Shared worlds and resource use

A world consists of an ordered declaration history and a finite list of
reusable equality/freshness facts. A sequent records that world, a linear
context, and a conclusion. Every tensor split shares the world; the split
still partitions the linear context with multiplicity preserved.

The side theory is an explicit inductive syntax. Its rules are hypotheses,
equality reflexivity, symmetry, transitivity and function congruence,
history-derived freshness, and transport of freshness along equality in
both arguments. Assumption replacement and cut are proved by induction.
Neither cut nor semantic entailment is a constructor of this side theory.
An empty theory proves only syntactically reflexive equalities. It cannot
prove self-freshness in a legal ordered history.

A linear test has an explicit left rule. Consuming `equal(t,u)` makes that
fact available in the premise's reusable theory. Consuming `fresh(a,t)`
works the same way. Right introduction requires both a derivation of the
fact in the side theory and a proof of `one` using the entire displayed
linear context. Tests therefore do not make other resources discardable.
For example, `token |- equal(t,t)` and
`equal(t,t), token |- token ** token` are refuted.

Atomic congruence changes the arguments of one predicate occurrence using
pointwise equality in the side theory. It retains that occurrence exactly
once. A side theory that derives self-freshness permits falsity elimination.
Thus `fresh(a,a) |- C` and `equal(a,t), fresh(a,t) |- C` now have cut-free
proofs. These are derived uses of the side-theory and test-left rules.

Reusable facts are not ordinary terms and are not extra linear resources.
They do not provide a way to create predicate resources. No garbage
collection, ownership type system or program-specific rule is involved.

## Substitution and scope

`World.Map` combines a legal ordered-history map with a proof that each
source fact transports to a target fact derivation. It does not equate
semantic validity with syntactic admissibility. Identity, composition,
ordinary instantiation, both kinds of weakening and lifting, adding a fact,
and discharging a proved fact are defined and checked.

Ordinary binders weaken the side theory and introduce an arbitrary value.
Generic binders weaken the side theory and introduce a fresh name. An
ordinary variable introduced later may still denote an earlier nominal
name. Adding equality facts does not turn a prohibited earlier-capture
substitution into a legal history map.

The semantics of a world requires a legal history environment satisfying
all its side facts. `World.legalMap` proves preservation of these conditions.
A world with no side facts has a concrete legal environment in the finite
bag model for every ordered history. An inconsistent world is allowed as
an intermediate proof state; its lack of models justifies falsity
elimination, not an unconditional consistency assumption.

## General equality transport

`formulaCongruence` proves that pointwise equality between two typed
substitutions transports any formula from one instance to the other without
cut. Its induction handles atoms, equality and freshness tests, all
multiplicatives and additives, bang, ordinary quantifiers and `nabla`.
Implication uses the reverse equality direction in its antecedent. Binder
cases lift the equality evidence into the appropriate extended world.

`equalityTransport` consequently proves:

```
equal(t,u), A[t/x] |- A[u/x]
```

for every intrinsically typed formula template. Equality symmetry and
transitivity also have cut-free derivations. The proof does not merely
establish semantic validity of these sequents. The prior scoped calculus
is proved strictly weaker using its existing underivability theorems.

## Cut reductions and conservativity

The producer invariant ranges over legal world maps. For a principal test
cut, the producer exposes a derivation of its fact and a resource proof of
`one`. The consumer's assumed fact is discharged using a world map backed
by that derivation. The producer's smaller proof of `one` accounts for its
remaining linear context.

A side cut commutes through test-left by extending the shared side theory
in both premises. This extension changes no term indices or linear
resources. Atomic principal cuts use `convertAtom`, an independently proved
transport of a derivation's atomic conclusion; it introduces no cut.
Promoted multicut transports its producer under the same side-theory
extension and restores all unaffected resource occurrences.

Ordinary and generic cuts retain the earlier scope discipline. Simultaneous
generic opening shares one name across selected assumptions, and empty
block-left discharges an unused fresh scope. No arbitrary term is
substituted for a fresh declaration. The cut proof imports syntactic
transport and atomic congruence, not semantic soundness.

The old projection replacing every test by `one` cannot justify constraint
elimination. Conservativity instead uses `TestFree`: absence of tests at
every formula depth. Cut-free derivations of test-free sequents cannot use
test-left or test introduction. Starting with an empty side theory, ordinary
and generic binders keep it empty; atomic equality then reduces to literal
term equality, and inconsistency is impossible. This gives projection to
the synchronized calculus. The reverse embedding is also checked.

`cofiniteResourceIncomplete` also proves that equality integration does not
make pointwise cofinite resource semantics complete. Additive distributivity
is valid in that class and still underivable by conservativity and the
existing finite algebra countermodel. A complete class must permit the
required nondistributive additive interpretations.

These are proofs in `Prop`. Executable certificates and normalization for
the new calculus remain unfinished, and the specification parser is deferred.

## Checked intermediate fragment

`Lucifer.Nominal.Constraints` records the earlier step of adding explicit
self-freshness, history/equality and equality/freshness contradictions to
the scoped calculus. Its own soundness, cut elimination and test-free
conservativity are checked. The equational calculus adds the reusable side
theory and general rewriting; it is the stronger integration target.

The standalone side theory lives in `Constraints.Theory` and
`Constraints.TheorySoundness`. Its proved assumption-replacement theorem is
used by world maps. The intermediate contradiction calculus's cut theorem
is not assumed by the equational cut theorem.

## Higher-order integration obstacle

The existing higher-order term semantics interprets arrows as full function
spaces. The intended nominal interpretation must account for finite support
of higher-order values. These requirements cannot simply be imposed together
with the usual pointwise action on all predicate functions.

`FunctionSupport.fullFunctionSpaceNotFinite` proves a concrete obstruction.
The predicate selecting even natural-number names has no finite
transposition support. Given any finite exception list, an even name and
an odd name above its maximum can be swapped, changing the predicate while
fixing that list. Therefore not every function `Name -> Prop` has finite
support. This concerns unrestricted semantic values, not just definable
lambda terms, and does not invalidate the existing higher-order soundness
theorem for its stated model class.

`SupportedPredicate` provides a smaller semantic domain with explicit
support certificates. Constants, name equality, conjunction, disjunction
and negation inhabit it, and cofinite truth agrees with evaluation at a
fresh name. The even-name function is proved unrepresentable there.
This is a predicate-domain construction, not a model of all simple types.

The [supported higher-order model](nominal-higher-order-model.md) now extends
this mitigation to all simple types, abstraction, substitution and beta/eta
conversion. It adds coherent finite permutations, supported resource
observations, higher-order histories and an equational side theory with cut
and soundness. The [combined higher-order nominal judgment](higher-order-nominal-logic.md)
now has checked soundness, cut elimination, equality transport and
propositional conservativity. Predicate binding, inductive binders and
completeness for the full logic remain open.

## Verification

The new modules are in [Constraints](../lucifer/Lucifer/Nominal/Constraints/Metatheory.lean)
and [Equational](../lucifer/Lucifer/Nominal/Equational/Metatheory.lean).
The principal [equality theorem](../lucifer/Lucifer/Nominal/Equational/Congruence.lean),
[cut proof](../lucifer/Lucifer/Nominal/Equational/Cut.lean),
[soundness proof](../lucifer/Lucifer/Nominal/Equational/Soundness.lean),
[conservativity proof](../lucifer/Lucifer/Nominal/Equational/Embedding.lean)
and [function-space counterexample](../lucifer/Lucifer/Nominal/FunctionSupport.lean)
are separate.

The regression suite adds 41 examples covering the intermediate fragment,
general equality transport, principal and commuting cuts, promoted multicut,
freshness contradictions, legal aliasing, strict resource countermodels,
conservativity and the support obstruction. The axiom audit prints and
checks 239 additional public declarations. Their dependencies are bounded
by `propext`, `Classical.choice` and `Quot.sound`, with tighter bounds for
the declarations that use fewer axioms. No project axioms or proof
placeholders are present.

Validation passed: `lake clean`, a clean `lake build` (476 jobs), and root
`make check` with proof regressions, runtime/CLI tests, ASCII validation and
enforced axiom bounds. No warnings or errors were reported.
