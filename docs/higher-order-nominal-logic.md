# Higher-order nominal equational linear logic

The combined calculus is implemented in
`Lucifer.HigherOrder.Nominal.Equational`. It has explicit inference rules,
cut-free derivations, legal substitution, semantic soundness, cut
admissibility, cut elimination and consistency. These are checked Lean
results. Inductive formula binders and impredicative predicate binding are
not yet rules of this calculus.

## Syntax and worlds

`Scoped.Formula` has named, typed predicate symbols applied to vectors of
simply typed lambda terms. It includes `one`, `top`, `zero`, `A ** B`,
`A -o B`, `A & B`, `A + B`, `!A`, `all`, `ex`, `nabla`, typed equality and
freshness. Parametric type constructors and explicitly instantiated
polymorphic constants come from the existing higher-order term signature.
Ordinary quantification ranges over every simple type, including arrows.
A list of designated nominal types determines where `nabla` is permitted.
Nominal types are not tied to allocation addresses.

A world contains one ordered history and reusable equality/freshness facts.
The history is shared by every assumption and every resource split in the
sequent. A fresh entry is fresh for preceding values and signature
parameters. A later ordinary variable can denote that earlier name.
`noFreshForLater` refutes the contrary rule. Histories have legal inhabitants
for every signature and every list of designated nominal types in the
concrete name model.

Linear contexts are lists with an explicit permutation rule. Exchange
preserves multiplicity. It does not identify two occurrences of the same
formula. Predicate symbols have a name as well as an arity and argument
types; equal arities alone do not identify predicates.

Atoms retain raw intrinsically typed terms. Atomic congruence uses the
world's equational theory, which includes explicit beta/eta conversion and
term-context rewriting. This differs from the earlier quantified calculus's
quotient representation of atomic observations. Propositional conservativity
is proved; a general equivalence with that earlier quantified representation
has not been proved.

## Rules and resource use

The multiplicative, additive, exponential and ordinary quantifier rules
retain their established linear context discipline. Promotion requires a
context consisting entirely of bang formulas. Equality and freshness right
rules also require a proof that the current context derives `one`; a true
test cannot dispose of an unrelated resource.

A test on the left may add its fact to the reusable side theory. Atomic
congruence transports an atom using pointwise equality of its arguments.
Contradictory equality/freshness facts permit elimination. General equality
transport is derived for every formula constructor, including lambda-valued
arguments and formulas containing binders. It is not an added axiom:

```text
t = u, A[t] |- A[u]
```

Generic right and left open a fresh history entry. A synchronized rule opens
both a selected assumption and the generic conclusion with that same name.
Finite block rules open several generic assumptions together, retaining each
linear occurrence. The empty block permits discharge of an unused fresh
scope. In particular:

```text
nabla x. A(x), nabla x. B(x) |- nabla x. (A(x) ** B(x))
```

The proof fixes the resource split before selecting a common fresh name.
It does not move independently chosen names across a split. In
`nabla x. P(x,x)`, both arguments refer to the same opened name.

## Cut proof

`cutAdmissible` composes cut-free proofs of `V |- A` and `A, D |- C` into
a cut-free proof of `V ++ D |- C`. `cutElimination` removes arbitrary cuts
without changing the world, assumptions or conclusion.

The proof strengthens the usual producer/consumer induction with legal
world substitution and simultaneous cuts against promoted assumptions.
Ordinary quantifier principal cases instantiate an eigenvariable by the
producer's well-typed term. Generic cases use synchronized blocks and
empty-block scope discharge. The reductions for test cuts discharge a
proved side fact; atomic cuts compose congruences. Commuting cases preserve
context permutations and all resource multiplicities.

Porting the first-order proof exposed an inhabitance assumption in its
bang-stripping helper: it used a closed constant to retract weakening.
Higher-order signatures need not have a closed term at every type. The
combined proof instead restores the extra stripped bang assumptions by
admissible structural weakening. It neither adds constants nor assumes
inhabitance of all syntactic types.

`TermCongruence.termSubstitution` handles equality beneath lambda binders
by induction on the source variable context, abstraction of the remaining
body, application congruence and beta conversion. It does not add an
unjustified rule lifting arbitrary side assumptions beneath a lambda.

## Models and separation results

`Scoped.Model` combines supported nominal term domains with a resource PCM,
discardability, and stable interpretations of typed predicates. Equality
and freshness tests hold only on discardable resources. Tensor uses PCM
composition; implication is its residual. Ordinary quantifiers range over
the supported simple-type carriers, and `nabla` uses cofinite name extension.

`Scoped.SupportedModel` further supplies a coherent finite-permutation
action on resources and supported predicate observations. Every formula
then denotes a supported map from a shared environment to resource
assertions. Interpretation agrees with the general semantics. After fixing
an environment and resource, `nablaFreshWitness` gives a finite exclusion
set outside which any name decides the generic formula. Resource support
is part of this exclusion set.

The token model refutes copying, discarding, arbitrary promotion, unpaid
equality and self-freshness. The name-bag model supplies nonconstant
ownership observations, including observations of lambda-valued arguments.
`noBangFromWith` preserves the regression `one & p |- !p`: it remains
underivable in the combined calculus. The supported budget model also
refutes this sequent and `one & p |- p ** p` directly: one disposable token
satisfies the premise but cannot be copied. This keeps the distinction
between discardability and reusability in the new model class.

A cut-free test-free projection and a propositional embedding prove
`propositionalConservative`. Consequently additive distributivity still
separates pointwise resource semantics from derivability.
`cofiniteResourceIncomplete` and `supportedResourceIncomplete` prove that
neither resource class is complete. This is a limitation of those model
classes, not a claim that no suitable algebraic completeness theorem can
exist. Such a theorem for the combined calculus remains open.

## Verification and remaining work

The root library imports the combined modules. The regression suite checks
mixed quantified, nominal and equational derivations, simultaneous generic
blocks, lambda capture, function-valued ownership and the invalid sequents
above. Axiom audits print dependencies and enforce bounds for all public
definitions and theorems added with this increment.

Cut admissibility, cut elimination and propositional conservativity depend
on `propext`, `Quot.sound` and `Classical.choice`. The cut proof uses classical
equality decisions when filtering promoted assumptions. Soundness and
Leibniz transport use `propext` and `Quot.sound`. Concrete bag models and some
countermodel transports also use `Classical.choice`. There are no project
axioms or admitted proofs.

[Supported least fixed points](supported-fixed-points.md) now supply a
semantic foundation for positive definitions. The later
[typed predicate foundation](predicate-induction-foundation.md) adds
capture-avoiding predicate substitution, cut-free functorial transport,
sound invariant obligations and finite principal reductions. It does not
yet supply unrestricted inductive rules or their cut theorem.
The remaining logic work includes inductive formula binding, predicate
binding/substitution, complete beta/eta automation and an appropriate
combined completeness theorem. Executable certificates for this combined
judgment are also unfinished. The specification parser remains deferred.

Validation for this increment passed: `lake clean`, a clean `lake build`
(572 jobs), and root `make check`. The increment adds 44 regression examples
and printed/enforced dependency bounds for 237 public declarations across
22 modules. Proof/runtime regressions, CLI tests, ASCII validation and the
axiom audit passed with warnings treated as errors. These checks establish
the results above, not the unfinished induction or predicate-binding rules.
