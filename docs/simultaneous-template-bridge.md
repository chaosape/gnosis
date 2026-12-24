# Predicate templates over the simultaneous kernel

`HigherOrder.Nominal.Inductive.Mutual.Template` instantiates the existing
explicit predicate-template syntax with arbitrary formulas of the simultaneous
kernel. Parameters may now be family calls or dependent nested block solutions.
Every old template constructor is covered, including implication, term and
nominal binders, and parameterized local fixed points.

This closes the restriction that template parameters had to be formulas of
the older single-definition kernel. It does not add an object predicate
quantifier. It also does not turn every positive template into a recursive
body of the simultaneous calculus: that primitive body grammar remains
strictly positive.

## Instantiation and proof transport

`instantiate` interprets predicate holes using the supplied formula assignment.
`instantiateBody` interprets a template's local recursive definition as a
singleton family body. Fixed leaves use `Single.embed`. Local recursion stays
separate from external predicate slots, and actual typed term arguments are
substituted at every hole.

Both operations commute with ordinary term substitution and predicate
replacement. `instantiateEmbed` and `instantiateBodyEmbed` show exact syntactic
agreement with old instantiation followed by the checked kernel embedding.
No parser or new implicit binding convention is involved.

`Related` and `BodyRelated` state the required pointwise proof directions.
An implication reverses the relation in its domain. `mapProof` and
`bodyMapProof` construct cut-free derivations preserving one input formula
occurrence. For a local fixed point, the target definition serves as the
source induction invariant; recursive body transport followed by target fold
discharges its induction step.

This is a derived theorem in the simultaneous calculus and uses its established
admissible cut. It does not modify the older cut-independent candidate
transport API. `varianceMap` rechecks the old executable variance test for
these new formula assignments. Double-negative external occurrences can pass
that test even though they cannot be primitive recursive occurrences in a
strictly positive family body.

`congruent` permits equivalent assignments in arbitrary template positions,
including both sides of implication. It therefore allows nested definitions
to be regrouped inside specifications containing local fixed points or
negative occurrences. `applyTemplate` accepts producers and clients containing
cuts, returns cut-free derivability, and retains exactly `G ++ D` as the
combined linear context.

## Independent resource agreement

`singletonLeast` proves equality of a singleton family least fixed point and
its corresponding relation least fixed point by semantic induction in both
directions. It quantifies over arbitrary supported valuations and assumes
operator agreement and monotonicity explicitly.

`embedInterp` proves resource-semantic preservation for every formula of the
older single-definition kernel, including its fixed points. It is not a
syntactic conservativity theorem for the two inductive calculi.

`instantiateInterp` and `instantiateBodyEvaluation` prove agreement with the
pre-existing supported template interpretation at meanings of arbitrary new
formula assignments. `semanticVariance` transports the independent semantic
variance theorem through this agreement. None of these proofs uses object
derivability, candidates, syntactic soundness or cut elimination.

## Validation and remaining work

The bridge has 6 modules, 24 regression examples and 27 explicit declarations
with printed and enforced axiom bounds. The syntactic transport results use
at most `propext` and `Quot.sound`. Five semantic compatibility declarations
also use `Classical.choice`, inherited from the old well-founded semantic
definitions and their existing laws. The dependency path includes
`Kernel.Body.operator`, `Kernel.Formula.meaning._mutual` and `WellFounded.fix`;
no new project axiom is introduced.

Root `make check` passed, including all Lean regressions, certificate CLI
tests, ASCII checks and axiom/dependency audits. `lake clean` followed by
`lake build` also passed all 906 jobs with warnings treated as errors.

Transitive graph audits check that semantic compatibility uses no object
proofs, continuation candidates or cut theorem, and that syntactic transport
uses no resource soundness or resource least fixed points. Regression tests
cover predicate replacement, ordinary substitution, local fixed points with
nested parameters, contravariance, double negation, negative variance rejection,
regrouping and preservation of the resource-discard counterexample.

A recursive-family compiler for arbitrary template expressions, non-strictly
positive recursive bodies, actual predicate quantifiers and their eigenvariable
support discipline remain open. The parser remains deferred.

The subsequent [specification lowering](specification-lowering.md) extension
now compiles the directly supported strictly positive fragment, supplied
positive predicate parameters, and a captured local binder at a singleton
equation's root. It proves source rules and independent least-point semantic
agreement. Arbitrary template recursion remains open; the newer syntactic
obstruction theorem explains why positive variance alone cannot justify a
literal translation into the primitive body grammar.
