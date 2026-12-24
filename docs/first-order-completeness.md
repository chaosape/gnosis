# First-order completeness for indexed linear algebras

For every typed first-order sequent, the following conditions are equivalent:
it holds in every term-indexed linear hyperdoctrine, it has a derivation
with cut available, and it has a cut-free derivation. The result covers
open sort contexts, functions, predicates, both term quantifiers,
multiplicatives, additives and the exponential. It concerns the first-order
calculus; completeness for inductive definitions and nominal prefixes is open.

## The model class

A fiber is a bounded commutative residuated lattice with the linear
exponential, one per typed variable context. Substituting terms maps the
source fiber into the target fiber, preserving the order, constants and
all propositional operations. Identity and composition agree with those
of typed substitutions. A predicate symbol denotes an element for each
well-typed tuple of arguments. Its interpretation commutes with substitution.
The first-order interpretation uses this predicate valuation; the existing
propositional algebra record also has a place for propositional atoms.

Let w be the map that weakens into an extra variable of sort s. The
quantifiers are specified by two adjunctions, for fiber elements x and y
of the appropriate types.

```text
w(x) <= y   iff   x <= all(s, y)
ex(s, y) <= x   iff   y <= w(x)
```

Both quantifiers commute with substitution lifted under the binder. These
are the Beck-Chevalley laws for variable projections. The model fields
specify operations on algebra elements. The class requires neither arbitrary
infinite lattice operations nor a relation on proof objects.
[Model definition](../lucifer/Lucifer/FirstOrder/Indexed/Model.lean).

## The proof

Soundness proceeds by induction over the existing sequent calculus. For a
witness term, instantiating after weakening is the identity. Applying this
retraction to the quantifier adjunctions gives universal elimination and
existential introduction. For existential left, residuation moves the shared
linear context into the conclusion, where the existential adjunction applies.
[Soundness](../lucifer/Lucifer/FirstOrder/Indexed/Soundness.lean).

The canonical fiber identifies formulas in one variable context when they
entail one another. Reindexing acts on classes by typed formula substitution.
On representatives, the eigenvariable and instantiation rules prove the
adjunctions. Substitution through a quantifier gives Beck-Chevalley. Every
formula then denotes its own class. The tensor of the entire linear context,
including repeated assumptions, denotes the corresponding context element.
Validity in this one model gives a proof; the syntactic cut-elimination
theorem gives a cut-free proof. The canonical model also refutes each
underivable sequent. This construction supplies no decision procedure.
[Canonical model](../lucifer/Lucifer/FirstOrder/Indexed/Canonical.lean),
[truth and completeness](../lucifer/Lucifer/FirstOrder/Indexed/Completeness.lean).

## Relationship to resources

Every existing first-order resource model yields an indexed algebra.
An element of a fiber assigns a stable resource predicate to each typed
environment. Reindexing precomposes that assignment with environment
substitution. The adjoints quantify over all values of the new variable
at a fixed resource. Lean checks agreement for formulas, contexts and
sequents, including the exponential.
[Resource embedding](../lucifer/Lucifer/FirstOrder/Indexed/Resource.lean).

Pointwise intersection distributes over union in these resource models.
A constant indexed algebra based on the six-element diamond refutes the
corresponding first-order sequent. Consequently completeness for the
existing resource class is false. The finite-bag model gives a different
test: a singleton can witness an existential over names and still fail the
universal at the same resource.
[Separation](../lucifer/Lucifer/FirstOrder/Indexed/Separation.lean),
[regressions](../lucifer/Tests/Regression.lean).
