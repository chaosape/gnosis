# Combined algebraic completeness

`PredicateWorld.Binding.Quantified.Algebraic` proves soundness and completeness
for the full combined quantified judgment in an explicitly defined class of
mixed-history linear doctrines. The principal equivalences are:

```text
Valid h g c  iff  Provable h g c
Valid h g c  iff  CutFree h g c
```

These statements quantify over every mixed history and every formula of the
current judgment. They include term and predicate quantifiers, shared generic
blocks, equality/freshness, assumed facts and formula-instance rewriting.
Signed single and simultaneous inductive definitions are encoded formulas in
this same judgment, so the completeness theorem covers them too.

## Model class

`Base` specifies interpretation data, and `Model` gives its algebraic laws.
Neither type refers to logical derivability, cut elimination, soundness or
completeness. A dependency-graph audit checks that separation.

Each mixed history has a bounded commutative residuated lattice with a linear
exponential, using `AlgebraModel`. Tensor is multiplication; linear implication
is its residual; the additives are meet and join. The unit is not required to
be the greatest element. Meet is not required to distribute over join.

Reindexing along the existing syntactic world actions is a linear algebra
homomorphism. It preserves the lattice operations, tensor, residual, units and
exponential, respects identity and composition, and commutes with formula
interpretation. Actions retain the shared order of ordinary variables,
predicates and fresh declarations. No arbitrary assignment to a fresh name is
introduced by the algebraic semantics.

Universal and existential term quantifiers are the right and left adjoints of
ordinary weakening. Predicate quantifiers have the corresponding adjunctions
for predicate weakening. Typed term witnesses and captured formula-valued
predicate witnesses give sections of those weakenings. Beck-Chevalley laws
hold for both kinds of quantifier on every algebra element, not just elements
already interpreted from formulas. Generic binding also commutes with lifted
world actions.

A generic binder is a monotone lax monoidal operation from the fresh-history
fiber to the preceding fiber. Its laws include:

```text
one <= generic(one)
generic(x) ** generic(y) <= generic(x ** y)
generic(x) ** y <= generic(x ** freshWeakening(y))
generic(freshWeakening(y)) <= y
```

The middle laws use one shared fresh-history fiber for all the selected
resources. These laws validate the existing block rules. They do not identify
`nabla` with universal quantification or permit predicate/generic binders to
commute unrestrictedly.

Pure equality/freshness tests are below the unit and below their own box.
They satisfy the separately presented pure equational theory and send its
inconsistent finite assumptions below bottom. Under such a pure prefix,
pointwise equal term maps with identical predicate captures induce ordered
reindexings on every algebra element. Formula rewriting is derived from this
algebraic congruence law using freely assigned parameter histories. In
particular, beta/eta-convertible maps induce equal reindexings on all elements.
There is no semantic equality oracle or assumption of the desired logical
conclusion in these laws.

This is generalized, Henkin-style algebraic semantics. It does not assert
completeness for the earlier full-function-space, pointwise powerset or
finite-support/cofinite resource semantics. Those resource soundness and
least-point theorems remain unchanged. A representation theorem relating all
these algebraic models to nominal sets or resource frames is not established.

## Canonical model and proof dependencies

For each history, the canonical fiber is the quotient of formulas by mutual
full-mode entailment. Its order is singleton-context entailment. Primitive cut
provides transitivity and compatibility; the canonical construction does not
invoke cut elimination. Connectives descend to equivalence classes without
choosing representatives. The derivation transport theorem makes world
reindexing well-defined. Explicit eigenvariable instances establish the four
quantifier adjunctions. The shared generic rules establish the generic laws.
Pure fact and congruence rules establish the pure-theory laws.

`Canonical.model` inhabits the independently defined model class.
`Canonical.truth` identifies each formula's interpretation with its quotient
class. A linear context is interpreted as the class of its tensor, including
the unit for the empty context. `Canonical.reflects` converts validity in this
one model to a derivation of the exact original context. Multiplicities are
preserved.

`completeness` instantiates universal validity with this canonical model. It
uses neither soundness nor cut elimination. Separately, `soundness` checks
every inference rule directly against the algebraic laws, without importing
the canonical construction. Only `valid_iff_cutFree`, in its separate module,
then uses the existing world-indexed reducibility-candidate cut theorem.

`countermodel` and `existsCountermodel` supply a particular algebraic model for
every unprovable sequent. Regression countermodels reject bottom, an arbitrary
universal resource, duplication, discarding and resource promotion from a pure
fact. A non-strict compiled inductive resource also cannot be duplicated. The
canonical empty-history algebra is checked to be nontrivial.

## Induction and source coverage

`Model.familyFixed` proves the positive encoded family's unfolding equation in
each algebraic model. `Model.familyLeast` proves leastness against every
formula-denoted invariant family whose closure inequalities hold in that same
model. Its hypothesis does not require closure in all models or an object
proof of closure. This theorem does not claim leastness against arbitrary
external powerset invariants or arbitrary extra elements without a formula
representation.

`sideCompleteness` handles an explicit pure fact prefix while retaining the
linear context. `sourceCompleteness` covers the original Template/Definition
specifications after total deep elaboration. Source positivity continues to
control the available fold/unfold rules. Source specification constructors
were moved into the syntactic family module so these results need no import
of the resource-meaning comparison.

Opaque fixed leaves remain generators of the primitive judgment, except for
its units and pure tests. The earlier deep embedding and source elaborator
expand legacy compounds and fixed points, leaving only atoms, units and tests.
Thus combined specifications use the actual connective and quantifier
operations, rather than relying on extra axioms for opaque compound leaves.
Completeness of the combined encoding is not reverse proof transport to the
old primitive positive calculus; full conservativity remains a separate task.

## Verification and axioms

The increment contains 13 modules, 19 regression examples and 118 individually
printed and bounded declarations. Model construction, soundness, completeness,
cut-free completeness and encoded induction require at most `propext` and
`Quot.sound`. Seven concrete countermodel/nontriviality regressions additionally
use `Classical.choice` through earlier resource counterexamples.

Four transitive dependency audits check the independent model interface,
soundness, canonical completeness, and induction/source coverage. No proof
placeholder, project axiom, unchecked shortcut or assumption of completeness
is used. The specification parser and the other toolkit components are unchanged.

Verification completed with a clean `lake build` (1420 jobs), followed by
`make check`. The latter passed the ASCII check, project build, regression
suite, CLI tests and axiom audit, including all 118 new dependency bounds and
the four independence audits. Regression and audit files were checked with
`autoImplicit=false` and warnings treated as errors.
