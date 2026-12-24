# Supported least fixed points

The modules `Nominal.Sets.FixedPoint`, `Positive` and `Iteration` establish
least fixed-point semantics for supported resource assertions. This is
checked semantic infrastructure for the next logical extension. No new
inference rule is justified solely by these results.

## Construction

For a supported operator F on supported stable assertions, `leastPreFixed F`
is the intersection of every supported assertion P satisfying F(P) <= P.
Here <= means inclusion at exactly the same resource. Candidate assertions
do not need a common support.

The proof that the intersection has finite support uses closure of the
candidate family under permutations fixing a support of F. Stability under
adding discardable resources follows from the stability of each candidate.
This produces an actual supported assertion without assuming that arbitrary
intersections of nominal predicates have finite support.

When F is monotone, Lean proves both inclusions in F(L) = L, where
L = leastPreFixed F. Induction follows from its defining intersection:
if F(I) <= I, then L <= I. The fixed-point equation is a theorem, not a
model field or an object-logic axiom.

`leastPreFixedRename` proves coherent renaming of the operator, its parameters
and its least interpretation. `leastOperation` packages the construction as
an equivariant supported map. It can therefore be composed with operators
that depend on supported parameters.

## Positive operators and finite resource sequences

The positive operator syntax supports a recursive occurrence, arbitrary
supported constants, tensor, both additives, bang, and implication with a
constant domain. Lean proves monotonicity by structural induction. Recursive
occurrences in implication domains are excluded. `negativeOperatorNotMonotone`
proves that X -o zero is not monotone in any resource model, so this
restriction has a checked semantic reason.

The example operator is:

```text
F(X) = one + (P ** X)
```

Its least interpretation is exactly `FiniteIteration P`, an independently
defined inductive relation with an empty case and a cons case requiring an
explicit resource split. `iterationFinite` proves both directions. The
interpretation admits precisely finite split trees, without an assumed
continuity law or an infinite-resource interpretation. Regressions instantiate
it with name-bag ownership and one or two tokens of the same name.

## What this does not yet establish

These are semantics in Lean's metalogic. The combined Lucifer syntax has no
least-fixed-point binder yet, and the positive operator syntax is not a
specification-language datatype declaration. The earlier finite-list and
positive/mutual datatype calculi retain their own soundness and cut theorems.
They have not been integrated into arbitrary combined formulas.

[Typed positive predicate bodies](predicate-induction-foundation.md) now
supply argument binding, capture-avoiding substitution and cut-free
functorial proof transport. Supported relations over argument environments
have least interpretations, and syntactic induction obligations are sound.
Finite principal cuts reduce by unfolding depth. General inductive formula
rules and unrestricted principal cuts remain unfinished: arbitrary
invariants do not decrease the existing formula-size measure, and a checked
universal-recursion counterexample refutes finite semantic exhaustion.
A reducibility argument or another suitable normalization invariant is
still required before adding those rules.

The fixed-point and finite-iteration theorems depend on `propext` and
`Quot.sound`. The axiom audit checks these bounds explicitly.

The root clean build and `make check` passed with these modules imported;
see the [combined increment's validation record](higher-order-nominal-logic.md#verification-and-remaining-work).


## Subsequent simultaneous-family result

[Supported simultaneous definitions](simultaneous-definitions.md) now extend
this semantic foundation to finite heterogeneous relation families, with
fold/unfold, simultaneous induction, equivariance and Bekic decomposition.
Typed positive specification families and kernel-checkable invariant
obligations are also checked. The object kernel still needs family-call rules,
dependent nesting and their separate candidate/cut proof.
