# Induction on finite lists

Lucifer.FirstOrder.Lists is a restricted extension with a separate judgment.
Its terms include nil, cons of an ordinary typed element and a tail, and one
arbitrary finite-list parameter xs. List values in a model are finite lists
of values from the element carrier. Nil and cons therefore have disjoint
images, cons is injective, and these two constructors exhaust the carrier.
This choice makes constructor reasoning independent of how the model
interprets ordinary first-order function symbols.

An assertion can be an existing first-order formula, ListOf P ts, or a
tensor or linear implication of list assertions. P is a first-order formula
in a context extended by one element variable. It may mention the other
ordinary variables. The constructor equations are

```text
ListOf P nil        = one
ListOf P (cons x t) = P(x) ** ListOf P t
```

Nil introduction uses an empty linear context. Cons introduction splits the
context between its two premises. In resource models, nil holds on discardable
resources. A cons requires a defined split with P on the head part and ListOf
on the tail part. The semantic induction theorem proves that this relation
is contained in every relation closed under the two clauses.

Linear assumptions form a multiset represented by a list up to permutation.
The derived rule `Lists.exchange` reorders assumptions in a proof. The data
list has constructor order, but `Lists.listResourcePerm` proves that every
permutation of its elements induces the same ListOf resource predicate.
Both results preserve multiplicity. Neither permutes variable declarations.

## Linear induction

For a syntactic invariant I with list parameter xs, the rule has the shape

```text
[] |- I(nil)       P(x), I(xs) |- I(cons x xs)
----------------------------------------------
ListOf P xs |- I(xs)
```

The premises hold under every typed substitution, and the step covers every
head and tail. It receives one occurrence of the element predicate and one
occurrence of the invariant. For the map theorem, choose I(xs) = ListOf Q xs.
A proof of all x. P(x) -o Q(x) from the empty linear context can transform
each head. The tail supplies the induction hypothesis exactly once.

## Cut elimination and its scope

The case rule for the open list parameter is infinitary. Its premise is a
Lean function supplying an ordinary first-order derivation for each finite
constructor spine under each typed substitution. A branch can contain open
element terms. In the soundness proof, fresh ordinary variables represent
arbitrary semantic head values. This covers values without closed term names.

Cut elimination specializes a derivation to a spine. At nil, induction uses
one-left and the base premise. At cons, it recurses on the shorter tail, cuts
the resulting invariant into the step premise using first-order cut
admissibility, and reassembles the input using tensor-left. An explicit cut
between two derivations specializes both at the same spine and substitution.
The case rule collects the resulting cut-free branches into a proof of the
original open sequent. This establishes cut elimination for this judgment.
A separate [finitary induction calculus](finitary-list-induction.md)
uses an explicit invariant and a single generic cons step.

Conservativity is checked for embedded first-order sequents. A concrete
one-token countermodel refutes duplication of a ListOf resource, and zero
is underivable from the empty context. The next design questions concern
list binders inside arbitrary formulas and a
general declaration mechanism for positive predicates.

[Syntax](../lucifer/Lucifer/Inductive/ListSyntax.lean),
[proof rules and reductions](../lucifer/Lucifer/Inductive/ListProof.lean),
[resource interpretation](../lucifer/Lucifer/Inductive/ListSemantics.lean)
and [countermodel](../lucifer/Lucifer/Inductive/ListCountermodel.lean).
