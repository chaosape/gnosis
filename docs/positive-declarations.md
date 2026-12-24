# Positive predicates over constructor data

A declaration introduces one freely generated datatype and a finite family
of predicates on it. Each constructor lists the sorts of its ordinary
fields and the number of recursive children. A constructor with no recursive
children is required. The semantic carrier consists of finite constructor
trees with values of the specified sorts in the fields. The surrounding
ordinary variable context is shared by all clauses.

For each constructor, declare finitely many first-order observations of its
fields and give one clause for each predicate. The clause grammar admits an
observation, a predicate on a specified child, one, zero, top, tensor, with,
and plus. A recursive occurrence has two bounded indices: a child of this
constructor and a predicate in this declaration. This permits mutual recursion
and excludes both calls on the current node and negative recursive positions.
The nonrecursive first-order observations can use the full first-order logic.
Unused outer atom indices continue to denote one.

For example a leaf-ownership predicate on binary trees has the clauses

```text
Owned(leaf x)    = P(x)
Owned(fork l r)  = Owned(l) ** Owned(r)
```

Each fork requires a split. Repeating a child occurrence under tensor in a
clause would require two resources satisfying that child predicate. The
declaration supplies no rule for copying the original resource. A second
example defines Even and Odd simultaneously. At nil their interpretations
are one and zero. At cons each calls the other on the tail. The proof of
`Even(xs) + Odd(xs)` uses additive left to analyze the tail hypothesis.

## Induction and cuts

Choose an invariant and give one step per constructor. A step receives a
closed theorem about the current ordinary fields and one linear occurrence
of the invariant for each child. A constructor with no children has a base
case with no induction hypotheses. The step proves the invariant with its
atoms unfolded using the constructor clauses. A final linear proof uses the
established invariant with the end context. All premises are finite.

A cut between inductions pairs their invariants and their local theorems by
tensor. In each branch, exchange and tensor left send each component to its
original step. This works for arbitrary arities, including zero. The cut on
the final uses reduces by propositional cut admissibility. Local cuts in the
field proofs reduce by first-order cut elimination. Thus the resulting proof
uses the same finite declaration and preserves every end-context occurrence.

## Semantics and checked scope

An observation uses its first-order interpretation at the field values.
Tensor composes resources, with takes their intersection, and plus takes
their union. The recursive semantics evaluates clauses on strict subtrees.
Lean proves monotonicity in all recursive positions and that this
interpretation is contained in every clause-closed family of stable resource
predicates. Structural induction on the value proves soundness. The
consistency proof uses the required base constructor to exhibit a value,
and a one-token leaf refutes duplication.

Lean also checks equality with the earlier ListOf resource interpretation
on encoded lists, finite map proofs for lists and trees, and the mutual
parity example. Linear contexts admit arbitrary permutations. Permuting
data fields or children needs a separate theorem for the chosen clauses:
a predicate may distinguish the left child from the right.

The declaration is Lean-level object syntax. The family extension below
covers mutually recursive datatypes. Surface
declarations, recursion on arbitrary terms and nominal binders in
constructor clauses remain open. The result establishes no semantic completeness claim.

[Declaration syntax](../lucifer/Lucifer/Inductive/Positive/Syntax.lean),
[finite derivations](../lucifer/Lucifer/Inductive/Positive/Proof.lean),
[leastness and soundness](../lucifer/Lucifer/Inductive/Positive/Semantics.lean),
[examples](../lucifer/Lucifer/Inductive/Positive/Examples.lean).

## Mutually recursive datatypes

A family can assign each constructor a result sort and each recursive child
its own sort. Its Lean carrier is indexed by sort. For example, a forest
has constructors nil and cons(tree, forest), and a tree node contains a
label and a forest. A tree can be inhabited through a forest base case
even though the tree sort has no childless constructor of its own.

The induction rule chooses one invariant per sort. Each constructor step
receives the invariant of each child's declared sort and proves the
invariant of the result sort. Cut pairs the two proofs' invariants tensorwise
at each sort. The constructor branches split these pairs and the remaining
cut is propositional. The interpretation erases sort indices after
constructing a well-typed value and reuses the positive resource semantics.
Leastness ranges over candidate predicates defined only on well-sorted
trees. Every earlier positive derivation works at every refined sort. With
one sort the two judgments are equivalent in both proof modes. Consistency at a sort
takes a finite constructor shape witnessing that the sort is inhabited.
An unrelated base constructor need not inhabit every member of a family.

Lean checks leastness, resource soundness, exchange and cut elimination for this
family calculus. Predicates use a common finite index set across sorts.
The tree and forest regression uses distinct invariants and a tensor step
with one child of each sort. Both sorts have checked inhabitants and an
owned leaf refutes duplication. Datatype binders inside ordinary formulas
and inductive definitions on arbitrary terms remain open.

The [inductive certificate library](inductive-certificates.md) now provides an
executable checker for these mutual and single-sort positive derivations.
It checks every constructor's local fact and step, together with the final
use of the invariant. Acceptance implies derivability, semantic validity and
cut-free derivability. Every derivation has a certificate, and every theorem
has a cut-free certificate. The format currently takes typed Lean values.

[Family rules](../lucifer/Lucifer/Inductive/Mutual/Proof.lean),
[semantics](../lucifer/Lucifer/Inductive/Mutual/Semantics.lean),
[trees and forests](../lucifer/Lucifer/Inductive/Mutual/Examples.lean).
