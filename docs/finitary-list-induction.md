# Finitary induction on an open list

The judgment `Finitary.Derivation S m D C` has one arbitrary finite list
parameter. An entry in the finite signature S names either a fixed first-order
formula or the assertion ListOf P xs. P can depend on ordinary variables
and on an element of the list's sort. The outer formula language is Lucifer's
propositional linear logic. Atom indices refer to signature entries. The
total lookup interprets unused indices as the fixed unit. All proofs composed
by a cut use the same signature.

## Rule

To derive D |- C, give an invariant I(xs) and the following finite proofs:

1. Base. Derive [] |- I(nil) in first-order logic, replacing every ListOf
   at nil with one.
2. Head lemma. In the ordinary context extended by a fresh head x, derive
   [] |- F(x). This premise has no free linear assumptions.
3. Step. Derive I(tail), F(x) |- I(cons x tail) propositionally. Each
   ListOf P at cons expands to P(x) ** ListOf P tail. Two disjoint sets of
   atom indices distinguish the element observations from the tail observations.
4. Use. Derive I(xs), D |- C propositionally.

The invariant is established with empty linear context for every finite list.
The use premise applies it to the resources of the end sequent. Exchange in
D preserves multiplicity. In particular the step gets one occurrence of the
tail invariant. A head lemma with free linear assumptions would implicitly
spend them again at each cons.

For map, use the two signature entries ListOf P and ListOf Q. Take the
invariant to be ListOf P xs -o ListOf Q xs. Its base is one -o one. A closed
proof of all x. P(x) -o Q(x) supplies the head lemma at the fresh variable.
In the step the incoming cons provides P(x) and ListOf P tail. Apply the
head lemma to the first and the induction hypothesis to the second, then
combine the outputs by tensor right. The use premise is ordinary implication
application. These four proofs are independent of list length.

## Cut and resource semantics

A cut between inductions with invariants I and J uses I ** J as its new
invariant. Tensor right pairs the base proofs and the two closed head lemmas.
In the step, exchange sends each invariant and head lemma to the corresponding
original step. Tensor left exposes the pair at final use, where propositional
cut admissibility composes the original uses. Local first-order and
propositional cuts are eliminated by their respective syntactic theorems.
The result is a finite proof of the same end sequent in free mode.

Soundness interprets the signature in the first-order resource model at an
actual finite list of element values. Semantic list induction establishes I.
In the cons case the head lemma holds for the actual head, the induction
hypothesis supplies I for the actual tail, and propositional soundness
justifies the step. Every permutation of the list yields the same resource
model for these assertions. The strict-token singleton countermodel still
refutes duplication, even allowing cuts.

This calculus is a separate finitary judgment. Equivalence to every proof in
the earlier infinitary case calculus is open. Proofs are deeply embedded
judgments in Prop. Serialized certificates, an executable checker, and list
quantifiers inside arbitrary formulas remain future work.
[Positive declarations](positive-declarations.md) extend the induction rule
to a checked class of user-defined predicates.

[Syntax](../lucifer/Lucifer/Inductive/Finitary/Syntax.lean),
[derivations and cut elimination](../lucifer/Lucifer/Inductive/Finitary/Proof.lean),
[resource soundness](../lucifer/Lucifer/Inductive/Finitary/Semantics.lean).
