# Certificates for positive and mutual induction

`Lucifer.Mutual.Certificate` checks finite certificate trees for the existing
strict-child mutual datatype calculus. The independently supplied declaration,
family and result sort fix the judgment being checked. A certificate cannot
change the declared clauses or reinterpret a child as belonging to a different
sort. Single-sort families cover the earlier positive declaration calculus.

The certificate is executable Lean data in Type. It has two constructors:

- `inductionFamily` records one propositional invariant per datatype sort,
  one local fact formula per constructor, certificates for every local fact
  and constructor step, and a certificate for the final use of the invariant.
- `cut` records its two resource contexts, middle formula, conclusion and
  two child certificates. The checker matches both premise sequents exactly.

Each induction certificate has three kinds of obligations, matching the existing rule:

1. Its local fact must have a first-order proof from the empty linear context.
   Ordinary constructor fields extend the outer variable context. A certificate
   from the wrong field scope fails even if it proves the same closed formula.
2. Its propositional step receives the local fact and one invariant for each
   recursive child, with the child's declared sort. It must prove the result
   sort's invariant after unfolding the constructor clauses. The checker keeps
   all these occurrences and their multiplicities.
3. The final propositional proof must establish `I(s), D |- C`. It accounts
   for the designated sort's invariant together with every side resource.

Finite tuples are indexed by constructor or sort. The checker enumerates all
constructor indices and calls the existing first-order and propositional
checkers. These tuples ensure an obligation is supplied for every constructor.
They do not assume that any supplied proof is valid.

## Checked guarantees

`sound` connects acceptance to full mutual derivability. `valid` connects that
derivation to the existing resource semantics at every well-sorted value of
the designated sort. `cutFree` applies the existing cut-elimination theorem.
The single-sort `positiveSound` and `positiveValid` specialize these guarantees
to positive declarations.

`completeWithMode` proves that every derivation has an accepted certificate.
For free-mode derivations, the certificate has no cut nodes, including in its
first-order local facts, propositional steps and final proof. The certificate
existence theorem chooses component witnesses in Prop; it is not an executable
conversion from Lean proof terms. `existsCutFreeCertificate` combines it with
cut elimination. `existsCertificate_iff` and `existsPositiveCertificate_iff`
state certificate completeness for the two judgments.

`applyTheorem` checks a producer and consumer before returning a cut certificate
with their combined linear context. `applyTheoremAccepted` proves that a
returned certificate passes the checker. This operation uses the existing
cut rule. It does not add an induction principle or a new cut interaction.
Principal cuts between inductions are still justified by the existing proof
that pairs their invariants with tensor, sort by sort.

The regressions contain executable tree/forest tag certificates with different
invariants at the two sorts, a single-sort unit proof, and a composition by cut.
They reject missing recursive resources, incorrect field scopes and a discarded
invariant. Kernel proofs use checker soundness and the existing countermodels
to reject every possible certificate for owned-label duplication and falsity
at the inhabited tree sort. Consistency at a sort requires a finite inhabitant,
as in the underlying calculus.

## Remaining boundaries

This API takes typed Lean declarations and certificate data. It has no JSON
mode, raw declaration parser, reference-table format, or executable normalizer
yet. It covers the positive and mutual strict-child calculi, not every earlier
list-induction experiment. Nominal certificates, datatype binders inside
ordinary formulas, arbitrary recursive definitions and semantic completeness
for the inductive calculus remain open.

All principal theorems have printed axioms and checked dependency bounds.
They use only `propext`, `Classical.choice` and `Quot.sound`, with no
project-specific axioms. Classical witness selection occurs in the existence
proof; the executable checker contains no noncomputable choice.

[Checker and soundness](../lucifer/Lucifer/Inductive/Mutual/Certificate/Check.lean),
[certificate completeness](../lucifer/Lucifer/Inductive/Mutual/Certificate/Complete.lean),
[semantic validity](../lucifer/Lucifer/Inductive/Mutual/Certificate/Semantics.lean),
[theorem composition](../lucifer/Lucifer/Inductive/Mutual/Certificate/Apply.lean).
