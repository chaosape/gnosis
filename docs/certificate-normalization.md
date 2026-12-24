# Executable propositional cut elimination

`Lucifer.Certificate.Normalization` turns accepted propositional proof data
into accepted cut-free proof data. It covers the full existing propositional
calculus: multiplicatives, additives, their units and the exponential.
The inference rules and model classes are unchanged.

The programmatic entry points take typed Lean data:

| Operation | Result |
| --- | --- |
| `normalize tree claim` | A cut-free tree of the claim, or rejection |
| `normalizeReferences entries claim` | A cut-free tree of the claim, or rejection |
| `applyNormalized producer consumer G D A C` | A cut-free proof of `G ++ D |- C`, after checking `G |- A` and `A :: D |- C` |

The resulting tree can be exported through the existing `Tree.entries`
function. Theorems show that this reference export is accepted and contains
no cut entries. Input and output use the existing certificate types; this
increment adds no parser, serialization format or command-line option.

## Executable evidence and the trust boundary

The logical judgment `Lucifer.Derives` remains an inductive proposition.
Its proof is not executable data that Lean can inspect to choose a reduction.
The new `Proof` datatype places the same inference structure in `Type`, with
the mode, complete linear context and conclusion as indices. Permutations,
promotion conditions and the full-mode condition on cut remain proofs in
`Prop`. There is no constructor for arbitrary semantic validity or an assumed
normalization result.

`Proof.derivation` erases this data to the original judgment. The
`fullEvidence_iff` and `freeEvidence_iff` theorems show that full and cut-free
executable evidence characterize the original provable sequents. These are
propositional equivalences, not a function extracting runtime data from an
arbitrary erased Lean proof.

For trees, reconstruction follows every supplied node and uses the existing
checker to justify its premise list and side conditions. For references, a
heterogeneous sequence stores executable proofs at exactly the indices of
the checked judgment table. Reconstruction starts from an empty table and
uses the same backward-reference resolution as the checker.

Export produces ordinary untrusted certificate data again. Lean proves that
this data passes the independent existing checker against the original
claim. Invalid input is rejected before cut reduction begins. Nothing in the
normalizer turns proof sharing into contraction of linear assumptions.

## Reduction and termination

The implementation follows the existing Gentzen proof with executable
structural recursion on the cut formula, producer and consumer. It does not
search for a new proof or choose a certificate from an existence theorem.

- Principal tensor and implication cuts reduce to cuts on immediate
  subformulas. Additive projections select the appropriate branch; additive
  cases retain their shared end context.
- Commuting cases track one formula occurrence through exchange and context
  splitting. Decidable formula equality selects the branch. Removing an
  occurrence uses list erasure, preserving all remaining multiplicities.
- A promoted producer requires simultaneous substitution for all copies of
  its cut formula in the consumer. This handles contraction without making
  the recursive cut larger. Dereliction invokes a cut on the smaller body.
- Branches receive the reusable producer context separately. Only reusable
  contexts are weakened or contracted when merging them. Other occurrences
  of the same banged formula in the original consumer context are restored.

Lean checks the recursion for the transformation itself, not just a theorem
that some cut-free derivation exists. Every successful result preserves the
entire ordered end context and conclusion. Exchange continues to express
multiset equivalence; it does not identify contexts with sets.

`normalize` returns an already accepted cut-free tree unchanged. As a result,
normalizing its output again returns the same tree. This operational
idempotence does not assert confluence or uniqueness of cut-free proofs.

## Checked guarantees and limits

`normalizeCorrect` and `normalizeReferencesCorrect` prove acceptance and
absence of cuts for every returned tree. The success and rejection
equivalences show that the normalizers succeed exactly on input accepted for
the caller's claim. The completeness theorems give successful output for
every accepted input. Semantic corollaries use the existing resource
soundness theorem.

`applyNormalizedSucceeds_iff` checks both premise claims, not merely equality
of the cut formula. Its output retains `G ++ D`. This supplies an executable
way to use a saved theorem and remove the composition cut immediately.

Regression tests cover principal and commuting reductions, nested cuts,
promotion with contraction, weakening and dereliction, promotion into another
promotion, retained occurrences of the same banged formula, shared references,
and normalized theorem application. Rejection tests include invalid exchange,
illegal promotion, wrong claims, forward references and lost resource
occurrences. Kernel proofs also reject every input purporting to duplicate or
discard an arbitrary atom.

The audit prints and bounds dependencies for all 44 new public results and
transformations. Three are axiom-free, two use only `propext`, one uses
`propext` and `Classical.choice`, and the remaining bounds additionally allow
`Quot.sound`. There are no project axioms, proof placeholders, unchecked
evaluation shortcuts or noncomputable definitions in the implementation.
Compiled runtime tests supplement the kernel proofs; Lean's compiler and
runtime are not themselves verified here.

No complexity or output-size bound is claimed. Cut reduction can duplicate
proof structure; exporting a shared reference proof to a tree can expand it.
Termination does not guarantee practical time or memory usage on large inputs.
[First-order normalization](first-order-normalization.md) now extends these
operations to quantified certificates and typed instantiation. Executable
normalization for higher-order, nominal and inductive certificates remains
open. The specification parser remains deferred.

[Evidence](../lucifer/Lucifer/Certificate/Normalization/Proof.lean),
[occurrence selection](../lucifer/Lucifer/Certificate/Normalization/Occurrence.lean),
[exponential reduction](../lucifer/Lucifer/Certificate/Normalization/Exponential.lean),
[cut reduction](../lucifer/Lucifer/Certificate/Normalization/Cut.lean),
[reconstruction](../lucifer/Lucifer/Certificate/Normalization/Reconstruct.lean),
[export](../lucifer/Lucifer/Certificate/Normalization/Export.lean),
[tree normalization](../lucifer/Lucifer/Certificate/Normalization/Normalize.lean),
[reference normalization](../lucifer/Lucifer/Certificate/Normalization/References.lean),
[theorem use](../lucifer/Lucifer/Certificate/Normalization/Apply.lean),
[semantics](../lucifer/Lucifer/Certificate/Normalization/Semantics.lean).
