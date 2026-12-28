# Executable propositional cut elimination

`Logic.Certificate.CutElimination` turns accepted propositional proof data
into accepted cut-free proof data. It covers the full existing propositional
calculus: multiplicatives, additives, their units and the exponential.
The inference rules and model classes are unchanged.

The programmatic entry points take typed Lean data:

| Operation | Result |
| --- | --- |
| `eliminateCuts tree claim accepted` | A cut-free tree for a claim with evidence of acceptance |
| `tryEliminateCuts tree claim` | A cut-free tree of the claim, or rejection |
| `eliminateReferenceCuts entries claim` | A cut-free tree of the claim, or rejection |
| `applyAndEliminateCuts producer consumer G D A C` | A cut-free proof of `G ++ D |- C`, after checking `G |- A` and `A :: D |- C` |

The resulting tree can be exported through the existing `Tree.entries`
function. Theorems show that this reference export is accepted and contains
no cut entries. Input and output use the existing certificate types; this
increment adds no parser, serialization format or command-line option.

## Executable evidence and the trust boundary

The logical judgment `Logic.Derives` remains an inductive proposition.
Its proof is not executable data that Lean can inspect to choose a reduction.
The new `Proof` datatype places the same inference structure in `Type`, with
the mode, complete linear context and conclusion as indices. Permutations,
promotion conditions and the full-mode condition on cut remain proofs in
`Prop`. There is no constructor for arbitrary semantic validity or an assumed
cut elimination result.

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
cut eliminator turns proof sharing into contraction of linear assumptions.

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

`tryEliminateCuts` returns an already accepted cut-free tree unchanged. As a result,
running it again on its output returns the same tree. This operational
idempotence does not assert confluence or uniqueness of cut-free proofs.

## Checked guarantees and limits

`tryEliminateCutsCorrect` and `eliminateReferenceCutsCorrect` prove acceptance and
absence of cuts for every returned tree. The success and rejection
equivalences show that the cut eliminators succeed exactly on input accepted for
the caller's claim. The completeness theorems give successful output for
every accepted input. Semantic corollaries use the existing resource
soundness theorem.

`applyAndEliminateCutsSucceeds_iff` checks both premise claims, not merely equality
of the cut formula. Its output retains `G ++ D`. This supplies an executable
way to use a saved theorem and remove the composition cut immediately.

Regression tests cover principal and commuting reductions, nested cuts,
promotion with contraction, weakening and dereliction, promotion into another
promotion, retained occurrences of the same banged formula, shared references,
and theorem application with cut elimination. Rejection tests include invalid exchange,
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
[First-order cut elimination](first-order-cut-elimination.md) now extends these
operations to quantified certificates and typed instantiation. The
[typed higher-order core](quantified-certificates.md#total-executable-cut-elimination)
has its own cut elimination procedure. The specification parser remains deferred.

[Evidence](../logic/Logic/Certificate/CutElimination/Proof.lean),
[occurrence selection](../logic/Logic/Certificate/CutElimination/Occurrence.lean),
[exponential reduction](../logic/Logic/Certificate/CutElimination/Exponential.lean),
[cut reduction](../logic/Logic/Certificate/CutElimination/Cut.lean),
[reconstruction](../logic/Logic/Certificate/CutElimination/Reconstruct.lean),
[export](../logic/Logic/Certificate/CutElimination/Export.lean),
[tree cut elimination](../logic/Logic/Certificate/CutElimination/Eliminate.lean),
[reference cut elimination](../logic/Logic/Certificate/CutElimination/References.lean),
[theorem use](../logic/Logic/Certificate/CutElimination/Apply.lean),
[semantics](../logic/Logic/Certificate/CutElimination/Semantics.lean).
