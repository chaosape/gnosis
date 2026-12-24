# Reference certificates for nominal prefixes

`Lucifer.Nominal.Prefix.Certificate.Reference` provides executable reference
tables for the checked one-sort nominal prefix calculus. It extends the
[tree and proof-plan interfaces](nominal-certificates.md) without adding
inference rules to Lucifer. Input remains typed Lean data; there is no new
parser or serialization format.

## Judgments and backward references

A table can contain four kinds of judgment: an ordinary first-order sequent,
freshness evidence, a nominal goal, or a focused entailment. A nominal entry
records its nominal sort, typed variable scope, complete ordered history and
claim. Matching checks all these fields. Identical term indices in histories
with different ordinary/fresh declarations cannot be used interchangeably.

An entry consists of local rule data and a list of natural-number references.
Entries are checked in order, starting with an empty table. Index zero refers
to the immediately preceding checked entry, index one to the entry before
that, and so on. The checker resolves the entire premise list, compares it
with the rule's required judgments and checks its side conditions. The newest
conclusion must equal the caller's expected judgment. Empty tables, missing
premises, out-of-range indices, self references and forward references reject.

Rule data include first-order rules, freshness construction and transport,
prefix introductions, focused elimination and equality rewriting, cuts,
theorem application and legal history instantiation. History maps and
insertions retain their existing intrinsic typing restrictions. No entry
contains a proof of its own derivability.

Sharing proof evidence does not share linear resource occurrences. For
example, a single entry proving `p |- p` can be referenced twice by tensor
introduction, but its conclusion is `p, p |- p ** p`. Claiming
`p |- p ** p` rejects. Additive conjunction can use that entry twice to prove
`p |- p & p`, as its rule requires the same context in both branches.
Freshness evidence alone does not discharge resource obligations: freshness
introduction still needs a separate proof of `D |- one`.

## Export and composition

The executable exporters flatten first-order trees, freshness trees, nominal
goal trees, focused trees and theorem-use plans into a common tree format.
All embedded first-order and freshness evidence is exported, including legal
history substitutions. A verified postorder traversal then emits entries
with backward references to their premises. It preserves acceptance and the
cut flag of the common tree. The component exporters also preserve cut flags
for first-order, freshness, goal and focused trees.

Export does not automatically deduplicate repeated subtrees. Explicit tables
can reuse earlier entries; automatic common-subproof detection is not claimed.

The `application`, `composition` and `instantiation` builders operate directly
on reference tables. Acceptance-preservation theorems show that application
and focused composition concatenate the producer's and consumer's linear
contexts, while instantiation substitutes the context and goal along a legal
history map. Joining independently checked tables needs no reference rebasing:
each backward address still points to the same preceding entry. The proof
establishes that appending older judgments preserves every successful lookup.

These builders return data for the checker. A mismatched input table is not
made valid by composing it; the final checker still validates every entry.

## Checked results

- `referencesSound`: acceptance implies the corresponding derivability
  judgment, for all four judgment kinds.
- `goalValid`, `useValid` and `firstOrderValid`: accepted reference data imply
  validity in the respective existing model classes.
- `referencesComplete` and `existsReferences_iff`: a judgment is derivable
  exactly when it has accepted finite reference data. This is certificate
  completeness, not a new semantic completeness theorem.
- `referencesCutFree`: every accepted judgment has a cut-free derivation.
- `existsCutFreeReferences`: every derivable judgment has accepted reference
  data containing neither cut nor theorem-application entries.
- `applicationAccepted`, `compositionAccepted` and `instantiationAccepted`:
  the direct table builders preserve acceptance under their stated premises.
- `rejectUnprovable`: every reference sequence for an underivable judgment
  rejects. Regressions instantiate this with the existing countermodels for
  self-freshness, discarding a strict token at reflexivity, and falsity.

The existence of a cut-free certificate is a theorem in `Prop`; there is no
executable normalization procedure for arbitrary accepted tables. Application
is deliberately flagged as composition even though the underlying theorem
establishes cut-free derivability. Instantiation preserves cut-free derivations
and is not itself flagged as a cut.

Kernel and runtime regressions exercise sharing, scope and history mismatch,
freshness transport/restriction, both equality rewrite directions, generic
rules, explicit cuts and direct table composition. Principal theorem audits
permit only `propext`, `Classical.choice` and `Quot.sound`; there are no
project-specific axioms or unchecked proof shortcuts.

The logical limits remain those of the prefix calculus: one nominal sort per
history, outer generic prefixes, one distinguished nominal assumption and
ordinary first-order side resources. Arbitrary nested nominal connectives,
multiple nominal sorts, nominal semantic completeness, serialization and
executable proof normalization remain open.

[Rules](../lucifer/Lucifer/Nominal/Certificate/Reference/Rule.lean),
[checker](../lucifer/Lucifer/Nominal/Certificate/Reference/Check.lean),
[export](../lucifer/Lucifer/Nominal/Certificate/Reference/Export.lean),
[linearization](../lucifer/Lucifer/Nominal/Certificate/Reference/Linearize.lean),
[completeness](../lucifer/Lucifer/Nominal/Certificate/Reference/Complete.lean),
[composition](../lucifer/Lucifer/Nominal/Certificate/Reference/Compose.lean),
[semantics](../lucifer/Lucifer/Nominal/Certificate/Reference/Semantics.lean).
