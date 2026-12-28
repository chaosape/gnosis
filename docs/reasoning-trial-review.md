# Reasoning-logic trial review

This record closes R17. It reviews the checked reasoning-logic trials before
the shared tensor proof work begins. It does not claim that the trials form
the complete future specification language.

## Smallest useful grammar

Every accepted proof object is finite. Core `Derives` is an inductive
judgment with syntax actions, cut and embeddings between modes. R10 adds
ordered nonrecursive declaration checking. R11 adds finite generated data
described by constructors with recursive fields. R12 admits one checked
structural recursive function at a time, with static parameters,
exhaustive constructor equations, direct-child recursive calls and
decreasing helper ranks. Arbitrary mutual recursion and nonstructural
recursion are rejected.

The later trials deliberately use smaller grammars. R13 describes only
identity, exchange and tensor right with finite annotated trees. R14
describes one encoded binder and no nested encoded binder. R15 describes
one fixed declaration history and selected binding lists. R16 interprets
the natural-number and list constructors and the checked recursive
operations in one model. These small grammars found the required scope and
evaluation facts without adding general rules.

## Added inference rules

R11 introduces `GeneratedDerives` with two constructors:

1. `core` imports an ordinary R derivation.
2. `induct` requires a motive and a derivation for every displayed
   constructor before returning the universal generated-data statement.

Its soundness requires an explicit `DataRealization` for the chosen
generated grammar and model. Ordinary R soundness is unchanged.

R12 introduces the separate `RecursiveDerives` judgment. Its constructors
are `core`, `equation`, `equationInstance`, `allIntro`, `impIntro`,
`impElim`, `allElim`, `eqReplace` and `induct`. The two equation rules are
available only from a checked terminating definition. Their soundness
requires an explicit `EquationRealization` of that definition in the
chosen model. The structural rules mirror the relevant core reasoning
rules because this is a separate judgment. The module does not prove full
conservativity over the old calculus.

R13-R16 add no inference rule. R13 defines an executable local tree check
and a separate positive height relation for three rules. R14 proves one
quotation/opening equation. R15 proves finite scope properties. R16 proves
evaluation and consistency in a concrete semantic model.

## Successful tests and rejected alternatives

The proofs accept identity, explicit exchange and tensor right when their
local claims agree. They reject a tensor node with the wrong child context
and an exchange that drops an occurrence. R12 rejects an omitted
constructor case, an unchanged recursive input and a helper cycle. R14
keeps a bound and an older free occurrence of the same sort distinct after
quotation and opening.

R15 accepts a later variable that denotes an earlier nominal name. It
rejects an earlier variable that tries to use a later nominal name at the
precise failed support premise. It also rejects an inference from absence
in one selected binding list to global nominal freshness or global
declaration absence. Two distinct keys may have the same sort, but a
checked lookup cannot return two distinct bindings for one key.

R16 checks addition of two and three, append of `[1,2]` and `[3,1]`, the
length of `[1,2,3,1]` and the maximum of `[1,4,2]`. Its general theorems
cover quotation and evaluation for arbitrary natural numbers and lists.
Evaluation and closed checks have an enforced dependency bound excluding
derivability and logical metatheorems.

## Independence and model boundary

The principal trial theorems are audited in `logic/Tests/Axioms.lean`.
They use only standard Lean axioms and have enforced dependency bounds that
exclude the specification-logic modules. R still has no primitive SL
judgment. Encoding an SL formula, context or derivation as future R data
will not by itself add SL derivability to R.

Every evidence object in the trials is a finite tree, list or inductive
derivation. Structural recursion decreases on displayed finite children.
No tactic is assumed to terminate, no proof search is assumed complete and
no coinductive proof object is accepted.

The intended standard models exist. R11 supplies a generated natural-tree
model for generated induction. R16 supplies one `Nat` and `List Nat` model
interpreting the combined natural-number and list vocabulary and every
checked recursive operation. Its consistency theorem applies to ordinary
R in that signature. This trial does not instantiate R12's
`EquationRealization`, even for this specific model. The joint test
for the tensor vocabulary is [still open](roadmap-reasoning.md#r16-prove-the-data-model-is-usable).

## Decision for scaling

Use finite annotated trees for T01, as selected in R13. Their introduction
is a constructor, their inversion exposes local fields and structural
induction is available. Side conditions must be finite evidence or checked
Boolean tests, with separate semantic relations where an independent
comparison is useful. Do not extend the shallow R14-R15 grammars into a
general syntax by accident. T01-T03 must add explicit typed syntax,
quotation, evaluation and representation proofs for the intended objects.

The later [T03 comparison](permutation-evidence.md) establishes both
directions of permutation correspondence in the intended model. General
R permutation laws, a joint induction theory and full propositional
adequacy remain open.
