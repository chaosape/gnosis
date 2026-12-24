# Reducibility candidates for predicate quantification

## Decision and current status

Use Girard's reducibility-candidate method for the impredicative extension.
The quantified core now has checked independent resource soundness and
cut elimination using its continuation-saturation presentation. The remaining
integration with signed inductive bodies must preserve
these obligations for the combined judgment. Shared generic discharge and
history-generated and assumed equality/freshness now satisfy the same obligations; see
[generic blocks and facts](quantified-nominal-facts.md) and
[assumed facts](quantified-assumed-facts.md). General equality rewriting now
passes the same gate; [equality candidates](quantified-equality.md) documents
the additional formal-argument law, its preservation and the rewrite case.

The existing signed inductive calculus already proves `candidateSoundness`
and `cutElimination` in `Inductive.Positive.Cut`. Its `Phase` development uses
world-indexed continuation closure, candidate representation, and reflection
into cut-free derivability. These are checked results for that judgment.
The new [quantified development core](quantified-core.md) now has its own
judgment, derivation substitution and independent resource soundness. It also
checks candidate interpretation, captured replacement, representation, the
fundamental lemma and reflection for that judgment. `Quantified.cutElimination`
and `Quantified.cutAdmissible` are unconditional checked theorems for that core.
They use only `propext` and `Quot.sound`; independent dependency traversals
exclude resource soundness and older cut theorems from their candidate proof.

The reference for the impredicative step is Girard, Lafont and Taylor,
[Proofs and Types, Chapter 14](https://home.ttic.edu/~dreyer/course/papers/girard.pdf#page=122).
That chapter treats System F; its proof is not automatically a proof for
Lucifer's linear resources, shared nominal histories or inductive definitions.

## Candidate domain and closure obligations

The direct proof-object presentation uses a precisely defined, oriented
reduction relation. Its candidates satisfy:

1. Every member is strongly normalizing for that relation.
2. Membership is preserved by reduction.
3. A neutral object belongs when all its immediate reducts belong.

Define neutrality and reduction before proving these conditions. Exchange
must not introduce bidirectional permutation reductions that create loops.
Typing preservation, reduction under binders, and the relation between normal
proof objects and cut-free sequents are separate obligations. The current
`Derives` judgment lives in `Prop`; it is not an executable reduction syntax.
Proof objects, if used, belong in a separate `Type` with a checked typing
judgment. No parser or certificate format is needed for this proof.

The existing continuation-closure presentation is another possible vehicle
for the candidate argument. Reuse requires proving the corresponding closure,
substitution, and cut-free representation properties for the extended
judgment. Do not equate its existing `Closed` field with the three direct
normalization conditions without establishing the needed connection.
The required project result is cut elimination. A claim of strong
normalization additionally requires the specified reduction relation and its
normalization theorem; the old proof-existence result does not establish it.

Candidates must respect typed argument contexts and the shared declaration
history. Term variables, predicate parameters and fresh names cannot be
rearranged without a proved admissible map. Candidate families need explicit
transport laws for legal substitutions. Fresh lifting must preserve earlier
predicate dependencies. This is where the checked binding/world-action laws
enter the proof, rather than becoming another independent feature branch.

## The impredicative step

A candidate valuation assigns a candidate family to each free predicate slot.
Interpret a formula structurally relative to that valuation. In the universal
predicate case, range over every appropriate candidate family of the declared
argument signature, with the required typing and world-transport laws.
Do not restrict that range to interpretations of formulas already processed.

The recursive call is on the quantifier body under an extended valuation.
It is not on every substituted instance of that body. Instantiation can
increase formula size, so induction on the size of the cut formula does not
justify that definition.

The quantified core now checks all six obligations below. They remain the
acceptance conditions for extending it with additional inference rules:

1. Each formula interpretation satisfies the candidate conditions, uniformly
   in arbitrary admissible candidate valuations.
2. Candidate interpretation commutes with captured predicate replacement.
   The right side extends the valuation by the candidate interpretation of
   the replacement closure. Formal arguments and captured variables use the
   distinct lifts already proved in `Binding.EigenSubstitution`.
3. Universal introduction and elimination preserve reducibility. Elimination
   specializes the universal candidate condition to the candidate of the
   actual replacement; the substitution lemma identifies the conclusion.
4. Existential introduction and elimination preserve reducibility, with
   eigenpredicate scope and the unchanged linear resource context explicit.
5. The fundamental lemma holds for every inference rule, including cut,
   under reducible substitutions for proof assumptions.
6. Reducibility yields a cut-free derivation of the same sequent. Prove that
   final bridge; do not include it as an unproved global assumption.

A candidate valuation may carry candidate laws as hypotheses. The fundamental
lemma may not assume that all derivations normalize, that arbitrary cuts are
admissible, or that every arbitrary candidate is the meaning of an object
formula. Concrete candidate inhabitants and all constructor-preservation
proofs must be supplied.

## Independent soundness and acceptance gate

Resource interpretation is separate from reducibility interpretation.
The new quantified soundness theorem must state its model class explicitly.
The proved, inhabited `PredicateParameters` condition is available for legal
fresh lifting; individual finite support alone is insufficient. Do not change
old soundness statements implicitly when using this condition.

The milestone is complete only when the same explicit judgment has:

- Independent resource soundness.
- Candidate closure and substitution, and adequacy for every rule.
- Cut elimination with no missing representation or normalization hypothesis.
- Consistency against a concrete model, representative quantified derivations,
  rejection cases, and axiom/dependency audits.

The dependency audit must prevent the candidate proof from importing the new
cut theorem and prevent resource soundness from using that candidate proof as
its justification. Integration with signed inductive bodies needs the same
candidate obligations, including the induction rule. Until those obligations
are proved for the combined judgment, report the exact checked fragment and
keep full-logic completion open.
