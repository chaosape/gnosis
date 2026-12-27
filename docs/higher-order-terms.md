# Higher-order term foundation

`Logic.HigherOrder` now supplies a deeply embedded simply typed lambda
calculus for the next stage of the specification logic. Its term syntax,
substitution, conversion, strong normalization and reduction metatheory are
checked in Lean. It
is a separate term layer. The [higher-order linear formula fragment](higher-order-linear.md)
now uses these terms as atoms under all propositional connectives, with
soundness and cut elimination. The later
[quantified calculus](higher-order-quantifiers.md) adds term binders beneath
every propositional connective.

## Types, signatures and binding

`TypeExpr` has primitive sorts, arity-checked type constructors, arrows and
bound type parameters. `Ty` is a type expression with no remaining parameters.
A signature assigns an arity to each type-constructor symbol and a type
scheme to each constant. Constants carry explicit type arguments that
instantiate the scheme. Type substitution has checked identity, composition
and interpretation laws. This supports, for example, a unary list type and
a constant with scheme `forall a. a -> a`.

`Term S G A` is intrinsically typed. Variables use typed de Bruijn positions
in G. Application requires an arrow whose domain matches the argument;
lambda abstraction extends G by its parameter type. Every constant
application records the types at which its scheme is instantiated. There
is no implicit type inference or type-level computation rule.

G here is the context of ordinary term variables. It is distinct from a
linear context of formula assumptions. A function can mention a parameter
twice without granting contraction to linear resources. The type arrow is
also distinct from the logical connective `-o`.

The implementation uses anonymous binders to make alpha-equivalent lambda
terms identical by representation. Renaming and substitution lift under a
binder, preserving its newest variable and weakening the older images.
Lean proves their identity, composition and interaction laws, including
substitution through beta instantiation. A regression substitutes an older
free variable underneath a new lambda and confirms that it is not captured.

## Interpretation and conversion

A `TypeModel` assigns a type to each primitive sort and a type operation to
each constructor. Arrows denote full function spaces. A `Model` interprets
each constant at each explicit type instance. It need not satisfy a
relational parametricity theorem: no such principle is assumed or proved.
An environment assigns values to the typed variable positions.

`evalRename`, `evalSubst` and `evalInstantiate` relate evaluation to syntactic
substitution. `Convert` is an explicit object-language beta/eta equivalence
with reflexivity, symmetry, transitivity and application/lambda congruence.
Its rules are:

```text
(lambda x. body) argument = body[argument/x]
lambda x. f x = f, when f does not depend on x
```

These lines explain the syntax; they do not specify a parser grammar.
The eta rule enforces its side condition by weakening f from the smaller
context. `Convert.sound` proves that conversion preserves interpretation
in every model and environment. Conversion is stable under renaming,
substitution and pointwise conversion of substitution images.

The example signature has a polymorphic identity constant and natural
numerals. Its concrete model interprets natural numbers, lists and function
types. It proves that distinct numerals are not convertible, that identity
is not the constant-zero function, and that capturing an older variable
changes meaning. Signature constants remain opaque to beta reduction even
when a particular model interprets one as identity.

## Reduction and confluence

`Step` is compatible beta reduction, allowing steps in both application
positions and under lambdas. `reduce` executes one deterministic leftmost
step, preferring a root redex. Lean proves both directions of its connection
to the relation: every returned step is valid, and if any compatible beta
step exists, the strategy returns a step. Thus `reduce t = none` is equivalent
to beta normality, not merely to the absence of a root redex.

`normalizeFuel` runs this strategy for a bounded number of steps. It returns
the current typed term and a `finished` flag. The flag is true exactly when
that returned term is beta normal. On exhaustion, the remaining term still
has a beta step. Every result is reached by beta reduction and is convertible
to the input, so evaluation is preserved even on exhaustion.

The confluence proof uses simultaneous parallel reduction. Substitution
preserves parallel reduction. Every parallel reduct of t reduces in parallel
to t's complete development, giving the diamond property. The reflexive
transitive closures of compatible and parallel beta reduction coincide in
the needed directions, yielding `betaConfluence`. Consequently any two
beta-normal reducts of a term are syntactically equal. Completed evaluator
runs agree regardless of their fuel budgets.

## Strong normalization and total beta checking

`StronglyNormalizing t` means that the reverse of compatible beta reduction
is accessible at t. `strongNormalization` proves this for every signature,
typed context and well-typed term. The theorem covers reductions under
lambdas and inside arguments that a root contraction could discard. It has
no hypothesis about fuel, termination, model validity or a chosen strategy.

The proof uses a reducibility predicate indexed by the simple type. At
non-arrow types it requires strong normalization. At an arrow it additionally
requires computable application after every typed renaming into another
context. This extra quantification keeps the invariant valid under binders.
The main steps are:

1. Show that renaming preserves and reflects compatible beta steps. Renaming
   cannot create a beta redex, even when it merges variable positions.
2. Prove closure of computability under reduction and renaming, and saturation
   of neutral terms whose immediate reducts are computable.
3. Prove beta expansion by accessibility induction on the body and argument.
   This accounts for every compatible reduction choice, not only the root.
4. Prove the fundamental substitution lemma: computable substitution images
   make every substituted term computable. Apply it to the identity
   substitution to obtain strong normalization.

`sufficientFuel` consequently proves that every term finishes within some
finite budget in the existing evaluator. `normalize` is a second executable
API with no fuel parameter. Its recursion uses the independently proved
well-founded beta relation. `normalizeCorrect` proves that it returns a
beta-normal reduct. The result preserves interpretation, is idempotent,
and agrees with every completed fuel-limited run.

`BetaEquivalent` is the reflexive transitive closure of forward and backward
beta steps. It has checked application and lambda congruence and substitution
preservation. Confluence and total normalization prove that two terms are
beta equivalent exactly when their normal forms are equal. Finite encodings
provide executable type and term equality; injectivity proofs retain result
types, binder types and explicit polymorphic instances.

`checkBeta` compares the resulting normal forms. Acceptance is equivalent
to `BetaEquivalent`, and rejection is equivalent to its negation. Accepted
comparisons also imply `Convert` and equality of interpretations. The checker
and total normalizer have kernel proofs and compiled execution regressions;
the compiled runtime itself is not verified by these proofs.

This decision procedure covers beta equivalence only. A regression checks
that `lambda x. f x` and the older f are eta-convertible while the beta-only
checker rejects their comparison. Thus a beta rejection must not be used as
evidence against full `Convert`. Use `checkBetaEta` for full conversion.

| Checked claim | Declaration in `Logic.HigherOrder` |
| --- | --- |
| Every typed term is strongly beta-normalizing | `strongNormalization`, `betaWellFounded` |
| The strategy has sufficient finite fuel | `sufficientFuel` |
| Total normalization returns a beta-normal reduct | `normalizeCorrect` |
| Evaluation is unchanged by total normalization | `normalizeSound` |
| Completed bounded runs agree with total normalization | `normalizeFuelAgrees` |
| Beta equivalence is equality of normal forms | `betaEquivalent_iff_normalize_eq` |
| Beta-checker acceptance and rejection are exact | `checkBeta_iff`, `checkBetaRejects` |

## Complete beta/eta checking

`BetaEta.Step` adds compatible eta contraction to beta reduction. Its eta
rule requires the function to come from the context outside the binder.
The executable `headEta` checks this condition using partial renaming:
`prune` removes a variable only when it is absent, including beneath nested
binders. Lean checks inverse laws and preservation under lifted renaming.
Removing a used variable fails; it never supplies an arbitrary replacement.

`BetaEta.strongNormalization` proves accessibility for every well-typed term
under the combined relation. The proof extends the type-indexed reducibility
argument to eta contraction. In particular, a lambda can now reduce to its
function, and a beta redex's function can eta-contract. Both cases are
handled in the accessibility and beta-expansion proofs. The argument does
not use the old beta normalizer, resource models or logical cut elimination.

`BetaEta.localConfluence` checks all overlaps of compatible steps. The
critical case `lambda x. (lambda y. b) x` joins a root eta step with a beta
step in the body. Substitution can duplicate reductions of an argument,
so joining paths use finite sequences rather than single steps.
Accessibility and local confluence give `BetaEta.confluence` by Newman's
argument. This proves uniqueness of beta/eta-normal reducts.

`BetaEta.normalize` is a total executable normalizer with no fuel input.
`normalizeCorrect` proves that the result is a normal reduct, and
`convert_iff_normalize_eq` proves that the existing `Convert` judgment is
exactly equality of these normal forms. `checkBetaEta` compares them using
the existing finite term encoding:

```text
checkBetaEta t u = true  <->  Convert t u
checkBetaEta t u = false <->  Not (Convert t u)
```

The checker covers arbitrary signatures, open typed contexts, polymorphic
constant instances, higher-order arguments and nested binders. Constants
remain opaque. The separate `BetaEtaSoundness` module proves preservation
of interpretation in the existing term models. Regressions exercise both
successful conversions and rejection of capture, dependent eta patterns
and distinct constants, including compiled execution.

No complexity or practical resource bound is claimed. This is strong
normalization of simply typed terms, not strong normalization of Logic
proof reductions. [Full typed quantified certificates](quantified-certificates.md)
now have checking, soundness and coverage. Executable cut normalization and
external certificate decoding remain separate tasks; the parser stays deferred.

| Checked claim | Declaration in `Logic.HigherOrder` |
| --- | --- |
| Every typed term is strongly beta/eta-normalizing | `BetaEta.strongNormalization`, `BetaEta.wellFounded` |
| Compatible beta/eta reductions are confluent | `BetaEta.localConfluence`, `BetaEta.confluence` |
| Total normalization returns a normal reduct | `BetaEta.normalizeCorrect` |
| Full conversion is equality of normal forms | `BetaEta.convert_iff_normalize_eq` |
| Acceptance and rejection are exact | `checkBetaEta_iff`, `checkBetaEtaRejects` |
| Normalization and acceptance preserve interpretation | `normalizeBetaEtaSound`, `checkBetaEtaValid` |

## Logical integration

The [higher-order linear fragment](higher-order-linear.md) now uses atomic
terms modulo beta/eta conversion inside all ordinary propositional
connectives. It checks resource soundness, cut elimination, term substitution
and theorem application. Algebraic completeness holds for arbitrary valuations
of conversion classes, rather than for the narrower term/resource models.
[Term quantification](higher-order-quantifiers.md) and its cut reductions are
now checked in the quantified layer, with [indexed completeness](higher-order-completeness.md).
The later predicate-quantified core has candidate cut elimination; see
[the candidate development](reducibility-candidates.md). Its proof is separate
from term reducibility and does not use a first-order formula-size cut measure.

The full function-space model is a model of this term calculus, not a settled
model class for higher-order resource logic. Later nominal layers attach
supported interpretations and ordered histories to these terms. Polymorphic definitions,
implicit instantiation, relational parametricity, type inference, general
recursive definitions, and a human-readable parser remain outside this
checked increment.

## Checked sources and dependencies

The sources are [types](../logic/Logic/HigherOrder/Types.lean),
[terms](../logic/Logic/HigherOrder/Term.lean),
[substitution](../logic/Logic/HigherOrder/Substitution.lean),
[conversion](../logic/Logic/HigherOrder/Conversion.lean),
[semantics](../logic/Logic/HigherOrder/Semantics.lean),
[conversion soundness](../logic/Logic/HigherOrder/ConversionSoundness.lean),
[reduction](../logic/Logic/HigherOrder/Reduction.lean),
[confluence](../logic/Logic/HigherOrder/Confluence.lean),
[reduction structure](../logic/Logic/HigherOrder/ReductionStructure.lean),
[computability](../logic/Logic/HigherOrder/Computability.lean),
[strong normalization](../logic/Logic/HigherOrder/StrongNormalization.lean),
[total normalization](../logic/Logic/HigherOrder/Normalization.lean),
[executable equality](../logic/Logic/HigherOrder/Equality.lean),
[beta checking](../logic/Logic/HigherOrder/BetaCheck.lean),
[normalization soundness](../logic/Logic/HigherOrder/NormalizationSoundness.lean) and
[models and separation](../logic/Logic/HigherOrder/Examples.lean).
Syntactic metatheorems do not import semantic validity.

The 101 public term-layer theorems have printed axiom reports and checked dependency
bounds in `logic/Tests/Axioms.lean`. Their dependencies are contained in
`propext`, `Classical.choice` and `Quot.sound`. The reduction definitions'
generated dependent matchers already carry `Classical.choice`; the audit
includes that dependency rather than attributing it to a normalization
assumption. There are no project axioms, proof holes or unchecked reduction
or conversion rules.

The additional [beta/eta reduction modules](../logic/Logic/HigherOrder/BetaEta/Reduction.lean),
[complete checker](../logic/Logic/HigherOrder/BetaEtaCheck.lean) and
[semantic bridge](../logic/Logic/HigherOrder/BetaEtaSoundness.lean) have
67 public theorem audits. Their checked bounds are: 12 without axioms,
17 using only `propext` and `Quot.sound`, two using only `propext` and
`Classical.choice`, and 36 using the three together. The principal results
use all three. As in the beta-only layer, dependent matchers account for
classical dependencies; no normalization assumption is introduced.
A transitive dependency audit separates the syntactic results from models,
old normalization results and object cut theorems.

A separate [nominal interpretation](nominal-higher-order-model.md) now uses
supported arrows with checked substitution and beta/eta conversion. The
full-space interpretation above remains valid for its original model class.
