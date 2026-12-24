# Higher-order term foundation

`Lucifer.HigherOrder` now supplies a deeply embedded simply typed lambda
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

This decision procedure covers beta equivalence. Eta conversion has semantic
soundness but no normalization or confluence theorem here. A regression
checks that `lambda x. f x` and the older f are eta-convertible while the
beta-only checker rejects their comparison. Thus a beta rejection must not
be used as evidence against full `Convert`. A complete beta/eta procedure
remains open. [Propositional proof-certificate cut normalization](certificate-normalization.md)
is now executable; higher-order certificate normalization remains open. No
complexity bound is claimed for the total term normalizer; the fuel-limited
API remains available.

| Checked claim | Declaration in `Lucifer.HigherOrder` |
| --- | --- |
| Every typed term is strongly beta-normalizing | `strongNormalization`, `betaWellFounded` |
| The strategy has sufficient finite fuel | `sufficientFuel` |
| Total normalization returns a beta-normal reduct | `normalizeCorrect` |
| Evaluation is unchanged by total normalization | `normalizeSound` |
| Completed bounded runs agree with total normalization | `normalizeFuelAgrees` |
| Beta equivalence is equality of normal forms | `betaEquivalent_iff_normalize_eq` |
| Beta-checker acceptance and rejection are exact | `checkBeta_iff`, `checkBetaRejects` |

## Logical integration

The [higher-order linear fragment](higher-order-linear.md) now uses atomic
terms modulo beta/eta conversion inside all ordinary propositional
connectives. It checks resource soundness, cut elimination, term substitution
and theorem application. Algebraic completeness holds for arbitrary valuations
of conversion classes, rather than for the narrower term/resource models.
[Term quantification](higher-order-quantifiers.md) and its cut reductions are
now checked in the quantified layer, with [indexed completeness](higher-order-completeness.md).
Impredicative predicate substitution remains open: it can increase formula
size, so the existing first-order cut measure cannot simply be assumed sufficient.

The full function-space model is a model of this term calculus, not a settled
model class for higher-order resource logic. Nominal support and ordered
histories are not yet attached to the new terms. Polymorphic definitions,
implicit instantiation, relational parametricity, type inference, general
recursive definitions, and a human-readable parser remain outside this
checked increment.

## Checked sources and dependencies

The sources are [types](../lucifer/Lucifer/HigherOrder/Types.lean),
[terms](../lucifer/Lucifer/HigherOrder/Term.lean),
[substitution](../lucifer/Lucifer/HigherOrder/Substitution.lean),
[conversion](../lucifer/Lucifer/HigherOrder/Conversion.lean),
[semantics](../lucifer/Lucifer/HigherOrder/Semantics.lean),
[conversion soundness](../lucifer/Lucifer/HigherOrder/ConversionSoundness.lean),
[reduction](../lucifer/Lucifer/HigherOrder/Reduction.lean),
[confluence](../lucifer/Lucifer/HigherOrder/Confluence.lean),
[reduction structure](../lucifer/Lucifer/HigherOrder/ReductionStructure.lean),
[computability](../lucifer/Lucifer/HigherOrder/Computability.lean),
[strong normalization](../lucifer/Lucifer/HigherOrder/StrongNormalization.lean),
[total normalization](../lucifer/Lucifer/HigherOrder/Normalization.lean),
[executable equality](../lucifer/Lucifer/HigherOrder/Equality.lean),
[beta checking](../lucifer/Lucifer/HigherOrder/BetaCheck.lean),
[normalization soundness](../lucifer/Lucifer/HigherOrder/NormalizationSoundness.lean) and
[models and separation](../lucifer/Lucifer/HigherOrder/Examples.lean).
Syntactic metatheorems do not import semantic validity.

The 101 public term-layer theorems have printed axiom reports and checked dependency
bounds in `lucifer/Tests/Axioms.lean`. Their dependencies are contained in
`propext`, `Classical.choice` and `Quot.sound`. The reduction definitions'
generated dependent matchers already carry `Classical.choice`; the audit
includes that dependency rather than attributing it to a normalization
assumption. There are no project axioms, proof holes or unchecked reduction
or conversion rules.

A separate [nominal interpretation](nominal-higher-order-model.md) now uses
supported arrows with checked substitution and beta/eta conversion. The
full-space interpretation above remains valid for its original model class.
