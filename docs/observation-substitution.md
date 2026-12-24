# Resource formulas as observation templates

`HigherOrder.Quantified.ObservationSubstitution` replaces atomic observations
by resource formulas throughout a specification. Replacement preserves every
inference rule, including both quantifiers and bang, and preserves full or
cut-free mode. It can increase formula size without changing the calculus.

## What is being substituted

An `ObservationSubstitution S p` assigns a formula to each beta/eta class of
atomic terms, at every ordinary typed scope. It must commute with ordinary
term substitution. This naturality condition ensures that a replacement
remains coherent when a binder introduces a variable or a quantifier uses a
witness. It is an explicit mathematical property, not an unchecked rewrite
callback.

A concrete replacement is supplied by a template B with one free parameter
of type p. For an observed term t, substitute t for that parameter in B.
Beta/eta-convertible t and u yield the same formula, so this construction is
well defined on atomic conversion classes. B can contain all connectives,
bang and nested typed quantifiers.

For example, let `obs t` denote an atomic observation. The template
`obs x ** obs x` sends:

```text
obs a                         to  obs a ** obs a
all x. obs x -o obs x          to  all x. (obs x ** obs x) -o (obs x ** obs x)
```

A second template `all y. obs y -o obs x` keeps y local to the template and
substitutes only its observation parameter x. The parameter can itself be
an open term; lifting prevents capture. These examples illustrate typed Lean
data and do not define a parser syntax.

Replacement is simultaneous. The atoms inside the image of an atom are not
recursively replaced again. `compose` explicitly performs successive
replacements, and `compositionFormula` proves its action. Identity replacement
also has a checked action law.

## Exact expressive boundary

`templateRepresentation` proves that every natural observation substitution
is determined by the image of the sole observation variable in context
`[p]`. In particular, every replacement allowed by this API is equivalent
to a one-parameter template. This is a theorem about the current syntax,
not a restriction added just to make the proof work.

The replacement acts on every atomic observation. It does not selectively
replace one bound predicate variable P by an arbitrary resource formula
while leaving every other predicate untouched. The term language still
separates lambda terms from resource-formula constructors. Impredicative
predicate quantification and formula-valued lambda substitution remain open;
they need their own syntax, scope rules and metatheory.

## Derivations and resources

`termSubstitution`, `weakening` and `instantiation` prove that replacement
commutes with the operations needed by quantifier rules. `derivation`
transports every rule directly. Outer bang assumptions remain outer bang
assumptions, so promotion's whole-context condition is preserved. Exchange
maps every occurrence and retains multiplicity.

The transformation replaces both assumptions and conclusion. Transforming
`obs a |- obs a` with the pair template yields
`obs a ** obs a |- obs a ** obs a`; it does not prove
`obs a |- obs a ** obs a`. A regression still refutes the latter sequent.
Replacement preserves derivations, but is not asserted to reflect them:
a template can map every observation to `one`.

No new primitive inference rule is added. Formula size may grow, so the
existing size-preservation lemma for term substitution is not reused for
this operation. `cutFreeReplacement` first uses the independently proved
cut-elimination theorem and then transports the resulting cut-free rules.
`applyTheoremAt` replaces observations, instantiates ordinary variables and
applies a saved implication theorem, retaining all transformed linear
assumptions.

## Semantic interpretation

For indexed algebraic models, `Doctrine.replaceObservations` interprets each
new atomic observation as the old interpretation of its replacement formula.
Naturality proves that the new interpretation satisfies the model's atomic
substitution law. The underlying algebras and quantifier adjoints are fixed.
Interpretation and validity commute with this change.

For a resource model and a template B, `resourceTemplate` observes a value v
by evaluating B with its single parameter assigned v. The existing stability
theorem supplies the required stable-predicate proof. Term domains and the
resource composition operation are unchanged. `interpTemplate` and
`contextTemplate` prove the interpretation equations. The template
representation theorem extends this result to every natural observation
substitution, and `validReplacement` proves closure of resource validity.

These semantic results do not infer derivability from resource validity.
The [checked resource-incompleteness result](higher-order-completeness.md)
continues to apply.

## Verification

Syntax and proof transport are in
[FormulaSubstitution.lean](../lucifer/Lucifer/HigherOrder/Quantified/FormulaSubstitution.lean).
Resource interpretation is separate in
[ObservationSemantics.lean](../lucifer/Lucifer/HigherOrder/Quantified/ObservationSemantics.lean),
and algebraic revaluation is in
[Indexed/Observation.lean](../lucifer/Lucifer/HigherOrder/Quantified/Indexed/Observation.lean).
Regressions check nested binders, noncapture, composition, resource-sensitive
theorem application, semantic revaluation and rejection of unpaid duplication.

Together with indexed completeness, this increment adds 49 public theorem
audits and six audits of principal model/template constructions. All bounds
are checked in `Tests/Axioms.lean`. Dependencies remain within `propext`,
`Quot.sound` and `Classical.choice`; no project axioms or proof holes are used.
