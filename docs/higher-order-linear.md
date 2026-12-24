# Higher-order atoms in linear formulas

`Lucifer.HigherOrder.Linear` integrates the checked lambda-term language into
the propositional linear calculus. It supports `one`, `**`, `-o`, `&`, `+`,
`top`, `zero` and `!`, with explicit inference rules, cut elimination and
resource soundness. Universal, existential, generic and inductive binders
are not constructors of this propositional syntax. The separate
[quantified extension](higher-order-quantifiers.md) now supplies universal and
existential binders under all connectives, with soundness, cut elimination and
conservativity over this layer. The later [combined nominal calculus](higher-order-nominal-logic.md)
checks generic quantification and equality with higher-order terms.
Inductive formula integration remains open.

## Syntax and conversion

A formula is indexed by a signature S, a chosen observation type p, and an
ordinary typed term context H. An atom is a term of type p, modulo the
existing explicit beta/eta conversion relation. The surrounding formula
syntax is an inductive tree of linear connectives. The observation type p
is an object-language simple type, not Lean's `Prop`.

`atom_eq_iff` proves that two atomic formulas are equal exactly when their
terms satisfy `HigherOrder.Convert`. This uses a quotient of the syntactic
equivalence relation. It does not identify terms merely because they have
equal values in one model or because a proposed equation looks valid.
Connectives remain explicit syntax; for example, `A ** one` and A are not
identified by the representation.

Beta/eta conversion works inside atomic terms and under any surrounding
linear connective. For example, if f is an older free variable, the
following informal specifications have the same atomic formula:

```text
observe ((lambda x. x) value)
observe value

observe (lambda x. f x)
observe f
```

These examples explain binding and conversion, not a parser grammar. The
second pair uses weakening to enforce that the newly bound x is absent
from f. A regression uses eta conversion in an argument to a higher-order
predicate, inside tensor and bang formulas. The beta-only checker correctly
rejects that pair even though the explicit beta/eta proof establishes its
atomic equality. No full beta/eta decision procedure is claimed.

The typed term context H is shared throughout a derivation. The linear
context V is a list of formula occurrences. Splitting V never splits H.
Ordinary term-variable reuse does not copy a resource assumption. Exchange
preserves multiplicity, and only outer bang assumptions support weakening
and contraction. Nominal declarations are not yet included in H.

## Inference rules and cut

The reusable core is `Lucifer.Labelled`, an explicit propositional calculus
parameterized by an arbitrary atom-label type. Its rules are the same as the
established propositional calculus, including the whole-context promotion
condition and explicit primitive cut in full mode. The higher-order
instance uses conversion classes as labels. It introduces no new logical
axiom or semantic side condition.

The cut proof uses a finite abstraction theorem. For the assumptions and
conclusion of a sequent, enumerate their atom labels and translate them to
natural-number atoms. Transport the entire derivation through this map,
apply the established propositional cut-elimination theorem, and reconstruct
a labelled derivation by formula substitution. The proved round trip is
exact on every assumption and on the conclusion. Unknown internal indices
can reconstruct as `one`; the established substitution theorem accounts
for this, and no sequent occurrence is removed.

This proof preserves free/full mode under both translations, and handles
empty label types as well as repeated labels. Classical equality of labels
is used inside the metatheoretic finite-abstraction proof. It is not an
executable equality algorithm for beta/eta classes.

Principal and commuting cut cases are inherited from the verified
propositional calculus: tensor and implication cuts reduce to their
components, additive cuts retain the shared-context discipline, and bang
cuts use the existing reusable-context argument. Term conversion only
identifies atoms; it creates no additional connective or cut case. The cut
proof has no dependency on semantic validity. Resource soundness handles
full derivations, including cut, independently.

## Substitution and theorem use

`substituteDerivation` instantiates ordinary term variables in every
assumption and in the conclusion, preserving the derivation mode. Conversion
is stable under term substitution, so substitution is well defined on atom
classes. Formula substitution has checked identity and composition laws.
Pointwise convertible substitution images produce equal resource formulas.

`applyTheorem` combines `V |- A -o B` with `D |- A` to obtain a cut-free proof
of `V ++ D |- B`. It retains all resources from the saved theorem and its
argument. Instantiation and application can therefore be composed without
treating an open theorem as a closed reusable fact.

## Models and the scope of completeness

A `ResourceInterpretation` contains a higher-order term model, a resource
model based on a partial commutative monoid, and an observation function
mapping values of p to stable resource predicates. Term conversion
soundness makes this function well defined on atom classes. Formula tensor
is resource composition, and linear implication is its residual. The
remaining connectives and bang use the existing stable-predicate algebra.
`resourceSoundness` proves validity of every derivation in this model class.
`interpSubstitution` relates syntactic instantiation to environment
substitution, including higher-order argument values.

The class has a concrete inhabitant using the example lambda-term model and
natural-number token resources. Every observed value requires exactly one
strict token. `tokenNoDuplication` and `tokenNoDiscard` refute copying and
discarding. General syntactic results also rule out promoting an ordinary
atom, proving an atom from no assumptions, and proving `zero`.

The labelled calculus has algebraic soundness and completeness for arbitrary
valuations of labels in the established algebraic model class. Hence the
higher-order instance is complete for arbitrary algebraic valuations of
beta/eta conversion classes at a fixed term context. This is deliberately
broader than valuations induced by higher-order term models and resource
observations. Completeness for that narrower class is not established, and
the existing resource-model incompleteness results still matter.

## Checked boundary and remaining work

The [labelled rules](../lucifer/Lucifer/Labelled/Derivation.lean),
[finite abstraction](../lucifer/Lucifer/Labelled/FiniteEncoding.lean),
[cut proof](../lucifer/Lucifer/Labelled/Cut.lean) and
[algebraic completeness](../lucifer/Lucifer/Labelled/Completeness.lean)
are separate from the higher-order
[syntax and substitution](../lucifer/Lucifer/HigherOrder/Linear/Syntax.lean),
[theorem use](../lucifer/Lucifer/HigherOrder/Linear/Metatheory.lean),
[resource semantics](../lucifer/Lucifer/HigherOrder/Linear/Semantics.lean) and
[countermodels](../lucifer/Lucifer/HigherOrder/Linear/Countermodels.lean).

All 57 new public theorems have printed axiom reports and checked dependency
bounds in `lucifer/Tests/Axioms.lean`. Dependencies remain within `propext`,
`Classical.choice` and `Quot.sound`. There are no project axioms or proof holes.

Term quantification is checked in the conservative quantified extension.
Next steps are predicate substitution by formulas, nominal and inductive
integration, and their corresponding new cut and soundness proofs. Formula substitution for predicates can change
formula shape and size; the present atomic abstraction does not settle
those cut cases. The quotient API currently takes typed Lean data and
conversion proofs. Full beta/eta automation, certificate serialization and
a human-readable specification parser remain separate work.
