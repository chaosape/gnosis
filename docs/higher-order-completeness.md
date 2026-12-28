# Completeness for higher-order term quantification

`Logic.HigherOrder.Quantified.Indexed` proves semantic soundness and
completeness for the checked quantified calculus, including all propositional
connectives and bang. Validity in its indexed algebraic model class coincides
with both full and cut-free derivability. The class respects beta/eta
conversion of terms and substitutions.

This is completeness for term-indexed linear algebras. It is not completeness
for the narrower class of full-function-space resource interpretations. A
checked counterexample separates the two classes.

## The model class

A `Doctrine S p` assigns an algebra to every ordinary typed context H. Each
algebra is a bounded commutative residuated linear algebra with additives and
an exponential, using the existing `AlgebraModel` laws. For a typed term
substitution from H to K, reindexing maps values in H to values in K.
Reindexing preserves the order, tensor, residual, units, additives and bang.
It respects identity and composition.

An additional conversion law requires pointwise beta/eta-convertible term
substitutions to induce the same map on every algebra element. Atomic
observations are indexed by conversion classes of terms of type p, and their
interpretation commutes with term substitution. Both requirements matter:
conversion should not merely hold for the atomic elements while arbitrary
algebra elements distinguish convertible substitutions.

Quantifiers are adjoints to weakening. If `wk` is reindexing into a context
extended by type s, the laws are:

```text
wk x <= y    iff    x <= all s y
ex s x <= y  iff    x <= wk y
```

Quantifiers also commute with lifted substitution. These equations are the
usual Beck-Chevalley condition. No model law refers to derivability, proof
certificates, cut elimination or the desired completeness conclusion.

`Doctrine.interpSubst` interprets formula substitution by reindexing.
`Doctrine.sectionMap` proves that substituting an actual typed witness
retracts weakening. It does not assume a witness exists at every type.
`allInstance` and `exInstance` derive the witness laws from the adjunctions.
`Indexed.soundness` checks every inference rule, including primitive cut,
against this algebraic interpretation.

The model class is indexed over the existing lambda terms modulo explicit
beta/eta conversion. It does not require full semantic function spaces or
identify formulas with Lean propositions. It also does not add formula-level
predicate variables or impredicative quantifier rules to the calculus.

## The canonical model

The canonical algebra at H consists of formulas in H modulo mutual full
entailment. Its order is one-assumption entailment; its operations are the
formula constructors. This particular model uses derivability internally.
The general model class is specified independently.

All operations descend to equivalence classes, and their algebraic laws are
proved from the explicit inference rules. Reindexing uses the checked
substitution theorem. Conversion invariance uses pointwise substitution
congruence, which is kept in the syntactic substitution module. Universal
and existential adjunctions are proved on representatives, then descend to
the quotient. The generic-variable instances require no fresh constants.

The truth lemma identifies the interpretation of any formula with its own
canonical equivalence class. Interpreting a linear context agrees with its
tensor packing, including `one` for the empty context. A derivation of that
packing reconstructs the original sequent from canonical validity.

The resulting checked declarations are:

| Declaration under `HigherOrder.Quantified.Indexed` | Meaning |
| --- | --- |
| `soundness` | Every full or cut-free proof is valid in every doctrine |
| `Canonical.truth` | The canonical interpretation is the formula's class |
| `Canonical.reflects` | Canonical validity yields a full derivation |
| `completeness` | Validity in every doctrine yields a full derivation |
| `valid_iff_provable` | Semantic validity equals full derivability |
| `valid_iff_cutFree` | Semantic validity equals cut-free derivability |
| `countermodel` | The canonical model refutes every underivable sequent |

Completeness itself uses the full calculus and does not assume cut
elimination. The cut-free equivalence additionally applies the independently
checked syntactic cut theorem. No search procedure, finite-model property or
decidability of derivability follows from these results.

## Resource models and the separation

Every existing `ResourceInterpretation S p` gives a doctrine. At context H,
the algebra consists of stable resource predicates indexed by term
assignments to H. Its operations are pointwise. Reindexing precomposes an
assignment with term evaluation. Universal and existential quantifiers range
over values of their simple type. Term conversion soundness proves the
new conversion law. All algebra and quantifier laws are checked.

`Resource.interpAgrees`, `contextAgrees` and `validAgrees` show that this
embedding preserves interpretations and sequents exactly, including empty
type domains and higher-order arrow domains.

This subclass is incomplete because pointwise conjunction and disjunction
validate additive distribution:

```text
A & (B + C) |- (A & B) + (A & C)
```

The checked separation uses three distinct closed numeral observations in
the example signature. Their evaluation defines a beta/eta-respecting
valuation into the existing six-element nondistributive diamond algebra.
The propositional soundness theorem refutes the translated sequent there.
Conservativity then excludes a quantified derivation, even one using cuts
and quantified intermediate formulas. The canonical doctrine refutes the
same sequent, whereas every resource-induced doctrine validates it.

The closed-scope diamond valuation is not claimed to be a constant doctrine.
Such a claim would need substitution naturality across all scopes; a free
observation variable can be instantiated by any closed observation. The
proof uses propositional conservativity and the canonical doctrine instead.

Thus `resourceIncomplete` refutes a general completeness claim for the
current resource class, already at the concrete example signature.
`resourceDoctrineSeparation` states the model-class separation directly.
A complete resource interpretation would need a different treatment of
additives; adding more term values or quantifiers does not repair it.

## Verification and open work

The [indexed modules](../logic/Logic/HigherOrder/Quantified/Indexed)
separate model laws, soundness, canonical algebras, completeness, resource
embedding and separation. Regression tests cover beta and eta reindexing,
canonical countermodels, empty domains, higher-order quantified identities,
interpretation preservation and the resource-completeness obstruction.

The axiom audit checks the principal model constructions as well as all new
public theorems. Indexed soundness and completeness use `propext` and
`Quot.sound`. Cut-free equivalence and the separation proof also use
`Classical.choice`. No project axioms or proof holes are used.

The later [quantified core](quantified-core.md) adds shared nominal histories
and predicate quantification. Its [typed certificate API](quantified-certificates.md)
checks beta/eta conversion and supports executable cut elimination.
The specification parser remains deferred.
