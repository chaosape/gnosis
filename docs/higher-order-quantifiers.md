# Higher-order term quantification

`Logic.HigherOrder.Quantified` extends the higher-order atomic language with
universal and existential term binders under every propositional connective,
including `!`. Lean checks substitution, resource soundness, cut admissibility,
cut elimination, consistency and conservativity over `HigherOrder.Linear`.
This is a checked increment toward the intended full specification logic.

## Scope and syntax

`Formula S p H` separates three parameters: the polymorphic signature S, the
observation type p, and the ordinary typed variable context H. Atoms are terms
of type p modulo the existing explicit beta/eta conversion relation. The
constructors are atom, `one`, `**`, `-o`, `&`, `+`, `top`, `zero`, `!`, `all`
and `ex`. The two binders accept any simple type, including arrow types and
functions returning p. They can be nested arbitrarily inside other formulas.

For example, the informal specification below quantifies over a function
whose values are observed as atomic resources:

```text
all P : s -> p. all x : s. P x -o P x
```

This notation explains the Lean constructors; it is not a new parser grammar.
The type p is not Lean's `Prop`. Term variables of type `s -> p` can be
instantiated by typed lambda terms. They cannot yet be instantiated by
arbitrary resource formulas such as `lambda x. A x ** B x`. Connectives remain
formula constructors, outside the lambda-term language. Impredicative
formula-level predicate substitution remains an open design and proof task.

The linear context is a list of formula occurrences, with explicit
permutation rules that preserve multiplicity. All occurrences share H.
Splitting linear assumptions never splits ordinary variables. Nominal
histories, equality/freshness formulas and datatype binders are not yet
integrated into this syntax.

## Rules and eigenvariables

Let `wk` extend the ordinary variable scope by one type s. It shifts every
free variable in a formula or linear context without adding a resource.
The four rules are:

```text
H,s ; wk G |- A
---------------- allR
H ; G |- all s. A

H ; A[t/x], G |- C
------------------- allL
H ; (all s. A), G |- C

H ; G |- A[t/x]
---------------- exR
H ; G |- ex s. A

H,s ; A, wk G |- wk C
---------------------- exL
H ; (ex s. A), G |- C
```

The actual Lean context puts the newest variable at the head. In `allR`,
the older assumptions are weakened, so they cannot depend on the new
variable. In `exL`, the older assumptions and conclusion are both weakened.
The existential body appears directly in the extended scope. There is no
extra fresh-constant assumption and no global inhabitance requirement.
`allL` and `exR` require an actual well-typed term t in H.

Propositional rules keep their established context discipline. Promotion
requires the entire linear context to consist of bang formulas. Term
quantification does not make an assumption discardable or duplicable.
Primitive cut exists only in full mode; cut-free mode has no usable cut rule.

## Substitution and cut elimination

Capture-avoiding substitution lifts through both formula binders. Identity,
composition, weakening/instantiation interchange and preservation of formula
size are proved. Pointwise convertible substitution images act identically
on formulas, including beneath binders. `substituteDerivation` acts on every
assumption and the conclusion and preserves the derivation mode.

The cut proof adapts the existing first-order producer/consumer argument.
Its invariant permits every typed substitution instance of the consumer,
so commuting a cut through an eigenvariable rule extends the target scope
without losing the induction hypothesis. Term substitution does not change
the connective count used as cut rank.

A principal `all` cut instantiates the universal producer at the consumer's
term. A principal `ex` cut instantiates the existential consumer at the
producer's witness. Both reduce to the instantiated body, whose formula size
is strictly smaller. Nonprincipal quantifier cases lift substitution and
weaken the side context. Tensor and implication distribute the relevant
linear occurrences; additive branches retain their shared context.

Bang cuts use simultaneous removal of matching promoted assumptions,
followed by contraction of reusable producer contexts. A subtle binder case
cannot rely on a constant of every type to invert weakening: arbitrary
higher-order signatures need not provide such constants. The checked
`restoreStripWeaken` lemma instead restores any extra assumptions omitted
after weakening. Every such omission is a bang formula, so structural
weakening suffices. It does not assume that weakening reflects equality of
beta/eta classes. This argument handles both `allR` and `exL` and requires
neither a term inhabitance axiom nor a semantic cut assumption.

`cutAdmissible` replaces a displayed linear assumption with its cut-free
producer. `cutElimination` transforms any full derivation into a cut-free
proof of the same sequent. These are existence results in `Prop`, not an
executable certificate cut elimination procedure.

## Models, soundness and countermodels

The model class reuses `HigherOrder.Linear.ResourceInterpretation`: a
higher-order term model, a partial-commutative-monoid resource model and an
observation function into stable resource predicates. Arrow types use full
function spaces. Universals quantify over all values of their type at the
same resource; existentials require one such value at that resource. The
interpretations of tensor, implication and bang retain their established
resource meanings.

`interpSubstitution` relates syntactic substitution to environment evaluation.
`interpStable` establishes stability under discardable extensions, including
both binders. `resourceSoundness` proves validity of every inference rule,
including primitive cut, independently of the cut-elimination theorem.

Concrete models and checked refutations cover:

- Every signature has a model with singleton base/constructor interpretations
  and full function spaces. Observing any term requires exactly one token.
  Ordinary atoms cannot be copied, discarded, promoted or proved for free.
  `zero` is unprovable, even with primitive cut.
- `all x. x` still consumes one token in this model, as does `ex x. x`.
  The quantified resource counterexamples exclude copying the universal and
  discarding the existential.
- A model that observes numeral n as n+1 tokens distinguishes witnesses.
  `ex x. x |- 0` and `0 |- all x. x` are refuted, where 0 denotes an atomic
  numeral observation, not additive falsity.
- A signature whose constants have only base type 0 has a model with an empty
  base type 1. It refutes `all x : base1. one |- ex x : base1. one`.
  No witness-free existential rule or hidden domain-inhabitance law is used.

## Connection to existing proofs

`embedDerivation` transports all existing higher-order propositional proofs,
preserving mode and every context occurrence. `interpEmbed` preserves their
resource interpretation. Conversely, `conservative` proves that a full
quantified derivation between embedded propositional formulas yields a
cut-free derivation in the original calculus. After cut elimination, a
quantifier-free boundary excludes every quantifier rule; a structural
projection reconstructs the propositional proof. The projection's arbitrary
value on binders is never used on a quantifier rule.

`applyTheorem` and `applyTheoremAt` combine an implication theorem with an
argument, optionally after typed instantiation. Both retain the theorem's
linear assumptions and the argument's assumptions and return a cut-free
proof. A future Prover tactic can use these results without treating an
open theorem as an unrestricted fact.

## Verification and remaining work

The syntax, substitution, rules, cut proof, interpretations and rule soundness
are separate modules in
[`logic/Logic/HigherOrder/Quantified`](../logic/Logic/HigherOrder/Quantified).
Syntactic metatheory does not import resource semantics. Regressions cover
function-type quantification, beta/eta atomic conversion, both principal
quantifier cuts, bang cuts through both eigenvariable rules, theorem
instantiation, embedding and all counterexamples above.

All 103 new public theorems have printed axiom reports and checked dependency
bounds. Resource soundness uses `propext` and `Quot.sound`; cut elimination
and conservativity also use `Classical.choice`. No project axioms or proof
holes are introduced. The audit and regressions run through `make check`.

[Completeness for indexed linear algebras](higher-order-completeness.md) is
now checked for this quantified calculus. Its model class respects beta/eta
conversion of substitutions. Existing resource models embed with unchanged
validity, and a concrete additive-distribution separation proves that subclass
incomplete. The completeness claim does not extend to full-function-space
resource semantics.

[Uniform observation templates](observation-substitution.md) now replace
atomic observations by resource formulas under binders, with mode-preserving
proof transport and semantic revaluation. Their exact one-parameter scope is
proved. Still open: impredicative formula-level predicate substitution, complete automated
beta/eta checking, quantified proof certificates, inductive
integration, and their combined metatheory. The specification parser remains
deferred. No other Gnosis component is implemented by this increment.

The [supported nominal model class](nominal-higher-order-model.md) now has
checked soundness for this same inference judgment. Its arrows are finitely
supported functions. Its resource subclass is also proved incomplete by
additive distribution. This does not add generic binders to this judgment;
a later [combined equational calculus](higher-order-nominal-logic.md) now
checks that integration with independent soundness and cut elimination.
Its atom representation differs, and a general equivalence with this
quotient-based quantified syntax has not been proved.
