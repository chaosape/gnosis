# Combined typed nominal fixed-point kernel

Current follow-up: the [simultaneous inductive kernel](mutual-inductive-kernel.md)
now supplies actual family-call rules, family candidate representation and
cut elimination for strictly positive families with closed nesting. The older
modules described below retain their own statements and limitations. Dependent
nested capture and object predicate quantification remain unfinished.

`Lucifer.HigherOrder.Nominal.Inductive.Kernel` implements inductive formulas
inside the combined object judgment. Lean checks independent resource
soundness, cut elimination, consistency, and conservativity over the earlier
higher-order nominal equational calculus. This replaces the earlier
conditional rule interface for this specific extension. It does not complete
the full proposed Lucifer language.

## Syntax and rules

`Formula` and `Body` are mutually defined object syntax. Formulas retain
atoms, typed equality, freshness, `one`, `top`, `zero`, tensor, linear
implication, additive conjunction and disjunction, bang, ordinary universal
and existential quantification, and nabla. A new formula `Formula.mu b args`
calls a positive definition with an entire typed argument substitution.

`Body S N K G` has recursive calls from formal parameter context `K` into
term context `G`, fixed formula leaves, and positive occurrences under every
supported connective and binder. A linear implication's antecedent is a
fixed formula, so the recursive parameter cannot occur negatively there.
`b.fill i` replaces recursive calls by instances of an invariant `i`.

A definition has type `Body S N K K`. It closes over the explicit formal
parameters. Substitution into a call composes its arguments; it does not
substitute through the closed definition. All free data, including names,
must be passed through the typed arguments. Later ordinary parameters can
refer to earlier nominal constants through legal world maps. Nominal sorts
remain general-purpose types.

Both modes of `Derives` contain these rules, in addition to the previous
combined rules. Only the full mode has a cut constructor.

- Fold: from `w; G |- b[mu b](args)`, derive `w; G |- mu b(args)`.
  This preserves exactly the same linear context.
- Induction: from `parameterWorld K; b[I] |- I`, pointwise provable equality
  of `args` and `args'` in `w`, and `w; I(args'), G |- C`, derive
  `w; mu b(args), G |- C`.
  The step has one body assumption and no ambient linear resources. The
  consumer replaces exactly one selected occurrence. Arguments may alias;
  their equality does not identify or contract resource occurrences.

The induction invariant is any formula of the new language, including
formulas containing fixed points. It need not be smaller than the body.
Fold, unfold, invariant induction and equality of definition instances are
also checked as derived cut-free rules.

Nested definitions in fixed leaves and invariants are supported. They are
closed with respect to the enclosing recursive predicate parameter. Mutually
dependent nested binders, simultaneous recursive predicate families and
impredicative predicate quantifiers are not implemented by this syntax.

## Independent resource soundness

`Semantics`, `SemanticLaws`, `SemanticContext` and `Soundness` interpret
formulas in the existing inhabited class `Scoped.SupportedModel`. Models
provide nominal sets of supported values, supported arrows for all simple
types, and stable resource predicates over partial commutative monoids.
Generic quantification uses the established finite-support cofinite
interpretation. Equality and freshness use the shared legal environment.

Formula meanings are supported maps. A positive body gives a monotone
operator on supported relations indexed by its complete argument
environment. A fixed-point call denotes that operator's least relation at
the evaluated arguments. The supported interpretation agrees with the raw
formula/resource interpretation, and substitution commutes with both.

Fold soundness uses the fixed-point equation. Induction soundness uses
leastness with the meaning of the arbitrary invariant, and the step proof
is interpreted in every formal-parameter environment. Pointwise argument
equality gives equal argument environments. No syntactic cut theorem is
used in this semantic proof.

The existing concrete name-bag model inhabits this class. It establishes
consistency, failure of unrestricted resource deletion and duplication, and
failure of empty recursive definitions to produce a resource.

## Cut argument

The proof uses continuation candidates, not finite semantic unfolding.
Universal recursion already has a checked counterexample to finite-stage
exhaustion elsewhere in the library.

A candidate is indexed by a shared world, a typed argument substitution,
and a whole linear context. Its continuation tests quantify over every
future legal world map. Candidates are natural, closed under these tests,
respect pointwise argument equality, contain the singleton instance of
their formula, and reflect membership into cut-free derivability.

Least candidates are intersections of eligible pre-fixed candidates. The
new `muCandidate` theorem uses the actual fold and induction constructors;
there is no `InductionRules` hypothesis. Mutually recursive formula/body
interpretation establishes candidates for all new formulas and positive
bodies, including arbitrary inductive invariants.

`candidateSoundness` then interprets every constructor of `Derives`:

- Principal induction cuts use leastness with the interpreted invariant.
  The formal-world induction premise supplies pre-fixedness at every legal
  argument instance. Equality respectfulness handles the second argument
  substitution in induction-left.
- The cut constructor is interpreted by composing resource realizers.
  Candidate reflection gives `cutElimination`; it is not assumed in the
  interpretation of any rule.
- Commuting cases are handled by continuation naturality and context
  composition. Exchange uses list permutation and preserves multiplicity.
  Weakening and contraction apply only to reusable bang contexts.
- Ordinary quantifiers use ordinary extension and legal instantiation.
  Nominal blocks open all selected assumptions in one shared fresh world.
  Closed candidates support block scope discharge, including the empty
  block; no fresh-to-ordinary substitution is invented.
- Equality and freshness formulas use the closure of an empty-resource
  generator carrying the corresponding side fact. Test-left discharges
  that fact through a legal world map. Atom conversion is structural and
  independent of cut.

`cutElimination` proves existence in `Prop` of a cut-free derivation with
exactly the original world and end sequent. It is not an executable proof
normalizer or a certificate checker for the new syntax.

## Conservativity and completeness boundary

`embedDerivation` translates every old core rule, in either mode, into the
new judgment. `eraseCutFree` reflects proofs whose end sequents contain no
inductive formulas. A cut-free proof cannot introduce a principal mu rule
into such an end sequent. Combining this with cut elimination gives
`coreConservative`, including old-language proofs that used induction
internally before normalization.

Consequently the earlier invalid sequent `one & p |- !p` remains
underivable in the extended logic. This is checked by `noBangFromWith`.

Resource soundness is not semantic completeness. Pointwise resource
interpretations validate additive distribution while the calculus does
not derive it. `supportedResourceIncomplete` proves this obstruction for
the new kernel too, using conservativity. A completeness theorem needs a
suitable generalized algebraic or Henkin model class; claiming completeness
for the current pointwise resource class would contradict this theorem.

## Verification and remaining work

The root library imports the new examples and all supporting modules.
Regression tests cover the rules, actual eliminated cuts, nested invariants,
legal substitution, equality transport, quantification, synchronized names,
conservativity and negative resource examples. `Tests/Axioms.lean` prints
and enforces dependencies of every public declaration in the new modules.
It separately traverses the full constant graph of candidate soundness,
formula candidacy, structural conversion and resource soundness, rejecting
all dependencies named `cutAdmissible` or `cutElimination`.

Cut elimination, candidacy and structural conversion use only `propext`
and `Quot.sound`. Independent resource soundness and the semantic
countermodels additionally use `Classical.choice`, inherited from the
supported-set semantics. No project-specific axioms or unproved proof
placeholders are used.

Validation on 2026-12-23: `lake clean`, a clean `lake build` (722 jobs),
and `make check` all passed with warnings treated as errors. The increment
contains 36 kernel modules, 45 regression examples, and printed/enforced
bounds for 455 public declarations. The root check also ran the existing
CLI, certificate and executable-normalization regression suites. A source
scan found no proof placeholders, project axioms or unchecked implementation
overrides in the new modules.

The subsequent [predicate-template extension](predicate-templates.md) adds
explicit formula-valued predicate parameters, negative occurrences and
parameterized inductive bodies, with substitution, cut-free proof transport
and independent semantics. It instantiates into this kernel.

[Simultaneous-family semantics](simultaneous-definitions.md) now checks
heterogeneous positive families and kernel invariant obligations separately.
[Predicate candidates](predicate-candidates.md) additionally provide general
template candidate preservation and cut-independent proof transport, plus
family invariant continuations. General family-intersection representation
remains unresolved despite checked concrete solutions.
The subsequent [simultaneous kernel](mutual-inductive-kernel.md) supplies
family-call rules and their cut proof for strictly positive, closed-nesting
families. Remaining work includes dependent nested capture, object predicate
quantification, combined
algebraic completeness, and executable normalization/certificates.
The specification parser remains deferred. The other toolkit components
are unchanged.
