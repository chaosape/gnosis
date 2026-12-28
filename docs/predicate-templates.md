# Typed predicate templates

Current follow-up: the [simultaneous inductive kernel](mutual-inductive-kernel.md)
now supplies actual family-call rules, family candidate representation and
cut elimination for strictly positive families with closed nesting. The older
modules described below retain their own statements and limitations. Dependent
nested capture and object predicate quantification remain unfinished.

`HigherOrder.Nominal.Inductive.Kernel.Predicate` adds explicit predicate
parameters and formula-valued substitution over the combined inductive
kernel. Parameters can occur positively, negatively, or in both positions.
They can also occur inside parameterized inductive definitions. Instantiation
produces an actual kernel formula, whose existing soundness and cut-elimination
theorems apply.

This increment does not add an object predicate quantifier. A Lean theorem
quantifying over assignments is a metatheorem about substitution, not a proof
of an object formula `forall P. A`. The full logic remains unfinished.

## Syntax and scope

`Slot P K` selects a predicate parameter from an ordered list `P` of typed
argument contexts. Its arguments have context `K`. Slots are explicit
constructors, independent of term variables and nominal declarations.
`Template S N P G` is formula syntax with those predicate parameters and term
context `G`. A hole supplies a slot and a typed substitution from its formal
arguments into `G`.

Templates contain all current kernel connectives and term binders. Fixed
leaves may contain any kernel formula, including equality, freshness and
inductive formulas. Template substitution does not replace the kernel's
signature predicate symbols: it replaces the explicitly selected slots.

`Definition S N P K G` describes a positive recursive body with external
predicate parameters `P`. An external parameter may occur in the domain of
`-o`; the distinguished recursive parameter cannot. A nested template `mu`
may refer to external parameters, but it is still closed with respect to the
surrounding definition's recursive parameter. This preserves the kernel's
closed-nesting restriction. It does not implement mutually dependent nested
fixed points or simultaneous recursive families in the combined kernel.

An assignment maps each slot of arity `K` to a kernel formula in term context
`K`. Instantiation substitutes its actual term arguments capture-avoidantly.
A replacement maps slots to templates over another predicate context.
`Template.bind` and `Definition.bind` implement simultaneous replacement,
including replacement inside a definition body. Term substitution into a
`mu` call only changes its actual arguments; predicate replacement can change
the definition itself. The two operations have distinct jobs.

Checked laws include:

- Identity and composition for term substitution and predicate replacement.
- Commutation of term substitution with replacement and instantiation.
- Instantiation of a replaced template equals composed instantiation.
- Predicate weakening followed by opening restores the original template.
- Lifting replacement across a predicate slot preserves identity and
  composition, and commutes with opening and weakening.

These are equalities of deeply embedded syntax. No parser or implicit Lean
binder is being used as the object predicate binder.

## Variance and proof transport

`Template.Related` and `Definition.Related` record the proof directions needed
at each occurrence. At a hole of arity `K`, the required implication is a
cut-free proof in `parameterWorld K`. An implication domain reverses that
direction. Bidirectional equivalence therefore permits arbitrary occurrences;
a one-way implication permits only occurrences of the matching polarity.

`Template.mapProof` derives one instantiated template from one occurrence of
the other. `Definition.mapProof` additionally transports the positive recursive
argument. Tensor splits the two component resources; additive conjunction
shares the same premise context; bang uses the existing promotion and
dereliction rules. Term binders use the checked eigenvariable transport,
and nabla uses the shared-world generic rule.

The [candidate extension](predicate-candidates.md) now proves this transport
without invoking a cut theorem. It interprets the input implications as
candidate inclusions, transports them through the template's variance, and
uses identity membership and cut-free reflection. Local fixed points compare
operators on each eligible pre-fixed candidate. The standard `mapProof`
entry points use this proof; their former fold/cut composition is no longer
needed. The principal and commuting cut cases of the object language remain
those of the [combined kernel](combined-inductive-kernel.md).

`transportCutFree`, `transportProvable` and `equivalentProvable` extend this
to entire sequents. Assumptions are contravariant and the conclusion is
covariant. Every assumption occurrence is retained, including repeated
formulas; exchanges preserve multiplicity. A full input derivation can be
made cut-free before transport, and the result is cut-free.

`checkVariance` is an executable syntactic check with a separate Boolean
direction for every predicate slot. `varianceMap` and `varianceSequent`
turn a successful check and the corresponding implications into cut-free
proofs. `varianceBind` proves that these certificates compose under
replacement; term substitution leaves variance unchanged.

This check is sufficient, not claimed complete. For example, `P -o P` has
mixed occurrences and fails both one-direction checks. It still permits
replacement using bidirectional equivalence. Two nested implication domains
reverse polarity twice, and the regressions check that case.

The negative tests establish more than rejection by this checker.
`noCovariantAntecedent` refutes

```
(zero -o zero) |- (one -o zero)
```

while `zero |- one` has a cut-free proof. The first sequent would allow a
closed proof of `zero`, contradicting the concrete-model consistency theorem.
`notEveryTemplateMonotone` consequently refutes unrestricted covariant
replacement. The existing no-discard, no-duplication and `one & p |- !p`
regressions remain in the project checks.

## Independent resource interpretation

`Valuation M P` assigns each slot an arbitrary supported relation on its typed
argument environment. These relations need not be denoted by a kernel
formula. Templates and definitions have supported-map interpretations and
raw resource-predicate projections. Least fixed points use the existing
supported relation lattice.

`meaningInstantiate` and `interpInstantiate` identify this interpretation
with kernel interpretation when the valuation comes from formulas.
`meaningBind`, `interpBind` and `meaningSubstitution` prove the general
substitution laws, including at arbitrary supported valuations and under
fixed points. `operatorMonotone`, `leastFixed` and `leastInduction` justify
the recursive interpretation.

`Template.interpMap`, `Definition.evaluateMap` and `semanticVariance` prove
semantic variance independently of derivability. The recursive argument is
positive even when an external parameter is negative. The fixed-point case
uses semantic least-fixed-point induction over supported relations. An audit
traverses the transitive dependencies of these semantic results and rejects
any cut-admissibility or cut-elimination theorem. The executable variance
syntax is in a separate module that does not import proof transport.

Resource soundness does not imply completeness here. The combined kernel's
additive-distribution obstruction still rules out completeness for its
pointwise supported resource model class. A generalized algebraic model and
truth lemma for the full intended language remain open.

## Verification and remaining work

The root library imports this extension. The regression suite contains 52
new examples, covering heterogeneous predicate arities, higher-order term
arguments, all/ex/nabla scope, replacement inside definitions, nested lists,
variance composition, repeated linear assumptions, semantic substitution and
invalid covariance. The axiom suite prints and enforces dependency bounds
for all 119 explicit public declarations in the 15 new modules.

Verification for this increment ran `lake clean`, a clean `lake build`
(752 jobs), and root `make check`, all successfully with warnings treated as
errors. The root check also ran ASCII validation, existing executable
cut elimination regressions, certificate CLI tests and the transitive dependency
audits. A source scan found no proof placeholders, project axioms or unchecked
implementation overrides in the new modules.

Syntax and the executable checker have no axioms. The syntactic substitution
and proof-transport theorems use at most `propext` and `Quot.sound`. The
supported semantic interpretation and the consistency-based counterexample
also use `Classical.choice`. These are Lean's standard logical dependencies;
there are no new project axioms or proof placeholders.

The subsequent [simultaneous-family extension](simultaneous-definitions.md)
checks positive heterogeneous recursive specifications, joint supported
interpretation, Bekic decomposition and kernel-checkable mutual invariant
obligations. It adds no object family-call rule.

Remaining logic work includes actual predicate-quantifier syntax and rules,
its substitution theorem on derivations and principal/commuting cut cases,
integration with the checked simultaneous kernel, dependent nested inductive
binders and their cut proof, and combined algebraic completeness.
Predicate quantification must also account for the support of predicate
values in ordered nominal worlds. Existing term-quantifier rules cannot be
reused just by calling a predicate slot an ordinary term variable.

The next increment should define that extended judgment and its precise
model class, prove substitution and soundness, then establish its candidate
or reduction argument before claiming cut elimination. The current template
laws supply the binding and variance foundation; they do not discharge those
new obligations. Executable certificates for the combined kernel remain
separate work. The specification parser and other toolkit components remain
deferred.
