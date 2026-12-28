# Induction in the predicate-quantified calculus

## Checked result

`PredicateWorld.Binding.Quantified.Induction` provides typed signed-positive
least predicates in the existing quantified calculus. Definitions may capture
ordinary variables and predicate parameters. Bodies may contain all existing
connectives, higher-order term quantifiers, impredicative predicate quantifiers,
shared nominal binders, equality and freshness. Nested definitions may capture
outer recursive predicates. This is a derived impredicative encoding, not a new
primitive fixed-point constructor in `Derives`.

The following results are checked:

- Constructor introduction, unfolding and invariant induction, with cut-free
  conclusions and no assumed monotonicity or fixed-point theorem.
- Signed variance for arbitrary respectful world-indexed candidates, through
  every constructor, independently of cut and resource semantics.
- Preservation of parameter variance by the least-predicate encoding, allowing
  repeated finite nesting with captured outer parameters.
- A finitely supported semantic least predicate. In every legal mixed
  environment it is a fixed point and is below every supported pre-fixed
  invariant, including invariants not given by formulas.
- Semantic minimality for every semantic argument, including non-denotable
  values. This minimality proof is independent of candidates, soundness and cut.
- Cut elimination and soundness inherited from the established quantified core
  for the expanded formulas and their derived rules. No new inference axiom or
  assumption about induction is added.

The increment has 14 modules, 29 regression statements and 140 individually
bounded axiom audits. The principal theorems use only `propext` and `Quot.sound`.
Two resource non-derivability examples additionally use `Classical.choice`
through the existing concrete bag countermodel.

## Binding and encoding

An `Operator S N P G K` is a deep formula with predicate context `K :: P`
and term context `K ++ G`. The head predicate slot is recursive. The leading
term variables are its formal arguments; the rest are captures. `fill body X`
replaces that recursive slot by a captured predicate template `X`, protecting
its formal arguments. Predicate arities can be heterogeneous lists of simple
types.

In schematic ASCII, write `F[X](args)` for filling the body and applying it.
The encoding is:

    least F args = forall X. (!(forall formalArgs. F[X](formalArgs) -o X(formalArgs))) -o X(args)

`allArguments` closes the formal arguments in the order required by the typed
de Bruijn context. `leastAt` is an application, `least` is its captured
predicate template, and `obligation F X` is the universally quantified closure
formula. Substitution, predicate renaming, opening and eigeninvariant equations
are literal formula equalities, not just semantic equivalences.

Only the closure obligation is boxed. The resource represented by `least F
args` remains linear. Its introduction rule consumes exactly one occurrence
of `F[least F](args)`. Its elimination rule consumes exactly one occurrence of
`least F args`. Constructor introduction requires `Positive F`; invariant
elimination itself does not require positivity. `inductionUnder` permits its
closure proof to depend on an explicit reusable specification context, and
`inductionLeft` composes invariant elimination with a continuation while
preserving the remaining linear context. Every assumption moved into a boxed
closure obligation has a `Reusable` certificate.

## Positivity and the candidate argument

`Variance mask sign formula` is a deep signed-occurrence certificate. Implication
reverses the sign in its domain. A marked recursive predicate can occur only
with positive total sign. Thus `(X -o C) -o C` is permitted; `X -o one` is
rejected. A predicate binder adds an unmarked slot and preserves marks on older
slots. Term and generic binders preserve the mask. Fixed leaves contain no
new predicate slots.

`UnderContext es x y` compares candidates in all future syntactic worlds while
adding the transported reusable context `es`. Reusable formulas are precisely
the existing boxes and pure tests. The tensor, implication, exponential and
binder lemmas account for this prefix explicitly. Contraction never applies
to arbitrary linear resources.

`Variance.candidates` proves signed candidate inclusion. `Positive.maps` then
uses represented proof candidates to obtain monotonicity of source entailment
under a reusable prefix. This last bridge uses the already proved core cut
theorem. It does not assume an inductive cut theorem. The constructor proof
introduces a fresh invariant, maps the represented resource into that invariant
under its boxed closure obligation, and applies closure. Unfolding follows by
induction into `F[least F]` using constructor closure and monotonicity.

The nesting theorem checks variance of captures by following the two domain
sign reversals in the encoding. It supplies a compositional proof for nested
bodies; it is not an automatic compiler for legacy family specifications.
Captured-parameter variance and positivity of the locally recursive slot are
separate certificates. Nesting a formula does not waive the positivity
requirement for that formula's own constructor rule.

## Semantic and cut dependencies

`Semantics` defines `Prefixed` using the independently defined resource
interpretation. A pre-fixed invariant validates its closure obligation on every
discardable resource. In particular, the obligation can be boxed at the monoid
unit. Instantiating the encoded universal predicate with this invariant gives
`leastBelowPrefixed`. Abstraction and captured substitution extend it to all
semantic arguments in `semanticLeastBelowPrefixed`.

`Agreement` applies the independent core soundness theorem to the derived
constructor and unfolding proofs. `Positive.semanticFixedPoint` therefore
uses source proofs and core cut; it is not claimed to be cut-independent.
`Positive.semanticLeastness` combines that checked closure with independently
proved minimality. No model law assumes the desired least fixed point.

The dependency-graph audits distinguish three boundaries:

- Signed candidate variance and nested variance use neither cut nor resource
  semantics.
- Semantic minimality uses neither cut, candidate interpretation nor derivation
  soundness.
- Derived source rules and semantic fixed-point agreement may use quantified
  core cut, but use no legacy nominal/positive/mutual cut proof.

There are no additional primitive principal or commuting cut cases: expansion
uses the existing term/predicate quantifier, exponential and implication rules.
The existing Girard-candidate theorem covers those rules, including cuts whose
cut formula is an encoded inductive predicate. This establishes proof existence
in `Prop`. A [separate algorithm](quantified-certificates.md#total-executable-cut-elimination)
computes cut-free certificates.

## Regression coverage and remaining work

Examples include empty and cons resource chains with invariant induction,
including induction under a reusable specification context;
a typed path capturing both an arbitrary binary edge predicate and a destination;
a changed recursive argument under an existential term binder; positive
recursion under predicate and generic binders; double-negative positivity;
a nested definition capturing outer recursion; and rejection of negative
recursion. The path constructor consumes the edge and the remaining path.
A constant-body inductive wrapper transfers concrete bag countermodels for
illicit duplication and discarding. A full-mode cut through the wrapper is
eliminated by the core theorem.

The subsequent [finite-family extension](quantified-families.md) now provides
heterogeneous simultaneous rules and semantic leastness. It translates old
signed equations with resource meanings preserved. The later
[deep integration](deep-legacy-embedding.md) transports every old positive
proof and expands all compound fixed leaves. The [signed source elaborator](signed-source-elaboration.md)
accepts every existing positive template System. [Combined algebraic completeness](combined-algebraic-completeness.md)
now covers this encoded induction together with predicate binders, shared
generic blocks and equality in a mixed-history doctrine class. Later work
checks total executable cut elimination and
[termination of innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination).
Full legacy conservativity and termination of the original sweep alone
remain open. The specification parser remains deferred.
