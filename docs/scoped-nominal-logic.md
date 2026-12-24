# Ordered histories inside linear formulas

This page records the initial scoped test fragment. The stronger
[equational nominal calculus](equational-nominal-logic.md) now supplies the
general equality rewriting and constraint elimination missing here, with
checked soundness and cut elimination. The separation theorems below still
apply to the initial rules.

`Lucifer.Nominal.Scoped` combines a shared ordered declaration history with
first-order linear formulas containing generic quantification at any depth.
It has semantic soundness, syntactic cut admissibility, cut elimination,
conservativity and concrete countermodels. This is an integration milestone,
not the full Lucifer logic. Its equality and freshness formulas currently
have introduction and discard rules only. General equality rewriting and
elimination of contradictory constraints remain open in this calculus.

## Histories and substitutions

A sequent has the form `H; G |- C`. `H` records ordinary and fresh typed
declarations in their introduction order; `G` is the linear resource context.
All premises of a resource split share the same history. The Lean lists for
`G` support explicit permutation, preserving every occurrence. They do not
impose an order of resource use. In contrast, declaration order in `H` is
intentional and affects freshness.

A finite list `N` designates the nominal sorts. Ordinary declarations can
have any sort. `ordinary s H` extends the history with an arbitrary value;
`fresh s allowed H` extends it with a name of an allowed nominal sort that
avoids every earlier value and the domain's fixed parameters. Nominal sorts
are not tied to addresses or memory layouts.

`History.Map` is a syntactic language of permitted substitutions. It has
identity, composition, ordinary instantiation, weakening by either kind of
declaration, and lifting beneath either kind. `History.legalSubstitution`
proves that every such map preserves legal environments. No semantic
validity premise is built into the inference rules. This map language is
sufficient for the checked reductions; it is not claimed to characterize
every possible semantics-preserving map or nominal permutation.

For example, the chronological history `#a, x` allows assigning a to x.
The history `x, #a` does not allow assigning x to a. The latter would turn
newest-name freshness into self-freshness. `noEarlierCapture` proves that
the offending raw typed substitution has no history-map witness.

`Apart H a t` is a separate syntactic judgment. A newly declared name is
apart from each earlier typed term, and apartness transports along a legal
history map. `Apart.sound` proves support avoidance in every legal model
environment. In particular, the regression suite checks the distinction:

- `all x. nabla a. fresh(a,x)` has a cut-free proof.
- `nabla a. all x. fresh(a,x)` is refuted by a concrete model.

The second sequent fails because the later x may be a itself. These are
schematic ASCII descriptions; they do not introduce a surface parser.

## Rules and resources

The formula language contains atoms, `one`, `A ** B`, `A -o B`, `A & B`,
`A + B`, `top`, `zero`, `!A`, typed ordinary quantifiers and `nabla`.
It also contains typed `equal(t,u)` and `fresh(a,t)` tests beneath any
connective. Formula substitution is defined for raw typed substitutions;
proof substitution requires a legal history map.

Ordinary universal-right and existential-left extend the history by an
ordinary declaration. Generic rules extend it by a fresh declaration.
The finite block rules from the synchronized calculus open all selected
generic assumptions using one name and the same resource split. They keep
both the selected bodies and all unselected linear assumptions.

A right equality test introduces `equal(t,t)` from a proof of `one` with
the same context. A right freshness test also requires `Apart` evidence.
Thus a successful test does not discard arbitrary paid resources:
`token |- equal(t,t)` is refuted. Test-left rules may discard the test
while retaining the rest of the context. They currently do not rewrite
terms or extract additional constraints from the test.

## Cut elimination

The cut invariant ranges over history maps rather than all raw typed
substitutions. Each ordinary eigenvariable step lifts an ordinary map;
each generic step lifts a fresh map. The ordinary principal quantifier
reductions instantiate only ordinary declarations. They may use an earlier
nominal variable as an ordinary witness.

The previous scope obstacle is resolved by the existing block-left rule
with an empty list of selected bodies. From
`fresh s H; weaken G |- weaken C`, it derives `H; G |- C`.
This is `restrictScope`. It closes an unused fresh scope without replacing
the fresh name by an arbitrary term. Its soundness chooses a name outside
both the finite semantic exception set and the previous history's support.

Principal generic cuts reduce to the smaller opened body, restore all
selected assumptions, and close the shared scope. Promoted multicut
retains opened bound bangs separately from the side occurrences removed
by cut. Consumer and producer commutations use the corresponding lifted
history maps. Principal test cuts reduce using the producer's proof of
`one`; this is a smaller derivation, not a smaller formula. Test-left
commutations retain the same test and history.

`cutAdmissible` accepts two cut-free premises and returns a cut-free proof
of the exact concatenated context. `cutElimination` handles every full
derivation. These are theorems in `Prop`; no executable normalization
algorithm for the new scoped formulas is claimed.

## Semantics and nonvacuity

The models reuse the first-order resource models with a `NameDomain` for
each designated nominal sort. Formula interpretations use the existing
stable resource predicates and cofinite generic quantification. Validity
quantifies over legal environments for the full ordered history.

An equality test denotes discardable resources whose two values are equal.
A freshness test denotes discardable resources together with a nominal atom
outside the support of its argument. A generic formula holds at resource r
when all but finitely many name choices satisfy its body at that same r.
Finite simultaneous opening intersects the relevant cofinite sets after
fixing the resource decomposition. It does not exchange an existential
resource split with cofinite quantification.

`History.inhabited` constructs a legal environment for every history in
the finite-bag model. Hence soundness is not vacuous. This model gives
consistency, rejection of self-freshness, and failures of resource copying,
discarding and unpaid reflexivity. The previous cancellation model and
its failure of generic tensor interchange remain relevant. A complete
finite-permutation nominal-set interface is still separate unfinished work.

## Conservativity and the next proof obligation

Embedding the synchronized syntax preserves every connective and binder.
Every synchronized proof embeds at any matching history. Conversely,
`forgetDerivation` projects scoped proofs back by replacing tests with
`one`. Together these prove `conservative` for test-free sequents.
The projection is a syntactic device, not the interpretation of tests.

`TestBoundary.lean` makes the remaining limitation explicit:

- `equalityTransportValid` proves that `equal(t,u), A[t] |- A[u]` is valid
  for every formula template and every legal environment.
- `noEqualityTransport` proves that even the variable/atomic instance is
  not derivable with the current rules. After forgetting the equality,
  the finite-bag model distinguishes the two differently named resources.
- `selfFreshEliminationValid` proves that `fresh(a,a) |- zero` is valid.
- `noSelfFreshElimination` proves it is underivable with these initial
  rules, by projection and consistency of the synchronized calculus.
- `testSemanticsIncomplete` consequently refutes completeness of the test
  fragment independently of additive distributivity.

The subsequently checked equational extension adds actual elimination of
equality/freshness constraints. The original design obligation was as follows. Simply adding semantic validity as a rule is not acceptable.
Equality rewriting changes side-context formulas, so commuting a cut past
that rule needs a new transport invariant respecting both equality and the
ordered history. The current projection to `one` cannot justify such a
rule: the projected rewrite would be invalid. Its replacement and the new
principal and commuting cases must be proved before advertising full
constraint logic. The equational extension now meets that obligation using reusable side
facts, proved assumption discharge, atomic congruence and test-free
conservativity. It adds no project axiom.

Higher-order terms are now included in the later
[combined equational calculus](higher-order-nominal-logic.md). Predicate
binders, inductive definitions inside ordinary formulas, general nominal
algebraic completeness and combined certificates remain unfinished. The specification parser remains
deferred.

## Checked files and verification

The implementation separates [history syntax](../lucifer/Lucifer/Nominal/Scoped/History.lean),
[environment laws](../lucifer/Lucifer/Nominal/Scoped/Environment.lean),
[formula syntax](../lucifer/Lucifer/Nominal/Scoped/Syntax.lean),
[inference rules](../lucifer/Lucifer/Nominal/Scoped/Derivation.lean),
[legal proof transport](../lucifer/Lucifer/Nominal/Scoped/Transport.lean),
[cut elimination](../lucifer/Lucifer/Nominal/Scoped/Cut.lean),
[semantics](../lucifer/Lucifer/Nominal/Scoped/Semantics.lean),
[soundness](../lucifer/Lucifer/Nominal/Scoped/Soundness.lean),
[conservativity](../lucifer/Lucifer/Nominal/Scoped/Embedding.lean),
[countermodels and theorem use](../lucifer/Lucifer/Nominal/Scoped/Metatheory.lean)
and the [test boundary](../lucifer/Lucifer/Nominal/Scoped/TestBoundary.lean).

`Tests/Axioms.lean` prints and enforces dependency bounds for 148 new public
declarations. They use only `propext`, `Classical.choice` and `Quot.sound`;
no project axioms or proof placeholders are permitted. The 27 new regression
examples cover ordered scopes, later aliases, mixed sorts, generic/test
cuts, resource countermodels, conservativity and the explicit test boundary.
Validation passed with `lake clean`, a fresh `lake build` (432 jobs), and
root `make check`, including the complete regression suite, CLI tests,
ASCII validation and enforced axiom bounds.
