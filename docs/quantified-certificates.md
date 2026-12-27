# Typed certificates for the full quantified core

The certificate interface covers all 37 constructors of
`Binding.Quantified.Derives`. It adds no object inference rules. Its syntax,
executable checks, soundness and coverage are machine-checked in Lean.
The specification parser remains deferred.

## Representation and boundary

`Certificate.Tree m h g c` is data in `Type`. Its indices fix the proof mode,
mixed declaration history, linear context and conclusion. The tree includes
propositional rules, term and predicate binders, shared-name generic blocks,
cut, pure facts, contradiction and equality rewriting. Induction uses the
existing predicate encodings; there is no new primitive induction rule.
Older fixed leaves retain their existing opaque treatment.

Constructors cannot mix incompatible sequents or histories. Exchange carries
an explicit `Permutation` tree, and assumed facts carry a `Member` position.
Both are finite data with separate correctness and coverage proofs. In
particular, exchange preserves duplicate occurrences. Predicate replacements
and argument substitutions use the existing syntax with finite typed domains.
Instance checking visits every variable position, including captured ones.

This is an intrinsically typed certificate API. Constructing a value relies
on Lean's type checker to establish its indices. The existing syntax also
retains proofs of nominal-sort membership. It does not carry arbitrary
`Derives`, `Entails`, `Apart` or `InstanceEquality` proofs as certificate fields.
A transitive audit checks that separation, including constructor fields.

There is no decoder from untyped trees, JSON or bytes into this API yet.
Consequently this result is not a standalone checker for arbitrary external
files. Such a decoder must validate typing, indices and claims; its correctness
will need a separate proof. Rejecting malformed external input is not delegated
to the Boolean checker on values that are already typed.

## Executable checks

`Tree.check` traverses the tree and returns a Boolean. Most constructors use
their typed structure and recursively check the premises. Three classes of
side conditions require additional checks:

- Promotion checks that every assumption is a box or a pure equality/freshness
  test. Arbitrary linear predicates, `one`, and `one & p` do not pass.
- Cut checks that the mode is `full`. A tree can contain a cut constructor in
  `free` mode, but the checker rejects it.
- Equational leaves run the complete `checkBetaEta` procedure. Failed
  conversions propagate through fact reasoning and formula rewriting.

`FactTree` includes assumed facts, conversion, symmetry, transitivity,
replacement in a typed term context, history freshness and freshness
congruence. `ApartTree` records the original fresh declaration and each legal
history map. `ConflictTree` records a derivation of a self-freshness fact;
it does not try to decide arbitrary theory consistency.

`InstanceTree` records the common formula body, two term substitutions,
the shared predicate replacement and one fact certificate for each argument.
`allVars` checks those finitely many certificates. Its coverage proof uses
constructive finite selection, not an executable choice from a Lean proof.

The checker is total on typed certificate data. It does not search for proofs.
No practical complexity or memory bound is claimed; conversion checking and
repeated certificate subtrees can be expensive.

## Checked guarantees

For every mode, signature, allowed nominal sorts and mixed history:

```text
p.check = true -> Derives m h g c
(exists p : Tree m h g c, p.check = true) <-> Derives m h g c
```

The first statement is `Tree.sound`; the second is `accepted_iff`, using
`complete`. Coverage includes every derivation constructor, not merely a
selection of regression examples. These proofs do not depend on resource
soundness, cut elimination or algebraic completeness.

Coverage is a proposition asserting the existence of certificate data.
It does not extract executable data from an arbitrary erased Lean proof.
Rejection concerns the supplied tree only: another certificate for the same
sequent may pass. A regression rejects a bad rewrite certificate for `one`,
even though `oneR` proves that sequent.

`Tree.hasCut` inspects accepted or rejected trees. `Tree.freeHasNoCut` proves
that an accepted tree in `free` mode contains no cut nodes. The separate
`Semantics` module proves `Tree.valid`, using exactly the existing supported
resource models and legal-environment hypotheses.

## Cut-free existence and full normalization

The separate `CutFree` module combines checker soundness, the established
candidate cut theorem and certificate coverage:

```text
p : Tree full h g c
p.check = true
  -> exists q : Tree free h g c,
       q.check = true and q.hasCut = false
```

`Tree.cutFreeExists` proves this statement. It is not a program that returns
q. No executable full certificate normalizer has been implemented. A choice
operator applied to this existence proof would not satisfy that requirement.

Full normalization still requires an algorithm proved to succeed on every
accepted input, preserving the exact sequent and history and returning
accepted output without cuts. The bounded implementation below does not yet
have that eventual-success or termination theorem. Impredicative predicate substitution and the cut proof's
candidate invariant remain relevant; a formula-size decrease alone is not
a justified termination argument. Strong normalization of a specified proof
reduction relation remains a further, distinct theorem.

## Executable transport and bounded reduction

The next increment computes certificate transformations in `Type`.
`FactTransport` maps finite fact, conflict and equality-instance evidence.
`TransportResult` records output data, preservation of acceptance, and exact
preservation of the cut-presence flag. `Tree.transport` covers all 37 tree
constructors under legal mixed-history maps. It transports terms, predicate
captures and shared fresh-name blocks together. It preserves multiplicity.

Acceptance preservation is deliberately one-way. Replacing an ordinary
variable by a term can turn a false conversion claim into a true one. A
regression transports the rejected claim `x = 0` under `x := 0` and checks
that the resulting claim is accepted. No theorem asserts preservation of
rejection under substitution.

`Instances` computes all four principal quantifier substitutions: universal
and existential term instances, and universal and existential predicate
instances. Predicate witnesses can contain further predicate binders and
captured terms. The output has the exact instantiated sequent and preserves
acceptance and cut presence. These definitions use certificate transport,
not a choice of data from an object derivation.

`Principal` computes these root cut reductions:

- Identity on either side, and `oneR` against `oneL`.
- `tensorR` against `tensorL`, and `lolliR` against `lolliL`.
- The two conjunction projections and two disjunction injections.
- Promotion against dereliction, weakening and contraction.
- All four term/predicate introduction-elimination pairs.

Tensor and implication reductions construct explicit exchange certificates
and retain each linear occurrence. Quantifier reductions instantiate the
appropriate producer or consumer certificate before constructing the
remaining cut. Impredicative instantiation need not decrease formula size.
Unsupported shapes return the input tree unchanged. No new object rule is
introduced by this transformation.

`Tree.sweep` visits the entire original tree. At a cut it invokes the
occurrence-sensitive consumer traversal described below, which uses producer
commutations and principal reductions. Generated cuts wait for another pass. `Tree.reduce fuel`
performs at most the supplied number of passes, stopping immediately once
no cuts remain. Both are total programs and preserve
acceptance and the exact sequent and history. `Tree.normalizeWithin fuel`
first checks the input and returns successful output only when the result
has no cut nodes. Its result is an accepted certificate in `free` mode.
`Mode` proves that reclassification preserves checking when no cuts occur;
reclassifying a tree with cuts does not hide them from the checker.

This is a bounded normalization attempt, not full executable cut elimination.
`none` means rejected input or remaining cuts. It does not mean the sequent
is underivable. The earlier `oneL`/`oneL` boundary example now normalizes.
The former pure-fact and principal generic-block boundary examples also now
normalize. The compound producer-rewrite example and a rewritten compound identity
now normalize too; their direct cut-free proofs remain recorded alongside
them. Rejected promotion and insufficient fuel are separate
failure cases. No eventual-success claim is made.

## Commuting conversions and reusable contexts

`Focus a ds rest` marks one occurrence of `a` in `ds`; deleting that occurrence
leaves `rest` in its original order. It distinguishes identical formulas at
different positions. `Permutation.pullback` transports the marker backward
through exchange and constructs a permutation of the remaining occurrences.
`Focus.split` identifies which side of a tensor or implication context split
contains the marker. These computations require no equality test on formulas.
Their typed outputs enforce multiplicity, and `Focus.length` checks that
exactly one entry is removed.

`Tree.consumerCut p q focus` returns a tree for `g ++ rest |- c` from a
producer `p : g |- a` and a consumer `q : ds |- c`. It is structural recursion
on the original consumer, with checked acceptance preservation. It can leave
cuts in its output. `Tree.producerCut` handles a producer's left rules before
using the principal reducer. Neither operation uses an object cut theorem.

The implemented cases are:

| Position | Checked transformations |
| --- | --- |
| Producer | Exchange; unit, tensor, implication and additive left rules; exponential left rules; term/predicate universal and existential left rules; generic block elimination; pure-test weakening/contraction; absurdity |
| Consumer, nonprincipal occurrence | Exchange; multiplicative/additive rules, including both sides of split contexts; exponential left rules; term and predicate rules; pure-test left rules; fact introduction |
| Consumer promotion | Move inward for an accepted promotion or pure prefix with reusable context. Commute other producers first |
| Generic block side context | Lift the producer into the same fresh history, perform the selected cut and rebuild the block |
| Rewriting/contradiction linear side context | Preserve the pure fact prefix and route only the selected linear occurrence |

`Scope` implements ordinary-variable, predicate-variable and fresh-name
history extensions for certificates. Binder commutations use these checked
extensions and then restore the outer history. Generic side-context
commutation never opens each resource in a separate nominal world.

`Reusable` inspects formulas to distinguish boxes from pure equality/freshness
tests. It computes weakening and contraction of an entire reusable context,
using explicit permutations for contraction. Both preserve acceptance and
cut presence. These functions require the Boolean reusability check; they
cannot discard or duplicate an arbitrary linear predicate or `one`.
Promotion/weakening and promotion/contraction now use them as principal cut
reductions. The root reducer has sixteen principal patterns in total.

## Principal shared-name and pure-fact cuts

`Generic` handles principal cuts of a `blockR` producer against either block
rule. `Focus.unmap` recovers the selected body without assuming that the map
is injective. The transformation cuts the selected open body in the same
fresh history as all other block bodies. It then closes the combined block
and exchanges the exact remaining resources into their original order.
Generated body cuts wait for another sweep; this step alone need not be
cut-free.

`FactSplice` replaces one selected assumption occurrence inside finite fact
evidence. It handles conversion, symmetry, transitivity, congruence, history
facts and freshness congruence. The same operation substitutes evidence in
contradiction certificates and every variable entry of an equality-instance
certificate. Membership positions distinguish identical assumptions; no
formula or fact equality decision is needed.

`PureConsumer` groups four existing uses of a pure fact prefix: fact evidence,
contradiction, rewriting and pure weakening. It is an algorithmic adapter,
not a new inference rule. `PureCut` composes a fact producer with that prefix
and handles pure contraction. For a `facts` producer, its pure assumptions
replace the selected occurrence. For `factR`, closed evidence is substituted
while the original proof of `one` remains as a unit cut. Contraction copies
only closed evidence, consuming the producer's linear resource proof once.
The transformation never assumes that an arbitrary producer context can be
discarded or duplicated.

## Executable producer rewriting

`FactCongruence` computes application and simultaneous-substitution evidence.
It abstracts the finite source variables, uses unary term congruence, and
checks the required beta conversions. `FactRewrite` applies this evidence to
equality and freshness facts while retaining the source assumptions.

`RewriteHead` exposes the outer connective of an instance certificate. The
connective may come from an arbitrary captured predicate replacement. Formal
arguments are related by computed term congruence; captures keep identical
images. Term-binder lifting uses a legal history map. Predicate-binder lifting
preserves the mixed history. Existential witness instantiation transports the
finite equality evidence and restores the original fact prefix.

`RewriteIntroduction` pushes rewriting through tensor, implication, both
additives, promotion, both term quantifiers, both predicate quantifiers and
the shared-name generic block. Unit rewrites use pure weakening. Tensor shares
only the pure fact prefix and contracts it after combining the two original
linear contexts. Implication reverses argument equality and introduces a cut
on that argument, then rewrites the result. This is a reduction step, not a
claim that its output is already cut-free. Pure fact producers are handled by
finite evidence transformation; a factR producer's proof of `one` is consumed
once through a unit cut.

`RewriteCommuting` moves rewriting through exchange and the nonprincipal left
rules, including ordinary, predicate and generic scope crossings. The pure
prefix is routed explicitly around each linear occurrence. `IdentityExpansion`
exposes one layer of any deep formula's identity certificate. Its acceptance
and absence of cuts are checked for every formula; fixed opaque leaves stay
opaque. `Tree.rewriteStep` applies this expansion only to an identity directly
under rewriting. It does not expand every identity in the proof tree.

The original `rewriteProducerBoundary` and `rewrittenIdentityBoundary` now
normalize. Tests also cover captured replacements with beta-reducing
arguments, all introduction pairs, scoped commuting cases, and pure equality
and freshness evidence. The algorithms still have fallback branches and no
theorem states that every accepted cut-containing tree makes progress.

Residual-case testing also found an accepted factR/promotion cut that did not
finish: the pure fact's producer used `[one]`, which cannot enter promotion.
`Tree.factorFactResource` now separates closed fact evidence from its proof
of `one`, consuming that proof once outside the consumer. This is justified
for every consumer and is covered by an accepted regression.

Rewriting can introduce smaller cuts into a cut-free subtree. Continuing to
sweep an already cut-free whole tree would therefore lose success. The runner
now stops at that point. `Tree.reduceCutFree` proves literal preservation of
a cut-free input for any fuel; `Tree.reduceAdd` proves composition of bounded
runs; `Tree.reduceStable` proves that extra fuel leaves a cut-free result
literally unchanged. These theorems do not assume input acceptance, but they
do not prove that any arbitrary input reaches such a result.

The next required theorem is eventual success for the actual runner:
for every `p` with `p.check = true`, there exists a finite `fuel` such that
`(p.reduce fuel).val.hasCut = false`. First characterize possible residual
cuts and justify progress of the strategy, revising it if a residual accepted
case is found. Then prove eventual success using a normalization argument
that supports impredicative substitution. Formula size alone is insufficient.
The existing candidate theorem proves existence of some cut-free derivation;
it does not prove that these concrete passes reach one. A fuel-free executable
runner must have its termination justified before it replaces bounded search.
Strong normalization of every sequence in a specified reduction relation is a
separate, stronger claim.

## Exact termination obligation

`Certificate.Termination` defines the runner's guarded step:
`Next q p` means `p.hasCut = true` and `q = p.sweep.val`. Successor comes
first, matching Lean's accessibility relation. `Terminates p` means that
some finite fuel makes the actual `reduce` result cut-free.

`terminates_iff_accessible` proves `Terminates p <-> Acc Next p`.
Acceptance is preserved by each step. On accepted trees,
`allAcceptedTerminate_iff_wellFounded` proves that success for every input
is equivalent to well-foundedness of `AcceptedNext`. This is an exact
characterization of the missing theorem, not a proof of either global claim.
The relation has a successor whenever cuts remain, even if the sweep does
nothing. This guard characterization is not a progress theorem.

`normalizeWithinSome_iff` characterizes bounded API success exactly: the
input passes the checker and that run's output has no cuts.
`terminates_iff_success` connects finite reduction success to the public API
for accepted inputs. `normalizeWithinStable` proves literal equality of the
returned result after any additional fuel once a run succeeds.

An explicit rejected tree is a fixed point of the sweep with a cut remaining.
`selfLoopNotTerminates` proves that it never reaches cut-free output. The
API rejects it before reduction. Thus unrestricted well-foundedness on all
raw trees is false; the required global theorem concerns accepted trees.
A separate runtime regression accepts and normalizes an impredicative
self-instantiation of `forall P, P -o P`. Its successful bounded run is a
regression, not a kernel proof of general normalization.

The next candidate argument must retain the actual certificate and justify
accessibility for every accepted input. The existing continuation candidates
forget proof trees and supply only cut-free existence. A proof for this
deterministic strategy would still not establish strong normalization of
all possible proof reductions.

The new algorithms and their preservation proofs have a transitive audit
excluding object derivations, entailment/freshness proofs, certificate
coverage, object cut theorems, candidates and resource models. Existing
syntactic conversion correctness is used to justify transported conversion
checks. The candidate cut theorem proves existence of normal output but is
not used to manufacture executable output.

## Proof-specific candidate reflection

`Certificate.Candidates` now retains the input tree, its exact context and
its formula at a fixed shared history. Its pole `Normal p` means that `p`
is accepted and the actual runner reaches cut-free output after finite fuel.
Tests are actual normalizing consumer certificates. Orthogonality requires
termination of the explicit `Tree.cut p q`, preserving all side resources.

The following results are checked:

- Saturating any normalizing seed preserves normalization of the same input
  tree. Testing against identity proves this; no object cut theorem is used.
- Saturation is monotone, idempotent and least among closed predicates above
  the seed. Tests of a seed and its saturation agree.
- Arbitrary intersections are candidates and satisfy the greatest-lower-bound
  laws. Even an empty intersection is bounded by `Normal`, so it cannot
  contain a rejected or looping tree.
- Identity belongs to every saturated candidate, not only formula-generated
  ones. Requiring each consumer test to normalize makes this true even for
  the empty seed, without assuming global normalization.
- Accepted cut-free trees give a concrete seed at every history and formula.
  `normalCandidate` is the largest candidate; membership in it still needs
  an actual finite-success proof. It does not establish membership of every
  accepted input.

`Tree.sweep` now evaluates a cut's producer, then its consumer, before the
root interaction. Cut-free subtrees are literal fixed points. Rewriting is
exposed on demand when eliminating a cut against a rewritten producer.
Nested rewrites recursively expose their inner rewrite; omitting this case
produced an accepted exact self-loop. `RewriteDemand.nestedTerminates` now
checks finite success for that input. No inference rule changed.

`IdentityTermination` preserves both identity-cut termination equivalences.
Literal one-step identity erasure now requires a cut-free premise. These
results follow from the evaluation order, rather than skipping active inputs.

`Tree.normalizeAccessible` executes the same strategy without fuel when given
acceptance and accessibility. `Saturated.normalize` supplies these proofs from
candidate membership. The output has the original history and sequent, is
accepted, and is cut-free. A checked finite-fuel agreement theorem connects it
to `normalizeWithin`. Every successful bounded run has the same output, and
the result is independent of which candidate membership witness was used.

The evaluator uses Lean 4.37's standard `Acc.recOn'`. Its logical definition
uses the standard well-founded recursion infrastructure, whose dependencies
include `Classical.choice`; Lean's checked compiler simplification implements
the recursive computation. The program does not choose a certificate from
object cut-free existence or use an unchecked termination annotation.

This is a checked computational saturation and reflection layer, not the
complete reducibility proof. Transport for arbitrary members is checked.
`Interpretation.interpretation` now gives the history-indexed formula
interpretation over arbitrary admissible predicate parameters.
`interpretation_substitute` and `interpretation_rename` check captured term
substitution and predicate renaming. `InterpretationReplacement` constructs
generated replacement parameters with checked substitution, renaming and
transport laws. `interpretation_replace` proves formula-interpretation
naturality beneath every constructor. Full adequacy remains open. There is no
theorem that every accepted certificate belongs to these candidates, no
unconditional executable normalizer for all accepted inputs, and no
strong-normalization theorem for arbitrary reduction sequences.

## Constructor and reduction proof status

`ConstructorTermination` checks termination preservation for all 26 unary
constructors, including rewrite. `BinaryTermination` proves the corresponding
result for tensorR, lolliL, withR and plusL. Their member theorems target the
maximal normalizing candidate and retain the constructor's checker conditions;
they are not adequacy for a formula interpretation.

`CutEvaluation` checks the actual strategy laws:

- Sweeping a producer preserves and reflects termination of the whole cut.
- Sweeping a consumer does so when the producer terminates.
- Termination of a cut entails termination of both premises.

`CandidateReduction` derives forward reduction and accepted backwards
expansion for arbitrary saturated candidates and their tests. Candidate
membership is equivalent before and after any bounded run of an accepted
input. These are proved closure properties, not additional candidate axioms.
They do not yet prove closure under composing arbitrary reducible cuts.

`SeedTransport` covers accepted cut-free seeds and their four principal
substitutions. `TransportBoundary` retains a regression for the former
eager-rewrite counterexample. The general proof below covers active trees
and arbitrary saturated candidates.

`ImpredicativeIdentity.chainTerminates` proves actual termination for every
finite chain applying polymorphic identity at its own quantified type.
This is an unbounded family of genuine impredicative cuts; it is not a proof
for arbitrary predicate bodies or arbitrary captured candidate assignments.

Regressions cover the former nested-rewrite self-loop, six rewrite nesting
depths, 100 composed cuts, and fuel-free execution of the impredicative family.
The 32 additional strategy declarations have checked axiom bounds and transitive
dependency audits excluding object proofs, old cut theorems, old candidates,
coverage and resource models. Bounds are `propext`, `Classical.choice` and
`Quot.sound`; some declarations require fewer.

## Sources and verification

The sources are in
[Certificate](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/Tree.lean):
`Structural`, `Facts`, `Tree`, `Check`, `Complete`, `Semantics` and `CutFree`,
plus `FactTransport`, `TransportResult`, `Transport`, `Instances`, `Exchange`,
`Mode`, `Principal` and `Reduction`. The commuting increment adds `Focus`,
`ReductionResult`, `Scope`, `Producer`, `Consumer` and `Reusable`. The shared-name
and pure-fact increment adds `Generic`, `FactSplice`, `PureConsumer` and
`PureCut`. Producer rewriting adds `FactCongruence`, `FactRewrite`,
`RewriteHead`, `RewriteIntroduction`, `RewriteCommuting` and `IdentityExpansion`.
Regressions in `logic/Tests/Regression.lean` cover linear multiplicity,
promotion, both modes, shared generic resources, term and predicate
instantiation, eta conversion, freshness, contradiction and rewriting.

The original 24 public theorems have `#print axioms` reports and checked dependency
bounds. Eight use no axioms, two use only `propext`, one uses `propext` and
`Quot.sound`, and thirteen use `propext`, `Classical.choice` and `Quot.sound`.
The principal soundness and coverage results use those three existing Lean
axioms. The term checker already has classical dependent-matcher dependencies;
no project axiom or assumed normalization result is introduced.

Separate dependency audits check that executable certificate data contains
no object proofs, and that checking and coverage are independent of object
cut and model semantics. Only the separately named semantic and cut-free
existence bridges use those metatheorems.

The new increment adds 18 audited declarations, including the four
proof-carrying instance functions. Four use `propext` and `Quot.sound`, one
uses `propext`, and thirteen use `propext`, `Classical.choice` and `Quot.sound`.
These are bounds on Lean proofs and dependent matchers, not a runtime choice
operator selecting normal forms.

The commuting increment adds fourteen audited declarations. Two use no
axioms, two use only `propext`, one uses `propext` and `Quot.sound`, and nine
use `propext`, `Classical.choice` and `Quot.sound`. The dependency audit checks
constructor fields as well as types and definitions. It excludes object
proofs, candidate cut, certificate coverage and resource models.

The original runtime suite contains 16 acceptance and five rejection cases.
Transport has eight accepted cases plus conversion-repair and mode checks.
The bounded suite now has 19 successes and two failure cases. Commuting and
exponential tests add 16 producer cases, 19 consumer/exponential cases, and a
check that swapping equal formulas moves the marked occurrence. The latter
include both sides of splits, binder crossings, generic side contexts,
rewriting, and contraction of a mixed box/fact context.

The shared-name and pure-fact increment adds sixteen audited declarations.
Four use no axioms, one uses only `propext`, and eleven use `propext`,
`Classical.choice` and `Quot.sound`. The same transitive separation audit
excludes object proofs, cut theorems, certificate coverage and models.
Five generic and ten pure-cut runtime cases cover shared occurrences, real
freshness evidence, retained linear resources, pure contraction, contradiction
and equality-prefix substitution. A separate test checks positional evidence
splicing for duplicate assumptions. The former compound producer-rewrite boundary
has both an accepted input and an accepted direct cut-free certificate, and
the runner now finishes it.

Producer rewriting and runner stability add twenty-four audited declarations.
Their dependencies are bounded by `propext`, `Classical.choice` and `Quot.sound`.
The transitive audit excludes object derivations, entailment/freshness proofs,
certificate coverage, cut theorems, candidates and resource models. These are
proof and dependent-matcher dependencies, not a choice operator selecting
executable output. The added runtime suite has 22 normalization cases,
13 identity-expansion shapes and a cut-free stability regression. Exact total-normalization claims remain open.

`make check` passed all 1508 build jobs, regressions, CLI tests and
axiom/dependency audits, including the termination/API increment. `make ascii` and `git diff --check` passed.
No build configuration or toolchain changed.

The termination/API increment adds sixteen checked axiom bounds and a
transitive dependency audit. All sixteen use only `propext`, `Classical.choice`
and `Quot.sound`. The audit excludes object derivations, cut theorems,
candidate interpretations, certificate coverage and resource models.

The candidate/reflection increment audits 34 declarations, including the
actual evaluator. Each uses only `propext`, `Classical.choice` and `Quot.sound`.
The transitive audit excludes object derivations, object cut theorems, the old
proof-existence candidates, certificate coverage and resource semantics.
Regression proofs cover identity-cut termination for arbitrary chain lengths,
identity membership in arbitrary candidates and rejection by the empty
intersection. Runtime checks execute 64 identity cuts without fuel and a
cut-free seed. These tests do not establish general constructor adequacy.

Latest validation for candidate reflection: the focused module builds,
`lake build Logic`, and `make check` passed. The full build completed 1514
jobs; all regression, CLI and axiom/dependency checks passed. `make ascii`
and `git diff --check` passed. No toolchain or build configuration changed.

Latest validation for unary preservation and the transport investigation:
focused module builds, focused regressions, `lake build Logic` and
`make check` passed. The full build completed 1520 jobs; regressions, CLI tests
and all axiom/dependency audits passed. `make ascii` and `git diff --check`
passed. The later transport checkpoint below supersedes this investigation.

## Interpreted connective and quantified interaction update

The proof-specific layer now has interpreted candidates for `one`, `**`,
`-o`, `&`, `+` and `!` over arbitrary saturated inputs. Checked principal tests cover
active premises, both tensor resources, both additive branches, and reusable
exponential weakening/contraction. These are not the full fundamental lemma.

All four principal quantifier cuts now have checked termination equivalences
to their exact normalized-instance residuals. The residual instantiates the
normalized eigenbody; substituting into the original active body is a different
operation. The remaining world-indexed interpretation must prove the needed
captured-substitution law for this residual. It is not a new candidate axiom.

## Shared generic block candidates

`Certificate.GenericCandidates` closes the shared-name generic block
introduction and elimination pair. `blockIntro` already places a checked
`blockR` premise into the saturated candidate for the block formula.
`blockLeftTest` shows that every normalizing continuation tested against the
opened body is a test of the saturated block candidate against `blockL`.
The result applies to arbitrary saturated inputs, arbitrary side contexts and
an arbitrary continuation result reachable by weakening the closed context.

The proof follows the executable order. It reduces the `blockR` premise and
the `blockL` continuation, then proves termination of the actual principal
interaction. The supporting wrappers preserve the exact exchange, split and
shared-name history, so this is a statement about the real reducer rather than
only its cut-free interpretation. The theorem does not establish full sequent
adequacy or a total normalizer. A concrete shared-name unit regression checks
the candidate test, cut termination and bounded normalization through the
actual reducer.

The generic-block checkpoint axiom report covered 180 interpreted-connective,
quantifier, transport and interpretation bounds. The added generic-block declarations use
only `propext`, `Classical.choice` and `Quot.sound`. Its transitive dependency
audit excludes object proofs, old candidates, object cut theorems,
certificate coverage and resource models.

`Certificate.ClosedGenericCandidates` integrates this generic introduction
and elimination pair with the closed formula interpretation.
`closedAssignment_fresh_apply` proves that the fresh closed assignment acts
as the identity on the opened body. `closedCandidate_nabla` identifies the
closed interpretation of `.nabla` with the saturated block candidate over
that opened body. `closed_blockIntro` places every checked introduction
premise member into the closed candidate, and `closed_blockLeftTest` proves
that every normalizing one-step continuation test is a `blockL` test of the
closed candidate. The result covers arbitrary shared-name contexts and
continuations. It does not establish full sequent membership, arbitrary
assumption contexts, rewriting, pure-fact cuts or executable normalization.

## Quantified elimination tests and fixed equality facts

`Certificate.UniversalCandidates` checks the term and predicate universal
elimination cuts. Each proof reduces the eigenbody producer and the
instantiation consumer, transports membership from the eigenbody to the
official instance candidate, and applies the principal termination equation.
The transported candidate remains a separate operation, so this is not an
assumption that the two candidates are definitionally equal.

`Certificate.ExistentialCandidates` checks the term and predicate existential
elimination cuts. The statement keeps a per-witness family of candidate tests
as an explicit hypothesis. The executable proof reduces the chosen witness
producer and the instantiated consumer, uses the corresponding witness test,
and applies the principal termination equation. The result does not derive
those tests from the formula interpretation or prove captured substitution.

`Certificate.FixedCandidates` proves that an accepted tree belongs to a
cut-free candidate exactly when the actual runner terminates. For equality and
freshness, `facts` evidence forms a cut-free seed. A `factR` conclusion
inherits termination from a member of the unit candidate. This covers those
introduction shapes. It does not yet prove that `factL` is a test of the
fixed-leaf candidate, that arbitrary rewriting preserves membership, or that
a cut against an equality or freshness producer normalizes. Full sequent
membership remains open.

`Certificate.ClosedFixedCandidates` connects those results to the formula
interpretation. It constructs the identity assignment for closed histories and
proves that checked equality and freshness `facts` evidence and `factR`
resources belong to the actual closed formula interpretation. This still does
not establish assumption contexts, pure-fact consumer adequacy, rewrite
adequacy or cut adequacy.

`Certificate.PureFactCandidates` defines the saturated semantic candidate
generated by checked `facts` evidence and resource-carrying `factR` seeds.
The resource seed must use a member of the unit candidate. It proves membership
for both seed forms. `factLeftTest` proves that `factL` is an elimination test
of this semantic candidate. The proof reduces the continuation, then treats
the finite seed by weakening or the resource seed by the checked unit cut.
`factCandidateBelowCutFree` proves containment in the opaque cut-free
candidate. It does not prove equality, a `factL` test against the opaque
candidate, or arbitrary assumption-context and rewrite adequacy.
`ClosedPureFactCandidates.closed_factCandidateMember` carries every semantic
candidate member into the actual closed formula interpretation through the
closed assignment cast. It does not reverse this membership implication.

## Explicit contradiction constructor adequacy

`Certificate.AbsurdCandidates` proves that every accepting explicit
contradiction certificate belongs to every saturated candidate. The result
allows an arbitrary retained linear suffix and conclusion. Its supporting
theorem follows the actual consumer traversal through every constructor. It
keeps the fresh-history transports for ordinary, predicate and shared-name
binders, proves the exact context casts for the transported absurd-fact
certificate, and handles pure fact, contradiction and structural cuts by
their real elimination routes. The public membership theorem first normalizes
the consumer, evaluates the resulting producer/consumer cut, and uses the
checked sweep equation and cut-reduction equivalence to return to the original
cut. This proves constructor adequacy for `absurdFacts`. It does not prove
equality or freshness cut adequacy, arbitrary pure assumption contexts,
rewriting adequacy or normalization of all accepted inputs.

The quantified-test, fixed-fact, closed-interpretation, closed-generic,
pure-fact and absurd-fact checkpoint has an axiom report with 221 bounds.
The new declarations use only `propext`,
`Classical.choice` and `Quot.sound`. The transitive dependency audit excludes
object proofs, old candidates, object cut, certificate coverage and resource
models.

## Checked transport for full certificates

The typed runner retains the history, context, conclusion and every
certificate field. `Tree.shape` separately projects the data needed for a
reduction decision. Those data include the position of each selected
occurrence, the routes through exchanges and splits, and the kinds of
reusable assumptions at promotion. A rewrite derives its head demand from
the consumer. This handles predicate substitutions that expose a connective.
See [the simulation proof](reducibility-candidates.md#checked-certificate-transport).

- `Tree.transport_identity`, `Tree.transport_compose` and
  `Tree.transport_sameSubstitution` prove typed agreement after reindexing.
- `Tree.transport_sweep` and `Tree.transport_reduce` compare the real runs.
  `Next.transport` and `Next.reflectTransport` match each guarded successor.
- `Tree.transport_success_iff` preserves and reflects success of
  `normalizeWithin` at every fuel bound for accepted inputs.
  `Tree.transport_terminates_iff` and `Tree.transport_accessible_iff` give
  the corresponding unbounded equivalences.
- `CandidateTransport` transports members and tests through the least
  saturated candidate containing the images. `InstanceTransport` compares
  instantiation before and after evaluating each of the four eigenbodies.

The promotion regression maps a predicate to a box. The new context passes
the reuse test while the original one fails it. Commuting the exchange
first leaves a cut in both first sweeps. The second sweep finishes both.

The transport checkpoint passed `make check` with 1602 build jobs, the
regressions, CLI tests and dependency audits. The interpreted-connective,
quantifier, transport and interpretation audit covers 180 declarations. The
only axioms reported for the new results are `propext`, `Classical.choice`
and `Quot.sound`. The transitive check excludes object proofs, old candidates,
object cut, coverage and resource semantics. Total termination on accepted
inputs remains open.
