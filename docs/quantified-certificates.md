# Typed certificates for the full quantified core

The certificate interface covers all 37 constructors of
`Binding.Quantified.Derives`. It adds no object inference rules. Its syntax,
executable checks, soundness and coverage are machine-checked in Lean.
Full mode permits cuts. [Eager inversion](#optional-eager-inversion)
checks a separate, optional ordering discipline.
The specification parser remains deferred.

## Representation and boundary

`Certificate.Tree m h g c` is data in `Type`. Its indices fix the proof mode,
mixed declaration history, linear context and conclusion. The tree includes
propositional rules, term and predicate binders, shared-name generic blocks,
cut, pure facts, contradiction and equality rewriting. Induction uses the
existing predicate encodings; there is no new primitive induction rule.
Fixed leaves other than equality and freshness retain their existing opaque
cut-free treatment. Equality and freshness use the checked semantic pure-fact
candidate.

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

## Cut-free existence

The separate `CutFree` module combines checker soundness, the established
candidate cut theorem and certificate coverage:

```text
p : Tree full h g c
p.check = true
  -> exists q : Tree free h g c,
       q.check = true and q.hasCut = false
```

`Tree.cutFreeExists` proves this statement in `Prop`. The witness is erased.
The separate [total algorithm](#total-executable-cut-elimination) uses
mathematical cut admissibility for two checked premises at a time.

## Total executable cut elimination

[Total.lean](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/Total.lean)
exports these checked operations for the whole quantified core.

| Entry | Input | Output |
| --- | --- | --- |
| `Tree.cutTotal` | Two accepted free trees with matching cut formula | Accepted free tree with the combined context |
| `Tree.eliminateCuts` | A full tree and its acceptance proof | Accepted free tree for the identical sequent |
| `Tree.tryEliminateCuts` | A full tree | The same guarantee on success, `none` exactly on rejection |

Given `g |- a` and `a :: d |- c`, `cutTotal` returns a proof of
`g ++ d |- c`. `Witness.CutFreeTree h g c` contains a tree, a proof that
`check = true` and a proof that `hasCut = false`. The indices fix the mixed history, exact linear
context with duplicates and conclusion. `eliminateCutsNoCut` proves that an
already cut-free input only changes mode. The input remains intrinsically
typed. The key decoder below assumes a signature, a history and the target
sequent. External syntax and parser validation remain separate work.

### Why the algorithm stops

1. `Witness.eliminate` recursively visits the children of each original rule.
   Rebuild a non-cut rule from the returned trees. At a cut, both children
   are now checked free trees. Replace this cut by the result of `join`.
   New trees never enter the outer recursion. This is structural induction
   on the input, including rules where a child has the same cut count as
   the parent.
2. `Witness.ready` applies checker soundness to those two trees and uses the
   existing Girard candidate theorem `cutAdmissible`. Coverage gives an
   accepted free certificate of the exact target in `Prop`. Its existence
   suffices to prove that a particular executable search must stop.
3. Every certificate has a finite key. `Witness.treeRoundTrip` proves literal
   reconstruction for all 37 constructors, even for rejected trees. Finite
   tables capture type arguments, substitutions, predicate bodies and
   equality evidence. Replaying a map checks both endpoint histories.
   Decoding compares computed indices before casting. The signature is fixed
   throughout, so no search over arbitrary Lean functions is required.
4. `Witness.enumerateEmit` proves that the natural-number enumeration reaches
   every key. `trialComplete` proves that the trial at the code of a cut-free
   certificate returns it. Hence starting at zero and incrementing after
   each miss has an accessibility proof. This is an instance of
   [constructive indefinite description over a countable domain](https://rocq-prover.org/doc/V8.12%2Bbeta1/stdlib/Coq.Logic.ConstructiveEpsilon.html).
5. `Witness.seek` runs one sweep first in each round. On success it returns
   the checked, reclassified result. Otherwise it tries the next key, checks
   the decoded free tree, and resumes from the residual sweep state on a
   miss. `Tree.cutTotalAgreement` proves some finite replay of those rounds
   returns the very same tree. The accessibility proof is erased. The
   program computes the output from the sweep or decoder.

The search can be prohibitively expensive. Its guarantee is eventual
success on every accepted input. A result found by search may differ from
the result of repeated sweeps. Whether the original guarded sweep always
terminates on accepted inputs is open. The next result permits any order
of eliminating whole innermost cuts.

The dependency audit separates the computation and preservation proofs
from the termination bridge. The former exclude object derivations, core
cut, coverage and models. The bridge uses checker soundness, mathematical
cut admissibility and coverage. It excludes resource soundness, algebraic
models, the old runner's candidate proof and `Tree.cutFreeExists`.
The upper bound is `propext`, `Classical.choice` and `Quot.sound`.
In particular Lean's compiled `Acc.recOn'` uses `Classical.choice` in its
logical definition. No program selects a certificate with a choice operator.

## Termination of innermost cut elimination

An innermost cut has two cut-free premises. Choose any such cut in an
accepted tree and replace it with the checked output of `Tree.cutTotal`.
Leave all surrounding rules, evidence and other branches unchanged.
One step includes the entire call, including any search rounds.

[Innermost.lean](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/Innermost.lean)
defines the step under every rule with premises. The successor comes first
in `Reduces q p`, so a step goes from `p` to `q`. Either child of a binary
rule may step, including either premise of a larger cut. Steps under a
binder use the premise's extended history. The tree indices preserve the
history, exact linear context and conclusion at the point of replacement.

For example, let `x` and `y` be innermost cuts with results `a` and `b`.
Both orders are legal and each takes two steps.

```text
tensorR x y  ->  tensorR a y  ->  tensorR a b
tensorR x y  ->  tensorR x b  ->  tensorR a b
```

The following results are checked for the full typed quantified core.

- `Step.check` preserves the checker result. `Step.count` proves
  `p.cutCount = q.cutCount + 1`. The replaced subtree contains exactly one
  cut. Its replacement contains zero. Counting both branches separately
  handles additive rules even when they share a context.
- [InnermostProgress.lean](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InnermostProgress.lean)
  proves that every accepted tree with a cut can step. For accepted input,
  a tree is terminal exactly when it is cut-free. `Run.count` counts any
  prefix of a run, including the empty prefix.
- [InnermostAgreement.lean](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InnermostAgreement.lean)
  proves that a step preserves the value of postorder elimination. At the
  chosen cut both children are already cut-free and the algorithm uses the
  same join. Every enclosing rule preserves equality by congruence.
  `Run.confluent` shows that any two prefixes from the same accepted tree
  can be continued to a common tree.
- [InnermostTotal.lean](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InnermostTotal.lean)
  supplies the existing `Witness.ready` proof and connects the root rule
  to `Tree.cutTotal`. `Innermost.termination` proves that `Reduces`
  is well-founded by induction on the number of cuts. `cutFreeResultReachable`
  proves the public result is reachable. `maximalRun` proves that every
  complete run on accepted input takes exactly `p.cutCount` steps and ends
  at the very same accepted cut-free tree as `Tree.eliminateCuts`, after
  reclassifying the result to full mode.

This count bounds calls to the single-cut algorithm. Each call may take
many rounds and may build a much larger proof. In the contraction regression
in `InnermostTests`, the first `Tree.sweep` turns one cut into two. That
sweep is not an innermost step. This example rules out strict descent of
cut count for sweeps. It says nothing about divergence. Termination of
the guarded sweep without search remains open.

## Optional eager inversion

A proof passes `Tree.checkEager` when it is accepted, cut-free and
exhausts invertible logical rules before every choice. Read the proof from
the conclusion toward the premises. Inspect the entire linear context and
the goal, including formulas exposed by a preceding rule. If a rule branches,
repeat this process in **every** premise. A closing rule such as `zeroL` or
`topR` discharges its branch immediately. Identity requires a stable sequent,
meaning that no listed inversion remains.

For atomic `A` and `B`, the single identity on `A ** B |- A ** B` is already
cut-free. It leaves `tensorL` available. An eager proof is

```text
A |- A     B |- B
----------------- tensorR
A, B |- A ** B
----------------- tensorL
A ** B |- A ** B
```

This is the inversion part of focusing. Full focusing also groups choices
on a selected formula. See [Pfenning on linear logic inversion](https://www.cs.cmu.edu/~fp/courses/15816-f01/lectures/lecture09.html)
and [Simmons on structural focalization](https://arxiv.org/abs/1109.6273).
The following policy is specific to the quantified Gnosis judgment.

| Position | Required actions when exposed |
| --- | --- |
| Left | Remove `one`, close on `zero`, unpack `A ** B`, take both branches of `A + B`, open term and predicate existentials at fresh eigenvariables. |
| Right | Close on `top`, move the antecedent of `A -o B` to the left, prove both goals of `A & B`, open term and predicate universals at fresh eigenvariables. |
| Conditional | Close `one` on the right in the empty context. Introduce `!A` on the right when the entire context passes `reusable`. |

Exchange moves an occurrence without using a choice. The policy does not
blindly repeat structural rules such as contraction. Splits, projections,
witness selection, use of boxed hypotheses, equality evidence and the
selection of a shared nominal block require decisions. In particular the
pass never opens nominal assumptions independently just because each has a
generic binder. The classification covers the listed decompositions. It
does not assert that every other rule is non-invertible under every side
condition. The treatment of legacy `fixed` leaves follows the core rules.

### Checked interface

- [Tree.checkEager](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/Inversion.lean)
  checks kernel acceptance and this ordering on the entire tree.
  `Tree.checkEager_iff` includes cut absence. A proof can pass `Tree.check`
  and fail `Tree.checkEager`. No kernel rule changes.
- [Inversion.phase](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InversionPhase.lean)
  transforms any checked free proof until each branch closes or reaches
  a stable sequent. It selects a left occurrence by position and restores
  the original context by exchange. It uses [single-cut adapters](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InversionPremises.lean)
  to construct the required premises. For example a proof of `G |- A & B`
  composed with the two projections gives proofs of `G |- A` and `G |- B`.
  Entering a binder first transports the proof to its extended history.
  Each recursive inversion decreases the sum of formula weights along its
  branch. This measure survives renaming and term weakening. Projected
  certificates can grow.
- [Tree.invertThrough](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InversionTotal.lean)
  first removes cuts, then exhausts inversion through a given number of
  choices per branch. Zero still finishes the first phase. At each further
  choice [visit](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InversionVisit.lean)
  keeps the rule and its evidence and processes every child. The result
  has the same sequent and passes the requested finite test. An already
  eager input is preserved up to the change of mode.
- `Tree.eagerWithin` returns a certificate only when the whole
  result passes `checkEager`. A failure means this pass at this depth did
  not produce a fully eager tree. The single-cut calls use the existing
  fair search fallback, so even a shallow pass may be expensive.

### Remaining theorem

For a fixed derivable sequent, `inversionThrough_iff` proves the first
statement below. The second is the full existence goal.

```text
forall n, exists q, q.check = true and q.hasCut = false and q.inversionOK (some n) = true
exists q, forall n, q.check = true and q.hasCut = false and q.inversionOK (some n) = true
```

[Tree.inversionOK_iff](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/InversionDepth.lean)
identifies passing every finite test **on one tree** with passing the
unbounded test. The proofs from different depths may differ. We still
need a proof that one fully eager tree exists for every derivable sequent
and that a total procedure produces one. In particular, a bound on the
input depth alone needs justification because projecting a premise can
introduce a new proof. Termination and confluence for whole
innermost cut steps apply to the cut elimination stage only.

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
acceptance and the exact sequent and history. `Tree.eliminateCutsWithin fuel`
first checks the input and returns successful output only when the result
has no cut nodes. Its result is an accepted certificate in `free` mode.
`Mode` proves that reclassification preserves checking when no cuts occur;
reclassifying a tree with cuts does not hide them from the checker.

This bounded sweep may leave cuts. `none` means rejection or remaining
cuts. It gives no conclusion about derivability. The `oneL`/`oneL`,
pure-fact, generic-block and producer-rewrite regressions reach cut-free
trees. Rejected promotion and insufficient fuel are separate failure cases.
The total cut elimination procedure above also uses fair search.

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
terminate. Tests also cover captured replacements with beta-reducing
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

The remaining sweep-specific goal is eventual success. For every `p`
with `p.check = true`, there should be a finite `fuel` such that
`(p.reduce fuel).val.hasCut = false`. First characterize possible residual
cuts and justify progress of the strategy, revising it if a residual accepted
case is found. Then prove eventual success using a termination argument
that supports impredicative substitution. Formula size alone is insufficient.
The existing candidate theorem proves existence of some cut-free derivation;
it does not prove that these concrete passes reach one. A fuel-free executable
runner must have its termination justified before it replaces bounded search.
The [innermost relation](#termination-of-innermost-cut-elimination) counts a
whole call to `cutTotal` as a step. Its well-foundedness leaves this fuel
question open.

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

`eliminateCutsWithinSome_iff` characterizes bounded API success exactly: the
input passes the checker and that run's output has no cuts.
`terminates_iff_success` connects finite reduction success to the public API
for accepted inputs. `eliminateCutsWithinStable` proves literal equality of the
returned result after any additional fuel once a run succeeds.

An explicit rejected tree is a fixed point of the sweep with a cut remaining.
`selfLoopNotTerminates` proves that it never reaches cut-free output. The
API rejects it before reduction. Thus unrestricted well-foundedness on all
raw trees is false; the required global theorem concerns accepted trees.
A separate runtime regression accepts and eliminates cuts from an impredicative
self-instantiation of `forall P, P -o P`. Its successful bounded run is a
regression, not a kernel proof of general termination.

The next candidate argument must retain the actual certificate and justify
accessibility for every accepted input. The existing continuation candidates
forget proof trees and supply only cut-free existence. A proof for this
deterministic strategy would still leave termination under other
proof reductions open.

The sweep algorithms and their preservation proofs have a transitive audit
excluding object derivations, entailment/freshness proofs, certificate
coverage, object cut theorems, candidates and resource models. Existing
syntactic conversion correctness is used to justify transported conversion
checks. The candidate cut theorem proves existence of cut-free output but is
not used to manufacture executable output.

## Proof-specific candidate reflection

`Certificate.Candidates` now retains the input tree, its exact context and
its formula at a fixed shared history. Its pole `CheckedTerminating p` means that `p`
is accepted and the actual runner reaches cut-free output after finite fuel.
Tests are actual terminating consumer certificates. Orthogonality requires
termination of the explicit `Tree.cut p q`, preserving all side resources.

The following results are checked:

- Saturating any terminating seed preserves termination of the same input
  tree. Testing against identity proves this; no object cut theorem is used.
- Saturation is monotone, idempotent and least among closed predicates above
  the seed. Tests of a seed and its saturation agree.
- Arbitrary intersections are candidates and satisfy the greatest-lower-bound
  laws. Even an empty intersection is bounded by `CheckedTerminating`, so it cannot
  contain a rejected or looping tree.
- Identity belongs to every saturated candidate, not only formula-generated
  ones. Requiring each consumer test to terminate makes this true even for
  the empty seed, without assuming global sweep termination.
- Accepted cut-free trees give a concrete seed at every history and formula.
  `terminatingCandidate` is the largest candidate; membership in it still needs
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

`Tree.eliminateCutsOfAccessible` executes the same strategy without fuel when given
acceptance and accessibility. `Saturated.eliminateCuts` supplies these proofs from
candidate membership. The output has the original history and sequent, is
accepted, and is cut-free. A checked finite-fuel agreement theorem connects it
to `eliminateCutsWithin`. Every successful bounded run has the same output, and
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
naturality beneath every constructor. Membership of every accepted
certificate in these candidates and termination of arbitrary proof
reductions remain open. The total algorithm uses a different
termination proof.

## Constructor and reduction proof status

`ConstructorTermination` checks termination preservation for all 26 unary
constructors, including rewrite. `BinaryTermination` proves the corresponding
result for tensorR, lolliL, withR and plusL. Their member theorems target the
maximal terminating candidate and retain the constructor's checker conditions;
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
no project axiom or assumed cut elimination result is introduced.

Separate dependency audits check that executable certificate data contains
no object proofs, and that checking and coverage are independent of object
cut and model semantics. Only the separately named semantic and cut-free
existence bridges use those metatheorems.

The new increment adds 18 audited declarations, including the four
proof-carrying instance functions. Four use `propext` and `Quot.sound`, one
uses `propext`, and thirteen use `propext`, `Classical.choice` and `Quot.sound`.
These are bounds on Lean proofs and dependent matchers, not a runtime choice
operator selecting cut-free outputs.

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
executable output. The added runtime suite has 22 cut elimination cases,
13 identity-expansion shapes and a cut-free stability regression. Totality of this sweep alone remains open.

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
to their exact cut-free instance residuals. The residual instantiates the
cut-free eigenbody; substituting into the original active body is a different
operation. The remaining world-indexed interpretation must prove the needed
captured-substitution law for this residual. It is not a new candidate axiom.

## Shared generic block candidates

`Certificate.GenericCandidates` closes the shared-name generic block
introduction and elimination pair. `blockIntro` already places a checked
`blockR` premise into the saturated candidate for the block formula.
`blockLeftTest` shows that every terminating continuation tested against the
opened body is a test of the saturated block candidate against `blockL`.
The result applies to arbitrary saturated inputs, arbitrary side contexts and
an arbitrary continuation result reachable by weakening the closed context.

The proof follows the executable order. It reduces the `blockR` premise and
the `blockL` continuation, then proves termination of the actual principal
interaction. The supporting wrappers preserve the exact exchange, split and
shared-name history, so this is a statement about the real reducer rather than
only its cut-free interpretation. The theorem does not establish full sequent
adequacy or a total cut eliminator. A concrete shared-name unit regression checks
the candidate test, cut termination and bounded cut elimination through the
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
that every terminating one-step continuation test is a `blockL` test of the
closed candidate. The result covers arbitrary shared-name contexts and
continuations. It does not establish full sequent membership, arbitrary
assumption contexts, general rewriting or totality of the sweep alone.

`Certificate.ClosedConnectiveCandidates` extends the same exact integration
to `one`, `**`, `-o`, `&`, `+` and `!`. `closedCandidate_one`,
`closedCandidate_tensor`, `closedCandidate_lolli`, `closedCandidate_conj`,
`closedCandidate_plus` and `closedCandidate_bang` identify each closed
candidate with its checked connective construction. The module then proves
the matching introduction and principal elimination-test wrappers for the
actual closed formula interpretation. The implication, tensor and exponential
wrappers expose their existing semantic premises as hypotheses. This covers
constructor wrappers for closed formulas without deriving the contextual
semantic premises or full sequent membership.

`Certificate.NullaryCandidates` interprets additive `top` as the maximal
terminating candidate. Consequently `topIntro` proves membership of `topR`
for every linear assumption context, without assuming global sweep termination.
`Certificate.ZeroConsume` checks the operational side of additive zero. For an
accepted cut-free producer and valid focus, consuming against `zeroL` leaves an
inactive skeleton. For an accepted consumer, termination under the actual
runner implies termination of the cut with a `zeroL` producer. The proof uses
the runner's real evaluation order and the resulting conditional removal of
the inactive cut. It does not assume that every accepted input terminates.
`Certificate.NullaryCandidates` interprets additive `zero` as the saturated
intersection of all saturated candidates and proves that `zeroL` belongs to
every saturated candidate. This membership result does not depend on the
specific zero interpretation. `Certificate.ClosedNullaryCandidates` proves the
exact closed candidate identities and transports the `topR` and `zeroL`
wrappers to the closed formula interpretation. These results close the local
constructor accounts for both nullary operators. They do not establish full
sequent adequacy, arbitrary assumption-context membership or executable
cut elimination.

`Certificate.ClosedQuantifierCandidates` proves that the closed `.all` and
`.ex` term candidates are exactly the universal and existential candidates
over the closed eigenbody and term-instance interpretations. The substitution
law `closedTermInstance` identifies the interpretation at an explicit closed
term environment with the closed interpretation of the instantiated formula,
after the required conclusion cast. The module then transports term
introductions and both elimination-test shapes to the closed interpretation.
Universal tests still use the formally transported instance candidate.
Existential tests retain a per-witness testing family as an explicit premise.
This closes term-quantifier constructor wrappers, not captured predicate
quantifier wrappers, arbitrary assumption contexts or full sequent adequacy.

The same module defines `closedPredicateBody` from the existing formal
parameter candidate. `closedCandidate_allPred` proves that the closed
universal-predicate interpretation is exactly the saturated universal
candidate over that body. `closed_allPredIntro` and `closed_allPredTest` then
carry predicate-universal introduction and its transported elimination test to
the closed interpretation. `closedPredicateParameter` gives the exact
closed-body candidate at every arbitrary admissible predicate parameter.
`closedCandidate_exPred` identifies the closed existential candidate as the
saturated existential over those parameters and their selected labels.
`closed_exPredIntro` checks every introduction whose witness is a formula.
`closed_exPredTest` transports elimination when an explicit test is supplied
for every parameter. The arbitrary parameter family is not derived from
formula-instance tests. At replacement-generated parameters,
`closed_replacementParameter_candidate` gives the exact candidate identity
and `closed_replacementPredicateTest` transfers the corresponding formula
test. Other parameters remain separate. `terminatingParameter` is an admissible
parameter whose
candidate is the maximal terminating candidate, so the parameter cannot be
replaced by its label without a separate representation theorem linking the
candidate family to the formula interpretation.

`tests_of_terminatingCandidate` proves that a test of the maximal terminating
candidate is a test of every saturated candidate. Consequently,
`closed_exPredTest_maximal` reduces the existential-predicate parameter family
to maximal tests at syntactic witness formulas.
`closed_exPredTest_of_terminatingCut` reduces those maximal tests to actual
termination of each terminating witness consumer cut against every accepted terminating
producer of its witness formula. `Tree.existentialPredicateInstanceTerminates`
checks termination preservation under instantiation. The terminating-producer
cut-closure premise is the remaining operational obligation.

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
introduction shapes in the auxiliary cut-free candidate.

`Certificate.ClosedFixedCandidates` connects those results to the formula
interpretation. It constructs the identity assignment for closed histories and
proves that checked equality and freshness `facts` evidence and `factR`
resources belong to the actual closed formula interpretation. The `factL`
consumer is supplied by the semantic fixed-leaf interpretation below.
Reusable-fact consumers, arbitrary assumption contexts, rewriting and cuts
remain open.

`Certificate.PureFactCandidates` defines the saturated semantic candidate
generated by checked `facts` evidence and resource-carrying `factR` seeds.
The resource seed must use a member of the unit candidate. It proves membership
for both seed forms. `factLeftTest` proves that `factL` is an elimination test
of this semantic candidate. The proof reduces the continuation, then treats
the finite seed by weakening or the resource seed by the checked unit cut.
`factCandidateBelowCutFree` proves containment in the opaque cut-free
candidate. The semantic and opaque candidates are not identified.

`Certificate.Interpretation.fixedInterpretation` uses this semantic candidate
for equality and freshness. The same substitution, renaming and replacement
laws are checked for that definition. `ClosedPureFactCandidates.closedCandidate_fact`
identifies the closed equality or freshness candidate with the semantic fact
candidate. `closed_factLeftTest` proves that `factL` is an elimination test of
the actual closed formula interpretation.

The accepted runner has an unconditional termination proof for every tree
in the multiplicative-additive fragment with all four term and predicate
quantifiers. `LinearQuantifiedCuts.eliminateCutsWithin_cost` computes a
sufficient fuel bound from the input tree. The cost multiplies premise
weights at multiplicative branches and adds them at additive branches.
It pays for exchanges inserted by the actual reducer. Predicate witnesses
can be arbitrarily large because substitution preserves routing shape.

## Executable cut elimination with reusable boxes

`Cost.MELL.eliminateCuts` takes an accepted full tree `p` and a proof of
`Cost.MELL.Safe p.shape`. It runs the existing `Tree.eliminateCutsOfAccessible`
and returns a checked, cut-free tree with exactly the same history, context
and conclusion. The caller supplies no fuel. `Cost.MELL.agreement` gives
a finite run of `eliminateCutsWithin` with the same output.

The supported rules are identity, exchange, cut, `one`, tensor, linear
implication, promotion with only boxed captures, dereliction, weakening,
contraction, and both term and predicate quantifiers on both sides.
The test inspects the rule tree. Formula indices and predicate witnesses
can contain arbitrary core formulas. There is no bound on box depth,
uses of a copy, or cuts inside either operand. The separate
`LinearQuantifiedCuts` theorem still covers additives without boxes.

The proof uses three measures in order.

1. `Cost.fundamental` interprets all 37 typed constructors using candidates
   of values with finite costs. `Cost.finite` supplies a bound at neutral
   inputs. `Cost.Value.beta` makes a call equal to substitution. Finite
   samples describe both calls and possible existential witnesses.
   `Cost.MELL.commuteObserve` moves a continuation into an opened package.
   The same candidate is used for every occurrence of a predicate slot.
2. A contraction against promotion can create two nested cuts with copies
   of the same supplier. `Cost.accounts` pays for all captured inputs and
   `Cost.contractList` tracks their exact routes. `Cost.gain` propagates
   an extra charge at any one input through a typed tree. This includes
   a later cut filling a capture of a previous cut. In `Cost.MELL.progress`
   each sweep either spends a charge or preserves the bound and decreases
   a structural measure. The first structural coordinate is a polynomial
   in the premise weights.
3. Exchange has zero additional polynomial weight. The last coordinate
   counts routes, giving a cut's producer triple weight. Moving a producer
   exchange outside a cut then pays for a new consumer route at promotion.

`Cost.MELL.accessible` uses this lexicographic descent to prove `Acc Next p`.
The costs live in the proof and are erased during execution. Neither a
computable fuel estimate for this fragment nor termination of
arbitrary reductions is claimed.

### Limits of the cost argument

`CostTests` executes open and closed towers of impredicative applications,
a duplicated producer with two identical captures, and two uses of an
existential package. The tower theorems quantify over every finite height.
Two further regressions explain why extending the descent requires new work.

- `exposeBox` rewrites identity at `!one` before weakening. The input has
  cost zero at neutral inputs. The first sweep exposes a promotion with
  positive cost. The example itself terminates.
- `mask` has a disjunction on the left. A strict decrease in one premise
  can leave the maximum unchanged because the other premise still costs
  three. The regression refutes propagation of that strict decrease to
  the whole tree.

### Comparing cuts inside additive branches

`Cost.allCutsBound` proves that a bound for any typed tree in any
environment covers every cut in that tree at neutral inputs. For a cut
itself, the charge for the producer survives at the consumer's first
input. The lemma applies even when either operand contains further cuts.

`Cost.LocalDecrease p q` compares each cut in `q` with the whole of `p`.
Given any bound for `p`, each new cut needs a strictly smaller bound at
neutral inputs. The full output may keep the original bound. This property
follows from a strict whole-tree decrease or a cut-free result. It composes
under `plusL` and `withR`. The regression proves it on the same `mask`
step that refutes a strict whole-tree decrease.

`Cost.LocalRoute` compares the actual routed output with the cost of
placing the producer at the selected occurrence. It covers exchange, both
branching rules, and the direct application, contraction and dereliction
steps for accepted cut-free operands. The regression sends a box through
exchange, a disjunction and another exchange on each branch. One branch
contracts the box and the other derelicts it. Lean checks the comparison
on the actual typed sweep. A local comparison describes one interaction.
Closing the global theorem requires handling the subsequent cuts too.

`Cost.accessible_iff_noObstruction` gives a second exact characterization
of the full goal. Failure would require an accepted cut outside the two
proved grammars. Each operand would terminate separately. The cut would
fail to terminate and its next sweep would fail the local decrease test.
The argument uses strong induction on the initial bound. The operands
here may contain cuts. The test does not yet classify every interaction.

`acceptedAccessible_iff_residualCuts` separately excludes the supported
boxed fragment from `ResidualCuts`. It uses cut-free operands. The two
criteria need not select the same counterexample. Additives mixed with
boxes, generic blocks, pure evidence and rewriting still need a general
argument for the remaining pairs.

The cost interpretation was informed by Czajka and Kop's
[Polymorphic Higher-order Termination](https://arxiv.org/abs/1904.09859).
Accattoli's [Linear Logic and Strong Normalization](https://drops.dagstuhl.de/storage/00lipics/lipics-vol021-rta2013/LIPIcs.RTA.2013.39/LIPIcs.RTA.2013.39.pdf#page=14)
discusses slices and additive boxes for proof nets. Here the branch
comparison operates directly on the certificate runner. Neither paper
supplies a termination result for this strategy.

## Other checked producers

`ClosedValueCuts.Value` includes `oneR`, checked fact evidence with an
empty prefix, and any finite nesting of empty-context promotions of these
producers. `ClosedValueCuts.accessible` covers an accepted tree when every
cut supplies such a value. A contraction budgets for both generated cuts.
Empty-context promotion leaves the weight of a value at one, even inside
several boxes. `ClosedValueCuts.cutTerminates` permits any accepted,
terminating consumer, including consumers with cuts outside this class.
As a consequence, `oneTestOfTerminating` makes every such continuation at
`one` a test of the unit candidate.

`factContractTestOfTerminating` proves the contraction test for every accepted,
terminating two-occurrence continuation. A `factR` seed spends its unit
resource once, then supplies closed evidence twice. The two generated cuts
terminate by the preceding theorem. `closed_factContractTestOfTerminating` uses
this result in the closed formula interpretation.

`EvidenceCost.cutTerminates` covers checked `facts` with any number of
assumed facts against every accepted terminating consumer. This includes
consumers with cuts. `Saturated.evidenceMember` puts such producers in every
saturated candidate. An arbitrary proof whose conclusion is an equality
or freshness formula can use other rules. The result is specific to
`facts` producers.

The bound tracks the demand at each assumption position. At a contraction
of a fact it adds the demands at the two child positions and two for the
new cuts. Every captured assumption inherits the selected position's
demand. `mergeDemand` proves this calculation for the actual sequence of
contractions and exchanges, even for repeated formulas. Routing through
a binder or another branch preserves the bounds on the other positions.
Independent branches run in parallel and use the larger bound.

`EvidenceCost.terminatesWithin` gives an initial fuel bound for accepted
trees whose cuts all have a `facts (n + 1)` producer. Each active sweep
decreases the remaining work. For an arbitrary terminating consumer, the
proof first lets that consumer finish. Empty evidence uses `ClosedValueCuts`.
A regression runs the unbounded evaluator on a two-assumption producer
and a contracting consumer. The same example needs exactly three sweeps.

### Single cuts at one, equality and freshness

`UnitTermination.cutTerminates` and `FactTermination.cutTerminates`
cover arbitrary accepted terminating producers and consumers when the
cut formula is `one`, typed equality or freshness. There is no restriction
on the producer's final rule. Both operands may initially contain cuts.
At each of these formulas, `member_iff` proves that membership in any
saturated candidate is equivalent to acceptance and termination.

The proof reduces both operands to cut-free trees first. At `one` the only observation
that can demand the producer is `oneL`. Each remaining delegation preserves
that observation and decreases producer rank. At a fact, `AtFact` tracks
the selected position through exchanges, pure prefixes and promotion
flags. Splicing a fact can spend a unit proof once. Contraction can
duplicate closed evidence or copy an open prefix. The other residual cuts
decrease rank, including after the unit cuts exposed by a rewrite finish.

This proves closure for one cut. A later substitution into a capture of
the producer can have a completely different cut formula. In particular,
the result for `one` alone cannot discharge the contextual identity
obligation below.

`NeutralCuts.Head` follows the principal branch of a producer through
exchange and left rules to identity, zero or explicit contradiction. Both
branches of a left disjunction must qualify. The argument to a left
implication can be any cut-free tree. A consumer sweep either finishes or
delegates each residual cut to a shorter branch of the producer. Branches
sweep in parallel, so their time bound is the maximum. This proves
`NeutralCuts.cutTerminates` against every accepted terminating consumer,
including at impredicative formulas. These producers and the closed values
satisfy every saturated candidate at their conclusion.

## Which certificate cuts still need a termination proof?

`acceptedAccessible_iff_residualCuts` is an equivalence for the actual
guarded sweep. It suffices to handle cuts with two accepted cut-free
operands whose producer starts with one of three rules.

| Producer | Remaining interaction |
| --- | --- |
| `lolliR` | The argument is cut into the function body. Its result can become the producer of another cut. |
| `promote` | Contraction can feed the result obtained from one copy into the other. The promoted proof can capture reusable assumptions. |
| `rewrite` | A stack of rewrites reaches `lolliR`, or reaches identity outside the fact and unit plans. |

Each obligation excludes neutral and closed-value cases as applicable, pairs
in the quantified multiplicative-additive fragment, sweeps which already
descend, and the branch decompositions in `BranchInteraction`.
These three forms describe a sufficient and necessary residual obligation
as a whole. Individual instances can terminate by earlier theorems.

`ProducerDescent.interaction` handles commuting producer rules.
`IntroductionDescent.interaction` handles both units with right rules,
tensor, both additive introductions, all four quantifier introductions,
generic blocks and `factR`. Their premises can use the full calculus.
The proof follows the selected assumption through actual exchanges. A
smaller producer can wait for an active consumer to terminate. With an
unchanged producer, the remaining consumer is already cut-free and smaller
when exchanges are ignored. Closed evidence discharges the extra cuts
created by a resource-carrying fact. The outer induction compares
`ProducerDescent.rank` first and then consumer size modulo exchanges.

### How rewrite exposure decreases the rank

A rewrite with `n` evidence assumptions multiplies the rank of its child
by `6*n + 6`. Identity has rank three to pay for expansion at `one`.
Other leaves have rank one. Binary rules use the taller branch except
for a cut, which charges for both premises. This pays for the five extra levels per
contracted assumption in tensor exposure and for the routing exchanges.
The calculation depends on the demand at the selected occurrence.
`RewriteDescent.route` checks this demand through the entire consumer,
including promotion flags, branch splitting, binder lifting and repeated
formulas. A stack of rewrites preserves the demand.

For introductions other than functions and resource-backed facts, and
for commuting left rules, `exposeDrops` proves a lower rank and a cut-free
exposure. `identityDrops` covers rewrites of identity for `one`, `top`,
`zero`, equality and freshness. Exposing a `factR` introduces a cut of
the unit premise against `oneL (facts n)`. `paymentBound` proves that
any number of sweeps of these unit cuts cannot increase the rank.
`belowInteraction` puts all these cases into the outer induction. This
is a proof of descent for those cases. The residual theorem still requires
the other interactions, which can arise later in the same run.

`SplitUse.contractMember_iff` identifies membership after contraction of
a promoted proof with membership of the actual two-use interaction. If
one copy goes to each tensor branch, termination is equivalent to
termination of both individual branch cuts. A shared additive consumer
also splits into two obligations. `SharedUse.Substitutions.withMember`
lifts conjunction introduction through any finite sequence of accepted
exchanges and cuts into its shared assumptions, given membership of the
two substituted branches.

`FunctionInteraction.applicationMember_iff` gives the exact principal
application law at every saturated result candidate. Cutting a lambda into
an application preserves and reflects membership of the nested cut that
supplies its argument and feeds its result to the continuation. The body,
argument and continuation can all start with cuts. The corresponding
dereliction theorem removes a legally promoted box. In each case the
termination equivalence follows by taking the candidate of accepted
terminating certificates.

`SplitUse.contractTest_iff` gives the exact test required for general
contraction at an exponential. The continuation must itself be accepted
and terminating. For every promotable member of the body candidate, insert
two copies of that same promotion and prove termination. The forward
implication obtains each run from the contraction test. Conversely,
saturation extends these checks to every boxed proof, including proofs
whose last rule is an exchange or a cut. This reduces what the assumption
substitution theorem must provide.

For interacting uses, `IteratedApplication.boxedFunctionMember` checks
`f (f arg)` where the promoted lambda can capture arbitrary reusable
assumptions. Membership at the boxed endofunction candidate, argument
membership and a continuation mapping results into the target candidate
suffice for result membership. The first return value supplies the
second argument. A regression proves that even a closed identity instance
escapes the local descent test. Using this result for arbitrary accepted
consumers still requires a proof of reducible substitution for their
assumptions. Unconditional accessibility remains open.

## Substituting into the captures of an open proof

A schedule is a finite sequence of exchanges and assumption cuts in one
history. A later cut may select an assumption introduced by an earlier
supplier. For example, a consumer copies a box of type `!A`. Its supplier
captures a `!B`, and the supplier for that capture can itself capture a
`!C`. The order of these cuts matters to the evaluator.

`Contextual.contractionObserved` compares two actual runs. The first cuts a
promotion into a contraction. The second supplies the promotion twice and
explicitly contracts its captures. They have exactly the same final shapes
under every subsequent schedule and result observer. This equality also
covers runs for which neither side has a result.

`Contextual.GeneratorValid` requires candidate membership after every
schedule of the following kind. Each supplier is a member of its formula
candidate. An input at a non-reusable formula can have any cut-free result.
At a reusable formula, the supported cut-free shapes are identity, a legal
promotion for a box, and `facts` with a pure prefix for a fact. An input
may start with active cuts. Membership at the result includes termination
against every test of its candidate.

Lean checks that contraction, weakening, promotion and shared conjunction
preserve this validity given validity of their premises. Contraction and
weakening cover both boxes and pure facts. Promotion and conjunction use
their corresponding candidate interpretations. There is no depth bound on
a chain of captures. The proof assigns a credit to each assumption
occurrence, so equal formulas can have different credits. Reading the
schedule backwards gives a selected occurrence more credit than the sum
of its new captures. At contraction, this permits two recursive routings
and an explicit merge of the shared captures. The typed permutations track
which copy a later cut selects. For promotion, the runs on the body and
the box retain matching exterior exchanges as the captured context changes.

### Open evidence and functions

`GeneratorValid.facts` and `GeneratorValid.factIdentity` hold for every
assignment at the given history. After any permitted sequence of cuts
and exchanges, the result evaluates to evidence or identity, possibly
under exchanges. An input at a pure position must itself finish as
identity or evidence under this schedule.

`Contextual.openApplication` starts with a contextually valid body. The
schedule may fill any captures before the call. The proof tracks the
formal argument separately, even when it has the same type as a capture.
`FunctionInteraction.applicationResults` identifies the full evaluation
result with two nested cuts up to the required block exchange. Given a
permitted argument member and a continuation satisfying `Receives`, the
whole call is contextually valid. Later inputs may fill captures of the
argument, function or continuation. Identity satisfies `Receives` for
generator schedules, including for reusable results.

`Valid.lolliR` derives contextual validity of abstraction under the
implication candidate law. `GeneratorValid.lolliR` also needs an
unrestricted supply of domain members, provided here by a non-reusable
domain. `GeneratorValid.lolliRFact` covers a fact domain when the
result is a fact or `one`. The single-cut theorems supply the function
action on every domain member, even those outside the generator shapes.
All these rules require the body witness.

`factRFuel` compares a unit proof and the corresponding `factR` proof.
After any accepted substitution schedule, the two trees agree on the
presence of a cut at every fuel value. No restriction on reusable inputs
is needed for this comparison. `Valid.factR` and `GeneratorValid.factR`
derive the corresponding contextual conclusions from their unit premises.

### Why open suppliers need a stronger hypothesis

`Contextual.generatorValid_identity_iff` characterizes the identity case.
At formula `A`, it requires each permitted open supplier of `A` to survive
further cuts into its own assumptions. The smaller rule
`Contextual.identitySubstitution` checks this for a particular supplier
given its contextual witness. Its outer rule can even be a weakening or
another non-introduction at a reusable formula. Arbitrarily many exchanges
can precede its first use.

`Contextual.acceptedAccessible_iff_unitIdentity` proves an exact boundary.
Assign each formula the candidate of accepted terminating certificates.
Then contextual validity of `one |- one` at every history is equivalent to
accessibility of the guarded runner on every accepted input. To see why,
start with an arbitrary accepted cut-free pair `p : G |- A` and
`q : A, D |- C`. Inject `p` into `A + A`. Case-analyze that sum with
`q` in both branches and pass the result to an extra assumption of type
`C -o one`. This gives a cut-free consumer returning `one`. Routing the
injection into it exposes the original cut between `p` and `q`.
The right-hand condition of the equivalence remains open. Treating it as
a candidate law would assume the target theorem.

For the separate sweep investigation, construct open-supplier witnesses from the
formula interpretation and the supplied proofs of their captures. These
witnesses must compose at function application, promotion and rewriting. The current structural results use the witness for their premise.
They do not give one for every accepted certificate.

## Explicit contradiction constructor adequacy

`Certificate.AbsurdCandidates` proves that every accepting explicit
contradiction certificate belongs to every saturated candidate. The result
allows an arbitrary retained linear suffix and conclusion. Its supporting
theorem follows the actual consumer traversal through every constructor. It
keeps the fresh-history transports for ordinary, predicate and shared-name
binders, proves the exact context casts for the transported absurd-fact
certificate, and handles pure fact, contradiction and structural cuts by
their real elimination routes. The public membership theorem first reduces
the consumer, evaluates the resulting producer/consumer cut, and uses the
checked sweep equation and cut-reduction equivalence to return to the original
cut. This proves constructor adequacy for `absurdFacts`.
General substitution into open assumptions, unrestricted rewriting
adequacy and totality of the guarded sweep remain open.

The joint audit of candidates and executable transformations includes the
quantified and evidence bounds, unit and fact cuts, rewrite descent, substitution through
shared conjunction, open applications and the residual equivalence. The new
principal theorems use `propext`, `Classical.choice` and `Quot.sound`.
The transitive audit excludes object derivations, old candidates, object cut
elimination, certificate coverage and resource models.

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
  `eliminateCutsWithin` at every fuel bound for accepted inputs.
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
