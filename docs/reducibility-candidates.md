# Reducibility candidates for predicate quantification

## Decision and current status

Use Girard's reducibility-candidate method for the impredicative extension.
The quantified core now has checked independent resource soundness and
cut elimination using its continuation-saturation presentation. The
[encoded induction rules](quantified-induction.md) use the same judgment.
Shared generic discharge and
history-generated and assumed equality/freshness now satisfy the same obligations; see
[generic blocks and facts](quantified-nominal-facts.md) and
[assumed facts](quantified-assumed-facts.md). General equality rewriting now
passes the same gate; [equality candidates](quantified-equality.md) documents
the additional formal-argument law, its preservation and the rewrite case.

The existing signed inductive calculus already proves `candidateSoundness`
and `cutElimination` in `Inductive.Positive.Cut`. Its `Phase` development uses
world-indexed continuation closure, candidate representation, and reflection
into cut-free derivability. These are checked results for that judgment.
The new [quantified development core](quantified-core.md) now has its own
judgment, derivation substitution and independent resource soundness. It also
checks candidate interpretation, captured replacement, representation, the
fundamental lemma and reflection for that judgment. `Quantified.cutElimination`
and `Quantified.cutAdmissible` are unconditional checked theorems for that core.
They use only `propext` and `Quot.sound`; independent dependency traversals
exclude resource soundness and older cut theorems from their candidate proof.

The reference for the impredicative step is Girard, Lafont and Taylor,
[Proofs and Types, Chapter 14](https://home.ttic.edu/~dreyer/course/papers/girard.pdf#page=122).
That chapter treats System F; its proof is not automatically a proof for
Logic's linear resources, shared nominal histories or inductive definitions.

## Candidate domain and closure obligations

In a direct proof-object argument, first specify an oriented reduction
relation. The usual candidate conditions are as follows.

1. Every reduction sequence from a member terminates.
2. Membership is preserved by reduction.
3. A neutral object belongs when all its immediate reducts belong.

Define neutrality and reduction before proving these conditions. Exchange
must not introduce bidirectional permutation reductions that create loops.
Typing preservation, reduction under binders, and the relation between
irreducible proof objects and cut-free sequents are separate obligations. The current
`Derives` judgment lives in `Prop`; it is not an executable reduction syntax.
Proof objects, if used, belong in a separate `Type` with a checked typing
judgment. No parser or certificate format is needed for this proof.

The existing continuation-closure presentation is another possible vehicle
for the candidate argument. Reuse requires proving the corresponding closure,
substitution, and cut-free representation properties for the extended
judgment. Its `Closed` field alone does not establish the three conditions
above. Proving that a cut-free proof exists leaves termination of any
particular reduction strategy as a separate question.

Candidates must respect typed argument contexts and the shared declaration
history. Term variables, predicate parameters and fresh names cannot be
rearranged without a proved admissible map. Candidate families need explicit
transport laws for legal substitutions. Fresh lifting must preserve earlier
predicate dependencies. This is where the checked binding/world-action laws
enter the proof, rather than becoming another independent feature branch.

## The impredicative step

A candidate valuation assigns a candidate family to each free predicate slot.
Interpret a formula structurally relative to that valuation. In the universal
predicate case, range over every appropriate candidate family of the declared
argument signature, with the required typing and world-transport laws.
Do not restrict that range to interpretations of formulas already processed.

The recursive call is on the quantifier body under an extended valuation.
It is not on every substituted instance of that body. Instantiation can
increase formula size, so induction on the size of the cut formula does not
justify that definition.

The quantified core now checks all six obligations below. They remain the
acceptance conditions for extending it with additional inference rules:

1. Each formula interpretation satisfies the candidate conditions, uniformly
   in arbitrary admissible candidate valuations.
2. Candidate interpretation commutes with captured predicate replacement.
   The right side extends the valuation by the candidate interpretation of
   the replacement closure. Formal arguments and captured variables use the
   distinct lifts already proved in `Binding.EigenSubstitution`.
3. Universal introduction and elimination preserve reducibility. Elimination
   specializes the universal candidate condition to the candidate of the
   actual replacement; the substitution lemma identifies the conclusion.
4. Existential introduction and elimination preserve reducibility, with
   eigenpredicate scope and the unchanged linear resource context explicit.
5. The fundamental lemma holds for every inference rule, including cut,
   under reducible substitutions for proof assumptions.
6. Reducibility yields a cut-free derivation of the same sequent. Prove that
   final bridge; do not include it as an unproved global assumption.

A candidate valuation may carry candidate laws as hypotheses. The fundamental
lemma may not assume that all derivations terminate, that arbitrary cuts are
admissible, or that every arbitrary candidate is the meaning of an object
formula. Concrete candidate inhabitants and all constructor-preservation
proofs must be supplied.

## Independent soundness and acceptance gate

Resource interpretation is separate from reducibility interpretation.
The new quantified soundness theorem must state its model class explicitly.
The proved, inhabited `PredicateParameters` condition is available for legal
fresh lifting; individual finite support alone is insufficient. Do not change
old soundness statements implicitly when using this condition.

The milestone is complete only when the same explicit judgment has:

- Independent resource soundness.
- Candidate closure and substitution, and adequacy for every rule.
- Cut elimination with no missing representation or termination hypothesis.
- Consistency against a concrete model, representative quantified derivations,
  rejection cases, and axiom/dependency audits.

The dependency audit must prevent the candidate proof from importing the new
cut theorem and prevent resource soundness from using that candidate proof as
its justification. Integration with signed inductive bodies needs the same
candidate obligations, including the induction rule. Until those obligations
are proved for the combined judgment, report the exact checked fragment and
keep full-logic completion open.

## Executable certificate strategy: remaining obligation

The proof-existence obligations above are checked. A separate theorem proves
[termination of innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination)
using the total single-cut algorithm. Its search fallback makes a whole
replacement terminate. The candidate obligation here concerns the original
sweep without search. Its exact target is in `Certificate.Termination`.

```text
forall p, p.check = true -> Acc Next p
```

`Next q p` is the guarded actual sweep, with the successor first. Checked
bridges equate this accessibility with finite fuel success of `reduce` and,
for accepted inputs, success of `eliminateCutsWithin`. The equivalent global
well-foundedness statement is checked as an equivalence only. A rejected
raw self-loop shows why the global target must restrict inputs to accepted
certificates. Neither guard availability nor input preservation proves progress.

A candidate proof of this target must retain the certificate being reduced.
The current context-based continuation candidates forget that data. New
proof-specific candidates still need arbitrary admissible predicate families,
a captured-substitution lemma and general adequacy for every certificate
constructor, including equality, pure facts and cuts. Their laws
must not assume global sweep termination. Establish the connection to the actual
sweep, rather than concluding success from the existence of a different
cut-free proof. Accessibility for this deterministic strategy would not prove
termination under arbitrary proof reductions.

## Checked certificate reflection; remaining adequacy

`Certificate.Candidates` now implements proof-specific biorthogonal saturation
at a fixed mixed history and formula. Tests carry actual consumer trees and
proofs of their own termination. Orthogonality requires the actual cut of
producer and consumer to terminate. The termination requirement concerns
members and tests individually; it never assumes that all accepted trees
terminate. The old context-only candidate interpretation is not imported.

`closeTerminates` proves that saturation of any terminating seed preserves
termination of that same input tree. `identityClose` and
`Saturated.identityMember` prove the identity case uniformly for arbitrary
candidates. Monotonicity, idempotence, least closure, arbitrary intersections
and their greatest-lower-bound laws are checked. Empty intersections are
bounded by the pole. Accepted cut-free certificates supply concrete seeds.

The runner evaluates cut premises before the root identity interaction.
Identity-cut termination equivalences justify candidate reflection and its
operational meaning. `Saturated.reflects` gives accessibility; `Saturated.eliminateCuts`
executes without fuel on members. Agreement with finite bounded evaluation
and independence of the chosen candidate witness are checked.

`Certificate.Interpretation` now defines a structural history-indexed candidate
interpretation for every formula over an arbitrary admissible `Parameter`
family. It proves agreement for assignments with the same values, captured
term substitution and predicate renaming. `InterpretationReplacement`
constructs the candidate parameter generated by an arbitrary replacement body.
Its laws compare generated parameters after term substitution, predicate
renaming, world transport and each kind of binder. `interpretation_replace`
proves replacement naturality for every formula constructor. These proofs use
opaque cut-free seeds for fixed leaves other than equality and freshness.
The two equality and freshness leaves use the checked semantic fact
candidate described below.

The remaining obligations for this certificate-specific layer are:

1. Constructor adequacy, including principal impredicative cuts, equality,
   pure facts, generic blocks and exponential duplication.
2. Membership for every accepted certificate, then unconditional executable
   cut elimination using the already checked reflection/evaluator bridge.

This fixed-history saturation is not yet the complete Girard interpretation.
Closure under actual forward reduction and accepted backwards expansion is
now proved in `Certificate.CandidateReduction`. This is still not a complete
Girard interpretation. Membership in `terminatingCandidate` requires a termination
witness; it does not establish global sweep termination.

The [total certificate algorithm](quantified-certificates.md#total-executable-cut-elimination)
uses the established mathematical candidate theorem to justify a fair search.
The following obligations concern termination using only the original sweep.

## Actual cut evaluation and remaining adequacy

The runner now evaluates the producer, then the consumer, before root cut
interaction. A sweep leaves every cut-free tree unchanged. Equality rewriting
is exposed only when demanded by cut elimination, including nested rewrites.
An accepted self-loop found during this change is now a checked terminating
regression in `RewriteDemand`.

All 26 unary and four binary non-cut constructors preserve termination of their
premises. These constructors send accepted conclusions to the maximal candidate.
The six leaf constructors use the existing cut-free seed interface. This
accounts for every non-cut constructor's operational termination obligation;
it does not establish membership in a connective interpretation.

`CutEvaluation` proves producer reduction compatibility and consumer reduction
compatibility when the producer terminates. Whole-cut termination reflects to
both premises. `CandidateReduction` uses these laws to prove forward reduction,
accepted backwards expansion, and bounded-run invariance for every saturated
candidate, including arbitrary candidates not generated from formulas. Consumer
tests have the analogous closure laws.

`SeedTransport` covers accepted cut-free seeds. `CandidateTransport` extends
transport to arbitrary saturated inputs. `TransportBoundary` retains the
earlier eager-rewriting example as a one-sweep regression.

The world-indexed formula interpretation and its captured substitution and
replacement laws are checked. The immediate proof gap is full sequent adequacy
for cut and the interpreted constructors. In particular, arbitrary predicate
instantiation can increase formula size, so a simple cut-rank argument is
insufficient. Do not replace these obligations with assumed candidate laws or
object cut-free existence.

`ImpredicativeIdentity.chainTerminates` separately proves termination of every
finite self-instantiation chain of the polymorphic identity. It uses the actual
strategy and handles active arguments, but is restricted to that operator.
The full accepted-input theorem remains unproved.

## Interpreted connectives and the precise quantifier gap

`AdditiveCandidates`, `ImplicationCandidates`, `TensorCandidates` and
`ExponentialCandidates` now construct saturated candidates for `&`, `+`,
`-o`, `**` and `!` from arbitrary saturated inputs. Introduction and principal
elimination-test rules are checked. Implication bodies send every argument
member to a result member through the actual cut. Tensor tests consume both
resources. Exponential contraction tests consume two candidate members; the
proof duplicates a promoted producer only when its context is reusable.
The candidate laws do not assume those cuts terminate globally.

`EvaluationContext` lifts finite evaluation through the exact nested cuts
and exchanges generated by principal reduction. `ReusableTermination` proves
that the executable weakening and contraction wrappers preserve termination.
The additive proofs evaluate unused branches too, as the actual strategy does.
These proofs extend the interpreted-connective obligations, not just membership
in the maximal terminating candidate. They still lack the full sequent
interpretation under reducible substitutions for assumptions.

`GenericCandidates` closes the shared-name generic block introduction and
elimination pair. For an arbitrary saturated candidate `x`, the already checked
`blockIntro` places every `blockR` premise member into the saturated candidate
for `.nabla`. `blockLeftTest` proves that every test of an `x` member against
the opened body is a test of the saturated block candidate against `blockL`.
Its termination proof follows the real reducer: reduce the `blockR`
premise, reduce the `blockL` continuation, then prove termination of the
principal interaction with the exact exchange, split and shared-history
routing. The candidate and test range over arbitrary saturated inputs. This
closes one constructor-adequacy obligation. It does not prove full sequent
membership or global sweep termination.

`ClosedGenericCandidates` connects that pair to the actual closed formula
interpretation. `closedAssignment_fresh_apply` proves that the fresh
extension of the closed assignment agrees with the closed assignment of the
fresh history on the opened body. `closedCandidate_nabla` then identifies the
closed interpretation of `.nabla` with the saturated block candidate over
that body. `closed_blockIntro` and `closed_blockLeftTest` carry the checked
introduction member and every one-step opened elimination test into the
actual closed interpretation. These are exact wrappers around the existing
block laws. They still do not prove full sequent membership under arbitrary
assumptions or establish executable cut elimination.

`ClosedConnectiveCandidates` proves the corresponding candidate identities
for `one`, `**`, `-o`, `&`, `+` and `!`. The closed assignment cast is split
through each constructor and then combined with the checked saturated-candidate
retyping laws. Every ordinary connective introduction and principal
elimination test is carried to the closed formula interpretation. The
implication, tensor and exponential wrappers keep `FunctionBody`,
`TensorTest`, `CheckedTerminating` and `TwoUseTest` as explicit hypotheses. Thus these
results close the closed-formula constructor wrappers for the ordinary
connectives without deriving the contextual semantic premises or full sequent
membership.

`NullaryCandidates` gives additive `top` its saturated terminating candidate
and proves that `topR` belongs to it at every assumption context.
`ClosedNullaryCandidates.closedCandidate_top` identifies that candidate with
the closed interpretation of `.fixed .top`, and `closed_topIntro` transports
the rule wrapper to the actual closed interpretation. This is a complete
constructor obligation for top, which has no left rule.

The same modules close the local constructor account for additive `zero`.
`ZeroConsume.zeroConsumeInactive` proves that consuming an accepted cut-free
producer from a `zeroL` rule leaves an inactive skeleton. The proof traverses
every certificate constructor, including binders, blocks, pure facts,
rewriting and structural cuts. `Tree.zeroL_cutTerminates` then proves the
strategy-level implication: if an accepted consumer terminates under the
actual runner, the cut with a `zeroL` producer terminates under that runner.
The proof follows the real evaluation order and conditionally removes the
inactive final cut. It does not assume global sweep termination.

`NullaryCandidates` interprets `zero` as the saturated intersection of all
saturated candidates. `Saturated.zeroLeftMember` proves the stronger general
fact that the checked `zeroL` producer belongs to every saturated candidate,
not only to the candidate that interprets `zero`. `ClosedNullaryCandidates`
identifies `Candidates.zero` with the closed interpretation of
`.fixed .zero` and transports the membership wrapper to that closed candidate.
Together these are the semantic and operational accounts of the additive-zero
constructor. They do not establish full sequent adequacy, membership for a
sequent with arbitrary linear resources, or executable cut elimination of every
accepted input.

`ClosedQuantifierCandidates` proves the corresponding identities for `.all`
and `.ex` over ordinary term variables. `closedTermInstance` connects an
explicit closed term environment to closed interpretation after term
substitution, with the precise retyping retained. The universal and
existential introductions and elimination-test wrappers then follow from the
checked quantified candidate rules. Existential tests still require the
per-witness testing family. These results do not identify the formally
transported instance candidate with a different semantic candidate in all
contexts, and they do not cover assumption contexts. The subsequent
`closedPredicateBody`, `closedCandidate_allPred`,
`closed_allPredIntro` and `closed_allPredTest` results close the universal
predicate identity, formal-parameter interpretation and elimination wrapper.
For existential predicates, `closedPredicateParameter` keeps both the
selected label and arbitrary admissible candidate of each parameter.
`closedCandidate_exPred` proves the exact saturated existential identity,
and `closed_exPredIntro` proves every syntactic-witness introduction. The
checked `closed_exPredTest` wrapper retains a test for every parameter as a
required family; it does not replace that family by tests of syntactic
formula instances. At a replacement-generated parameter,
`closed_replacementParameter_candidate` recovers the exact closed formula
candidate and `closed_replacementPredicateTest` transfers the matching
formula-instance test. That correspondence covers generated parameters only.
`tests_of_terminatingCandidate` shows that testing the maximal terminating
candidate suffices for every saturated parameter candidate.
`closed_exPredTest_maximal` therefore replaces the arbitrary parameter family
by a candidate determined only by each witness formula.
`closed_exPredTest_of_terminatingCut` states the exact remaining premise in terms
of the actual runner: every terminating witness consumer must terminate when
cut with every accepted terminating producer of the witness formula. Instantiating a
terminating predicate consumer preserves termination. This cut-closure
obligation remains unproved.
`terminatingParameter` supplies an admissible parameter whose
candidate is the maximal terminating candidate. A parameter's label therefore
does not determine its candidate by construction. Relating arbitrary
parameter candidates to formula interpretations is an open representation
obligation for the existential-predicate elimination family.

`QuantifierInteraction` proves the four principal sweep equations and four
termination equivalences for arbitrary active premises with finite terminating
runs. The universal-predicate residual, for example, is exactly a cut of
`(p.reduce n).val.universalPredicateInstance v` with the cut-free consumer.
The existential case instantiates the cut-free consumer instead. Captures
and witnesses are unrestricted by any formula-size condition.

## Checked certificate transport

`Tree.Agrees` compares two accepted full certificates at the same history,
context and conclusion. Their `Tree.shape` values must be equal. This is an
equivalence on accepted trees. A shape retains every rule, both branches,
context widths, the route of each permutation, prefix lengths and the box
positions at promotion. It forgets equality evidence and witnesses. For
example, the two occurrences in `A, A` have distinct positions even if the
map identifies previously distinct formulas.

Two points matter for the simulation.

- A predicate replacement can reveal a new connective. A rewrite therefore
  records no fixed head tag in the shape. The consuming rule determines the
  demand when the runner reaches the cut. `InstanceTree.demand_eq` preserves
  that demand through equality evidence. `Tree.shape_rewriteStep` handles
  nested rewrites and identity expansion. `Tree.consumerIdentity` also
  handles identity reached after commuting through a consumer.
- A substitution can make a producer context reusable. The strategy enters
  a consumer promotion directly only for a promotion or pure prefix producer
  whose context passes the reuse check. Other producers commute first.
  `Tree.ready_tags` checks the decision on accepted trees. The regression
  replaces a linear predicate by a box in an exchanged producer. Both runs
  still need two sweeps.

`Tree.shape_transport` and `Tree.shape_sweep` prove the two equations
`shape(transport m p) = shape(p)` and `shape(sweep p) = sweep(shape(p))`.
The second sweep on the right acts on routing data. The typed runner still
constructs the actual proof. In `TransportLaws`, identity, composition and
equal substitutions give agreement at the exact retyped sequent.
`Next.transport` and `Next.reflectTransport` match actual guarded steps in
both directions. `Tree.transport_reduce` compares bounded runs at every
fuel value. They succeed at exactly the same bounds, so termination and
`Acc Next` are invariant. Acceptance is essential throughout.

## Transport of candidates and tests

For any saturated candidate `X` and legal map `m`, `X.push m` is the
saturation of the exact images of members. `imageRun` follows from
termination transport. `Saturated.pushLeast` proves minimality.
`cutTransport_iff` shows that transporting producer and test separately
preserves and reflects termination of their cut. Thus each source test
passes all image seeds and, by the test law for saturation, tests the
whole target. Testing an image against those transported tests reflects
membership back to the source. No inverse map is required.

`Saturated.transportMember_iff` and `Saturated.transportTest_iff` apply to
accepted images. `pushCompose_iff` compares membership on images under
successive and composite maps. `composeMember_iff` works for any target
candidate after retyping. These are observations on transported inputs.
They make no claim that two successive saturations and a single saturation
contain the same unrelated target trees.

## Next proof obligation

The four lemmas in `InstanceTransport` apply at every fuel bound. For a
universal producer, membership of the instantiated residual is equivalent
to membership of the original instance. For an existential consumer the
corresponding test predicates are equivalent. Both results hold for any
saturated target candidate, including one assigned to a captured predicate.

`Interpretation.interpretation` now identifies the target candidate from the
world-indexed interpretation over arbitrary admissible predicate families.
`interpretation_substitute`, `interpretation_rename` and
`interpretation_replace` give the captured substitution, renaming and
replacement laws at that formula interpretation. These laws do not themselves
show that an arbitrary accepted proof tree belongs to the indicated candidate.

`UniversalCandidates` proves all four universal quantified elimination tests
using the transported eigenbody candidate. `ExistentialCandidates` proves the
two existential elimination tests from an explicit family of per-witness
consumer tests. The existential family is a hypothesis, not a consequence of
the eigenbody interpretation. The proofs follow the executable order: reduce
both premises, instantiate the cut-free eigenbody or consumer, and apply the
checked principal termination equation. They do not prove the captured
candidate-substitution law or full sequent membership.

`FixedCandidates` proves that an accepted proof belongs to a cut-free
candidate exactly when the actual runner terminates on it. Equality and
freshness are fixed leaves. Their `facts` constructor supplies cut-free pure
evidence, and `factR` supplies the termination argument from the unit
candidate. `ClosedFixedCandidates` proves that these checked `facts` evidence
and `factR` resources belong to the actual interpretation of the closed
equality and freshness formulas. These are introduction results. The semantic
fixed-leaf definition below also supplies the `factL` test.

`PureFactCandidates` supplies a semantic candidate for one pure fact. Its
checked seeds are finite `facts` evidence and `factR` evidence supported by a
member of the saturated unit candidate. The candidate is closed and
terminating. `factLeftTest` proves that `factL` is a test of this candidate.
The proof follows the executable reduction. Finite evidence reduces to a
weakened continuation. A resource-carrying seed reduces to a unit-resource
cut, which is supported by `oneTest`. `factCandidateBelowCutFree` proves that
this semantic candidate lies below the opaque cut-free candidate. Equality of
the semantic and opaque candidates remains open, but the actual equality and
freshness interpretation no longer depends on identifying them.

`Interpretation.fixedInterpretation` now sends equality and freshness to
`factCandidate`. The substitution, renaming and replacement laws account for
this definition. `ClosedPureFactCandidates.closedCandidate_fact` proves that
the closed equality or freshness candidate is exactly the semantic fact
candidate. `closed_factLeftTest` then proves that `factL` is an elimination
test of the actual closed formula interpretation. Thus this local constructor
rule no longer needs the opaque cut-free candidate.

The contraction test now requires only acceptance and termination of the
two-occurrence consumer. `ClosedValueCuts.cutTerminates` proves termination
of each generated evidence cut, including after exchange or under binders.
A `factR` seed spends its unit resource once.
`factContractTestOfTerminating` and `closed_factContractTestOfTerminating` apply this
argument to the semantic candidate and its closed interpretation.

The cut-free pair criterion in `RemainingCuts` isolates the remaining
operational claim. All cuts in the multiplicative-additive term- and
predicate-quantified fragment terminate with the computable bound in
`LinearQuantifiedCuts`. The separate [cost proof](quantified-certificates.md#executable-cut-elimination-with-reusable-boxes)
covers multiplicatives, boxed exponentials and all four quantifiers.
`Cost.Candidate` ranges over sets of observation graphs closed under finite
additional charges and binary union. Universal predicate interpretation
ranges over every such candidate. Existential elimination uses a continuation
valid for every witness candidate. `Cost.replace` and `Cost.instantiate`
justify captured predicate replacement in this interpretation. It is
independent of the proof-existence cut theorem. Finiteness of these costs
alone gives no membership theorem in the history-indexed certificate
candidates.

Across the full calculus, neutral producers and
closed unit or fact values with any number of promotions satisfy every
saturated candidate at their result. `oneTestOfTerminating` therefore allows
a member of the unit candidate in any accepted terminating continuation.

`FunctionInteraction.applicationMember_iff` identifies application with
argument substitution followed by the result continuation at every
saturated result candidate. The theorem holds even when all three operands
start with cuts. `derelictionMember_iff` gives the corresponding result for
a legal promotion. These laws justify inverting candidate membership for
literal lambdas and promotions.

`SplitUse.contractMember_iff` removes the structural contractions of a
promoted proof's captures and gives the exact two-use membership obligation.
`IteratedApplication.boxedFunctionMember` discharges it for two successive
calls to the same boxed lambda. The first result becomes the argument to
the second call. The proof extracts the function action by inverting
membership of the promotion and lambda. `Substitutions.withMember` in
`SharedUse` checks the shared additive introduction under an arbitrary
sequence of accepted substitutions given membership of the substituted
branches. For general contraction, `SplitUse.contractTest_iff` reduces testing
every boxed input to proving that the same promoted member can be supplied
twice. The outstanding substitution theorem must establish this for an
arbitrary consumer.

For open certificates, `Contextual.GeneratorValid` now closes contraction
and weakening for both reusable heads under any finite sequence of supported
capture substitutions. Promotion preserves that same interpretation.
`identitySubstitution` shows how an open supplier with a contextual witness
can discharge the identity case, even when its outer rule is noncanonical.
Proving such a witness from bare termination for all admissible suppliers
would already prove termination on all accepted inputs. Lean checks this equivalence using
only identity at `one` for the candidate of accepted terminating proofs in
each history. The next induction needs witnesses for what open suppliers do
when their captures are filled. [Checked statements and encoding](quantified-certificates.md#substituting-into-the-captures-of-an-open-proof)

`EvidenceCost.cutTerminates` proves termination for every checked
`facts` producer against an accepted terminating consumer. Contraction
charges both uses to the demand of one occurrence. Under generator
substitutions both `facts` and identity at a fact are contextually valid
for any candidate assignment. `Contextual.openApplication` composes a
contextually valid function body with an admissible argument and a
continuation accepting valid results, even after filling captures. This
still requires the body witness.

`acceptedAccessible_iff_residualCuts` now leaves function introduction,
promotion and certain rewrite stacks between accepted cut-free operands.
The weighted rank handles rewrites except when the first underlying rule
is `lolliR` or identity outside the unit and fact plans. A regression
proves that direct rank descent misses a terminating contraction. See [the residual theorem](quantified-certificates.md#which-certificate-cuts-still-need-a-termination-proof).

`UnitTermination` and `FactTermination` close single cuts at `one`,
equality and freshness for arbitrary accepted terminating operands.
Consequently each saturated candidate at those formulas contains exactly
the accepted terminating proofs. This supports `GeneratorValid.lolliRFact`
for a fact domain and a fact or unit result. `factRFuel` proves exact
agreement on cut activity between a unit premise and `factR` after any
accepted sequence of substitutions. Both contextual validity judgments
therefore support `factR`. The single-cut theorems place no bound on the
formulas supplied to later captures. Full sequent membership remains open.

### The missing composition argument

The difficult schedule is `cut z (cut p q)` when the selected input of
the outer cut came from `p`. Supplying `z` to `p` first gives a different
evaluation order. The current proofs cover exchange, structural rules,
the `factR` wrapper and specific applications. They do not justify moving
a cut through an arbitrary open proof. An unrestricted conversion between
these two schedules is not an assumption of the candidate interpretation.

A useful comparison is [Accattoli, Theorem 13.12](https://lmcs.episciences.org/12692/pdf#page=55).
That adequacy proof uses extension, root cut expansion and structural
stability. For this runner a corresponding proof would need to relate
the actual evaluation orders under tests, including when the supplied
proof is promoted or rewritten. Literal equality of the exchanged trees
would be too strong. The comparison is a research direction only.

`AbsurdCandidates` closes constructor adequacy for `absurdFacts`. For every
accepting conflict certificate, the generated proof belongs to every
saturated candidate, even when arbitrary linear resources remain after the
contradictory fact prefix. The consumer traversal is checked for every
constructor, including exact binder transport, casts after weakening, pure
fact and contradiction consumers, rewriting, generic blocks and cuts. The
public theorem first reduces the consumer to a cut-free tree, evaluates the actual producer,
and reflects termination back to the original cut. This does not establish
arbitrary contextual substitutions, general rewriting adequacy or
termination of every accepted input.
The open theorem for the separate guarded sweep investigation is full
sequent membership for all constructors,
including other cut, pure-fact and rewriting forms. The closed shared generic
introduction, the closed ordinary connective rules, the opened elimination
test and the local quantified tests still have to be integrated into that full
sequent interpretation under reducible assumption substitutions.
The theorem
`forall p, p.check = true -> Acc Next p` remains open.
