# Working on Gnosis

## Review the system theorem first

Apply [Prove Responsibly in 2027](https://stng.substack.com/p/prove-responsibly-in-2027)
by Adam Chlipala. Start with the shortest readable statement of the
behavior a user cares about. Inspect its definitions, assumptions and
failure cases. Check that the premises are attainable and try to exhibit
a bad implementation the theorem still permits. Counts of proofs, lines,
tests, tools and covered paths do not establish specification adequacy.

Use one reviewed interface per boundary, shared across clients and
providers. Prove compatibility when representations differ. Compose the
actual proofs in Lean across R, SL, the typed program, APIs and eventually
the linked implementation. A shared name alone does not prove agreement.
Report the strongest composed guarantee, the behaviors it leaves open and
the remaining trusted components. Prioritize closing those gaps.

## Scope and layout

- Use only characters directly available on a standard English keyboard
  throughout source, examples and documentation. Avoid Unicode symbols, LaTeX
  commands and math markup. Write tensor as `A ** B`, linear implication as
  `A -o B`, additive conjunction as `A & B`, additive disjunction as `A + B`
  and sequents as `G |- C`. Use `one`, `top` and `zero` for the units in Lean.
  Write the exponential as `!A`. Parenthesize it in Lean before an infix
  operator, as in `(!A) -o B`, to avoid the Boolean negation parser.
- Work in the directory of the component being changed. The root Makefile is the
  toolkit entry point. Keep independent components buildable without unrelated tools.
- Use the component directories `logic`, `prover`, `language`, `verifier`,
  `compiler` and `runtime`. The Lean library and namespace are `Logic`; the
  current certificate executable is `logic-check`.
- Group reusable theories and APIs by purpose under `libraries/`, keeping
  related `.spec`, `.bind`, `.impl` and `.proof` files together. These source
  formats remain planned. Keep platform services under `runtime/` and component
  tests with their component. Introduce root `examples/` and `tests/integration/`
  when cross-component examples or tests exist. Do not create empty scaffolding
  or move foundational Lean metatheory into the future standard library.
- Lake manages Lean code from the repository root. Keep the pinned toolchain and
  manifest in sync. Do not edit generated files under `.lake/`.
- Logic implements propositional, typed first-order and typed higher-order
  term-quantified calculi with multiplicatives, additives and the exponential.
  `HigherOrder.Nominal.Inductive.Kernel` combines these with shared nominal
  worlds, equality/freshness and positive fixed-point formulas. Keep its
  closed-nesting restriction distinct from proposed impredicative features.
  `Kernel.Predicate` provides typed formula-valued templates and replacement;
  its instances use the existing kernel. Do not describe its metatheorems over
  assignments as object predicate quantification.
  `Kernel.Predicate.Family` checks simultaneous semantics and kernel invariant
  obligations. It adds no family-call inference rule; cut elimination for the obligations
  is not cut elimination for a new simultaneous calculus.
  `Kernel.Predicate.Candidates` supplies cut-independent template transport
  and family invariant continuations. General intersection unfolding requires
  representation; concrete solutions do not discharge this for arbitrary
  families. Keep the dependency-graph audit free of cut theorems.
  `HigherOrder.Nominal.Inductive.Mutual` adds actual heterogeneous family
  calls, simultaneous induction, independent soundness and cut elimination.
  Its bodies are strictly positive and nested families remain closed over
  outer recursive slots. `Mutual.Single` embeds the old kernel preserving
  proof mode; full conservativity is checked over the non-inductive core.
  `Mutual.Nested` compiles arbitrary finite hierarchies of strictly positive
  blocks with dependent outer capture. Its derived rules may use the checked
  simultaneous cut theorem; its resource semantics must not. Do not equate
  this encoding with a translation of all older predicate templates or with
  object predicate quantification. `Mutual.Template` accepts every existing
  template constructor at arbitrary new formula assignments, with checked
  proof transport and independent resource agreement. This does not compile
  every positive template into a primitive recursive family body.
  `Mutual.Lowering` checks direct recursive-family compilation, positive
  supplied parameters, and a separate captured local binder at the root of
  a singleton equation. Keep its rejection cases explicit. The checked
  double-negative obstruction concerns literal body filling, not semantic
  non-definability. Source derived rules may use established cut; compiler
  semantic agreement must remain independent of object proofs and cut.
  `Mutual.Lowering.Extraction` extends this to explicitly grouped local
  definitions in supported equation contexts. Its local bodies capture the
  outer family and their own recursion, not sibling local slots. Do not
  describe this structured-source pass as automatic extraction from every
  arbitrary template tree. Keep semantic presentation independence separate
  from the derived proof comparison.
  `Mutual.Lowering.Automatic` discovers local binders in existing equation
  trees and proves literal reconstruction of every original family equation.
  Its supported-domain test still requires each encountered local body to
  pass the existing local-body checker. Do not claim recursive extraction
  of deeper captured bodies or support for non-strict positive recursion.
  Keep the executable compiler independent of object proofs and resource
  semantics, and retain its explicit rejection cases.
  `Mutual.Lowering.Dependent` represents typed acyclic dependencies among
  extracted local declarations, each with its own recurrence. Its sequential
  source leastness and independent semantic leastness are separate proofs.
  `Mutual.Lowering.Deep` recursively extracts captured bodies to arbitrary
  finite depth in its supported grammar, reconstructs the original equations
  exactly, and includes every old automatic input. It does not add non-strict
  positive recursion or object predicate binders. Keep compiler, semantic and
  source-rule dependency audits separate.
  `HigherOrder.Nominal.Inductive.Positive` extends the judgment to general
  signed positive bodies, including non-strict occurrences under implication
  domains. Its independent soundness and cut proof must remain separate.
  `Positive.Strict` embeds old derivations with their proof modes and resource
  meanings; full conservativity is checked only for the non-inductive core.
  `Positive.Expression` and `Positive.Specification` check exact signed source
  elaboration. `Positive.Nested` checks arbitrary finite dependent block
  nesting with the larger grammar. The old Deep compiler retains its strict accepted domain; the separate
  `Induction.Source` pass below now handles every existing positive template
  System directly. Do not conflate
  this milestone with object predicate quantifiers or combined completeness.
  `HigherOrder.Nominal.PredicateWorld` checks shared term/predicate/name
  histories, supported environment maps and predicate-binding semantics.
  Its original semantic layer adds no object formula or derivability constructors. Fresh lifting needs
  the stated map-support condition; the concrete counterexamples prohibit
  unrestricted lifting and predicate-universal/nabla exchange. Keep this
  semantic infrastructure independent of object soundness and cut.
  `PredicateWorld.Binding` now adds deep binder syntax, captured predicate
  replacement and syntactic world actions with independent semantic agreement.
  Its syntax layer is distinct from the development judgment below. `PredicateParameters`
  is an explicit additional signature-support condition for legal fresh lifting;
  it is inhabited by the bag model and refuted in the old unrestricted class.
  Do not silently impose it on old soundness statements. Term substitution,
  renaming, captured predicate replacement and world action have literal
  composition. Eigenvariable and principal-instantiation equations are checked
  for syntax, not derivations. `SameSubstitution` compares extracted maps, not
  equality of world-map syntax trees. Keep these proofs independent of semantics
  and cut. Fixed-point leaves are closed over the new slots.
  `Binding.Quantified` now has an explicit propositional/term/predicate core,
  derivation substitution, independent soundness and general cut elimination.
  Its world-indexed candidate interpretation, captured substitution, arbitrary
  represented parameters, fundamental lemma and reflection are checked. Fixed
  leaves remain opaque except units and equality/freshness tests. Shared-name
  generic block rules and history-generated facts have independent soundness
  and candidate cut elimination. Candidate assignments must preserve the source
  history via a syntactic action; represented values are arbitrary subject to
  formal-argument equality with fixed captures. Fact
  candidates saturate finite pure contexts with explicit equational entailment;
  their representation does not assume object cut. Finite assumed-fact
  entailment, contradiction, pure-test contraction and promotion are checked.
  `Reusable` includes boxes and pure tests, never arbitrary linear predicates.
  `AssumedFacts.World` is a derived pure-prefix interface with conditional
  soundness, shared-side-context cut and transport. Its derived transport may
  use core cut; its resource soundness must not. Equality rewriting now has
  explicit term-instance certificates, independent soundness and candidate
  cut elimination. Preserve the equality law in Parameter and Assignment;
  interpretation witnesses must satisfy it without assuming object cut.
  `Quantified.Induction` now derives signed-positive single-predicate induction
  using an impredicative encoding. Captured predicates, every existing binder
  and nested outer capture are supported. Keep candidate variance independent
  of cut and semantics, and semantic minimality independent of candidates,
  derivation soundness and cut. Derived constructor/unfolding and semantic
  fixed-point agreement may use established quantified core cut. No primitive
  fixed-point rule is added. `Induction.Family` now derives simultaneous rules
  for arbitrary finite heterogeneous families, including nested captures.
  Legacy signed equations translate with supported resource meanings preserved;
  keep semantic minimality and equation interpretation independent of object
  proofs. The least-point comparison may use core soundness and cut but no
  legacy cut theorem. Its shallow Legacy translation retains opaque leaves.
  `Induction.Family.Deep` now expands every old formula and transports every
  old positive derivation to a cut-free quantified proof. Its literal filling
  laws and expansion guarantee are separate from resource agreement. The
  existing recursive compiler now emits deep formulas with checked source
  meanings and exactly its earlier accepted domain. Do not claim full
  conservativity or signed source-tree discovery from this bridge. Keep its
  proof transport independent of resource semantics and legacy cut. Deep
  meaning equality may use core soundness and cut, but no legacy soundness
  or cut theorem. `CutElimination` covers every rule of this quantified core
  with only `propext` and `Quot.sound`. Keep its candidate proof independent
  of resource semantics and all pre-existing cut theorems. `universalInstance`
  and `existentialInstance` remain the separate principal substitution lemmas.
  `Induction.Source` now elaborates every existing Template and Definition
  tree, including arbitrary finite nesting with captured double-negative
  occurrences. Its signed compiler accepts every old positive System and
  preserves original source resource meanings. Exact filling and derived
  source fold/unfold/induction rules are checked; the latter may use core cut.
  Keep compilation and positivity independent of proofs and resource semantics.
  Semantic agreement may use core soundness/cut, never legacy soundness/cut.
  Local self-recursion still follows the old strictly positive Definition
  grammar; do not claim new source constructors for predicate quantifiers or
  general signed local self-recursion. The direct core API supports those.
  `Induction.Check` now decides core syntactic variance exactly, including
  predicate binders and general signed local operators. `Family.Check` checks
  direct quantified families with arbitrary captures; `CheckedRules` and
  `CheckedSemantics` justify the actual returned formulas. Do not confuse
  exact syntactic positivity checking with decidability of semantic monotonicity.
  `Source.Checked` proves literal agreement of source and core positivity
  tests and compiler outputs, including rejected inputs.
  `Quantified.Algebraic` now proves combined soundness/completeness for an
  independently specified mixed-history linear doctrine class. Its canonical
  quotient model and completeness must remain independent of soundness and
  cut elimination; algebraic soundness must remain independent of canonical
  models, completeness and cut elimination. Only the cut-free corollary uses
  the existing candidate cut theorem. Model laws must not assume logical
  derivability. Pure-theory congruence acts on arbitrary algebra elements.
  Encoded family fixed-point equations and leastness against formula-denoted
  invariants are checked in each model. Do not claim completeness for the old
  pointwise resource class, a nominal-set representation theorem, arbitrary
  non-denotable invariant leastness, or full legacy conservativity from this.
  `HigherOrder.BetaEta` now checks compatible beta/eta term reduction,
  strong normalization,
  confluence and a total executable normalizer. `checkBetaEta` decides exactly
  the existing `Convert` judgment, including rejection. Keep its syntactic
  metatheory independent of resource semantics and object cut; its semantic
  bridge is in `BetaEtaSoundness`. Keep term normalization separate from
  cut elimination on proof certificates. `Quantified.Certificate` now has typed
  trees for all 37 core rules, executable checks, soundness and coverage.
  Data carries finite membership, permutation, freshness and equality evidence,
  never arbitrary object proofs. Its indices assume a well-typed input value;
  do not claim a decoder/checker for raw external data. Keep checking and
  coverage independent of resource soundness and object cut. `Tree.valid`
  and `Tree.cutFreeExists` are separate bridges; the latter proves existence,
  not executable cut elimination.
  `Certificate.Total` now supplies executable single-cut admissibility
  (`Tree.cutTotal`) and total cut elimination (`Tree.eliminateCuts` and
  `Tree.tryEliminateCuts`) for every accepted typed certificate. The
  executable algorithm and its preservation proofs in `Witness*` use no
  object cut theorem or coverage. The separate `Witness.ready` termination
  proof uses checker soundness, mathematical cut admissibility and coverage.
  It justifies fair search interleaved with single sweeps. The finite keys
  assume a fixed signature, history and target sequent. Keep this distinct
  from an external parser. Search can be impractically expensive.
  `Certificate.InnermostTotal` proves termination for every ordering of
  whole `Tree.cutTotal` steps on pairs of accepted cut-free premises.
  All maximal runs on accepted trees agree exactly with `Tree.eliminateCuts`.
  Keep the generic count, progress and confluence proofs independent of
  object cut and coverage. The concrete relation uses `Witness.ready`.
  Cut count can grow during a sweep. Termination of the original guarded
  sweep without search remains open.
  `Tree.checkEager` optionally checks inversion before every choice and
  identity. Exchange is transparent. Ordinary checking accepts full proofs
  with cuts regardless of this ordering.
  Keep the generic inversion phase independent of object proofs and cut.
  Its public instantiation uses the same `Witness.ready` bridge.
  `Tree.invertThrough` exhausts all inversions through a given number of
  choices per branch. `Tree.eagerWithin` checks every phase of
  its output before reporting success. Keep the finite-depth existence
  theorem distinct from existence of a single fully eager proof. Preserve
  the original cut-only theorem and the nominal block selection boundary.
  `Certificate.Transport` now computes legal
  world transport for every tree rule, preserving acceptance and cut presence.
  Fact substitution may repair rejected conversions; do not claim preservation
  of rejection. `Instances` computes the four principal substitutions.
  `Principal` now has sixteen principal patterns including exponential
  weakening/contraction. `Focus` routes individual occurrences through exchange
  and split contexts without collapsing duplicates. `Producer` and `Consumer`
  compute nonprincipal commutations, including term/predicate binders, shared
  generic side contexts and linear sides of pure-theory rules. `Reusable`
  weakens/contracts only contexts passing the existing box/pure-test check.
  `Reduction` uses this traversal in its bounded runner. Successful
  `eliminateCutsWithin` output is accepted, cut-free and has the original sequent
  and history. `Generic` composes selected block bodies in the same fresh
  history. `FactSplice`, `PureConsumer` and `PureCut` substitute finite pure
  evidence in fact/contradiction/rewrite prefixes and handle pure structural
  cuts. Preserve a factR producer's linear resources exactly once; duplicate
  only closed evidence or checked reusable contexts. `FactCongruence` and
  `FactRewrite` compute finite equality/freshness transformations. `RewriteHead`
  exposes connectives through captured replacements and legal binder lifting.
  `RewriteIntroduction` and `RewriteCommuting` push producer rewriting through
  introductions and left rules. Implication and factR cases may emit new cuts.
  `IdentityExpansion` is accepted and cut-free for every deep formula, leaving
  opaque fixed leaves opaque. `rewriteStep` expands only identities immediately
  under rewriting. `Tree.factorFactResource` factors closed pure evidence
  from its linear proof of one before arbitrary consumers, including promotion.
  `Reduction` stops once cut-free; `reduceCutFree`, `reduceAdd` and `reduceStable`
  check preservation, composition and stability with extra fuel. These results
  do not prove that arbitrary accepted inputs reach a cut-free result.
  `Certificate.Termination` equates actual finite runner success with
  accessibility of its guarded sweep, and the accepted-domain global goal
  with well-foundedness of `AcceptedNext`. It does not prove that global goal.
  Bounded API success and literal output stability are checked. A rejected
  raw tree has a proved infinite self-loop; retain the acceptance restriction.
  Keep this strategy-specific accessibility distinct from termination under
  arbitrary reduction orders, and its candidate obligation distinct from cut-free
  existence. The new characterization is independent of object cut and models.
  `Certificate.Candidates` now checks fixed-history proof-specific saturation:
  terminating seeds stay terminating, arbitrary intersections are bounded by
  the pole, and identity belongs to every candidate. Tests themselves must
  terminate; neither candidate laws nor the maximal candidate prove that all
  accepted inputs terminate. `IdentityTermination` checks identity-cut termination equivalences.
  Literal identity erasure requires a cut-free premise. `CandidateElimination` executes without fuel on
  candidate members and checks agreement with bounded execution and independence
  of the candidate witness. Its standard Lean accessibility recursor is compiled;
  do not substitute a choice from object cut-free existence.
  `Certificate.Interpretation` now checks the structural history-indexed formula
  interpretation over arbitrary predicate parameters, agreement under extending
  assignments, captured term substitution and predicate renaming.
  `InterpretationReplacement` constructs the replacement parameter for an
  arbitrary formula body and proves agreement under term substitution, predicate
  renaming and world transport. `interpretation_replace` proves naturality for
  replacement beneath every formula constructor and binder. Equality and
  freshness fixed leaves use the checked semantic `factCandidate`; other fixed
  leaves remain opaque cut-free seeds. General constructor adequacy, full
  sequent membership and termination for every accepted input remain open.
  `UniversalCandidates` and `ExistentialCandidates` check all four quantified
  elimination-test forms against the real reducer. Universal tests use the
  transported eigenbody candidate. Existential tests retain the per-witness
  candidate family as an explicit premise and test every instantiated
  consumer. These are local elimination tests, not the captured-substitution
  law or full sequent adequacy.
  `FixedCandidates` proves that membership in a cut-free candidate is
  equivalent to acceptance plus finite runner termination. For the equality
  and freshness leaves, pure `facts` evidence is a cut-free seed, while
  `factR` preserves termination from a member of the unit candidate.
  `ClosedFixedCandidates` connects checked equality and freshness `facts`
  evidence and `factR` resources to the actual closed formula interpretation.
  `PureFactCandidates` defines the saturated semantic candidate generated by
  checked `facts` evidence and resource-carrying `factR` seeds supported by the
  unit candidate. It proves membership for those seeds and proves `factL` is a
  test of this candidate. `FixedInterpretation` uses this candidate for
  equality and freshness, while `factCandidateBelowCutFree` records only
  containment in the still-existing opaque cut-free candidate.
  `ClosedPureFactCandidates.closedCandidate_fact` identifies the closed
  equality or freshness candidate with it, and `closed_factLeftTest` makes
  `factL` a test of the actual closed formula interpretation.
  `ClosedValueCuts` covers unit, closed fact evidence and arbitrary nested
  promotions of those values with an empty context. `NeutralCuts` covers
  principal branches ending in identity, zero or contradiction.
  `LinearQuantifiedCuts` gives a fuel bound for the multiplicative-additive
  fragment with term and predicate quantifiers. `Cost.MELL.accessible`
  proves termination for multiplicatives, boxed exponentials and all four
  term and predicate quantifiers. `Safe` describes rule usage and requires
  every capture at every promotion to be boxed. `Cost.fundamental` covers
  all typed trees but only proves the cost interpretation is finite.
  Keep this separate from the operational decrease theorem. `CostTests`
  gives checked counterexamples to unrestricted cost monotonicity under
  rewriting and strict decrease through either disjunction branch.
  `Cost.LocalDecrease` compares individual output cuts and covers the
  masked branch example. `Cost.accessible_iff_noObstruction` permits
  active operands. Keep it separate from `ResidualCuts`, which requires
  cut-free operands. The two criteria can have different witnesses.
  `Candidates.factContractTestOfTerminating` and its
  closed interpretation cover both fact seeds for every accepted, terminating
  consumer. `UnitTermination` and `FactTermination` cover a single
  cut at `one`, equality or freshness for arbitrary accepted terminating
  operands. Keep this distinct from contextual validity of open inputs.
  `factRFuel` compares cut activity at every fuel under any accepted
  substitution schedule. Both contextual judgments now support `factR`.
  `EvidenceCost.cutTerminates` covers every checked `facts` producer, even
  with a nonempty prefix, against any accepted terminating consumer.
  `ResidualCuts` leaves three producer heads after descent and branching.
  `ProducerDescent.rank` charges for rewrite exposure. `RewriteDescent`
  covers rewrite stacks except over `lolliR` and identity outside the unit
  and fact plans. `IntroductionDescent` counts consumer size modulo exchanges.
  `Contextual.openApplication` requires a valid body, a permitted argument
  member and a continuation satisfying `Receives`. `GeneratorValid.facts`
  and `GeneratorValid.factIdentity` use generator schedules. Keep the
  two-use equivalence for arbitrary boxes separate from the candidate
  proof for two successive calls to a promoted lambda. Neither establishes termination for arbitrary contraction.
  `Contextual.GeneratorValid` handles later substitutions into a supplier's
  captures. Contraction, weakening and promotion preserve it under the
  checked cut-free shape condition on reusable inputs. Keep this domain
  explicit. `identitySubstitution` takes a contextual witness for a specific
  open input. For the candidate of accepted terminating proofs,
  `acceptedAccessible_iff_unitIdentity` equates generator validity of
  identity at one in every history with termination on all accepted inputs. Build the
  required open-input witnesses without assuming this condition.
  `AbsurdCandidates` proves constructor adequacy for `absurdFacts`: every
  accepting conflict certificate, with an arbitrary retained linear suffix
  and conclusion, belongs to every saturated candidate. The proof traverses
  every consumer constructor, accounts for binder transport and exact
  context casts, and discharges explicit contradictions against pure and
  ordinary consumers. Arbitrary contextual substitutions, general
  rewriting and global accepted-input termination remain open.
  Do not call this fixed-history layer the complete Girard interpretation or an
  unconditional executable cut eliminator.
  Keep its proofs and evaluator independent of old candidates, object cut,
  certificate coverage and resource models.
  `ConstructorTermination` and `BinaryTermination` check operational termination
  preservation for all 26 unary and four binary non-cut constructors. Their
  member theorems target the maximal candidate, not a formula interpretation.
  `SweepStability` fixes cut-free trees literally. Cuts evaluate their producer,
  then consumer, before root interaction. `CutEvaluation` checks compatibility
  with these premise reductions; `CandidateReduction` derives forward reduction
  and accepted backwards-expansion closure for arbitrary candidates and tests.
  Rewriting is exposed on demand, including nested rewrites. `RewriteDemand`
  checks the repaired accepted self-loop. `SeedTransport` remains restricted to
  cut-free seeds; `TransportBoundary` now checks the repaired example, not a
  counterexample to the current strategy. Do not claim universal transport from
  that example. `ImpredicativeIdentity` proves termination for every finite
  self-instantiation chain of polymorphic identity, not arbitrary predicates.
  `AdditiveCandidates`, `ImplicationCandidates`, `TensorCandidates` and
  `ExponentialCandidates` now check interpreted candidates over arbitrary
  saturated inputs and their principal introduction/elimination tests.
  They do not prove full sequent adequacy under reducible environments.
  `GenericCandidates` closes the shared-name generic block
  introduction/elimination pair. `Candidates.blockLeftTest` derives every
  tested continuation as a test of the saturated block candidate and proves
  termination of the actual `blockR`/`blockL` interaction. This is one
  constructor-adequacy result. It does not establish full sequent adequacy or
  eliminate cuts from every accepted input.
  `ClosedGenericCandidates` connects that pair to the actual closed formula
  interpretation. It proves that the fresh extension of the closed assignment
  acts as the identity on an opened body, that the closed `.nabla` candidate
  is exactly the saturated block candidate over the tested body, and that
  `blockR` membership and every one-step opened `blockL` test transport to the
  closed interpretation. Full sequent membership, arbitrary assumptions,
  general rewriting and termination by sweeps alone remain open.
  `ClosedConnectiveCandidates` identifies the closed candidates for `one`,
  `**`, `-o`, `&`, `+` and `!` with the checked connective constructions. It
  transports each introduction and principal elimination test to the closed
  formula interpretation. The implication, tensor and exponential test
  wrappers retain the existing `FunctionBody`, `TensorTest`, `CheckedTerminating` and
  `TwoUseTest` obligations as explicit hypotheses. They do not prove full
  contextual sequent adequacy.
  `NullaryCandidates` interprets additive `top` as the maximal terminating
  candidate and proves `topR` membership at every assumption context.
  It also interprets additive `zero` as the intersection of all saturated
  candidates, proves `zeroL` belongs to every saturated candidate, and
  connects that rule to the checked zero-consumer theorem. `ZeroConsume`
  proves that consuming any accepted cut-free producer against `zeroL` leaves
  an inactive skeleton, and that termination of an accepted consumer implies
  termination of its `zeroL` cut. This is conditional on termination of that
  consumer and does not assume global sweep termination.
  `ClosedNullaryCandidates` identifies this candidate with the closed
  interpretation of `.fixed .top`, transports the introduction wrapper, and
  identifies and transports the additive-zero membership rule to the closed
  formula interpretation. This closes the local constructor accounts for both
  nullary operators. Full sequent adequacy, other contextual obligations and
  global termination by sweeps alone remain open.
  `ClosedQuantifierCandidates` proves the closed `.all` and `.ex` term
  candidate identities. `closedTermInstance` identifies explicit closed term
  substitution with the closed interpretation of the instantiated formula,
  and the module carries the term introductions and universal and existential
  tests into the closed interpretation. Existential tests retain the
  per-witness testing family as an explicit premise. `closedPredicateBody`
  supplies the formal-parameter candidate, and `closedCandidate_allPred`
  proves the universal-predicate identity and introduction/test wrappers.
  For existential predicates, `closedPredicateParameter` exposes the
  candidate at every arbitrary admissible parameter and
  `closedCandidate_exPred` identifies the exact saturated existential over
  those parameters. `closed_exPredIntro` checks every syntactic-witness
  introduction. `closed_exPredTest` is checked only from an explicit test
  family for every parameter; formula-only tests do not imply that family.
  For a replacement-generated parameter, `closed_replacementParameter_candidate`
  recovers the exact closed formula candidate, and
  `closed_replacementPredicateTest` transfers a corresponding formula-instance
  test. These results do not cover other admissible parameters.
  `closed_exPredTest_maximal` reduces the arbitrary candidate family to tests
  of the maximal terminating candidate at syntactic witness formulas.
  `closed_exPredTest_of_terminatingCut` isolates the remaining premise as actual
  termination of cuts between terminating producers and terminating witness
  consumers. Instantiating a terminating predicate consumer preserves
  termination. Do not infer this cut-closure condition from candidate
  membership or report it as proved.
  `terminatingParameter` gives an admissible parameter whose candidate is the
  maximal terminating one. Deriving the arbitrary parameter family,
  assumption-context adequacy and global sweep termination remain open.
  The universal and existential candidate modules also close their four
  quantified elimination-test shapes, with the existential per-witness
  assumptions kept explicit. They do not prove captured substitution from the
  formula interpretation. Fixed equality and freshness evidence and `factR`
  use the semantic fixed-leaf candidate, and `factL` is checked against the
  closed equality and freshness interpretation. Contraction accepts every
  checked terminating continuation. Arbitrary reusable-fact consumers and cuts are
  not implied.
  `QuantifierInteraction` identifies all four cut-free instance residuals
  exactly; it does not prove captured candidate substitution.
  `TransportInteraction` checks recursive identity-cut transport for every
  legal world map, not universal sweep transport. Fact and instance transport
  have explicit identity branches. `TransportEvidence` now checks literal
  preservation of the former freshness example, but this does not establish
  general certificate identity or composition. Account for evidence syntax in
  the candidate action; do not assume literal laws.
  `OperationShape` proves that current rewrite control is determined by the
  conclusion formula and is independent of equality evidence. `TransportControl`
  proves that transport preserves the outer rule for all 37 constructors and
  updates rewrite control to the transported conclusion's head. This accounts
  for replacement exposing a new connective, but it is not a general sweep
  simulation or a termination-preservation law.
  `IndexCast` checks that changing only equal context and conclusion indices
  preserves checking, cut presence, the actual sweep, bounded reduction and
  termination. This supplies no identity or composition law for transported
  evidence and therefore does not supply candidate naturality.
  General candidate transport, the history-indexed formula interpretation and
  captured substitution and replacement are now checked by
  `CandidateTransport`, `Interpretation` and `InterpretationReplacement`.
  Full sequent and cut adequacy remain open. Keep these proofs independent of
  object proofs, old cut, old candidates, coverage and resource semantics.
  Neither these transformations nor the passing regressions
  prove exhaustive progress or eventual success of the bounded runner.
  A claim about sweeps alone requires that progress/termination proof.
  Impredicative substitution need not decrease size.
  Failure is not underivability or evidence against cut elimination.
  Keep executable transformations and their preservation independent of
  object derivations, candidate cut, coverage and resource models. The parser
  remains deferred.
  Keep research proposals in `docs/` distinct from checked results. Update the
  roadmap when a milestone changes.
- Keep the logic independent of particular programs, compilers or runtime layouts.
  Keep Language's type system independent of verification conditions.

## Reasoning-logic development

- The R core and scoped trials are under `logic/Logic/Reasoning/`. R12 checks one
  structural recursive function at a time with decreasing helper calls.
  Its total evaluator satisfies and is unique under the displayed equations.
  `RecursiveDerives.soundness` requires an explicit `EquationRealization`.
  `ConstructorClash.no_realization` shows why termination alone cannot
  imply model existence. `DisjointHead` is a separate symbol check.
  Append associativity is proved inside R. Executable structural equality
  and order helpers on generated codes are not decision procedures for R
  propositions. Do not describe the admission result as arbitrary mutual
  or nonstructural recursion. R13 selects annotated finite trees for the
  first propositional proof representation. Its checked trial covers only
  identity, exchange and tensor right and is not an internal R encoding of
  the complete checker. R14 checks a shallow encoded binder: opening replaces
  one named bound occurrence while an older free occurrence of the same sort
  remains distinct. It does not cover nested encoded binders or general
  capture-free quotation. R15 checks an ordered shared history with strict
  prefix support for substitution, checked binding contexts with unique
  keys, and branch-local lookup. It distinguishes local absence from
  nominal freshness and adds no R inference rule. R16 gives one combined
  natural-number and list model for constructors and recursive operations,
  proves evaluation agreement with quotation, checks representative closed
  runs and preserves ordinary R consistency in that signature. It supplies
  no joint R12 equation realization. R17 records
  the complete trial review and selects annotated finite trees for T01.
  T01 fixes the three product boundaries in `docs/tensor-interface.md`.
  T02 supplies the typed propositional data, checked quotation and
  evaluation, representation of every carrier value, and the explicit
  reusable-context classification in Lean. R19 now checks the reuse tests.
- T03 has a checked Lean comparison layer in
  `Specification/Propositional/PermutationWitness.lean` and
  `Selection.lean`. It proves finite permutation evidence equivalent to
  `List.Perm`, selection pullback with residuals, append selection and
  ordered partition recovery from permutations. These are not internal R
  derivations. Do not close T03 with an interpreted checker without
  equations or with assumed constructor clauses. Four unary
  definitions now pass R12. Their R formula agrees with `List.Perm` in
  the intended model. `empty_example` and `keep_law` are ordinary R proofs
  with explicit equation premises. Every premise has its own R12 proof.
  Joint discharge, induction and internal T03 laws are now checked.
  All sixteen context definitions, including the selection and partition
  projections, share one realization. See `docs/permutation-evidence.md`.
  T04 has a separate 28-operation model and checked identity and tensor
  bounds from actual witnesses. The full propositional encoding uses
  higher-order R. See `docs/propositional-bridge.md`. Keep the internal
  merge and tensor derivations independent of SL, semantics, external
  correspondence and cut results. Preserve both directions of exact
  height and sequent correspondence. Keep generated tree equality and
  permutation transport distinct from general conservativity.
- R19 in `Reasoning/Higher/` has higher-order terms, generic names and
  strictly positive simultaneous inductive and coinductive predicates.
  Its proof checker is separate from the generated-data judgment above.
  The one-fresh-name theorem uses supported models. See
  `docs/higher-reasoning.md` for the precise boundaries.
- Quantified token replay and residual R obligations are in
  `Reasoning/Adequacy/Quantified/`. Keep the signature explicit. The SL
  decoder enforces indices. The residual compiler must remain independent
  of the SL verdict. Preserve canonical re-encoding checks. Do not report
  a Lean existential over typed trees as quantification inside R.
  `Specification/Indexed/Basics.lean` and `Adequacy/Quantified/Basics.lean`
  check raw P1-P4 evidence separately, including existential witnesses
  in R. Preserve exact tree reconstruction at arbitrary mixed histories.
  Keep this smaller result distinct from the complete embedding.
  `Indexed.Sequents` and `Adequacy.Quantified.Sequents` now cover all 37
  rules in both modes. Only signature declarations may be supplied to
  the R query. Keep the proof witness inside R. Preserve the dependency
  separation between raw syntax, reconstruction, `correspondence` and
  external corollaries in `Transfer` and `Derived`. Keep `Binders` free
  of SL proof and model dependencies. Quantified proof heights and
  internal source positivity checking require separate proofs.
  The two `Formation.lean` files use a finite selection of identifiers
  with arities taken from the supplied signature. The existential in
  `finite_iff` is in Lean. Preserve the exact vector check, including
  the terminator, and the scope of `noUniformTable`.
  See `docs/indexed-replay.md`.

## Lean standards

- Lean is the metalogic. Define object syntax and inference rules explicitly.
  Separate syntax, judgments, interpretations and metatheorems. Use the smallest
  relevant imports so that syntactic results do not depend on semantic validity.
- No `sorry`, `admit`, project axioms, unchecked proof shortcuts or assumptions of
  the desired result. State model laws as fields and provide concrete inhabitants.
- For each new rule, explain context usage and the principal and commuting cut cases.
  Prove soundness and cut elimination incrementally. When a proof fails, investigate
  the statement, rule and model before changing the design. Record the rationale.
- Prefer general statements with explicit hypotheses. Preserve multiplicity under
  exchange. Test both positive derivations and failures of plausible invalid rules.
- Use descriptive names and document non-obvious proof invariants. Keep executable
  certificates and proof search separate from derivability in `Prop`.

## Current proof priority

- Follow the active order in `docs/roadmap.md`. Preserve the checked
  propositional height bounds and quantified frame equivalence in
  `docs/context-shape.md`. The abstract transition frame theorem is
  independent of the object rules. A new internal operational theory
  needs its own adequacy argument before that result applies to it.
- Use Girard's reducibility-candidate method for impredicative predicate
  quantification. Preserve the checked independent soundness, candidate
  adequacy and cut elimination of the quantified specification judgment.
  See `docs/reducibility-candidates.md` for those obligations and the
  separate research on termination of the original sweep.
- Quantify over arbitrary admissible candidate families, not only candidate
  interpretations already constructed from formulas. Prove the candidate
  substitution lemma and the final bridge to cut-free derivability.
- Keep proof-existence cut elimination distinct from termination under
  every order of a specified reduction relation. Neither may be assumed in
  candidate laws.

## Verification

Run `make check` from the root. For build changes, also run a clean `lake build`.
Keep Lean warnings enabled. Extend `logic/Tests/Regression.lean` with examples
and `logic/Tests/Axioms.lean` with both a `#print axioms` entry and a checked
dependency bound for each principal theorem. Review new dependencies explicitly.

Report the commands run, their results, axiomatic dependencies and any remaining
unverified claims. A successful example is evidence for that sequent only.
