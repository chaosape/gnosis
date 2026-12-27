# Working on Gnosis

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
  obligations. It adds no family-call inference rule; obligation normalization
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
  Full executable proof normalization remains open. `HigherOrder.BetaEta`
  now checks compatible beta/eta term reduction, strong normalization,
  confluence and a total executable normalizer. `checkBetaEta` decides exactly
  the existing `Convert` judgment, including rejection. Keep its syntactic
  metatheory independent of resource semantics and object cut; its semantic
  bridge is in `BetaEtaSoundness`. Do not equate term strong normalization
  with proof strong normalization. `Quantified.Certificate` now has typed
  trees for all 37 core rules, executable checks, soundness and coverage.
  Data carries finite membership, permutation, freshness and equality evidence,
  never arbitrary object proofs. Its indices assume a well-typed input value;
  do not claim a decoder/checker for raw external data. Keep checking and
  coverage independent of resource soundness and object cut. `Tree.valid`
  and `Tree.cutFreeExists` are separate bridges; the latter proves existence,
  not executable normalization. `Certificate.Transport` now computes legal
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
  `normalizeWithin` output is accepted, cut-free and has the original sequent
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
  Keep this strategy-specific accessibility distinct from strong normalization
  of all reductions, and its candidate obligation distinct from cut-free
  existence. The new characterization is independent of object cut and models.
  `Certificate.Candidates` now checks fixed-history proof-specific saturation:
  normalizing seeds stay normalizing, arbitrary intersections are bounded by
  the pole, and identity belongs to every candidate. Tests themselves must
  normalize; neither candidate laws nor the maximal candidate prove that all
  accepted inputs normalize. `IdentityTermination` checks identity-cut termination equivalences.
  Literal identity erasure requires a cut-free premise. `CandidateNormalization` executes without fuel on
  candidate members and checks agreement with bounded execution and independence
  of the candidate witness. Its standard Lean accessibility recursor is compiled;
  do not substitute a choice from object cut-free existence.
  `Certificate.Interpretation` now checks the structural history-indexed formula
  interpretation over arbitrary predicate parameters, agreement under extending
  assignments, captured term substitution and predicate renaming.
  `InterpretationReplacement` constructs the replacement parameter for an
  arbitrary formula body and proves agreement under term substitution, predicate
  renaming and world transport. `interpretation_replace` proves naturality for
  replacement beneath every formula constructor and binder. General constructor
  adequacy, full sequent membership and normalization of every accepted input
  remain open.
  `UniversalCandidates` and `ExistentialCandidates` check all four quantified
  elimination-test forms against the real reducer. Universal tests use the
  transported eigenbody candidate. Existential tests retain the per-witness
  candidate family as an explicit premise and test every instantiated
  consumer. These are local elimination tests, not the captured-substitution
  law or full sequent adequacy.
  `FixedCandidates` proves that membership in a cut-free candidate is
  equivalent to acceptance plus finite runner termination. For the equality
  and freshness leaves, pure `facts` evidence is a cut-free seed, while
  `factR` preserves termination from a member of the unit candidate. Pure-fact
  elimination through arbitrary consumers, rewriting and cuts remain open.
  `ClosedFixedCandidates` connects checked equality and freshness `facts`
  evidence and `factR` resources to the actual closed formula interpretation.
  This is introduction-shape membership, not assumption adequacy, pure-fact
  consumer adequacy, rewrite adequacy or cut adequacy.
  `PureFactCandidates` defines the saturated semantic candidate generated by
  checked `facts` evidence and resource-carrying `factR` seeds supported by the
  unit candidate. It proves membership for those seeds and proves `factL` is a
  test of this candidate. `factCandidateBelowCutFree` keeps it below the opaque
  cut-free candidate. This does not identify the two candidates, make `factL`
  a test of the opaque candidate, or close arbitrary assumption contexts,
  rewriting, cuts or global normalization.
  `ClosedPureFactCandidates` proves that every member of the semantic pure-fact
  candidate belongs to the actual closed formula interpretation after the
  closed assignment cast. This remains a containment result.
  `AbsurdCandidates` proves constructor adequacy for `absurdFacts`: every
  accepting conflict certificate, with an arbitrary retained linear suffix
  and conclusion, belongs to every saturated candidate. The proof traverses
  every consumer constructor, accounts for binder transport and exact
  context casts, and discharges explicit contradictions against pure and
  ordinary consumers. It does not close equality/freshness cut adequacy,
  arbitrary pure assumptions or rewriting, or global accepted-input
  termination.
  Do not call this fixed-history layer the complete Girard interpretation or an
  unconditional executable normalizer.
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
  normalize every accepted input.
  `ClosedGenericCandidates` connects that pair to the actual closed formula
  interpretation. It proves that the fresh extension of the closed assignment
  acts as the identity on an opened body, that the closed `.nabla` candidate
  is exactly the saturated block candidate over the tested body, and that
  `blockR` membership and every one-step opened `blockL` test transport to the
  closed interpretation. Full sequent membership, arbitrary assumptions,
  rewriting, pure-fact cuts and executable normalization remain open.
  The universal and existential candidate modules also close their four
  quantified elimination-test shapes, with the existential per-witness
  assumptions kept explicit. They do not prove captured substitution from the
  formula interpretation. Fixed equality and freshness evidence and `factR`
  are checked in the cut-free candidate, but pure-fact elimination and cut
  adequacy are not implied.
  `QuantifierInteraction` identifies all four normalized-instance residuals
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
  Prioritize that progress/termination obligation before claiming a full
  executable normalizer. Impredicative substitution need not decrease size.
  Failure is not underivability or evidence against cut elimination.
  Keep executable transformations and their preservation independent of
  object derivations, candidate cut, coverage and resource models. The parser
  remains deferred.
  Keep research proposals in `docs/` distinct from checked results. Update the
  roadmap when a milestone changes.
- Keep the logic independent of particular programs, compilers or runtime layouts.
  Keep Language's type system independent of verification conditions.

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

- Use Girard's reducibility-candidate method for impredicative predicate
  quantification. Follow the obligations in `docs/reducibility-candidates.md`.
- Prioritize an explicit quantified judgment, independent resource soundness,
  candidate adequacy and cut elimination. Tie supporting work to named proof
  obligations; do not report syntax or substitution milestones as completion.
- Quantify over arbitrary admissible candidate families, not only candidate
  interpretations already constructed from formulas. Prove the candidate
  substitution lemma and the final bridge to cut-free derivability.
- Keep proof-existence cut elimination distinct from strong normalization of
  a specified reduction relation. Neither may be assumed in candidate laws.

## Verification

Run `make check` from the root. For build changes, also run a clean `lake build`.
Keep Lean warnings enabled. Extend `logic/Tests/Regression.lean` with examples
and `logic/Tests/Axioms.lean` with both a `#print axioms` entry and a checked
dependency bound for each principal theorem. Review new dependencies explicitly.

Report the commands run, their results, axiomatic dependencies and any remaining
unverified claims. A successful example is evidence for that sequent only.
