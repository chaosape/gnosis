# Gnosis handoff

This file keeps an incremental record of earlier work. Earlier statements that
the tree is uncommitted describe their point in time. The current repository
status and immediate proof obligations are in the final snapshot near the end
of this file.

## Project and scope

Gnosis is a formal verification toolkit guided by knowledge, freedom and power.
Lean 4 proves facts about Logic. Logic has its own formulas and proof rules.

| Component | Role |
| --- | --- |
| Logic | Logic, models, proofs and checking foundations; the only implemented component |
| Prover | Future interactive prover and proof checker |
| Language | Future SML-like language with Hindley-Milner typing, recursion, mutable references and explicit memory management |
| Verifier | Future program verifier using Logic |
| Compiler | Future verified compiler to LLVM IR |
| Runtime | Future runtime implementing logical APIs |

Keep components independent. Language allows aliases; do not add linear types or
ownership restrictions to simplify verification. Allocation identity is separate
from addresses and typed views. Clang and LLVM's backend are initially unverified.

## What is already checked

Do not restart the initial propositional fragment. The development now includes
multiplicatives, additives, exponentials, typed higher-order terms, term and
predicate quantifiers, shared nominal histories, generic quantification
(`nabla`), equality/freshness and encoded positive inductive families.

The combined core has independent resource soundness, consistency and cut
elimination using Girard-style reducibility candidates. Inductive definitions
use predicate quantification. Old positive-calculus proofs translate into
cut-free core proofs. Source elaboration and positivity checking are checked.

Combined algebraic soundness and completeness give both equivalences below.

```text
Valid h g c <-> Provable h g c
Valid h g c <-> CutFree h g c
```

Model laws do not assume derivability. Completeness uses a canonical model
without soundness or cut elimination; only its cut-free corollary uses cut.
Dependency audits check this separation. Principal combined results use
`propext` and `Quot.sound`; some countermodels also use `Classical.choice`.

Important limits:

- Completeness covers the stated generalized algebraic models, not the earlier
  full pointwise resource models. Some older model classes are proved incomplete.
- Algebraic induction proves leastness against formula-denoted invariants only.
- Cut elimination proves existence of cut-free proofs. It is not a full
  executable normalizer or a strong-normalization theorem for proof reduction.
- Full reverse proof transport to the old positive calculus remains open.
- The specification parser is deferred. The logic is not declared finished.

## Latest architectural decisions

The user decided that **Language's operational semantics will be defined inside
Logic**, replacing the earlier plan to define it separately in Lean. Lean
must justify the generic machinery, its interpretation and the verification
and compiler proofs. Concrete implementations still need refinement proofs.

Logical APIs will be the common interface for memory, streams, files, sockets,
threads, synchronization, networks and devices such as GPUs. Verifier reasons
about their internal models; Compiler lowers calls through a specified ABI;
Runtime supplies implementations. Adding an API must not add kernel rules or
unproved axioms.

The proposed `Step : State -> Event -> State -> o` framework uses multisets of
linear facts. Transitions are not ordinary entailments. Separate asynchronous
submission, completion, cancellation and ownership transfer. Verify every
permitted execution, not one successful schedule. Start with sequential
consistency; safety does not imply fairness, termination or liveness.

Runtime behavior must refine its model. Label implementations as verified,
isolated/enforced or assumed conformant. All API/concurrency mechanisms are
unimplemented proposals, outside the current Logic milestone.

## Repository and pending work

- Local path: `/home/chaosape/Repos/gnosis`
- Public remote: <https://github.com/chaosape/gnosis>
- Branch: `main`, tracking `origin/main`
- Last commit: `9ecc649` (`Initialize Gnosis formal verification toolkit`)
- That commit is pushed. The architecture update is still uncommitted.
- Modified files: root README, `docs/architecture.md`, `docs/logic-design.md`,
  `docs/roadmap.md`, and READMEs for Language, Verifier, Compiler and Runtime.
- New untracked files: `docs/logical-apis.md` and this handoff.

Preserve these changes. A fresh GitHub clone lacks them; transfer the working
tree or arrange a commit/push. The subsequent conservativity investigation also
adds `docs/conservativity.md`, `Deep/ConservativityBoundary.lean`, its root import,
regression examples and axiom/dependency audits. These changes are uncommitted.
The latest full `make check` passed after the unrestricted-candidate work:
1426 build jobs, regressions, CLI tests and axiom/dependency audits. Of the
15 new candidate theorems, eight use no axioms and seven use only `propext`
and `Quot.sound`. The earlier nine boundary audits still pass. ASCII,
whitespace and local-link checks passed.

## Where to start

Read [AGENTS.md](AGENTS.md) and the [roadmap](docs/roadmap.md) first. Older
documents describe earlier fragments, not always the newest core. Read
[combined completeness](docs/combined-algebraic-completeness.md) for exact
theorem limits and [logical APIs](docs/logical-apis.md) for the new design.

The main combined code is under:

```text
logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/
```

Start with `Derivation.lean`, `Soundness.lean`, `CutElimination.lean` and
`Algebraic/`. For legacy proof transport, inspect `Induction/Family/Deep/`,
especially `Syntax.lean`, `Rules.lean` and `Transport.lean`.

Separate unresolved research task: full conservativity. Does a core proof of a translated
old sequent imply an old-calculus proof? Read [the investigation](docs/conservativity.md).
Nine boundary theorems are now checked: a cut-free translated proof can use a
predicate invariant and an instantiated premise outside the literal translation
image. That example also has a direct old proof. It does not refute conservativity.
The old induction rule already allows arbitrary old-language invariants; deriving
it in the new core proves only forward transport. Unrestricted reverse transport
still needs an argument controlling arbitrary quantified invariants, or a
separating sequent. Neither has been established. The old represented-candidate
model does not already interpret every new invariant, and existing completeness
does not settle the question. No partial reverse theorem is assumed in the code.
The subsequent attempt adds `Positive/Phase/Unrestricted.lean` and
`UnrestrictedFamily.lean`. It checks the enlarged structural candidate domain,
fixed-point equations for actual signed families, reflection of candidate
membership into old proofs, and identity for constant families. General identity
membership and a sound interpretation of the entire quantified calculus in this
old proof model are still missing. These are candidate lemmas, not a theorem
translating arbitrary quantified proofs. Read the new section of the investigation
before continuing; do not repeat the literal-image counterexample as the new work.
The user has now selected the implementation order in `docs/roadmap.md`.
Complete beta/eta term checking is finished. `HigherOrder.BetaEta` supplies
compatible reduction, capture-safe binder pruning, strong normalization,
local confluence, confluence and a total executable normalizer. The checker
`checkBetaEta` accepts exactly `Convert`; false means no conversion exists.
Its 67 public theorem audits include exact axiom bounds and a transitive
separation check. Principal results use `propext`, `Classical.choice` and
`Quot.sound`, matching the existing term layer. The semantic bridge is
separate in `BetaEtaSoundness`. This is term normalization, not executable
normalization or strong normalization of full logical proofs.

The latest `make check` passed after this increment: 1444 build jobs,
regressions, CLI tests and all axiom/dependency audits. Source and documentation
remain uncommitted. Preserve the earlier architecture and conservativity work.

The next increment completed full typed certificates. `Quantified.Certificate`
now covers all 37 core rule constructors with executable `Tree.check`,
`Tree.sound`, `complete` and `accepted_iff`. Finite fact, freshness, conflict
and instance certificates have soundness and coverage too. `Tree.hasCut`
inspects cuts; accepted free-mode trees have none. `Tree.valid` links
acceptance to the existing resource soundness theorem in a separate module.

The interface is intrinsically typed: indices fix the sequent and history.
It carries no arbitrary object proofs but does inherit syntax well-formedness
conditions. There is no checked decoder for untyped external data yet.
See [the exact boundary](docs/quantified-certificates.md).

Next: implement an executable normalizer on accepted full certificates,
returning accepted free certificates with the same sequent and history.
`Tree.cutFreeExists` already proves such output exists, using core cut and
coverage, but does not compute it. Do not turn this into a noncomputable
choice function and call it normalization. The 24 certificate theorem audits
separate executable data from object proofs, and checking/coverage from cut
and resource models. That certificate milestone passed all 1458 build jobs,
regressions, CLI tests and dependency audits. New runtime cases comprise
16 accepted and five rejected typed certificates. All work remains
uncommitted. The parser remains deferred. Conservativity remains
separate from this agreed implementation sequence.

The current executable increment checks transport for all 37 certificate
rules and all four principal term/predicate instantiations. `Principal` now
reduces sixteen root patterns, including exponential weakening/contraction.
`Focus` tracks one occurrence through exchange and context splitting;
`Producer` and `Consumer` implement nonprincipal commutations, including
binder crossings and generic/pure-theory side contexts. Equal formulas at
different positions remain distinct. `Reusable` only weakens/contracts
contexts accepted by the existing box/pure-test check.

`Reduction` traverses trees and performs bounded passes. Successful
`Tree.normalizeWithin` output is accepted, cut-free and has the same sequent
and history. The former `oneL`/`oneL` boundary example now normalizes.
The former principal generic-block and pure-fact boundary cases now normalize.
`Generic` composes selected block bodies in one shared fresh history.
`FactSplice`, `PureConsumer` and `PureCut` compose finite evidence in fact,
contradiction and rewrite prefixes and handle pure weakening/contraction.
A factR producer's linear resources are consumed once, even during contraction.
Sixteen new declaration bounds and a transitive separation audit cover this
increment, with five generic and ten pure-cut runtime cases. Duplicate-fact
splicing is checked by position.

Producer rewriting now computes term congruence, exposes connectives even
inside captured predicate replacements, and pushes rewriting through right
introductions and nonprincipal left rules. Scope crossings preserve the
shared history. Equality/freshness producers transform finite evidence and
consume any factR resource proof once. Implication emits an argument cut;
its result must still be processed by the runner.

`IdentityExpansion` exposes one layer of every deep formula's identity with
checked acceptance and no cuts. `rewriteStep` expands only an identity
immediately under rewriting. Both `rewriteProducerBoundary` and
`rewrittenIdentityBoundary` now normalize; their direct normal proofs remain.
New tests cover 22 normalization cases, 13 identity-expansion shapes and
cut-free stability.

Residual testing found and fixed factR/promotion with a producer context of
`[one]`. `Tree.factorFactResource` retains that resource proof once outside
the consumer and passes only closed evidence inward. The runner also stops
once cut-free: `reduceCutFree`, `reduceAdd` and `reduceStable` prove literal
preservation, composition of bounded runs and stability with extra fuel.
A sweep itself can introduce cuts; its structural termination is not eventual
success of repeated sweeps.

Next: characterize residual cuts and prove progress of the actual strategy,
then prove that for every accepted `p` some finite `fuel` satisfies
`(p.reduce fuel).val.hasCut = false`. Fallback branches remain; do not infer
exhaustive progress from the listed cases or the passing tests. A fuel-free
runner requires a justified termination argument. Impredicative substitution
can increase formula size. This is now the main proof obligation, not another
syntax feature or a parser.
The candidate existence argument is in `Prop`; it does not compute output.
Do not use choice to pretend it does or assume formula size decreases under
impredicative substitution. Strong normalization remains separate.

The commuting increment adds fourteen declaration bounds and a transitive
separation audit. They exclude object proofs, cut theorems, coverage and
resource semantics. Its runtime cases cover sixteen producer transformations
and nineteen consumer/exponential transformations, including duplicate
occurrences and a mixed box/fact contraction. See
[the exact status](docs/quantified-certificates.md).

Validation of the preceding shared-name and pure-fact increment: `lake build Logic`
and focused Lean regressions passed. `make check` passed all 1494 build jobs,
full regressions, CLI tests and axiom/dependency audits with warnings treated
as errors in test and audit files. The sixteen new audited declarations use
only the existing Lean axioms: four use none, one uses `propext`, and eleven
use `propext`, `Classical.choice` and `Quot.sound`. No project axiom or assumed
normalization result was added. `make ascii` and `git diff --check` passed.
All work remains local and uncommitted; preserve prior changes.

Latest validation, producer rewriting and runner stability: `lake build
Logic` and focused Lean regressions passed. `make check` passed all 1506
build jobs, full regressions, CLI tests and axiom/dependency audits. The
24 new audited declarations use only `propext`, `Classical.choice` and
`Quot.sound`; two need only `propext` and `Quot.sound`. The transitive audit
excludes object proofs, cut theorems, coverage, candidates and resource models.
`make ascii` and `git diff --check` passed. No project axiom, unchecked proof,
new toolchain or build configuration was introduced. Changes remain local.

## Latest increment: exact runner termination contract

`Certificate/Termination.lean` defines `Next q p` as the guarded actual sweep
and `Terminates p` as a finite fuel witness for cut-free `reduce` output.
It proves `Terminates p <-> Acc Next p`. Acceptance survives each step, and
the global accepted-input success goal is equivalent to well-foundedness of
`AcceptedNext`. No theorem proves that global well-foundedness yet.

The bounded API succeeds exactly when the input is accepted and the bounded
run is cut-free. Successful returned data is literally stable under extra
fuel. A rejected raw certificate has a proved infinite self-loop; the API
rejects it immediately. An impredicative self-instantiation regression passes
acceptance and bounded normalization. That runtime example is not a kernel
proof of eventual success for every accepted input.

Next prove progress and accepted-input accessibility for this actual strategy.
The main missing proof is a certificate-specific candidate argument, with
arbitrary admissible predicate families, substitution and constructor adequacy.
Existing continuation candidates forget the proof tree and cannot discharge
this goal merely by providing cut-free existence. Do not present the new
equivalence as completion of the normalization milestone.

Latest validation, termination/API contracts: the focused Termination build,
`lake build Logic`, and `make check` passed. The full build had 1508 jobs;
regressions, CLI tests and all axiom/dependency audits passed. The sixteen
new theorem bounds allow only `propext`, `Classical.choice` and `Quot.sound`.
Their transitive audit excludes object proofs, cut theorems, candidates,
coverage and resource models. `make ascii` and `git diff --check` passed.
No project axiom or build configuration was added. Changes remain uncommitted.

## Latest increment: computational candidate reflection

`Certificate/Candidates.lean` keeps actual proof trees at a fixed history and
formula. Consumer tests must themselves normalize; their cuts with candidate
members must normalize too. Saturation of a normalizing seed stays normalizing.
Arbitrary intersections, including the pole-bounded empty intersection, and
identity membership in every candidate are checked. Accepted cut-free trees
supply concrete seeds. `normalCandidate` contains precisely the accepted
terminating inputs; this definition does not prove universal termination.

`IdentityTermination.lean` checks identity-cut equations. The runner now erases
identity cuts before traversing their premises. This prevents the identity test
from first rewriting a cut-free premise into one containing cuts. Preservation
is checked, and all prior regressions remain required.

`CandidateNormalization.lean` runs without fuel on accessible accepted trees
and on candidate members. It proves agreement with a finite bounded run,
uniqueness relative to all successful bounded runs, and independence of the
candidate witness. It uses standard Lean `Acc.recOn'`, with its checked compiler
translation to recursion. It does not choose output from object cut existence.

Reduction compatibility and world transport are now checked. Captured
substitution for the formula interpretation and full adequacy remain open.
The identity case and reflection are checked; do not report the whole fundamental
lemma as done. Prove that every accepted input is a candidate member before
claiming an unconditional executable normalizer. A generic Girard closure law
is not implied by the name `Saturated`.

Latest validation for computational candidate reflection: focused module
builds and regressions, `lake build Logic`, and `make check` passed. The
full build completed 1514 jobs, followed by regressions, CLI tests and all
dependency audits. The 34 new audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`. Their transitive dependencies exclude
object proofs, old candidates, object cut, coverage and resource models.
`make ascii` and `git diff --check` passed. Changes remain local; preserve
all earlier uncommitted work. No build configuration or toolchain changed.

## Latest normalization work: actual reduction compatibility

The user's active demand is to close total executable normalization for every
accepted full certificate. This is still NOT closed. Do not switch to parsing,
conservativity, runtime design or unrelated logic features.

The strategy changed: evaluate a cut's producer, then consumer, before root
interaction. `SweepStability` proves every cut-free tree is a literal fixed
point. Rewrite exposure is demanded by a cut. Recursive exposure beneath nested
rewrites fixes an accepted exact self-loop discovered in this revision.
`RewriteDemand.nestedTerminates` checks that concrete repair.

`CutEvaluation` proves that sweeping a producer preserves and reflects whole-cut
termination; sweeping a consumer does so when the producer terminates. Whole-cut
termination reflects to both premises. `CandidateReduction` derives actual
forward reduction and accepted backwards expansion for arbitrary saturated
candidates and tests. Membership is invariant under any bounded accepted run.
No new closure axioms were added. Identity-cut termination equivalences remain
valid; literal one-step identity erasure now needs a cut-free premise.

All 26 unary and four binary non-cut constructors now preserve termination.
Their membership results target the maximal candidate, not an interpreted
connective. `ImpredicativeIdentity.chainTerminates` proves termination for every
finite self-instantiation chain of polymorphic identity. It includes active
arguments and instantiation at a quantified type, but only that operator.

The former `TransportBoundary` counterexample used eager rewriting. It is now
a repaired regression: both inputs normalize in one sweep and that sweep
commutes for this example. Do not cite its old negative theorem names or infer
universal transport from its new positive example.

The remaining proof is the world-indexed formula interpretation, full captured
candidate substitution, and cut/interpreted-constructor adequacy. See the
transport update below. No theorem places every accepted certificate
in the candidates. Do not use old object cut elimination or coverage to choose
an executable output, or assume arbitrary cuts terminate in a candidate field.

Validation: `make check` passed with 1532 build jobs, all regression and CLI
tests, and all dependency audits. The new suite includes six rewrite depths,
100 composed cuts and fuel-free evaluation at impredicative chain depth 24.
The 32 new audited declarations use at most `propext`, `Classical.choice` and
`Quot.sound`; their transitive graph excludes object proofs, old cut theorems,
old candidates, coverage and resource models. `make ascii` and
`git diff --check` passed. Preserve all prior uncommitted work. No build
configuration or toolchain changed.

## Interpreted connectives and certificate transport

The user's demand to close total executable normalization is still NOT met.
The exact open theorem remains `forall p, p.check = true -> Acc Next p`.
Do not report the new local rules as the full fundamental lemma.

New checked modules under `Certificate/`:

- `AdditiveCandidates`, `ImplicationCandidates`, `TensorCandidates` and
  `ExponentialCandidates` construct actual interpreted candidates over
  arbitrary saturated inputs. Their introduction and principal elimination
  tests are checked, including active premises and exponential contraction.
- `EvaluationContext` transports finite evaluation through the nested cuts
  and exchanges emitted by principal interaction. `ReusableTermination`
  handles executable reusable-context weakening and contraction.
- `QuantifierInteraction` proves all four principal sweep equations and
  exact termination equivalences for active quantified premises. The
  residual instantiates the normalized body, not the original active body.
- `TransportInteraction` proves recursive consumer identity routing commutes
  with every legal world map (heterogeneous equality only handles context
  casts). `PureCut.pureStructuralCut` now recognizes a consumer identity
  after commuting, avoiding unnecessary producer-rewrite expansion.
- Fact and instance transport now handle the identity world map directly,
  and `IndexCast` proves that retyping along equal context and conclusion
  indices preserves checking, cuts, sweeping, bounded reduction and
  termination. Index casts still do not compare equality evidence.
  `TransportEvidence.identityPreservesEvidence` checks that the former
  freshness example is preserved literally. This removes the spurious
  history-map node but does not establish general identity or composition.

## Checked world transport

Step 1 of the executable normalization plan is complete. Start with
`Certificate/TransportLaws.lean`, `CandidateTransport.lean` and
`InstanceTransport.lean`. `Tree.Agrees` requires two accepted certificates
of the same indexed sequent with equal routing data. The data omit equality
evidence. Transport respects identity and composition after retyping.
`Tree.shape_transport` and `Tree.shape_sweep` imply matching guarded steps,
success at exactly the same fuel bounds, and equivalent termination.

`Saturated.push` saturates the image of an arbitrary candidate. Membership
and tests are preserved and reflected on transported inputs. For each of
the four eigenbody instances, use the corresponding `_iff` lemma to move
from the normalized residual to the original instance. The next proof must
derive the target candidate of that original instance from the formula
interpretation. Keep the actual sweep independent of object cut and coverage.

The unresolved core work is the sequent fundamental lemma under reducible
assumption substitutions. Equality, rewriting, pure-fact cuts and the checked
generic block introduction and opened elimination test still need full
sequent membership in the closed formula interpretation.
Do not add a candidate field assuming the missing substitution theorem.
The new quantified equivalences isolate the obligation; they do not solve it.

Implementation detail: `Principal.reducePromotion` factors the existing
three exponential principal cases. This avoids Lean's equation-generator
heartbeat limit for the large dependent root matcher; no limit was disabled.
The helper preserves the old exponential cases and fallback. The existing
source/consumer evaluation strategy is unchanged except recursive identity
routing. All prior regressions remain required.

The new tests use interpreted connective candidates, reject promotion from
an arbitrary linear context, execute reusable contraction, and check active
premises in all four quantifier cases. Eighty-six new declarations have
explicit axiom bounds and a transitive dependency audit excluding object
proofs, old candidates, object cut, coverage and resource semantics.

Validation: `make check` passed (1552 build jobs, all regressions, CLI tests
and dependency audits). `make ascii` and `git diff --check` passed. The new
axiom bounds allow at most `propext`, `Classical.choice` and `Quot.sound`;
some declarations use none. No project axioms, unchecked proof shortcuts,
toolchain changes or build-configuration changes were introduced. All work
remains uncommitted; preserve the earlier local changes.

## Checked shared-name generic block pair

`Certificate.GenericCandidates` now closes the shared-name generic block
introduction and elimination pair. `Candidates.blockIntro` places a checked
`blockR` premise into the saturated block candidate. `Candidates.blockLeftTest`
proves that every normalizing continuation tested against the opened body is
a test against `blockL` for the saturated block candidate.

The result uses arbitrary saturated inputs, side contexts and continuations.
Its proof follows the real reducer by reducing the `blockR` premise and the
`blockL` continuation, then proving termination of their principal
interaction. Supporting exchange, split, closure and routing lemmas preserve
the exact shared history and sequent. The module adds no rule or axiom and does
not prove full sequent adequacy or global normalization.

A concrete shared-name unit regression checks candidate membership for
`blockL`, termination of the resulting cut and bounded normalization through
the actual reducer. The focused module, regression, full Logic build and
complete axiom file pass. Root `make check` passed with 1,614 build jobs, all
regressions, CLI tests and the complete axiom report. The axiom file reports
180 bounds. The new
declarations use only `propext`, `Classical.choice` and `Quot.sound`, with a
transitive dependency audit excluding object proofs, cut theorems, old
candidates, certificate coverage and resource models.

## Closed generic formula interpretation

`Certificate.ClosedGenericCandidates` connects the shared-name generic block
pair to the actual closed formula interpretation. It proves that extending
the closed assignment by a fresh nominal still acts as the identity on the
opened body. `closedCandidate_nabla` identifies the closed interpretation of
`.nabla` with the saturated block candidate over the closed opened body.
`closed_blockIntro` places every member premise of `blockR` in that candidate.
`closed_blockLeftTest` turns every normalizing one-step continuation test
against the opened body into a `blockL` test of the closed candidate.

The proofs cover arbitrary shared-name side contexts and continuations. They
use the existing block proof plus exact candidate and assignment retyping, so
they introduce no rule, axiom, candidate field or reducer step. Regressions
check the candidate equality, introduction membership, elimination test and
termination of a concrete shared-name cut at the empty closed history. This
closes the closed-interpretation wrapper for generic introduction and one-step
opened elimination tests. It does not establish full sequent membership,
arbitrary assumption contexts, rewriting, pure-fact cuts or executable
normalization.

## Quantified tests and fixed equality facts

`Certificate.UniversalCandidates` checks both universal quantified
elimination tests through the transported eigenbody candidate.
`Certificate.ExistentialCandidates` checks both existential tests while
keeping a per-witness consumer-test family as an explicit hypothesis. The
latter does not derive that family from the formula interpretation. Both
modules follow the actual reduction order and use the checked principal
termination equations. They do not prove captured candidate substitution or
full sequent adequacy.

`Certificate.FixedCandidates` proves that membership in a cut-free candidate
is equivalent to acceptance plus finite runner termination. It covers `facts`
and `factR` for the fixed equality and freshness leaves. The pure-fact
elimination rule, arbitrary rewriting and cuts against equality or freshness
producers remain open. `Certificate.ClosedFixedCandidates` proves that checked
`facts` evidence and `factR` resources for closed equality and freshness
formulas belong to the actual history-indexed formula interpretation. The
focused regressions and complete axiom file pass. The axiom file reports 206
bounds; the new declarations use only `propext`, `Classical.choice` and
`Quot.sound`, with the same transitive exclusion list.

`Certificate.PureFactCandidates` adds a semantic candidate for one pure fact.
Its seeds are checked `facts` evidence and `factR` evidence whose resource
belongs to the saturated unit candidate. It proves that these seeds normalize
and belong to the candidate. `factLeftTest` follows the actual reducer to
prove that `factL` is an elimination test of this semantic candidate, covering
both seed forms. `factCandidateBelowCutFree` shows that the semantic candidate
is contained in the opaque cut-free candidate for the same fact. It does not
identify the candidates, prove `factL` against the opaque candidate, or close
arbitrary assumption contexts, rewriting, cuts or global normalization.
`ClosedPureFactCandidates` proves that every semantic candidate member belongs
to the actual closed formula interpretation after the closed assignment cast.

`Certificate.AbsurdCandidates` proves the full constructor-adequacy law for
`absurdFacts`. Every accepting conflict certificate belongs to every saturated
candidate, with an arbitrary linear suffix and arbitrary conclusion. The
supporting induction covers every constructor of the checked consumer
traversal. It handles binder weakening, transported conflict evidence and the
exact resulting context casts. The final theorem reduces a normal consumer and
uses the actual cut sweep to return to the original cut. This closes the
explicit-contradiction constructor, not equality/freshness cut adequacy,
arbitrary pure assumptions, rewriting or unrestricted normalization.

## Current handoff snapshot

The typed quantified certificate library covers all 37 core rule constructors.
Its checker soundness, coverage, transport, principal reductions, nonprincipal
commuting reductions, pure-fact cuts, rewriting, bounded runner, exact
termination contract and fixed-history candidate reflection are checked.

The history-indexed formula interpretation is checked over arbitrary
admissible predicate parameters. Captured term substitution, predicate
renaming, replacement-parameter generation and `interpretation_replace`
through every formula constructor and binder are checked. The related
221-declaration dependency audit excludes object derivations, cut theorems,
old candidates, certificate coverage and resource models. These declarations
use only `propext`, `Classical.choice` and `Quot.sound`.

The immediate open obligation is the remaining constructor adequacy for the
fixed-history candidates under reducible assumption substitutions. The
closed shared-name generic introduction and one-step opened elimination test,
and all four quantified elimination-test forms are checked. The fixed equality and
freshness `facts` and `factR` introduction shapes are checked, and `factL` is
checked against the semantic pure-fact candidate. Its members are checked to
belong to the actual closed formula interpretation. Remaining work includes
deriving the existential per-witness tests from the formula interpretation,
proving `factL` against the opaque cut-free interpretation, arbitrary
assumption contexts, rewriting, equality/freshness cut adequacy, and
integration of every checked rule into full sequent membership. Constructor
adequacy must imply membership of every accepted certificate in its formula
interpretation.

After that, prove the accepted-input accessibility theorem

```text
forall p, p.check = true -> Acc Next p
```

for the actual guarded sweep. This is the remaining path to unconditional
executable normalization. Full conservativity and strong normalization of
arbitrary proof reductions remain separate open investigations. Do not report
cut-free existence, local principal reductions or bounded regression success
as those stronger theorems.

The last verification before the repository snapshot was `make check`, with
1,630 build jobs, all regressions, CLI tests, the full axiom report and the
221-bound quantifier/fixed-fact/closed-interpretation/closed-generic/pure-fact/absurd-fact
dependency audit passing. `make ascii` and `git diff --check` also passed.
`opencode.json` is local editor configuration and is intentionally excluded
from version control.

## Working rules

- Standard English keyboard characters only: for example, write
  `A ** B`, `A -o B`, `A & B`, `A + B`, `!A` and `G |- C`.
- No `sorry`, `admit`, project axioms or assumptions of the desired theorem.
- Preserve the audited separation of syntax, semantics, soundness and cut.
- Add regressions in `logic/Tests/Regression.lean`; add `#print axioms` and
  checked dependency bounds in `logic/Tests/Axioms.lean` for principal results.
- Run `make check` from the root. Build changes also require a clean Lake build.
  Keep pinned Lean `leanprover/lean4:v4.37.1`; do not edit generated `.lake/` files.
- Report exact checked statements and limits. An example is not a general
  theorem. The user wants sustained proof work, not feature scaffolding.

```sh
cd /home/chaosape/Repos/gnosis
git status --short --branch
make check
```

Prior Codex session: `01a29f77-e2fd-7782-b775-884fd5b6c97b`.
