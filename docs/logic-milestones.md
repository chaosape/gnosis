# Logic milestones and proof investigations

This is the historical record of the specification calculus before the
two-level plan. It preserves the checked scope and the detailed proof plans
for outstanding research. References to an active milestone or a next step
below are historical. Use the [current roadmap](roadmap.md) for priorities,
including the [future API work](roadmap.md#future-logical-api-and-concurrency-program).

## Current completion boundary

The [positive fixed-point calculus](positive-fixed-points.md) now has checked
soundness and cut elimination for general signed positive recursive bodies,
including non-strict occurrences under implication domains. Typed source
elaboration and arbitrary finite dependent block nesting are checked too.
Earlier strict proofs embed with unchanged resource meanings. The earlier
[recursive source extraction](recursive-extraction.md) pass remains checked
for its strict grammar. The separate [signed source elaborator](signed-source-elaboration.md)
now accepts every existing positive Template System, including arbitrarily
nested captured double-negative occurrences. [Exact quantified positivity](quantified-positivity-checking.md)
also checks direct core definitions, with compiler agreement on old sources.
The [shared predicate-world foundation](predicate-worlds.md) now checks mixed
term/predicate/name declaration histories, support-aware semantic substitution,
predicate-binding semantics and concrete scope/interchange counterexamples.
It adds no object inference rules.
The subsequent [predicate-binding syntax](predicate-binding.md) now has checked
capture-avoiding replacement, supported interpretation and syntactic shared-world
substitution. It also identifies an additional logical-signature support condition
needed for fresh lifting and supplies both an inhabitant and counterexamples.
The [quantified development core](quantified-core.md) now has an explicit
judgment, derivation substitution, independent resource soundness and general
cut elimination, including impredicative predicate quantification. It also
integrates shared-name generic blocks and history-generated equality/freshness
facts. The [assumed-fact extension](quantified-assumed-facts.md) now adds
finite fact entailment, contradiction, persistent tests and a checked side-world
interface. Candidate interpretation, captured replacement, adequacy and reflection
are checked. The source-history admissibility invariant is preserved under
all binders. See [generic blocks and facts](quantified-nominal-facts.md).

The [equality congruence extension](quantified-equality.md) now checks rewriting
through arbitrary predicate parameters and every binder, with independent
resource soundness and candidate cut elimination.

The [encoded induction extension](quantified-induction.md) now supports typed
signed-positive recursive predicates capturing ordinary and predicate binders.
Fold, unfold, invariant induction, nested parameter variance and supported
semantic leastness are checked. Closure proofs may use explicit reusable
specification assumptions; the represented resource stays linear. These are
derived rules in the existing quantified judgment, covered by its cut theorem.

The [simultaneous family extension](quantified-families.md) now derives
constructor introduction, unfolding and induction for arbitrary finite
heterogeneous families with captured parameters. Supported semantic leastness,
nested parameter variance, translation of the old signed equations and equality
of their old/new least-fixed-point meanings are checked.

[Combined algebraic soundness and completeness](combined-algebraic-completeness.md)
are now checked for the full quantified judgment in mixed-history linear
doctrines, including encoded induction. Completeness for the earlier full
pointwise resource semantics is not claimed. The term beta/eta checker is complete.
[Total executable cut elimination](quantified-certificates.md#total-executable-cut-elimination)
is checked for the full typed quantified certificate API.
[Innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination)
terminates and is confluent. [Eager inversion](quantified-certificates.md#optional-eager-inversion)
is optional. The checker accepts valid full proofs containing cuts.
Full legacy conservativity and termination of sweeps without search
remain open.
The raw quantified syntax still permits opaque
`fixed` leaves, but the new deep translation uses only atomic tests and units
there and expands all compound legacy formulas.
The sections below record the checked fragments and their successive extensions.

The [deep legacy integration](deep-legacy-embedding.md) now completes the
previously missing formula/proof bridge: all old positive derivations produce
cut-free quantified proofs, all old formula meanings are preserved, and the
existing recursive source compiler emits deeply expanded quantified formulas.
This is independent of legacy cut elimination. The subsequent source elaborator
and algebraic layer close the broader-source and combined-completeness gaps.
Full legacy conservativity remains a separate obligation.

## Checked proof milestones

The impredicative candidate proof acceptance gate is met for the explicit
quantified judgment: independent soundness, arbitrary represented predicate
candidates, candidate substitution, reflection and general cut elimination
are checked. The generic and history-fact extensions pass the same gate.

Equality-respecting predicate candidates, their replacement witnesses, general
rewriting and the extended fundamental lemma are now checked. Signed induction
with captured parameters is now derived in that judgment. Its arbitrary-candidate
variance theorem is independent of cut and semantics; derived source rules use
the existing core cut theorem, and semantic minimality has an independent proof.
The finite-family encoding now checks simultaneous derived rules and semantic
leastness, and translates old signed equations with their resource meanings
preserved. Deep formula translation, literal substitution/filling compatibility,
full old derivation transport and compiler-output integration are now checked.
The transport proof uses no old cut theorem or semantic conversion rule.
Automatic signed source elaboration is now checked for every existing positive
template System. The combined algebraic model, independent soundness, canonical
completeness and cut-free completeness are also checked. The innermost reduction
below allows any choice of a cut with two cut-free premises.

## Checked baseline

The current library covers single-conclusion propositional intuitionistic
linear logic with multiplicatives, additives and the exponential `!`.
`make check` builds the library, elaborates
regression proofs and checks the axiom report.

| Claim | Lean declaration in namespace `Logic` |
| --- | --- |
| Derivations in either mode are algebraically valid | `algebraSoundness` |
| The canonical algebra interprets formulas as their equivalence classes | `Lindenbaum.truth` |
| The canonical algebra reflects proofs and refutes every underivable sequent | `Lindenbaum.reflects`, `countermodel` |
| Algebraic validity coincides with full and cut-free derivability | `completeness`, `algebraValid_iff_provable`, `algebraValid_iff_cutFree` |
| Every resource model gives an algebra with the same valid sequents | `ResourceModel.asAlgebra_valid`, `algebraToResource` |
| Additive distributivity separates resource validity from derivability | `resourceDistribution`, `Diamond.refutesDistribution`, `noDistribution`, `resourceIncomplete` |
| Tensor and implication form a residual pair | `PartialModel.residual`, `Model.residual` |
| Defined joins can be regrouped in either direction | `PartialModel.reassoc`, `PartialModel.reassocLeft` |
| Total models embed with unchanged interpretations and validity | `Model.toPartial_interp`, `Model.toPartial_context`, `Model.toPartial_valid` |
| Derivations in either mode are valid in every resource model | `resourceSoundness` |
| Exact partial models embed with unchanged validity | `PartialModel.asResource_valid` |
| Soundness specializes to exact partial and total models | `partialSoundness`, `soundness` |
| The exponential gives the greatest persistent predicate contained in its body | `ResourceModel.derelict`, `ResourceModel.bangPersistent`, `ResourceModel.bangGreatest` |
| Reusable contexts denote persistent predicates | `ResourceModel.persistentContext` |
| Discardability alone cannot justify promotion or duplication | `invalidBangFromWith`, `invalidDuplicationFromWith`, `noDuplicationFromWith` |
| Exclusive slots compose precisely when distinct | `Slots.distinct`, `Slots.tensor`, `Slots.wandZero` |
| A sequent valid in every total model is refuted by slots and underivable | `totalClash`, `slotsCountermodel`, `noSelfClash` |
| A cut between cut-free premises is admissible | `cutAdmissible` |
| In an exact model, a reusable context can only hold at the unit | `PartialModel.reusableUnit` |
| Weakening and contraction of reusable contexts | `weakenReusable`, `contractReusable` |
| Substitution for a promoted assumption given cut on its body | `Reduction.promotedCut` |
| An arbitrary atom cannot be promoted from itself | `noPromotion` |
| Exact partial models are incomplete for the language with `!` | `bangFromWithValid`, `noBangFromWith` |
| Every full derivation has a cut-free proof of the same sequent | `cutElimination` |
| Inversion of conjunction right and disjunction left | `withRightIff`, `plusLeftIff` |
| Concrete failures of copying and discarding an atom | `noDuplicationModel`, `noDiscardModel` |
| Underivability of both sequents, even with cut | `noDuplication`, `noDiscard` |
| No atom is provable from the empty context | `consistency` |
| Additive falsity is unprovable from the empty context | `zeroConsistency` |

The [axiom audit](../logic/Tests/Axioms.lean) checks each dependency bound.
The two-count and six-element models and their pointwise counterexamples
use no axioms. Algebraic soundness, cut and inversion use only `propext`.
Algebraic completeness and resource soundness use `propext` and `Quot.sound`.
These bounds apply to the propositional results in the table. The audit also
records uses of `Classical.choice` in later fragments.

The [completeness theorem](completeness.md) covers the current propositional
calculus. The [certificate checkers](certificates.md) have checked
soundness. [Executable propositional cut elimination](certificate-cut-elimination.md)
now transforms accepted trees and reference tables into accepted cut-free
trees. It preserves the entire end sequent and supports cut-free theorem
application. Termination is checked for the Gentzen reduction program,
including promoted multicut; it is not inferred from certificate existence.
[First-order cut elimination](first-order-cut-elimination.md) now also handles
quantified trees and references, with capture-avoiding proof substitution and
cut-free application of theorems saved in another variable scope. Success,
cut absence, exact end sequents, resource validity and indexed algebra
validity are checked. The separate nominal reference and inductive
certificate formats still lack general executable cut elimination. A future
resource semantics aiming for completeness must account for the failure of
additive distributivity.

The [finite-list fragment](list-induction.md) has checked constructor rules,
linear induction, resource soundness, cut elimination and conservativity over
embedded first-order sequents. Its open-list case rule ranges over every
finite spine. The separate [finitary calculus](finitary-list-induction.md)
checks map, resource soundness and cut elimination using one generic cons
step. Cut between two inductions pairs their invariants.

[Positive declarations](positive-declarations.md) now give finite induction
over user-specified constructor signatures and mutually recursive predicates
on strict children. Lean checks leastness, soundness, and cut elimination
for the whole fragment, including binary trees and mutual parity.

The one-sort [nominal experiments](logic-design.md#checked-nominal-semantics-experiments)
check ordered histories, a cofinite fresh-witness theorem, and two contrasting
resource models. The finite bag model admits a common fresh choice across every
split. The cancellation model refutes a general interchange of tensor and
cofinite quantification. The first-order library also checks application of
a previously proved implication at a typed substitution.

The [typed nominal prefix calculus](nominal-prefix.md) now checks ordered
history substitution, generic left and right, typed equality rewriting and
freshness. It proves soundness, cut elimination and conservativity for the
focused fragment. Cofinite truth agrees with evaluation at a single fresh
name in the supported model class, which includes a concrete finite-bag
model. The [mutual datatype calculus](positive-declarations.md#mutually-recursive-datatypes)
checks leastness, resource soundness and cut elimination with one invariant
per datatype sort. The tree and forest example needs both invariants.

The [generic connective calculus](nominal-connectives.md) now permits `nabla`
under every first-order connective, several designated nominal sorts, and
arbitrary linear contexts. Finite simultaneous opening synchronizes selected
generic assumptions after fixing their resource split. Soundness, cut
elimination, first-order conservativity and countermodels are checked. A
checked strict-extension theorem explains why single-assumption generic rules
were insufficient. Pointwise cofinite resource semantics is still proved
incomplete by additive distributivity. The [scoped nominal extension](scoped-nominal-logic.md)
now integrates ordered histories and freshness tests beneath all of these
connectives. Legal history maps preserve proofs and model environments;
soundness, cut elimination, conservativity and countermodels are checked.
Empty-block scope discharge resolves the previous fresh-name retraction
obstacle. The stronger [equational extension](equational-nominal-logic.md)
now integrates a reusable side theory and proves general equality transport
through every formula constructor. Contradictory freshness/equality elimination,
soundness, cut elimination, consistency and test-free conservativity are checked.
The original test-only calculus is proved strictly weaker. Pointwise
cofinite resource semantics is proved incomplete for the equational calculus
as well; additive distributivity remains a separating sequent. The next integration
obstacle is also checked: full predicate function spaces contain values without
finite nominal support. A [supported arrow model](nominal-higher-order-model.md) now resolves that
obstruction, including lambda substitution, beta/eta laws, quantified resource
soundness, ordered histories and coherent name-bag observations. The
[combined calculus](higher-order-nominal-logic.md) now checks higher-order
terms, every linear connective, ordinary and generic quantification,
world substitution and equality transport in one judgment. Its independent
soundness, cut admissibility, cut elimination, consistency, propositional
conservativity and resource-completeness separation are checked.
[Supported least fixed points](supported-fixed-points.md) have proved
leastness, monotone fold/unfold, equivariance and exact finite-iteration
semantics. Inductive formula rules are still absent from the combined judgment.

[First-order completeness](first-order-completeness.md) is checked for
term-indexed linear hyperdoctrines. Validity coincides with both full and
cut-free derivability. Every existing first-order resource model embeds
with unchanged validity. A six-element constant doctrine shows that the
pointwise resource subclass is incomplete.

The [certificate library](certificates.md) checks every propositional and first-order rule
using finite trees or references to earlier entries. Acceptance implies
derivability, every derivation in either calculus has an accepted tree, and every
theorem has a cut-free certificate. Theorem application builds a checked cut
while preserving all linear assumptions. Typed first-order certificates check
variable scopes across all four quantifier rules. Both calculi have verified
tree-to-reference export, reference-certificate completeness and existence of
cut-free reference certificates. Their ASCII JSON readers, writers and
command-line checker support both tree and reference certificates. First-order
input is decoded into intrinsically typed syntax before proof checking.
Acceptance of text implies derivability of an independently supplied expected
sequent. General first-order round-trip theorems now cover typed terms,
formulas, contexts, sequents, rules, trees and reference lists through raw data.
Export to raw documents preserves acceptance and rejection exactly. JSON text
round trips and the CLI are regression-tested; a general JSON text round-trip
theorem and a verified IO/runtime refinement remain open.

The [inductive certificate checker](inductive-certificates.md) covers positive
declarations and mutually recursive strict-child datatype families. Lean checks
soundness, resource validity, certificate completeness, cut-free certificate
existence and checked theorem composition. Regressions cover tree/forest tags,
field-scope failures and universal rejection of owned-resource duplication.

The [nominal prefix certificate library](nominal-certificates.md) now checks
freshness evidence, prefix goals and focused entailments, including equality
rewriting and generic left/right. Lean proves soundness, validity, certificate
completeness and cut-free certificate existence. Checked theorem-use plans
chain applications and legal history substitutions while retaining their
evidence and all linear contexts. Regressions include later-variable
instantiation by an earlier fresh name and universal rejection of
self-freshness and unpaid reflexivity.

[Nominal reference certificates](nominal-reference-certificates.md) now cover
all four judgment kinds in one table, matching typed scopes and complete
ordered histories. Verified exports flatten all first-order, freshness, goal,
focused and plan evidence. Reference soundness, completeness, cut-free
certificate existence and direct application/composition/instantiation are
checked. Proof sharing preserves linear multiplicity. This adds no nominal
inference rules, text format or executable cut elimination procedure.

The [higher-order term foundation](higher-order-terms.md) now has simple
arrow types, arity-checked type constructors, explicitly instantiated
polymorphic constants, and lambda terms. Lean checks capture-avoiding
substitution, beta/eta conversion soundness, beta confluence, strong
normalization and uniqueness of beta-normal forms. Both fuel-limited and
total executable beta normalizers have correctness proofs. Finite syntax
equality and confluence give a complete executable beta-equivalence checker.
Complete executable beta/eta checking is now checked separately in
`HigherOrder.BetaEtaCheck`. Its compatible reduction relation has strong
normalization, local confluence, confluence and unique normal forms. The
checker accepts exactly `Convert` and rejects exactly its negation, including
open terms and conversion beneath binders and in higher-order arguments.
Its semantic bridge is separate from the syntactic metatheory. This concerns
term reduction, not termination of proof reductions.

The [higher-order linear formula layer](higher-order-linear.md) integrates
terms modulo explicit beta/eta conversion with all propositional connectives.
Its labelled core has soundness, cut elimination and algebraic completeness.
The higher-order instance checks term substitution, theorem application and
soundness for term/resource models. Concrete strict-token countermodels
refute copying and discarding. Completeness applies to arbitrary algebraic
valuations of conversion classes, not to the narrower term/resource class.
The new
[higher-order quantified calculus](higher-order-quantifiers.md) adds universal
and existential binders over all simple types beneath every connective,
including bang. It checks substitution, resource soundness, cut elimination,
consistency, concrete quantifier countermodels, theorem application and
conservativity over the propositional layer.
[Indexed completeness](higher-order-completeness.md) now equates validity in
beta/eta-respecting term-indexed linear algebras with full and cut-free
derivability. Every existing resource model embeds with unchanged validity;
a checked additive-distribution separation proves that subclass incomplete.
[Observation templates](observation-substitution.md) replace atoms by resource
formulas beneath every binder, with proof transport, semantic revaluation and
a theorem that characterizes all natural replacements as one-parameter
templates. The later quantified core handles impredicative predicate
substitution. The combined inductive kernel implements typed positive
fixed-point integration.

[Typed positive predicate bodies](predicate-induction-foundation.md) now
have capture-avoiding argument and predicate substitution, cut-free
functorial proof transport through every supported binder, and coherent
supported relation interpretations. Leastness, invariant soundness and
finite principal cut reductions are checked. A supported universal-recursion
counterexample proves that finite semantic unfolding stages do not exhaust
the least fixed point. These results do not yet add an unrestricted
inductive inference rule.

[Positive fixed-point formulas](fixed-point-cut-elimination.md) now have a
separate propositional calculus with all linear connectives and bang.
General induction cuts are eliminated using continuation candidates, with
arbitrary-size invariants. Independent soundness, completeness for admissible
Henkin models, ordinary resource-model instances and propositional
conservativity are checked. Nested fixed points are closed with respect to
the enclosing recursive parameter. The later `Inductive.Kernel` extension
now integrates typed predicate bodies and shared nominal worlds.

[World-indexed candidates](world-indexed-candidates.md) now preserve typed
positive bodies through every supported binder, with synchronized generic
blocks, closure transport, interpretation substitution and predicate
composition. A conditional least-candidate theorem checks the principal
induction argument given explicit fold/induction rules; empty recursion
provides a concrete instance. This earlier interface remains conditional;
the actual rules and their cut theorem are now in `Inductive.Kernel`.

[Equality conversion](equality-conversion.md) now closes the pointwise
argument-equality obligation for this construction. Structural conversion
preserves arbitrary derivations, legal worlds and linear multiplicity
without using a cut theorem. Equality-respecting least candidates retain
the substitution and predicate-composition laws. Their fold/induction
interface remains conditional. `Inductive.Kernel` now implements the binder
and uses the actual rules in its least-candidate theorem.

## Combined inductive kernel milestone

The [combined typed nominal fixed-point kernel](combined-inductive-kernel.md)
now has actual formula/body syntax and fold/induction constructors. Checked
results include substitution, arbitrary structural equality conversion,
independent supported-resource soundness, candidates for every formula,
interpretation of every inference rule, cut admissibility and elimination,
consistency, and full conservativity over the earlier combined core.
Induction invariants may themselves contain fixed points. The induction cut
argument no longer has an assumed rule interface. The dependency audit
rejects any earlier cut theorem in its transitive dependencies.

Concrete bag countermodels still refute unrestricted deletion and duplication.
Conservativity also preserves rejection of `one & p |- !p`. Additive
distribution proves the current supported pointwise resource class incomplete
for this primitive extension. The later [combined algebraic result](combined-algebraic-completeness.md)
covers its deep impredicative encoding in a generalized model class; it does
not establish reverse conservativity to this primitive judgment.

## Checked general predicate substitution

The [predicate-template extension](predicate-templates.md) adds formula-valued
predicate parameters to the combined kernel's specification layer. Its
15 modules include 119 audited declarations and 52 regression examples.
General negative occurrences and parameterized definitions are now supported;
proof transport respects variance and exact linear multiplicity. The semantic
variance proof ranges over arbitrary supported relations and is checked to
have no cut-theorem dependency. Object predicate quantifiers remain absent.

## Checked simultaneous semantics and invariant obligations

[Simultaneous definitions](simultaneous-definitions.md) now have explicit
heterogeneous positive bodies, joint finite-support interpretations, least
fixed points, fold/unfold equations, simultaneous semantic induction and Bekic
decomposition. Kernel proofs of substituted invariant obligations establish
the corresponding semantic invariant; those obligation proofs can be
made cut-free with the existing cut theorem. Cyclic, heterogeneous and dependent
nested examples, including negative resource checks, are mechanized.

This is not yet a family-call calculus. It adds no kernel inference constructor,
and does not establish cut elimination for simultaneous or dependent nested
binders. The increment has 13 modules, 41 regressions and 120 audited explicit
declarations. Its independent semantics and invariant-soundness graph excludes
all cut theorems.

## Checked predicate candidates and invariant continuations

The [candidate extension](predicate-candidates.md) now covers arbitrary
predicate templates, parameterized local fixed points, term substitution,
predicate replacement and variance at arbitrary candidate valuations.
Standard template proof transport now has no cut-theorem dependency.
Simultaneous candidate intersections have fold, induction, legal-world
transport, equality coherence and cut-free invariant continuations, even
when obligation or client proofs contain cut.

Representation and unfolding are checked for the seeded two-component cycle
and the dependent nested empty cycle. General intersection representation in that older formula language
remains open. Its precise necessary-and-sufficient criterion is checked;
a valid upper invariant alone is proved insufficient. The increment has
11 modules, 43 regressions and 83 audited declarations, with a transitive
no-cut check covering all of them and the standard template transport API.
That candidate increment adds no family-call or predicate-quantifier rule;
the following calculus adds actual family calls.

## Checked simultaneous inductive calculus

The [simultaneous inductive kernel](mutual-inductive-kernel.md) now has actual
heterogeneous family-call formulas and fold/induction constructors. It proves
resource soundness, full family candidate representation, cut elimination,
consistency, core conservativity and a proof-mode-preserving embedding of the
previous single-definition kernel. Candidate soundness uses no cut theorem;
resource soundness uses neither candidates nor cut. The increment has
37 modules, 50 regressions and 498 audited explicit declarations.

The representation gap is discharged for every strictly positive family in
this new syntax. This is not a representation theorem in the smaller old
language, nor a translation of every predicate template. Dependent nested
blocks are checked by the subsequent encoding below. Object predicate
quantification belongs to the later quantified core.

## Checked dependent nested blocks

The [dependent nesting extension](dependent-nesting.md) now compiles arbitrary
finite hierarchies of strictly positive simultaneous blocks into actual
kernel formulas. Typed outer capture commutes with ordinary substitution and
has independent supported semantics. Both syntactic Bekic directions, nested
fold/unfold, induction, exact-context theorem application and regrouping are
cut-free theorems. The derived rules use the already checked simultaneous
cut theorem; no primitive rule or new cut axiom is added.

Independent resource decomposition quantifies over arbitrary supported
valuations, not only represented formulas. Semantic agreement covers every
finite hierarchy. Three-level dependencies, recursive inner bodies, empty
blocks, heterogeneous arities and negative resource examples are checked.
The increment has 10 modules, 43 regressions and 92 audited declarations.

This closes dependent capture for strictly positive block hierarchies. It
does not compile all older predicate templates, introduce predicate
quantifiers, or establish combined algebraic completeness.

## Checked templates over simultaneous and nested formulas

The [template bridge](simultaneous-template-bridge.md) now instantiates every
existing predicate-template constructor at arbitrary formulas of the new
kernel. Term substitution, predicate replacement, old-instantiation agreement,
variance, cut-free proof transport and exact-context theorem use are checked.
This includes local fixed points and negative occurrences of external
parameters. Independent resource compatibility checks both the older kernel
embedding and template instantiation. The bridge has 6 modules, 24 regressions
and 27 audited declarations.

This is a general template-instantiation API, not a recursive-family compiler
or an object predicate binder. Strict positivity of primitive recursive calls
is unchanged.

## Checked source specification compilation

The [specification lowering extension](specification-lowering.md) now adds
19 modules, 41 theorem regressions, 7 compiler execution checks and 139
audited declarations. Checked partial compilation covers direct strictly
positive heterogeneous families, positive supplied predicate parameters and
a captured local fixed point at the root of a singleton equation. Source
fold/unfold/induction and exact-context application are derived cut-free rules.
Independent supported semantic equality covers the complete source and target
least fixed points. A literal double-negative representation obstruction is
proved; this is not a semantic impossibility theorem.

The [contextual extraction extension](contextual-extraction.md) removes the
root-placement restriction for explicitly grouped local definitions. It
compiles finite heterogeneous local groups referenced in supported equation
contexts, including below tensor and ordinary/nominal binders. Multiple outer
equations, source induction, exact-context application, independent least-point
semantic agreement and presentation independence are checked. The increment
adds 7 modules, 37 theorem regressions, 8 execution checks and 71 audited
declarations. Each local body captures the outer family and its own recursive
identity; deeper captured local binders are not automatically extracted.

The [automatic extraction pass](automatic-extraction.md) now discovers
local definitions in existing template-family equation trees. Typed
catalogues and adjusted references have a literal reconstruction theorem for
every original equation. Source rules and independent semantic correctness
refer directly to the input family. The pass includes every direct-compiler
input and preserves direct/manual compiled proofs up to cut-free equivalence.
It adds 10 modules, 35 theorem regressions, 9 execution checks and 98 audited
declarations. Each encountered local body must still pass the existing
local-body checker; deeper captured local binders are explicitly rejected.

The [recursive extraction extension](recursive-extraction.md) closes that
local-body depth gap. Typed dependency chains allow each extracted local to
capture earlier locals and its own recurrence. The mutually recursive source
compiler reconstructs every accepted equation exactly, includes every earlier
automatic input, and has original-source rules and independent semantic
agreement. General proofs cover arbitrary finite depth; regressions include
heterogeneous captures and resource countermodels at every tower depth.
This increment adds 18 modules, 70 theorem regressions, 18 executable checks
and 196 audited declarations.

The [general positive-body extension](positive-fixed-points.md) now supplies
an actual calculus for non-strict positive recursion. Polarity-indexed bodies,
source elaboration, simultaneous induction, independent supported soundness,
cut elimination, consistency, strict-proof embedding and finite dependent
block nesting are checked. It adds 50 modules, 51 theorem regressions,
9 executable checks and 601 audited declarations. The old strict compiler
boundary is preserved as a statement about its original grammar.

The [predicate-world extension](predicate-worlds.md) adds five semantic
foundation modules, 27 regression statements and 76 audited declarations.
All mixed histories have legal concrete environments. Predicate quantifiers
have checked semantic substitution and entailment adjunctions. Countermodels
separate declaration order, refute unrestricted fresh lifting and refute
unrestricted predicate-universal/nabla interchange. This milestone establishes
scope constraints for the future object rules; it does not extend the current
cut theorem to predicate quantifiers.

The [predicate-binding syntax and world action](predicate-binding.md) add
14 modules, 27 theorem regressions, two executable capture tests and 155
audited declarations. Exact semantic replacement and world preservation are
checked, with an explicit, inhabited predicate-signature support condition for
fresh lifting. Renaming and term substitution have literal composition laws.
A subsequent increment adds seven modules, 23 theorem regressions, four
executable checks and 77 audited declarations for literal captured replacement
composition, world-action composition, binder instantiation and eigenvariable
equations. All these proofs are independent of semantic validity and cut. Fixed-point
leaves remain closed over these new predicate slots. This syntax increment
adds no derivability rule; the subsequent quantified core is described below.

## Checked impredicative quantified cut elimination

`Binding.Quantified` now proves independent resource soundness, general cut
elimination, cut admissibility and full/free derivability equivalence for its
propositional, typed term and impredicative predicate rules. Its candidate proof
checks arbitrary represented valuations, captured replacement, the fundamental
lemma and reflection. The 22-module cut increment adds 13 theorem regressions
and 255 audited declarations, all bounded by `propext` and `Quot.sound`.
Dependency checks exclude older cut proofs and resource semantics from candidate
adequacy. See [quantified core](quantified-core.md) for exact coverage.

The subsequent shared-name and history-fact increment adds 13 modules,
24 theorem regressions and 90 audited declarations. Generic block discharge,
conversion equality, history-generated freshness, source-scoped candidate
assignments and their combined soundness/cut proof are checked. Remaining fixed
leaves are opaque except units and equality/freshness tests. A subsequent
six-module assumed-fact increment adds 20 regressions and 77 audited declarations
for fact entailment, contradiction, persistent tests and a derived side-world
interface. Conditional soundness, cut and mode-preserving world transport are
checked. The equality increment adds 13 regressions and 69 audited declarations;
congruence through arbitrary respectful predicate candidates, all binders and
assumed theories now has independent soundness and cut elimination. The subsequent [encoded induction increment](quantified-induction.md) adds
14 modules, 29 theorem regressions and 140 individually bounded declarations.
Signed-positive typed recursive predicates now capture term and predicate
parameters and may contain every current binder. Fold, unfold, induction,
nested parameter variance and supported semantic leastness are checked.
Candidate variance and semantic minimality have independent graph audits;
derived rules reuse quantified core cut. The subsequent [family increment](quantified-families.md) adds 12 modules,
27 regression proofs and 130 dependency bounds. Arbitrary finite heterogeneous
families now have derived fold/unfold/induction rules, supported leastness and
nested capture variance. Old signed equation translation preserves resource
meanings. The [deep integration](deep-legacy-embedding.md) adds 14 modules
and 131 audited declarations. Every legacy positive derivation now translates
to a cut-free quantified proof; every old formula preserves its resource
meaning and has no opaque compound leaves. The existing recursive compiler
emits this syntax with its exact accepted domain retained.
The [signed source elaboration](signed-source-elaboration.md) adds nine modules,
101 audited declarations and 18 regressions. Every existing positive template
System now compiles, including arbitrary finite nested captured double-negative
occurrences. Exact filling, derived source rules and original source resource
meaning are checked. This closes the earlier signed source-discovery gap.
The [quantified positivity checker](quantified-positivity-checking.md) adds five
modules, 45 audited declarations and 14 regressions. Its executable test is
exact for core variance, including object predicate binders and non-strict
local self-recursion. Checked direct-family compilation returns formulas with
cut-free fold/unfold/induction rules and supported semantic leastness.
Both compiler routes now have literally identical acceptance and output on
old source trees; the agreement includes rejected inputs.
The core cut theorem establishes existence in `Prop`. The separate
certificate algorithm below computes a checked output.

The [combined algebraic completeness theorem](combined-algebraic-completeness.md)
adds 13 modules, 118 audited declarations and 19 regressions. The independently
defined mixed-history linear doctrine class has soundness for every core rule,
a canonical quotient model, completeness and cut-free completeness. The result
covers shared generic blocks, predicate quantifiers, pure facts, equality
rewriting and encoded signed induction. Each model also validates fixed-point
unfolding and leastness against formula-denoted invariant families. This does
not claim completeness for the earlier pointwise resource class.

## Remaining work

The selected quantified core now has independent resource soundness,
candidate cut elimination and combined algebraic soundness/completeness in the
stated mixed-history doctrine class. Encoded signed single and simultaneous induction,
full legacy proof transport, all existing positive source-template trees and
exact direct quantified positivity checking are integrated. The following are
separate remaining results, not gaps hidden inside those checked theorems.

The agreed implementation order is:

1. Complete beta/eta term checking: completed. `BetaEta.normalize` is total;
   `checkBetaEta_iff` and `checkBetaEtaRejects` characterize the whole existing
   conversion judgment. Strong normalization and confluence are checked.
2. Full typed proof certificates: completed. `Certificate.Tree` covers all
   37 core rules, including term/predicate instantiation, shared nominal
   histories and finite equality/freshness evidence. Its indices fix the
   sequent; no object derivability proof is a certificate field.
3. Typed certificate-checker soundness: completed. `Tree.sound` proves that
   acceptance yields the corresponding core derivation. `Tree.valid` is a
   separate bridge to the existing resource semantics.
4. Typed certificate coverage: completed. `complete` and `accepted_iff`
   prove that every core derivation has an accepted certificate, in either
   mode. This is existence in `Prop`, not executable extraction from an
   arbitrary erased Lean proof. See [the certificate boundary](quantified-certificates.md)
   for the precise guarantees and external-input limitations.
5. **Total executable cut elimination is complete for typed quantified
   certificates.** `Tree.cutTotal` combines two accepted free certificates.
   `Tree.eliminateCuts` handles all 37 rules by structural recursion on the
   input. `Tree.tryEliminateCuts` succeeds exactly on accepted full inputs.
   Each output has the original history, exact linear context and goal.
   Each single cut interleaves sweeps with a complete enumeration of checked
   free trees. The result has a finite replay. The proof of search termination
   uses checker soundness, mathematical cut admissibility and coverage.
   Search can be impractical. The [proof and limits](quantified-certificates.md#total-executable-cut-elimination)
   explain why termination of sweeps alone remains a separate goal.
6. **Innermost cut elimination terminates and is confluent.**
   [`Innermost.termination`](quantified-certificates.md#termination-of-innermost-cut-elimination)
   covers any order of whole `Tree.cutTotal` steps. `Innermost.maximalRun`
   proves that every maximal run on accepted input takes one step per
   original cut and returns the exact tree computed by `Tree.eliminateCuts`.

### Optional proof transformations

Checking a full certificate requires neither cut elimination nor eager
inversion. [Eager inversion](quantified-certificates.md#optional-eager-inversion)
has a recursive checker, `Tree.checkEager`. `Tree.invertThrough` processes
a specified number of choices per branch. `Tree.eagerWithin` returns only
fully eager proofs. The finite-depth theorem leaves open the existence
of a single eager proof for every derivable sequent. Termination of the
guarded sweep alone also remains a separate research question.

Existing propositional and first-order tree/reference cut eliminators have checked
acceptance, cut absence, totality and rejection equivalences. Nominal references
and earlier induction certificates cover their stated fragments. The new
quantified interface checks and eliminates cuts from intrinsically typed trees for
the entire core. A checked decoder from untyped external data, general
JSON text round trips, proof-size bounds and
practical limits remain open.
The specification parser stays deferred.

### Remaining goal for the original sweep strategy

Removing the search fallback would require a separate result. The following
theorem for the original guarded sweep remains open.

```text
forall p, p.check = true -> Acc Next p
```

`Next` is the guarded step of the actual certificate runner. The checked
reflection and evaluator bridges turn this theorem into a total executable
cut eliminator that preserves the exact history, context and conclusion, and
returns an accepted cut-free certificate. `Tree.cutFreeExists` proves existence
of an output, not termination of this runner. The count argument for
innermost cuts cannot be reused directly. The contraction regression checks
that one sweep can increase the cut count from one to two.

The checked foundation is:

| Obligation | Checked result and scope |
| --- | --- |
| Executable transformations | All 37 certificate constructors have transport; all four principal quantifier substitutions, producer/consumer commuting conversions, generic blocks, pure facts and equality rewriting preserve acceptance and exact indices. |
| Operational evaluation | Cuts evaluate producer, then consumer. Cut-free trees are literal sweep fixed points. Bounded runs compose and successful output is stable with extra fuel. Finite success is equivalent to strategy accessibility. |
| Candidate reflection | Proof-specific saturation, arbitrary intersections, identity membership, reduction and accepted backwards-expansion closure are checked at a fixed history. Execution without fuel is justified for candidate members. |
| Non-cut constructors | All 26 unary and four binary constructors preserve termination of their premises. These results alone target the maximal terminating candidate. |
| Interpreted connectives | Candidates for `one`, `**`, `-o`, `&`, `+` and `!` have checked introduction and principal elimination-test rules over arbitrary saturated inputs, including active premises and reusable-context weakening/contraction. This is not full sequent adequacy. |
| Closed ordinary connectives | `ClosedConnectiveCandidates` proves the exact closed candidate identities for `one`, `**`, `-o`, `&`, `+` and `!`, then transports every introduction and principal elimination test to the closed formula interpretation. `FunctionBody`, `TensorTest`, `CheckedTerminating` and `TwoUseTest` remain explicit semantic hypotheses. This is constructor-wrapper adequacy, not contextual sequent adequacy. |
| Closed nullary operators | `NullaryCandidates` interprets `top` as the maximal terminating candidate and proves `topR` membership at every assumption context. It interprets `zero` as the intersection of all saturated candidates and proves that `zeroL` belongs to every saturated candidate. `ZeroConsume` proves zero-consumer inactivity and conditional termination of a `zeroL` cut from termination of its accepted consumer. `ClosedNullaryCandidates` identifies both closed candidates and transports their membership wrappers. These are local constructor accounts, not full sequent adequacy or global sweep termination. |
| Closed quantifiers and predicates | `ClosedQuantifierCandidates` proves the exact closed `.all`, `.ex` and `.exPred` identities. `closedTermInstance` is the exact closed term-substitution law. The module checks the term introductions and test wrappers, `closedPredicateBody` for universal predicate bodies, every syntactic-witness `closed_exPredIntro`, and a `closed_exPredTest` wrapper for an explicit family at every admissible parameter. Replacement-generated parameters recover the exact closed formula candidate and their matching tests. `closed_exPredTest_maximal` reduces arbitrary parameter candidates to maximal tests by witness formula. `closed_exPredTest_of_terminatingCut` leaves terminating-producer cut termination as the exact open premise. Instantiating a terminating predicate consumer preserves termination. Existential term tests retain their per-witness family. Full assumption-context adequacy remains open. |
| Shared-name generic blocks | `blockIntro` and `blockLeftTest` check the generic block introduction/elimination pair at arbitrary saturated inputs, including shared fresh history and exact exchange/split routing. `ClosedGenericCandidates` proves the exact closed candidate identity and transports the introduction member and every one-step opened elimination test to the actual closed formula interpretation. This is closed introduction/test membership, not full sequent adequacy. |
| Formula interpretation | `Interpretation` constructs a history-indexed candidate for every formula over arbitrary admissible predicate parameters and checks assignment agreement, captured substitution and renaming. `InterpretationReplacement` constructs generated replacement parameters and checks their substitution, renaming and transport laws. `interpretation_replace` proves naturality beneath every constructor. Equality and freshness use the checked semantic pure-fact candidate. Other fixed leaves remain opaque cut-free seeds. |
| Principal quantified cuts | All four sweep equations and termination equivalences identify the exact residual after reducing both premises to cut-free trees. Universal cuts instantiate the cut-free producer body; existential cuts instantiate the cut-free consumer body. |
| Quantified elimination tests | `UniversalCandidates` checks both universal term and predicate tests through the transported eigenbody candidate. `ExistentialCandidates` checks both existential tests from explicit per-witness consumer-test families. The latter does not derive its family from the formula interpretation. |
| Fixed equality and freshness constructors | `FixedCandidates` proves that cut-free-candidate membership is equivalent to acceptance plus finite runner termination. `facts` evidence and `factR` are covered for equality and freshness leaves. |
| Closed fixed formula interpretation | `ClosedFixedCandidates` proves that the closed equality and freshness candidates are respective retypings of the semantic pure-fact candidate, then derives membership for `facts` evidence and `factR` resources in the actual closed formula interpretation. |
| Pure-fact semantic candidate | `PureFactCandidates` builds the saturated candidate from checked `facts` evidence and `factR` seeds supported by the unit candidate. It proves seed membership and proves `factL` is an elimination test of that semantic candidate. `PureFactContraction` proves `factContractTestOfTerminating` for both seed forms and any accepted terminating two-occurrence consumer. `ClosedValueCuts.cutTerminates` covers every closed evidence producer against any such single-occurrence consumer. `ClosedPureFactCandidates.closedCandidate_fact` identifies the closed equality and freshness candidates with it, `closed_factLeftTest` checks `factL`, and `closed_factContractTestOfTerminating` checks contraction against the actual closed formula interpretation. |
| Explicit contradiction adequacy | `AbsurdCandidates` proves that every accepting conflict certificate belongs to every saturated candidate with arbitrary retained linear resources and conclusion. Its checked consumer traversal covers every constructor, binder transport, context casts, pure contradictions, rewriting, generic blocks and structural cuts. |
| Quantified multiplicative-additive cut elimination | `LinearQuantifiedCuts.eliminateCutsWithin_cost` gives a computable fuel bound for every accepted certificate in this rule fragment, including arbitrary nested term and impredicative predicate cuts. |
| Quantified multiplicative-exponential cut elimination | `Cost.MELL.accessible` and `Cost.MELL.eliminateCuts` handle all four quantifiers, open promotions with boxed captures, arbitrary contraction and nested cuts. [Proof and precise scope](quantified-certificates.md#executable-cut-elimination-with-reusable-boxes). |
| Closed values and duplication | `ClosedValueCuts.cutTerminates` covers unit, closed fact evidence and arbitrary empty-context promotions of these values against every accepted terminating consumer. `oneTestOfTerminating` makes every such continuation at unit a test. |
| Neutral producers | `NeutralCuts.cutTerminates` covers chains of left rules and exchanges ending in identity, zero or contradiction. Left implication accepts any cut-free argument. These producers and closed pure evidence belong to every saturated candidate at their conclusion. |
| Unit and fact cuts | `UnitTermination.cutTerminates` and `FactTermination.cutTerminates` close cuts at `one`, equality and freshness for all accepted terminating operands. At those formulas `member_iff` identifies every saturated candidate with acceptance and termination. This does not close further substitutions into a supplier's captures. |
| Open fact evidence | `EvidenceCost.cutTerminates` handles every checked `facts` producer against an accepted terminating consumer. `GeneratorValid.facts` and `GeneratorValid.factIdentity` also cover later generator substitutions. `factRFuel` gives identical cut activity at every fuel after accepted substitutions. `Valid.factR` and `GeneratorValid.factR` preserve the respective body witnesses. |
| Rewrite descent | The weighted height covers commuting rules, introductions other than `lolliR`, and identity at units and facts under any stack of rewrites. The unit cuts exposed by `factR` preserve the bound through every sweep. |
| Global termination criterion | `acceptedAccessible_iff_residualCuts` reduces the full runner theorem to accepted cut-free pairs. Pairs covered by either quantified fragment are excluded. The remaining producer heads are `lolliR`, `promote` and `rewrite`. The rewrite stack must reach `lolliR` or an identity outside the unit and fact plans. |
| Open function calls | `Contextual.openApplication` allows substitutions before the call and after the result reaches its continuation. It requires a valid body, a permitted argument member and a continuation accepting contextually valid results. `GeneratorValid.lolliRFact` establishes abstraction with a fact domain and fact or unit result. |
| Principal application and dereliction | Both steps preserve and reflect membership at any saturated result candidate for arbitrary accepted operands, including operands with cuts. This discharges application when the body and continuation map members to members. |
| Reusable copies and shared assumptions | A contracted box sent to separate tensor branches terminates exactly when both branch cuts terminate. A shared conjunction supports arbitrary finite sequences of accepted exchanges and assumption cuts. The two-call program `f (f arg)` preserves result membership for a promoted lambda with reusable captures. |
| Dependent capture substitutions | `GeneratorValid.contract`, `contractFact`, `weaken`, `factL` and `promote` preserve contextual validity. A later cut can fill an earlier supplier's captures. Reusable suppliers reduce to identity, a promotion or pure-prefix evidence. |
| Identity and open assumptions | `identitySubstitution` handles a particular open input carrying a contextual witness. At the candidate of accepted terminating proofs, `acceptedAccessible_iff_unitIdentity` proves that uniform generator validity of `one |- one` at every history is equivalent to total runner termination. |
| Evidence and world maps | `Tree.Agrees` relates accepted trees of one sequent with the same routing data. Identity, composition and maps with the same substitution agree after retyping. |
| Reduction under transport | `Tree.transport_sweep` and `Tree.transport_reduce` prove agreement for one sweep and every fuel bound. Each guarded step has a matching step in either direction. Bounded success, termination and accessibility are preserved and reflected. |
| Candidate transport | `Saturated.push` is the least saturated target containing the transported members. Membership and tests transfer both ways on accepted images. The four instance laws compare instantiation before and after any bounded evaluation of an accepted eigenbody. |

The cost proof gives an additional route to step 4. It establishes
`Acc Next` for the quantified multiplicative-exponential fragment. The
finite-cost interpretation applies to all typed trees. The descent proof
uses a narrower grammar. `Cost.LocalDecrease` already composes through both branching rules
and handles the masked regression. `Cost.accessible_iff_noObstruction`
gives a global criterion with separately terminating operands, which may
contain cuts. `Cost.LocalRoute` handles both branching rules, exchange
and the principal application, contraction and dereliction cases.
Extend it through the remaining consumer routes and combine it with
structural descent for commuting steps. Account separately
for identity expansion under rewriting. Preserve the two `CostTests` counterexamples.
Shared-name block routing and mixed pure and boxed captures also require
proofs. See [the cost argument](quantified-certificates.md#executable-cut-elimination-with-reusable-boxes).

The closure plan retains its original numbering.

1. **Evidence-sensitive world transport is complete.** For all 37 rules,
   `Tree.shape_sweep` computes the routing data of the real sweep from the
   input routing data alone. `Tree.shape_transport` preserves those data under
   every legal world map. The proof keeps the precise context and conclusion
   in the typed certificate. Raw evidence trees can differ. See
   [the transport argument](reducibility-candidates.md#checked-certificate-transport).
2. **The history-indexed candidate interpretation and captured substitution
   are complete.** `Interpretation.interpretation` ranges over arbitrary
   admissible predicate families. `interpretation_same`,
   `interpretation_substitute` and `interpretation_rename` prove assignment,
   captured-term substitution and predicate-renaming laws.
   `Assignment.replacementParameter` generates the candidate parameter for an
   arbitrary replacement body. Its substitution, renaming and transport laws
   are checked. `interpretation_replace` proves the required candidate equality
   beneath every formula constructor and binder. `InstanceTransport` reduces
   the cut-free body obligation in `QuantifierInteraction` to the original
   instance. These results establish the formula-level law without assuming a
   candidate field or deriving membership from object cut-free existence.
3. **Prove full sequent and cut adequacy.** Under reducible substitutions for
   assumptions, cover every remaining accepted certificate constructor,
   including equality, pure facts and impredicative cuts. Explicit
   contradiction constructor adequacy is checked. Integrate the checked
   connective tests, the four quantified elimination-test forms, the closed
   ordinary connective introductions and tests, the closed shared-name generic
   introduction and opened test, the closed term quantifier introduction and
   test wrappers, the closed universal-predicate wrappers, the closed
   existential-predicate parameter family, the closed additive-top and
   additive-zero wrappers, fixed equality/freshness introduction, and the
   closed equality/freshness `factL` and contraction tests into this
   fundamental lemma. Derive
   the existential
   per-witness tests under
   captured substitution, prove the terminating-producer cut-closure obligation
   exposed by `closed_exPredTest_of_terminatingCut`, handle arbitrary
   open inputs under later substitutions into their own captures, and
   establish that every accepted input belongs to the interpretation.
4. **Prove totality of the guarded sweep alone.** Apply the existing accessibility
   and evaluator bridges to that membership theorem. There is also an exact
   operational criterion, `acceptedAccessible_iff_residualCuts`. Prove the
   residual interactions for the three producer heads listed above. For
   promotion, the two-use property now survives subsequent cuts into shared
   captures for generator-valid premises. Construct contextual witnesses
   for arbitrary accepted open suppliers and their captures, then use those
   witnesses at function application and promotion. Handle contravariant
   argument casts and compound identity expansion under rewriting.
   Track suppliers outside the current supported cut-free shapes. Bare
   termination of each supplier leaves an obligation equivalent to the
   global theorem, as witnessed by identity at `one`. The rule-by-rule
   boundary is recorded in [the certificate design](quantified-certificates.md#which-certificate-cuts-still-need-a-termination-proof).
   Check unconditional
   termination, accepted cut-free output and exact sequent preservation for
   the full accepted domain. Add principal theorem axiom/dependency audits
   and run `make check`. Mark this milestone complete only when these results
   are machine-checked without a missing transport or adequacy hypothesis.

These independence requirements concern the guarded sweep alone. The
separate `Witness.ready` bridge for fair search explicitly uses mathematical
cut admissibility and coverage.
Keep this operational proof independent of object cut elimination, certificate
coverage, old context-only candidates and resource models. A rejected raw
certificate has a checked infinite self-loop, so acceptance must remain an
explicit hypothesis. The repaired rewrite regressions and finite polymorphic
identity chains are useful checks, not a proof for all accepted inputs.

The transport audit checks the routing proofs, the simulation, and the
candidate and instance laws. The dependency walk excludes object derivations,
old candidates, cut theorems, coverage, and resource models. The axiom bound
allows only `propext`, `Classical.choice` and `Quot.sound`.

See [the candidate proof obligations](reducibility-candidates.md#interpreted-connectives-and-the-precise-quantifier-gap)
and [the certificate guarantees](quantified-certificates.md) for exact scope.
The parser, runtime work and separate conservativity investigation remain
outside this active milestone.

### Separate conservativity investigation

Investigate full conservativity of the deep impredicative translation over
the old positive calculus. Forward proof transport and resource-meaning
agreement are checked. They do not supply reverse derivation transport;
arbitrary impredicative intermediate formulas require a separate argument.

The [conservativity investigation](conservativity.md) records the exact
reverse theorem, the checked boundary example and the remaining proof
obligation. The old `Positive.Derives.muL` already accepts arbitrary
old-language invariant families. Deriving that rule in the quantified core
proves forward transport, not the converse. Existing `Kernel.coreConservative`
and `Positive.coreConservative` concern their non-inductive core embeddings.

Checked now: `Deep.ConservativityBoundary` constructs a cut-free proof of
a translated old sequent whose first predicate instantiation has both a
witness and a premise formula outside the literal translation image. The
same sequent has a direct old proof. Thus ordinary cut elimination does not
make every given proof stay in that image; the example does not refute
conservativity. A reverse theorem needs a proof transformation that controls
arbitrary impredicative invariants, or another independently justified
reflection argument. Neither this transformation nor a separating old
sequent has been established. Pointwise resource agreement and combined
algebraic completeness do not discharge this obligation.

The next checked step is `Positive.Phase.UnrestrictedFamily`: intersecting
all structural candidate families gives a fixed point for every old signed
family operator, and its membership reflects into old cut-free derivability.
General identity membership remains unproved; it is checked for constant
families only. This is not yet an interpretation of the quantified calculus,
deep semantic agreement, or full reverse proof transport. The fifteen new
dependency bounds exclude both cut theorems and the quantified calculus.

The combined completeness theorem uses generalized algebraic, Henkin-style
models. Representation by nominal sets or resource frames, completeness for
stronger full-function-space semantics, and leastness against arbitrary
non-denotable algebraic invariants are not established by that theorem. The
previous supported-resource soundness and leastness results retain their
original statements.

The older Template/Definition source grammar retains strictly positive local
self-recursion. Its captured outer family occurrences can be generally signed
positive, and every such existing positive System now compiles. The direct
quantified API already exposes predicate binders and general signed local
operators with an exact positivity checker. A future source syntax can expose
these constructs without adding primitive logical rules. The specification
parser remains deferred.

Each extension must retain precise model assumptions, soundness, cut
elimination, consistency checks, representative proofs, counterexamples and
axiom audits. Reassess completeness for each model-class change. A failed
proof should prompt review of the rules before adding features; an existing
semantic or proof-preservation theorem does not establish a stronger claim.
