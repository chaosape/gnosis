# Roadmap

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
pointwise resource semantics is not claimed. The full intended logic still
has open work: complete beta/eta checking, full conservativity, executable
normalization and strong normalization. The raw quantified syntax still permits opaque
`fixed` leaves, but the new deep translation uses only atomic tests and units
there and expands all compound legacy formulas.
The sections below record the checked fragments and their successive extensions.

The [deep legacy integration](deep-legacy-embedding.md) now completes the
previously missing formula/proof bridge: all old positive derivations produce
cut-free quantified proofs, all old formula meanings are preserved, and the
existing recursive source compiler emits deeply expanded quantified formulas.
This is independent of legacy cut elimination. The subsequent source elaborator
and algebraic layer close the broader-source and combined-completeness gaps.
Full conservativity and executable normalization of the full calculus remain
separate obligations.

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
completeness and cut-free completeness are also checked. Strong normalization
and an executable normalizer remain separate results.

## Checked baseline

The current library covers single-conclusion propositional intuitionistic
linear logic with multiplicatives, additives and the exponential `!`.
`make check` builds the library, elaborates
regression proofs and checks the axiom report.

| Claim | Lean declaration in namespace `Lucifer` |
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

The [axiom audit](../lucifer/Tests/Axioms.lean) checks each dependency bound.
The two-count and six-element models and their pointwise counterexamples
use no axioms. Algebraic soundness, cut and inversion use only `propext`.
Algebraic completeness and resource soundness use `propext` and `Quot.sound`.
These bounds apply to the propositional results in the table. The audit also
records uses of `Classical.choice` in later fragments.

The [completeness theorem](completeness.md) covers the current propositional
calculus. The [certificate checkers](certificates.md) have checked
soundness. [Executable propositional normalization](certificate-normalization.md)
now transforms accepted trees and reference tables into accepted cut-free
trees. It preserves the entire end sequent and supports normalized theorem
application. Termination is checked for the Gentzen reduction program,
including promoted multicut; it is not inferred from certificate existence.
[First-order normalization](first-order-normalization.md) now also handles
quantified trees and references, with capture-avoiding proof substitution and
normalized application of theorems saved in another variable scope. Success,
cut absence, exact end sequents, resource validity and indexed algebra
validity are checked. Higher-order, nominal and inductive certificate
normalization remain open. A future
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
inference rules, text format or executable cut-normalization procedure.

The [higher-order term foundation](higher-order-terms.md) now has simple
arrow types, arity-checked type constructors, explicitly instantiated
polymorphic constants, and lambda terms. Lean checks capture-avoiding
substitution, beta/eta conversion soundness, beta confluence, strong
normalization and uniqueness of beta-normal forms. Both fuel-limited and
total executable beta normalizers have correctness proofs. Finite syntax
equality and confluence give a complete executable beta-equivalence checker.
Full automated beta/eta checking remains open.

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
templates. Impredicative predicate substitution remains open; the combined
inductive kernel now implements typed positive fixed-point integration.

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
normalized with the existing cut theorem. Cyclic, heterogeneous and dependent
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
blocks are now checked by the subsequent encoding below; actual predicate
quantification remains open.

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
Executable normalization and strong normalization are separate
future results; the current cut theorem establishes existence in `Prop`.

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

1. Investigate full conservativity of the deep impredicative translation over
   the old positive calculus. Forward proof transport and resource-meaning
   agreement are checked. They do not supply reverse derivation transport;
   arbitrary impredicative intermediate formulas require a separate argument.
2. Extend the complete executable beta-equivalence checker to a complete
   beta/eta decision procedure for higher-order terms. Conversion soundness,
   beta normalization, confluence and beta checking are already checked.
3. Complete executable certificates and normalization for the full
   predicate-quantified/nominal/inductive calculus. Existing propositional and
   first-order tree/reference normalizers have checked acceptance, cut absence,
   totality and rejection equivalences; first-order theorem application also
   preserves substituted linear contexts. Nominal references and earlier
   induction certificates cover their stated fragments. None of these is an
   executable normalizer for every quantified core derivation. General JSON
   text round trips, proof-size bounds and practical limits remain open.
4. Define a full proof-reduction relation and prove strong normalization if
   this stronger property is required. The existing cut theorem proves
   existence of cut-free derivations in `Prop`; it does not prove that every
   reduction sequence terminates.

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

## Beyond Lucifer

The remaining components are unimplemented. Their separate milestones are
checker soundness for Mephisto, operational semantics for Belial, verified
program rules and condition generation for Azazel, semantics preservation to
LLVM IR for Samael, and a specified runtime interface and implementation for
Beelzebub. See [architecture](architecture.md) for dependencies and trust boundaries.
