# Logic results by calculus

Use the [Logic manual](../logic/README.md) to check a file. This guide
collects the mathematical results behind the different calculi. Each
claim is relative to the named judgment, model class and input format.
The [proof record](logic-milestones.md) preserves the development order.

## Scope of soundness and completeness

Logic proves soundness, [semantic completeness](completeness.md),
cut elimination and consistency for propositional intuitionistic linear logic
with multiplicatives, additives and the exponential `!`. Lean proves that a
sequent holds in every algebraic model exactly when it has a cut-free proof.

The [combined typed nominal fixed-point kernel](combined-inductive-kernel.md)
now includes actual inductive formulas and arbitrary invariant induction.
Independent resource soundness, cut elimination, consistency and conservativity
over the previous nominal calculus are checked. Its cut proof uses world-indexed,
equality-respecting continuation candidates and has no dependency on an earlier
cut theorem. The sequent `one & p |- !p` remains underivable. Completeness for
the current pointwise resource models is proved impossible. Generalized
algebraic completeness for that primitive kernel remains separate from the
[combined encoding result](combined-algebraic-completeness.md) below.

The [impredicative quantified core](quantified-core.md) separately checks
soundness and cut elimination for predicate binders, shared nominal blocks,
assumed equality/freshness and [general equality rewriting](quantified-equality.md).
Its [encoded signed induction](quantified-induction.md) captures those
predicate binders, with fold, unfold, invariant induction, nested parameter
variance and supported semantic leastness checked in the same core. The [simultaneous extension](quantified-families.md) also checks arbitrary
finite heterogeneous families and preservation of legacy equation meanings.
The [deep integration](deep-legacy-embedding.md) preserves every legacy
positive derivation as a cut-free quantified proof, preserves formula meanings,
and connects the existing recursive source compiler. The
[signed source elaborator](signed-source-elaboration.md) accepts every
existing positive template System, including nested captured double-negative
recursion, with checked source rules and resource agreement. An
[exact quantified positivity checker](quantified-positivity-checking.md)
also checks direct core definitions with predicate binders and non-strict local
self-recursion. [Combined algebraic completeness](combined-algebraic-completeness.md)
now equates validity in mixed-history linear doctrines with full and cut-free
derivability, including predicate binders, shared generic blocks, equality and
encoded induction. See the [completion boundary](roadmap.md#current-completion-boundary)
and [detailed proof record](logic-milestones.md).

## First-order, data and nominal fragments

The first-order calculus also has checked resource soundness and cut elimination
for typed universal and existential term quantification. It has
[semantic completeness for indexed linear algebras](first-order-completeness.md). See the
[first-order proof](../logic/Logic/FirstOrder/Cut.lean).

A separate [finite-list judgment](list-induction.md) supports linear
induction on ListOf, with checked cut elimination and resource soundness.
The [finitary list calculus](finitary-list-induction.md) establishes
these results with a single generic cons step for an unknown list.
[Positive declarations](positive-declarations.md) extend this method to
freely generated datatypes and predicates defined together on their children.

The [nominal prefix calculus](nominal-prefix.md) has typed ordered
histories, cofinite generic quantification, freshness and equality rewriting,
with checked soundness and cut elimination. Induction also covers
[mutually recursive datatype families](positive-declarations.md#mutually-recursive-datatypes),
including trees whose nodes contain forests.

## Resource models

For example, `A |- A & A`
offers a choice of two uses of A. Spending both at once would require `A |- A ** A`.
The token model refutes this for every atom. It also rules out discarding an atom
and deriving `zero` from the empty context. An explicitly reusable assumption
supports both `!A |- A ** A` and `!A |- one`. Promotion requires that every
assumption already be reusable.

The [resource semantics](../logic/Logic/Semantics/Resource.lean) distinguishes
discarding from copying. One disposable token can pay for p or be thrown
away. It cannot pay for two copies. Lean verifies that this
[countermodel](../logic/Logic/Semantics/Budget.lean) refutes both
`one & p |- !p` and `one & p |- p ** p`. The earlier exact models, including
the [exclusive slot model](../logic/Logic/Semantics/Slots.lean), remain
special cases. Every resource model gives an algebraic model. Resource models
alone validate additive distributivity, which the calculus cannot derive.
The [six-element algebra](../logic/Logic/Semantics/Diamond.lean) shows why
the completeness theorem needs a wider class.

## Generic quantification and primitive induction

[Generic quantification inside linear formulas](nominal-connectives.md)
now supports several designated nominal sorts and simultaneous opening of
arbitrary finite groups of generic assumptions. Soundness, cut elimination,
first-order conservativity and concrete countermodels are checked. The
[scoped nominal calculus](scoped-nominal-logic.md) combines these
binders with ordered histories and legal proof substitution. The stronger
[equational nominal calculus](equational-nominal-logic.md) proves
general formula-level equality transport and freshness-constraint elimination,
with soundness, cut elimination, conservativity and concrete countermodels.
The [supported higher-order model](nominal-higher-order-model.md) now
resolves the full function-space obstruction: arrow values have finite support,
with checked lambda substitution, beta/eta laws, quantified resource soundness,
ordered history substitution and coherent name-bag observations. The
[combined higher-order nominal calculus](higher-order-nominal-logic.md)
now has checked inference rules, general equality transport, independent
soundness, cut elimination, consistency and propositional conservativity.
[Supported least fixed points](supported-fixed-points.md) provide a
checked semantic foundation for positive definitions. The
[typed predicate foundation](predicate-induction-foundation.md) now
checks substitution, functorial proof transport, invariant obligations and
finite induction-cut reductions. A counterexample rules out finite
semantic exhaustion for universal recursion. Typed inductive formula binders
are integrated in the new kernel. [Typed predicate templates](predicate-templates.md)
now provide general formula-valued substitution, including negative positions
and parameterized inductive bodies, with cut-free sequent transport and
independent semantic variance. [Simultaneous definitions](simultaneous-definitions.md)
now have supported least-fixed-point semantics, Bekic decomposition and
kernel-checkable mutual invariant obligations. [Predicate candidates](predicate-candidates.md)
now give cut-independent template proof transport, simultaneous invariant
continuations and checked representations of concrete cyclic families.
The [simultaneous inductive kernel](mutual-inductive-kernel.md) adds
actual heterogeneous family calls and simultaneous induction, with independent
resource soundness, candidate representation, cut elimination and consistency.
Its family representation proof uses the actual rules and no earlier cut
theorem. The previous single-definition kernel embeds with proof mode preserved.
[Dependent nested blocks](dependent-nesting.md) compile into this
calculus with checked fold/unfold, induction, cut-free regrouping and independent
resource semantics for any finite hierarchy of strictly positive families.
The [template bridge](simultaneous-template-bridge.md) accepts these
new formulas in every existing template constructor, with checked variance,
substitution, cut-free proof transport and independent semantic agreement.
The [specification compiler](specification-lowering.md) translates
supported strictly positive families, supplied predicate parameters and a
captured local fixed point into actual kernel calls. Source induction rules
and independent least-fixed-point semantic agreement are checked. Unsupported
inputs are rejected explicitly. Positive variance alone is insufficient for
the direct translation.
The [contextual extraction extension](contextual-extraction.md) now
supports groups of captured local definitions inside equation contexts,
including beneath tensor and nominal binders. Source induction, resource
meaning and independence from local declaration order are checked.
The [automatic pass](automatic-extraction.md) discovers those local
definitions in supported template-family equations, with exact source
reconstruction and checked source rules and semantics. The
[recursive extraction extension](recursive-extraction.md) processes
captured local bodies to arbitrary finite depth, with typed dependency chains,
exact reconstruction, source induction and independent resource agreement.
It includes every input accepted by the earlier automatic pass.
The [positive fixed-point extension](positive-fixed-points.md) adds
non-strict positive recursive bodies, including `(X -o A) -o B`, with
independent soundness, cut elimination, consistency, source elaboration and
finite dependent block nesting. Existing strict derivations embed with
unchanged resource meaning. The quantified core, deep bridge and
[signed source elaborator](signed-source-elaboration.md) integrate
predicate quantifiers and every existing positive template System.
[Combined algebraic completeness](combined-algebraic-completeness.md)
applies to the subsequent quantified encoding. Reverse conservativity
to the primitive positive calculus is a separate question.

## Predicate binders and the combined core

The [predicate-world foundation](predicate-worlds.md) checks shared
term/predicate/name scopes, supported substitution and predicate-binding
semantics. Concrete ownership countermodels show why declaration order matters
and why predicate universal quantification cannot freely commute with `nabla`.
Object predicate rules and their cut proof are supplied by the quantified
calculus below.

The [predicate-binding syntax](predicate-binding.md) provides typed
binders, open formula-valued replacement and executable action by syntactic
world substitutions. Literal composition, eigenvariable lifting and term/predicate
instantiation equations are checked independently of resource semantics and cut.
Their resource meanings and scope preservation are also checked.
An additional signature-support condition is explicit and inhabited. Concrete
counterexamples refute omitting it from fresh lifting. The new
[quantified development core](quantified-core.md) has explicit inference
rules, derivation substitution, independent soundness and general cut
elimination. The candidate proof checks impredicative replacement, adequacy
and reflection. Its principal theorems use only `propext` and `Quot.sound`.
It also checks [shared generic blocks and history-generated facts](quantified-nominal-facts.md),
including soundness and cut elimination with those rules. Its
[assumed-fact extension](quantified-assumed-facts.md) checks finite fact
entailment, contradiction, persistent tests and a side-world interface with
conditional soundness, cut and transport. [Equality congruence](quantified-equality.md) through arbitrary predicate
parameters and every binder has independent soundness and candidate cut
elimination. [Encoded signed induction](quantified-induction.md) checks
constructor introduction, unfolding, induction and supported semantic leastness
with captured predicate parameters and nested definitions. These are derived
rules of the same quantified core. The [family extension](quantified-families.md) adds simultaneous rules and
semantic leastness, preserving legacy equation meanings. The [deep embedding](deep-legacy-embedding.md) transports every old
positive derivation and the existing compiler outputs into the core. The
[signed source elaboration](signed-source-elaboration.md) extends compilation
to all existing positive source trees, preserving their original resource
semantics and deriving cut-free source rules. [Combined algebraic completeness](combined-algebraic-completeness.md)
is checked for an independent mixed-history doctrine class. The full
typed quantified core also has executable cut elimination.

## Proof certificates and conversion

The [certificate library](certificates.md) supplies propositional and
typed first-order checkers for trees and reference tables. Soundness,
completeness, tree-to-reference export and application of saved theorems
are checked. See the [manual](../logic/README.md) for file formats.

[Propositional cut elimination](certificate-cut-elimination.md)
and [first-order cut elimination](first-order-cut-elimination.md)
produce independently checkable cut-free trees for the original claim.
Both support saved theorems and reference tables. The first-order API
also supports typed substitution across variable scopes. General cut
elimination on the separate nominal and inductive certificate formats
remains open.

General first-order round-trip proofs cover the typed-to-raw encoding used by
these documents. JSON text round trips still have regression coverage only.
The [inductive certificate checker](inductive-certificates.md) additionally
checks positive and mutually recursive datatype proofs, with soundness,
completeness and cut-free certificate existence. Its API currently takes
typed Lean values.

[Nominal prefix certificates](nominal-certificates.md) check freshness,
generic quantification and equality rewriting, with soundness, completeness
and cut-free certificate existence. Checked proof plans compose applications
and legal history substitutions while preserving the linear context.
[Reference tables](nominal-reference-certificates.md) export all this
evidence and support checked sharing and composition, with soundness,
completeness and cut-free certificate existence. These APIs take typed Lean
data. Nominal text formats remain open.

The [higher-order term foundation](higher-order-terms.md) adds typed
lambda terms, type constructors and explicitly instantiated polymorphic
constants. Lean checks substitution, beta/eta conversion soundness, beta
confluence and strong normalization. Total beta normalization and a complete
beta-equivalence checker are executable and proved correct. The
[higher-order linear fragment](higher-order-linear.md) embeds terms
modulo beta/eta conversion as atoms under all propositional connectives,
with resource soundness, cut elimination and checked theorem application.
The [quantified extension](higher-order-quantifiers.md) adds universal
and existential binders over all simple types, including arrows, under every
connective and bang. Resource soundness, cut elimination, consistency and
propositional conservativity are checked.
[Indexed algebraic completeness](higher-order-completeness.md) is now
checked too. The pointwise resource models form a proved incomplete subclass.
[Uniform observation templates](observation-substitution.md) support
resource-formula replacement under binders with checked proof transport and
semantics. Dependent nesting is checked for strictly positive finite
block hierarchies, and predicate templates accept the resulting formulas.
The later combined core checks impredicative predicate quantification and
signed recursive-family elaboration. Lean also proves strong normalization
and confluence for beta/eta term reduction and completeness of the
executable conversion checker.
[Full typed quantified certificates](quantified-certificates.md) now
have executable checks, soundness and coverage proofs for every core rule.
Executable transport, occurrence-sensitive commuting conversions and a bounded
cut reducer are checked too, including exponential weakening/contraction,
shared-name principal cuts and finite pure-evidence substitution. Success
returns an accepted cut-free certificate for the original sequent. Producer
rewriting and cut-free identity expansion are checked too.
[World transport](reducibility-candidates.md#checked-certificate-transport)
preserves and reflects bounded success, termination and candidate membership
on accepted images.

## Optional proof transformations

**Proof checking does not require cut elimination or a particular rule
order.** `Tree.check` accepts valid full certificates containing cuts.
For a cut-free certificate of the same sequent, use [`Tree.eliminateCuts`](quantified-certificates.md#total-executable-cut-elimination)
with evidence of acceptance, or `Tree.tryEliminateCuts` to check the
input first. The search fallback can be very slow. [Innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination)
terminates and gives the same result in every allowed order.

[Optional eager inversion](quantified-certificates.md#optional-eager-inversion)
checks whether a proof exhausts invertible rules before each choice.
Termination of the original sweeps alone and unbounded production of
eager proofs remain open. [External replay](indexed-replay.md#quantified-files)
checks quantified evidence using a finite signature prefix.
