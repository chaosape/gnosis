# Simultaneous induction in the quantified core

## Checked result

`PredicateWorld.Binding.Quantified.Induction.Family` extends the checked
single-predicate encoding to arbitrary finite heterogeneous families. Each
component has its own typed argument list. Duplicate argument lists remain
distinct slots. Bodies may capture ordinary and predicate parameters and
contain every current connective, term/predicate binder, generic binder, and
signed-positive recursive occurrence.

The checked results are:

- Simultaneous invariant elimination, including closure proofs under an
  explicit reusable specification context.
- Constructor introduction and unfolding for every component, with cut-free
  conclusions and no assumed monotonicity or fixed-point theorem.
- Variance in captured parameters, permitting nested family encodings to
  refer to outer recursive predicates.
- A supported semantic least fixed point in every legal mixed environment,
  quantified over arbitrary supported invariant families and all semantic
  argument values.
- Translation of every constructor of the old signed equation grammar,
  positivity of the translated equations, and equality of the old and new
  simultaneous least-fixed-point interpretations.
- Soundness and cut elimination for expanded uses of these derived rules,
  through the established quantified core. No new primitive inference rule
  or project axiom is added.

This increment has 12 modules, 27 regression proofs, and 130 individually
checked axiom bounds. Principal theorems use only `propext` and `Quot.sound`.
The four non-derivability examples additionally use `Classical.choice` through
the existing consistency and bag-countermodel proofs. The equation definitions
and positive examples do not require choice.

## Encoding and contexts

A family signature `R` is a finite list of argument lists. `Bodies S N R P G`
assigns each slot `i : Slot R K` a deep formula with predicate context `R ++ P`
and term context `K ++ G`. The recursive slots occupy the first segment;
`P` and `G` are captures. `instantiate values` replaces the recursive segment
and preserves all captured predicate slots.

Each invariant component has a closure obligation:

    forall args_i. F_i[values](args_i) -o values_i(args_i)

`bundle` combines the finite obligations with additive conjunction, ending
in `top`. The bundle is boxed once. A selected family application has the
schematic encoding:

    forall values_1 ... values_n. (!closureBundle) -o values_i(args)

`allPredicates` and `predicateHistory` use the same de Bruijn declaration
order. Literal substitution, renaming, instantiation and opening equations
are checked. There is no arity test that merges equal-arity slots.

All components' closure steps are required for simultaneous induction. Each
step has exactly one instance of its filled body plus the explicitly reusable
specification prefix. The chosen family application is consumed once. The
additive closure bundle shares specifications, not linear input resources.
A regression refutes the tempting rule that checks only the selected
component's step while ignoring its dependencies on other components.

## Candidate and cut argument

`familyMask` marks every recursive slot and no captured slot. The existing
signed candidate theorem handles arbitrary sets of marked slots, so the family
extension does not assume another induction-specific candidate principle.
`replaceOrder` uses represented proof candidates to obtain source monotonicity
under a transported reusable prefix. `Positive.maps` applies that result
simultaneously to all recursive coordinates. This source bridge uses the
already checked quantified core cut theorem.

Constructor introduction declares the whole fresh invariant family after the
current mixed history. Under its single boxed closure bundle, every encoded
component maps into its corresponding invariant. Signed monotonicity maps
the selected filled body, and the matching closure projection completes its
constructor proof. Only the closure prefix is contracted.

For unfolding, the invariant is the entire vector `F[least F]`. Mapping every
constructor conclusion through every positive body proves its simultaneous
closure; induction then yields the selected unfolding. Using only the selected
component would not establish this argument.

There are no additional primitive principal or commuting cut cases: expanded
proofs use the existing predicate/term quantifiers, conjunction, implication
and exponential rules. The quantified Girard-candidate theorem already covers
cuts through those formulas. This establishes proof existence in `Prop`.
A [separate algorithm](quantified-certificates.md#total-executable-cut-elimination)
computes cut-free certificates.

## Semantics and legacy agreement

`allPredicatesMeaning` ranges over all supported predicate families, not just
formula-generated invariants. `Prefixed` requires closure at every component
and every semantic argument. `leastBelowPrefixed` boxes a pre-fixed family's
closure at the resource unit and instantiates the quantified encoding with
that family. Abstraction extends the result to all semantic argument values,
including non-denotable ones. This minimality proof is independent of
candidates, derivation soundness and cut.

`Agreement` applies independent core soundness to derived constructor and
unfolding proofs. It establishes closure and the fixed-point equation, then
combines closure with independent minimality. This agreement uses core cut
through the derived source proofs; it is not claimed to be cut-independent.

`Legacy.pattern` translates all old signed equation constructors, including
non-strict implication occurrences and nominal binders. `Legacy.translate`
embeds closed old equations in an arbitrary captured context.
`Legacy.translateMeaning` preserves their meanings for arbitrary recursive
valuations independently of object proofs. `Legacy.leastAgreement` compares
the two least fixed points in both directions, and `Legacy.callMeaning`
preserves the resource meaning of every old family call. These last two
results may use the new derived closure proofs and old semantic leastness
laws, but no old positive or mutual cut theorem.

Old fixed formula leaves retain their original resource meanings. They remain
opaque to the quantified inference rules except for the existing units and
pure tests. Semantic agreement does not authorize a conversion rule between
an opaque leaf and its encoding. Full transport of old derivations requires
a deep formula translation, substitution/filling compatibility, and a proof
for every old rule. The subsequent [deep integration](deep-legacy-embedding.md)
now discharges those obligations with a separate translation.

The dependency audit separately checks the syntax/variance boundary, independent
semantic minimality and equation interpretation, and exclusion of legacy cut
proofs from the derived source rules and least-point comparison.

## Examples and remaining work

Regressions include unit-seeded mutual recursion, unfounded cycles, heterogeneous
argument lists with captured term/predicate parameters, impredicative predicate
binding, signed double-negative bodies, generic quantification and nested outer
capture. A two-component resource wrapper transfers the concrete bag
countermodels against arbitrary duplication and discarding. A full-mode cut
through a family constructor is eliminated by the core theorem.

The [deep integration](deep-legacy-embedding.md) now completes full legacy
derivation transport and connects the existing source-tree compiler with
checked proof and meaning preservation. Its strict accepted grammar is unchanged.
The separate [signed source elaborator](signed-source-elaboration.md) now accepts
all existing positive template trees. The [direct quantified checker](quantified-positivity-checking.md)
also accepts core definitions with predicate binders and non-strict local
recursion, with exact syntactic acceptance and checked derived rules.
Later work checks [combined algebraic completeness](combined-algebraic-completeness.md),
beta/eta checking, total executable cut elimination and
[termination of innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination).
Termination of the original sweep alone remains open. The specification
parser remains deferred.
