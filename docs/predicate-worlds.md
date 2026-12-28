# Shared predicate and nominal declaration histories

`HigherOrder.Nominal.PredicateWorld` checks the semantic scope infrastructure
needed for future object predicate quantifiers. Ordinary variables, supported
predicate values and fresh names now have a single declaration order. This
extension does not add formula constructors or inference rules. The existing
positive calculus and its cut theorem remain unchanged.
The subsequent [predicate-binding layer](predicate-binding.md) now supplies
source binders, captured replacement and syntactic world substitutions with
checked semantic agreement. Its explicit signature-support condition addresses
a further closed-formula freshness obstruction. It still adds no quantified
derivability judgment or cut theorem.

## Declaration order

`History S N P G` records predicate argument signatures in `P`, ordinary term
types in `G`, and their shared order in the history itself. It distinguishes:

- An ordinary variable, with no freshness restriction on its value.
- A predicate variable, with any finitely supported predicate value of the
  declared argument signature.
- A fresh name, outside the model's signature parameters and fresh for the
  whole preceding environment, including latent predicate support.

Predicate values are supported maps from typed argument environments to
supported, discard-stable resource assertions. A declaration is shared across
the entire linear sequent. Splitting linear resources must not independently
reinterpret or rename its predicate values or nominal identities.

`Legal` checks a mixed environment against its history. `legalTerms` proves
that forgetting predicate declarations gives a legal old term history. The
converse is false: forgetting declarations also forgets their support
constraints. `cofiniteLegal` establishes cofinitely many legal choices for
each fresh extension. `legalPermuteIff` proves invariance under permutations
fixing the model's signature parameters; `legality` packages this property as
a supported predicate on environments. `historyInhabited` constructs legal
environments for every mixed history in the concrete bag model.

The lists of declarations are ordered scopes, not linear resource contexts.
This does not change exchange or multiplicity in the existing linear logic.

## Substitution

`Preserves M h k f` means that the concrete supported environment map `f`
sends every legal environment of `k` to a legal environment of `h`. Its
direction matches substitution from variables of `h` into context `k`.
The property is proved for identity, composition, dropping declarations,
ordinary lifting, predicate assignment and predicate lifting.

Fresh lifting needs an additional condition. A name fresh for an input is
fresh for its image when it is also outside a support of the map. Accordingly:

- `freshLiftPreserves` requires the map to be supported by the model's
  signature parameters, which every legal fresh name already avoids.
- `cofiniteLift` works for any supported map, but chooses a common cofinite
  set avoiding its support and the whole target environment as well.
- `unrestrictedFreshLiftFails` refutes fresh lifting at an arbitrary already
  selected name when this condition is omitted.

These are properties of independently defined maps and legal environments.
`Preserves` is not an assumed substitution theorem for a new calculus, nor
does it certify arbitrary future syntactic substitutions automatically.

## Predicate-binding semantics

`allPredicate` and `existsPredicate` bind the newest predicate slot, ranging
over every supported predicate of its argument signature. They construct
supported resource assertions using the existing universal and existential
operations. Their meaning equations and substitution equations are checked.
Instantiation and witness introduction preserve the resource being tested.

`Entails` compares assertion maps at every legal shared environment and the
same resource. It admits precomposition by a proven preserving map.
`entailsAllIff` and `existsEntailsIff` establish the right and left adjunctions
to forgetting a newly introduced predicate. Thus the semantics provides the
expected eigenpredicate behavior without assuming syntactic derivability,
cut admissibility or resource soundness of a future object calculus.

## Checked separation examples

The bag model interprets `owns a` as precisely the singleton resource for
name `a`. Ownership is equivariant and injective in the name.
`ownershipNotFresh` proves that `a` is not fresh for `owns a`.
The corresponding nullary predicate gives three concrete separations:

1. Declaring predicate `p` before fresh name `a` forbids interpreting `p` as
   `owns a`. Declaring `p` after `a` permits that interpretation. Both
   histories erase to the same term-only history.
2. A constant assignment of `owns a` preserves the empty history but fails
   when lifted past the already selected name `a`. It still has finite
   support, so finite support alone cannot justify unrestricted fresh lifting.
3. Every individual predicate has cofinitely many fresh names, but no name
   is fresh for every predicate. Choosing `owns a` refutes the latter claim
   at each candidate name `a`.

The third separation also holds for actual supported resource assertions.
`allThenGeneric` interprets `forall p. nabla a. fresh a p` and holds at every
discardable resource. `genericThenAll` reverses the two semantic binders and
fails at every resource in the bag model. `predicateGenericDoNotCommute`
proves they are unequal. Freshness tests require discardable resources;
truth alone does not dispose of an unrelated linear resource.
These expressions describe semantic constructions, not newly accepted source
syntax or derivability statements. The concrete model refutes unrestricted
interchange under these semantics; it does not refute predicate quantification
itself or restricted interchange laws with additional hypotheses.

## Proof obligations after this semantic milestone

This milestone settles the semantic meaning of the shared scope discipline
and proves that several tempting simplifications would be invalid. To add
object predicate quantification, the following work remains:

1. Extend deeply embedded formulas and worlds with predicate binders and
   explicit predicate substitution. Prove identity, composition and binding
   laws with term substitution and shared nominal scope.
2. Prove that syntactic replacement denotes a supported environment map and
   preserves legal histories under its actual scope conditions. A predicate
   mentioning a later fresh name cannot be substituted for an earlier
   predicate without changing or justifying the declaration history.
3. Extend candidates to predicate eigenvariables and impredicative binder
   interpretations. Prove representation, naturality, equality/freshness
   compatibility and substitution without appealing to cut or resource
   soundness.
4. Prove all principal predicate-binder cut cases and commuting cases through
   ordinary, nominal and inductive rules. Principal reduction must substitute
   the producer's predicate instance into the consumer while preserving its
   entire world and remaining linear context. Commuting a cut through `nabla`
   must respect the support restriction proved here; arbitrary binder exchange
   is unavailable.
5. Establish independent resource soundness and cut elimination for that
   explicit extended judgment, then extend consistency and countermodels.

The later binding milestone discharges the source syntax, opening, supported
replacement semantics and syntactic history-preservation portions of items 1
and 2. It records the remaining literal composition and unified inductive
syntax obligations separately. Items 3 through 5 remain unproved for predicate
quantification; see its current completion boundary before interpreting this
earlier checklist as the latest status.

Combined algebraic completeness, full beta/eta checking, extended executable
cut elimination and migration of the old automatic recursive source-tree pass
to the signed grammar remain separate roadmap items. None is inferred from
these semantic binder results.

## Verification

Five modules expose 76 audited declarations. The 27 added regression statements
cover legal and illegal histories, preserved and invalid lifting, semantic
binding, ownership witnesses and binder-order separation. The axiom audit
checks every public declaration and traverses its dependencies to exclude
object derivability, cut, soundness and the simultaneous candidate calculi.

Three declarations are axiom-free; 58 use at most `propext` and `Quot.sound`.
The 15 concrete bag-model declarations additionally inherit `Classical.choice`.
The existing `BagModel.finite` proof uses `Classical.propDecidable` for finite
support membership; this dependence is present in the model before the new
counterexamples. The generic history and binder results do not need choice.
No project axioms or unchecked proof holes are introduced.

Validation is through a clean `lake build` and root `make check`, including
ASCII validation, full regression and CLI tests, warnings as errors, axiom
bounds and dependency separation.
