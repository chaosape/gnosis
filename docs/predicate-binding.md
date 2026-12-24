# Predicate binders and captured substitution

`HigherOrder.Nominal.PredicateWorld.Binding` now supplies deeply embedded
predicate-binder syntax, capture-avoiding formula replacement and syntactic
substitutions between shared declaration histories. Their supported resource
semantics and preservation properties are checked in Lean. This is a syntax
and substitution milestone. The subsequent [quantified development
core](quantified-core.md) introduces a judgment with independent soundness;
its candidate adequacy and general cut elimination remain unfinished.

## Syntax and capture

`Formula S N P G` separates typed predicate slots `P` from term variables `G`.
Predicate arguments are existing simply typed higher-order terms. Constructors
include tensor, implication, additives, bang, term universal/existential
binders, `nabla`, and explicit `allPred` and `exPred` binders. A fixed leaf
embeds any formula of the checked signed positive inductive calculus.

Predicate renaming lifts through predicate binders. Term substitution lifts
through term and nominal binders. Identity and composition are literal
syntactic equalities for both operations; their commutation is also checked.
The syntax and algorithms are executable and independent of resource models.
`Syntax`, `Arguments`, `Replacement` and `WorldAction` keep their definitions
separate from the interpretation and correctness modules. `ReplacementIdentity`
also keeps the identity proofs available without importing semantics.

A replacement for a predicate with argument signature `K` in term context `G`
is a formula in context `K ++ G`. The first variables are formal arguments;
the remainder are captured variables. Thus replacements may mention existing
names and ordinary variables without passing them as new predicate arguments.
Opening replaces formal arguments while retaining the capture context.

`Formula.replace` performs simultaneous predicate replacement. Beneath a term
binder it weakens only captured variables, protecting formal arguments.
Beneath a predicate binder it retains the new slot and shifts the replacements
for older slots. `instantiatePredicate` removes one predicate binder using an
arbitrary replacement formula. The replacement can itself contain predicate
quantifiers, terms and embedded inductive formulas.

`replaceIdentity` proves literal identity. `interpReplace` and
`interpInstantiatePredicate` prove exact semantic substitution for all old
supported models, with no signature-support hypothesis. `Replacement.compose`
has both checked semantic composition and literal syntactic composition.
`Formula.replaceComposition` proves sequential replacement equals one composed
replacement for every source constructor, including both predicate binders.
`Formula.actionComposition` includes simultaneous term substitution. The proofs
use syntax induction, not semantic equality or cut elimination.

## Supported interpretation

There are two interpretations: a recursive resource predicate `interp`, and
a nominally supported assertion map `meaning`. `Formula.agreement` proves
they coincide. Predicate binders range over all supported predicates of the
declared argument signature, not only definable formula meanings.

Semantic substitution commutes with higher-order term substitution and
predicate renaming. `abstract` turns a formula with formal arguments and
captured variables into a supported predicate-valued map. Its meaning and
opening equation are checked. `allPredEliminate` and `exPredIntroduce` justify
source instantiation at the same resource. They are semantic theorems, not
object inference rules or a proof of cut admissibility.

## The signature-support issue

The original `Scoped.SupportedModel` requires term constants to share a finite
support `M.parameters`, but requires predicate symbols only to have individual
finite supports. A closed atomic formula can therefore mention a name outside
the declared term-signature parameters through its interpretation.

`hiddenNameModel S N a` makes this precise. Its term parameters are `[0]`, but
every predicate symbol denotes ownership of `a`. It is an inhabitant of the
original model class. `closedSyntaxFreshnessFails` proves that a closed formula
can depend on `a` even when `a` is outside `[0]` and fresh for the empty term
environment. `hiddenMapFreshFails` refutes preservation for an actual syntactic
world substitution lifted through that fresh name. The failure is not confined
to arbitrary semantic maps.

The new optional condition `PredicateParameters M` requires each predicate
symbol interpretation to be supported by `M.parameters` as well. It mirrors
the existing term-signature condition. `bagPredicateParameters` proves that
the name-observing bag model satisfies it for all predicate arities and
higher-order argument types. `hiddenSignatureFails` shows the condition cannot
be derived from the old model laws.

Under this explicit condition, `formulaSupported` proves the support bound
for every formula of the existing positive calculus, and `patternSupported`
proves it for both polarities of recursive patterns. The proofs include
simultaneous least fixed points and nested fixed formulas. `Formula.supported`
extends the bound through the new predicate binders. The generic support
lemmas also cover application, abstraction, resource connectives, quantifiers
and the least-family operation.

No old model definition or old soundness/cut statement was narrowed. The
condition is a sufficient, inhabited interface for the new world-substitution
theorem. Adopting it as the model class for a future quantified calculus remains
a design decision. An alternative would have to track the additional logical
signature support explicitly in worlds; simply omitting it is refuted here.

## Syntactic world substitutions

`WorldMap` is an inductively defined syntax. Its constructors introduce term
assignments and formula closures, drop declarations, lift through term/name/
predicate declarations, and compose substitutions. None takes semantic
legality preservation or the desired substitution theorem as a constructor
premise.

`WorldMap.meaning` compiles these constructors to supported environment maps.
`WorldMap.supported` proves the declared support bound under
`PredicateParameters`; `WorldMap.preserves` then proves preservation of legal
mixed histories. The fresh-lifting case uses the proved bound, not individual
finite support alone.

`WorldMap.terms` and `WorldMap.predicates` extract executable term and predicate
replacements. `WorldMap.apply` acts on source formulas. Their agreement with
the independent environment-map interpretation is checked, culminating in
`applyMeaning` and `applyMap`. `applyEntails` transports semantic entailment
between legal histories without losing or duplicating the tested resource.
Identity and sequential/composed action are literal formula equalities.
`WorldMap.applyComposition` proves the latter independently of the earlier
semantic equality in `applyComposeMeaning`.

`Replacement.bind` composes replacements in one capture context. Its two
identity laws and associativity are checked. General composition also obeys
associativity when the intervening term substitutions are composed. World-map
constructors themselves are syntax trees: different associations are not
claimed to be equal trees. `WorldMap.SameSubstitution` compares their extracted
term and predicate substitutions. It has checked identity, associativity and
congruence laws, preserves all three binder lifts, and implies equal action
on every source formula.

Examples check that predicate replacements may capture earlier names, that
later fresh lifting is legal in the bag model, and that inner term/predicate
binders do not capture outer replacements. Quantification has concrete
positive and negative examples, and duplication of an arbitrary predicate's
owned singleton resource still fails.

## Binder instantiation and eigenvariable equations

`WorldMap.liftArguments` lifts a world substitution through the formal argument
context of a predicate closure. Its term projection is `underArguments`; its
predicate projection raises captured variables across those formal arguments.
These projection equations are checked for every finite argument context.

`applyInstantiatePredicate` proves that world substitution commutes literally
with predicate instantiation. On the right side, the body uses `liftPredicate`
and the replacement uses `liftArguments`. The distinction prevents capture of
both predicate slots and formal term arguments. `applyOpenArguments` checks
the corresponding equation for supplying the closure's arguments.

`applyInstantiateTerm` proves the ordinary term-binder equation. The weakening
and lifting equations cover ordinary variables, fresh names and eigenpredicates.
Instantiating a weakened formula returns the original formula exactly for both
term and predicate binders. Ordinary term instantiation is not an operation
that removes an arbitrary fresh-name declaration.

These are the syntactic equations required by future principal and commuting
cut cases. They are syntactic equalities. The subsequent quantified core now
uses them in its derivation-substitution proof and principal instantiation
steps. Its general cut theorem is still open.

## Completion boundary and next proof obligations

The source binders and their substitution semantics are now implemented.
The [selected proof method](reducibility-candidates.md) is Girard's
reducibility-candidate argument. Prioritize the quantified judgment and its
soundness/cut proof; do not treat the order below as permission to defer that
proof behind another independent syntax extension. The remaining work includes:

1. Integration with a unified inductive syntax. Currently fixed leaves contain
   checked inductive formulas, but those fixed-point bodies are closed over
   the new predicate slots. This layer does not yet express an inductive
   equation depending on a newly bound predicate.
2. Integration of the development quantified judgment with induction. Shared
   nominal discharge, history-generated facts, assumed finite fact theories and
   general predicate congruence are now integrated. Its core judgment,
   derivation substitution, independent soundness and cut elimination are checked. Select and justify
   the combined judgment's logical-signature support discipline using the
   checked counterexamples and sufficient law.
3. Preserve the checked impredicative candidate interpretation, representation,
   independent soundness and cut elimination while extending that judgment.
   The current theorem covers generic blocks, assumed facts and general
   predicate congruence. The inductive rules remain to be integrated.

The substitution and support theorems above are inputs to those extensions.
The quantified core now has its own candidate representation and cut proof. Combined algebraic
completeness and the checker/normalizer roadmap also remain unfinished.

## Verification

The original binding increment added 14 modules, 27 theorem regressions and
two executable capture tests. Its 155 named declarations have printed axioms and checked
bounds: 35 are axiom-free, five use only `Quot.sound`, one uses only `propext`,
100 use both, and 14 concrete-model declarations additionally inherit
`Classical.choice`. There are no project axioms or proof holes.

Dependency traversals exclude object derivability, cut, soundness and the
positive/mutual candidate calculi from the new results. A separate traversal
checks 39 syntax and substitution declarations for independence from nominal
semantic spaces and formula interpretations, including syntactic lemmas proved in files that also import semantic
infrastructure.

The literal-composition increment adds seven modules (including the extracted
identity module), 23 theorem regressions, four executable capture checks and
77 newly audited declarations. Of these, 28 are axiom-free, eight use only
`Quot.sound`, one uses only `propext`, and 40 use both. All have checked bounds;
none uses `Classical.choice` or a project axiom. The four relocated identity
lemmas retain their existing audits. A dependency traversal checks all 77 new
declarations for independence from resource semantics, derivability and cut.
The mixed-binder tests check distinct formal/captured variables, preserved inner
predicate slots, repeated arguments, and sequential/composed replacement.

Run the root `make check` for ASCII validation, library build, all regressions,
CLI tests and axiom/dependency audits. A clean `lake build` validates integration
with the pinned toolchain.
