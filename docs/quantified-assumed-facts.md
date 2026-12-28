# Assumed facts in the quantified calculus

## Checked result

The quantified judgment now supports finite assumed equality/freshness theories,
contradiction from those theories, contraction of pure tests and promotion with
pure tests in the reusable context. Independent resource soundness and general
cut elimination cover all of these rules together with impredicative predicate
quantifiers and shared-name generic blocks. The theorem still preserves the
exact linear sequent and does not use an older cut proof.

`AssumedFacts.World` gives a separate side-fact interface to this judgment.
Conditional resource soundness, cut elimination, shared-side-context cut,
fact discharge, assumption replacement and mode-preserving transport are
checked. Its implementation is an explicit pure-fact prefix, whose weakening,
contraction and promotion have proofs. It is not a new primitive calculus whose
metatheory is being assumed.

The full logic is still unfinished. This increment supplied congruence inside
typed terms and freshness tests. The subsequent [equality extension](quantified-equality.md)
also checks rewriting through arbitrary predicate parameters. Signed fixed-point
bodies still cannot capture the new predicate binders.

## Primitive rules

Write `tests(E)` for the list of formulas embedding the finite fact list `E`.
`Entails` is the existing syntactic equational theory: hypothesis, beta/eta
conversion, symmetry, transitivity, typed term congruence, history freshness
and freshness congruence. It is not semantic validity.

```
Entails h.terms E f
--------------------------- facts
h; tests(E) |- fact f

Inconsistent h.terms E
--------------------------- absurdFacts
h; tests(E),G |- c

h; fact f,fact f,G |- c
--------------------------- contractFact
h; fact f,G |- c
```

Inconsistency means that `Entails` proves some nominal term fresh for itself.
This includes equality/freshness conflicts after typed equational reasoning.
No rule treats an arbitrary unproved fact as true. The `facts` rule consumes
exactly a list of pure tests. Only the contradiction rule can conclude an
arbitrary formula, and it requires a syntactic inconsistency proof.

The existing `factR` and `factL` remain. `Reusable` now recognizes both boxed
formulas and pure tests. The same promotion constructor requires every input
formula to pass this syntactic check. A true equality accompanying an ordinary
resource does not make that resource reusable. In particular this change does
not validate unrestricted promotion from a discardable formula.

## Independent semantics

Each fact denotes the discard predicate restricted by its mathematical truth.
`factPersistent` proves that this resource predicate is stable, discardable
and duplicable. `interpContextPersistent` includes pure tests in its induction,
which justifies the extended promotion premise without changing the model laws.

`factContextMeaning` recovers every assumed fact's truth and discardability of
the combined pure context. `factsSound` invokes the independent equational
soundness theorem. `absurdFactsSound` uses the nominal domain's self-freshness
contradiction. `contractFactSound` uses the actual persistent split and partial
monoid reassociation. None of these proofs imports candidates or cut elimination.

## Candidate argument and cut cases

A raw fact candidate is a finite pure context `tests(E)` together with a proof
that `E` entails the interpreted fact. Its saturation is the fact candidate.
The earlier singleton and proved-empty generators are instances of this
definition. Raw candidate reflection is exactly the cut-free `facts` rule.

`factsSeed` records one common finite theory that supplies every fact in a
source context. `contextFactsSupply` checks its compositional interpretation.
Combining two raw contexts concatenates their theories; only facts, not linear
predicate resources, may be reused inside equational entailment.

`factsSeedEntails` replaces the source theory's hypotheses by the supplied
proofs. This is the principal fact-cut step at the equational level.
`factsSeedConflict` transports a contradiction through the same replacement
and reflects it with the cut-free contradiction rule. Candidate closure handles
the surrounding logical continuations.

`factCopy` contracts a duplicated finite test context in every continuation.
`factBang` places a raw fact context in the reusable generator of the bang
candidate. `contextReusable` now handles both boxed and test assumptions.
These prove the contraction and promotion cases of the fundamental lemma,
including cuts whose fact consumer copies or promotes its assumption.

World-action transport commutes with fact substitution and finite-context maps.
The existing candidate substitution theorem continues to handle arbitrary
captured predicate witnesses, including witnesses containing tests, predicates,
generic blocks or further predicate quantifiers. No formula-size induction on
impredicative instances, semantic validity assumption or object cut theorem
occurs in this candidate argument.

## Side-fact worlds

`AssumedFacts.World` pairs a mixed declaration history with a fact list.
Its judgment `Derives mode w G C` means the explicit core sequent
`w.history; tests(w.facts),G |- C`. Ordinary and fresh extensions weaken the
fact terms; predicate extension preserves their term context. A world map
carries a mixed-history substitution and proofs of all transported source
facts in the target fact theory. Identity, composition, predicate lifting and
extension by an assumption are checked.

The side-fact cut theorem shares the fact prefix across producer and consumer,
while concatenating their linear contexts exactly. Its proof uses core cut
admissibility, permutation and contraction of the duplicated pure prefix.
`replaceFacts` checks replacement of an entire finite theory. World transport
then combines syntactic derivation substitution with theory replacement and
returns the same proof mode, including cut-free mode. These are derived rules
and intentionally use the now-established core cut theorem.

Adding a fact to the side theory and discharging it as a formula assumption is
an exchange proof. The corresponding term, generic and predicate eigenrules
are checked. Conditional soundness assumes truth of the side facts, builds
their context at the resource unit, and independently applies core resource
soundness to the supplied linear input. That semantic proof does not use the
derived cut-based transport implementation.

## Verification and remaining boundary

The increment adds six modules, 20 regression statements and 77 audited named
declarations. Of those declarations, 29 are axiom-free, four use only `propext`,
41 use `propext` and `Quot.sound`, and three concrete negative results also use
`Classical.choice`. The principal core and side-world soundness and cut theorems
use only `propext` and `Quot.sound`. Dependency traversals check the separation
of candidate proofs, independent resource soundness and derived side-world rules.

Examples include equality symmetry/transitivity, typed term and freshness
congruence, equality/freshness contradiction with an arbitrary linear tail,
fact duplication and promotion, generic symmetry, impredicative predicate
witnesses, cut with a copying/promoting fact consumer, world transport between
different fact theories and side-fact discharge. Negative examples refute
ordinary resource copying and promotion even with a true equality present.
The empty side-fact world remains consistent.

The subsequent [equality extension](quantified-equality.md) discharges the
stronger predicate-congruence obligation. Parameters now carry a formal-argument
equality law with fixed captures. The law is preserved by transport, interpreted
witnesses, captured replacement and all binders. An explicit rewrite rule now
has independent soundness and candidate cut elimination. This does not restrict
predicate quantification to formula-generated candidates. The subsequent [encoded induction](quantified-induction.md),
[finite families](quantified-families.md) and [deep integration](deep-legacy-embedding.md)
now integrate signed induction. [Combined algebraic completeness](combined-algebraic-completeness.md)
also covers this pure-prefix interface. The [typed certificate API](quantified-certificates.md#total-executable-cut-elimination)
separately computes cut-free certificates for the quantified core.
