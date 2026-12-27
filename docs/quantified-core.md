# Predicate-quantified development calculus

## Checked result and boundary

`PredicateWorld.Binding.Quantified` now has an explicit sequent judgment,
mode-preserving derivation substitution and independent resource soundness.
Its general cut-elimination theorem is now checked by a world-indexed
reducibility-candidate argument. `cutElimination` turns every full-mode
derivation into a cut-free derivation of exactly the same sequent;
`cutAdmissible` preserves both linear contexts and their multiplicities.
The existing positive inductive calculus and its cut theorem are unchanged.

The judgment includes multiplicatives, additives, the exponential, typed
higher-order term quantifiers, typed predicate quantifiers, shared generic
blocks and history-generated equality/freshness facts. Predicate
instantiation accepts arbitrary captured formulas, including formulas that
contain predicate quantifiers themselves. There is no predicativity or
formula-size restriction on witnesses.

The primitive judgment has no inductive inference rule. Fixed leaves are
opaque except for the units `one`, `top`, `zero` and equality/freshness tests. The
judgment now includes generic block discharge, history facts, finite assumed
fact entailment, contradiction and persistent tests. A derived side-world
interface checks conditional soundness, cut and transport. General predicate
congruence is now checked through every binder, using explicit equality
certificates and equality-respecting candidates. The subsequent
[encoded induction extension](quantified-induction.md) derives signed-positive
constructor, unfolding and induction rules with arbitrary captured predicates
and nested definitions. It adds no primitive rule. The later
[deep integration](deep-legacy-embedding.md) translates every old positive
formula and derivation into this core, with resource meanings preserved and
cut-free output. The [signed source elaborator](signed-source-elaboration.md)
accepts every existing positive template System; [exact positivity checking](quantified-positivity-checking.md)
also covers direct quantified families. These are derived encodings within
the judgment of `Derivation.lean`; the cut theorem covers all of them. See
[generic blocks and facts](quantified-nominal-facts.md) for the new rules,
proof invariants and remaining combined-proof obligations.

## Rules and contexts

`Derives mode h g c` uses one shared declaration history `h` and a linear
context `g`. Exchange is list permutation and preserves multiplicity.
Only the `full` mode permits the explicit cut constructor; `free` uses all
of the same logical rules without cut.

For a predicate argument signature `K`, the four predicate rules have these
forms. `shift` raises old predicate slots; `a[value]` instantiates the new slot.

```
h,predicate K; shift(g) |- a
-------------------------------- allPredR
h; g |- allPred K a

h; a[value],g |- c
-------------------------------- allPredL
h; allPred K a,g |- c

h; g |- a[value]
-------------------------------- exPredR
h; g |- exPred K a

h,predicate K; a,shift(g) |- shift(c)
-------------------------------- exPredL
h; exPred K a,g |- c
```

The witness is a formula in `K ++ G`: formal arguments precede captured term
variables. The eigenpredicate is introduced after the entire earlier history.
It does not alter the linear resource context. Term quantifiers have the
corresponding ordinary-variable eigenrules and typed term witnesses.

`Derives.substitute` proves transport by every syntactic `WorldMap`, preserving
proof mode. Binder cases use the literal instantiation and lifting equations
from `Binding.EigenSubstitution`. This is now a theorem about derivations,
not only an equality of substituted formulas.

## Soundness and principal cut steps

`soundness` proves validity for every rule, including cut, in the original
supported resource model class. Predicate quantifiers range over all supported
predicate values. Generic blocks choose one cofinite name fresh for the mixed
environment. Pure facts use the term projection of a legal mixed history.
No new predicate-signature support condition is imposed on this model class;
the side-world interface has independent conditional soundness under the
truth of its explicit fact assumptions.

The proof interprets contexts by resource composition, proves context exchange
and splitting, and checks each eigenrule and instantiation rule. It is
independent of candidates and of any cut-elimination theorem.

`universalInstance` specializes an actual universal eigenpredicate producer.
`existentialInstance` specializes an actual existential eigenpredicate
consumer. Both preserve cut-free mode. They supply the transformed premises
of the two principal predicate-cut reductions, with the same remaining linear
resources. These substitution lemmas alone do not eliminate the subsequent
cut on the instantiated body, whose formula can be larger. The new candidate
substitution and fundamental lemmas discharge this obligation without induction
on the size of that instance.

## Checked cut-proof coverage

The remaining constructors retain the context discipline of the checked
propositional and term-quantified calculi. Tensor-right and implication-left
split linear contexts; additive conjunction-right and disjunction-left share
one context between alternatives. Boxed assumptions and pure equality/freshness
tests admit weakening and contraction; promotion requires an entirely reusable
context of those forms. Ordinary linear resources remain excluded.

Principal multiplicative cuts decompose through their component formulas;
additive cuts select the corresponding branch; exponential cuts require the
promotion/structural cases, including contraction. Principal term-quantifier
cuts substitute a witness into the ordinary eigenvariable derivation.
Commuting cuts must preserve the context split, replicate a producer only
across additive alternatives where appropriate, and lift substitutions across
all eigenbinders. The new proof covers every constructor through `candidateFundamental`,
including cut. `CandidateJudgment` checks the propositional and exponential
cases; `CandidateBindingJudgment` checks all eight quantifier rules.
`CandidateGenericJudgment` checks both shared block rules and
`CandidateFactJudgment` checks fact introduction, elimination and contraction;
`CandidateFactContext` checks assumed fact entailment and contradiction. It does
not reuse an older calculus's cut theorem. The proof interprets derivations
compositionally instead of specifying a principal/commuting reduction algorithm.

## Candidate construction

`Action` stores extracted term and predicate substitutions with a syntactic
world-map witness. Composition has literal associativity and identities at
this level. Candidates therefore cannot distinguish different parenthesizations
of a substitution tree. The witness imposes no semantic or proof-theoretic
validity assumption.

`Candidates.Predicate` ranges over future mixed worlds, actions and linear
contexts. Continuation tests conclude in this new judgment's cut-free mode.
`close` has checked naturality, monotonicity and idempotent saturation.
Arbitrary intersections of saturated predicates are saturated, including the
empty intersection. Candidate reindexing along actions is also checked.

`Saturated` stores only the predicate and its transport/closure laws.
`Represents a x` separately expresses the identity and cut-free reflection
properties for a formula label. The canonical cut-free proof predicate is a
concrete saturated inhabitant and represents its label. Nonempty intersections
of candidates representing the same label retain that representation.
No theorem asserts that every arbitrary saturated predicate has a formula
label or is a formula interpretation.

Heterogeneous `Candidates.Valuation` assigns arbitrary saturated families to
predicate slots, with explicit formal arguments and shared captures. A
separate `RepresentsReplacement` relation connects such a valuation to syntax;
canonical proof valuations inhabit it. All these proofs depend on cut-free
derivation substitution, not on cut admissibility or resource soundness.

`CandidateInterpretation.interpretation` is structural recursion on the source
formula. It returns a natural saturated interpretation for every assignment.
A predicate parameter packages a formula label, an arbitrary saturated
candidate in its formal-argument world, and a separate representation proof.
Universal predicate interpretation ranges over all such parameters in every
future world; existential interpretation saturates the union of their body
candidates. Parameters need not be interpretations of their labels. Thus the
range includes arbitrary admissible represented candidates, not only candidates
already generated from formulas. No representation theorem for all saturated
predicates is assumed.

`interpretationRepresents` proves identity membership and cut-free reflection
for every interpreted formula under every represented assignment. The proofs
of `interpretationSubstitute`, `interpretationRename` and
`interpretationReplace` establish literal candidate equalities. Formal arguments
and captured variables remain distinct. `interpretationInstantiatePredicate`
specializes replacement to the candidate of the actual witness, even when that
witness contains more predicate binders than the formula being instantiated.

`candidateFundamental` interprets every derivation under represented
assignments admissible for its source history and arbitrary realizing linear
contexts. Admissibility constrains term/formula labels through a syntactic
history action, while predicate values remain arbitrary represented candidates
satisfying the formal-argument equality law. See [equality congruence](quantified-equality.md).
It is preserved under every binder and holds for the identity assignment. Its cut case composes
candidate inclusions. `Candidates.Realizes.reflects` applies it to the canonical
identity assignment and exact assumption context. These two results establish
`cutElimination`, `cutAdmissible` and `provableIffCutFree` without an assumed
normalization, representation or completeness theorem.

This is the continuation-saturation presentation of the reducibility-candidate
argument. It establishes proof-existence cut elimination in `Prop`. It does
not provide an executable proof-object normalizer or establish strong
normalization for a reduction relation, nor identify its closure laws with
Girard's direct CR1-CR3 conditions.

## Verification

The original cut increment added 22 modules, 13 theorem regressions and 255
audited named declarations, bounded by `propext` and `Quot.sound`. The generic
and history-fact extension adds 13 modules, 24 regressions and 90 audited named
declarations; five concrete countermodel proofs additionally use
`Classical.choice`. The assumed-fact increment adds six modules, 20 regressions
and 77 audited declarations, including three negative results using
`Classical.choice`. None uses project axioms or proof holes. The principal cut, candidate substitution, adequacy and
fundamental theorems use only `propext` and `Quot.sound`.

The interpretation locally disables the pinned Lean compiler's sparse pattern
case optimization. Its generated bitwise dispatch otherwise introduced
`Classical.choice` through library well-founded recursion. Ordinary constructor
elimination removes that incidental dependency without changing the definition
or weakening a theorem. Kernel checking and all warnings remain enabled.

Checked dependency traversals exclude resource semantics and every cut theorem
from candidate construction, substitution, the fundamental lemma and reflection.
The existing independent soundness traversal excludes candidates and all cut
theorems. The final cut theorem is obtained only after these obligations.

Regression cases apply the general theorem to an actual impredicative cut,
both principal predicate cuts with arbitrary typed captured witnesses, both
principal term cuts, exponential contraction, repeated linear occurrences and
world-action transport. Existing concrete countermodels still refute arbitrary
duplication and discarding and establish consistency.

Run root `make check` for the library build, regressions, CLI checks and
axiom/dependency audits. A clean `lake build` checks root integration.

The [assumed-fact extension](quantified-assumed-facts.md) explains finite fact
contexts, persistent tests and the side-world interface. The subsequent
[equality extension](quantified-equality.md) discharges candidate invariance
and checks general rewriting with soundness and cut elimination.
