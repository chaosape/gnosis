# Candidates over typed nominal worlds

The [combined inductive kernel](combined-inductive-kernel.md) now implements
actual typed nominal fixed-point rules and proves their soundness, cut
elimination and conservativity. This document records the earlier foundation
and its own checked scope.

`HigherOrder.Nominal.Inductive.Phase` checks the candidate construction
needed to investigate induction in the combined calculus. It interprets
all existing typed positive bodies, including ordinary and generic binders,
as operators on candidates indexed by legal worlds and typed arguments.
It does not add a new inductive formula constructor or inference rule.

## Shared worlds and uniform continuations

A predicate takes a world, a typed simultaneous argument substitution and
a linear context in that world. Formal arguments may alias each other and
may denote earlier nominal constants. The construction does not allocate
separate nominal scopes for individual resource formulas.

`Natural` means that membership survives a syntactically legal world
substitution, with both arguments and the resource context substituted.
The legality witness is the existing `Equational.Admissible` judgment.
It preserves the ordered history and the world's reusable equality and
freshness facts. The candidate construction assumes no semantic validity
of an arbitrary substitution.

`Tests X w args D C` is a continuation test that remains valid after every
legal substitution out of w. In each target world, every context satisfying
X at the substituted arguments must derive the substituted C cut-free,
using the substituted D exactly once. `close X` tests a context against
all such continuations in all accessible worlds.

Requiring the continuation itself to survive substitution is essential to
the construction: an existential-left proof extends the world with an
ordinary eigenvariable before applying the test. A test available only at
the original world does not supply that premise.

Lean checks entry for natural predicates, monotonicity, idempotence,
closure transport, permutation invariance and leastness of closure.
The predicate of cut-free proofs of a substituted formula is natural and
closed. These facts use only cut-free proof substitution and identity;
they do not use cut admissibility.

## Positive operators and binders

A candidate for I contains the singleton instance of I at every legal
world and argument substitution, and reflects every member to a cut-free
proof of that instance. It is also natural and closed.

The construction preserves candidates through tensor, additive conjunction
and disjunction, implication, bang, universal and existential quantification,
and nabla. Implication and universal quantification range over legal future
substitutions. An ordinary world extension supplies the eigenvariable;
there is no assumption that every simple type has a closed syntactic term.
Bang uses closure of reusable contexts.

Generic quantification uses a synchronized resource block. A generator
opens an entire selected list of generic assumptions under one fresh
world extension and weakens the residual context into that same world.
Its reflection proof uses the existing block-right rule. This preserves
nominal identities across the block rather than independently choosing a
name for each formula.

Recursive calls reindex the candidate by their typed argument substitution.
`fundamental` proves candidate preservation for every `Inductive.Body`.
`interpretMonotone` proves positivity at the interpreted level.
`interpretSubstitution` and `interpretBind` prove that term substitution
and predicate composition commute with interpretation, including beneath
ordinary and generic binders.

These are syntactic continuation predicates, not a replacement for the
separate finite-support resource semantics. No equality between the two
model constructions is claimed.

## Least candidates and the rule interface

The least interpretation intersects all uniformly witnessed pre-fixed
candidates. Lean checks that it is natural, closed and pre-fixed, and that
it is contained in every candidate satisfying the induction obligation.
This construction does not rely on finite unfolding exhaustion.

`InductionRules b M` explicitly requires cut-free fold and induction rules
for a proposed formula M. The induction step is proved in the formal
parameter world with exactly `[b.fill I]` as its linear context. Instances
of I may then be used in any target world at any typed argument substitution.

`leastCandidate` proves the fixed-point candidate argument from this rule
interface. As in the propositional proof, it uses the invariant `b.fill I`
and positive proof transport, without a bound on I's size. `leastUnfold`
then proves the reverse inclusion. Neither theorem assumes cut elimination,
semantic soundness or the candidate conclusion it proves.

This is a conditional metatheorem, not an implementation of a general
inductive binder. The interface's fields are explicit proof hypotheses,
not project axioms and not new constructors of `Equational.Derives`.
`emptyRules` gives a concrete inhabitant: recursion without a seed has
`zero` as its formula, with induction justified by zero-left. Its least
candidate reflects to a cut-free proof of zero.

## Remaining integration

The combined object syntax still needs an inductive constructor with
capture-avoiding substitution and an actual derivability judgment containing
its fold and induction rules. The new candidate argument must be applied
to that judgment, rather than to the current one. Soundness of all rules
in the resulting interpretation must then be proved before deriving cut
elimination by reflection.

Pointwise argument equality is a separate obligation from naturality under
legal substitutions. It is now checked by the
[equality-respecting candidate extension](equality-conversion.md), using
structural proof conversion rather than cut. `EqualityCandidate` records
the additional property explicitly; it is not inferred from `Natural`.
Its least interpretation is natural, closed and equality-respecting, with
a conditional candidate theorem using the same `InductionRules` interface.
Nested fixed points with dependencies on enclosing recursive parameters
and impredicative predicate binding remain open as well.

The existing propositional fixed-point theorem, combined calculus cut
theorem and supported least-relation semantics remain unchanged. The
specification parser is still deferred.

## Verification

The original candidate increment audits 97 public definitions
and theorems. The principal candidate theorem, substitution/composition
laws and conditional fixed-point theorem use only `propext` and
`Quot.sound`. None requires `Classical.choice`.

A separate transitive constant-dependency audit rejects any use of the
existing combined cut-admissibility or cut-elimination theorems in
`fundamental` and `leastCandidate`, including through helper declarations.
This checks that the proof method has not silently used the cut theorem
it is intended to support later.

Validation of the original increment passed: `lake clean`, clean `lake build` (638 jobs), and root
`make check`. The increment adds eight modules and 29 regression examples.
The proof/runtime regressions, certificate CLI tests, ASCII check, axiom
bounds and transitive dependency check all passed with warnings treated
as errors. No proof holes or project-specific axioms were added.

The equality extension adds structural proof conversion, 87 audited public
declarations and 38 regression examples. See [its verification report](equality-conversion.md#verification)
for the current clean-build and dependency results.
