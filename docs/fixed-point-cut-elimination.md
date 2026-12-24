# Positive fixed-point formulas and general induction cuts

The [combined inductive kernel](combined-inductive-kernel.md) now implements
actual typed nominal fixed-point rules and proves their soundness, cut
elimination and conservativity. This document records the earlier foundation
and its own checked scope.

`Lucifer.Inductive.General` adds a separate propositional calculus with
positive least-fixed-point formulas. Lean checks its soundness, cut
admissibility, cut elimination, semantic completeness and conservativity.
This is a theorem for arbitrary finite derivations and arbitrary object
formula invariants. It is not restricted to a bounded unfolding depth.

This does not complete Lucifer. The combined higher-order nominal judgment
still has no inductive formula rule. The new theorem establishes a working
normalization method to investigate for that integration.

## Syntax and rules

`Formula` is deeply embedded. It contains atoms, one, top, zero, tensor,
linear implication, additive conjunction and disjunction, bang, and
`mu b`. `Body` has one distinguished recursive parameter, fixed formulas,
tensor, additives, bang, and implication with a fixed domain. `b.fill I`
substitutes I for every recursive occurrence. No Lean function is used as
an arbitrary object formula constructor.

Recursive occurrences are strictly positive. Closed fixed-point formulas
can appear inside a body or invariant. An inner fixed-point definition
cannot refer to the recursive parameter of an enclosing definition. General
mutually dependent nested binders are not represented by this syntax.

The additional rules are:

```text
G |- b.fill (mu b)
----------------- muR
G |- mu b

b.fill I |- I       I, G |- C
---------------------------- muL
mu b, G |- C
```

The induction step has exactly one assumption. It does not capture an
extra linear resource and silently reuse that resource at every recursive
call. The continuation retains G exactly. I may contain fixed points,
implications and bang, and may be larger than `mu b`.

`Derives` has full and cut-free modes. Only full mode admits the primitive
cut rule. Contexts are lists with explicit permutation exchange; repeated
assumptions remain distinct. Contraction and weakening apply only to bang.
`Body.mapProof` transports a singleton entailment through a positive body
using cut-free rules alone.

## Cut-elimination argument

The proof uses closure under tests against cut-free continuations. For a
predicate X on contexts, `close X G` says:

```text
For every D and C,
  if every H satisfying X has a cut-free proof of H ++ D |- C,
  then G ++ D |- C has a cut-free proof.
```

This closure is defined before cut admissibility. Its algebra laws use
exchange and the explicit logical rules. They do not assume that cut-free
proofs compose. A candidate for A is a closed predicate X such that `[A]`
satisfies X and every context satisfying X derives A cut-free. Formula
interpretation proves these two properties simultaneously.

The fixed-point case intersects all pre-fixed candidates. Suppose a
candidate has witness I. Its pre-fixed condition gives a cut-free proof of
`b.fill I |- I`. Functoriality gives
`b.fill (b.fill I) |- b.fill I`. Applying muL with invariant `b.fill I`
establishes the identity-membership half of the argument. For reflection,
interpret the body at the predicate of cut-free producers of `mu b` and
use muR and monotonicity. Neither step assumes a bound on I's size or
exhaustion by finite approximants.

Bang is the closure of the reusable contexts satisfying its argument.
Promotion uses this restriction. The proofs of its copying and discarding
laws use contraction and weakening only for those reusable contexts.
This avoids the previously rejected identification of discardability with
reusability.

Soundness in the continuation model covers every rule, including primitive
cut. Reflection then yields `cutElimination`. This handles principal and
commuting cuts together through the semantic argument, rather than giving
a rule-by-rule reduction program. `cutAdmissible` follows by applying that
theorem to one explicit cut. These theorems live in Prop; no executable
certificate normalizer for fixed-point proofs is claimed.

The phase-candidate strategy is informed by Suzuki, Grellois and Sano,
[Phase Semantic Cut-elimination for Intuitionistic Linear Logic with Fixed Points](https://arxiv.org/html/2607.20187v1).
Our mechanization uses continuation tests and includes native bang. Its
syntax restricts nested dependencies and provides least fixed points only.
It does not claim to formalize their entire calculus or to inherit their
results without proof.

## Independent semantics and completeness

`Model` extends the existing bounded commutative residuated lattice with
bang by arbitrary infima and a designated family of invariant values.
`mu b` is the infimum of the designated pre-fixed points of its body.
Admissibility says every object formula has a designated interpretation.
Soundness is proved for every admissible model independently of the
continuation construction and cut theorem.

Every existing `ResourceModel` supplies a concrete model: stable resource
predicates form the carrier, arbitrary intersections give infima, and
every carrier element is designated. In this subclass, the interpretation
is the ordinary least fixed point over all stable predicates. The fixed
point equation is proved, not assumed as a model law.

The continuation model is another concrete instance. Its carrier is all
closed context predicates and its designated family is the candidates.
Its admissibility is proved by the simultaneous identity/reflection
argument. `completeness` and `validIffCutFree` range over all admissible
models, including this Henkin instance. They do not assert completeness
for only the subclass where every value is designated, or for pointwise
resource models. The canonical model refutes every underivable sequent.

`conservativity` proves that a fixed-point-free end sequent has a proof in
the old propositional calculus whenever it has a proof in the extension.
After cut elimination, neither new rule can conclude such a sequent.
`embedDerivation` checks the other direction without changing modes.

## Examples and remaining work

Checked examples include pure recursion without a seed, `mu X. A + X`,
resource lists, recursive occurrences beneath bang and implication,
nested fixed-point invariants, composition of induction proofs, and
comparison of positive bodies. Regressions reject copying, discarding,
unrestricted promotion, additive distribution and disposal of a nonempty
owned-resource list. In particular, `one & p |- !p` remains underivable.

Integration with the combined calculus needs candidates indexed by typed
argument environments and legal nominal worlds. They must be stable under
ordinary substitution, world extension, equality transport and synchronized
generic opening. The current unindexed candidate theorem does not prove
those closure properties. The existing supported least-relation semantics
and typed positive-body functoriality remain available for that work.

Also outstanding are mutually dependent nested fixed-point binders,
impredicative predicate binding, complete beta/eta automation, combined
algebraic completeness and fixed-point certificate normalization. The
specification parser remains deferred.

## Verification

The dependency audit prints and enforces bounds for all 172 public
functions and theorems added in these modules. Cut elimination, cut
admissibility, completeness and conservativity use only `propext` and
`Quot.sound`. Independent algebraic soundness uses only `propext`.
No declaration in the increment requires `Classical.choice`; recursive
proofs use structural recursion. There are no project axioms or proof holes.

Validation passed: `lake clean`, clean `lake build` (622 jobs), and root
`make check`. The regression suite includes 31 new fixed-point checks.
Proof regressions, existing runtime and CLI tests, ASCII validation and
all printed/enforced dependency bounds passed with warnings treated as
errors.

## Subsequent indexed construction

[World-indexed candidates](world-indexed-candidates.md) now supply typed
argument reindexing, legal-world naturality, ordinary and synchronized
generic binder constructions, and interpretation substitution/composition
laws. A conditional fixed-point candidate theorem handles an explicit
fold/induction rule interface without using the existing combined cut
theorem. The actual combined inductive syntax, rule soundness and resulting
cut theorem are still missing.
