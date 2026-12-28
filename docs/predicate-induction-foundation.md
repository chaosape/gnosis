# Typed positive predicates and induction obligations

The [combined inductive kernel](combined-inductive-kernel.md) now implements
actual typed nominal fixed-point rules and proves their soundness, cut
elimination and conservativity. This document records the earlier foundation
and its own checked scope.

The `HigherOrder.Nominal.Inductive` modules connect positive predicate
syntax to the combined higher-order nominal calculus and its supported
resource semantics. This increment checks predicate substitution,
functorial proof transport, least interpretations, syntactic induction
obligations and finite principal cut reductions. It does not add a general
least-fixed-point binder to the sequent calculus.

## Predicate parameters

`Body S N K G` is a deeply embedded positive body with one predicate
parameter. K is its formal argument context; G is the current local term
context. A recursive call supplies a typed simultaneous substitution from
K to G. This permits multiple arguments, higher-order arguments, repeated
arguments and calls with different arguments. The body is syntax, not a
Lean function that returns an arbitrary formula.

`Body.fill P` replaces that parameter with the object formula P in scope K.
Under an ordinary or generic binder, recursive arguments remain in the
extended local context while P remains in its formal context. The checked
substitution and composition laws make this replacement capture-avoiding.
`Body.bind` composes predicate bodies; identity, associativity, ordinary
substitution, formula filling and interpretation commute with composition.

The formal parameter world contains ordinary variables only. `argumentMap`
and `instantiateWorld` map it legally into any target world. Formal arguments
can alias each other or denote an earlier nominal constant. They do not
implicitly assert freshness or distinctness.

Bodies contain fixed combined formulas, recursive calls, tensor, additives,
bang, ordinary quantifiers and `nabla`. Implication domains must be fixed
formulas; recursive occurrences may appear in their codomains. General
negative predicate substitution and impredicative predicate quantifiers
are not provided by this syntax.

## Cut-free proof transport

`Entails P Q` is a cut-free derivation of `P |- Q` in the formal parameter
world. `Body.mapProof` turns this into a cut-free derivation of
`F(P) |- F(Q)` in any target world.

Tensor introduces two input occurrences only when its input formula already
contains both components. Additive branches share the same context. Bang
uses dereliction followed by promotion from an already reusable assumption.
Ordinary binders extend the world with an ordinary eigenvariable. Generic
binders use the existing synchronized rule with a shared fresh declaration.
The fixed domain of implication supplies its ordinary contravariant input
without reversing the recursive predicate implication.

The transported theorem has no extra linear assumptions. Such assumptions
could otherwise be reused once per recursive call, or beneath promotion.
The theorem's single input occurrence is retained throughout. This is a
proof construction using existing rules, with no new validity inference.

## Supported relation semantics

A predicate on K denotes a supported map from the entire typed argument
environment to supported stable resource assertions. `Body.supported`
interprets a body jointly in its local environment and predicate parameter.
Its interpretation agrees with the independently defined pointwise
`Body.interp`. Substitution, predicate composition, stability and
monotonicity are checked.

`Nominal.Sets.RelationFixedPoint` extends the earlier scalar fixed-point
construction to these supported relations. The least pre-fixed relation
intersects all supported pre-fixed relations. Its finite support is proved
by closure of that candidate family under permutations fixing the operator;
no common support for all candidates is assumed.

Lean proves leastness, monotone fold/unfold, the fixed-point equation and
coherent renaming in both predicate arguments and resources. Taking the
least interpretation is itself a supported operation. `Body.operator`
therefore gives each positive declaration a supported least interpretation,
including recursive calls beneath ordinary and cofinite quantifiers.

## Checked induction obligations

`Body.invariantSound` takes an actual cut-free derivation of
`F(I) |- I`, where I is an object formula with formal arguments. It proves
that the least interpretation of F entails I at every argument environment
and resource. The closure condition is syntactic evidence, not an assumed
soundness or induction axiom.

Finite approximants are ordinary formulas:

```text
F[0] = zero
F[n+1] = F(F[n])
```

`approximationStep` proves their increasing chain. `approximationInduction`
constructs a cut-free proof of `F[n] |- I` from the induction step, by
recursion on n rather than on I's size. `approximationUse` combines this
with an arbitrary producer and consumer and returns a cut-free proof with
exactly their concatenated linear contexts. `approximationBelowLeast`
checks its semantic relation to the least interpretation.

Two examples distinguish least interpretations from arbitrary fixed points.
The least interpretation of `Q + X` is exactly Q, at the same resource.
Pure recursion `X` without a seed has the empty least interpretation.

## A proved boundary of finite unfolding

`Nominal.Sets.ApproximationBoundary` constructs a supported monotone
operator on predicates over natural-number points and one limit point.
Its resource model is the existing token model with a trivial name action.
The operator requires:

- The unit resource at point 0.
- The predecessor predicate at point n+1.
- Every finite point at the limit point, at the same resource.

At stage n, precisely the points k < n hold at the unit. The limit point
fails at every finite stage. All finite points and the limit point hold in
the least fixed point. `notFiniteApproximationComplete` proves that no
finite-stage exhaustion theorem holds for this supported operator.

This blocks a semantic exhaustion argument that would extend the existing
finite-spine induction proof to universal recursive bodies. It does not
refute cut elimination. A termination proof based on suitable
reducibility candidates or another well-founded invariant remains needed.
The existing combined cut theorem has not been extended to an unrestricted
induction rule, and the finite theorem above is not advertised as that result.

## Verification and outstanding integration

The root build imports the new modules. Regression examples cover typed
argument substitution, aliasing, positive bodies beneath ordinary/generic
binders, proof transport, supported interpretations, induction obligations,
finite cut reduction, leastness and the limit-stage counterexample. The
axiom audit prints and enforces bounds for all public definitions and
theorems introduced here.

Proof transport, invariant soundness, supported fixed points and the
counterexample use `propext` and `Quot.sound`. Entailment composition and
finite principal reductions inherit `Classical.choice` from the existing
combined cut theorem. There are no project axioms, admitted proofs or
unchecked proof shortcuts.

Still missing are object-level inductive formula binders and their full
cut theorem, mutual/recursive datatype integration in the combined syntax,
impredicative predicate binding, complete beta/eta automation and combined
algebraic completeness. The specification parser remains deferred.

Validation passed: `lake clean`, a clean `lake build` (590 jobs), and root
`make check`. This increment adds nine modules, 31 regression examples and
printed/enforced dependency bounds for 82 public declarations. Proof and
runtime regressions, CLI tests, ASCII validation and the full axiom audit
passed with warnings treated as errors.

## Subsequent propositional cut theorem

The separate [positive fixed-point calculus](fixed-point-cut-elimination.md)
now proves cut elimination with arbitrary induction invariants using
continuation candidates. It supplies a checked alternative to finite
unfolding. It does not extend the `HigherOrder.Nominal.Inductive` syntax or
its combined nominal judgment; transporting the candidate construction
across typed arguments and legal worlds remains open.

## Subsequent world-indexed construction

The [world-indexed phase modules](world-indexed-candidates.md) now prove
candidate preservation for this entire positive-body syntax, including
ordinary and generic quantifiers. Term substitution and predicate
composition commute with that interpretation. The least-candidate argument
has a checked conditional rule interface and a concrete empty-recursion
instance. General inductive rules in the combined judgment remain absent.


## Subsequent simultaneous-family result

[Simultaneous-family semantics](simultaneous-definitions.md) now provides
heterogeneous positive specifications, joint finite-support interpretation,
least solutions and checked mutual invariant obligations. Their semantic
soundness is independent of cut, while cut elimination for the obligations uses the
proved kernel cut theorem. This does not add a family-call constructor to the
object logic or discharge the remaining simultaneous/dependent-nesting cut
argument.
