# Typed simultaneous inductive kernel

`HigherOrder.Nominal.Inductive.Mutual` is a deeply embedded object calculus
with actual typed family-call formulas and simultaneous fold/induction rules.
Lean checks resource soundness, candidate representation, cut elimination,
consistency and conservativity over the previous non-inductive combined core.
The earlier single-definition kernel embeds with proof mode preserved.

This resolves the family-call representation and cut obligation for finite
strictly positive families with closed nesting. It does not complete the
full intended logic. The subsequent [dependent nesting extension](dependent-nesting.md)
encodes finite strictly positive block hierarchies with outer recursive
capture and checks their syntactic and semantic Bekic proofs. Object predicate
quantifiers remain open. The older predicate-template language has not been
automatically translated into this syntax; its more general variance must
not be inferred from these results.

## Syntax and inference rules

`Family S N P` gives one `Body` for each typed `Slot P K`, in that component's
formal term context `K`. The list `P` is finite and may contain distinct arities
and argument types, or repeated argument contexts. Slot identity distinguishes
components even when their types coincide.

`Formula.mu b i args` selects component `i` of family `b` at explicit typed
arguments. `definition b` is the assignment of all components at their formal
arguments. `Body.fill` simultaneously substitutes a whole formula assignment
at recursive occurrences. Term substitution changes the actual arguments of
a call, leaving the closed family declaration intact.

Bodies contain positive recursive calls, fixed formulas, tensor, additive
conjunction/disjunction, bang, all/ex and nabla. An implication's domain is a
fixed formula and its codomain is a positive body. Fixed formulas may contain
closed nested families. Invariants may contain any formula of this new
calculus, including other simultaneous definitions; they need not be smaller
than the family being eliminated.

Contexts are lists modulo an explicit multiplicity-preserving exchange rule.
The propositional, term-binding, shared-world generic, equality/freshness and
cut rules are rechecked against the new syntax. Fold uses the same context
as its premise:

```text
G |- body_i[definition b][args]
--------------------------------
G |- mu b i args
```

Simultaneous induction has a premise for every component and one consumer:

```text
for every j: parameterWorld K_j; body_j[I] |- I_j
args and args' are equal in the shared world
I_i[args'], G |- C
-------------------------------------------------
mu b i args, G |- C
```

The formal premises contain exactly one body assumption and no ambient linear
resources. The consumer uses the selected invariant once and retains all of
`G`. Every component's premise is mandatory, including components other than
the selected one. No model-validity premise is an inference constructor.

`substituteWith` transports arbitrary derivations through legal shared-world
substitutions. Structural formula equality conversion preserves proof mode,
including equality between argument instances of the same component of the
same family. `fold`, `unfold` and `induction` are explicit cut-free derivations.

## The simultaneous candidate proof

Candidates are indexed by a shared world, a typed argument substitution and
an entire linear context. They are natural under legal world substitution,
closed under continuation tests, contain the identity resource, reflect into
cut-free derivations, and respect argument equality.

The least family intersects represented pre-fixed candidate families.
`Phase.muCandidate` proves that the actual family-call formulas represent this
intersection; it does not assume that representation. Its two directions are:

- Identity: for an eligible invariant family, candidate identity and reflection
  produce every step `body_j[I] |- I_j`. Positive body transport constructs the
  induction premises for the family `body_j[I]`. The actual simultaneous
  induction constructor then discharges the selected call in a continuation.
- Reflection: take the equality-respecting proof candidates for all family
  calls. Body candidate preservation and the actual fold constructors make
  the image of that proof family pre-fixed. Testing the intersection at this
  represented image yields a cut-free proof of the selected call.

`Phase.familyCandidate`, `familyUnfold` and `familyFixed` instantiate this
argument for every family in the syntax, without an additional eligibility or
representation hypothesis. The eligible candidates here belong to the new
calculus. This does not assert representability of every earlier template
intersection by a formula in the older, smaller language.

`candidateSoundness` interprets every derivation constructor. For induction,
it interprets all formal premises as a pre-fixed family, applies simultaneous
candidate induction at the selected coordinate, transports equal arguments,
and passes the remaining context to the consumer. Fold uses the candidate
fold inclusion. The cut constructor is interpreted by continuation composition.
Identity membership and reflection then yield `cutElimination`.

The principal fold/induction case consequently substitutes the entire invariant
family, not just one coordinate. Commuting cases are covered by legal-world
naturality, context composition and the existing ordinary/generic continuation
operations, rechecked for this syntax. Repeated linear assumptions remain
repeated throughout. The proof neither assumes finite semantic unfolding nor
uses a previous cut theorem.

Cut elimination here is existence of a cut-free derivation in `Prop`. It is
not an executable cut elimination algorithm or a certificate checker.

## Independent resource semantics

Formula and body interpretations are supported maps in nominal sets over a
resource model based on a partial commutative monoid. A finite heterogeneous
product gives the whole recursive family a common finite support. Recursive
calls project the selected component; body interpretation is joint in the
family valuation and ordinary term arguments.

`familyOperator` is a supported monotone map on that family space.
`familyLeast` uses the independently checked supported-family fixed point.
`familyLeastFixed`, substitution agreement and simultaneous semantic induction
justify the actual fold and induction constructors. `soundness` is proved by
induction on the object derivation, independently of candidates and cut.

Concrete name-bag models establish consistency and refute unrestricted resource
discarding and duplication. Full conservativity over the earlier
non-inductive combined core preserves rejection of `one & p |- !p`, even when
an attempted proof uses family calls internally. Additive distribution still
makes this pointwise resource model class incomplete; generalized algebraic
completeness remains open.

## Compatibility and examples

`Single.embed` maps every formula of `Inductive.Kernel` into the new calculus,
representing each old definition as a singleton family. Substitution and
body filling commute with this embedding. `Single.embedDerivation` preserves
both full and cut-free derivations, including induction with arbitrary old
invariants. No earlier cut theorem is used in this translation. Full
conservativity over the previous single-definition inductive kernel is not
claimed; the checked conservativity theorem concerns the non-inductive core.

Representative object derivations include:

- `A = seed + B; B = A`, with construction and induction through either slot.
- The zero-seeded cycle, which has no closed proof in any base world.
- `A = one + a ** B; B = a ** A`, producing arbitrary finite even and odd
  chains while retaining the exact number of resource assumptions.
- A nullary component and a unary component connected by existential
  quantification and tensor, without an inhabitance assumption for the type.
- Invariants containing other simultaneous families, and cycles under nabla
  and existential term quantification.
- Eliminating a cut between construction and induction preserves both
  occurrences of a repeated residual resource.

A negative rule test uses `A = B; B = one`. Both calls have closed proofs.
The first component alone admits the zero-invariant step, but the second does
not. Accepting only the first step would therefore yield a closed proof of
`zero`. `reachUnitMissingStep` and `reachUnitNotZero` refute that shortcut.

## Verification and trust

This increment contains 37 modules, 50 regression examples and 498 explicit
public declarations with printed axioms and enforced dependency bounds. Many
of the structural and connective proofs are ports of the checked single
kernel; they are recompiled against the new syntax and rules.

The principal soundness, family candidate, substitution, equality conversion,
embedding and cut-elimination theorems use at most `propext` and `Quot.sound`.
Eight consistency/countermodel/completeness-boundary declarations additionally
use `Classical.choice` through existing concrete models. No project axioms,
proof placeholders or unchecked implementation overrides are added.

One transitive dependency audit rejects every cut theorem in candidate
soundness, family representation and transport. Another rejects candidate
interpretation and all cut theorems in resource soundness. Imported module
names alone are not used as evidence of independence; the checks traverse
types and proof bodies.

Final verification uses `lake clean`, a clean `lake build` (874 jobs), and
root `make check`, with warnings enabled and treated as errors. The root check
covers ASCII, Lean regressions, certificate CLI tests and all dependency audits.
The specification parser and other toolkit components remain deferred.
