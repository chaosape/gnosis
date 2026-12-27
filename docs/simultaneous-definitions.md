# Supported simultaneous definitions and certified invariants

Current follow-up: the [simultaneous inductive kernel](mutual-inductive-kernel.md)
now supplies actual family-call rules, family candidate representation and
cut elimination for strictly positive families with closed nesting. The older
modules described below retain their own statements and limitations. Dependent
nested capture and object predicate quantification remain unfinished.

This increment checks simultaneous least fixed points for finitely many
heterogeneous supported resource relations. It connects those fixed points
to explicitly typed positive specification bodies and to invariant obligations
expressed as kernel sequents.

It does not add family calls to `Kernel.Formula`, or new simultaneous
fold/induction constructors to `Kernel.Derives`. The semantic induction theorem
is checked; cut elimination for a calculus containing those new constructors
is not. The full logic remains incomplete.

## General construction

`Nominal.Sets.Space.finiteSum` combines finitely many nominal argument spaces
while retaining a fixed component tag. `Space.finiteProduct` combines their
supported relations. Packing a family as one relation on the tagged argument
space and unpacking it are supported inverse operations. The resource remains
the same in every coordinate, and the same permutation acts on every name
and resource. There is no formula-local renaming of allocations or other
nominal identities.

`ResourceAction.familyLeast` transports the existing least-relation
construction along this isomorphism. Checked results include:

- Leastness among all supported pre-fixed families.
- Fold, unfold and the fixed-point equation for monotone operators.
- Monotonicity when one operator is pointwise below another.
- Equivariance under conjugation of the operator.
- A supported operation taking a family operator to its least fixed point.

These results apply to arbitrary finite families, including the empty family,
and arbitrary component argument spaces. They impose no finite unfolding
bound. The leastness theorem quantifies over supported invariant families,
not just invariants definable in the object syntax.

## Bekic decomposition

For two relations, possibly with different argument types, let

```
x = F(x, y)
y = G(x, y)
```

with `F` and `G` jointly monotone. Define `inner(x)` as the least solution of
`y = G(x, y)`, then solve `x = F(x, inner(x))`. `bekicDecomposition` proves
that this nested solution, paired with its inner solution, equals the
simultaneous least fixed point constructed above.

The inner solution is a supported map of its outer parameter. Its monotonicity
is proved using least-fixed-point induction. A second induction establishes
leastness of the pair among simultaneous pre-fixed pairs. The result is an
equality of supported relations, not just agreement on selected examples.

This theorem resolves a semantic decomposition obligation. It does not imply
that the existing kernel's restricted syntax can express the nested solution,
or establish an object cut theorem.

## Typed specification families

`Kernel.Predicate.Family.System S N P` contains one formula template for each
predicate slot in `P`, in that slot's formal argument context. Different slots
may have different arities and argument types. A checked variance certificate
requires positive occurrences of every recursive family parameter. Arbitrary
fixed kernel formulas are still permitted in negative positions, and existing
term quantifiers, nabla, exponentials and inductive subformulas are available.

The family body's syntax and positivity certificate are in `Family.Syntax`.
Kernel invariant judgments are in `Family.Obligations`. Neither imports the
semantic interpretation.

A separate nominal valuation space gives the whole family one finite support.
`Template.jointMeaning` and `Definition.jointMeaning` interpret a template
jointly in its predicate valuation and ordinary arguments. Their agreement
lemmas identify them with the earlier interpretation at every fixed valuation.
Pointwise finite support alone would not establish that a recursive family
operator is a supported map; these joint maps supply that missing fact.

Nested template fixed points are included. Their operator depends on the
family valuation through a supported map, and the supported least-fixed-point
operation preserves this dependency. Consequently, the semantic construction
can handle an inner fixed point depending on an outer recursive component.
The ordinary kernel's closed-nesting restriction is unchanged.

`System.operatorMonotone` uses the independently checked semantic variance
theorem and the positivity certificate. `System.meaning` is its simultaneous
least fixed point. `System.equation`, `fold`, `unfold` and `induction` give the
resource interpretation's equations and induction principle. All comparisons
preserve the same resource; none grants contraction or weakening.

## Kernel-checkable mutual invariant obligations

Given invariant formulas `I_i`, `Obligations mode F I` requires, for every
component, a kernel proof of

```
parameterWorld K_i; body_i[I] |- I_i
```

All family parameters are replaced simultaneously by their invariant formulas.
There is exactly one unfolded body in each premise's linear context. Invariants
can themselves contain the kernel's quantifiers, nominal tests and fixed
points. `System.proofInduction` proves that these obligations imply
`meaning(F)_i <= meaning(I_i)` in every supported model.

The proof uses kernel soundness, legal formal-argument environments, template
substitution agreement and semantic simultaneous induction. Its transitive
dependencies are checked to contain no cut theorem.

`normalizeObligations` separately applies the established kernel cut-elimination
theorem to every obligation. `obligationsIffCutFree` states the resulting
equivalence. This normalizes proofs of the obligations; it does not normalize
a new derivation language with family calls. No such language is defined by
`Obligations`.

## Examples and negative checks

The checked examples include:

- `A = seed + B; B = A`, whose least family is exactly the seed in both
  coordinates. Its invariant obligations have explicit cut-free kernel proofs.
- The same cycle with seed `zero`, which denotes no resource in any supported
  model.
- `X = mu Y. (X + Y)`, whose outer least solution is empty. The inner definition
  depends on the outer recursive parameter; no finite exhaustion assumption
  is used in the proof.
- A nullary predicate and a unary predicate recursing into one another through
  existential quantification and tensor. No inhabitance assumption is imposed
  on the argument type.
- A seeded cycle in the concrete bag model, whose meaning is exactly one token.
  It cannot hold at the empty resource, and two instances cannot be composed
  at that single-token resource.
- Rejection by the positivity check of a recursive parameter in an implication
  domain.

These are semantic facts and kernel proofs of invariant obligations. They are
not underivability claims for a new family-call calculus.

## Dependency audit

The increment contains 13 modules, 41 new regression examples and 120 explicit
public declarations with printed axioms and enforced dependency bounds.
Generic simultaneous fixed points and Bekic decomposition use at most
`propext` and `Quot.sound`. Joint formula interpretation and invariant
soundness also use `Classical.choice`, inherited from the existing supported
formula interpretation. Family syntax, invariant-obligation statements and
the explicitly constructed family examples require no axioms. Obligation
normalization uses `propext` and `Quot.sound`.

The audit traverses the dependency graph of the simultaneous fixed-point
results, joint interpretation, equations and invariant soundness, rejecting
any cut-admissibility or cut-elimination theorem. Normalization is deliberately
outside this independence check, since its purpose is to use the proved cut
theorem. There are no new project axioms or proof placeholders.

The final verification ran `lake clean`, a clean `lake build` (778 jobs),
and root `make check`, all successfully with warnings treated as errors.
The root check included ASCII validation, all Lean regressions, the certificate
CLI suite, existing executable normalization tests and the new dependency
traversal. A source scan found no proof placeholders, project axioms or
unchecked implementation overrides in the new modules.

## Remaining proof-language barrier

The kernel currently has one recursive predicate per fixed-point body, and a
nested definition is closed with respect to that predicate. It cannot express
arbitrary simultaneous family calls or the outer dependency used by Bekic
nesting. Replacing this restriction requires new deeply embedded syntax and
rule constructors, together with substitution and equality transport.

For cut elimination, each component needs a world-indexed candidate invariant.
The induction premise must be interpreted for the whole family, and the
principal fold/induction cut must preserve the selected component and every
linear occurrence. The existing resource least-fixed-point theorem cannot
stand in for this candidate argument. The subsequent
[predicate-candidate extension](predicate-candidates.md) now checks candidate
preservation, variance and substitution for templates, family-intersection
fold and invariant continuations. Representation and unfolding are proved
for concrete cyclic solutions; general representation and the actual family-call
identity/reflection argument remain open. No new object-rule cut theorem
is claimed.

Object predicate quantification, its ordered-world support discipline, and
combined algebraic completeness also remain open. Pointwise resource models
still validate additive distribution, so these mutual fixed points do not
remove the existing completeness obstruction. The parser and all other
components remain deferred.
