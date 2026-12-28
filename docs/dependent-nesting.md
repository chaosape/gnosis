# Checked dependent nested inductive blocks

`HigherOrder.Nominal.Inductive.Mutual.Nested` compiles finite hierarchies of
strictly positive inductive blocks into actual formulas of the simultaneous
kernel. It checks both directions of the syntactic Bekic equivalence, nested
fold/unfold and induction, exact-context theorem application, and independent
agreement with supported resource least fixed points.

This adds dependent capture of enclosing recursive predicates for finite
block hierarchies. It adds no primitive inference rule. The full intended
logic is still unfinished: object predicate quantification, general template
variance beyond strict positivity, and combined algebraic completeness are
not established by this extension.

## Typed binding and encoding

A declaration `b : Family S N (P ++ Q)` groups its coordinates into outer
slots `P` and inner slots `Q`. Different slots can have the same formal
argument type without becoming the same predicate. Typed injections `left`
and `right`, and dependent elimination `Slots.cases`, cover every coordinate.
The slot signature describes predicate identities; its order is unrelated
to exchange of linear resource assumptions.

Writing the two groups of bodies as `F[X,Y]` and `G[X,Y]`, the intended nesting
is:

```text
inner X = least Y. G[X,Y]
outer   = least X. F[X,inner X]
```

`capture I` substitutes each outer predicate by its formula in `I`, retaining
all inner recursive slots. `Body.bind` substitutes the actual term arguments
at each occurrence, including under `all`, `ex` and `nabla`. `fillCapture`,
`substituteCapture` and independent semantic substitution laws check this
operation; it is not textual replacement or a fresh-name convention.

`innerFamily b I` is the captured inner declaration. `inner b I` consists of
its actual family-call formulas. `outer b` selects the outer coordinates of
the joint declaration, and `jointInner b` selects its inner coordinates.
The two syntactic Bekic directions establish:

```text
inner b (outer b)_j |- jointInner b_j
jointInner b_j |- inner b (outer b)_j
```

Both results are cut-free derivations in the existing shared nominal world
calculus. The first uses the joint inner coordinates as an inner invariant.
The second uses simultaneous induction with invariant `(outer, inner outer)`;
its outer obligations transport the first direction before folding, and its
inner obligations use the inner fold rule. Every obligation is discharged.

## Derived rules and cut

Nested fold and unfold are checked in both directions. Nested induction has
one premise for every outer component:

```text
for every i: parameterWorld K_i; F_i[I,inner I] |- I_i
----------------------------------------------------------------
outer_i[args], D |- C    whenever I_i[args'], D |- C
                         and args = args' in the shared world
```

The inner fixed point is recomputed at the proposed invariant `I`. It is not
replaced arbitrarily, nor evaluated at the final outer solution in the
induction premise. No ambient linear assumptions enter invariant obligations.
The consumer retains the entire residual context `D`.

`outerIntro`, `outerEliminate` and `outerApply` accept cut-containing premises
and return cut-free derivability. In particular, application with producer
context `G` and client residual context `D` returns exactly `G ++ D`, preserving
duplicate occurrences. Equality of argument instances uses the existing
shared-world evidence and never changes the family declaration.

These are derived theorems, not new constructors requiring a second primitive
cut-elimination proof. Their composition deliberately uses the already proved
`Mutual.cutAdmissible`. The principal introduction/elimination cut compiles to
cuts on existing family-call formulas. Commuting conversions, ordinary and
nominal substitution, equality evidence and context exchange are handled by
the established kernel theorem. No new reduction or candidate closure law is
assumed. As in the kernel, cut elimination here is proof existence in `Prop`,
not an executable certificate transformation.

## Any finite number of blocks

`Hierarchy` describes a finite sequence of simultaneous blocks. `solve`
compiles it recursively, capturing enclosing solutions in each inner family.
Theorems `solveToJoint` and `jointToSolve` give pointwise cut-free equivalence
with the joint family, for any number of blocks and arbitrary heterogeneous
arities. `regroup` consequently allows regrouping one declaration into another
hierarchy without changing its resource behavior. Empty blocks are covered.

`hierarchyFold`, `hierarchyUnfold` and `hierarchyInduction` expose the rules
using the entire inner hierarchy. `hierarchyApply` can connect producers and
consumers using different groupings, retaining the exact linear contexts.

The input is a finite family of strictly positive equations with a block
partition. This is not yet a recursive-family compiler from the older unrestricted
predicate-template language or a surface language for arbitrarily placed
recursive binders. The subsequent [template bridge](simultaneous-template-bridge.md)
does accept these block solutions as parameters in every old template
constructor. Recursive occurrences in implication domains are still excluded.
It is not object-level quantification over predicate assignments.

## Independent semantics

`Resource.innerOperator`, `innerMap` and `outerOperator` define genuine nested
least fixed points on finite products of supported predicate relations.
`Resource.decomposition` proves that their pair equals the simultaneous least
fixed point for every supported monotone operator on these products.
Its induction property quantifies over all supported pre-fixed valuations,
including valuations not denoted by object formulas.

`captureEvaluation` proves the meaning of binding at arbitrary inner
valuations. `innerOperatorAgreement`, `innerMeaning`, `outerMeaning` and
`jointInnerMeaning` connect the actual syntax to the nested resource operators.
`solveMeaning` and `regroupMeaning` extend the result to all finite hierarchies.
These semantic proofs use neither syntactic soundness nor cut elimination.
No model-validity assertion is used to manufacture an object derivation.

## Examples and verification

Checked examples include three dependent levels `A = a + B`, `B = A + C`,
`C = B`, and the genuinely recursive inner definition in
`A = one + a ** B`, `B = A + a ** B`. The latter builds arbitrary finite
chains with their exact number of assumptions. Other tests exercise ordinary
and nominal binders, heterogeneous arities, empty groups, duplicate slot
arities, and cut-containing clients with repeated residual resources.

Name-bag countermodels transported through the checked equivalence reject
discarding or duplicating a nested token resource. A zero-seeded three-level
cycle has no closed proof. These are negative theorem statements, not merely
failed searches for proofs.

There are 10 new modules, 43 regression examples and 92 explicit declarations
with printed and enforced axiom bounds. Principal syntactic and semantic
results use at most `propext` and `Quot.sound`. Three negative examples also
use `Classical.choice` through existing concrete countermodels. No project
axiom, proof placeholder or unchecked shortcut is introduced.

Transitive graph audits verify that the new resource results do not use
object derivability, continuation candidates or cut theorems, and that the
new syntactic rules do not use resource soundness or resource least fixed
points. The existing cut-independent candidate audit remains in place.

Validation passed: root `make check`, `lake clean`, and a clean `lake build`
(906 jobs, including the subsequent template bridge), with warnings treated
as errors. The parser and other components remain deferred.
