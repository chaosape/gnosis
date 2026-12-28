# Predicate candidates and simultaneous invariants

Current follow-up: the [simultaneous inductive kernel](mutual-inductive-kernel.md)
now supplies actual family-call rules, family candidate representation and
cut elimination for strictly positive families with closed nesting. The older
modules described below retain their own statements and limitations. Dependent
nested capture and object predicate quantification remain unfinished.

`Kernel.Predicate.Candidates` extends the combined kernel's continuation
candidates to formula templates, parameterized definitions and heterogeneous
simultaneous specifications. Template proof transport now uses these candidates
without invoking a cut theorem. The inference rules of the kernel are unchanged.

These modules do not themselves add family-call syntax or prove its cut
elimination. That subsequent work is checked in `Inductive.Mutual`, with
strictly positive bodies and closed nesting. The candidate intersection below,
which uses the smaller old formula language, is still not claimed represented
for every simultaneous template specification. Object predicate quantifiers
remain missing.

## Interpretation and substitution

A valuation assigns each typed predicate slot a world-indexed predicate on
argument substitutions and linear formula contexts. `Represents rho v` says
that each coordinate is an equality-respecting candidate for the corresponding
formula in `rho`. Its fields supply legal-world naturality, continuation
closure, identity membership, cut-free reflection and respect for argument
equality. All resources in a context share the same world.

`interpret` and `interpretDefinition` interpret every existing template
connective, including implication domains, term quantifiers, nabla and local
fixed points. `representation` and `definitionRepresentation` prove candidate
preservation. The local fixed-point case uses the actual kernel's fold and
induction constructors through `Phase.muCandidate`. No assumed inference
interface or theorem of cut elimination is involved.

Checked interpretation laws cover term substitution, formula instantiation
and arbitrary predicate replacement, including replacement inside local
fixed-point bodies. Candidate variance reverses implication domains and is
proved for arbitrary valuations, without a representability premise. For a
local fixed point it compares operators on the same eligible pre-fixed test
candidate. It does not need to assume that the target intersection is eligible.

`proofIncluded` interprets a kernel proof of `A |- B` as candidate inclusion at
every legal argument instance. The proof may contain cut: `candidateSoundness`
interprets the derivation directly. Candidate variance followed by identity
and reflection then proves `transport` and `definitionTransport`.

The standard `Template.mapProof` and `Definition.mapProof` now delegate to
these proofs. This replaces their former use of cut admissibility in the local
fixed-point case. Their statements and the public template API are unchanged.
Sequent transport and cut elimination for the obligations still have their separately
specified uses of the existing cut theorem.

## Family intersection and invariant continuations

`Families.least f` intersects all represented pre-fixed families of `f`.
The quantification domain is nonempty: the family represented by `top` is
pre-fixed for every operator. Each coordinate of the intersection is natural,
closed and equality-respecting. For monotone `f`, `Families.fold` proves

```text
f(least f) <= least f
```

`operatorMonotone` establishes the required monotonicity from a specification's
checked positivity certificate. `operatorRepresents` proves that interpreting
the bodies preserves represented input families.

Given kernel proofs `body_i[I] |- I_i`, `obligationsPreFixed` shows that the
formula candidates of `I` form a pre-fixed family. `invariant` puts the
intersection below it. `reflectsInvariant` consequently produces a cut-free
kernel proof of an instantiated invariant from a family realizer.
`useInvariant` consumes that invariant through a client proof and preserves
its entire remaining context:

```text
family realizer in G
I_i, D |- C
-------------------------------
G, substitute(args, D) |- substitute(args, C)
```

Both the obligations and the client may contain cut. The output is cut-free,
constructed by candidate soundness and reflection. This is a theorem about
kernel proofs and candidate realizers; it is not a new object family-call rule.
Every occurrence in `D` survives, including repetitions.

## Exact remaining representation obligation

To infer the reverse inclusion

```text
least f <= f(least f)
```

by intersection induction, the candidate family `f(least f)` must be eligible.
`unfoldOfRepresented` states this hypothesis explicitly. Preservation of
represented inputs does not establish it: the intersection itself has not
been shown represented.

`Generates F I` requires each instantiated formula `I_i` to supply an identity
resource to the intersection. `representedSolutionIff` proves the exact
characterization

```text
I represents the family intersection
iff
body_i[I] |- I_i has a cut-free proof for each i, and Generates F I
```

This theorem identifies an obligation; it does not assert existence of such
an `I` for every family. `solutionUnfold` gives unconditional unfolding only
after both obligations have been supplied for that particular solution.

A checked counterexample prevents confusing an upper invariant with a
representation. For `A = zero + B; B = A`, assigning `one` to both coordinates
satisfies every invariant proof obligation, but fails `Generates`. Otherwise
reflection and `oneR` would produce a closed proof of `zero`, contradicting
the independent resource-model consistency theorem.

The subsequently checked `Inductive.Mutual` generalization supplies actual
family-call formulas, legal
substitution and equality conversion for those formulas, simultaneous fold
and induction constructors, and their candidate identity/reflection proof for strictly positive bodies.
The principal fold/induction cut must substitute the whole invariant family
while preserving the selected component and all remaining resources.
Commuting cases must transport that family through ordinary and generic
binders in the same shared world. Semantic Bekic decomposition alone does
not provide these syntactic operations. Enlarging the eligible test class
without re-proving identity would also leave the cut argument unjustified.

## Concrete solutions and negative cases

For `A = p + B; B = A`, `seedExact` proves that both candidate coordinates
are exactly the formula candidate for `p`. The lower bound uses fold, not
unproved general unfolding. `seedRepresents` and `seedUnfold` then discharge
the general representation and unfolding hypotheses for this family.

For `X = mu Y. (X + Y)`, the zero invariant has explicit kernel proofs.
`zeroSolution` uses the least element of the continuation-closed candidates
to provide identity generation, proving representation and unfolding for
this dependent nested example. The bottom candidate is continuation closure
of the empty predicate; it is not itself asserted to contain no contexts.
`nestedNotEmpty` specifically refutes an empty-context realizer in any base
world arising from a typed history.

Other examples check continuation use with repeated residual resources,
obligations and clients containing explicit cut, and failure to discard or
duplicate a token through a candidate family. These results do not add
family-call judgments or imply their cut elimination.

## Verification

The extension has 11 modules, 43 regression examples and 83 explicit public
declarations with printed axioms and enforced dependency bounds. The audit
walks the transitive types and proof bodies of all these declarations, plus
the standard template transport and variance entry points, rejecting any
cut-admissibility or cut-elimination theorem.

Candidate interpretation, variance, substitution, preservation, invariants
and transport use at most `propext` and `Quot.sound`. The four negative checks
also use `Classical.choice` through the existing independent resource
countermodels. No project axiom or proof placeholder is added. `map`,
`definitionMap` and the abstract family fold/induction proofs use no axioms.

The final checks are a clean `lake build` (800 jobs) after `lake clean`, and
root `make check`, including ASCII validation, regression proofs, certificate
CLI tests and dependency audits. Parser work and the other toolkit components
remain deferred.
