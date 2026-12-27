# Conservativity of the deep fixed-point translation

Status: investigated, unresolved in full. Checked results identify a failure of
literal proof translation and establish a one-sided reflection result for a
larger old proof-candidate domain. They do not prove or refute unrestricted
conservativity. No rule, model law or existing theorem was weakened.

## The precise question

Use these namespaces:

- `Positive`: `Logic.HigherOrder.Nominal.Inductive.Positive`.
- `Quantified`: `Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified`.
- `Deep`: `Quantified.Induction.Family.Deep`.

For every old world `w`, old linear context `g` and old formula `c`, prove:

```text
Quantified.AssumedFacts.Provable
  (Deep.world w) (Deep.context g) (Deep.embed c)
  -> Positive.Provable w g c
```

The quantification includes positive simultaneous fixed points and all the old
term, equality, freshness and shared-name rules. It does not restrict the
intermediate formulas or predicate instantiations of the quantified proof.
Using a cut-free premise is equivalent for this question, by the already checked
quantified cut theorem. That theorem alone does not prove reflection.

The forward direction is `Deep.derivation`. The reverse direction above is not
`Kernel.coreConservative` or `Positive.coreConservative`: those theorems concern
embedding the non-inductive `Equational` calculus in a primitive fixed-point
calculus. The filenames `Core.lean` and `Transport.lean` are not extra namespace
components in these declaration names.

## What the old rule already permits

`Positive.Derives.muL` accepts an arbitrary old-formula invariant family `I`.
For each family coordinate `j`, its step premise proves:

```text
(b j).fill I |- I j
```

in the coordinate's `parameterWorld`. The use-site premise then continues with
the selected invariant at the actual arguments. This is induction, not just
folding and unfolding. The quantified encoding can instantiate its predicate
binders with formulas containing further predicate binders and captured
parameters. Whether these extra choices can always be removed from proofs of
translated sequents is the question; greater proof strength is not established.

`Deep.foldRight` and `Deep.inductionLeft` already derive the old rules in the
new core. Repeating those constructions would only reprove forward transport.

## Checked boundary example

Source: [ConservativityBoundary.lean](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Induction/Family/Deep/ConservativityBoundary.lean).
The following notation explains the definitions; it is not parser syntax:

```text
U = mu X. one
W = exists predicate X. X ** (X -o one)
J = !((one -o W) & top) -o W
```

The extra `& top` is the existing singleton family closure packaging.

Lean checks all of the following:

- `witnessNotImage`: no old formula translates literally to `W`.
- `witnessFromOne` and `witnessToOne`: `one |- W` and `W |- one` are cut-free.
- `unitInstanceNotImage`: no old formula translates literally to `J`.
- `unitInstanceProof`: `J |- one` is cut-free.
- `translatedUnitViaWitness`: `Deep.embed U |- one` has an explicit cut-free
  proof starting with predicate-universal left instantiated at `W`. Its premise
  is `J |- one`.
- `oldUnit`: `U |- one` has a direct cut-free proof in the old calculus.

Two general outer-constructor lemmas justify the negative syntax results.
The example works with arbitrary signatures and allowed nominal types; the
quantified proofs also work in arbitrary mixed histories.

Consequently, induction on an arbitrary cut-free quantified derivation cannot
assume that its premises or instantiations are literal translations. This
example does not rule out finding a different proof with old-language
invariants. Indeed, here `W` is equivalent to `one` and an old proof exists.
Do not report it as a separating counterexample or a failure of cut elimination.

The nine theorem dependency bounds are checked in `Tests/Axioms.lean`.
`translatedUnitViaWitness` uses only `propext` and `Quot.sound`, through
substitution identity and its use in rewriting.
The other eight use no axioms. A dependency traversal excludes the cut,
soundness and completeness theorems and the old phase-candidate development.
Regression examples are in `Tests/Regression.lean`.

Verification: the narrow Lean check with `-DautoImplicit=false` and
`-DwarningAsError=true` passed. Root `make check` passed with 1422 build jobs,
the full regression file, CLI tests and axiom/dependency audits. ASCII,
`git diff --check` and local documentation link checks also passed. An initial
audit exposed classical dependencies from wildcard syntax matches; replacing
them with explicit constructor cases removed those dependencies without
relaxing the checked bounds.

## Why the existing semantic proofs do not finish it

Pointwise resource agreement cannot recover old derivability. The existing
`Positive.supportedResourceIncomplete` proves that the old pointwise resource
class is incomplete. Its distributivity witness is valid in those models but
not derivable. No new countermodel search over that same class can settle a
sequent already valid throughout it.

Combined algebraic completeness reflects validity into the quantified calculus,
not into `Positive`. Using it for the converse would require a separate model
construction that reflects old provability and interprets all quantified rules.
The current canonical model is built from quantified proofs.

There is a concrete obstacle to directly reusing the old candidate construction.
In `Positive/Phase/FixedPoint.lean`, `Eligible x` requires an old-formula family
representing `x`, and `least` ranges over eligible prefixed points. The old
induction proof uses the representing family as `muL`'s invariant. The current
development supplies no representation theorem for every arbitrary quantified
instantiation in that old candidate structure. Assuming one, or restricting
the quantified inference rule to obtain one, would not solve the stated task.
This is a missing proof obligation, not a proof that such representation is
impossible. Literal representation and representation up to provable equivalence
must be kept distinct.

## Unrestricted old candidates: checked progress

[Unrestricted.lean](../logic/Logic/HigherOrder/Nominal/Inductive/Positive/Phase/Unrestricted.lean)
defines `Stable` using only naturality under legal term substitution,
continuation closure, and equality respect. It requires no representing formula,
identity membership, reflection theorem or object induction principle.
`unrestrictedLeast f` intersects all stable prefixed families of `f`.

The following are checked:

- Every old represented candidate family is stable. Old proof families inhabit
  this domain.
- The unrestricted least point is stable, is below every stable prefixed point,
  and satisfies folding for a monotone operator. Unfolding also holds when the
  operator preserves stable candidates.
- `unrestrictedBelowRepresented` proves the order from the enlarged intersection
  to the old represented intersection. This does not prove the reverse order.
- Constant stable operators agree with their unrestricted least points in both
  orders.

[UnrestrictedFamily.lean](../logic/Logic/HigherOrder/Nominal/Inductive/Positive/Phase/UnrestrictedFamily.lean)
connects this construction to the actual old signed-body interpreter:

- `bodyStable` checks preservation for every signed body constructor, including
  implication domains and shared generic binders. Recursive arguments need no
  representation. Closed fixed leaves retain their existing old interpretation.
- `unrestrictedFamilyFixed` proves the fixed-point equation for every existing
  signed family operator.
- `unrestrictedFamilyReflects` proves that membership of the selected
  unrestricted least point yields an old cut-free proof of `.mu b i args`.
- `unrestrictedConstantIdentity` proves identity membership for every constant
  family, with arbitrary old formula bodies and typed formal parameters. Its
  proof uses old induction with the constant bodies as invariants; it does not
  assume that an arbitrary stable candidate has a representing formula.

These results do not yet interpret proofs of the quantified calculus. In
particular, the membership hypothesis of `unrestrictedFamilyReflects` is not a
quantified derivation. The interpreter used here still interprets closed nested
fixed leaves using the old represented construction, so this is not yet a deep
semantic agreement theorem either.

The general identity obligation for this candidate route is still unproved:

```text
unrestrictedLeast (interpretFamily b) i w args [.mu b i args]
```

It must hold for arbitrary recursive families, not only constant ones, if this
particular interpretation is to admit all old fixed-point assumptions. A proof
of the fixed-point equation or conclusion reflection does not establish it.
The candidate route also still needs a sound mixed-history interpretation of
the entire quantified calculus and adequacy for the deep translation. No such
missing result has been installed as a hypothesis of a purported full theorem.

Fifteen new theorem bounds are audited. Eight use no axioms; seven use only
`propext` and `Quot.sound`. A declaration-dependency traversal excludes old and
new cut theorems, soundness/completeness theorems, and the quantified calculus
itself. Regression tests exercise actual signed families and constant-family
identity.

Verification for this second step: both new modules passed narrow Lean checks
with auto-implicit parameters disabled and warnings treated as errors. Root
`make check` passed with 1426 build jobs, regressions, CLI tests and all
axiom/dependency audits. Whitespace and local-link checks passed. No general
identity or quantified soundness claim is part of these checked results.

## Published precedent and the remaining obligation

Baelde's [Least and Greatest Fixed Points in Linear Logic, section 2.3](https://www.cs.utexas.edu/~tocl/a/427baelde.pdf)
describes the same style of impredicative encoding. Its reported reverse
translation has restrictions on second-order instantiations and uses focusing.
It does not supply the unrestricted theorem above. Its calculus also differs
from ours in its treatment of classical connectives, equality and nominal worlds.

A syntactic route must construct and prove adequate a proof discipline for the
encoding, then show that every relevant quantified proof can be transformed
into it. Merely assuming restricted instantiations proves a weaker theorem.
The critical obligation is handling arbitrary quantified invariants while
preserving the linear context, shared history and old induction premises.

An alternative is a reflecting extension of an old proof model that validates
all quantified rules and preserves the encoded fixed points. No such extension
has been constructed here. A negative resolution instead requires an old
sequent with both a quantified proof of its translation and a proof of old
underivability. The checked unit example supplies neither such separation nor
the missing general transformation.

Full conservativity remains an explicit roadmap item. The unrestricted
candidate results narrow one model-construction obligation but do not finish
the reverse proof. Existing independent soundness, consistency, cut elimination
and combined algebraic completeness retain their checked scopes.
