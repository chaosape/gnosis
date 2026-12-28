# R19. Higher-order reasoning

[Logic.Reasoning.Higher](../logic/Logic/Reasoning/Higher/) is a separate
deeply embedded intuitionistic judgment. It checks higher-order terms,
generic binding and simultaneous inductive and coinductive relations in
the same proof. The [propositional bridge](propositional-bridge.md)
uses its positive definitions to prove shared tensor. It also gives the
precise transport results for earlier generated data.

## What mutual induction means

One block lists a finite number of unary predicates. Each has its own
argument type. Positions distinguish even two predicates of the same
type. Each body can call any predicate in the block. A singleton block
gives an ordinary recursive definition. Choose the least solution for
induction or the greatest for coinduction for the whole block.

[Examples.lean](../logic/Logic/Reasoning/Higher/Examples.lean) checks
the following equations. The notation here is explanatory.

```text
P(x) = (x = a0) or Q(fun _ => x)
Q(f) = P(f a0)
```

To show that P holds only of a0 in the least solution, take the
invariants I(x) = (x = a0) and J(f) = (f a0 = a0). Prove both steps.

1. If x = a0 or J(fun _ => x), then I(x). The second case uses beta
   conversion to get x = a0.
2. If I(f a0), then J(f). The formulas coincide.

The R proof `steps` supplies both, even when the final goal concerns P
alone. `starts` proves P(a0). `noOne` rules out even a proof with cuts
of P(a1). For the greatest solution the two constantly true predicates
satisfy the reversed steps. R then proves P(a1) and Q(f) for every f.

## Admission and rules

[Syntax.lean](../logic/Logic/Reasoning/Higher/Syntax.lean) indexes terms
by scope and type. There are names, object and code sorts, and arrows.
Terms are variables, literal names, applications and abstractions.
Universal and existential quantification include higher-order functions.
No term type contains R propositions. There is no quantifier over R
predicates. The code sort does not supply SL constructors by itself.

`Body` admits recursive calls, atomic tests, equality, conjunction,
disjunction, implication with a fixed atomic antecedent, universal and
existential quantification and `nabla`. Recursive calls are strictly
positive by construction. The decoder checks the entire block and the
scope and type of every call. Each equation and invariant has just its
formal argument in scope. Neither nested recursive blocks with outer
capture nor alternating least and greatest equations are admitted here.

For families X and Y, write X <= Y for the conjunction of universally
closed component implications. For operator F and a list I containing
one invariant formula per component, `Principle.law` generates

```text
F(D) <= D                     fold, for either solution D
D <= F(D)                     unfold
(F(I) <= I) -> (least F <= I)
(I <= F(I)) -> (I <= greatest F)
```

The closed laws are fixed rule schemas. No arbitrary law can be loaded
from a certificate. [Mutual.lean](../logic/Logic/Reasoning/Higher/Mutual.lean)
derives rules for one selected component in any context and proof mode.

## Binding and semantics

The [models](../logic/Logic/Reasoning/Higher/Semantics.lean) use a
constant domain of open syntax modulo beta and eta at a fixed parameter
scope. Worlds order the persistent atomic tests. A base sort can have
no representatives at a particular scope. Equality uses conversion.
Freshness of a name for a value requires a representative omitting the
name. Generic agreement determines a function from names in this domain.
The [R18 counterexample](reasoning-binders.md) explains the restriction
on function domains.

`nabla a. B` means that B holds for all but finitely many literal
names. Both generic rules lift the entire reusable context under one new
name. A finite list of older terms can be observed as fresh for that
same name. Elimination opens B and demands a conclusion independent of
the new name. Soundness uses a common cofinite choice. R proves
`forall x. nabla y. fresh(y,x)` and rules out the exchanged statement.
There is no unrestricted rule to instantiate a generic formula with an
individually chosen name. Arbitrary persistent atomic tests need not be
equivariant.

[Support.lean](../logic/Logic/Reasoning/Higher/Support.lean) proves a
stronger result under a separate model hypothesis. All atomic tests must
respect every swap outside one finite list at every world. Under this
condition, `Nominal.oneFresh` permits evaluation at any name outside
that list, the formula's literal names (including all equations) and
the assignment's support. `Nominal.sharedFresh` uses the same name for
every formula in a finite list. The proof transports relations across a
swap and applies induction and coinduction to the transported solutions.
`modelSupportNeeded` exhibits a test true at name 0 and false generically
even though the formula and assignment contain no literal names. These
are semantic theorems. The proof checker still uses the generic rules.

The [interpretation](../logic/Logic/Reasoning/Higher/Interpretation.lean)
uses a single relation over pairs of a typed position and an argument
modulo conversion. Body monotonicity yields simultaneous least and
greatest fixed points of persistent relations. The proof of
[Principle.valid](../logic/Logic/Reasoning/Higher/Principles.lean)
handles invariants that satisfy their steps only above the current world.
It is independent of derivations.

## Metatheory and replay

- `Derives.soundness` holds in every model of this class. A concrete
  model gives `Derives.consistent` in both modes.
- `Derives.sub` transports proofs under simultaneous term substitution.
  `Derives.admissible` substitutes proofs of hypotheses in free mode.
  It replaces a principal hypothesis by its provider, lifts providers
  under binders and keeps local assumptions, including freshness facts.
  Closed principle leaves require no provider. Implication application
  and generic elimination remain ordinary rules. `Derives.eliminateCuts`
  removes every explicit composition by recursion on the derivation.
  This proves neither strong normalization nor a raw proof transformer.
- `Tree.accepted_iff` gives soundness and coverage for typed trees.
  `Wire.checkTokens_iff` proves the corresponding result for encoded
  expected claims and token evidence. `Wire.checkText_valid` establishes
  model validity of accepted certificate text under the expected claim's
  assumptions. The axiom audit separates the rule semantics, structural
  proofs, checker and external replay.

Run a checked example from the repository root after `lake build`.

```sh
dir=$(mktemp -d)
lake env lean --run logic/Tests/ReasoningFiles.lean "$dir"
lake exe logic-check --reasoning "$dir/mutual-claim.txt" "$dir/mutual.txt"
```

The caller supplies the claim separately. The format is a prefix tree of
space-separated decimal tokens, with 0 for a pair and n+1 for leaf n.
An optional final newline is allowed. Earlier theorems must have no
assumptions. A reference checks the earlier claim, index, mode and typed
argument list. Forward references and cycles fail. The tests include a
missing invariant, a skipped induction obligation, a coinduction proof
submitted for an induction claim, an invalid sort, an escaped variable
and a stale claim.
Text round trips, resource limits, file I/O and compiled execution are
outside the token theorem.

## Remaining work

Keep the [adoption tests](reasoning-binders.md#adoption-tests). A general
translation of joint recursive theories, a conservativity proof and
raising across arbitrary mixed histories remain open. Compare
representations of actual SL binders and shared histories at Q01. The token theorem covers the tensor derivations by
existence. Exporting large proofs, internal quantified SL correspondence
and the specification parser remain open.
