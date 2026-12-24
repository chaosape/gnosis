# Semantic completeness for propositional Lucifer

For every finite list of assumptions G and every conclusion C, Lean proves
both equivalences below. They cover all current connectives, including `!`.

```text
AlgebraValid G C <-> Provable G C
AlgebraValid G C <-> CutFree G C
```

The [theorems](../lucifer/Lucifer/Metatheory/Completeness.lean) are
`algebraValid_iff_provable` and `algebraValid_iff_cutFree`. The first allows
cut. The second combines completeness with syntactic cut elimination.

## Why enlarge the model class?

Consider this sequent with distinct atoms.

```text
p & (q + r) |- (p & q) + (p & r)
```

In every `ResourceModel`, a resource satisfying the left side satisfies p
and at least one of q and r. The same resource therefore satisfies one of
the two alternatives on the right. The argument uses only pointwise
intersection and union. Changing which resources compose or which ones can
be discarded leaves the argument intact.

In the calculus, projecting p from the assumption spends the occurrence
that would also be needed to obtain q or r. To rule out *every* possible
derivation, Lean checks a [six-element model](../lucifer/Lucifer/Semantics/Diamond.lean).
Its order has three incomparable elements a, b and c.

```text
        unit
          |
         mid
        / | \
       a  b  c
        \ | /
         bot
```

The unit is the identity for tensor. Any two other elements multiply to
bot. The residual of unit into z is z. For any other x, the residual into z
is unit if x <= z and mid otherwise. The exponential fixes unit and sends
everything else to bot. Lean checks all the model laws by finite cases.

Assign p, q and r the values a, b and c respectively. Then q + r denotes
mid, so the whole premise denotes a. Both meets on the right denote bot.
Since a is above bot, the required inequality fails. Algebraic soundness
excludes a proof even with cut.

Thus `Lucifer.Valid`, which still quantifies over the original resource
models, admits strictly more sequents than `Lucifer.AlgebraValid`. Lean
proves [resourceIncomplete](../lucifer/Lucifer/Metatheory/Distribution.lean).
In the other direction, [ResourceModel.asAlgebra](../lucifer/Lucifer/Semantics/ResourceAlgebra.lean)
orders stable predicates by inclusion and preserves the interpretation of
every sequent. This keeps all earlier countermodels, including the one for
`one & p |- !p`.

## Algebraic models

An [AlgebraModel](../lucifer/Lucifer/Semantics/Algebra.lean) consists of a
bounded commutative residuated lattice, a linear exponential and a valuation
of atoms. Its laws refer only to elements, operations and the order.

- `&` gives greatest lower bounds and `+` gives least upper bounds.
  The bounds are `zero` and `top`. Distributivity of meet over join is optional.
- Tensor is associative and commutative with identity `one`. The identity
  may differ from `top`. The residual law is
  `x ** y <= z` iff `y <= x -o z`.
- The exponential is monotone and satisfies the following laws.

```text
one <= !one
!x ** !y <= !(x ** y)
!x <= x
!x <= !!x
!x <= one
!x <= !x ** !x
```

The context value is the tensor of all its occurrences, starting from
`one` for the empty context. A sequent holds when the context value is
below the conclusion value. `AlgebraValid` requires this for every model
and valuation.

[Soundness](../lucifer/Lucifer/Metatheory/AlgebraSoundness.lean) proceeds by
induction on derivations. For Plus L, residuation moves the common context
to the right of the inequality. The two premises now share an upper bound,
so their join has that bound too. For promotion, the exponential laws imply
`g <= !g` for the value g of an all-bang context. Monotonicity then turns
`g <= x` into `g <= !g <= !x`.

## Why validity yields a proof

1. Build the [Lindenbaum algebra](../lucifer/Lucifer/Metatheory/Lindenbaum.lean).
   Identify A and B when both `A |- B` and `B |- A` are provable. Order
   their classes by single-assumption provability. Identity and cut give
   reflexivity and transitivity. The quotient gives antisymmetry.
2. Show that each connective respects this equivalence, including the
   reversed order in the argument of linear implication. Prove each model
   law on representatives using the inference rules. This verifies that
   the construction belongs to the independently specified model class.
3. Assign each atom its own class. Induction on A proves `Lindenbaum.truth`,
   which says that interpreting A gives its class. The context value is
   the class of `pack G`, where `pack [] = one` and
   `pack (A :: G) = A ** pack G`. Repeated occurrences stay in the product.
4. Specialize universal validity to this model. By the order on classes,
   this gives a proof of `pack G |- C`. Tensor R and One R give
   `G |- pack G`. Cutting the two proofs yields `G |- C`.

Consequently, this one model refutes every underivable sequent. Its order
uses derivability, so evaluating it supplies no decision procedure. The
finite example above establishes no general finite model property. This
theorem makes no completeness claim for arithmetic, higher-order or nominal
quantification, or inductive definitions.

The [first-order completeness theorem](first-order-completeness.md) extends
the algebraic approach using one fiber per typed variable context.
