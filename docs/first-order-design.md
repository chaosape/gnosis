# First-order extension design

This note describes the checked first-order fragment.
The checked code provides typed terms and formulas, substitution composition,
sorted structures, environments, term evaluation, and resource-level formula
interpretation. The first-order sequent rules, including quantifiers and cut, are defined in
`FirstOrder.Derivation`. Every rule has a checked semantic soundness proof,
combined by `FirstOrder.soundness`. The
[indexed algebraic semantics](first-order-completeness.md) also has checked
soundness, completeness and an interpretation-preserving resource embedding. The [cut proof](../lucifer/Lucifer/FirstOrder/Cut.lean) establishes
`FirstOrder.cutAdmissible` and `FirstOrder.cutElimination` for this calculus.

## Contexts and terms

A sort context is a list of sorts. `Term G s` can only be constructed when
its variable index points into G at a position whose sort is s. Function and
predicate symbols declare a sort for each argument position. Quantified
formula bodies use the extended context `s :: G`, so index zero is the bound
variable and older variables shift by one.

Substitution maps every variable in a source context to a term of the same
sort in a target context. Binder lifting keeps the new variable at index zero
and weakens all substituted terms into the extended target. The checked laws
include identity and composition for terms and formulas, plus compatibility
of weakening with substitution.

## Quantifier rules

Let `inst s t A` substitute term t for index zero in body A, shifting the
remaining variables correctly. Contexts below range over formulas with a
fixed sort context G. A fresh variable in an eigenvariable rule is represented
by moving the premise to `s :: G` and weakening every existing formula.

```text
All R   G |- A in s :: G       side condition: s :: G is the eigenvariable context
        --------------------------------------
        G |- all s A

All L   G, inst s t A |- C
        --------------------------------------
        G, all s A |- C

Ex R    G |- inst s t A
        --------------------------------------
        G |- ex s A

Ex L    inst s fresh A, G |- C in s :: G
        --------------------------------------
        ex s A, G |- C
```

The displayed All R and Ex L premises also require a context-lifting
operation for every assumption and conclusion. Freshness is structural here
because the new de Bruijn index cannot occur in a weakened old formula. A
future nominal extension will need a stronger account.

## Semantic obligation

Each sort is interpreted by a nonempty carrier. An environment assigns values
to the variables in the sort context. A term evaluates to a value of its
declared sort. Formula interpretation is indexed by both an environment and a
resource. The multiplicatives and additives retain their existing clauses.
Universal quantification requires the body at every value of its sort, and
existential quantification requires a witness value.

The current `AlgebraModel` has only binary meets and joins. Interpreting
quantifiers as meets and joins of all values would therefore require a
stronger model class, and the propositional Lindenbaum construction does not
automatically supply those infinitary operations. A resource-level semantics
can instead interpret universal quantification by intersection of predicates
and existential quantification by union. The first-order resource soundness proof uses this interpretation. The
indexed semantics supplies the two adjoints to variable weakening in each
typed context; it proves completeness for that wider model class.

Term and formula interpretation commute with substitution. Formula
interpretation also preserves stability under discardable extensions.

## Checked cut elimination

Induction on formula size supplies cut admissibility for smaller formulas
in every sort context. The producer induction moves a cut above left rules.
For a right introduction, the consumer induction follows the displayed
occurrence through exchange and the logical rules. Both inductions admit
typed substitutions, so their hypotheses apply under a fresh binder.

A principal universal cut instantiates the producer premise with the term
from universal left. A principal existential cut instantiates the consumer
premise with the witness from existential right. Term substitution preserves
formula size, so each instantiated body is smaller than its quantifier.

For promotion the consumer induction removes all copies of the promoted
formula together. Dereliction uses a smaller cut on the body, and contraction
merges copies of the reusable producer context. Filtering commutes with
weakening under universal right and existential left. In the current syntax,
a nullary function symbol can have any result sort, so instantiation supplies
a left inverse to weakening. A future parameterized signature without closed
terms would need another proof of this injectivity lemma.

Finally, induction over an arbitrary derivation replaces each cut with the
admissibility theorem and rebuilds the other rules at the same end sequent.

For comparison, Pshenitsyn states cut admissibility for ILL1 after giving the
four quantifier rules, but the short paper does not include its proof. See
[First-Order Intuitionistic Linear Logic and Hypergraph Languages](https://arxiv.org/abs/2502.05816),
section 2.2. Its calculus has predicate variables and no function symbols.
Our typed term language is more general, so the substitution lemma must also
cover function arguments.

## Published cut-elimination sources

The closest published sequent calculus is MILL1 in Moot and Piazza's
[Linguistic Applications of First Order Intuitionistic Linear Logic](https://doi.org/10.1023/A:1008399708659).
It has the same single-conclusion multiset shape, tensor and linear implication,
the four first-order rules, and cut. The paper states that cut is eliminable,
but does not give a derivation of the theorem. Moot's later thesis,
[Proof Nets for Linguistic Analysis](https://www.labri.fr/perso/moot/moot02proofnets.pdf),
also says it will not prove the general theorem and points to Roorda and
Troelstra for the proof. It illustrates the principal tensor reduction.

The standard Gentzen argument applies to the sequent rules. Induct first on
the cut formula's connective complexity and then on the heights of the two
derivations. If a cut formula is not principal in the last rule on one side,
move the cut above that rule, routing it to the unique premise containing the
cut occurrence. For a principal tensor cut, replace one cut on `A tensor B`
with cuts on `A` and `B`. For a principal linear implication cut, split the
consumer derivation across implication-left and cut first on the domain, then
on the codomain. Each new cut formula is smaller. For principal quantifier
cuts, instantiate the fresh-variable premise with the opposing side's witness,
then cut on the instantiated body. These quantifier reductions require the
fresh-variable side condition and a substitution lemma for entire derivations.
The smaller formula rank handles principal reductions; the height measure
handles commuting reductions.

This gives us a published proof method matching Lucifer's current connectives
and quantifier rules. It does not directly supply a proof term for our Lean
definitions. The central adaptation is exactly the derivation-substitution
lemma for typed de Bruijn contexts. Once that is established, the quantifier
principal cases are ordinary rank-decreasing cut reductions. Additives and
exponentials need their further standard principal and commuting cases; the
MILL1 sources alone do not cover them.
