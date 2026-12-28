# Propositional SL inside higher-order R

## Result

[Sharing.lean](../logic/Logic/Reasoning/Specification/Propositional/Internal/Sharing.lean)
proves two **closed R formulas**. Both have empty scope, empty assumptions
and R mode `.free`. The SL mode is an argument. In ordinary notation the
first states

```text
forall m i j G L R D A B.
  Reusable(D) -> Perm(G, L ++ R) ->
  Within(m, i, L ++ D, A) -> Within(m, j, R ++ D, B) ->
  Within(m, max(i,j) + 2 * length(D) + 2, G ++ D, A ** B)
```

The second quantifies over seven variables. Each occurrence of Within
hides its own bound under an R existential. The proof eliminates the
two input existentials, uses the same merge argument and supplies the
computed bound to the output existential.

## How the definitions work

[Horn.lean](../logic/Logic/Reasoning/Higher/Horn.lean) compiles finite
positive clauses into one unary least fixed point. A clause can branch,
introduce typed witnesses, require earlier results and match its head
by equality. Its clauses are ordinary R syntax. Instantiation constructs
R proofs using fold, disjunction, existence, conjunction and equality.
No validity test or SL theorem is installed as an R inference rule.
R soundness and elimination of explicit cut apply unchanged.

A binary tree is a lambda term taking a combining function and an empty
value. This keeps constructors separate from nominal identities. The
quantified domain contains arbitrary terms of this type. For reflection
we interpret them using the finite binary trees in the separating model.
Conversion preserves this observation. `read_encode` recovers a quoted
tree, and `invariantClosed` checks every clause against any relation
closed under the data operations. `Higher.Horn.exact_iff` therefore
characterizes closed ground queries by the least such relation. This
argument needs no assumption that every lambda term is a numeral or a
constructor tree.

[Program.lean](../logic/Logic/Reasoning/Specification/Propositional/Internal/Program.lean)
defines all 21 rule tags, the auxiliary data relations and bounded and
unbounded queries in one program. Each proof node records its conclusion.
The tag fixes its children and any side witness. Exchange counts as a
node. Its permutation evidence has no extra height cost. The mode of a
cut and both its children must be full. Promotion checks the complete
ordered context. Every additive branch sees exactly its required list.

[Inversion.lean](../logic/Logic/Reasoning/Specification/Propositional/Internal/Inversion.lean)
proves `local_iff`. For a fixed node, an arbitrary closed R proof implies
the exact tag-specific premises with proofs of the specified children.
The converse builds a proof from the premises. A bad annotation or a
free-mode cut is impossible even when the sequent has another proof.

## Working with unknown lists

We represent open concatenations and arithmetic by expression trees.
This avoids requiring built-in list recursion on arbitrary lambda terms.
[Expressions.lean](../logic/Logic/Reasoning/Specification/Propositional/Internal/Expressions.lean)
adds clauses for evaluating these expressions and for adjacent proof steps.
`budget` starts from a validated proof and permits increasing its bound,
applying an explicit exchange, contracting identical boxed heads and
introducing tensor. `equiv` describes permutations of list expressions.
Describing a permutation costs nothing. Acting on a proof costs one.
The independent [interpretation](../logic/Logic/Reasoning/Adequacy/Propositional/Expressions.lean)
checks each step using the corresponding SL proof constructor.
There is no clause for merging a shared zone.

[Merge.lean](../logic/Logic/Reasoning/Specification/Propositional/Internal/Merge.lean)
uses R induction on a separate unary definition of lists of boxed
assumptions. Its invariant universally binds the mode, budget, input
context, goal, accumulator and output context. At each boxed head the
proof moves the two occurrences to the front, contracts them and moves
the survivor into the accumulator. The tail hypothesis accepts the new
permutations. The empty case spends the last exchange. The cost expression
obeys the following equations.

```text
cost([], n)     = n + 1
cost(a :: D, n) = cost(D, n + 2)
```

After tensor right the argument is `max(i,j) + 1`. The checked
`sharedCost_value` gives exactly the displayed final bound.

## What agrees with what

Names below are in `Logic.Reasoning.Specification.Propositional.Internal`
unless otherwise indicated.

| Checked statement | Boundary |
| --- | --- |
| `exact_iff`, `bound_iff` | An R proof exists for a quoted tree at the exact height, or within a bound, iff the corresponding SL witness exists |
| `withinR_iff`, `derivableR_iff` | Both directions for ordered zones with context G ++ D, either SL mode, with and without bounds |
| `shared_iff`, `split_iff`, `input_iff`, `output_iff`, `loose_iff` | The actual premises and conclusions in the open expression presentation agree with the SL reference on quoted inputs |
| `mergeProof`, `sharedTensor`, `looseTensor` | The three closed proofs in R, independent of SL and the model argument |
| `replayWithin`, `replayDerivable` | Existence of accepted tokens for an independently supplied claim iff the corresponding SL judgment holds |
| `replayMerge`, `replayTensor`, `replayLoose` | Existence of accepted tokens for the three general claims |

The [correspondence files](../logic/Logic/Reasoning/Adequacy/Propositional/)
use the actual heights of SL proof trees. The soundness direction is
independent of the internal tensor proofs. The internal proof audit excludes
SL, R semantic soundness, correspondence and external cut theorems.
The token checker also supports references, whose justification can use
R proof substitution. The command tests replay actual reusable-list
certificates and reject an unboxed head. Existence of accepted tokens for
the large closed proofs supplies no executable exporter for those proofs.

## Earlier generated data

[GeneratedBridge.lean](../logic/Logic/Reasoning/GeneratedBridge.lean)
checks equality of closed constructor trees in both judgments for any
joint theory with a realization and an inhabited world. The two earlier
context and proof checker families supply concrete instances.
`PermutationTheory.permTransfer` relates the first-order existential
permutation formula to the higher-order program on any lists of generated
formula trees. Here each formula is an opaque key encoded injectively.
Both judgments must account for every occurrence.

The completed tensor proof uses a single higher-order R program for
propositional proofs. The earlier 28-operation checker still has its
original partial grammar. There is no claim of a translation of every
open first-order theory, full conservativity between the two R judgments,
or internal derivability for the quantified SL calculus.
