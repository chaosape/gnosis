# Reasoning about the specification logic

Gnosis plans two user-facing logics. The linear specification logic
describes resources and operational theories. An intuitionistic reasoning
logic, called R here, will let authors state and prove properties of
whole classes of sequents. Lean 4 is the external metalogic. The aim is
a theorem language in which authors can work entirely in Gnosis.

The [first reference theorem](#first-reference-theorem), the
[context investigation](context-shape.md) and the independent R core are
checked in Lean. The R core has natural-deduction rules, structural
operations, cut elimination, Kripke semantics, soundness and consistency.
The [internal tensor theorem](propositional-bridge.md) and two-way
propositional correspondence are checked. Quantified correspondence
remains open. All surface notation here
is schematic ASCII.

## Why two levels

We want to prove a theorem once about every possible split of a context.
For example, can two branches share the same reusable assumptions while
each linear occurrence goes to exactly one branch? How much taller can
the resulting proof be?

A predicate variable of arity zero ranges over propositions. A formula such
as `A ** B` can stand for a resource. This loses a distinction needed here.
The context `[A ** B]` has one occurrence and `[A, B]` has two. Proofs
can pass between their corresponding sequents by logical rules. Counting,
selecting or splitting occurrences still needs the context representation.
Quantifying over a formula supplies no access to its proof tree either.

| Level | What we write or check there |
| --- | --- |
| Lean 4 | Deep embeddings, models, independent proofs and the correspondence between levels |
| Reasoning logic | Statements about encoded syntax, arbitrary contexts, derivations, their heights and executions |
| Specification logic | Linear resource judgments and definitions of programs, devices and their operational behavior |

## Definitions in one specification

Keep both kinds of definitions in `.spec`. The proposed result types
are `o` for SL (linear specification logic) and `prop` for R
(reasoning logic). These are Gnosis sorts. Neither permits inserting a
Lean `Prop`. Data such as a state identifier can have its own sort.
The following is a design example. No file parser accepts it yet.

```text
def OwnsBoth(a,b) : o =
  Cell(a) ** Cell(b).

def HasResources(G,D,a,b) : prop =
  Reusable(D) and { G ; D |- OwnsBoth(a,b) }.
```

Assume `Cell` is a previously declared specification predicate on
identifiers. `OwnsBoth` builds an SL formula. The braces form a
reasoning proposition by quoting the well-scoped SL sequent into the
internal derivability relation. `HasResources` can be used as an R
premise. The definition says nothing yet about exclusivity of cells.

1. Check the header, parameter sorts and result level. Keep the declared
   theory, scope, level and referenced definitions with the elaborated body.
2. Check an `o` body under SL formation rules. Reject an R proposition
   as an operand of tensor or a premise of linear implication.
3. Check a `prop` body under R rules. A formula code is data. To assert
   provability, check an explicit sequent with matching signature, mode,
   history, assumptions and goal. Do not coerce a bare SL formula to
   truth in R.
4. Resolve dependencies before accepting any definition. SL declarations
   cannot depend on R proofs. Check recursive blocks by the admissibility
   conditions of their own level. Reject mixed cycles through aliases
   or imports. A `.proof` can discharge an obligation but cannot change
   its level or replace an audited definition.

The checked R10 boundary supplies typed data, `prop` and `o` expressions
without a parser. Its ordered checker expands only calls to earlier
nonrecursive definitions. It rejects dangling names, later calls, duplicates
and mixed-level resource operands. Data expansion preserves model evaluation
under the explicit `TableAgrees` condition and commutes with renaming and
captured substitution. Recursion is not admitted yet. Existing recursive
SL definitions retain their own positivity and scope checkers and are not
translated into R. The separate `Declarations.Specification` adapter calls
that existing check unchanged and preserves its accept/reject result without
joining the R kernel dependency graph. A new R-level inductive grammar is
checked in R11 as a separate generated-data judgment. Its induction rule is
sound in R models that satisfy an explicit finite-tree realization; ordinary
R soundness remains unchanged. Generated proof renaming, substitution and
cut-preserving reduction are checked. R12 adds total structural evaluation
over those generated carriers, checked equations, uniqueness and
conditional soundness for models that realize the equations. Addition,
append, length and maximum have checked defining equations. Append
associativity is derived inside R. The accepted definition grammar permits
one structural recursive function at a time and decreasing helper calls.
It does not admit arbitrary mutual or nonstructural recursion. Executable
structural equality and comparison helpers on generated codes remain
distinct from a decision procedure for arbitrary reasoning propositions.
R13 selects finite annotated proof trees for the first internal
propositional proof representation. Its checked trial covers identity,
exchange and tensor right, with explicit permutation evidence and a
separate positive height relation. It does not yet cover the complete
propositional calculus or express its recursive checks inside R.
R14 checks shallow typed quotation: one encoded binder is distinguished
from older free positions, and opening replaces only the bound occurrence.
The trial has no nested encoded binder and makes no general claim about
higher-order substitution or capture-free quotation.
R15 tests one shared ordered history across two branches. A checked
substitution needs its value supported in the strict prefix before the
target variable, and checked binding lists assign at most one binding to
each key. These finite scope tests show why local absence from one selected
list is not evidence of global nominal freshness. They add no inference
rule to R and do not establish a multiset partition theorem.
R16 combines the generated-data vocabulary in one model on `Nat` and
`List Nat`. The constructors and all checked recursive operations have
explicit interpretations. Quotation of arbitrary natural numbers and
lists evaluates to the original input, and representative closed
computations check addition, append, length and maximum. Ordinary R
consistency is preserved in this extended signature. The model does not
replace the explicit equation-realization hypotheses of R12.
R17 records the complete trial grammar, added rules and independence checks
in the [trial review](reasoning-trial-review.md). It selects finite
annotated trees for the internal tensor proof.

### Which level is higher-order?

SL supports higher-order terms and quantifies over predicates today.
The original R judgment for the tensor work is many-sorted and
first-order. [Higher-order R](higher-reasoning.md) separately supports
typed lambda terms, quantification at arrow types, generic names and
mutually inductive or coinductive relations. It excludes quantification
over any type containing `prop`. Closed generated equality, permutation
transport and propositional correspondence are checked. The checked
context and trace proofs accept R formulas at the level of a proof
schema. Each instance is an R theorem with its own explicit premises.

### What a theorem author sees

A possible `.spec` theorem, suppressing a common signature, declaration
history and proof mode, is

```text
theorem tensor_context :
  forall G G1 G2 D A B.
    Reusable(D) ->
    Split(G,G1,G2) ->
    { G1 ; D |- A } ->
    { G2 ; D |- B } ->
    { G ; D |- A ** B }
```

Here `G`, `G1`, `G2` and `D` range over finite contexts. `A` and `B`
range over specification formulas. `Split` partitions occurrences, so an
atom repeated twice can go once to each branch. The braces express a
derivability claim in R. They stand for an internally defined relation
on well-scoped data. The reasoning implication `->` is distinct from
linear implication `-o` inside a formula. A `.proof` supplies evidence.

R may use the premise `{ [p] ; [] |- p }` twice. Applying the theorem
then yields `{ [p,p] ; [] |- p ** p }`. The required split fails for a
single `p`. This is why the reasoning logic itself can be intuitionistic.

A front end must reconstruct and check all suppressed parameters. A
bounded claim also fixes the list representatives and the height bound.
The same notation for an ordinary sequent can hide exchange costs only
after erasing the bound.

## What we can reuse

The existing Lean development already answers many questions about the
specification judgment. Keep it as an independent reference.

| Work | Plan |
| --- | --- |
| Specification syntax, inference rules and models in Lean | Keep them. Represent the syntax and proof conditions as data and definitions in R for inspection and induction. |
| Typed linear certificates and executable cut elimination | Reuse them directly for linear proofs. Validate external data before calling the checker. |
| Specification soundness, consistency, cut elimination and algebraic completeness | Keep the Lean theorems. Use correspondence at the exact inputs and model class each theorem covers. |
| Reasoning calculus | Prove its own substitution, soundness, consistency, cut result and checker correctness. |
| General results wanted as reasoning lemmas | Supply R proofs on demand, starting with the tensor bound. Do not register Lean theorems as R axioms. |

For example, suppose both directions of adequacy hold on well-formed
encoded inputs for both proof modes. The following argument then works
**in Lean** for each represented sequent `s`.

```text
R proves Derivable(full, quote(s))
    -> the reference derives s in full mode       by adequacy
    -> the reference derives s in free mode       by existing cut elimination
    -> R proves Derivable(free, quote(s))         by adequacy
```

This reuses specification cut elimination for each represented input.
The argument gives no single R derivation of the universally quantified
implication. If authors need that theorem inside R, prove it there.
If a tactic needs a cut-free linear certificate, it can instead call the
existing transformation on accepted typed evidence and replay the output.

The main duplication risk is maintaining two presentations of the rules.
First try representing **checked proof trees** in R and relating their
local checks to the existing evidence. Compare with defining derivability
inductively. Use one representation for the full development once the
small trial succeeds. Before scaling up, test whether a shared description
can generate the recurring rule cases. Check the generated definitions
against the independent Lean reference. Require a correspondence proof
with every rule change. Agreeing on test examples alone is insufficient.

## First reference theorem

The [height development](../logic/Logic/Certificate/CutElimination/Height.lean)
uses [propositional syntax](../logic/Logic/Syntax.lean),
[derivability](../logic/Logic/Derivation.lean) and
[explicit proof trees](../logic/Logic/Certificate/CutElimination/Proof.lean).
This adds a view of the existing rules. It changes no inference rule.

### Contexts

Write `G ; D |- F`. Both zones are finite multisets of occurrences.
The semicolon separates linear assumptions `G` from reusable assumptions
`D`. Unlimited use of a declaration in `D` does not supply infinitely many
distinct allocations or force an execution to terminate.

For the first experiment, keep the marks on reusable formulas. A well-formed
pair places outer bangs in `D` and the other assumptions in `G`. Interpret
the pair as the original list `G ++ D`. For example,

```text
[p, p] ; [!q] |- F     represents     [p, p, !q] |- F
```

`classify` proves that separating the outer bangs from any input and
flattening recovers the original up to permutation with multiplicities
intact. The shared tensor theorem requires only `Reusable D`. It also
works if some reusable assumptions remain private to one branch.
In the quantified core include pure tests in `D` according to that core's
[actual criterion](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Context.lean).
Use one ordered declaration history for both zones and the goal. Exchange
never permutes that history or chooses a different fresh name for each branch.

### Heights

Use the existing `Proof m context goal` in `Type`. For the first bound, a
leaf has height 1. Each rule adds 1 to the maximum child height, including
exchange, weakening, contraction and cut. A permutation proof carried by one
exchange counts as a side condition. Count two uses of a shared subtree by
the same branch-height convention as an expanded tree.

```text
Within(m, n, G, D, F) =
    exists p : Proof m (G ++ D) F, height(p) <= n
```

Here `m` is full or cut-free. The code takes a single context `G ++ D`.
`Within.mono` and `within_iff` prove monotonicity in `n` and the following
equivalence for each mode.

```text
(exists n, Within(m, n, G, D, F))  iff  Logic.Derives m (G ++ D) F
```

The proof uses `Proof.derivation` in one direction and induction on the
derivation in the other. It is independent of cut elimination, completeness
and models. `Within.exchange` gives an upper bound of one exchange.
`exchangeCost` shows that even one exchange can matter at a fixed height.

### Sharing and splitting

For both modes, arbitrary formulas and reusable `D`, `Within.sharedTensor`
proves the following rule. Here `++` concatenates list representatives and
`length(D)` counts occurrences.

```text
Within(m, i, G1, D, A)       Within(m, j, G2, D, B)
--------------------------------------------------------------
Within(m, max(i,j) + 2 * length(D) + 2, G1 ++ G2, D, A ** B)
```

The checked construction gives the following upper bound.

1. Apply tensor right once. Its context is `G1 ++ D ++ G2 ++ D`.
2. Pair corresponding occurrences from the two copies of `D`. For each
   pair, spend at most one exchange to expose it and one contraction.
   Only reusable occurrences pass this step. Preserve duplicates already
   present within a single copy.
3. Spend at most one exchange to restore `G1 ++ G2 ++ D`.

The actual theorem also covers `Split(G, G1, G2)`, meaning `G` permutes
to `G1 ++ G2`. The last exchange routes directly to `G ++ D`. No optimality
claim is needed. `Within.withRight` uses the same linear context in both
premises of the rule for `A & B`.

For example, let `D = [!q]`. Start with identity on `p`. Weakening puts
the box first, giving `[!q, p] |- p`. Exchange gives `[p, !q] |- p`
at height 3. In the other branch dereliction gives `[!q] |- q` at height
2. Tensor right yields `[p, !q, !q] |- p ** q` at height 4. Exchange,
contraction and a final exchange give `[p, !q] |- p ** q` at height 7,
the checked bound for these inputs. This example uses no cut.

Test these cases alongside the construction.

- `[p, p] ; [] |- p ** p` uses one occurrence in each branch.
- `[p] ; [] |- p ** p` is underivable for an atom `p` even with cuts by
  [Logic.noDuplication](../logic/Logic/Countermodels.lean).
- `[] ; [!p] |- p ** p` uses dereliction and contraction.
- `[] ; [p]` and `[] ; [one & p]` are invalid placements in the reusable zone.
- With two equal entries in `D`, retain both entries in the final context.
- For `[p] ; [] |- p`, reject bound 0 and accept bound 1.
- Permit a cut node with cut-free premises only in full mode. The same
  claim may have a different cut-free proof.

## Choosing the reasoning logic

Begin with intuitionistic reasoning over many-sorted finite data, equality,
structural recursion and induction. Try first-order quantification over
numbers, formulas, contexts and proof trees. Ordinary reasoning assumptions
may be reused. The encoded specification rules enforce linearity.

Compare two representations on the same theorem.

- A recursive check on finite derivation trees makes height and failed rule
  checks explicit. Quantify over tree witnesses to state derivability.
- A positive inductive relation with a height bound may simplify inversion
  and induction. It needs justified definition and induction principles and
  a separate route to computational evidence if required.

In both cases specify the permitted definitions, their semantics and the
induction rules. Demonstrate constructor disjointness and injectivity, total
recursive definitions and the required induction instances. Avoid assuming
arbitrary definitions have least fixed points or that a bounded proof
search terminates simply because the height is bounded.

Probe one typed binder and one shared fresh name using explicit indices and
a history. Check capture avoidance and the failure of illegal fresh lifting.
Consider higher-order binding, generic quantification or stronger induction
in the reasoning logic only against an identified shortfall. A binding
encoding that erases a shared identity fails this test.

Select a candidate by comparing the internal tensor proof, the
ability to represent binders, the metatheory required for soundness and cut,
and the evidence needed by a checker. If two candidates work, prefer the
one with fewer primitive assumptions and simpler proof obligations. Record
counterexamples and missing lemmas. No minimality theorem is presumed.

## Adequacy

Write `R |- X` for derivability in the proposed reasoning calculus. Let
`quote` encode well-formed data and `WithinR` be the internal specification
relation. The first external Lean theorem should say, schematically,

```text
R |- WithinR(quote(m,n,G,D,F))   iff   Within(m,n,G,D,F)
```

Prove each direction separately for all represented inputs. Establish
round trips, scoping and rejection of malformed encodings. To rule out
spurious proofs, one route uses soundness of R in a model of finite trees,
lists and standard natural numbers with the intended interpretation of
`WithinR`. To represent each real
proof, translate its rule evidence by induction. An arbitrary interpretation
of the predicate as always true cannot establish this correspondence.

Also prove adequacy for the internal existential over heights. Moving an
existential outside a derivability judgment needs justification. A model
with standard natural numbers and evidence for each concrete bound gives
one route. For open formulas and binders extend the theorem with well-formed
environments and prove compatibility with substitution and world transport.

The **internal** target is one R proof. Its variables have these sorts.

```text
m          : Mode
i j        : Nat
G G1 G2 D  : Context
A B        : Formula
```

The proof must establish the sharing theorem from the encoded rules.
In this sketch, `->` denotes implication in R and the arguments of
`WithinR` are data in R.

```text
R |- forall m i j G G1 G2 D A B.
       Reusable(D) -> Split(G,G1,G2) ->
       WithinR(m,i,G1,D,A) -> WithinR(m,j,G2,D,B) ->
       WithinR(m,max(i,j) + 2 * length(D) + 2,G,D,A ** B)
```

Here `A ** B` constructs a specification formula. The reasoning proof
may use its hypotheses repeatedly. It must still show that the encoded
tensor and contraction steps account for every occurrence. An external
Lean proof for each closed instance does not provide that uniform R proof.

## Trust and later use

Keep the reasoning rules independent of specification derivability.
In the [planned checker](../prover/README.md), validate the level, theory and exact
claim of each proof. To use a metatheorem for a specification goal, either
produce evidence that the existing checker accepts, or verify the reasoning
proof and apply a proved adequacy bridge at that goal. An arbitrary quoted
sentence gains no automatic authority over the current judgment.

For the full specification logic, preserve cut mode, mixed histories,
equality evidence, captured predicate substitution and the restrictions on
inductive definitions. Derivability equivalence transfers existence results.
It does not by itself establish agreement of semantics, exact proof heights,
a computation on proofs or a verified external decoder.

For programs, define `Step` inside the specification logic and quantify over
configurations and runs in the reasoning logic. A single reusable service
may be called indefinitely. A proof that every execution terminates needs
progress and a well-founded argument over execution steps, with all relevant
environment and scheduling assumptions explicit.

## Research precedents

- [Gray and Nadathur on partitionable binding contexts](https://arxiv.org/abs/2407.06625)
  motivate the [context roadmap](roadmap.md#reading-plan-for-partitionable-contexts).
  Establish a binding invariant on lists, then expose it on a multiset
  by giving a permuted list witness. Prove separately that the invariant
  survives taking an ordered partition. This applies to selected
  collections of facts. Declaration histories retain their order and
  bounded derivations retain their exchange costs.
- [Nadathur's Abella tutorial](https://abella-prover.org/tutorial/spec-and-reasoning.pdf#page=45)
  illustrates defining a specification judgment within a reasoning logic.
  Gnosis must justify its own linear context rules and shared-name semantics.
- [Felty and Momigliano on Hybrid](https://arxiv.org/pdf/0811.4367#page=26)
  use derivation heights for induction and discuss an ordered linear
  specification logic. Our exchange and height conventions need their own proof.
- [Felty on a linear framework in Hybrid](https://drops.dagstuhl.de/storage/00lipics/lipics-vol131-fscd2019/LIPIcs.FSCD.2019.2/LIPIcs.FSCD.2019.2.pdf)
  provides a comparison for representing linear rules in an intuitionistic
  host. Gnosis now has a checked internal propositional judgment.
  Quantified correspondence remains open.
