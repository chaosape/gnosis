# Milestone 3. Prove shared tensor inside R

**Exit criteria checked in higher-order R.** The
[proof and correspondence guide](propositional-bridge.md) maps the
checked declarations to these goals. T01-T04 record the earlier
first-order route. T05-T14 use positive relations in R19. The following
checklist preserves the design constraints and original proof plan.

| Goal | Checked evidence |
| --- | --- |
| T02-T03 | `outer_iff`, `reuse_iff`, `perm_iff`, `shared_iff`, `split_iff`, `permTransfer` |
| T05-T06 | `local_iff`, `encodeProof`, `referenceClosed`, `exact_iff` |
| T07-T09 | `withinR_iff`, `derivableR_iff` |
| T10-T11 | Open expression laws, `listInduction`, `mergeProof`, `sharedCost_value` |
| T12 | `sharedTensor`, `looseTensor`, `input_iff`, `output_iff`, `loose_iff` |
| T13-T14 | `Internal.Regression`, token coverage and transitive checks in `Tests/Axioms.lean` |

The open proof uses symbolic costs and permutations. It needs only the
equations used by the proof, so a general arithmetic library and a
translation of every R12 function remain separate work.

## T01. Fix the interfaces

**Checked.** [Tensor-proof interfaces](tensor-interface.md) fix the
internal-data, internal-proof and Lean-adequacy products. Internal closed
theorems use R free mode; SL mode remains encoded data. The primary proof
representation is a finite annotated tree with explicit side evidence,
rule-node height and no implicit exchange. The existing Lean proofs remain
the comparison target.

Keep these three products separate. Suggested modules go under
`logic/Logic/Reasoning/`. Create them as the work proceeds.

| Product | Suggested location | Allowed dependencies |
| --- | --- | --- |
| Data and definitions in R | `Specification/Propositional/` | The R calculus and admissible declarations |
| A closed R proof about those definitions | `Specification/Propositional/SharedTensor.lean` | R proof constructors and previously derived R lemmas |
| Lean representation and correspondence theorems | `Adequacy/Propositional/` | Both presentations and R soundness as required |

Read these short reference files, in order.

1. [Syntax and reuse](../logic/Logic/Syntax.lean) and [the two modes](../logic/Logic/Derivation.lean).
2. [Proof trees](../logic/Logic/Certificate/CutElimination/Proof.lean).
   These include side conditions in Lean `Prop`. Encode their content
   explicitly in the R representation.
3. [Height and sharing](../logic/Logic/Certificate/CutElimination/Height.lean).
   Search for `Within`, `within_iff`, `mergeCopies`, `Within.sharedTensor`
   and `exchangeCost`. The helper `mergeCopies` is private.

R13 selects annotated finite trees. The steps below give that route.
The checked trial covers identity, exchange and tensor right, with an
executable local checker and an independent positive height comparison.
The relation is not selected as the primary representation. Write
`HoldsR(P)` below for a closed R derivation of `P` over the checked
theory. Specify its own proof mode. Free R mode must still be able to
describe SL full mode.

## T02. Encode the data

**T02 data, append/length, selection and partition projections checked.**
`Logic.Reasoning.Specification.Propositional.Data` supplies typed `ModeCode`,
natural-number atom labels, `FormulaCode` with all nine formula
constructors, lists as contexts, explicit unique `Symbol` tags and the
four-sort internal signature. Its intended carriers are `ModeCode`, `Nat`,
`FormulaCode` and `ContextCode`. Quotation functions and
`eval_quoteMode`, `eval_quoteLabel`, `eval_quoteFormula` and
`eval_quoteContext` evaluate every quoted value in the intended model.
The injectivity laws cover every quoting function, and
`every_carrier_value_represented` proves that every value in each carrier
is denoted by a closed term. Constructors are intrinsically typed, so the
data module contains no malformed formula or context code.
`appendContext`, length, `Occurs` and `Reusable` are Lean operations or predicates on the codes. The signature
in `Data.lean` has constructor symbols and an empty relation type.
`checkReusable_eq_true_iff` and the five regression contexts check the
Lean classification. Only `[!p,!p]` is reusable among those examples.

**T02 operations.** The shared signature includes checked append,
length, selection and partition definitions. `contextFamily` has ten
entries with a shared realization. `evidenceFamily` extends it to 16
entries with the shared realization `evidenceJoint`. Membership and
exact selection have internal R
formulas. The R19 program now checks outer bang and reuse.
All five classification tests below are in the regression suite.

1. Give R data constructors for `Mode`, atom labels, all formula
   constructors and finite contexts. Give each constructor a unique tag
   even when its fields have the same sorts as another constructor.
2. Use lists as representatives for proof height. Define `++`, length,
   membership, outer bang recognition and `Reusable`. Keep `D` marked.
   The theorem requires `Reusable(D)`. It does not restrict private
   assumptions in `G1` and `G2` to unboxed formulas.
3. Define `quote` from Lean data to closed R terms. Prove structural
   equations, evaluation in the intended model, injectivity and
   representation of every intended value. If the encoding permits
   malformed codes, give a checked well-formedness predicate and include
   it in every relevant statement.
4. Test `[p,p]`, `[p ** p]`, `[!p,!p]`, `[(!p) ** (!p)]` and `[one & p]`.
   Only the third of these is a reusable propositional context.

## T03. Encode permutations with multiplicities

**Checked.** The [permutation proof record](permutation-evidence.md)
gives declaration names and proof boundaries.

| Step | State | Result or exit test |
| --- | --- | --- |
| T03.1 | Checked | Four unary R12 declarations compute endpoints and compare every stored middle. In the intended model `perm` agrees with `List.Perm` |
| T03.2 | Checked under explicit equations | `empty_example`, `Derives.openQuantifiedEquation` and the universally bound `keep_law` |
| [T03.3](permutation-evidence.md#t033-adjacent-swap-and-composition) | Checked | Adjacent swap with a permuted suffix, composition and existential laws, with all equation premises discharged |
| [T03.4](permutation-evidence.md#t034-justify-joint-use-and-inversion) | Checked | One finite family, shared realization, joint soundness, cut elimination, consistency, induction, common prefix/suffix and block rotation |
| [T03a](permutation-evidence.md#t03a-select-one-occurrence) | Checked | Exact occurrence selection, membership equivalence, length, residual permutation, pullback and append decomposition in R |
| [T03b](permutation-evidence.md#t03b-recover-ordered-partitions) | Checked | Ordered partition introduction and elimination, with `permSplitPartFree` recovering both ordered outputs from a permutation |

The two endpoint arguments occur in ordinary equality tests. No new
recursive function matching multiple inputs or primitive indexed relation
is needed to express validity. `Consumer` keeps its premises visible.
A proof with those premises cannot be counted as `HoldsR` without a
checked way to discharge them.

Before T03 read [Gray and Nadathur, Sections 3 and 4](https://arxiv.org/pdf/2407.06625#page=5).
They add a multiset union constructor to their context syntax. In
Gnosis, start with the current lists, ordinary append and explicit
permutation evidence. Retain concrete representatives for height
comparisons. The tasks below are proposed proofs in R.

Use the existing `Witness` constructors. `swap` exchanges two entries
and allows a permutation of the tail. `trans` checks the annotated middle
against both children.

1. Use `Perm(X,Y)` defined by existence of valid evidence. Define
   `Split(G,G1,G2)` as `Perm(G,G1 ++ G2)`.
2. Preserve the checked Lean correspondence with `List.Perm` in both
   directions, including repeated occurrences.
3. In R derive reflexivity, symmetry, transitivity, common-prefix
   and common-suffix transport. Then derive permutation of adjacent
   blocks and movement of a selected occurrence past a block. Prove
   length preservation for the empty case of T03b.
4. Prove in R that `Reusable(a :: D)` gives an outer bang witness for
   `a` and `Reusable(D)`. The induction in T11 needs both conclusions.

**Failure test.** `Split([p,p],[p],[p])` succeeds. The same split from
`[p]` fails. Membership in both directions cannot establish permutation.

Reflexivity, symmetry, transitivity, common-prefix transport,
common-suffix transport and block rotation are checked in
`ContextJoint.lean`. Movement of a selected occurrence uses the checked
T03a relation in `EvidenceSelection.lean`.

### T03a. Select one occurrence

**Checked.** `EvidenceFormulas.lean` defines the selection formula from
the generated selection evidence and three total projection functions.
`EvidenceSelection.lean` proves its constructive, membership, length,
permutation, pullback and append laws. The family is finite and indexed
by `Fin 16`. It uses terminating definitions and generated-data induction
without adding a primitive inductive relation to R. Selection retains
the selected occurrence and complete residual context rather than only
an unordered membership fact.

Define `Select(a,X,R)` by a position in `X` whose entry is `a`.
Removing it leaves `R` in the original order. Use finite evidence
with a head case and a step past an untouched head. Prove the following
in R, with all free variables universally bound.

```text
Member(a,X) iff exists R. Select(a,X,R)
Select(a,X,R) -> length(X) = length(R) + 1
Select(a,X,R) -> Perm(X,a :: R)
Perm(X,Y) -> Select(a,Y,S) ->
  exists R. Select(a,X,R) and Perm(R,S)
```

Induct on permutation evidence for the last theorem. Compose the
residual permutations in the transitive case. Derive transport of
membership both ways. For selection from `X ++ Y`, prove the selected
position belongs to one side and give the entire remaining list.

Consult the checked [Focus operations](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/Focus.lean)
for `Focus.front`, `Focus.length`, `Focus.split` and
`Permutation.pullback`. They act on typed Lean evidence. Use them to
guide the proofs and later compare evidence in Lean. Keep this import
out of the R theory. `Focus.split` locates a single marked position in
an append. T03b must account for every position.

**Test.** In `[p,q,p]` selecting the first or last `p` leaves `[q,p]`
or `[p,q]`. Carry the position when a later operation needs that exact
occurrence. Existential selection alone does not identify it uniquely.

### T03b. Recover ordered partitions

**Checked.** `EvidenceFormulas.lean` defines the ordered-partition formula
from generated partition evidence and three total projection functions.
`EvidenceSelection.lean` supplies `splitPart`, `splitPartIntro`,
`splitPartElim` and `permSplitPartFree`. The last theorem recovers two
ordered outputs whose permutations match the requested outputs. The
positive and negative regressions include repeats, empty outputs,
unordered splits and missing occurrences.

Define `Part(L,U,V)` by routing each head of `L` to the head of
exactly one output, starting with three empty lists. Each output
preserves its own relative order. Check the following two directions,
adapted from [Section 4.3](https://arxiv.org/pdf/2407.06625#page=7).

```text
Part(L,U,V) -> Perm(L,U ++ V)
Perm(L,X ++ Y) ->
  exists U V. Part(L,U,V) and Perm(X,U) and Perm(Y,V)
```

1. Induct on the routing evidence for the first direction. Moving a
   head to the right output requires passing the left prefix.
2. For the converse induct on `L`, generalizing `X,Y`. In the empty
   case use lengths. In the cons case transport selection of the head
   into `X ++ Y` by T03a. Split that selection across the append,
   recurse on the tail and the two residual sides, then restore the
   head on the selected side. Use symmetry where needed.
3. Test `L = [p,q,r]`, `X = [r,p]`, `Y = [q]` for distinct atoms.
   `Split(L,X,Y)` holds while `Part(L,X,Y)` fails. The ordered
   witnesses are `[p,r]` and `[q]`. Also test repeated entries,
   either empty output and a missing occurrence.

A permutation used to prove a context property is side evidence.
Reordering a sequent in a bounded SL proof still requires an explicit
exchange. Retain T08's height test and T11's exchange budget.

## T04. Define local proof checks and height

**Partial.** [ProofCheck](../logic/Logic/Reasoning/Specification/Propositional/ProofCheck/)
defines identity, exchange, tensor right and a malformed case. Its 28
operations have a joint realization, soundness, cut elimination and
consistency. `Formulas.lean` defines `valid`, `heightAt`, `atMost`, `bound`
and `withinR`. The verdict alone is insufficient. Validity also matches
mode, context and conclusion. `Laws.lean` derives identity and tensor
verdict equations and all three height equations in R. Regressions
exercise concrete model instances, including a malformed child.

**Witness bounds checked.** [Bounds.lean](../logic/Logic/Reasoning/Specification/Propositional/ProofCheck/Bounds.lean)
derives reflexivity of the label, mode, formula and context comparisons
by one R induction. The atom case uses label reflexivity and the cons
case uses both the head and tail hypotheses. `labelAddZero` uses a
second induction. `boundIntro` and `exactBound` introduce the tree and
slack witnesses. `identityBound` works for arbitrary open formulas and
either mode. `tensorBound` uses two valid child trees with exact heights
i and j and gives the ordered concatenation at 1 + max(i,j).
`tensorChildren` derives both child verdicts from one successful parent
check. `malformedClash` rules out a malformed child on either side.

The T04 results are introduction lemmas from supplied trees. T05 uses
one new relational program to cover all tags. The old signatures stay
separate. See the [transfer boundary](propositional-bridge.md#earlier-generated-data).

Use a finite tree whose nodes record the claimed sequent, rule tag,
children and side data. Check exact child claims and number of premises.
Give exchange explicit evidence. A recursive computation may return the
claim, validity and height together. Reject malformed tags and invalid
children even when the root claim is correct.

```text
height(leaf)       = 1
height(unary p)    = height(p) + 1
height(binary p q) = max(height(p),height(q)) + 1

Bound(m,n,H,C) = exists t. Valid(m,H,C,t) and height(t) <= n
WithinR(m,n,G,D,C) = Bound(m,n,G ++ D,C)
```

The validity and height definitions must be admitted in R. Lean
evaluation on concrete inputs alone does not provide these definitions.
Keep height separate from the size of side evidence. A proof of a
permutation is a side condition of one exchange.

Start with identity and tensor right. Derive their `Bound` introduction
lemmas in R from actual witnesses. Confirm that invalid children cannot
be hidden behind a valid root. Mark this as a partial grammar until T05.

## T05. Complete all 21 propositional rules

For each row, add local checks, prove the equations for their evaluation
and supply one success and one failing local check. Use the exact list
order from the reference. Never silently insert an exchange.

| Step | Rule tags | Test |
| --- | --- | --- |
| T05a | `id`, `exchange`, `oneR`, `oneL` | Identity on a singleton, empty unit right, a valid permutation and a dropped occurrence |
| T05b | `tensorR`, `tensorL`, `lolliR`, `lolliL` | Concatenate the precise contexts and check the head discharged by each rule |
| T05c | `withR`, `withL1`, `withL2`, `plusR1`, `plusR2`, `plusL` | Share identical contexts in additive branches. Reject a branch split valid only for tensor |
| T05d | `topR`, `zeroL` | Permit arbitrary context for top and require a displayed zero for zero left |
| T05e | `promote`, `derelict`, `weaken`, `contract` | Promotion checks every assumption. Weakening and contraction require the boxed head |
| T05f | `cut` | Full mode only. Match the intermediate formula and retain both remaining contexts |

For T05f give the identical node in both modes. A failed free-mode
node says nothing about other proofs of the same sequent.

## T06. Relate the data model to the reference trees

In Lean, interpret all data and recursive equations in one concrete
standard model of R. Prove that each valid model tree determines a
reference `Proof m H C` of the same height. Induct on the actual tree
and use T03 for exchange. Conversely encode each reference proof with
valid side witnesses and equal height. Keep propositional side evidence
in `Prop` when necessary. A proof of existence does not provide an
executable encoder. Do not use choice to claim computation.

Recheck every rule in T05 against both directions, including mode,
the order of hypotheses and the height of explicit exchange.

## T07. Prove that R cannot certify a spurious bound

Target in Lean, with all arguments universally quantified and quotation
abbreviated by `q`.

```text
HoldsR(WithinR(q(m),q(n),q(G),q(D),q(A)))
    -> Within m n (G ++ D) A
```

Apply soundness of R to the concrete model. Interpret the existential
witness by a finite tree. Use T06 and standard natural number order.
An unconstrained model assigning truth to `WithinR` proves nothing.
No SL cut, SL completeness or assumed reflection principle is needed.

## T08. Prove that R can certify every real bound

Prove the converse in Lean. Start from a reference witness. Construct
an actual R proof of the encoded local checks and height inequality
by induction, using defining equations on closed constructor terms.
Supply explicit witnesses for exchange and the existential over trees.
Treat ordinary arithmetic comparisons inside R. A true comparison in
the model alone supplies no R proof.

Combine T07 and T08 for every `m,n,G,D,A`. In particular test both
representatives from `exchangeCost` at height 2. Derivability can be
permutation invariant while this bounded judgment is order sensitive.

## T09. Erase the bound correctly

1. Define `DerivableR(m,G,D,A)` in R by existential quantification over
   `n`. Instantiate with any known bound for the easy direction.
2. For the reverse direction apply R soundness in the model with
   standard natural numbers. Obtain a number and a valid model tree,
   then use T06. Do not move an existential outside `HoldsR` by fiat.
3. Use the checked `within_iff` and T08 for the reverse construction.
   Conclude correspondence to `Logic.Derives m (G ++ D) A` for each
   mode. This step proves a statement in Lean.

## T10. Build the internal proof library

From here through T12 all target theorems are **derivations inside R**.
Represent unknowns by bound variables. Lean may construct the proof
object. An implication between Lean propositions about R provability
cannot replace the required R formula.

1. Derive order reflexivity, transitivity, successor monotonicity, both
   projections into maximum, and the needed addition and length laws.
2. Derive monotonicity of `Bound` in its height by retaining the same tree.
3. Derive exchange at cost one, contraction of two equal boxed heads at
   cost one and tensor right at cost one over maximum. Build the new
   proof tree from the existential witnesses and the T05 equations.
4. Test two copies of the same boxed formula already present in `D`.
   The output still needs both copies.

### T10a. Lift a context predicate

**Partial, checked during [R18](reasoning-binders.md#context-predicates).**
[LiftPredicate.lean](../logic/Logic/Reasoning/Specification/Propositional/LiftPredicate.lean)
proves `liftPerm`, two-member transport to one witness and
`liftOrderedLaw`. The last proof derives step 3 from the premise of
step 2 for any one-slot R formula of the T03 signature. Supply the
particular list theorem and the reuse tests below. The six projections
are now covered by `evidenceJoint`.

First work with a fixed list predicate `P`. The notation below is
a recipe for declarations. It assumes no quantifier over R predicates.

```text
LiftP(G) = exists L. Perm(G,L) and P(L)
```

1. Prove `LiftP` respects permutation by composing witnesses. This
   does not imply `P(G)` for a particular order. For a membership
   lemma about `P`, move the premise memberships to `L`, invoke
   the list lemma, then transport resulting memberships back.
2. Prove the list theorem `P(L) -> Part(L,U,V) -> P(U) and P(V)` for
   this particular predicate. A permutation invariant predicate can
   still fail this test. A two-element list has even length, while
   splitting it into two singletons gives odd lengths.
3. From `LiftP(G)` and `Split(G,X,Y)` derive `Perm(L,X ++ Y)`.
   Use T03b, apply the list theorem and package `LiftP(X)` and
   `LiftP(Y)`. Do not require that the supplied split is ordered.
4. Instantiate the recipe with the propositional `Reusable` test.
   Prove its lift equivalent to the original. Derive the two branch
   facts and test both with repeated boxed assumptions. This theorem
   concerns a partition. T11 still needs explicit contraction to
   share a reusable zone.

### T10b. Test a binding invariant

As a separate R example use a list of bindings `bind(k,t)` with a
constructor test for keys and a requirement that each new key is
absent from the tail. Prove that every member is a binding, that
a key determines its type, and that the list predicate survives
ordered partition. Lift all three results by T10a. Use small key
and type codes here. The nominal version belongs to Q06.

Test the reverse direction. `[bind(x,s)]` and `[bind(x,t)]` pass
separately, but their union violates unique keys even when `s = t`.
Prove the join theorem only with disjoint key sets for this example.
Never impose distinct keys on arbitrary SL formulas. Neither
`Split` nor ordinary membership makes an ownership claim.

These tests concern [binding contexts](https://arxiv.org/pdf/2407.06625#page=6).
Keep their proofs separate from the tensor bound, which applies to
arbitrary contexts with the original reuse and split premises.

## T11. Derive the generalized merge lemma

The useful induction invariant is stronger than the final use. Prove
the following implication in R with all variables universally bound.

```text
Reusable(D) ->
Bound(m,n,H,C) ->
Perm(H,D ++ D ++ X) ->
Perm(D ++ X,K) ->
Bound(m,n + 2 * length(D) + 1,K,C)
```

1. Induct on `D` with `n,H,X,K` generalized. The accumulator `X` grows
   while the duplicated prefix shrinks. Fixing it too early breaks the
   induction hypothesis.
2. Empty case. Compose the permutations and spend one exchange to `K`.
3. Cons case. From reuse get `a = !b` and reuse of the tail `E`.
   Compose the input permutation with movement of the second `a` to
   the front. Spend one exchange to `a :: a :: (E ++ E ++ X)`.
4. Contract once to `a :: (E ++ E ++ X)`. Apply the induction hypothesis
   on `E` at height `n + 2` with accumulator `a :: X`. Supply permutations
   to move the surviving `a` into the accumulator and then to the target.
5. Prove the height equation
   `(n + 2) + 2 * length(E) + 1 = n + 2 * length(a :: E) + 1`.
   Do not perform a separate exchange to restore order at each step.

## T12. Close shared tensor

1. Assume the four premises of the [target formula](roadmap-reasoning.md#target-and-boundaries).
   Apply tensor right once at height `max(i,j) + 1`. Its context is
   `(G1 ++ D) ++ (G2 ++ D)`.
2. Use T03 to establish that this permutes to `D ++ D ++ (G1 ++ G2)`.
   From `Split(G,G1,G2)` obtain the output permutation
   `Perm(D ++ (G1 ++ G2),G ++ D)`.
3. Apply T11, then derive the arithmetic equality giving exactly
   `max(i,j) + 2 * length(D) + 2`. Discharge assumptions and universally
   quantify all nine variables. The theorem has no free hypotheses.
4. Derive the unbounded theorem by eliminating two internal existential
   heights and introducing the output height. Preserve the same SL mode.

## T13. Check the boundary

1. `[p] ; [] |- p` succeeds at height 1 and fails at height 0.
2. Compare `[!q,p] |- p` and `[p,!q] |- p`. In free mode only the
   first has a proof by height 2.
3. For `[p] ; [!q] |- p ** q` premise bounds 3 and 2 give bound 7.
4. `[p,p] ; [] |- p ** p` has a valid split with equal occurrences.
5. Exclude `[p] ; [] |- p ** p` and `[p] ; [] |- one` by the
   [countermodels](../logic/Logic/Countermodels.lean) and correspondence.
6. `[] ; [!p] |- p ** p` permits sharing. Reject `[] ; [one & p]`
   as a well-formed reusable zone.
7. For `A & B` right introduction both premises need the same context.

Test a wrong certificate by checker rejection when available. To assert
underivability of a sequent, supply a theorem excluding every proof.
Do not infer negation inside R from an external failure of provability.

## T14. Exit review

- Record the bounded and unbounded equivalences in both modes and the
  closed internal T12 derivation as separate declarations.
- Audit the internal proof transitively. It may depend on R rules and
  data theory lemmas. Exclude SL reference theorems, R soundness,
  correspondence and any external cut result from the internal proof.
- Keep the soundness direction of adequacy independent of the internal
  sharing theorem. Preserve earlier regression tests and dependency bounds.
- Run the [build and audit loop](roadmap.md#build-and-audit-loop).
  Update the checklist with the checked names. Continue with Q01 only
  after both the uniform theorem and both correspondence directions work.
