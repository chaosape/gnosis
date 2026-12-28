# Permutation evidence in R

**T03.3, T03.4, T03a and T03b have checked derivations.** The
[evidence model](../logic/Logic/Reasoning/Specification/Propositional/EvidenceModel.lean)
realizes all 16 operations on the same generated trees. Common-prefix and common-suffix
transport, block rotation, exact occurrence selection and ordered
partitions are checked inside R. Selection retains the occurrence and
its complete residual context. Partitions retain both ordered outputs.

The files below live in
[Specification/Propositional](../logic/Logic/Reasoning/Specification/Propositional/).
The first group provides Lean reference results. The later groups include
actual R formulas and proofs with precise premises.

## Checked evidence and operations

`Logic.Reasoning.Specification.Propositional.PermutationWitness` defines
finite evidence with four constructors: empty, common head, adjacent swap
and transitive composition. A transitive node stores its displayed middle
context. `Witness.check` checks both children against that context.

The principal checked results are:

- `Witness.check_sound` maps accepted evidence to `List.Perm`.
- `Witness.exists_check_of_perm` constructs finite evidence for every
  `List.Perm`. Its proof stays in `Prop` and does not extract executable
  data from a proof.
- `Witness.perm_iff_exists_check` proves the two directions together.
- `repeatedWitness_is_valid` and `repeatedWitness_is_permutation` retain
  repeated occurrences.
- `equalEntryWitness_is_valid` distinguishes two positions that display
  the same formula code.
- `no_false_singleton_witness` rejects evidence from `[p]` to `[q]`.

`Logic.Reasoning.Specification.Propositional.Selection` adds:

- `Select` for removing one displayed position while preserving the rest.
- `Part` for routing every input position to exactly one of two ordered
  outputs.
- `select_iff_member`, `Select.length` and `Select.perm`.
- `perm_pullback_selection`, which transports a selected occurrence
  backward through a permutation and returns a permutation of residuals.
- `select_append`, which locates selection on one side of an append.
- `Part.perm`, which maps every ordered partition to a permutation of the
  appended outputs.
- `perm_to_part`, which recovers an ordered partition from any permutation
  of an appended context.
- `split_does_not_imply_ordered_partition`, which checks that the unordered
  split of `[p,q,r]` into `[r,p]` and `[q]` has no ordered partition
  witness with those outputs.

The repository tests construct first and last selections from repeated
occurrences, retain repeated entries in ordered outputs, and cover empty
ordered outputs.

## T03.1. Compute the endpoints from the evidence

**Checked.** [PermutationFold.lean](../logic/Logic/Reasoning/Specification/Propositional/PermutationFold.lean)
recurses on the finite witness alone. The external contexts occur only
in the final equality tests. The R formula has the following shape.

```text
Valid(w,xs,ys) =
  source(w) = xs and target(w) = ys and actual(w) = expected(w)

Perm(xs,ys) = exists w. Valid(w,xs,ys)
```

`source` and `target` compute the endpoints. The other two functions
return trees of comparisons. Empty gives two leaves. Common head and
swap pass along both child trees. For `trans(m,p,q)` use

```text
actual   = branch(target(p), source(q), actual(p),   actual(q))
expected = branch(m,         m,         expected(p), expected(q))
```

Both children must agree with the *stored* middle. Just checking the
outer endpoints accepts a bad composition. Comparing the children only
to each other also misses an incorrect annotation. Nested comparisons
survive because a branch contains both child trees.

`matches_trans` proves the exact decomposition in Lean.
`check_iff_matches` proves pointwise agreement with `Witness.check`
for every witness and both endpoints, with decidable item equality.
`perm_iff_exists_matches` gives both directions for `List.Perm`.
The R formula itself needs only object equality.

[PermutationTheory.lean](../logic/Logic/Reasoning/Specification/Propositional/PermutationTheory.lean)
includes the T02 constructors and adds two data sorts and four unary
functions. The shared rank puts constructors at 0, endpoints at 1 and
comparison trees at 2. `checked` proves R12 admission for each pass,
covering all four witness constructors. `head_disjoint` and `head_unique`
show that the four functions are distinct and use no constructor symbol.
This excludes the [R12 constructor clash](roadmap-reasoning.md#r12-admit-terminating-definitions).
`equation_agrees` verifies
the equation bodies for arbitrary field values in one explicit model.
`valid_iff_check` and `perm_iff` prove the exact meaning of the open
formulas in that model. Injectivity of a Lean tree in this argument
does not give an inversion rule in R.

## T03.2. Apply checked equations in R

**Checked with explicit premises.**
[PermutationReplay.lean](../logic/Logic/Reasoning/Specification/Propositional/PermutationReplay.lean)
defines a `Clause` by a pass and a constructor. Every clause has a free
R12 proof under its own definition (`Clause.derived`). All are true
together in the same model (`Clause.forced`).

```text
Consumer mode cs P = Derives sig mode (cs.map Clause.statement) P
```

`consumer_cut` removes explicit proof composition in that ordinary R
derivation. `consumer_sound` discharges the displayed premises in the
intended model. `consumer_perm` therefore excludes any false concrete
permutation. `perm_intro` is ordinary existential introduction.
`empty_example` proves `Perm([],[])` using the four empty equations.

[EquationOpening.lean](../logic/Logic/Reasoning/Declarations/EquationOpening.lean)
proves `Derives.openQuantifiedEquation` for any signature and scope.
`quantifyEquation` closes the first field first. Instantiate the outer
binders for the tail before supplying the first field. This derives the
simultaneous instance with ordinary universal elimination.

[PermutationKeep.lean](../logic/Logic/Reasoning/Specification/Propositional/PermutationKeep.lean)
uses that lemma for two fields. `keep_equation` derives the four instances
at arbitrary terms. `keep_law` proves the following in free R with only
the four common-head equations. All four inputs are quantified in R.

```text
forall ys xs w a. Valid(w,xs,ys) ->
  Valid(keep(a,w), a :: xs, a :: ys)
```

These results still have a displayed equation context. R12 indexes
`RecursiveDerives` by **one** definition, and core `Derives` cannot
import an R12 proof by composition. Soundness in one model does not
turn these consumers into empty-context theorems. See
[the proof interface](tensor-interface.md#proof-mode-convention).

## T03.3. Adjacent swap and composition

**Checked.** `PermutationKeep`, `PermutationSwap`,
`PermutationTrans` and `PermutationJoint` establish the three
introduction laws under their displayed equation premises. The joint
laws discharge those premises by implication introduction and
elimination; no equation is left as an ambient assumption.

1. In `PermutationSwap.lean` reuse `Available.of_mem`, `Available.lift`,
   `Derives.openQuantifiedEquation`, `subst_call` and `subst_cons`.
   Supply the fields in order `[item,item,witness]`. Derive each
   `swap_equation` and prove the universally quantified consumer

   ```text
   Valid(w,xs,ys) ->
     Valid(swap(a,b,w), a :: b :: xs, b :: a :: ys)
   ```

   The suffix can itself permute. Test a nonidentity suffix and equal
   adjacent entries. Wrong length must fail for any list of clauses.
2. In `PermutationTrans.lean` use `[context,witness,witness]`.
   Derive `Valid(p,xs,m) and Valid(q,m,ys) -> Valid(trans(m,p,q),xs,ys)`.
   Rewrite all four branch fields by equality replacement. Introduction
   needs congruence only. Reject a bad middle under a common head.
3. Lift both laws and `keep_law` from evidence to `Perm` by existential
   elimination and `perm_intro`. Weaken each proof to the union of its
   cited equations. Keep the exact premises visible.
4. Expose each module through `logic/Logic.lean`, add positive and
   negative regressions and enforced axiom and import audits. Run
   `make check`. These steps finish the introduction laws only.

## T03.4. Justify joint use and inversion

**Checked.** `Declarations/JointRecursion.lean` defines a finite
`DefinitionFamily` indexed by `Fin size`. It records checked definitions,
disjoint heads and distinct function symbols. `JointRealization` requires
one `DataRealization` and an `EquationRealization` for every member, with
an explicit common-data proof. The joint judgment has ordinary R rules,
the family equations, generated-data induction and explicit full-mode
composition. `JointDerives.transport`, `rename` and `subst` preserve the
judgment. `JointDerives.soundness` is proved independently of any
object proof. `JointDerives.substituteFree` and
`JointDerives.eliminateCuts` turn every full joint proof into a cut-free
joint proof with the same sequent. `JointDerives.consistent` rules out a
closed joint proof of false when a `JointRealization` is supplied.

`Specification/Propositional/PermutationJoint.lean` packages the four
pass definitions and four branch projections. `permutationJoint` is the
shared realization. The projection equations and
`branchProjection_eq`, `branch_left_eq`, `branch_right_eq`,
`branch_actual_eq` and `branch_expected_eq` recover branch fields inside
R. `trans_valid_decompose` recovers both child certificates at the stored
middle. The finite family has eight entries.

`ContextRecursion.lean` adds append and length to the same generated
context sort, using the same helper rank and data description. The
shared family has ten entries with distinct heads. `ContextJoint.lean`
supplies `appendRealization` and `lengthRealization`, proves their data
are `treeData`, and builds `contextJoint`. It therefore provides one
`DataRealization` and one `EquationRealization` for all ten entries.

`JointDerives.induct` is used in the joint theory to prove:

- the equation instances `jointAppendNilAt` and `jointAppendConsAt`;
- `jointContextReflexive`, `jointReflexive` and their arbitrary-scope
  forms `contextReflexiveAt`;
- `contextKeepApply`, `contextSwapApply`, `contextTransApply` and
  `contextSymmetricApply`;
- `jointAppendRightNilAll` and `appendRightNilAt`;
- `jointCommonPrefixAllAt` and `commonPrefixAt`;
- `jointRotateHeadAll`, `rotateHead`, `jointRotateAll` and `rotate`;
- `commonSuffixAt`.

The induction cases use equations from several family members and the
same generated-data interpretation. The common-prefix and common-suffix
laws preserve multiplicity and the displayed order of every occurrence.
`contextFamily.size`, the disjoint-head proofs, `contextJoint` and the
principal joint theorems are covered by the regression and dependency
audits. No internal list-constructor inversion is needed by these checked
laws.

## T03a and T03b. Checked internal selection and partitions

**Checked.** `Specification/Propositional/EvidenceFormulas.lean`
extends the finite family to 16 definitions. The final six total
projection functions return the selected occurrence, source and residual
context for a selection witness, and the source and two ordered outputs
for a partition witness. They use the generated `.selection` and
`.partition` sorts and their constructors. The formulas `select` and
`part` existentially quantify over those generated witnesses and require
the projections to equal the displayed arguments. They do not use
unordered membership to identify an occurrence.

`EvidenceModel.lean` checks each projection against the strict recursive
equations on every constructor and uses uniqueness of the R12 evaluator
to obtain agreement on arbitrary trees. `evidenceJoint` extends the ten
entries of `contextJoint` with these six realizations, all sharing
`treeData`. `evidenceSoundness` and `evidenceConsistency` specialize the
joint metatheorems to this model.

`Specification/Propositional/EvidenceSelection.lean` proves the following
free-mode R results over `evidenceFamily`:

- `selectHere` and `selectThere` construct head and tail selections;
- `selectIffMemberFree`, `selectionLengthFree` and `selectionPermFree`
  relate selection, membership, length and permutation;
- `pullbackPermFree` transports a selected occurrence backward through
  a permutation and retains a permutation of residual contexts;
- `selectionForwardBody`, `selectionForward`,
  `open_selectionForwardBody`, `rename_selectionForward` and
  `selectPermForwardFree` expose and transport selection in the forward
  direction;
- `selectAppendFree` and `selectionAppendAll` decompose a selection in an
  append into an exact selected side and the complete residual context;
- `memberPullbackPerm` and `memberPermForward` transport membership in
  both directions;
- `splitPart`, `splitPartIntro` and `splitPartElim` define and eliminate
  the ordered-partition formula with explicit residual permutations;
- `permSplitPartFree` recovers ordered partition witnesses from every
  permutation of `source` with `left ++ right`.

Selection and partition formulas remain side facts inside R. They do not
insert an exchange into a bounded SL derivation. The Lean `Select` and
`Part` results in `Selection.lean` remain independent comparison targets;
the R proofs do not import them.

## Verification boundary

The audit separates executable checks, data and semantic results from
derivations. It excludes SL dependencies throughout these modules and
enforces standard Lean axiom bounds. The checked R selection and
partition results do not import the Lean results in `Selection.lean`.
No full internal SL checker or tensor adequacy result follows from these
tests.
