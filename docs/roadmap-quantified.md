# Milestone 4. Extend correspondence to the quantified core

**T14 is checked.** The [indexed replay adapter](indexed-replay.md)
now quotes complete claims, mixed histories and typed evidence in R.
It decodes independent natural-number streams at a supplied signature.
Every rule is covered by direct SL replay and by the R obligations
left after typed decoding. `reusableInR` is an independent R definition
and equivalence for arbitrary quoted indexed contexts.

**Q09 correspondence checked.** [Full correspondence](indexed-replay.md#full-correspondence)
covers all 37 constructors, both proof modes, arbitrary mixed histories
and any supplied signature. The finite declaration selection is in Lean.
R binds the entire proof witness internally. [R token coverage](indexed-replay.md#checking-r-evidence-for-the-sequent-alone)
now holds without a submitted SL proof. Closed R binder proofs and
external transfers of cut and the two model results are checked separately.

**Q03 type formation checked.** [Finite arity tables](indexed-replay.md#forming-types-against-a-supplied-signature)
suffice for each individual SL type. A single finite table cannot
represent every possible arity function for all future type queries.

**G1 checked.** G1's local `Lookup`, `Terms` and `Action` bridges and
raw `Indexed.Traversal` now prove agreement with typed formula
substitution, typed predicate renaming and typed predicate replacement.
Substitution covers every formula constructor, both binder forms and
all fixed leaves. Renaming has output uniqueness and an exact iff.
Replacement covers formal-argument opening, capture movement beneath
term binders, lifting beneath predicate binders and single-predicate
instantiation. It also has output uniqueness and an exact iff.

**Remaining work.** Q10 has external transfer for the existing checked
single and family encodings. Internal recognition of source positivity,
native elaboration in R, height-aware quantified inversion (Q02) and the
binding invariant (Q06a) are separate tasks. Use the sections below as
regression criteria for the completed rules.

## Reference and evidence

Use the following files in
[Binding.Quantified](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/).

- `Derivation.lean` fixes the reference judgment and exact premises.
- `Context.lean`, `InstanceEquality.lean` and `HistoryFacts.lean`
  specify side conditions. Read `Transport.lean` for derivation actions.
- `Certificate/Tree.lean`, `Certificate/Check.lean` and
  `Certificate/Complete.lean` define typed evidence, soundness and
  coverage. They suggest a route for representing proof side conditions
  by finite data. Read only the relevant constructors on each pass.
- `Induction/` contains derived encodings. Its rules do not add
  constructors to `Derives`.

### Per-feature check

1. Add data and checked operations for the new syntax. Specify well-formed
   codes including the signature, history, context and mode.
2. Prove quotation and evaluation agree. Establish scope, substitution
   and transport laws before proving inference rules that use them.
3. For each rule check every premise and side condition. Give a valid
   example and a near miss with exactly one broken requirement.
4. Prove both directions between the represented evidence and the
   reference. With the tree route, align the encoded validator with
   typed `Tree.check`. Use `Tree.sound` and `accepted_iff` at the matching
   indices. Show how valid checks receive R proofs on quoted inputs.
5. State the covered fragment precisely. While some rules are missing,
   prove inclusion in the full reference and the reverse translation
   for trees using supported tags only. A small conclusion can have a
   proof using a large intermediate cut formula.
6. Update the table and [audit](roadmap.md#build-and-audit-loop).
   If a new R primitive proves necessary, return to R05-R09 and check
   the data extensions and checker again. Keep the independent SL
   calculus and its proofs intact.

## Q01. Fix the target and representation

**Checked representation.** Keep the possibly infinite signature as
an explicit parameter. `claimRoundTrip` preserves the permission list,
mode, both scopes, the ordered history and the whole sequent. The
existing witness codecs represent all fixed leaves. The tests include
a lambda referencing an older variable, distinct declaration orders,
a shared generic block and predicate instantiation at a quantified
type. The R tree representation supports literal equality. Further
work is required to justify native raising and binder actions.

Apply the [R18 adoption tests](reasoning-binders.md#adoption-tests).
Compare explicit syntax codes with the separate [R19 judgment](higher-reasoning.md)
on Q03-Q06. Test a typed operation that captures an older variable,
a witness under another binder and a block sharing one name across
resources. If the prototype cannot preserve these, continue with the
explicit route. Record which obligations require a primitive rule.
R19 has its own derivability judgment and checker. The correspondence
below uses explicit syntax codes and has proofs in both directions.

Use the following statement schematically. All indices must be preserved.

```text
for every supported signature S, nominal sort list N,
  mode m, well-formed mixed history h, context g and goal c,

HoldsR(DerivableR(quote(S,N,m,h,g,c))) iff
  Binding.Quantified.Derives m h g c
```

Quantify over open histories, including empty ones. If signature data
are parameters to an R theory rather than internal codes, carry them
on both sides explicitly. Resolve representation of symbol identities,
finite arities, allowed nominal sorts and opaque fixed leaves before
claiming unrestricted coverage. Record any extra restrictions.

Choose one bounded internal proof measure for induction if required.
The target above is unbounded. An extension of the propositional height
formula to quantified trees needs its own proof, especially for side
certificates.

## Q02. Revalidate the propositional cases

The raw equivalences for P1-P5 are checked. The uniform R inversion
lemma with a height parameter remains open.

1. Derive a height-aware inversion lemma inside R for the top rule of
   a selected proof tree. Include exchange and same-goal structural
   cases. Do not assume that a tensor goal must end with tensor right.
2. Reuse the T data definitions where possible. Adapt them to indexed
   formulas, mixed histories, fixed leaves and the new reuse predicate.
   Keep the previous propositional tests unchanged.
3. Revalidate rows P1-P5 below. Account for pure tests when defining
   promotion. The corresponding facts may be represented as data
   before their derivation rules become available.

## Q03. Encode typed terms and histories

The two `Formation.lean` files cover the closed types that index
SL terms, including arbitrary finite constructor arities. Preserve
`formed_iff` on raw inputs and the external signature parameter.
`noUniformTable` rules out encoding arbitrary arity functions once as
tokens. For constants, select identifiers and read their type schemes
from the same supplied signature. Check the number of type arguments,
substitution into each parameter position and the exact output type.
Do not confuse a closed type with an open scheme.

1. Represent types, term variables, functions, application and
   abstraction. Reject wrong domains, malformed arities and escaping
   indices. Distinguish type parameters from term variables.
2. Represent one ordered history of ordinary, predicate and fresh
   declarations. Compute the term and predicate scopes. Both tensor
   children retain the same history.
3. Prove weakening, renaming, substitution, opening and composition
   on encoded terms. Compare to the reference actions on open inputs.
   Check beta/eta conversion using justified evidence. Preserve the
   distinction between conversion and literal syntax equality.

## Q04. Add term quantification

Check row U. For eigenvariables weaken the entire context and the
unaffected conclusion. For witnesses check the term in the original
scope, then instantiate. Test a witness under a binder with an equal
sort and a witness mentioning a variable introduced only in a premise.

## Q05. Add predicate quantification

Check row V. Distinguish formal argument positions from captures in
`K ++ G`. Prove term substitution through a predicate binder, predicate
replacement through a term binder and replacement under another predicate
binder. Test a predicate using a captured variable and a nested binder.
Reject a capture at the wrong position or one outside the history.
Preserve arbitrary permitted formula witnesses. No R quantifier over
all semantic predicates is needed just to encode these SL rules.

## Q06. Add shared generic blocks

Check row N. Extend the history once per block with an allowed fresh
declaration. Use that one identity for every selected body and, in
`blockR`, the opened goal. Transport the remaining assumptions and the
unchanged goal of `blockL`. Test two selected bodies, an empty selected
prefix, a disallowed nominal sort and a branch opening a different name.
Check any support side conditions on transport separately.

### Q06a. Transport binding properties with a fixed history

Adapt [T10b](roadmap-tensor.md#t10b-test-a-binding-invariant) to
`Bindings(h,G)` where `h` is the entire ordered mixed history and
`G` is a collection of binding facts. A key refers to a declaration
in `h`. Prove the following for the admitted binding grammar.

```text
Bindings(h,G) -> Split(G,X,Y) -> Bindings(h,X) and Bindings(h,Y)
```

1. Establish the ordered partition lemma at fixed `h`. Show each
   retained key is still in scope and unique. Use T03b to lift it.
2. Open an allowed generic block once. Show how the old binding facts
   weaken into that extended history. Transport a split through the
   same action on both sides. For any more general action, prove key
   distinctness is preserved or require the relevant injectivity.
3. Reject a proposed transport that collapses two distinct keys.
   Test a name mentioned only on the opposite branch. Absence from
   the local collection cannot justify declaring that name fresh.
   Do not permute `h`, create a fresh identity per occurrence, or
   change the criteria for SL reuse.

For a definition where removing a row can invalidate a dependent row,
prove an appropriate closure condition first. For example, a row
requiring its parent binding in the same collection can lose that
parent under a split. This blocks the unrestricted lemma for that
definition. It does not invalidate the split itself.

## Q07. Add pure facts and rewriting

1. Row F1. Encode history-generated equality and freshness certificates.
   Check the residual unit proof required by `factR`. Derive structural
   permissions only for the specified pure formulas and boxes.
2. Row F2. Encode positions in a finite prefix of pure facts. Check
   equality reasoning, legal history transport and contradiction.
   Reject a contradiction witness that uses an unrelated linear fact.
3. Row F3. Check a common formula body, matching captures, the two
   substitutions and one justified equality for each argument.
   Preserve every occurrence after the pure prefix.
4. Repeat the promotion and shared tensor tests with pure facts,
   duplicated boxes and a nonreusable predicate. See
   [assumed facts](quantified-assumed-facts.md) and
   [equality](quantified-equality.md).

## Q08. Check the rule inventory

Use the same inventory for the standalone decoder in milestone 5a.
Track representation and external replay separately. Fill cells with
checked declaration names or links when proved.

The internal column tracks a derivation over raw indices.
All rows use `Sequents.raw_iff`, `checkTree_iff` and `derives_iff` in
[Sequents.lean](../logic/Logic/Reasoning/Adequacy/Quantified/Sequents.lean).
Every row also has the separate `obligations_iff` result for typed inputs.
The external column refers to `check_iff` and `coverage` in
[Replay.lean](../logic/Logic/Reasoning/Adequacy/Quantified/Replay.lean).
The signature must be supplied. The [file command](indexed-replay.md#quantified-files)
supports signatures given by finite prefixes with fixed defaults.

| Row | Exact reference constructors | Count | Internal indices | Token replay |
| --- | --- | ---: | --- | --- |
| P1 | `id`, `exchange`, `oneR`, `oneL` | 4 | checked | checked |
| P2 | `tensorR`, `tensorL`, `lolliR`, `lolliL` | 4 | checked | checked |
| P3 | `withR`, `withL1`, `withL2`, `plusR1`, `plusR2`, `plusL`, `topR`, `zeroL` | 8 | checked | checked |
| P4 | `promote`, `derelict`, `weaken`, `contract` | 4 | checked | checked |
| P5 | `cut` | 1 | checked | checked |
| U | `allR`, `allL`, `exR`, `exL` | 4 | checked | checked |
| V | `allPredR`, `allPredL`, `exPredR`, `exPredL` | 4 | checked | checked |
| N | `blockR`, `blockL` | 2 | checked | checked |
| F1 | `factR`, `factL`, `contractFact` | 3 | checked | checked |
| F2 | `facts`, `absurdFacts` | 2 | checked | checked |
| F3 | `rewrite` | 1 | checked | checked |

Check the inventory against the Lean inductive type by exhaustive
cases. Verify P5 only in full mode and give a rejection test in free
mode. A row count alone is insufficient. Recheck that the well-formed
encodings cover every constructor's legitimate witnesses.

## Q09. Establish correspondence and demonstrate reuse

**Checked.** See [the theorem and its quantifier boundary](indexed-replay.md#full-correspondence).
The following criteria describe the proof and the transfer tests.

1. Prove the two Q01 directions over all supported inputs in both modes.
   The forward implication must exclude spurious internal proofs.
   The converse constructs actual R proofs. Cover internal existentials
   over proof data as in T09.
2. Prove the [external cut corollary](two-level-logic.md#what-we-can-reuse)
   via correspondence, the existing quantified cut theorem, then
   correspondence back. Record separately the external soundness and
   algebraic results transferred for the exact existing model class.
3. Prove a uniform theorem inside R involving an extended binder.
   A first test is universal introduction for any well-formed weakened
   context. Follow with a shared generic block. Include a case where
   dropping a weakening or using two fresh names would be invalid.
4. Keep claims about proof existence, computation, heights, models
   and internal theorems distinct. No transfer implies a new
   representation theorem for arbitrary resource models.

## Q10. Cover derived definitions

**Core transfer checked.** [Derived](../logic/Logic/Reasoning/Adequacy/Quantified/Derived.lean)
covers single operators and heterogeneous compiled families, including
the existing source elaboration via `source_iff`. Keep the signed
admission check explicit. An internal R implementation of source
admission and compilation would require separate proofs.

1. Represent a single [signed positive operator](quantified-induction.md).
   Check admissibility and the exact returned formula. Test one accepted
   body and one rejected negative occurrence.
2. Extend to [heterogeneous families](quantified-families.md), nesting
   and outer capture. Check constructor, unfolding and induction use the
   right invariants and the encoded formulas.
3. Connect [positivity checks](quantified-positivity-checking.md) and
   [source elaboration](signed-source-elaboration.md). Preserve accepted
   and rejected domains. Do not assume every syntax tree has a valid
   recursive meaning.
4. Replay the resulting core proofs. Keep source translation and semantic
   agreement separate. Derived induction is a theory of the core.
   It adds no extra primitive rule tag.

**Exit.** Record the Q01 theorem, its scope, derived-definition results,
the internal binder theorem and audits in the [roadmap](roadmap.md).
Report unsupported signature, theory or witness cases if any. Direct
external replay can advance independently of this milestone.
