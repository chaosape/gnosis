# Tensor-proof interfaces

This record closes T01. It fixes the products and proof-mode convention for
the internal shared tensor theorem. No inference rule or semantic claim is
added by this interface decision.

## Products

The implementation keeps three products separate.

1. **Internal data and definitions.** These live under
   `logic/Logic/Reasoning/Specification/Propositional/`. They may describe
   formulas, modes, contexts, local checks, finite evidence and definitions
   used inside R. They must not import the existing Lean specification-logic
   theorem that is being reproduced.
2. **Internal R proofs.** These live in a separate module such as
   `Specification/Propositional/SharedTensor.lean`. Its theorem is a closed
   derivation in R over the declared internal theory. Lean lemmas about R
   derivability cannot replace this proof object.
3. **Lean adequacy and correspondence.** These live under
   `logic/Logic/Reasoning/Adequacy/Propositional/`. They may import the
   existing Lean specification logic, the internal R presentation and R
   soundness. They prove that the two presentations agree. These modules are
   not dependencies of the internal definition or proof products.

The separation will be enforced by narrow imports and dependency audits.
The future parser is not part of any of these products.

## Proof mode convention

For a closed internal proposition `P`, `HoldsR(P)` requires a free
derivation with no undischarged assumptions in the declared theory.
For the core alone this is

```text
Logic.Reasoning.Derives internalSignature .free [] P
```

Adding a function symbol to that signature leaves its interpretation
unconstrained. A theorem using its defining equations must identify
the checked extension that supplies them. The [joint finite family](permutation-evidence.md#t034-justify-joint-use-and-inversion)
now supplies that extension. Its ten context definitions have distinct
heads and one shared realization. Joint soundness, cut elimination and
consistency are checked, and the common prefix, common suffix and block
rotation derivations are closed in the joint judgment without displayed
equation assumptions. Preserve the empty-assumption requirement in later
statements. New relations still need their own justified definition and
soundness boundary.

Choosing R free mode makes the internal theorem independent of cut and
proof composition in R. SL's full or free proof mode is encoded as a value
of an internal `Mode` sort. It is not the R proof mode. Thus a closed
free-mode R proof may state a theorem about SL full-mode derivability
without adding a cut rule to R.

Any later need for R full mode must be explicit. It does not silently
change the mode of an already checked `HoldsR` theorem.

## Proof representation

The primary representation is a finite annotated tree. A node stores its
claimed mode, context and conclusion, its rule tag, its child trees and
finite side evidence. Its local validity proposition checks exact child
claims and side conditions. Its height counts rule nodes only:

```text
height(leaf)       = 1
height(unary p)    = height(p) + 1
height(binary p q) = max(height(p),height(q)) + 1
```

Permutation evidence is side data and adds no height. Reordering a sequent
still requires an explicit exchange node. A bound does not authorize
implicit exchange.

The independent positive height relation from R13 remains a comparison
relation. It is not the primary internal checker. A semantic existential
witness is not used in place of a displayed finite tree. The complete
propositional grammar is a later T05 obligation; T02 starts by encoding all
formula data and contexts.

## Modes and allowed assumptions

The internal presentation keeps the two SL modes distinct. A cut node is
permitted only for encoded SL full mode. A free-mode tree containing a cut
is locally invalid. This is a check on the encoded mode value, not a change
to the R proof mode.

The reusable context `D` remains separately marked in the final theorem.
`Reusable(D)` is a required premise and is not silently assumed for the
private assumptions of the two linear contexts. In T02, reusable means
that every entry has an outer bang. It does not mean arbitrary reuse.

## Next product

T02 supplies explicit typed data for mode values,
atom labels, every formula constructor and finite contexts, with quotation,
evaluation in the intended model, injectivity and representation laws.
Those declarations are necessary before T04 can admit local proof checks
inside R. T02 context operations and T03 permutation laws still need
internal proofs. See [permutation evidence](permutation-evidence.md).
Exchange remains an explicit proof node.
