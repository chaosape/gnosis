# Structural equality conversion

The [combined inductive kernel](combined-inductive-kernel.md) now implements
actual typed nominal fixed-point rules and proves their soundness, cut
elimination and conservativity. This document records the earlier foundation
and its own checked scope.

The combined higher-order nominal calculus now has a checked structural
conversion theorem for arbitrary derivations. It changes congruent
assumptions and conclusions without using cut admissibility. This closes
the pointwise argument-equality gap in the world-indexed induction
candidates. It does not add inductive formulas to the combined judgment.

## Formula equality and linear contexts

`Equational.FormulaEqual w A B` relates formulas with the same constructors,
using the world's term equality to relate atomic arguments, equality tests
and freshness tests. It compares ordinary binder bodies in an ordinary
world extension and generic binder bodies in one shared fresh extension.
It does not identify `A & B` with `A ** B` or alter resource multiplicity.

Lean checks reflexivity, symmetry, transitivity, transport along legal
world maps, and congruence of arbitrary substitution instances. Formula
size is preserved. `FormulaEqual.derivesBoth` constructs cut-free proofs
of `[A] |- B` and `[B] |- A` together. This simultaneous construction is
needed because implication reverses the direction of its domain.

`ContextEqual` relates each occurrence of two contexts. Its length theorem
makes preservation of multiplicity explicit. The permutation lemma moves
the same occurrences when a derivation uses exchange. Separate lemmas
preserve reusable contexts and extract an entire synchronized generic block.

## Arbitrary-proof conversion

`convertDerivation` states that a derivation can first undergo any legal
world substitution and then change each assumption and its conclusion
by `FormulaEqual` in the target world. It preserves the derivation mode.
`convertCutFree` specializes the theorem to cut-free proofs in one world.

The proof is induction on the original derivation, generalized over its
future target world and world map. Each inference rule is reconstructed:

- Tensor and implication split related contexts at the original resource
  split. Additives preserve their shared contexts.
- Promotion preserves the reusable-context side condition. Only explicit
  exponential rules perform weakening or contraction.
- Ordinary binders lift the world map, or instantiate the target binder
  at the substituted witness.
- Generic rules lift the same fresh declaration for the whole selected
  block, preserving the residual context in that shared world.
- Test-left may change its assumed fact. `congruentAssumption` builds a
  legal map from the original assumed world into the new assumed world,
  deriving the original fact from the new fact and the equality evidence.
- A cut in full mode is reconstructed from the transformed premises.
  Cut-free input has no such constructor, so conversion introduces no cut.

The generalized world map in the induction is essential. Transforming a
test-left premise first and then restarting induction on that transformed
proof would not be justified by structural recursion on the original proof.
No soundness or cut-elimination theorem is used to obtain this conversion.

## Equality-respecting candidates

`Phase.Respectful X` says that provably equal argument substitutions can
replace each other while keeping the world and entire linear resource
context fixed. This is an explicit extra candidate condition, separate
from naturality under legal world maps.

`equalProof I` quantifies over every legal future world and every congruent
formula conclusion there. Quantifying only over equal argument lists would
leave a substitution-composition gap: an arbitrary equal assignment need
not factor through a previously chosen substitution. Formula congruence
is compared after substitution, so no such factorization is required.

Structural conversion proves that `equalProof I` equals the original
cut-free proof predicate. Candidate closure, all connective operations,
ordinary and generic quantifiers, and recursive argument reindexing
preserve respectfulness. `equalityInterpretSubstitution` and
`equalityInterpretBind` check term substitution and predicate composition.
`equalityInterpretEq` proves compatibility with the original interpretation.

`equalityLeast` intersects the pre-fixed equality-respecting candidates.
It is natural, closed, respectful and pre-fixed, and is included in every
eligible pre-fixed candidate. `equalityLeastCandidate` and
`equalityLeastUnfold` establish the candidate and fixed-point arguments
from the explicit `InductionRules` hypothesis. The reflection proof uses
structural conversion to strengthen ordinary proof reflection; it does
not assume the cut theorem that this construction is intended to support.
Empty recursion again supplies concrete rule evidence, using `zero`.

## Exact boundary

These are checked metatheorems about the existing combined calculus and
its candidate interpretation. There is still no general inductive binder
or fold/induction rule constructor in `Equational.Derives`. The next step
is to define that syntax and judgment, extend structural substitution and
conversion through their new rules, and establish both independent
resource soundness and interpretation of every inference rule. Only then
can candidate reflection yield cut elimination for that enlarged calculus.

Dependent nested fixed points, impredicative predicate binding, complete
beta/eta automation and completeness for the combined nominal/inductive
logic remain open. The specification parser remains deferred.

## Verification

The increment contains six modules and 38 regression examples. Regressions
cover implication variance, changed test assumptions, shared generic blocks,
aliased nominal arguments, all positive body operators, substitution,
predicate composition, conditional fixed points, and resource countermodels.
They explicitly reject collapsing or discarding context occurrences and
identifying `one & A` with `!A` by equality conversion.

The audit prints axioms and enforces individual bounds for 87 public
declarations: 35 use no axioms, one uses only `propext`, and 51 use
`propext` and `Quot.sound`. The latter group includes structural conversion,
candidate preservation, substitution/composition and the conditional
fixed-point theorem. No new declaration uses `Classical.choice`.

The transitive proof-dependency check covers all 87 declarations and rejects
any dependency named `cutAdmissible` or `cutElimination`, including through
helper declarations. Congruence now imports derivability directly rather
than importing cut metatheory. Existing users of cut import it explicitly.

Validation: `lake clean`, clean `lake build` (650 jobs), and root
`make check`, with warnings treated as errors. The ASCII check, Lean
regressions, certificate CLI tests, axiom bounds and proof-dependency audit
all pass. No proof holes or project-specific axioms were added.
