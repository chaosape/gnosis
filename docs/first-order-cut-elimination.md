# Executable first-order cut elimination

`Logic.FirstOrder.Certificate.CutElimination` extends executable cut
elimination to the existing typed first-order calculus. It covers all its
multiplicatives, additives, units, exponentials, universal quantifiers and
existential quantifiers. No logical rule or model law changes.

The library accepts existing certificate data, retains the caller's complete
typed sequent, and returns an independently checkable tree with no cut nodes.
There is no new parser, text format or command-line option.

## Interfaces and guarantees

| Operation | Behavior |
| --- | --- |
| `eliminateCuts tree claim accepted` | Eliminate cuts given evidence of acceptance |
| `tryEliminateCuts tree claim` | Check a tree against a typed sequent and eliminate its cuts |
| `eliminateReferenceCuts entries claim` | Check backward references across typed scopes and return a cut-free tree |
| `applyAndEliminateCuts producer consumer G D A C` | Check `G |- A` and `A :: D |- C`, then return cut-free evidence for `G ++ D |- C` |
| `instantiateAndEliminateCuts sigma D A tree` | Check the source sequent, substitute its context and conclusion, and eliminate cuts |
| `applyInstantiated sigma V A D C producer consumer` | Instantiate a saved theorem into the consumer's scope, apply it and eliminate cuts |

For trees and references, success is equivalent to acceptance by the
existing checker for the supplied claim, and rejection is equivalent to its
rejection. Every successful result passes that same checker and has no cuts.
The tree operation leaves accepted cut-free input unchanged, so processing
its output again returns the same tree. This is operational idempotence,
not uniqueness or confluence of cut-free proofs.

The theorem-application operations additionally characterize success in terms
of both input claims. Instantiation takes an intrinsically typed substitution
between ordinary variable contexts. If two source variables receive the same
term, distinct linear assumptions retain their distinct occurrences. The
instantiated context is concatenated with the consumer's remaining context.

Existing `Tree.entries` exports a cut-free tree back to reference data.
The acceptance and cut-absence theorems also cover that export. Resource
validity and validity in the existing indexed algebra model class follow
from the corresponding checked soundness theorems.

## Executable evidence

The `Proof` datatype mirrors `FirstOrder.Derives` in `Type`, retaining the
variable scope, linear context, conclusion and proof mode as indices. Its
quantifier premises carry the larger eigenvariable scope explicitly.
Permutations, reusability and permission to use cut remain proof fields in
`Prop`. `Proof.derivation` erases this structure to the original judgment.
The full/free evidence equivalences characterize exactly the original
provable sequents.

Reconstruction follows the input certificate. A heterogeneous premise table
stores evidence of the exact sequents required by each rule, including their
variable contexts. Reference reconstruction starts from an empty table and
uses the same backward lookups as the checker. A proof in the wrong scope
cannot serve as an eigenvariable premise, even if its formula looks closed.

The cut eliminator performs computation on this evidence and exports ordinary
certificate data. It does not extract runtime witnesses from a
propositional existence theorem or search for a different proof.

## Quantifier reductions and termination

The executable algorithm preserves the invariant of the existing
[first-order cut proof](../logic/Logic/FirstOrder/Cut.lean): a fixed
producer can replace its cut assumption in any typed substitution instance
of a consumer. Restricting that invariant to a fixed variable context would
not support cuts commuting beneath eigenvariable rules.

`substituteDerivation` transports executable evidence under arbitrary typed
substitutions. It lifts the substitution at each binder and substitutes both
the assumptions and conclusion. The quantifier cases use the existing
capture-avoidance and weakening/instantiation cancellation lemmas.

- A principal universal cut instantiates the producer's eigenvariable with
  the consumer's witness, then cuts on the instantiated body.
- A principal existential cut instantiates the consumer's fresh premise
  with the producer's witness, then cuts on that body.
- A commuting cut beneath universal right or existential left raises the
  producer and its substitution into the enlarged variable scope. The
  resulting context is exchanged back to the exact required order.
- Promoted cuts substitute simultaneously for all copies of the cut formula.
  This operation also crosses quantified premises. A checked weakening
  compatibility lemma shows that selecting banged occurrences remains
  coherent after extending the variable scope.

Term substitution preserves formula size, so the principal quantified cuts
strictly reduce the formula-size bound. Other reductions recurse through the
producer or consumer evidence. Lean checks termination of these executable
functions. Formula occurrence selection uses the existing executable typed
formula equality; no noncomputable equality choice is used for branching.

The current first-order signature includes a nullary function symbol at each
sort. As in the existing cut proof, weakening injectivity can use such a term
as a left inverse. Generalizing the signature must preserve or replace that
argument; the implementation does not claim a theorem for arbitrary empty
sort signatures.

## Verification and remaining work

The regressions exercise principal and commuting cuts, nested quantifiers
with different sorts, cuts in open variable scopes, promoted multicut under
quantifiers, nested cuts, retained banged assumptions, and shared references.
Instantiation tests check capture avoidance beneath same-sort and differently
sorted binders and preservation of two assumptions with identical substitution
images. Negative tests cover wrong scopes, wrong eigenvariable sorts,
illegal promotion, forward references and missing resource occurrences.

All 67 new public definitions and theorems have printed axiom reports and
checked dependency bounds. The dependencies are contained in `propext`,
`Classical.choice` and `Quot.sound`, including dependencies already present
in the typed syntax and dependent matchers. There are no project axioms,
proof placeholders, noncomputable implementations or unchecked evaluation
shortcuts. Compiled execution is regression-tested; Lean's compiler and
runtime are not themselves verified by these results.

No proof-size or complexity bound is claimed. Contraction and expanding
shared references can substantially enlarge the output.
The [typed quantified core](quantified-certificates.md#total-executable-cut-elimination)
has its own cut elimination procedure. General cut elimination for the
separate nominal reference and inductive certificate formats remains open.
The specification parser is deferred.

[Evidence](../logic/Logic/FirstOrder/Certificate/CutElimination/Proof.lean),
[substitution](../logic/Logic/FirstOrder/Certificate/CutElimination/Substitution.lean),
[occurrences](../logic/Logic/FirstOrder/Certificate/CutElimination/Occurrence.lean),
[cut reduction](../logic/Logic/FirstOrder/Certificate/CutElimination/Cut.lean),
[reconstruction](../logic/Logic/FirstOrder/Certificate/CutElimination/Reconstruct.lean),
[export](../logic/Logic/FirstOrder/Certificate/CutElimination/Export.lean),
[cut elimination](../logic/Logic/FirstOrder/Certificate/CutElimination/Eliminate.lean),
[references](../logic/Logic/FirstOrder/Certificate/CutElimination/References.lean),
[application](../logic/Logic/FirstOrder/Certificate/CutElimination/Apply.lean),
[instantiation](../logic/Logic/FirstOrder/Certificate/CutElimination/Instantiate.lean),
[semantics](../logic/Logic/FirstOrder/Certificate/CutElimination/Semantics.lean).
