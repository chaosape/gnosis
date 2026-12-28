# Proof certificates

Logic has executable checkers for finite propositional and typed first-order
proof trees and for sequences of rules referring to earlier checked entries.
They cover every rule of their respective calculi, including multiplicatives,
additives, exponentials, exchange and primitive cut. First-order certificates
also cover universal and existential introduction and elimination. They use
ordinary Lean data in Type. The checking functions return Bool or Option and
run without proof search.

A rule records its formulas and contexts. It determines a conclusion and an
ordered list of expected premise sequents. The tree checker verifies each
child, checks that its conclusion matches the corresponding premise, and
checks exchange or promotion side conditions. Exchange compares multisets
with multiplicity. Promotion checks that every assumption has an outer bang.
The accepts function also compares the result against the caller's claim.

The reference checker begins with an empty table. An index addresses a
previous conclusion, newest first. Each entry must pass its local rule
checks using those conclusions. The final conclusion must match the requested
claim. Out-of-range, forward and self references fail. Reusing a proof
reference is permitted. Each use contributes the resource context required
by the inference rule. Thus two uses of a saved proof of `p |- p` can certify
`p, p |- p ** p`.

## Checked guarantees

- Tree and reference acceptance imply derivability and hence cut-free
  derivability in the respective calculus. Tree acceptance has resource
  validity theorems. First-order acceptance also implies validity in every
  term-indexed linear hyperdoctrine.
- Every derivation in either mode has an accepted tree certificate. A
  derivation in free mode has a certificate containing no cut nodes.
  Cut elimination consequently gives existence of a cut-free certificate
  for every provable sequent.
- Executable tree-to-reference export preserves acceptance and the presence
  or absence of cuts. Every derivation has an accepted reference certificate,
  and every provable sequent has a cut-free reference certificate.
- Executable theorem application checks a producer and consumer, matches
  the producer's conclusion against the consumer's displayed assumption,
  and builds a cut node preserving the two resource contexts. Lean proves
  the returned certificate passes the checker.
- Regression proofs cover invalid promotion, changed multiplicities,
  mismatched additive contexts, wrong conclusions and missing premises.
  Universal rejection results for duplication and discarding follow from
  checker soundness and the existing countermodels. Runtime guards exercise
  the compiled evaluator as well as kernel-checked reductions.

The [positive and mutual induction checker](inductive-certificates.md) also
has soundness, certificate completeness and cut-free certificate existence.
It uses the propositional and first-order checkers for its branch obligations.

The [nominal prefix checker](nominal-certificates.md) covers freshness
evidence, goals and focused entailments with checked soundness, completeness
and cut-free certificate existence. Its proof plans support theorem
application and legal history substitution, including through generic binders.

The completeness result is about existence of finite certificates.
[Executable propositional cut elimination](certificate-cut-elimination.md) now
transforms accepted trees and references into accepted cut-free trees using
checked Gentzen reductions. It also supports theorem application with cut elimination.
The [first-order cut eliminator](first-order-cut-elimination.md) additionally
handles quantifiers, typed substitution and theorem application with cut elimination
across variable scopes. The [typed quantified API](quantified-certificates.md#total-executable-cut-elimination)
also provides executable cut elimination. Separate nominal reference and
induction certificate formats still have their own limits.
Certificate completeness supplies no bound on proof size and no terminating proof search
procedure for arbitrary sequents.

## Exporting trees to references

`Tree.entries` emits each subtree before its parent. References use the
newest-first table convention: a child's root index equals the number of
entries subsequently emitted for its later siblings. The compiler handles
different subtree sizes and preserves each premise's position. It emits all
nodes; it does not attempt to merge equal subproofs.

`Tree.entriesRun` proves that an accepted tree's export checks successfully
when appended to any older table. All its references point to entries in the
export itself. `linearizeAccepted` binds this result to the original claimed
sequent. `Tree.entriesHasCut` proves that export preserves the cut flag exactly.
Together with tree-certificate completeness and cut elimination, these give
`referencesComplete`, `existsReferences_iff` and `existsCutFreeReferences`.
These results are checked separately for propositional and first-order
certificates. Export does not eliminate cuts or change the logical rules.

## Typed first-order scopes

A first-order sequent stores its variable context together with its linear
assumptions and conclusion. A rule's formulas and terms are intrinsically
typed in that variable context. Its children are arbitrary certificate trees,
so the checker must validate both their scopes and their sequents.

Universal right checks a premise in the extended variable context with all
side assumptions weakened into that context. Existential left similarly
raises the side assumptions and conclusion and introduces a fresh variable
for the existential body. Universal left and existential right record a typed
witness and check the instantiated formula. These are the existing inference
rules; no new rule or cut case is introduced by certificates.

Finite argument tuples are compared extensionally by enumerating their
indices. A checked injective encoding of typed terms supplies executable
equality, including for terms whose argument tuples are represented by Lean
functions. Formula and sequent equality use it. Regression examples cover all
four quantifier rules, distinct variable indices, extensionally equal argument
tuples, and rejection of an eigenvariable premise supplied from the wrong
scope. First-order reference tables can contain sequents from different
scopes, but only the exact premise scope requested by a rule can be used.

The first-order external decoder now accepts raw finite data and constructs
these typed values after checking their typing constraints. It represents the
current first-order symbol types; polymorphic signatures remain future work.

## ASCII JSON format and command line

Both calculi have external formats for tree and reference certificates.
A document has `version`, `claim` and `proof` fields. Version 1
uses Lean's derived JSON encoding of the corresponding data constructors:
formula and rule tags are constructor names, with named constructor fields.
A propositional sequent is a two-element array containing the context and conclusion.
A payload is either `{"tree":{"proof":...}}` or
`{"references":{"entries":...}}`. `write` produces compact ASCII JSON;
`read` accepts ASCII JSON, including whitespace. Unsupported versions fail
the checker. See the complete [identity example](../logic/Examples/Certificates/identity.json)
and [reference example](../logic/Examples/Certificates/tensor.json).

Build from the repository root with `make`, then check a saved proof against
an independently supplied expected sequent:

```text
lake exe logic-check logic/Examples/Certificates/identity-claim.json logic/Examples/Certificates/identity.json
```

Select the first-order format explicitly:

```text
lake exe logic-check --first-order logic/Examples/Certificates/first-order-claim.json logic/Examples/Certificates/first-order.json
```

First-order sequents have `variables`, `assumptions` and `conclusion` fields.
Each rule node or reference entry records its variable context. Raw variables
use natural-number indices. Function applications carry a finite `domain`
list and a `result` sort; predicate applications carry a finite domain list.
Their argument lists must have exactly the declared length and sorts. The
decoder checks variable bounds and sorts, then constructs intrinsically typed
terms and formulas. Quantifier bodies are decoded in the extended variable
context. Incorrect witness sorts and out-of-scope terms fail decoding;
incorrect proof-premise scopes fail subsequent proof checking.

`Raw.Tree.encode`, `Raw.Entry.encode` and `Raw.Sequent.encode` export typed
first-order data to the external representation. `Document.ofTree expected t`
and `Document.ofReferences expected es` build version-1 documents. For a tree's
reference export, use `Document.ofReferences expected t.entries`. See the
[first-order tree example](../logic/Examples/Certificates/first-order.json)
and its [reference export](../logic/Examples/Certificates/first-order-references.json).

Successful checking prints `accepted` and exits with status 0. A malformed or
rejected certificate exits with status 1. Invalid command arguments, an invalid
expected-sequent file, or an input-file error exit with status 2. The separate
expected-sequent input prevents a certificate from selecting its own goal.
The invalid duplication fixture demonstrates rejection even when its document
claim and the expected claim agree.

In each certificate namespace, `textSound` proves that
`checkText source expected = true` implies derivability
of `expected`, for every source string. `textCutFree` then gives cut-free
derivability. The parser supplies data to the checker; the soundness proof
does not assume that parsing or printing preserves the source's intended
meaning. First-order raw-data round trips are now proved generally, as described
below. JSON text read/write round trips are regression-tested for every formula
and rule constructor, both payload formats, and representative proofs. A general
JSON text round-trip theorem remains open. The IO wrapper and compiled
runtime are tested but have no separate refinement proof to the Lean kernel.
First-order regressions also cover mixed-sort nested applications, invalid
argument counts, out-of-bounds variables, incorrect sorts, and all four
quantifier rules. Successful decoding alone is not acceptance of a proof.

## Checked first-order encoding round trips

`Raw.Term.inferEncode` proves that encoding a typed term and inferring its type
recovers both the sort and the term. `Raw.Term.decodeEncode` specializes this
to an expected sort. The proof reconstructs finite argument tuples extensionally
and checks that a function symbol's domain list reconstructs the original
symbol. It applies to every typed term, without a size bound or restriction to
the regression examples.

The same left-inverse property is proved for formulas, contexts, sequents,
all rules, arbitrary proof trees, individual reference entries and reference
lists. Formula reconstruction crosses universal and existential binders in
the correct variable context. Tree reconstruction includes invalid proof
trees; typing and proof validity remain separate checks.

`Document.ofTreeCheck` and `Document.ofReferencesCheck` prove that exporting
typed certificates to raw document data preserves the exact Boolean checker
result, including rejection. `existsDocument_iff` equates existence of an
accepted raw document with derivability. `exportedReferencesAccepted` combines
this result with the verified tree-to-reference compiler.

These theorems cover conversion between typed syntax and raw structured data.
They do not establish `read (write d) = .ok d` for JSON text. Lean's JSON parser
contains opaque partial definitions; completing the text-level round-trip
proof requires a specified and proved parser boundary. The existing text
soundness theorem already guarantees that accepted input proves the caller's
typed claim, independently of that remaining round-trip property.

## Dependencies and remaining work

The axiom audit bounds the new principal results by `propext`,
`Classical.choice` and `Quot.sound`; the argument-list encoding injectivity
lemma is axiom-free. These are Lean's standard foundations, and there are no
project-specific axioms or unchecked proof shortcuts. The executable
comparisons enumerate finite data without using noncomputable choice.

Formats for the other induction fragments, nominal/inductive serialization,
general cut elimination for those separate certificate formats,
general JSON text round-trip proofs, an interactive tactic frontend and Prover's user interface
remain future work. Programmatic nominal theorem-use plans and
[nominal reference tables](nominal-reference-certificates.md) with complete
evidence export and direct table composition are checked.

[Rule format](../logic/Logic/Certificate/Rule.lean),
[tree checker](../logic/Logic/Certificate/Check.lean),
[certificate existence](../logic/Logic/Certificate/Complete.lean),
[reference checker](../logic/Logic/Certificate/References.lean),
[tree-to-reference export](../logic/Logic/Certificate/Linearize.lean),
[theorem application](../logic/Logic/Certificate/Apply.lean).

[First-order rules](../logic/Logic/FirstOrder/Certificate/Rule.lean),
[first-order tree checker](../logic/Logic/FirstOrder/Certificate/Check.lean),
[first-order certificate existence](../logic/Logic/FirstOrder/Certificate/Complete.lean),
[first-order reference export](../logic/Logic/FirstOrder/Certificate/Linearize.lean),
[first-order raw decoder](../logic/Logic/FirstOrder/Certificate/Raw.lean),
[general raw-data round trips](../logic/Logic/FirstOrder/Certificate/RoundTrip.lean),
[document export correctness](../logic/Logic/FirstOrder/Certificate/FormatCorrectness.lean),
[first-order text soundness](../logic/Logic/FirstOrder/Certificate/Format.lean),
[ASCII format and soundness](../logic/Logic/Certificate/Format.lean),
[command-line entry point](../logic/CheckMain.lean).
