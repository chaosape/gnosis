# Quantified claims, certificate replay and R obligations

The [Lean adapter](../logic/Logic/Reasoning/Adequacy/Quantified/) works at
a supplied SL signature. The signature maps natural numbers to arities
and constant types. There is no assumption that these functions have a
finite description. The caller must use the intended signature on both
sides. The token stream neither selects nor authenticates a signature.

## Checked input

`Claims.lean` encodes the mode, permitted nominal sorts, predicate and
term scopes, mixed declaration history, ordered assumptions and goal.
Decoding checks the scope of each step and the permission for each
fresh declaration. The history retains the order in which predicate,
ordinary and fresh declarations were introduced. The same final scopes
alone cannot distinguish these histories. `mixedRoundTrip` and
`claimRoundTrip` preserve the whole input.

`Replay.lean` takes two independent lists of natural numbers, one for
the expected claim and one for evidence. A zero starts a pair. A
positive token represents the natural one less than its value. Each
stream must give exactly one tree. Decoding reuses the
[typed tree codec](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/Certificate/WitnessTree.lean)
and the existing checker for all 37 rules. Re-encoding both values and
comparing with the original streams rejects alternate encodings. This
matters because some internal witness decoders ignore unused fields.

In `Logic.Reasoning.Adequacy.Quantified` the principal results are

- `check_iff` characterizes acceptance of arbitrary token lists. The
  exact expected claim and a well-typed tree for it must re-encode to
  the supplied streams and the tree must pass its checks.
- `certificate_round` preserves the decision on every typed tree,
  including rejected ones.
- `coverage` relates existence of accepted tokens to SL derivability
  for every typed claim, including both modes and open histories.

These statements cover the natural-number token interface. A file
format for signatures, byte parsing, process exit status and resource
limits for quantified SL are outside this result.

## Quantified files

The separate [file interface](../logic/Logic/Reasoning/Adequacy/Quantified/File.lean)
is available through `logic-check --quantified EXPECTED.txt CERTIFICATE.txt`.
The expected claim fixes finite prefixes of type constructor arities and
constant schemes. Beyond those prefixes, constructors are nullary and
constants have base type zero. Evidence must repeat the complete expected
presentation, including unused declarations.

`File.sound` and `File.textSound` establish derivability on acceptance
at a typed expected claim. `File.coverage` characterizes existence of
accepted token evidence for that claim. File I/O and process behavior
remain outside these theorems. The [input limits](../logic/Logic/Certificate/BoundedInput.lean)
restrict bytes, tokens, decimal length and tree depth. They do not
bound the cost of term conversion. See [G3](deepseek-plan.md#g3-make-a-proof-usable-outside-lean)
for an executable example.

## Which checks run in R

`Representation.lean` quotes any value with an existing witness codec
as a binary tree in higher-order R. At a fixed type, `literal_iff`
reflects and preserves equality. `claim_iff` and `evidence_iff` apply
this to the entire claim and to trees at the same indices. Literal
equality is sensitive to binder syntax. Conversion has a separate test.

[Reuse.lean](../logic/Logic/Reasoning/Specification/Indexed/Reuse.lean)
defines the recursive list test in R independently of SL. It accepts
an outer box or a fixed equality or freshness test at each position.
An opaque fixed leaf containing a box does not qualify. The theorem
`reusableInR` proves both directions for every quoted indexed context.
There is no unrestricted permission to copy predicates.

`Obligations.lean` compiles the remaining checks on an already typed
tree to a closed R formula. It recurses on the supplied evidence. It
does not invoke the SL Boolean verdict to choose the formula.

| Responsibility | Checked by |
| --- | --- |
| Child indices, substitution, arities, history extension, exchange positions, exact context split | Indexed SL decoder and evidence types |
| Promotions | R definition of reusable lists |
| Cut permission | R equality with the code for full mode |
| Conversion | Existing SL beta/eta normalization, followed by R equality of quoted normal terms |
| Combined fact evidence, conflict and rewrite | Conjunction of remaining R obligations, enumerating all source variables for rewriting |
| Rules whose entire condition follows from the indices | Empty obligation, represented by false implies false |

`obligations_iff` relates provability of this formula to the typed
tree verdict. `goalFor` computes the expected R claim from the two
input streams. A submitted proof cannot select a weaker goal.
`replay_iff` equates existence of accepted R tokens for that goal
with acceptance by the direct SL token checker. `twoCheckers` then
relates existence of both evidence streams to SL derivability.
The direct checker works without any R proof.

## Internal proof reconstruction for P1-P4

[The raw R definition](../logic/Logic/Reasoning/Specification/Indexed/Basics.lean)
covers twenty propositional rule tags on the full quantified formula
syntax. The clauses operate on arbitrary binary trees. The sequent
witness is existentially bound inside R. No typed decoder or SL verdict
is a premise of these clauses. No R rule was added.

[Raw adequacy](../logic/Logic/Reasoning/Adequacy/Quantified/Basics.lean)
holds for arbitrary signatures, allowed name sorts, histories, contexts
and goals. These twenty tags never extend the history or inspect the
mode. The theorem works uniformly at each fixed history and in both modes.
The R query needs only the quoted context and goal.

- `permutation_iff` reconstructs exact permutation evidence. Starting at
  the known target, `permRecover` recovers the entire source, including
  transitive middle lists. Repeated formulas retain their multiplicity.
- `splitJoin` recovers the ordered component lists for a split. Inverting
  the principal formula supplies the typed children. These two steps
  let `recoverTree` reconstruct every intermediate index from the root.
- `raw_iff` handles any proposed binary tree, including malformed input.
  It must be the literal quotation of an included typed tree.
  `checkTree_iff` specializes this to a typed tree. Its R query has a
  proof exactly when all tags are supported and its checker succeeds.
- `internal_iff` hides the witness in R and relates the result to
  existence of an included typed tree. `includedSound` yields an SL
  proof. A proof using a quantifier or cut anywhere in the tree is
  outside this comparison, even if the goal is propositional.

## Forming types against a supplied signature

The [R clauses](../logic/Logic/Reasoning/Specification/Indexed/Formation.lean)
check base sorts, arrows and applications of type constructors. The
[correspondence proof](../logic/Logic/Reasoning/Adequacy/Quantified/Formation.lean)
is independent of the quantified proof checker. Its input can be
any binary tree, including a malformed one. Both R modes are covered.

The parameter `a : Nat -> Nat` assigns the arity of each constructor.
The caller selects a finite list `cs` of constructor identifiers.
The program builds one clause per identifier c from the actual value
of `a c`. The submitter cannot choose an arity. Base sorts need no
entry. The order and multiplicity of the entries have no effect on
the types that can be formed.

- `formed_iff` says an R proof exists exactly for the canonical
  quotation of an SL type whose constructors all occur in cs. The
  argument vector must have the exact length and terminator.
- `covered_iff` specializes this to any known type. For example,
  a unary constructor 2 applied to a nullary constructor 9 needs both
  2 and 9. The table [2] misses the nested argument's constructor.
  No choice of cs permits applying 2 to an empty vector.
- `finite_iff` proves the unrestricted statement with an existential
  **in Lean** over cs. Every type supplies a sufficient list through
  `symbols`. A type hidden by cut might use other symbols than those
  in the conclusion. A list selected from the conclusion alone can
  therefore be too small for a particular witness.

### Why the signature stays explicit

`noUniformTable` rules out a particular interface. Suppose every arity
function could be summarized once by a finite list of natural numbers.
A fixed predicate with just that list and a raw tree could then recognize
well-formed types. Asking about a constructor with an empty vector would
identify exactly the symbols of arity zero (`nullary_iff`). These can
form any subset of the natural numbers. The Lean diagonal argument
indexes finite lists by natural numbers and constructs an arity function
that disagrees at its own list's index. Even a noncomputable predicate
cannot provide that interface.

This leaves two options for Q09. Use explicitly supported signatures
with a fixed finite presentation, or retain external access to a
supplied signature and justify the finite part used by each proof.
A theorem using the second approach must say which data are supplied
in Lean and which witnesses are bound inside R. This result concerns
type formation. It does not establish an impossibility result about
SL derivability.

## Remaining logical work

`typed_iff` has the following shape, with the existential in Lean.

```text
(exists t : Evidence c, Holds (obligations t)) iff Provable c
```

[Q09](roadmap-quantified.md#q09-establish-correspondence-and-demonstrate-reuse)
requires one R formula over the quoted sequent alone. Its proof witness
must be quantified inside R. For P1-P4, `recoverTree` already discharges this
obligation. The missing cut case needs a way to justify the hidden
intermediate formula. It need not occur in the conclusion. Quantifier
rules introduce new types, witnesses and histories. Recovering those
indices requires additional internal relations. The positive-clause
method used for [propositional SL](propositional-bridge.md) supplies
a starting point. No decoder success predicate has been added as an
R axiom.
