# Quantified SL in R and certificate replay

The [Lean adapter](../logic/Logic/Reasoning/Adequacy/Quantified/) works at
a supplied SL signature. The signature maps natural numbers to arities
and constant types. There is no assumption that these functions have a
finite description. The caller must use the intended signature on both
sides. The token stream neither selects nor authenticates a signature.

**[Full correspondence](#full-correspondence) is checked.** For both
proof modes, a higher-order R query about an SL sequent is provable
exactly when the independent SL judgment holds. This is separate from
the decoder and the residual obligations described first.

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

Q09 keeps the signature explicit. Each proof may select a finite set of
declarations justified by the full signature. A cut can use a constant
absent from the conclusion. A table restricted to that conclusion
would require a new coverage proof.

## Full correspondence

[Sequents.correspondence](../logic/Logic/Reasoning/Adequacy/Quantified/Sequents.lean)
is the main theorem. In the following statement S is a signature, N is
the list of permitted nominal sorts, m is the SL proof mode, h is an
ordered history with scopes P and G, and g and a are the assumptions
and goal at those indices.

```text
(exists ds, Legal (Input (signature S)) ds and
  Higher.Derives free [] (ask (supply program ds)
    (derivable (world m h) (data g) (data a))))
iff
  Binding.Quantified.Derives m h g a
```

The left side is abbreviated `Sequents.holds m h g a`. Lean quantifies
over ds. Only arities and constant schemes from S may be supplied, each
under the appropriate program namespace. For a fixed ds the query is one
R formula. The SL proof tree is bound inside the R definition by
`Local.hide`. The root checks both scopes, the history, the context
and the goal before hiding the witness. The R proof mode is always
free. The SL mode in the world controls whether tag 30 is legal.

### What gets reconstructed

The [R program](../logic/Logic/Reasoning/Specification/Indexed/Sequents.lean)
uses finite positive clauses and an explicit encoding of binders.
The matching [adequacy proofs](../logic/Logic/Reasoning/Adequacy/Quantified/)
reconstruct every hidden index. The proofs work at open histories.

| Module | Obligation |
| --- | --- |
| History | Recover the ordered declaration sequence and both scopes. Require permission at each fresh declaration. Preserve the distinction between different orders with equal final scopes. |
| Formulas | Check every term and predicate argument, including lengths, types and captures. Check signed recursive tables inside legacy leaves. Such leaves keep their original proof rules. |
| Conversion | Prove beta/eta conversion by its generating rules, checking hidden terms and computing substitution and weakening in R. |
| Freshness | Reconstruct all seven history maps, including the intermediate history of composition. Check the generating declaration and every transport of an apartness witness. |
| Evidence | Check the exact hypothesis position and all equality and freshness steps. A conflict requires a term proved fresh for itself. |
| Rewriting | Recover a single source body and common predicate replacements. Check both substitution tables and equality at each position. Recompute the two endpoints. |
| Sequents | Reconstruct all 37 rules. Both children of cut share a world. A generic block opens one name for all selected bodies. Pure prefixes retain the exact remaining linear suffix. |

`raw_iff` recovers a typed tree with the exact supplied encoding.
`included_iff` equates the inductive reconstruction conditions with
`Tree.check = true` for every constructor. `checkTree_iff` includes
rejected certificates. `untyped_iff` also recovers raw history, scope,
assumption and goal codes for fixed S, N and m. `internal_iff` hides
the witness. `derives_iff` connects proof existence to SL using
typed certificate soundness and coverage. The separate `typed_iff`
for residual checks takes a typed witness from Lean and plays no role
in this correspondence.

### Checking R evidence for the sequent alone

[SequentReplay](../logic/Logic/Reasoning/Adequacy/Quantified/SequentReplay.lean)
defines `checkR`. Given the typed SL sequent and a legal selection of
declarations, it constructs the expected R claim and checks a list of
R proof tokens. No SL evidence stream is required. `checkR_sound` proves
that a successful check entails the exact SL judgment. `checkR_iff`
proves the converse by existence of some legal selection and R tokens.
A particular incomplete declaration list can still fail.

The caller in Lean supplies the signature, typed sequent and proof that
the declarations are legal. This library entry point does not read
untrusted declaration lists. Executing the representation on large
queries may be expensive. The regression for self-instantiation proves
token existence. It does not emit or benchmark that proof file.

### Reuse and limits

[Binders](../logic/Logic/Reasoning/Specification/Indexed/Binders.lean)
contains closed higher-order R proofs of `allRClaim`, `allPredRClaim`
and `blockRClaim` for any declaration list. Their data variables are
universally quantified in R. The child tree is existentially quantified
in R. Given that child, root formation and the specified context actions,
they prove the parent derivability query. The block theorem requires a
common fresh extension and both context joins.

[Transfer](../logic/Logic/Reasoning/Adequacy/Quantified/Transfer.lean)
proves external corollaries in Lean. `cutFree_iff` transfers cut
elimination and `splice` composes two cut-free queries. `resourceSound`
gives soundness for the supported resource models. `algebraic_iff`
gives equivalence for the mixed-history algebraic doctrine class.
Completeness for the pointwise resource class does not follow.

[Derived](../logic/Logic/Reasoning/Adequacy/Quantified/Derived.lean)
transfers fold, unfold and induction to the R queries for the actual
compiled formulas. `source_iff` retains the exact accepted output of
the source compiler, including its rejection boundary. The positivity
checker and compiler still run in Lean. These transfers are separate
from proofs of general metatheorems inside R.

The correspondence is unbounded and concerns proof existence. It gives
no height formula for quantified proofs, efficient witness extraction,
file elaborator or proof that an executable implements its contract.
A client must elaborate its program into an SL theory and its enclosing
claim into R. The [stream example](stream-copy.md#proof-boundary)
still uses a specialized execution theorem.
