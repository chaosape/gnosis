# General positive recursive bodies

`HigherOrder.Nominal.Inductive.Positive` extends the simultaneous calculus
with non-strict positive recursive occurrences. A recursive body may now
contain `(X -o A) -o B`, including beneath additives, exponentials, ordinary
quantifiers and generic quantifiers. Recursive predicates still occur only
positively overall. Positivity is enforced by explicit object syntax. This index concerns
object-level occurrence; the Lean inductive constructors remain strictly
positive in Lean's own sense.

Semantic soundness, cut admissibility, cut elimination and consistency are
checked for this extended judgment. These are new proofs over the extended
syntax and rules, not an appeal to the earlier calculus's cut theorem.
Dependent finite block hierarchies also have checked source rules, syntactic
regrouping and independent semantic agreement in the extended calculus.

The subsequent quantified core now has predicate-quantified inference and
candidate cut elimination. [Deep integration](deep-legacy-embedding.md)
transports all proofs of this positive calculus into it, and
[combined algebraic completeness](combined-algebraic-completeness.md) covers the
encoding in mixed-history linear doctrines. The quantified core now has
complete beta/eta checking and [executable cut elimination](quantified-certificates.md#total-executable-cut-elimination).
Full reverse conservativity remains open.
The subsequent [predicate-world foundation](predicate-worlds.md) checks the
shared declaration order and binding semantics needed for those worlds,
including support-sensitive substitution and counterexamples to unrestricted
fresh lifting. It does not add predicate rules to this positive calculus.
The later [predicate-binding layer](predicate-binding.md) now implements source
binders and captured syntactic world substitution with checked semantics.
Its quantified proof judgment, integration of predicate slots into recursive
bodies and cut theorem remain unfinished.

## Signed syntax

`Pattern S N P polarity G` is an explicitly defined syntax of recursive
bodies. `P` lists the typed argument contexts of the recursive predicates,
and `G` is the ordinary term context. `true` describes positive patterns;
`false` describes negative patterns.

- A recursive leaf is available only at positive polarity.
- Fixed formulas are available at either polarity. They may themselves
  contain closed inductive definitions.
- Tensor, both additives, bang and the three term/nominal binders preserve
  polarity in each child.
- Implication reverses polarity in its domain and preserves polarity in
  its codomain.

`Body S N P G` abbreviates `Pattern S N P true G`. A family is a typed
assignment of such bodies, and `Formula.mu` selects one component at an
argument tuple. Thus double negation has an actual body constructor tree;
a lone negative occurrence cannot become a family body. This is a syntactic
positivity discipline, not a decision procedure for semantic monotonicity.

Ordinary formula syntax and the simultaneous inference-rule shapes retain
multiplicatives, additives, exponential, higher-order terms, ordinary and
generic quantification, and shared-world equality/freshness. Pattern filling,
term substitution and recursive replacement have checked identity,
composition and substitution laws for both polarities. Replacements of
recursive slots are positive bodies.

## Proof transport and cut

`Pattern.mapProof` is proved for both signs. Given uniform proofs
`rho i |- eta i`, a positive pattern transports `fill rho |- fill eta`.
A negative pattern transports `fill eta |- fill rho`. Every transport uses
exactly one input occurrence. For implication, its domain transport reverses
the assignment direction; the codomain transport retains it. This handles
arbitrarily many alternating implication domains, rather than only a special
double-negation constructor.

The fixed-point rules remain explicit:

- Fold replaces a proof of the selected unfolded equation with its call.
- Induction requires `F(I) i |- I i` for every family component at its formal
  arguments. It then consumes the selected call through that invariant.
- The client retains its residual linear context. Argument conversion needs
  equality evidence in the same shared nominal world.

No ambient linear resources enter the family-wide invariant obligations.
Exchange preserves multiplicity. Promotion, weakening and contraction retain
their existing reusable-context restrictions.

The cut proof interprets formulas as natural, closed, equality-respecting
candidates. `interpretBodyMonotone` proves the signed variance invariant for
candidate interpretations, reversing inclusion in negative positions.
`bodyCandidate` proves representation through both children of implication,
using the candidate implication construction.

`muCandidate` represents each actual simultaneous call by the intersection
of eligible prefixed candidates. Its identity argument transports all
invariant steps through the signed body and applies the actual induction
rule. Its reflection argument uses the actual fold rule. These establish
representation of the intersection and unconditional unfolding, rather than
assuming either property.

For a principal cut between fold and induction, positive body transport
provides the invariant step needed by this candidate argument. For commuting
cuts, interpretation soundness checks every inference constructor, including
shared-world generic blocks and equality transport. The candidate cut rule
composes contexts exactly. `candidateSoundness`, followed by candidate
reflection, proves `cutElimination`; `cutAdmissible` is its corollary.
No resource soundness or preexisting cut theorem is used in that argument.
The theorem proves cut-free proof existence in `Prop`, not executable proof
cut elimination.

## Independent resource semantics

Signed patterns denote supported maps over environments and predicate
valuations. Their direct resource evaluation uses the existing partial
commutative resource structure, its residual, and cofinite generic semantics.
`Pattern.evaluateMonotone` proves forward inclusion at positive polarity
and reverse inclusion at negative polarity. Consequently every family
operator is monotone and has the independently defined supported least
fixed point.

Semantic fold and induction follow from leastness. `soundness` checks every
rule in either proof mode, including cut, against these models. It is
independent of the candidate construction and cut elimination. The existing
supported bag model remains a concrete inhabitant of the model class.
Consistency and token counterexamples follow from it.

The pointwise resource subclass is still incomplete: additive distributivity
is valid in those models but underivable. `supportedResourceIncomplete`
checks that separation for the new calculus. A general algebraic or Henkin
completeness theorem has not been supplied.

## Compatibility and nesting

The old `Mutual` namespace retains its strictly positive body grammar and
its historical compiler-boundary theorems. In particular its literal
representation obstruction for double negation remains true of that old
grammar. It does not apply to `Positive.Pattern`.

`Positive.Strict` embeds every old formula, family body and derivation,
including simultaneous calls, with proof mode preserved. The strict
implication domain becomes a fixed negative pattern. `Strict.embedInterp`
and `Strict.embedFamilyLeast` independently prove unchanged resource meaning.
Full conservativity is checked over the non-inductive core; conservativity
over all old inductive sequents is not claimed.

`Positive.Nested` extends the existing block construction to positive
patterns. Each inner block captures outer formulas using checked pattern
replacement. Syntactic Bekic decomposition, fold, unfold, induction, theorem
application and regrouping hold for arbitrary finite hierarchies. Separate
resource proofs identify each hierarchical solution with the joint least
point. Generic slot operations, the hierarchy datatype and the semantic
Bekic theorem are reused from the earlier construction; they do not depend
on the strict body grammar. Example blocks contain real non-strict mutual
recursion.

The separate namespace keeps the old checked contracts intact while the
larger calculus is integrated. Earlier compiled specifications can enter it
through the strict embedding. The older `Mutual.Lowering.Deep` source-tree
compiler has not been migrated to automatically discover all newly allowed
signed patterns and local captures. In particular, signed kernel support
must not be described as automatic compilation of every older positive
predicate-template family. The parser stays deferred.

## Checked source elaboration

`Positive.Expression` is typed source syntax with unrestricted recursive
occurrences. `check` tests an indicated polarity. `prepare` constructs an
indexed pattern from a successful check. `checkIffRepresentable` proves
acceptance exactly when an indexed pattern erases to the original expression.
`erasePrepare` proves literal reconstruction, and `prepareFill` proves
unchanged formula instantiation. An `Option` compiler has checked success,
rejection and reconstruction theorems.

`Positive.Specification` checks every equation in a typed family, including
the empty family and unselected tail components. Its fold, unfold, induction
and application rules mention the original source expressions. Application
accepts premises in either proof mode and returns a cut-free derivation of
exactly `G ++ D`.

Source resource operators are independently defined by recursion on source
expressions. `prepareOperator` proves equality with the compiled operators
at all supported valuations. `prepareMeaning` and `compileMeaning` identify
their least points. These proofs do not rely on derivability or cut.

## Validation and dependencies

The extension contains 50 modules, 51 theorem regressions, 9 executable
elaboration checks and 601 audited public declarations. Examples include:

- `X = seed + ((X -o seed) -o seed)`, with construction, induction and
  cut-free theorem application retaining repeated residual resources.
- Token counterexamples to discarding and duplication for that recursive
  definition, and an unprovable seed-free double-negation definition.
- Mutual calls under two implication domains, heterogeneous arities, and
  captures beneath ordinary and generic binders.
- Acceptance at every finite double-negation depth, including executable
  depth-16 compilation; rejection of negative recursion and a bad family tail.
- Preservation of the original rejection of `one & p |- !p`.

The checked axiom bounds are:

- 184 declarations use no axioms.
- 50 use only `propext`.
- 5 use only `Quot.sound`.
- 354 use `propext` and `Quot.sound`.
- 8 additionally use `Classical.choice`, in consistency, counterexamples and
  consequences of those results.

Cut, soundness, source elaboration, semantic agreement and nested-block
correctness use no choice. No project axiom or incomplete proof is present.
Transitive audits inspect declaration types and values. Candidate proofs
exclude cut theorems and resource soundness; semantic interpretation proofs
exclude object derivations, candidates and cut; compiler proofs exclude both
proof calculus and resource semantics. Source-rule proofs may use the newly
checked cut theorem but exclude resource soundness and resource least points.

Validation passed from the repository root: `lake clean`, clean `lake build`
(1,114 jobs), and `make check`. The full check included the ASCII scan, all
Lean regressions, certificate CLI tests, and axiom/dependency audits. Warnings
remained enabled and were treated as errors. The final documentation edits
also passed `make ascii`.
