# Nominal prefixes over typed first-order logic

## Scope

A prefix specification is a first-order formula, a typed equality, a
freshness test, or `nabla a. B` for another specification B. A judgment
has an ordered declaration history and a multiset of linear assumptions.
The goal judgment takes ordinary first-order assumptions. The entailment
judgment also admits one distinguished prefix assumption. For example it
can express `nabla a. A(a) & B(a) |- nabla b. A(b)`. The same fresh
declaration opens the two outer binders in this example. The shared
interpretation of that declaration includes both occurrences in
`nabla a. P(a,a)`.

Each history chooses a name sort. Ordinary variables can have any
first-order sort. Extending the history with a name requires freshness
for the fixed signature parameters and every preceding assignment.
In `x, #a, y`, substitution may assign a to y. Identifying a with x is
type-correct as a raw first-order substitution but has a checked
countermodel as a history map. History maps build substitutions from
ordinary term assignment, weakening, lifting and composition. Function
symbols can refer to a finite set of fixed parameters. This accommodates
nullary symbols whose interpretation contains a name.

## Rules and normalization

- Generic right extends the shared history by a fresh declaration and
  raises the entire ordinary resource context without changing multiplicity.
- Generic left opens the distinguished assumption under a fresh declaration.
  The side resources and the conclusion are raised. The simultaneous rule
  can instead open a binder on each side with the same name.
- Freshness introduction checks a syntactic freshness judgment. A new name
  is fresh for an older term. Evidence transports along history maps and
  through removal of a declaration absent from both terms. Equality
  introduction proves reflexivity. Both tests require an ordinary proof of
  `D |- one`. Thus a successful test still pays for its resource context.
  Either test assumption can supply `one`. A distinguished typed equality
  can also rewrite one linear assumption in either direction using a
  first-order formula template. Exchange selects the occurrence. Repeated
  occurrences of the template variable are replaced together, including
  occurrences under ordinary quantifiers.
- Cut on an ordinary formula commutes through generic right by raising its
  producer. Cutting a generic introduction against generic left cuts on
  the body, then removes the local name. When both sides open a binder
  together, the principal cut continues beneath that binder. Commuting a
  cut past generic left raises the entire consumer. In a principal equality
  rewrite against reflexivity, the two template instances coincide and the
  proof of `one` supplies the remaining resources.

Removing an unused fresh declaration is the scope lemma in this proof.
When the goal has another binder, the removed declaration moves one level
deeper. On ordinary first-order proofs a retraction uses an existing
nullary function symbol of the right sort. On freshness evidence the
removal rule has a different justification: insert an atom outside every
value of the original environment, including later declarations, and
project the enlarged environment back. This distinction prevents capture.

Both judgments have checked substitution, exchange, soundness and cut
elimination. Full focused entailment between ordinary formulas is equivalent
to cut-free first-order derivability with the same assumptions. A saved
prefix theorem can be applied to a consumer with its linear context intact.

The [nominal certificate library](nominal-certificates.md) now checks both
judgments and their freshness side conditions using executable data. It has
soundness, validity, certificate completeness and cut-free certificate
existence proofs. Checked proof plans chain theorem application and legal
history substitution. The API currently takes typed Lean syntax.

## Models and limits

The interpretation of `nabla` requires truth outside a finite exception
set. Soundness of generic left first fixes the input resource split and
then picks a name outside the exceptions. This works in the presence of
cancellation. It needs no law distributing generic quantification across
tensor. In the stronger class with finite resource supports and
interpretation-preserving transpositions, evaluating the body at any one
name outside the combined support is equivalent to cofinite truth. The
finite witness set works for every prefix body at the fixed environment
and resource. The proof covers first-order implication, exponentials and
quantifiers inside leaves.

The concrete finite-bag interpretation has fixed signature parameter 0.
A singleton resource carrying 1 satisfies the unary atom tested at 1,
but does not satisfy its generic closure. Testing outside only the
signature and environment would therefore be unsound. Further checked
counterexamples rule out self-freshness, deriving zero in an inhabited
history, and spending a strict token on reflexivity.

The separate [generic connective calculus](nominal-connectives.md) now admits
multiple designated nominal sorts, arbitrary subformulas and linear assumptions,
with soundness and cut elimination for simultaneous opening. Combining it with
this ordered-history equality/freshness judgment remains open. Other open work
includes multiple nominal sorts in the same history, stronger freshness
elimination, and semantic completeness. The swap result concerns the
transpositions needed for the fresh-witness theorem. A full nominal-set
model interface would also specify composition of finite permutations.

[History maps](../lucifer/Lucifer/Nominal/History.lean),
[cut and theorem application](../lucifer/Lucifer/Nominal/Entailment.lean),
[semantic soundness](../lucifer/Lucifer/Nominal/EntailmentSemantics.lean),
[fresh witnesses](../lucifer/Lucifer/Nominal/Equivariance.lean).
