# Signed source-tree elaboration

`Binding.Quantified.Induction.Source` closes the earlier source-discovery gap
for the entire existing `Kernel.Predicate.Template` and `Definition` grammar.
Every positive `Kernel.Predicate.Family.System` now compiles directly to the
quantified core. The old strict extraction passes remain available with their
original contracts; this is a new total elaboration followed by a signed
positivity check, not a relaxation of those contracts.

## Elaboration and acceptance

`template` and `definition` are mutually recursive structural functions.
Predicate holes become core predicate occurrences. A local definition becomes
the existing impredicative least-point encoding. Its own recursive predicate
occupies the new first slot, while captured source predicates are shifted.
Nested definitions are discovered at arbitrary finite depth without auxiliary
extraction annotations. Closed kernel leaves pass through the deep legacy
embedding, so their connectives and fixed points are expanded too.

`templateExpanded`, `definitionExpanded` and `compileExpanded` check that the
output contains only atoms, units and equality/freshness tests as fixed leaves.
There are no opaque compound formulas concealing unhandled inference rules.
Term substitution commutes with elaboration. `fillTemplate` and `fillAt` prove
literal equality between the core family premise and the original elaborated
source equation at its supplied arguments and predicate values.

`check` checks every equation's signed variance. Implication reverses polarity
in its domain, including inside captured nested definitions. `templateVariance`
and `definitionVariance` prove that the source test implies core variance.
`bodiesPositive` supplies the hypothesis required by the core family rules.
`compileSome`, `compileNone` and `compileSuccess` characterize acceptance
exactly. `systemCompiled` proves that every existing positive source System is
accepted, not merely a sample or a bounded nesting depth.
`templateChecked` and `definitionChecked` also prove literal equality with
checking the elaborated core syntax. `familyCompileAgreement` proves that
source compilation and direct quantified family compilation return exactly
the same Option, including rejected inputs. There is no hidden second
positivity restriction.

The old Definition grammar makes each local binder's own recurrence strictly
positive. Captured predicates, including outer simultaneous recursive slots,
may occur non-strictly positively. This pass supports all such existing trees;
it does not invent new source constructors for non-strict local self-recursion
or object predicate binders. Those are already available in the target core
and its direct signed-family interface.

## Rules and metatheory

`fold` and `unfold` return cut-free derivations between a compiled call and its
exact instantiated source equation. `inductionUnder` requires one closure
proof for every component, under the same explicitly reusable specification
prefix. Each obligation lives in the mixed history extended by that
component's formal parameters. Ordinary linear resources cannot enter the
reusable prefix merely because they occur in an induction proof.

`introduce`, `eliminate` and `applySpecification` accept full or cut-free client
proofs. They produce cut-free derivations, retaining each client's linear
context once. These are derived rules, not new primitive inference rules.
Their cuts are eliminated by the existing world-indexed reducibility-candidate
proof. The principal fold/induction interaction and commuting cases therefore
reduce to that proof's checked core rules; no additional primitive cut case is
postulated. `localFold` and `localUnfold` expose the same result for local
source definitions.

`templateMeaning` and `definitionMeaning` preserve the original supported
resource interpretation at every environment and predicate valuation.
`localLeastAgreement` compares each captured local least point. `resultMeaning`
and `compileMeaning` compare the simultaneous result with the original
System's least solution. The comparison uses prefixedness and leastness in
both directions; it does not equate a finite unfolding with a least point.

`instanceMeaning` permits arbitrary quantified formula replacements with
captured terms and predicates. `specificationSoundness` states resource validity
of any core proof of an elaborated source sequent, with the original source
System supplying its predicate meanings. It allows impredicative intermediate
formulas. Environment legality remains an explicit soundness hypothesis.

The new rules inherit general core cut elimination. This result alone
does not compute cut-free certificates. Semantic agreement may
use core soundness and cut to establish closure of the encoded least point.
It uses no legacy object soundness or cut theorem. Compiler code, literal
filling and positivity are independent of resource semantics and object proofs.

## Regression coverage and dependencies

The examples cover arbitrary finite towers with captured double-negative
recursion; the old strict checker rejects even the first nontrivial tower.
Every tower is accepted and has a cut-free base constructor. Other tests cover
heterogeneous arities under term and nominal binders, empty families, negative
later equations and negative occurrences hidden inside nested definitions.

A non-strict equation `X = token + ((X -o token) -o token)` has checked
construction and elimination proofs. Bag-resource countermodels, combined with
these proofs, establish that its compiled call cannot be discarded or
duplicated. An explicit cut between its construction and elimination yields a
cut-free proof. Acceptance tests alone would not establish these properties.

The nine modules have 101 individually printed and bounded declarations and
18 regression examples. Compiler code has no axioms. Syntactic laws and derived
rules use at most `propext` and `Quot.sound`; original source semantic comparison
and concrete countermodels additionally use `Classical.choice`. Three transitive
dependency audits enforce compiler, source-rule and semantic-comparison boundaries.

The subsequent [combined algebraic completeness theorem](combined-algebraic-completeness.md)
now covers these elaborated specifications in a generalized mixed-history
model class. Later work checks beta/eta conversion, total executable cut
elimination and [termination of innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination).
Termination of the original sweep alone remains open.
The specification parser remains deferred. No other toolkit component is
implemented by this increment.

## Verification

From the repository root, `lake clean` followed by `lake build` passed all
1,394 jobs. The final `make check` passed the ASCII scan, full build, regression
proofs, CLI tests, individual axiom bounds and transitive dependency audits.
Warnings remained enabled and were treated as errors. No proof placeholder,
project axiom or unchecked proof shortcut was introduced.
