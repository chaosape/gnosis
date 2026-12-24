# Certificates for nominal prefixes

`Lucifer.Nominal.Prefix.Certificate` checks the existing nominal prefix
calculus. Its inputs have an independently fixed typed history and one name
sort. The three certificate types are finite data in Type:

- `FreshTree` records syntactic freshness evidence.
- `Tree` proves a prefix goal from an ordinary first-order linear context.
- `UseTree` proves a focused entailment with one distinguished prefix
  assumption and an ordinary first-order side context.

The checker uses executable equality of typed terms and goals. It calls the
first-order certificate checker for ordinary premises. Generic rules extend
the shared history and raise the entire side context. Both sides of a generic
entailment use the same declaration. Thus the two arguments in `nabla a. P(a,a)`
refer to the same name throughout a proof and its resource contexts.

## Freshness evidence and tests

Freshness evidence has constructors for the three existing `Apart` rules:

- `newest` relates a newly declared name to an older term.
- `transport` carries evidence along a legal typed history map.
- `restrict` removes an inserted fresh declaration. The checker verifies
  that the child proves precisely the embedded versions of both target terms.

These nodes contain syntax for maps and insertions. They contain no assumed
proof of `Apart`. `FreshTree.sound` derives freshness from successful checking,
and `freshComplete` proves every syntactic freshness derivation has a certificate.
The current API accepts intrinsically typed histories, maps and insertions;
there is no raw parser for that syntax yet.

Freshness and equality introduction also require an accepted first-order
certificate for `D |- one`. A true test must account for its whole linear
context. A mismatched freshness claim, wrong variable scope or unpaid resource
fails checking. Freshness and equality assumptions can supply `one` on the
left, exactly as in the existing calculus.

## Focused entailments and equality

Entailment certificates cover identity, ordinary left, freshness left,
equality left, both directions of equality rewriting, generic left,
simultaneous generic introduction, and primitive cut. Equality rewriting
records a typed one-hole formula and the selected occurrence. The checker
requires a permutation from the side context to the displayed occurrence
plus the remaining context. This preserves multiplicity. Instantiation
replaces repeated occurrences together and respects ordinary quantifier
binders in the template.

For both goal and entailment certificates, acceptance implies derivability,
semantic validity and cut-free derivability. Every derivation has an accepted
certificate. A free-mode derivation has a certificate without cut nodes,
including its first-order component proofs. Cut elimination therefore gives
existence of cut-free certificates for every theorem. These are certificate
completeness results for the existing calculus; semantic completeness for
nominal models remains open.

No inference rule changes are introduced. The existing cut proof handles
principal generic cuts by opening their common body and removing the unused
fresh scope. In equality cuts against reflexivity, the two template instances
coincide. Certificate soundness invokes those established rules and theorems.

## Checked theorem use

`compose` checks two focused entailments and returns a cut certificate with
their combined ordinary side contexts. `composeAccepted` proves that the
returned certificate is accepted. `Application` retains a goal producer and
a focused consumer. Its checker matches their middle specification and checks
both inputs. `Application.acceptedSound` justifies the resulting cut-free
derivability using the existing application theorem.

`Plan` supports reusable chains of these operations. Its constructors embed
a goal certificate, apply a focused consumer to an earlier plan, or instantiate
an earlier plan along a history map. Instantiation substitutes both the goal
and every linear assumption. `Plan.applyAccepted` and
`Plan.instantiateAccepted` prove preservation of acceptance. `Plan.sound`
and `Plan.valid` prove cut-free derivability and validity of every checked
plan. `existsPlan_iff` equates accepted-plan existence with cut-free prefix
derivability.

Plans retain all source evidence for rechecking. They do not perform proof
search. Executable production of normalized cut-free certificate data remains
open, as does an interactive tactic frontend.

## Verification and limits

The regressions cover transported and restricted freshness, nested generic
goals, repeated predicate arguments, generic projection, generic left,
rewriting in both directions and under an ordinary binder, and explicit cuts.
A checked plan instantiates a later ordinary variable with an earlier fresh
name. Other tests reject mismatched specifications, wrong scopes, missing
resource occurrences, and unpaid equality tests. Kernel proofs combine checker
soundness with existing countermodels to reject all certificates for
self-freshness, spending a strict token on reflexivity, and falsity.

All principal theorems have printed axioms and checked dependency bounds of
`propext`, `Classical.choice` and `Quot.sound`. There are no project axioms or
unchecked proof shortcuts.

The scope is still one nominal sort per history, outer generic prefixes and
one distinguished prefix assumption. Nominal formulas inside arbitrary
connectives, multiple nominal sorts, full permutation actions, and semantic
completeness remain open. [Nominal reference tables](nominal-reference-certificates.md)
now export all the evidence above, with checked soundness, completeness,
cut-free certificate existence and direct table composition. Nominal JSON
parsing and serialization remain future work. The propositional and first-order
CLI formats remain the only text interfaces.

[Freshness evidence](../lucifer/Lucifer/Nominal/Certificate/Freshness.lean),
[goal checker](../lucifer/Lucifer/Nominal/Certificate/Goal.lean),
[goal completeness](../lucifer/Lucifer/Nominal/Certificate/GoalComplete.lean),
[focused checker](../lucifer/Lucifer/Nominal/Certificate/Entailment.lean),
[focused completeness](../lucifer/Lucifer/Nominal/Certificate/EntailmentComplete.lean),
[theorem use](../lucifer/Lucifer/Nominal/Certificate/Apply.lean),
[proof plans](../lucifer/Lucifer/Nominal/Certificate/Plan.lean).
