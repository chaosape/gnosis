# Generic quantification inside linear formulas

This increment integrates cofinite generic quantification with the existing
first-order connectives. It is a checked fragment, not the completed Lucifer
logic. The later [combined calculus](higher-order-nominal-logic.md) integrates
higher-order terms, history-dependent equality and freshness. Inductive and
predicate binders remain unfinished.

## Syntax and scope

`Lucifer.Nominal.Linear.Formula N G` uses the existing typed first-order
terms. `N` lists the designated nominal sorts and `G` is the ordered ordinary
variable scope. The constructor `nabla s allowed A` binds one variable of
sort s in A; `allowed` proves that s belongs to N. Several nominal sorts can
occur in one formula. A binder may occur beneath any multiplicative,
additive, exponential or ordinary quantifier. Linear assumptions can contain
arbitrarily many such formulas.

Every occurrence of the variable bound by one binder denotes the same name.
Opening two occurrences in `nabla a. P(a,a)` does not create two names.
Contexts remain lists with explicit multiplicity-preserving exchange.
Substitution lifts under every binder, and term substitution preserves the
formula-size measure used for cut.

This new judgment does not yet carry the declaration histories of the
[typed prefix calculus](nominal-prefix.md). In particular, it has no
history-dependent `Apart` premise. Its arbitrary typed substitution theorem
must not be applied to the older freshness judgment. A later ordinary
variable's ability to denote an earlier name remains checked in the prefix
calculus; that feature is not silently transferred to this new judgment.

## Rules

The recommended judgment is `Lucifer.Nominal.Synchronized.Derives`.
Its ordinary rules are exactly the first-order linear rules. It also has
single-assumption generic rules and two simultaneous-opening rules.

Write `up(D)` for raising every assumption under the new variable, `W` for
a finite list of bodies in that extended scope, and `nb(W)` for mapping the
same `nabla s` binder over each body. Context concatenation is written `++`.
The simultaneous rules are:

```text
W ++ up(D) |- B
----------------------------- blockR
nb(W) ++ D |- nabla s. B

W ++ up(D) |- up(C)
----------------------------- blockL
nb(W) ++ D |- C
```

The same fresh choice opens all the selected assumptions. W can be empty,
and duplicate bodies remain duplicate resource occurrences. Exchange selects
any finite group of assumptions; the others remain in D. These rules permit

```text
nabla a. A(a), nabla b. B(b) |- nabla c. (A(c) ** B(c))
```

They do not permit its reverse in the general resource model class. They
also do not let an ordinary resource `P(t)` prove `nabla a. P(a)`.

## Why simultaneous opening is necessary

`Lucifer.Nominal.Linear.Derives` records the smaller candidate with generic
right, generic left, and one simultaneous left/right opening. That candidate
has soundness, cut elimination and first-order conservativity. Nevertheless,
Lean proves that it cannot derive the displayed two-assumption sequent for
a concrete predicate, even with cut. The sequent is valid in every cofinite
model of that candidate.

The underivability argument translates every candidate proof into a
first-order proof replacing `nabla` by existential quantification. Two
independent existential witnesses can own different singleton bags. Their
combined bag cannot be the double of any one singleton. This gives a precise
diagnostic, rather than treating failure of a proof search as underivability.

The simultaneous rules are a strict extension of that candidate. The checked
`synchronizationStrict` theorem pairs a cut-free proof in the revised calculus
with underivability in the candidate. The candidate is retained as a separate
subcalculus so the reason for the stronger rules remains machine-checkable.

## Semantic soundness

A `Linear.Model N` contains a first-order resource model and a supported
`NameDomain` for each designated nominal sort. A generic formula holds at
resource r when its body holds at r for every name outside some finite list.
The same environment and resource are used throughout that cofinite clause.

For simultaneous opening, the proof first fixes the resource split witnessing
the entire context. It then unions the finite exception lists for the selected
assumptions. A name outside that union works for every fixed component.
`blockR` retains that common cofinite set; `blockL` chooses one witness from
it. Neither argument moves a fresh choice across an unfixed resource split.

Concrete models use finite bags, with addition or exclusive-or composition.
Both inhabit the model interface for any list N. The exclusive-or model
refutes

```text
nabla a. (P(a) ** P(a)) |- (nabla b. P(b)) ** (nabla c. P(c))
```

Each pair of name resources can cancel before the generic choice, while no
fixed resource can be every sufficiently fresh singleton. Further concrete
countermodels refute copying and discarding a strict token, and generalizing
an arbitrarily chosen named resource. The empty context cannot derive zero.

The model interface specifies finite name supports for values. It does not
yet specify a full finite-permutation action on arbitrary resources and
formula interpretations. That nominal-set interface is separate unfinished
work, not a hidden assumption in soundness.

## Cut elimination

The cut invariant quantifies over every typed substitution of a producer,
so it survives moving beneath ordinary and generic binders. For a generic
cut it additionally quantifies over any list of other bodies opened alongside
the principal assumption. This stronger invariant is needed for the new
simultaneous rules.

- A principal cut opens the producer and consumer with the same variable,
  cuts on the strictly smaller body, joins their lists of bound assumptions,
  and reconstructs one simultaneous rule. Permutations restore the exact
  producer and consumer contexts.
- A commuting cut in an unselected side context raises the producer and its
  substitution. A commuting `blockL` producer raises the entire consumer.
- The occurrence argument distinguishes a selected bound assumption from an
  ordinary side assumption and cancels exactly one occurrence. Equal bodies
  do not collapse.
- Exponential multicut can temporarily remove a bang from an opened body as
  well as from the ordinary side context. `restorePrefix` restores the bound
  assumptions while leaving the intended side occurrences removed. Reusable
  producer contexts are weakened or contracted only under the existing rules.

Every full derivation has a cut-free proof of the identical sequent. Both
proof modes are conservative over the embedded first-order calculus. One
conservativity proof erases generic binders to a fixed closed instance;
this is a syntactic retraction, not the semantics of `nabla`. It uses the
existing first-order signature's nullary symbol at every sort. Freshness
constraints cannot be added without revisiting this retraction and the
substitution invariant.

The obstruction is concrete. In the history `x, #a`, the raw typed
substitution identifying a with x would turn newest-name freshness into
self-freshness. `NameModel.noEarlierCapture` already proves that this
substitution is not a legal history map. The current cut invariant ranges
over all typed substitutions, including that map. Integrating freshness
therefore requires a new invariant over legal history maps and a scope-removal
proof that remains valid through simultaneous opening and bang multicut.
The later [scoped extension](scoped-nominal-logic.md) establishes those
results using legal history maps and empty-block scope discharge. It adds
freshness tests under every connective. The subsequent
[equational extension](equational-nominal-logic.md) supplies general equality
rewriting and contradictory-constraint elimination with those new cut arguments.

These are proofs in `Prop`, not executable certificate normalization. The
new formulas and rules do not yet have certificate data or a parser.

## Completeness boundary and remaining integration

Simultaneous opening resolves the identified generic tensor gap. It does not
establish semantic completeness. `cofiniteResourceIncomplete` proves that the
pointwise resource model class remains incomplete: additive distributivity
is valid there but underivable, by first-order conservativity and the checked
six-element algebra countermodel. A complete class for the extended calculus
must still permit nondistributive additive interpretations.

The full-logic milestones still include:

- Integration with higher-order terms and formula-level predicate binding.
- Inductive definitions and datatype binders inside ordinary formulas.
- A coherent finite-permutation model interface and an appropriate algebraic
  completeness theorem for the combined logic.
- Certificates and executable normalization for the new rules.

The parser remains deferred. None of these remaining results is assumed.

## Verification

The regression suite covers principal block/block cuts, block/single-rule
cuts, commuting cuts through side contexts, promoted multicut with a bound
bang, multiple nominal sorts, nested ordinary quantification, all finite
context synchronization, and the concrete negative results. The 172 new
public definitions and theorems have printed axiom reports and checked bounds.
Principal soundness, cut elimination, conservativity and countermodel results
use only `propext`, `Classical.choice` and `Quot.sound`. No project axioms or
proof placeholders are introduced.

[Syntax](../lucifer/Lucifer/Nominal/Linear/Syntax.lean),
[rules and substitution](../lucifer/Lucifer/Nominal/Synchronized/Derivation.lean),
[cut proof](../lucifer/Lucifer/Nominal/Synchronized/Cut.lean),
[soundness](../lucifer/Lucifer/Nominal/Synchronized/Soundness.lean),
[conservativity](../lucifer/Lucifer/Nominal/Synchronized/Embedding.lean),
[metatheory and examples](../lucifer/Lucifer/Nominal/Synchronized/Metatheory.lean),
[completeness boundary](../lucifer/Lucifer/Nominal/Synchronized/CompletenessBoundary.lean),
[candidate separation](../lucifer/Lucifer/Nominal/Linear/Synchronization.lean).
