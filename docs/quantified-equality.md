# Equality congruence with impredicative predicate binders

## Checked boundary

The quantified judgment now includes general term-equality rewriting through
arbitrary predicate parameters, all propositional connectives, term and predicate
quantifiers, and shared generic blocks. Its extended `soundness`,
`candidateFundamental`, `cutElimination` and `cutAdmissible` theorems are checked.
They use only `propext` and `Quot.sound`. The resource model class is unchanged.

This closes the predicate-congruence gap left by the assumed-fact extension.
It does not add inductive definitions capturing the new predicate binders.
Fixed inductive leaves still lack unfolding/induction rules in this judgment.
The subsequent [encoded induction](quantified-induction.md) and
[deep integration](deep-legacy-embedding.md) provide that integration.
[Combined algebraic completeness](combined-algebraic-completeness.md) now covers
all these core rules in mixed-history linear doctrines. The later
[certificate algorithm](quantified-certificates.md#total-executable-cut-elimination)
handles cuts involving equality rewriting.

## Explicit rewrite certificates

`InstanceEquality h fs a b` describes two instances of one deep formula body.
Its term assignments are pointwise equal according to `Equational.Entails`
in the target history with finite assumptions `fs`. Its captured predicate
replacement is identical on both sides. The assignments need not be equal
as Lean functions; the equational derivations justify their object equality.

The rule is:

```text
InstanceEquality h fs A B     G |- A
-----------------------------------
          facts(fs), G |- B
```

The fact prefix is pure. Each occurrence of the linear context `G` remains
present exactly once. The rule carries a syntactic equational certificate,
not an assumption of semantic validity or object cut admissibility. It is
available in both proof modes and remains a permitted conversion step in
cut-free proofs.

`InstanceEquality.transport` preserves certificates under legal mixed-world
maps. `InstanceEquality.term` builds a certificate for replacing one typed
term in any formula context. `InstanceEquality.predicate` handles arbitrary
typed argument tuples. `Derives.rewriteTerm` and `predicateCongruence` expose
these instances as proof rules. The assumed-fact world interface shares its
existing fact prefix using pure contraction, without changing linear inputs.

## Candidate invariant

Representation of a predicate label alone does not imply equality invariance.
`Parameter` and `Assignment` now additionally require `RespectsArguments`.

A parameter is interpreted over a world containing its formal arguments
followed by its captured declarations. `ArgumentEquality` compares two legal
actions out of that world. It requires:

- Equationally equal images of every term variable under a finite target theory.
- Literally identical images of captured term variables.
- Literally identical predicate replacements.

`RespectsArguments` transfers membership between these actions after adding
the target theory as pure test resources. It does not permit changing captured
nominal identities, duplicating linear resources or identifying unrelated names.
The relation's fields use extracted maps; their types introduce no axioms.

Predicate quantification still ranges over arbitrary represented candidates
satisfying this law. It is not restricted to interpretations of formulas.
Canonical proof candidates satisfy the law by the explicit rewrite rule.
`interpretationRespectsArguments` proves it for every actual formula witness.
Thus the new condition is discharged at both eigenparameters and impredicative
instantiation, rather than being assumed for the witness being constructed.

## Congruence and the cut argument

`UnderFacts fs x y` expresses conditional inclusion of candidates in every
future world, with the same fact theory transported to that world. Its closure
proof moves the pure tests into the continuation. Saturation admits fact
weakening and contraction independently of any particular represented formula.

Conditional inclusion is preserved by tensor, additives and the exponential.
For implication the domain relation is reversed; the domain and codomain uses
share the pure theory by contraction. Both original linear contexts remain.
Universal and existential candidates compare bodies at the same arbitrary
term or predicate witness. Generic blocks lift the theory into one shared
fresh world and move only its weakened pure prefix across the opened bodies.

`Assignment.EqualTerms` compares two term assignments while retaining identical
predicate labels and values. `interpretationEqualTerms` proves conditional
congruence by structural induction on the deep formula. Its predicate case uses
the parameter law. Its fact case composes equational entailments. Its fixed-leaf
case uses the syntactic rewrite certificate. Its binder cases use the same
arbitrary witnesses, so no induction on instantiated formula size occurs.

For captured replacements, `Assignment.argumentsEqual` shows that equal capture
actions give literally equal transported labels and candidate values. This
reduces witness respectfulness to `interpretationEqualTerms` and closes the
apparent circularity between predicate quantification and congruence.

The new fundamental-lemma case is `Realizes.rewrite`. A realizing fact context
may be an arbitrary finite theory `es` entailing the requested facts, rather
than the literal source prefix. `instanceEqualityRealizes` first replaces the
certificate's fact assumptions by that supplied theory. Conditional candidate
inclusion then transfers the realized conclusion. This handles a principal
cut where an equality is proved before being consumed by rewriting.
Naturality and continuation saturation handle the commuting interactions;
the existing fundamental induction still handles arbitrary explicit object
cuts. No earlier cut theorem or resource semantics enters this proof.

## Independent resource soundness

`InstanceEquality.meaning` uses equational soundness to prove equality of the
two substituted term environments. Independent formula substitution and
predicate replacement agreement then identify the formula interpretations.
It does not use candidates or cut elimination.

`rewriteSound` splits the interpreted context into its pure fact prefix and
linear remainder. The prefix establishes the certificate assumptions and is
discardable. The existing stable resource interpretation accounts for that
discard, after which the premise proof and interpretation equality supply the
conclusion. No new laws are imposed on the supported resource models.

## Verification

The increment adds 13 regression statements and 69 printed, checked dependency
bounds. The checks cover tuple rewriting (including repeated arguments), an
arbitrary formula context, conversion equality, term/predicate/generic binders,
full-mode cuts through rewriting and fact production, mixed-world transport,
the side-world API, and failure of ordinary resource copying.

All new declarations are bounded by `propext` and `Quot.sound` except the
concrete negative resource-copy example, which additionally uses
`Classical.choice` through its existing countermodel. The principal soundness
and cut theorems retain their previous bounds. Dependency traversals also check
that candidates do not depend on resource semantics or an earlier cut theorem,
and resource soundness does not depend on candidates or cut.

Root `make check` builds the library, runs the regressions and CLI checks, and
checks ASCII and the dependency audit. This increment changes no parser and
implements no other toolkit component.
