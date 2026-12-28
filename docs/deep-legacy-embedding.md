# Deep integration of the legacy positive calculus

This increment completes the proof and resource-meaning bridge from every
`Inductive.Positive` formula and derivation to `Binding.Quantified`. It also
connects the existing recursive source compiler to deep quantified formulas.
The implementation is in `Induction/Family/Deep/`.

## Checked statements

- `embed` recursively expands every legacy formula constructor. A simultaneous
  fixed point becomes the existing impredicative finite-family encoding.
  `embedExpanded` proves that only atoms, units and equality/freshness tests
  remain as fixed leaves. There are no hidden compound or inductive leaves.
- `embedSubstitution`, `embedRename`, `embedReplace`, `patternFill` and
  `constructorBody` establish literal syntax equalities. The translation is
  independent of free target predicate parameters. Family positivity is
  checked, including non-strict positive occurrences and nested fixed points.
- `derivation` takes an arbitrary old derivation, in either proof mode, and
  returns a cut-free proof of its translated sequent. `derivationMode` also
  preserves the requested mode. Neither theorem uses legacy cut elimination
  or any resource interpretation.
- `embedMeaning` preserves resource meanings for every old formula, every
  supported model and every environment. No legality premise is required for
  this equality. `patternMeaning`, `bodiesMeaning` and `leastAgreement` extend
  the comparison to signed equations and simultaneous least points.
- `translatedSoundness` proves resource soundness in the original semantics
  for any quantified proof of a translated sequent, even with impredicative
  intermediate formulas. `sourceSoundness` re-establishes legacy soundness
  through the bridge and core, without using the legacy soundness theorem.
- `Compiler.proof` transports every earlier strict mutual derivation through
  the signed calculus into a cut-free quantified proof. `Compiler.compile`
  emits deeply expanded formulas for every accepted input of the existing
  recursive source-tree compiler. `compileSuccess` retains exactly that
  compiler's accepted domain; `compileMeaning` preserves its source meaning.

## Contexts and proof cases

The old ordered ordinary/fresh history is embedded unchanged into the mixed
history, with no free predicate declarations. `historyTerms` checks the term
projection. Assumed facts form the existing pure prefix. Tensor and implication
left may share this prefix; only its facts are contracted. Linear contexts
retain ordering up to explicit permutations and retain multiplicity exactly.
Generic blocks retain a single shared fresh declaration for their selected
resources. Facts and resources are never identified.

A translated induction step starts in its original formal-parameter world.
`instantiateParameters` transports it to any mixed target history using an
explicit syntactic world map. Each simultaneous invariant obligation is supplied
before induction is applied. Pointwise equal argument lists are connected by
an `InstanceEquality` certificate and the established rewrite rule. Atomic
argument congruence is also derived using typed formal parameters; no new
primitive equality rule is added.

The fold case uses `constructorBody` to identify the translated premise with
the encoded family's body. The induction-left case uses encoded simultaneous
induction, argument rewriting and core cut admissibility. The source cut case
uses core cut admissibility directly. Other source rules are transported
structurally. All results lie in the existing cut-free judgment, so principal
and commuting cuts are covered by the quantified core's candidate proof; there
is no additional primitive fixed-point cut case.

## Resource agreement and dependencies

Meaning equality is proved by mutual structural recursion on old formulas and
patterns. At a fixed point, equation agreement connects the old supported
least point with the new impredicative least point. Independent semantic
minimality gives one inclusion. Derived closure, core soundness and old semantic
leastness give the other. Ordinary parameter histories admit every environment,
which removes a legality restriction from formula-meaning equality without
changing the actual history of any translated derivation.

The principal deep translation, proof transport, expansion and formula-meaning
theorems use only `propext` and `Quot.sound`. The older source compiler's semantic
agreement adds `Classical.choice`; so do the concrete bag countermodels.
Individual dependency bounds and transitive graph audits distinguish:

- Syntax, filling, positivity and compiler code from proofs and resource models.
- Proof transport from resource models and all legacy cut theorems.
- Meaning preservation from legacy soundness and legacy cut theorems. It may
  use the quantified core's independent soundness and established cut theorem.

There are 14 new modules, 33 regression proofs and 131 individually audited
declarations. Regression
coverage includes explicit source cut, duplicate context occurrences, universal
and existential rules, shared generic blocks, assumed and atomic equality,
non-strict simultaneous and nested induction, equal induction arguments,
arbitrary-depth compiler inputs, heterogeneous binders and retained compiler
rejections. Concrete countermodels forbid discarding and duplication of both
atomic and encoded inductive resources, and forbid an unfounded induction seed.

## Remaining boundaries

This is a proof-preserving embedding, not a proof of full conservativity of the
impredicative calculus over the old positive calculus. The older automatic
source-tree compiler still accepts its strict grammar; this bridge does not
extend discovery to every signed source tree. The subsequent
[direct signed source elaboration](signed-source-elaboration.md) now closes
that separate gap for every existing positive Template System. Direct signed
equations and their nested blocks have checked elaboration and derivation
transport, now also with [exact core positivity checking](quantified-positivity-checking.md).

The subsequent [combined algebraic completeness theorem](combined-algebraic-completeness.md)
now covers the deep encoding in a generalized mixed-history doctrine class.
The cut theorem here establishes proof existence in `Prop`. Later work
checks beta/eta conversion, total executable cut elimination and
[termination of innermost cut elimination](quantified-certificates.md#termination-of-innermost-cut-elimination).
Termination of the original sweep alone remains open. The specification
parser remains deferred.

## Verification

`lake clean` followed by `lake build` passed all 1366 build jobs. The subsequent
`make check` passed the ASCII scan, full build, regression proofs, CLI tests,
individual axiom bounds and transitive dependency audits. Lean warnings remain
enabled and are treated as errors. No proof placeholders or project axioms
were introduced.
