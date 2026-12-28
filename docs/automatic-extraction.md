# Automatic extraction from predicate-template families

This page documents the earlier `Automatic` pass. The newer
[recursive extraction pass](recursive-extraction.md) includes its accepted
domain and resolves the deeper-capture rejection described here. Both passes
remain checked; the earlier rejection examples still specify the earlier API.

`Mutual.Lowering.Automatic` accepts the existing predicate-template family
syntax directly. It discovers local binders inside equation contexts,
collects their declarations, adjusts their typed references, and invokes the
checked contextual extraction pass. Callers no longer need to supply the
local catalogue or partition each equation into a context and local bodies.

Successful compilation has a literal source reconstruction proof, source
fold/unfold/induction rules, and independent equality with the original
family's supported least-fixed-point meaning. The compiler remains partial:
its precise local-body restriction is described below.

## Accepted syntax and execution

`supported` accepts holes and fixed formulas; tensor, both additives, bang,
universal and existential term quantification, and generic nominal
quantification compose recursively. An implication's domain must be closed
over the external predicate slots; the codomain is processed recursively.
A local `mu` is accepted when its body passes `NestedRoot.acceptedBody`.

The pass does not recurse into such a local body's unsupported captured
binders. It rejects them. The template

```text
mu Y. (mu Z. X)
```

with captured external predicate `X` is a checked positive but unsupported
example. Non-strict positive recursion such as `(X -o zero) -o zero` is
also rejected. Acceptance and positive variance are separate properties.

`prepare` constructs a checked translation from a successful Boolean test.
`extract` returns it as an `Option`. `extractSuccess` proves that success is
exactly the executable support test, while `extractNone` characterizes
failure. No fuel, unchecked cast, classical selection, or fallback axiom
is used. `supportedSubstitution` proves that typed term substitution does
not change the support decision.

## Exact reconstruction and typed catalogues

`Catalogue S N P Q` stores a finite typed group of local declarations, all
capturing the original external predicate signature `P`. Each declaration
has a checked local body. `Lifted a` stores a context over `P ++ Q`, a
catalogue, context acceptance, and the equation:

```text
expand catalogue context = a
```

This is equality of explicit source syntax, not merely semantic agreement.
Every executable constructor proves it. The catalogue does not acquire
ambient linear resources or object proof premises.

Binary connectives append the two local catalogues. Typed left and right
injections reindex the corresponding contexts. `expandLeft` and `expandRight`
prove that replacing the adjusted references recovers the original branch.
External predicate references use `expandOuter`, which proves they remain
external. Ordinary and nominal binders preserve the catalogue and apply the
same binder to the extracted context. A local fixed point contributes one
new typed coordinate and keeps its actual argument tuple at the occurrence.

Closed implication domains are preserved directly. Extracting their local
binders as negative recursive coordinates would violate the target's strict
body grammar. The reconstruction and closed-renaming proofs justify the
chosen treatment.

`preparedCount` proves that each encountered local binder outside such a
preserved domain contributes exactly one coordinate. Equal-looking binders
are not silently merged. Two binders of the same arity remain separate
slots; these signature slots are unrelated to exchange of linear assumptions.

## Whole families and original source rules

`prepareFamily` traverses every outer equation in a heterogeneous signature.
It merges catalogues across equation boundaries while retaining the outer
predicate identities. Its `FamilyLifted.sourceBody` theorem proves that
expanding the generated structured specification recovers every original
family equation. Unsupported equations cannot be hidden in an unselected
tail of the family.

`plan` prepares a whole family and `compile` returns the resulting outer
formula assignment. `compileSuccess` and `compileNone` characterize its
success and rejection. The family compiler handles the empty signature too.

The source rules mention `f.body i` from the original input family:

- `sourceFold`, `sourceUnfold`, and `sourceIntro` introduce and unfold the
  compiled calls with their original source equations.
- `sourceInduction` requires an invariant step for every outer component.
- `sourceEliminate` accepts argument-equality evidence in the client's
  shared world and preserves the residual assumptions.
- `sourceApply` accepts producers, invariant steps and clients in either
  proof mode, returning cut-free derivability with exactly `G ++ D`.

No primitive inference constructor is added. These proofs use the established
contextual extraction rules and simultaneous cut theorem. Principal theorem
application uses the original invariant obligations after reconstruction;
commuting cut cases remain those of the checked target calculus. The result
is cut-free proof existence, not executable cut elimination of these proofs.

## Independent semantic correctness and compatibility

`sourceOperator` derives equality of the reconstructed and original source
operators from literal source reconstruction, at every supported valuation.
`resultMeaning` combines this with the independent contextual extraction
semantics. `compileMeaning` states that every successful returned assignment
has exactly the original family's supported least-fixed-point meaning.
There is no hypothesis that arbitrary semantic valuations are representable
by object formulas.

`directSupported` and `directFamilySupported` prove that the automatic pass
includes the entire accepted domain of the older direct compiler.
`directEquivalent` proves cut-free equivalence between their compiled
formulas. `manualEquivalent` similarly compares automatic discovery with a
previously supplied structured extraction whenever the automatic support
check succeeds. Their declaration layouts need not be identical.

The compiler's dependency audit excludes object derivations, candidates, cut
theorems, resource soundness and resource least fixed points. The semantic
audit excludes object derivations, candidates and cut. The source-rule audit
excludes resource soundness and resource least fixed points. These are
transitive dependency checks, not import-list conventions.

## Validation and remaining work

The increment contains 10 modules, 35 theorem regressions, 9 executable
compiler checks and 98 audited public declarations. Of these declarations,
32 use no axioms, 15 use only `propext`, 46 use `propext` and `Quot.sound`, and
5 additionally use `Classical.choice`. Choice is inherited by the three
semantic compatibility theorems and two resource counterexamples. It is
absent from the compiler and source-rule proofs. No project axiom or
incomplete proof is introduced.

Validation from the repository root passed: `lake clean` followed by
`lake build` completed all 978 jobs. `make check` passed the ASCII scan,
complete Lean regression suite, certificate CLI tests, and axiom/dependency
audits. Warnings remain enabled and are treated as errors. The executable
checks run both successful and rejected compiler paths; correctness for all
successful inputs is established separately by the general theorems.

Examples check automatic discovery in multiple outer equations; two same-arity
local binders under tensor; repeated syntactically equal binders; discovery
beneath universal, existential and generic binders with a three-argument
local arity; preservation of repeated residual resources; and token
counterexamples to discarding and duplication. Negative checks cover an
unsupported family tail, positive double negation, and deeper local capture.
The specification parser remains deferred.

Automatic discovery is now checked for all equation contexts accepted by
`supported`. Recursive compilation of deeper captured bodies is now supplied by
`Mutual.Lowering.Dependent` and `Mutual.Lowering.Deep`, with the richer
dependency representation and separate syntactic and semantic proofs. The
older catalogue and its acceptance contract remain unchanged. Non-strict positive recursion,
object predicate quantifiers with support-aware eigenvariable worlds and a
cut proof, and generalized algebraic completeness of the combined calculus
remain open. The full intended logic is not complete.
