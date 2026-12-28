# Recursive extraction of captured local definitions

This page describes the strict `Mutual` compiler. The later
[positive fixed-point calculus](positive-fixed-points.md) supplies signed
non-strict bodies with soundness and cut elimination. That larger grammar is
not yet integrated into this automatic source-tree API; existing outputs
embed into the larger calculus with proofs and meanings preserved.

`Mutual.Lowering.Deep` compiles the existing template-family syntax with
arbitrarily deep captured local binders in its supported strictly positive
grammar. `Mutual.Lowering.Dependent` supplies the dependency representation,
source proofs and independent resource semantics used by this pass.

The previously rejected example `mu Y. (mu Z. X)` now compiles directly.
Callers supply the original equations, not a hand-written dependency chain.
The support check, compilation, exact reconstruction, source rules and
semantic agreement are all mechanized. This closes the deeper-capture gap
of the earlier `Automatic` pass. Non-strict positive recursion and actual
object predicate quantification remain separate unfinished features.

## Typed dependencies

`Dependent.Chain S N P Q` is a sequence of typed local declarations over
external predicate signature `P`. A new head declaration may refer to all
external slots, all earlier declarations in the tail, and its own recursive
identity. The tail cannot refer to the new head. This triangular dependency
invariant records lexical dependencies without conflating equal-arity slots.
The chain has no fixed depth bound. External equations may still be mutually
recursive: the acyclic restriction applies to extracted local dependencies,
not the enclosing family. This preserves the current source syntax: a local
body has its own recurrence constructor, while a template inside its fixed
part captures external slots. It does not introduce an additional mechanism
for a nested template to refer to an enclosing local self slot.

`bodies` translates every local body into the existing simultaneous body
grammar over `P ++ Q`. Typed injections distinguish external references,
earlier locals and the current local recurrence. `headFill` and `tailFill`
prove the corresponding formula-substitution equations. The representation
adds no inference rule or assumption about derivability.

`formulas c rho` sequentially forms the source local least points, starting
at the oldest declaration, at arbitrary outer formula assignment `rho`.
`templates c` expands the same chain as original source templates. The
`templatesInstantiate` theorem relates these presentations exactly.

Appending two chains adjusts the first chain's external references to its
own earlier locals. The second chain becomes older and is not captured by
those references. `templatesAppendLeft` and `templatesAppendRight` show that
expanding either injected component recovers its original source. Signature
ordering expresses dependencies; it does not make the linear context an
ordered logic. Linear exchange still preserves every assumption occurrence.

## Syntactic fold and leastness

`foldSteps` proves a cut-free fold for every local equation at the sequential
source assignment. `least` proves that any assignment satisfying every local
invariant step bounds the entire sequential assignment by cut-free proofs.
Its induction invariant is essential:

1. Apply the tail induction hypothesis to obtain implications for all earlier
   locals.
2. Transport these implications positively through the newest body's step,
   leaving external predicates and the newest invariant unchanged.
3. Apply the existing local least-point induction rule to that transported
   step.

The resulting `innerToFormulas` and `formulasToInner` proofs compare the
simultaneous inner solution with the sequential source formulas. Enclosing
specifications then obtain source fold, unfold, induction, elimination and
application through the existing dependent block encoding.

These are derived rules in the already checked simultaneous calculus.
Principal application cuts compose the producer with the invariant proof;
existing admissibility removes them. Commuting cases, including ordinary and
nominal binders, remain cases of that calculus's established cut theorem.
`sourceApply` preserves exactly `G ++ D`, including duplicate residual
assumptions, and accepts equality evidence in the client's shared world.
No new primitive cut case is asserted without proof. These results prove
cut-free derivability, not an executable cut elimination algorithm.

## Independent resource semantics

`Dependent.meaning` independently defines the sequential source solution
using supported semantic least fixed points. `semanticFold` proves that it
is a simultaneous prefixed assignment. `semanticLeast` proves it lies below
any simultaneous prefixed assignment, by induction on the chain:

- Earlier sequential meanings lie below the earlier invariant components.
- Positive semantic transport moves the newest body to those components.
- The supported least-point induction principle handles the newest component.

Consequently `innerMeaning` identifies the simultaneous inner least point
with the sequential source solution at every supported external valuation.
This is not obtained from object cut elimination or a representability
assumption about semantic predicates. `templatesMeaning` separately relates
the expanded source syntax to that solution. The source and compiled outer
operators agree at every valuation, so their least points agree as well.

## Recursive compiler

`Deep.supported` and `bodySupported` recurse mutually through templates and
local bodies. Holes, fixed formulas and local recurrence are supported.
Tensor, both additives, bang, ordinary universal/existential quantifiers,
and generic quantifiers recurse into their children. Implication preserves
a domain closed over external predicate slots and processes its codomain.
A local `mu` recursively processes its body before adding its own declaration.
There is no fuel bound or depth-specific theorem.

`Plan` and `BodyPlan` contain an extracted chain, an accepted context and an
exact syntactic reconstruction equation. Every constructor proves its own
reconstruction. Branches merge chains using the append theorems. Ordinary
and nominal binders preserve argument scopes. At a local binder, the extracted
body's dependencies become earlier declarations and the local itself becomes
the newest declaration. Its replacement occurrence retains its argument tuple.

`prepare` and `prepareBody` construct plans from successful checks. `extract`
and `extractBody` return options with exact success/failure characterizations.
`prepareFamily` handles every equation of a heterogeneous outer signature,
including an empty family. `compileSuccess` relates successful family
compilation to the executable check. `sourceBody` proves that expanding the
generated dependent specification gives every original input equation.

`preparedCount` and `preparedBodyCount` count all extracted local binders,
including binders inside local bodies. Equal-looking binders are not merged.
Closed negative domains and embedded old formulas are preserved directly,
so their internal binders are not included in this count.

The public source rules use the original `f.body i`. `sourceOperator`,
`resultMeaning` and `compileMeaning` prove exact supported semantic agreement
with that original family. `automaticSupported` and
`automaticFamilySupported` include every input accepted by the earlier pass.
`automaticEquivalent` compares their resulting formulas in both cut-free
directions. `manualEquivalent` compares the new result with a supplied
chain when its expanded source passes the new check.

## Checked boundary

The compiler handles the complete recursive grammar defined by `supported`
and `bodySupported`. Positive variance alone still does not imply acceptance.
In particular `(X -o zero) -o zero` remains unsupported. The earlier literal
body-filling obstruction is unchanged; this is not a semantic
non-definability result. Negative captured domains are rejected even inside
deep local bodies, and an unsupported equation in a family tail is rejected.

No object predicate binder, support-aware predicate eigenvariable world,
impredicative cut theorem, or new algebraic completeness theorem is supplied
by this translation. The existing object syntax remains the strictly
positive simultaneous calculus. The specification parser stays deferred.

## Validation

The extension adds 18 modules, 70 theorem regressions, 18 executable checks
and 196 audited public declarations. General tests cover every finite depth,
source reconstruction, semantic agreement, source theorem application,
compiler compatibility, heterogeneous ordinary/nominal capture and exact
resource multiplicity. Executable tests include depth 16, branching chains,
old compiler inputs, empty families and rejection paths. Concrete token
countermodels prove failure of unrestricted discarding and duplication for
the compiled tower at every depth.

The new declarations have these checked axiom bounds:

- 57 use no axioms.
- 29 use only `propext`.
- 92 use `propext` and `Quot.sound`.
- 18 additionally use `Classical.choice`, inherited by semantic least-point
  results and resource counterexamples.

There are no project axioms or incomplete proofs. The compiler and source
rule declarations do not depend on choice. Transitive dependency audits
exclude object derivability, candidates and cut from the semantic proofs;
exclude resource soundness and resource least points from the source-rule
proofs; and exclude both from the executable compiler and reconstruction
proofs. These checks inspect declaration values as well as their types.

Validation passed from the repository root: `lake clean`, a clean `lake build`
with all 1,014 jobs, and `make check`. The latter passed the ASCII scan, full
Lean regression suite, certificate CLI tests and all axiom/dependency audits.
Warnings remained enabled and were treated as errors.
