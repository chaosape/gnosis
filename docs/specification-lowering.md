# Checked compilation of recursive specifications

`HigherOrder.Nominal.Inductive.Mutual.Lowering` compiles supported fragments
of the existing typed predicate-template language into actual family calls
of the simultaneous kernel. Successful compilation has checked source-level
fold, unfold and induction rules, and preserves the specified least fixed
point in every supported resource model.

These are derived constructions in the existing calculus. They introduce
neither a primitive inference rule nor an object predicate quantifier. The
compiler is deliberately partial: an unsupported input produces `none`.
Rejection does not mean that the input is inconsistent or semantically
meaningless. It means this translation does not handle it.

## Direct family compilation

`closed` detects the absence of external predicate holes. Local recursive
calls inside a closed local definition are permitted. `accepted` admits:

- External predicate calls, fixed formulas, tensor, both additives, bang,
  universal and existential term binders, and generic nominal binders.
- Implication with a closed domain and an accepted codomain.
- A local fixed point whose body is closed over the external predicate slots.

`lower` translates a checked template to a strictly positive `Mutual.Body`.
`lowerFill` proves literal equality between filling this body at any new
formula assignment and instantiating the source template. Closed subformulas
are instantiated at a fixed assignment, and `closedInstantiate` proves that
this choice has no effect. No logical premise is inserted by the compiler.
Compilation commutes with typed term substitution. The closed-expression
lemmas also check independence from predicate replacement.

`checkFamily` checks every slot in a heterogeneous finite signature. The
selected component cannot hide an unsupported body in another coordinate.
`compileFamily` returns the whole declaration only after all checks succeed.
The slot signature records predicate identities and arities; it is not a
linear resource context and does not change the context exchange rules.

`sourceFold`, `sourceUnfold`, `sourceIntro`, `sourceEliminate` and `sourceApply`
state rules using the source templates. Induction requires a separate formal
world premise for every invariant component. Clients and producers may have
cuts; the resulting derivation is cut-free. The application theorem retains
exactly `G ++ D`, including repeated residual formula occurrences.

## Supplied predicate parameters

`Parameterized.Source` separates supplied parameter slots `Q` from recursive
slots `P`. Parameters can be arbitrary formulas of the simultaneous kernel,
including dependent nested solutions. The current check requires strictly
positive occurrences of both groups; it does not admit arbitrary negative
parameter occurrences.

`Parameterized.family` fixes the supplied parameters and solves only `P`.
It uses an auxiliary family with identity equations for `Q` to package the
operator, then captures `Q` before forming the recursive family. Solving all
auxiliary equations jointly would incorrectly choose the least values for
the supplied parameters. The semantic theorem explicitly uses the sliced
inner operator, with the caller's supported parameter valuation held fixed.

Checked examples include:

```text
List Element = one + Element ** List Element
Identity Parameter = Parameter
```

`listBuild` accepts exactly `n` occurrences of `Element`, for any natural
number `n`. A list element can itself be a three-level nested definition.
The identity example preserves a supplied `one`, and token countermodels
rule out copying or discarding a supplied linear parameter. These are
resource specifications; no programming-language datatype has been added.

## A captured local fixed point

The separate `NestedRoot` pass handles a singleton recursive equation:

```text
X = mu Y. body[X,Y]
```

The local binder occurs at the root of the outer equation. Its argument
tuple is explicit, and `X` and `Y` may have different formal arities.
`acceptedBody` requires direct-supported templates at fixed leaves, a closed
implication domain, and recursively supported local bodies. It retains
ordinary and nominal binders and both recursive identities.

The translation extracts the local binder into a joint declaration:

```text
X = Y args
Y = lowered body[X,Y]
```

`capturedFill` proves that the captured inner family has exactly the source
local body's instances. `equalFamily` derives cut-free implications between
fixed points of families with equal filled bodies, using the target family
as the induction invariant. Together with the checked syntactic Bekic
theorems, this supplies source fold, unfold and induction for the compiled
outer call. `applyResult` checks source invariant obligations and preserves
every producer and residual resource.

This handles both seeded and unseeded recursive examples. A checked example
uses a nullary inner predicate and a unary outer predicate, with existential
quantification at the captured call. The unseeded example agrees with the
older semantic specification and is empty in every supported model.

This pass does not yet extract a captured binder from an arbitrary position
in a template, recursively extract arbitrarily many captured binders, or
compile non-strict positive recursion. The finite block-hierarchy API in
`Mutual.Nested` is more general than this automatic source translation.

The subsequent [contextual extraction](contextual-extraction.md) pass now
handles a finite group of local definitions referenced inside supported
equation contexts. It accepts explicitly separated contexts and local bodies,
with checked source rules, semantic agreement and presentation independence.
The root pass described here retains its simpler interface. Deeper captured
binders and automatic extraction from arbitrary template trees remain open.

## Soundness, cut and independent semantics

No new constructor has been added to `Derives`. All generated calls are
formulas of the existing simultaneous kernel, so its soundness and cut
elimination theorems apply directly. The derived application rules use that
established admissible-cut theorem. Their principal case uses the source
induction obligations translated into target obligations; commuting cuts
are already covered by the target calculus. No new unproved cut case is
hidden in the compiler.

The semantic results are separate proofs over arbitrary supported valuations,
not only meanings of syntactic assignments:

| Declaration | Checked agreement |
| --- | --- |
| `lowerEvaluation` | Body evaluation equals source template interpretation |
| `lowerFamilyOperator` | The complete compiled and source operators are equal |
| `lowerFamilyMeaning` | Their supported least fixed points are equal |
| `Parameterized.familyMeaning` | Only recursive coordinates are solved, at fixed supplied parameters |
| `NestedRoot.innerProjection` | The captured inner coordinate equals the source local least fixed point |
| `NestedRoot.outerOperatorAgreement` | The nested outer operator equals the source singleton operator |
| `NestedRoot.resultMeaning` | The compiled call denotes the source nested least fixed point |

`NestedRoot.singletonOperator` proves singleton-family/relation least-point
agreement by semantic induction in both directions. The nested result then
uses supported Bekic decomposition. Transitive dependency audits exclude
object derivations, continuation candidates and cut theorems from these
semantic proofs. Separate audits exclude resource soundness and resource
least fixed points from the source proof rules.

## A proved limit of direct translation

The source variance checker accepts the positive template:

```text
(X -o zero) -o zero
```

`noExactDoubleNegative` proves that no body in the current strictly positive
grammar fills to that exact formula for every assignment of `X`. The proof
compares the assignments `one` and `zero`: a primitive implication body's
fixed domain cannot vary with the recursive assignment.

This is a literal syntactic non-representability theorem. It is not semantic
non-definability, a refutation of positive recursion, or a proof that an
equivalent indirect encoding is impossible. `positiveNotAlwaysDirect` makes
the corresponding compiler limitation explicit. Supporting such recursion
requires a justified indirect encoding or a larger body grammar with its
own candidate preservation and cut proof.

## Validation and remaining work

The extension has 19 modules, 41 theorem regressions, 7 compiler execution
checks, and 139 public declarations with printed and enforced axiom bounds.
Of those declarations, 27 use no axioms, 44 use only `propext`, 46 use
`propext` and `Quot.sound`, and 22 additionally use `Classical.choice`.
The last group consists of semantic compatibility and negative model
results, including the supplied-parameter semantic definition. Choice is
inherited from the existing supported semantic machinery and older
well-founded formula interpretation; it is absent from the new source
proof rules and the compiler's executable definitions. No project axiom
or incomplete proof is introduced.

Validation from the repository root passed: `lake clean` followed by
`lake build` completed all 944 jobs, and `make check` passed the ASCII scan,
library build, complete Lean regression suite, certificate CLI tests and
axiom/dependency audits. Lean warnings remain enabled and are treated as
errors. The 7 executable checks run the Option-returning compilers on
successful, unsupported and heterogeneous examples; they supplement the
general correctness theorems rather than replacing them.

The full intended logic remains unfinished. Outstanding work includes
general source-template recursion, object predicate quantification with
support-aware eigenvariable worlds and a cut proof, generalized algebraic
completeness for the combined nominal inductive calculus, and complete
beta/eta automation. Higher-order/nominal/inductive executable proof
normalization also remains open. The specification parser is still deferred.
