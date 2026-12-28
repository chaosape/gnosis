# R18. Higher-order terms and generic names in R

## Decision from the investigation

Keep the checked first-order R calculus for the tensor milestone. Use
proof schemas for the two invariants tested below. For the quantified
milestone, prototype native simply typed terms and `nabla` in a separate
R judgment before changing the production rules. Use open syntax with
checked conversion as the reference domain for binding operations.
Do not add quantification over types containing reasoning propositions.

[R19](higher-reasoning.md) implements the separate judgment and checker.
The rest of this page records the original R18 investigation. The checked results are two proof
constructions in existing R judgments and isolated Lean experiments.
R18 itself added no R quantifier, declaration mechanism or checker rule.

| Expression | Intended meaning | Status |
| --- | --- | --- |
| `forall A : o` | A code for an SL formula at the specified scope | Sorted R data can represent syntax. The full SL encoding is open |
| `forall F : tm -> o` | A typed binding operation that constructs such codes | Candidate domain tested on a small typed grammar |
| `forall F : (tm -> o) -> o` | A term taking a binding operation as input | The experimental types permit nested arrows |
| `nabla a. B(a)` | A generic name, fresh for the joint support relevant to the judgment | Cofinite tests and conversion lemmas only |
| `forall I : state -> prop` | A quantifier over properties in R itself | Outside the proposal, as is `(state -> prop) -> tm` |

Abella's reasoning logic G permits function types and restricts types
containing `prop`. This makes `o` versus `prop` an important distinction.
See the [Abella tutorial](https://www.lix.polytechnique.fr/`dale/papers/abella-tutorial.pdf#page=5)
and the [two-level account](https://arxiv.org/abs/0911.2993).
Gnosis retains its own SL rules and resource semantics.

## Two reuse tests in ordinary R extensions

### Context predicates

In [LiftPredicate.lean](../logic/Logic/Reasoning/Specification/Propositional/LiftPredicate.lean),
`P` is any R formula of the T03 signature with one free context slot.
It may contain quantifiers. Substitution fills the slot under binders.

```
Lift(P,G) = exists L. Perm(G,L) and P(L)

(forall L U V. P(L) -> Part(L,U,V) -> P(U) and P(V))
->
(forall G X Y. Lift(P,G) -> Perm(G,append(X,Y)) ->
               Lift(P,X) and Lift(P,Y))
```

`liftOrderedLaw P` constructs this closed, free-mode R proof. It opens
one list witness for G, transports the permutation to that list, obtains
two ordered parts from T03b, then uses those parts as witnesses for X
and Y. `liftPerm` transports the property itself. `withMembers` takes
two membership facts to the same witness and applies a supplied list
lemma. No distinctness of the two members is required.

This implements part of the lifting plan from
[Gray and Nadathur, sections 4 and 5](https://arxiv.org/pdf/2407.06625#page=6).
It remains necessary to prove partition closure for each client.
Permutation invariance alone does not suffice. The proof uses T03's
16-operation judgment. A joint semantic realization of its last six
projections is still pending.

### Finite execution histories

[TraceInvariant.lean](../logic/Logic/Reasoning/TraceInvariant.lean)
uses generated lists of natural state codes, newest first. `Run` and
`I` are any two R formulas with one free list slot in that signature.
The empty family has a concrete generated-tree model. No recursive
equation for execution is assumed.

```
(Run([]) -> I([])) ->
(forall t s. Run(s :: t) -> Run(t) and (I(t) -> I(s :: t))) ->
forall t. Run(t) -> I(t)
```

`invariant` generates a closed R proof by structural induction on t.
`validInModel` checks it against the model. The second premise requires
prefix closure and preservation for every permitted extension. A caller
can insert an invariant about the latest state or the whole history.
The caller must supply the run description and prove those premises.
This example establishes neither a particular program semantics nor
termination.

In both tests the Lean construction takes formula syntax and returns an
R derivation. A future tactic can emit an instance for replay. There is
no binder for P or I in the resulting R sentence. Neither test requires
a single R theorem ranging over all semantic predicates. A requirement
to pass an unknown R property through another R quantifier would reopen
that decision.

## Why the arrow domain matters

The [typed trial](../logic/Logic/Reasoning/BinderTrial/Terms.lean) reuses
R's typed variables and renamings. It has name, object and formula-code
sorts, arrows, variables, atoms, application and lambda. It has one name
sort and no SL constructors. `Conv` gives explicit beta and eta evidence,
congruence and equivalence. Conversion is distinct from literal equality.
`Action.act_comp`, `Action.act_plug` and `Conv.act` handle nested binders.
Ordinary substitution fixes atoms. The technical action that closes an
atom is a proof device. It grants no permission to replace an earlier
fresh declaration arbitrarily.

[Transport.lean](../logic/Logic/Reasoning/BinderTrial/Transport.lean)
checks the exact condition for commuting atom abstraction with
substitution on **all raw terms**. Write `close(a,t)` for abstracting
the atom a, and `lift(sigma)` for crossing the new bound variable.

```
(forall t. close(a, subst(sigma,t)) = subst(lift(sigma), close(a,t)))
iff a occurs in none of the images of sigma
```

`Assignment.commutes_iff` proves both directions. Testing the equation
on a single source variable detects a captured image. If it maps to a,
the left side binds the occurrence while the right side keeps it free.
`generic_commutes` proves that every finite assignment admits a cofinite
set of safe choices. A particular chosen atom still requires the test.
This criterion concerns literal syntax, with one atom sort and no
predicate slots. It is not claimed necessary for a particular term
or for equality modulo conversion.

[Operations.lean](../logic/Logic/Reasoning/BinderTrial/Operations.lean)
tests the following condition on a syntax-building operation. Its input
is a simultaneous assignment to its formal arguments and captures.

```
subst(tau, run(F,sigma)) = run(F,compose(tau,sigma))
```

Require the equation at every target scope and for every ordinary
substitution, including open terms. Apply F to the identity assignment
to recover its body. `represent` proves that substituting into this body
recovers every application of F. `quote_interpret`, `interpret_quote`
and `forall_iff` give both directions for raw terms. `beta` and
`call_subst` connect unary calls to abstraction and substitution. This
does not establish a representation theorem for arbitrary operations
on conversion classes or for all supported semantic functions.

[Generic.lean](../logic/Logic/Reasoning/BinderTrial/Generic.lean) defines
`Generic p` by excluding a finite list of names and requiring p everywhere
else. For a test stable outside a known support, `Generic.oneFresh`
reduces it to one fresh observation. Opening two bodies at the same fresh
atom and closing it again reflects conversion, even under nested lambdas.
Eta then gives `Conv.genericExt` for function terms with arbitrary free
variables and codomain.

```
(nabla a. f a converts to g a) iff f converts to g
```

[Models.lean](../logic/Logic/Reasoning/BinderTrial/Models.lean) compares
two one-world R models of a single sort with a binary agreement relation.
Both interpret agreement by cofinite equality on atom arguments. The
closed R sentence is `forall f g. Agree(f,g) -> f = g`.

- `Probe.syntaxModel` proves it for syntax modulo conversion, sampled by
  application. `separate` checks that distinct atoms stay distinct.
- `Probe.supportedModel` refutes it for finitely supported functions.
  Let `g(n) = n`. Set `f(0) = 1` and `f(n) = n` elsewhere. Both commute
  with swaps fixing 0 and 1. Every fresh sample agrees, yet `f(0)` and
  `g(0)` differ. Restricting arbitrary functions only by finite support
  leaves the counterexample intact.
- `Probe.underivable` applies existing R soundness in both proof modes.
  The bare signature cannot justify this law. An R theory using the law
  will need a restricted domain or an explicit representation premise.

The relation in this probe is an ordinary R symbol. This is a test of
a proposed meaning of generic agreement. It does not refute the
soundness of R, G, SL or cofinite quantification.

## Shared names and definitions

One choice of a generic name must cover every occurrence in its scope.
`diagonal` and `noDiagonalSplit` distinguish `nabla x. x = x` from
`nabla x. nabla y. x = y`. `distinct` and `noUniversalExchange` separate
`forall y. nabla x. y != x` from `nabla x. forall y. y != x`. No general
instantiation of `nabla` at an arbitrary old name follows from the
conversion theorem.

For Q06, carry a single ordered SL history as an explicit index. Open
the selected formulas and any selected goal with one fresh declaration.
Take support from the whole judgment, including captures and the opposite
branch. A later variable can depend on an earlier name. An old variable
cannot acquire the new name by transport. Check any renaming of nominal
identities on the whole block. The permutation and substitution treatment
in [Nominal Abstraction](https://arxiv.org/pdf/0908.1390#page=7) is a
precedent. Formula-local renamings alone do not justify SL block transport.

### Proposed R rules

This was the R18 design. [R19](higher-reasoning.md) uses a finite list
of freshness observations under a common binder. Its cut proof substitutes
hypotheses. The introduction and elimination reduction discussed below is
a separate problem. Ordered SL histories remain part of Q06.

Use `h` for an ordered support history, `H` for reusable assumptions
and `up` for weakening across one new declaration. The following are
candidate natural deduction rules for R. SL retains its separate block rules.

```
h,a fresh ; up(H) |- B(a)
-------------------------
h ; H |- nabla x. B(x)

h ; H |- nabla x. B(x)     h,a fresh ; up(H), B(a) |- up(C)
-----------------------------------------------------------
h ; H |- C
```

The choice of a must avoid all prior dependencies, including the
support of any operation substituted for an older variable. It may not
escape into C. A principal introduction followed by elimination should
align the two fresh choices by a supported permutation, substitute the
proof of B(a) into the second branch, then remove the unused declaration.
Prove that last strengthening step. A proof may mention a even if its
conclusion does not. Commuting cases must cover reusable hypotheses,
quantifier instantiation and all induction premises. The semantic proof
must justify stability outside the support at each future world.
`Generic.oneFresh` supplies just the last observation given stability.

A candidate `forall` over arrows uses an ordinary eigenvariable for
introduction and a typed syntactic witness for elimination. A raised
variable declared after a may take a as an argument. Check beta and eta
with explicit conversion evidence. Neither rule licenses substituting
a Lean function that branches on the identity of an atom.

### Inductive and coinductive definitions

[FixedPoints.lean](../logic/Logic/Reasoning/BinderTrial/FixedPoints.lean)
uses persistent relations on R's Kripke frames. For every monotone
operator on them it proves the least and greatest equations, induction
and coinduction. Cofinite quantification of a family of operators
preserves monotonicity and world persistence. The progress example
requires a terminal state or an available move together with the
property at every successor. A self-loop satisfies the greatest solution
and fails the least. A negative equation `P iff not P` has no solution.

The R18 semantic proof quantifies over persistent relations in Lean.
R19 adds a strictly positive declaration grammar with explicit names,
the rules and checker, and proves monotonicity, conditional equivariance,
support and explicit cut elimination. It supplies no R predicate
quantifier. For more general definitions compare [stratification in G](https://arxiv.org/pdf/0908.1390#page=18)
and [Tiu and Momigliano's reducibility method](https://arxiv.org/pdf/1009.6171#page=12)
before designing further rules.

## Adoption tests

R19 covers the isolated judgment, substitution, cofinite rules,
strictly positive simultaneous blocks, independent metatheory and replay.
It also checks equivariance and one fresh name for the full grammar
under a uniform finite support condition on atomic tests. Closed generated equality,
permutation transport, [shared tensor](propositional-bridge.md) and
[indexed quotation](indexed-replay.md) are checked. Raising across
mixed histories and general first-order conservativity remain open. The initial
singleton admission test has been extended to homogeneous choices of
least or greatest solution for a whole block.

1. Keep the earlier T04 proof independent. At Q01 compare explicit
   codes and native binders on the same Q03-Q06 examples. Retain the
   explicit representation as a reference and fallback.
2. Separate generated data from parameter sorts. Current `DataRealization`
   requires every carrier to correspond to constructor trees. Establish
   a new induction theorem before mixing generated syntax with opaque
   function parameters or nominal domains. Preserve all old judgments.
3. Specify the typed signature, admissible atom sorts, equality and
   conversion evidence. Check application and abstraction under open
   assignments, including the chosen quotient or canonical representation.
   Show that accepted bodies are representable. Decide how empty domains
   and constants of base types are handled.
4. Define supported worlds, raising and controlled fresh extension.
   Prove substitution, equivariance, finite support and the one-fresh
   principle for each admitted formula. Require an explicit support
   proof when crossing a fresh name. Test a name visible only in the
   other branch, a nested predicate capture and a forbidden exchange.
5. Give the separate R judgment explicit evidence, independent model
   soundness, consistency and cut elimination. Analyze the principal
   generic case and commuting cases through induction. Prove embedding
   and conservativity claims separately. Check finite replay before
   adoption. Re-run both proof schemas here and the T14 theorem.
6. Admit recursive relations only after checking definitions and
   proving the derived or primitive rules, including cut and replay.
   Keep alternating least and greatest definitions outside R19.
7. Require two-way correspondence with the indexed SL reference.
   A shorter notation, a successful example, or model validity alone
   cannot replace this test.
