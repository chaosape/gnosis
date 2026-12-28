# Which specifications need context shape?

## Recommendation

Write local resource assertions in specifications. Put general
quantification over compatible frames in the meaning of a contract or
in a proved verifier rule. Reason about derivations and their contexts
at the reasoning level. The experiments below use Lean for that purpose.

Lean suffices for these mathematical examples. The [two-level plan](two-level-logic.md)
adds a separate requirement. Authors should be able to state and prove
these theorems in Gnosis itself. This calls for a reasoning judgment with
access to encoded syntax, while preserving the linear specification rules.

There are three distinct questions.

1. **What can a proof use?** A sequent contains formula occurrences in a
   shared declaration history. Exchange preserves their multiplicity.
2. **What can a program access?** An assertion describes a resource, such
   as authority to update one allocation.
3. **What can happen next?** A transition relates machine configurations
   and labels an event. Another thread can change which steps are possible.

No identification of these three structures is built into the logic.
The Lean experiments below use the existing rules or abstract transition
relations. They do not define Language, a heap or a program verifier.

## Decisions by use case

| Claim | Information it needs | Where to express it |
| --- | --- | --- |
| A function returns a cell with changed contents | Local ownership, result and permitted effects | Resource assertions in the contract |
| Unrelated cells survive a call | A compatible state decomposition and locality | A general frame theorem, applied by the verifier |
| Two arguments may alias | Allocation identity, byte ranges, access rights and representation agreement | Memory API and explicit contract conditions |
| An allocation is fresh | Support of the entire relevant state, history and outstanding references | Allocation semantics and the freshness theorem |
| A closed program leaks nothing | All live allocations, including pending work and retained resources | A whole-state assertion and an accounting theorem |
| A buffer belongs to exactly one pending request | A predicate over the request table and ownership relation | A configuration invariant |
| Every execution terminates | Progress, permitted transitions and a well-founded argument, with scheduling assumptions if needed | A theorem about executions |
| A tensor proof splits a context and shares only reusable assumptions | A partition of formula occurrences and evidence for reuse | A structural theorem, currently checked in Lean |
| Promotion is legal at this exact proof node | The outer constructor of each assumption | Rule side condition in the checker |
| A proof has height at most n | A rule tree including explicit exchanges | A theorem or check on proof evidence |

The last three need access to proof syntax. The middle cases can require
quantification over an entire **machine state**. Counting assumptions in a
sequent cannot detect a leaked allocation without an independently proved
correspondence between live allocations and ownership.

## A small contract

For a countdown over mathematical naturals, the following is a possible
audited statement, written as a schematic triple.

```text
forall a n.
  { Cell(a,n) } countdown(a) { Cell(a,0) }
```

Read this example as requiring exclusive write access through a valid
view, successful return of unit and termination. Require a separate effect
policy, for example no observable I/O. The syntax is illustrative. The
generic judgment, its outcome policy and the meaning of `Cell` still need
definitions. A partial-correctness triple would leave divergence possible.

The `.spec` file can name the operation and its local precondition,
postcondition, progress obligation and allowed events. A `.bind` entry
connects that operation to the typed function, the representation of
naturals and the reference argument. The `.impl` supplies code. The
`.proof` must discharge the generated obligations for that exact code.

Suppose another allocation holds 9. A proved frame theorem should yield

```text
{ Cell(a,n) ** Cell(b,9) } countdown(a) { Cell(a,0) ** Cell(b,9) }
```

only when these assertions compose and the execution respects that frame.
Distinct handle values alone give no such guarantee. An alias to `a` does
not create an additional write permission. If a second thread can decrement
or reset `a`, specify synchronization and allowed interference. A separate
thread that touches only `b` can still prevent global termination.

No declaration above grants permission to accept an unproved triple.
A formula variable `R:o` can stand for a residual assertion. The current
syntax does not give a general predicate a formula-valued term argument
such as `Total(P, program, Q)`. The proposed triple can initially be a
Lean judgment over interpreted assertions and an internally specified
step relation. Its connection to those definitions needs proof.

## Checked results about sequents

### How much a tensor preserves

In the [quantified core](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/Quantified/ContextBundle.lean),
`ContextBundle.bundle` folds a list using tensor and `one`. For either
mode, any admissible shared history `h`, any suffix `D` and any goal `C`,
`derive_iff` proves

```text
h | G ++ D |- C    iff    h | bundle(G), D |- C
```

The forward proof uses exchange, unit left and tensor left. Unbundling
introduces the tensor from the exact original occurrences and composes
it with the consumer. In cut-free mode this uses the already proved
admissibility of cut. The theorem preserves derivability. It gives no
height or proof identity guarantee.

`frame` proves that `A |- B` gives `A ** R |- B ** R`. More precisely,
`frames_iff` proves the equivalence below at the same history and mode.
Both universal quantifiers in this statement are Lean quantifiers.

```text
for every formula R,    A ** R |- B ** R
iff
for every context G,    A, G |- B ** bundle(G)
```

`allFrames_iff` goes further. For arbitrary open formulas `A` and `B`,
the statement over all contexts is equivalent to derivability of one object formula
in the empty linear context.

```text
h | [] |- forall R:o. (A ** R) -o (B ** R)
```

Here `forall` is the existing object predicate binder of arity zero.
Introduction uses capture-avoiding weakening. Elimination permits an
arbitrary open formula as the frame, including one containing predicate
binders. This equivalence is specific to the displayed logical frame schema.
It does not turn a context into a term or a proof into a proposition.

The empty context is important. Substituting it for `G` gives
`A |- B ** one`. Removing the unit recovers `A |- B`, so identity
and tensor can add any formula. This result concerns linear entailment
only. It supplies no execution rule.

### Where shape matters

`shapeSeparation` compares these two contexts for arbitrary `A` and `B`.

```text
[!A, !B]
[(!A) ** (!B)]
```

They admit the same conclusions with every residual context in both modes.
Their lengths differ. Only the first passes the literal `Reusable` test.
The second can expose the boxes with tensor left. Failure of the immediate
promotion check does not refute eventual provability. Thus no test invariant
under this equivalence of contexts can recognize literal reusability or length.
A quoted syntax representation could distinguish them.

The [propositional height proof](../logic/Logic/Certificate/CutElimination/Height.lean)
counts each inference, including exchange. Write `Within(m,n,G,C)` for
existence of a proof of `G |- C` of height at most `n`. The following
example distinguishes provability from fit within a particular budget.

```text
[!B, p] |- p      height 2 is enough
[p, !B] |- p      height 2 is impossible in cut-free mode
```

For atom `p`, identity followed by weakening derives the first. In the
second case, `exchangeCost` rules out every proof of height at most 2.
One exchange suffices to reach height 3. Thus the list representation
matters at a fixed height under this convention. A permutation-invariant
budget would require a different definition.

`within_iff` recovers ordinary derivability in the same mode by existentially
quantifying the bound. `classify` partitions by outer bang and proves that
flattening preserves multiplicity. For either mode, `Within.sharedTensor`
proves the following for every reusable `D` and every `K` permuting to
`G ++ H`. The other zones need no extra restriction for this theorem.

```text
Within(m,i,G ++ D,A)      Within(m,j,H ++ D,B)
-------------------------------------------------------------
Within(m,max(i,j) + 2 * length(D) + 2,K ++ D,A ** B)
```

One tensor rule, at most one exchange and one contraction per shared
occurrence, and one final exchange suffice. `Within.withRight` instead
uses the same context twice at cost `max(i,j) + 1`. This analysis covers
the propositional proof trees. The quantified core also treats pure tests
as reusable and has additional rules. The height result does not yet
cover those trees.

## Checked results about transitions

[TransitionFrame](../logic/Logic/Metatheory/TransitionFrame.lean) is a
standalone Lean experiment over arbitrary labeled systems. It imports
no Gnosis rules or models. `join(s,f,x)` means that local state `s` and
passive resource `f` can form whole state `x`. A join can be partial and
need not be unique. Its lifted predicate `Star` holds when there is a
compatible split satisfying the two predicates. It has no assumed
identification with the specification tensor.

`Partial` requires safety at every finitely reachable state and the
postcondition at every terminal state. The caller must exclude blocked
or faulty termination in the postcondition. `Total` additionally requires
accessibility of the successor relation from the starting state.
`System.noInfinite` proves that this rules out infinite paths.

For each compatible split, the following local conditions suffice.

- A safe local state gives a safe whole state.
- If the whole state has no step, the local state has no step.
- **Every** whole step projects to one local step with the same event
  and the same frame in the successor decomposition.

`Local.trace` preserves the entire event sequence. `Local.termination`
transfers accessibility. `Local.framePartial` and `Local.frameTotal`
prove the following schema for either choice of correctness.

```text
every s satisfying P meets the local contract with postcondition Q
-----------------------------------------------------------------
every x satisfying Star(join,P,R) meets the whole contract
with postcondition Star(join,Q,R)
```

The rule does not require all local nondeterministic choices to remain
available. The stronger requirement that each local step lifts to some
whole step implies the second condition. It does not imply the third.

### Two counterexamples

[TransitionExamples](../logic/Logic/Metatheory/TransitionExamples.lean) checks
a local counter whose only step decreases a positive natural by one.
`Countdown.total` proves total correctness with terminal value zero.
`Countdown.framed` extends it to any passive value of any type, preserving
that value. Two systems with additional behavior separate the obligations.
In both, each ordinary counter step remains available with the original
frame. All states in these examples pass the safety predicate.

| Extra allowed step | Machine-checked failure |
| --- | --- |
| `(1,true) -> (0,false)` | The execution can terminate with the wrong frame. Even partial correctness fails. |
| `(1,true) -> (1,true)` | Every terminal result is correct and the frame is preserved, yet an infinite path refutes total correctness. |

This is why merely showing `P --e--> Q` can lift to a step with `R` is
insufficient. Even an unchanged frame can leave the scheduler free to
run something else forever. To admit independent active agents, investigate
projection allowing stuttering, interference invariants and a separate
argument that stuttering cannot mask divergence under the chosen scheduler.

## Research and limits

[Calcagno, O'Hearn and Yang](https://lsv.ens-paris-saclay.fr/%7Edemri/Calcagnoetal07.pdf#page=3)
relate locality to safety and the allowed effects of extending a state.
[Costanzo and Shao](https://flint.cs.yale.edu/flint/publications/bpsl.pdf)
examine stronger requirements on preserving behaviors.
[Brookes](https://www.cs.cmu.edu/%7Ebrookes/papers/seplogicrevisedfinal.pdf#page=5)
studies traces, interference and ownership in concurrent separation logic.
The stepwise sufficient conditions above are specific to this experiment.
They have independent Lean proofs.

**Operational test at [milestone 6](roadmap.md#6-define-execution-and-prove-a-termination-example).**
Give one small transition system an admissible definition
inside the specification logic. Prove that its encoded steps correspond
in both directions to the intended relation for every represented state.
Relate resource composition in that model to `Star`, including rejection
of an overlapping exclusive frame. Only then instantiate the theorem for
that model. Keep operational adequacy distinct from the correspondence
between two calculi. The abstract result establishes neither.

Use the Lean experiments as reference cases when testing what the
reasoning logic can express and prove. The [roadmap](roadmap.md)
starts with the tensor theorem before the operational example.

## Verification

The [regressions](../logic/Tests/Regression.lean) exercise repeated
occurrences, invalid sharing, proof heights and both extra behaviors.
The [audit](../logic/Tests/Axioms.lean) checks 30 declarations. All
12 transition results and eight direct proof results are axiom-free.
Three height results use `propext`. Six quantified results, including
the object frame equivalence, use `propext` and `Quot.sound`.
The partition proof uses
`propext`, `Classical.choice` and `Quot.sound` through existing helpers.
The audit also excludes logical rules from the transition experiment and
cut theorems from the direct height and construction proofs.
