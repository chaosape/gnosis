# Proving program claims in Gnosis

[Initial](../examples/initial/) prints the first byte of its last argument.
Its contract covers one or two arguments whose last word starts with A.
For every such vector, the entry asks stdout to accept byte 65. Given
reply 0 it returns 0. Given reply -1 it returns 2. With zero arguments
or an empty last word in the listed shapes, the entry returns 1 without
asking stdout to write. The earlier argument can be any NUL-free word.

These are statements about requests and returns under the specified
replies. They leave other starting bytes, larger argument counts, the
behavior of the actual runtime and delivery to a terminal open.

## Run the example

From the toolkit root run the following commands.

```sh
make linux-tools
wf=.lake/build/bin/gnosis-workflow
p=examples/initial/initial
"$wf" --interface "$p.spec" "$p.bind" > build/initial.review
"$wf" --prove "$p.impl" "$p.spec" "$p.bind" "$p.proof" --against build/initial.review
"$wf" --build "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/initial.ll --against build/initial.review
```

A review pins the exact specification and binding. Review it before
relying on it. An ordinary build replays the evidence before publishing
LLVM text. The same typed program supplies the execution and compiler
inputs. The [integration test](../tests/integration/reasoning.sh)
also compiles the text and exercises the native binary.

## Write an execution claim

The [specification](../examples/initial/initial.spec) names propositions.

```text
namespace Examples.Initial

executions
  def missing = runs [[], [""], [any,""]] [] returns 1
  def accepted = runs [[prefix "A"], [any,prefix "A"]] [streamPutByte 1 65 = 0] returns 0
  def refused = runs [[prefix "A"], [any,prefix "A"]] [streamPutByte 1 65 = ~1] returns 2
  ensures output : (accepted and refused)
  ensures empty : missing
end
```

Each `runs` ranges over every vector matching any listed pattern.
The outer list must be nonempty. The empty vector is a valid pattern.
The program name is excluded. A quoted word fixes every byte. A
`prefix` allows any NUL-free suffix, including the empty one. An `any`
word allows an arbitrary NUL-free argument, including the empty word. The number of arguments is fixed
per pattern. The argument count plus one must fit signed i32.

The second list specifies the ordered requests and modeled replies
after the initial argument reads. Every scalar must fit its ABI type.
Unit results omit the reply. Reuse a sequence with `def` and join
sequences with `++`. A sequence can use earlier sequences. The last
integer is the i32 status. In the standalone workflow each named
conclusion has one [binding](../examples/initial/initial.bind) to the
same `gnosis_main : i32 -> i32`. Linked clients can also put an
`executions` block just after their `cli` block.

Standalone clients can add [protocol induction](protocol-loops.md)
after `executions` to cover all finite paths through a cycle. CLI
clients can add [command exit claims](cli-exits.md) to cover every
rejected input, display request and permitted byte reply. These proofs
are independent of the execution examples.

In a concrete request list, `streamPutText 2 "ok" = 0` abbreviates
`streamPutByte 2 111 = 0, streamPutByte 2 107 = 0`. It requests one
successful operation per byte, with no implicit newline. Use an
explicit `streamPutByte` call to specify which byte failed. The
[pairs specification](../examples/pairs/pairs.spec) uses text for
the help and error exits and checks failure on the first usage byte.

The [proof](../examples/initial/initial.proof) chooses facts and derives
conclusions.

```text
namespace Examples.Initial

executions
  establish [missing, accepted, refused]
  show empty by missing
  show output by pair accepted refused
end
```

A definition alone gives no evidence. For each selected fact, the
entry checker must establish the entire family. Each `show` must
then replay in R. An unselected fact cannot be used as a premise.
An execution contract requires at least one conclusion built from
atoms, conjunction and disjunction alone. The
[positive conclusion theorem](../prover/Prover/Ground.lean) proves
that some real fact must hold. An implication with an impossible
antecedent cannot satisfy this requirement. A disjunction only promises
one alternative. Write a conjunction to require every behavior.

## What release replay proves about cleanup

For a release with execution claims, [Receipt.lifetime](../verifier/Verifier/Release.lean)
preserves each R conclusion about the source and emitted file under
two interpretations of `runs`. The first is the ordinary execution
guarantee. The second adds [registry restoration](../verifier/Verifier/RegistryLifetime.lean)
to each execution atom. The same service calls have a quoted SL buffer
path and a byte model run with the same device history. At return all
buffer lookups are empty and the entire registry header image is back
in its initial state.

Why retain both interpretations? In a claim `a -> b`, adding a new
condition to `a` could rule out a case where `b` fails.
The [ground checker](../prover/Prover/GroundPair.lean) projects only
the selected atomic facts. The same R proof then discharges the
conclusion under both interpretations. Neither interpretation turns
a disjunction into separate proofs of its two sides.

This result covers the declared finite schedules. The buffer-only
workflow has a separate return theorem. Path and loop guarantees keep
their own assumptions. Actual C execution, the allocator and the host
environment are outside the model.

## Define and reuse lemmas

[Flow.spec](../libraries/reasoning/Flow.spec) declares a library of R
schemas. [Flow.proof](../libraries/reasoning/Flow.proof) supplies the
derivations. For example, the following statement and proof belong in
the two files under the same namespace.

```text
def leads[P,Q] = P -> Q
theorem sequence[P,Q,R] : leads[P,Q] -> leads[Q,R] -> leads[P,R]
```

```text
show sequence by intro before intro after intro start
  mp after (mp before start)
```

The source fragment has propositional parameters, transparent
definitions, `bottom`, `(P and Q)`, `(P or Q)` and right-associated
`P -> Q`. Arguments in brackets can be compound formulas.
Definitions expand in declaration order. Local `lemma name[P] : ... by ...`
declarations precede the first `show`. A theory proves its theorems
in specification order and can reuse earlier proofs by name.
An application can derive its named claims in any order.

| Term | R evidence |
| --- | --- |
| `intro x t` | Prove an implication with premise x |
| `mp f a` | Apply an implication to evidence of its antecedent |
| `pair a b`, `first t`, `second t` | Introduce or project a conjunction |
| `left t`, `right t` | Select a disjunct |
| `cases t of x => a \| y => b` | Prove the same goal under each alternative |
| `absurd t` | Eliminate evidence of bottom |
| `let x = t in u` | Prove a local fact once and use it in u |

Supply `--lemmas SPEC PROOF` in dependency order, after any `--cli`
group and before `--against`. Refer to an imported theorem by qualified
name, as in `Flow.sequence[admitted,accepted,parsed]`. Each module
is checked even when some lemmas go unused. These proof-only imports
cannot define the reviewed target. A specialized proof expands into
ordinary R evidence and the final checker verifies the complete claim.

Export a claim from the specification alone. Send the certificate
through the independent checker with that claim.

```sh
lake build logic-check gnosis-workflow
mkdir -p build
f=libraries/reasoning/Flow
wf=.lake/build/bin/gnosis-workflow
"$wf" --reason "$f.spec" "$f.proof"
"$wf" --r-claim "$f.spec" continue > build/continue.claim
"$wf" --r-proof "$f.spec" "$f.proof" continue > build/continue.proof
.lake/build/bin/logic-check --reasoning build/continue.claim build/continue.proof
```

These two exports cover standalone theory statements. Checking them
establishes a logical theorem. A program claim also needs the binding,
typed entry and evidence for its premises.

## What Lean checks

1. [Reasoning](../prover/Prover/Reasoning.lean) elaborates schemas to
   ordinary R trees. A proposition slot is represented by a separate
   relation at a fixed argument. The one-world interpretation allows
   arbitrary propositions for those slots. R replay has an empty
   context. Supplied contracts become antecedents of the closed claim.
2. [Ground.Certified.sound](../prover/Prover/Ground.lean) discharges
   those antecedents using evidence for their meanings. A fact checker
   must return a proof of the stated property. Failure has no logical
   meaning. The same interface can interpret a different kind of fact.
3. [EntryWitness](../verifier/Verifier/EntryWitness.lean) computes
   proposed argument reads on representative words. `Inputs.agree`
   proves every such byte is fixed on all matching vectors. A probe
   into an unspecified suffix fails, including an end test at its
   first byte. Replay checks the entire script on the source. It gives
   an SL return and agreement with the interpreter and both compiler
   models for all sufficient fuel. At every proper prefix, both
   modeled targets must ask for the specified next symbol and arguments
   before receiving the next reply.
4. [ExecutionWorkflow](../verifier/Verifier/ExecutionWorkflow.lean)
   ties these meanings to the parsed source, claims, bindings and
   evidence. `Verified.realized` gives a concrete execution.
   `Verified.emitted` relates the checked program to both renderings
   of the emitted IR. Execution of that text by LLVM, the native ABI
   and the runtime remain outside this result.

The frontend still determines what source text means. Inspect the
expanded claims when auditing a specification. The surface does not
expose every binder or induction rule in higher-order R. In particular,
bracketed parameters are schemas. Resource reasoning belongs in SL.
Using a proved R proposition twice never constructs two SL resources.

Execution replay has a depth and probe limit of 10000. Arguments can
be read only during the initial probe phase for these claims. The
checker can reject a valid program outside those bounds.
[Schedule checks](review-milestones.md#finite-schedules) require an
execution from empty resources and cleanup on return. Each materialized
buffer or input payload is limited to 1048576 bytes in concrete replay.
[File.checkedClaims](../verifier/Verifier/ServiceInclusion.lean)
preserves the stated formulas in the emitted file interpreter. Reply
coverage and progress still require separate arguments.

For a family with an unbounded number of reads, see
[symbolic paths](symbolic-paths.md). The same R fact and theorem
checker combines these families. A proof of the block, checked
caller bindings and an independent service model replace the need
to supply one concrete trace per input.
