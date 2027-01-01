# Linking program proofs in Gnosis

A successful copy invocation must select the exact operand suffix.
For every admitted session on that suffix, the same main function
must issue the selector reads, change the input view, follow the copy
calls and return the modeled status. The program must attempt opens
in order. Success must reach every operand. The copy contract also
accounts for the buffer and the bytes accepted by stdout.

For the scan client, the parsing proof identifies the cursor and
option slots. [Symbolic entry paths](symbolic-paths.md) use this
result to prove the full stdin path through the reader, output
requests, cleanup and status. [Operand induction](stream-fold.md)
uses the same linked entry on every nonempty operand list. The client
supplies a loop invariant and a second induction over label bytes.
Input errors retain the processed prefix. Output errors end the fold
after the attempted row and cleanup.

## Where to write the proof

Declare the command in the implementation. Keep the argument grammar
and the required conclusions in the specification. The binding still
names the stream function or reader loop. Write the derivations in a
`cli` block after the proof file header, before the stream or scan proof.
Run `make prove-cat` or `make prove-wc` in the utilities checkout.
Both `--prove` and `--build` check the derivations without a sample argv.

Both clients load [Flow](../libraries/reasoning/Flow.spec) with
`--lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof`
after the CLI library inputs. This is a proof dependency. The
definition of `Flow.sequence` and its proof are ordinary Gnosis source.

The copy specification defines the two required conclusions inside
`cli` after the operand policy.

```text
def ready[P,Q] = (P and Q)
def completed[T,M,O] = (T and (M and O))
ensures selection : admitted -> ready[selected,handoff]
ensures run : (selectorRun and viewChange) -> session ->
  completed[transfers,mainRun,ordered]
```

The corresponding proof is

```text
cli
  show selection by
    intro input
      let reviewed = mp Cli.review input in
      let choose = mp (mp Flow.sequence[accepted,parsed,selected] Cli.parse) Cli.project in
      pair (mp choose reviewed) (mp Cli.view reviewed)

  show run by
    intro start intro io
      let sent = mp Stream.copy io in
      let execute = mp Cli.resume (pair (first start) (pair (second start) sent)) in
      pair sent (pair execute (mp Stream.order (pair (second start) io)))
end
```

The scan specification requires `ensures parsing : admitted -> parsed`.
Its proof instantiates the same composition lemma at a different pair
of premises.

```text
cli
  show parsing by
    mp (mp Flow.sequence[admitted,accepted,parsed] Cli.review) Cli.parse
end
```

`intro` binds a hypothesis. `mp` applies an implication to a proof
of its premise. `pair` proves a conjunction. `first` and `second`
extract its parts. For instance, substituting `second start` for
`first start` gives the view change where the driver needs the selector
execution. R rejects this even when every required execution passes.

## Meaning of the premises

These are reusable contracts. Each is interpreted at the same linked
source, command and immutable argument vector. The first group
applies to any root command without subcommands, any NUL-free vector
with argument count plus one below 2^31 and each byte length plus two
below 2^63, and any claimed path and parse result.

| Available premise | Type | What discharges it |
| --- | --- | --- |
| Cli.review | admitted -> accepted | The reviewed grammar returns this result exactly when the implementation command admits that invocation. |
| Cli.parse | accepted -> parsed | The linked ML option loop reaches one exit with the exact first index, remaining count and last option values. Reads are SL argument service calls on the original vector. |
| Cli.project | parsed -> selected | The remaining selector returns that first index. There exists a checked script of argument reads for the full function. |
| Cli.view | accepted -> handoff | The selection service has a view whose words are precisely the operands, reindexed from one. |

An absent option has slot zero. A present flag has a positive in-range
index. A value slot points to the bytes of the last supplied value.
The reference result retains occurrence order. The index of a repeated
flag is not part of the claim. Selection of an empty suffix is valid.

The second group uses the fixed selector reads and input view from
selection, then quantifies over sessions within the bound contract.
`selectorRun` is the full selector execution with those reads.
`viewChange` is the SL service judgment for its returned index and
this view and count. `session` requires the descriptor and copy
protocol on that count, including canonical write replies when stopped.

| Available premise | Type | What discharges it |
| --- | --- | --- |
| Stream.copy | session -> transfers | The bound copy proof checked in the same program supplies the transfer and cleanup guarantee. |
| Cli.resume | (selectorRun and (viewChange and transfers)) -> mainRun | The linked ML driver executes in SL, the interpreter and both modeled targets on the concatenated calls. |
| Stream.order | (viewChange and session) -> ordered | Attempted opens name a prefix of the selected words. On success its length equals the operand count. |

## Proof boundary

[LinkProof](../verifier/Verifier/LinkProof.lean) supplies the CLI
vocabulary, semantic premises and required formulas. [Contracts](../prover/Prover/Contracts.lean)
matches those formulas after definition expansion. A client may choose
its labels and proof order. Additional claims must be closed theorems.
The [shared prover](../prover/Prover/Reasoning.lean) closes
over all listed premises as implications and replays each certificate
in free mode with an empty R context. The proof cannot supply new
premises, replace a goal with a tautology or omit a claim. These are
propositional schemas in R. The universal quantification over source
states and execution schedules is in the shared soundness bridge.
The schemas alone do not establish that an implementation meets any
premise.

Lean justifies the checker, the library rules and the interpretation
of the R proof at the actual program. See [scan parsing](../verifier/Verifier/CliScan.lean)
and [copy composition](../verifier/Verifier/SelectorUniversal.lean).
The [loop check](../verifier/Verifier/OptionEntry.lean) validates the
actual specialized AST at the entry. The [projection check](../verifier/Verifier/OptionProjection.lean)
protects the parser frame, checks scratch assignments and handles
branches with impossible guards or two valid continuations. Both
checks are conservative. Equivalent code outside their supported
forms can fail. A new supported client supplies Gnosis files only.

The successful-input proofs establish executions for admitted
finite service sessions. A separate [exit proof](cli-exits.md)
covers help, usage and rejected arguments through nested dispatch.
For admitted commands the [arrival theorem](cli-exits.md#successful-dispatch)
locates the parser continuation and its option frame. Arbitrary
service replies, progress,
the C adapters, LLVM interpretation and external delivery require
separate justification. The separate [execution claims](reasoning-programs.md)
range over the listed argument patterns and assumed service schedules.
They do not supply any premise of the universal parser or copy proof.
