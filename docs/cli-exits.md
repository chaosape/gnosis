# Command exits in Gnosis

For every argument vector in range that the reviewed grammar does
not admit to the application, the checked entry has an early return.
The proof fixes the output requests, their descriptors, their order
and the exit status for every combination of accepted and failed
byte writes. The application does no file or buffer work on this
trace. The input selector can make one final rejected view request.

The condition on the input matters. The [system theorem](../verifier/Verifier/CliTreeProof.lean)
for direct command trees is a disjunction. Either the grammar admits
a selection and the program reaches the corresponding parser exit, or
there is an early reason at a particular command path, with that
execution. Further application behavior needs another proof.
[Linked input proofs](linked-proofs.md), [stream folds](stream-fold.md)
and [execution claims](reasoning-programs.md) have separate domains.

## What to review

The [nested example](../tests/integration/Commands.spec) imports
Gnosis.Cli and defines the argument grammar in its cli block. Its
specification includes the following policy.

```text
exits
  def early = forall argv on cli exit
    display to 1 returns 0 on failure 1
    diagnostic to 2 returns 1
  ensures startup : early
end
```

The [binding](../tests/integration/Commands.bind) attaches startup to
gnosis_main. The [proof](../tests/integration/Commands.proof) establishes
the policy at that program and uses the resulting R premise.

```text
exits
  establish [early]
  show startup by early
end
```

The command name, descriptions, operand labels and examples come from
the [implementation](../tests/integration/Commands.impl). A valid proof
allows their wording to change. To freeze exact prose, include separate
literal output claims as in [pairs](../examples/pairs/pairs.spec).
The grammar and exit policy stay in the reviewed specification.

For a direct command tree use a namespace, import Gnosis.Cli, a cli
block, optional executions and the exits block. Bind each claim once.
The following checks the nested client from the project root.

```sh
make linux-tools
c=tests/integration/Commands
l=libraries/cli/Cli
.lake/build/bin/gnosis-workflow --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof" \
    --cli "$l.impl" "$l.spec" "$l.bind" "$l.proof"
```

## Successful dispatch

[Verified.arrival](../verifier/Verifier/CommandWorkflow.lean) applies to
every admitted selection in range for a checked direct command tree.
It uses the required positive R conclusion. A concrete execution
example is unnecessary. [Early.excludes](../verifier/Verifier/CliTree.lean)
proves that no admitted invocation can use the early branch. The
checker rejects a child that could shadow a reserved group page.

[EntryAt](../verifier/Verifier/CliArrival.lean) follows the selected
child names to a leaf. A single position in the actual entry code
identifies the continuation after its option loop. At this point the
one-based cursor and remaining count refer to the original argument
vector. An absent option has slot zero. A present option has an
in-range index. For a value option the indexed word equals its last
value. Repeated equal words need not be distinguished by that result.
All prefix calls are valid argument probes.

The proof locates the prefix independently of whether the application
ever returns. `Located.probe` shows that replacing exactly that tail by
a return of either cursor projection reads the specified value.
`Located.continue` composes any return of the original tail with the
same reads. `Located.operands` continues past display and arity
checks to the actual client body. [Projection.check](../verifier/Verifier/CliProjection.lean)
replays the generated assignments on every accepted length, including
one symbolic case for all lengths above the declared arity.

For the operand declared at zero-based position i, absence gives
index and length zero. Otherwise its one-based index is the cursor
plus i. Its length is one for a single argument and the remaining
suffix length for a variadic argument. `Slots.read` proves that
every in-range position identifies the same word in the original
argument vector and the selected suffix. Both fields fit signed i32.

[Verified.arguments](../verifier/Verifier/CommandArguments.lean)
checks the parser probes against the [runtime adapter](../runtime/README.md#argument-adapter).
It uses the same name lookup as the CLI library and supplies the
adapter result at every permitted position and signed byte offset.
The theorem covers the initialized slots and the original argv view.
The subsequent use of those values is a client obligation. The operand
labels and their positions come from the implementation declaration.
The reviewed grammar separately constrains the arity.

## What the checker establishes

1. [Argument classification](../verifier/Verifier/CliFault.lean) produces
   a successful parse or a first rejected input. [Rejection replay](../verifier/Verifier/OptionRejection.lean)
   connects the actual cursor, option key, attached value bit and earlier
   hits to the linked ML loop. A display request seen before a later
   error takes priority. A value position can consume a reserved spelling.
2. [Dispatch](../verifier/Verifier/CliDispatch.lean) checks the linked
   command tree. [Early](../verifier/Verifier/CliTree.lean) records child
   selections, missing or unknown commands, group pages and the leaf
   exit. At a leaf the proof covers help, usage, malformed options,
   absent or attached values, missing arguments and excess operands.
3. [Messages](../verifier/Verifier/CliExit.lean) specify generated pages,
   diagnostics and hints. Help takes priority over usage. A display fails
   if any write fails. Diagnostic status is independent of write success.
   A quoted word uses [argument reads](../verifier/Verifier/ArgumentQuote.lean)
   interleaved with writes. It uses at most 48 bytes, replaces bytes
   outside 32 through 126 and single quotes with a question mark, and
   adds three dots only if another byte exists.
4. [Service replay](../verifier/Verifier/CliExitServices.lean) checks
   argument reads, empty buffer state and output calls. Each byte can
   receive 0 or -1 independently. [EntryCase.Realized](../verifier/Verifier/EntryWitness.lean)
   allows an initial sequence of valid argument probes. It gives an SL
   return with the entire script consumed, and the same return at all
   sufficiently large budgets in the interpreter and both compiler models.
5. [Direct entries](../verifier/Verifier/CommandWorkflow.lean) and
   [scans](../verifier/Verifier/ScanWorkflow.lean) check the entry itself.
   For [copy](../verifier/Verifier/CliCopy.lean), the selector returns
   -1 for a successful display or 0 for a failed display or diagnostic.
   [The driver](../verifier/Verifier/CliTreeProof.lean) returns 0 in
   the first case. In the second case selectInputs 0 receives -1 and
   main returns 1. `ViewStep` includes the quoted SL permission for
   that rejected request with unchanged argument view.

## Limits

Arguments exclude the program name. The count plus one is below 2^31,
each word is NUL-free and each byte length plus two is below 2^63.
The theorem concerns the accepted typed program, the modeled argument
view and the supplied replies. The adapter proof assumes the initial memory and C conventions stated
in the runtime documentation. Delivery, LLVM execution and deployed
runtime conformance remain separate obligations. The [integration suite](../tests/integration/cli.sh)
tests such examples and mutation rejection. It also compares the output
of both build paths.
