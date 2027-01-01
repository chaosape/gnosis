# Gnosis.Cli

Declare a command once in your `.impl` file. The declaration tells
`Cli.parse` which commands, options and operands are legal. It also
supplies the usage line, help text and argument count checks.

```sml
namespace Example.Show
import Gnosis.Stream
import Gnosis.Cli

fun gnosis_main (argc : i32) : i32 =
  let
    val cmd = Cli.command "show" "Print the first byte of each name." [
      flag "v" "verbose" "Print a label.",
      many "FILE" "Names to display.",
      example "-v alpha beta",
      epilog "Empty names contribute no byte."
    ]
    val args = Cli.parse cmd argc
    val index = ref (Cli.operand args "FILE")
    val left = ref (Cli.count args "FILE")
  in
    if Cli.present args "verbose" then streamPutText 1 "names " else ();
    while !left > 0 do (
      let val byte = argByte (!index) 0 in
        if byte < 0 then () else streamPutByte 1 byte
      end;
      index := !index + 1;
      left := !left - 1
    );
    streamPutByte 1 10
  end
```

`show -v alpha beta` prints `names ab`. `show --help` prints the
generated help and exits before entering the application body.
An unknown option or a missing value reports an error and usage on
stderr. A wrong number of operands also prevents entry.

## Generated help and usage

Every command and group has three reserved spellings. `--usage` prints
just the synopsis. `-h` and `--help` print the same synopsis followed by
the description, local arguments and options, and any subcommands.
These requests go to stdout before the client runs. A failed write gives
a nonzero exit. The tool needs no Python interpreter or terminal service.

For the example above, `show --help` prints

```text
usage: show [-v] [-h] [--usage] [--] [FILE...]

Print the first byte of each name.

Arguments:
  FILE  Names to display.

Options:
  -v, --verbose  Print a label.
  -h, --help     Show this help and exit.
      --usage    Show the usage line and exit.

Examples:
  show -v alpha beta

Empty names contribute no byte.
```

Use `example "arguments"` for each example and an optional
`epilog "text"` for a closing note. The generator prefixes each example
with its full command path. Example text is documentation. The tool
does not parse or execute it. Groups summarize each child using the
first sentence of its description. Use the child's own help for details.

The synopsis lists short spellings, value names and the declared
operand order. Brackets mean optional and `...` means repeatable.
Groups list allowed names in braces, falling back to `COMMAND` for
long lists. Text wraps at 80 columns with hanging indents. Examples
and indivisible names stay intact even when longer than 80 columns.

A usage error prints the local synopsis, a specific diagnostic and the
matching help command to stderr. For instance, omitting the first
argument of the nested command below produces

```text
usage: tool remote add [-h] [--usage] [--] NAME [URL]
tool remote add: missing argument NAME
Try 'tool remote add --help' for more information.
```

When quoting an invalid word, the library displays at most 48 bytes
and replaces non-printable bytes, high bytes and single quotes with
`?`. This only affects diagnostics.

## Subcommands

The [complete example](../../tests/integration/Commands.impl) declares
a group inside another group. The same syntax handles a single command.

```sml
val cmd = Cli.command "tool" "Manage files and remotes." [
  command "show" "Show files." [
    flag "v" "verbose" "Show details.",
    value "o" "output" "PATH" "Write output to PATH.",
    some "FILE" "Files to show."
  ],
  command "remote" "Manage remotes." [
    command "add" "Add a remote." [
      argument "NAME" "Name of the remote.",
      optional "URL" "Location of the remote."
    ],
    command "list" "List remotes." [
      flag "v" "verbose" "Show locations."
    ]
  ]
]
val args = Cli.parse cmd argc
```

Use `Cli.selected args "remote add"` to select the handler for
`tool remote add origin URL`. The path excludes the executable name.
Names must match exactly. A group requires a child name, help or usage.
Options and operands belong to leaves. There are no inherited flags.
`tool remote --help` lists the children of `remote`. Running
`tool remote add --help` gives the usage line

```text
usage: tool remote add [-h] [--usage] [--] NAME [URL]
```

| Declaration | Accepted input |
| --- | --- |
| `flag "v" "verbose" "..."` | `-v` or `--verbose` |
| `value "o" "output" "PATH" "..."` | `-o PATH` or `--output PATH` |
| `argument "NAME" "..."` | Exactly one operand |
| `optional "URL" "..."` | Zero or one operand |
| `many "FILE" "..."` | Zero or more operands |
| `some "FILE" "..."` | One or more operands |

Required operands precede optional ones. Each consumes one word if
available. Only the final operand may take multiple words. Duplicate
names in the same category and scope are rejected. Descriptions must be
nonempty printable ASCII. Use a single alphanumeric short name. Long
names start with an alphanumeric character and may also contain hyphens.
Command and operand names also allow underscores. Names are case sensitive.

## Reading results

| Projection | Meaning in the application |
| --- | --- |
| `Cli.selected args "remote add"` | True for this exact leaf path |
| `Cli.present args "verbose"` | Presence by long name, for flags and values |
| `Cli.value args "output"` | Index of the last supplied value, or 0 when absent |
| `Cli.operand args "FILE"` | Index of the first word for this operand, or 0 when absent |
| `Cli.count args "FILE"` | Number of words for this operand |
| `Cli.first args` | First operand index, or argc + 1 for an empty suffix |
| `Cli.remaining args` | Total number of operands |

A name declared only on a different leaf yields false or 0. An unknown
name is a compile error. Use a consistent option kind across leaves when
reading `Cli.value`. Indices are one-based i32 positions in the original
arguments, excluding the executable. For `tool show -vo result a b`,
`output` is at index 3 and `FILE` spans indices 4 and 5. Read each word
with `argByte index offset`. The i64 offset starts at zero. A result of
-1 marks the end. The caller borrows the bytes and frees no buffer.

- Short flags can be grouped. Long names must match exactly.
- A value option takes the next argument even if empty, `--` or another
  option name. It must be last in a short group. Attached values such
  as `-oout` and `--output=out` are rejected.
- A lone `-` and an empty argument are operands. The first operand ends
  option processing. A separate `--` ends option processing and is
  consumed. The remaining arguments keep their original order.
- Help and usage skip operand checks. A recognized display request
  takes precedence over a later error. At a leaf, help wins if both
  requests were recognized. After `--`, after the first operand, or in
  a value position, `--help` and `--usage` are ordinary words.

## Build

Save the first example as `show.impl` in the toolkit root and run

```sh
make linux-tools
lib=libraries/cli/Cli
.lake/build/bin/gnosis-workflow --check-cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof"
.lake/build/bin/gnosis-compile show.impl show.ll --cli "$lib.impl"
clang=${CLANG:-$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")}
"$clang" show.ll build/libgnosis-linux.a -o show
./show --usage
./show --help
./show -v alpha beta
```

For a [checked scan](../../docs/byte-scans.md), append
`--cli Cli.impl Cli.spec Cli.bind Cli.proof` with the library paths to
`gnosis-workflow --prove` or `--build`. Make all four files dependencies.
The workflow checks the controller and the scan before publishing IR.
The standalone compiler accepts only the implementation and performs
no proof replay.

## Reviewed commands

Keep the executable `Cli.command` in the application .impl. Describe
the accepted arguments once in the .spec, after the header and before
the first spec. The .bind maps specifications to functions.

For a copy client, put the argument policy and the link claims
together. The example omits the separate execution claims.

```text
cli
  operands 0 or more
  ensures selection : admitted -> (selected and handoff)
  ensures run : (selectorRun and viewChange) -> session ->
    (transfers and (mainRun and ordered))
end
```

For the scan client, the short and long spellings must agree.

```text
cli
  flag "-l" = "--lines"
  flag "-w" = "--words"
  flag "-c" = "--bytes"
  operands 0 or more
  ensures parsing : admitted -> parsed
end
```

Each leaf application also needs a [Gnosis proof](../../docs/linked-proofs.md)
of its listed claims in a `cli` block in the proof file. The checker
replays these terms in R against the reviewed exports. The copy and
scan proofs follow that block.

Use `value "-o" = "--output"` to require a following value. Use
`operands 1` for exactly one or `operands 1 to 3` for a closed range.
Nested groups use `case "name"` followed by a policy and `end` for each
child. The common rules handle clusters, `--`, `-h`, `--help` and
`--usage`. A display request does not enter an application leaf.
Invalid arguments and display requests both have no successful selection.

The [policy checker](../../verifier/Verifier/CliPolicy.lean) projects
the implementation command to option spellings and kinds, operand
bounds and dispatch names. It currently compares options and cases in
declaration order. It ignores descriptions, presentation labels, the
root display name, examples and epilog. Raw option tables are still
available to the standalone compiler. Checked CLI applications need
both a command in the implementation and a policy in the specification.

Lean proves agreement for every byte vector at the level of the
reference parser. This includes the exact dispatch path, ordered option
hits, option values and remaining arguments. For successful leaf
invocations within the bounds, the linked parser also implements the
cursor and slot contract. Nested dispatch, display output and error
handling still need proofs.

Use `--interface` to generate a candidate snapshot for human review.
Keep the approved snapshot outside editable implementation inputs.
Pass `--against FILE` after the CLI files to reject coordinated changes
to the specification and implementation. When migrating a binding that
contains a command, remove that command, add the argument policy to
the specification and review the new snapshot.

## Required entry executions

Both utilities now use [execution claims](../../docs/reasoning-programs.md)
in an `executions` block after `cli`. An argument pattern can quantify
over arbitrary NUL-free words or suffixes. The proof selects facts to
establish and derives every reviewed conclusion in R.

The earlier syntax for mandatory exact examples remains supported.
Add `witness` clauses after the policy and claims, before the closing
`end` of the outer `cli` block. For example, the following clause
requires the driver to select stdin and report an allocation failure.

```text
witness [] [
  selectInputs 1 = 0, bufferNew 65536 = ~1, reportError 0
] returns 1
```

The first list contains quoted arguments, excluding the program name.
The second gives the exact sequence of service calls and replies after
initial argument reads. Each call takes its arguments in signature order.
Omit `= reply` for unit results. Signed literals must fit their declared
types. The last integer is the i32 exit status. All clauses must pass
`--prove` and `--build`. Keep them in the reviewed snapshot.

[EntryCase.realize](../../verifier/Verifier/EntryWitness.lean) proves
that the linked entry has an SL execution with these calls and status,
and that the interpreter and both target models agree with sufficient
fuel. The structured machine proposes any initial `argByte` requests.
Replies come from the immutable input vector. Source replay checks the
requests and consumes the whole script. No explicit `argByte` replies
are accepted. A driver that probes argv again after another operation
needs a richer protocol to use this feature. Replay currently uses a
depth and probe budget of 10000. Exhaustion can reject a valid witness.

This is a requirement on a particular execution. It assumes the listed
service replies. It cannot establish their legality, coverage of other
executions, actual delivery of output or native behavior. Keep separate
proofs for the general service and application properties.

## File input selection

Linux `cat` declares a selector, the bound stream function and an
explicit driver in that order. The selector runs on the original
argument vector. The first function is as follows.

```sml
fun gnosis_inputs (argc : i32) : i32 =
  let
    val cmd = Cli.command "cat" "Copy files to standard output." [
      many "FILE" "Read files in order. Use - or no files for standard input."
    ]
    val args = Cli.parse cmd argc
  in
    Cli.first args
  end
```

After defining `copyInputs : i32 -> i32`, call both functions from
the ordinary Linux entry. Additional bound stream functions may appear
between `copyInputs` and the final driver. For an older two-function
program, rename its old main and its binding to `copyInputs`, append
the driver below and rebuild with the matching runtime.

```sml
fun gnosis_main (argc : i32) : i32 =
  let val first = gnosis_inputs argc in
    if first = ~1 then 0
    else
      let val count = selectInputs first in
        if count < 0 then 1
        else copyInputs count
      end
  end
```

The [Linux runtime](../../runtime/README.md) supplies the raw count
without the program name. A selector result of -1 means help or usage
was printed. Zero indicates an error. The explicit `selectInputs` call
accepts a first index from 1 through argc + 1, renumbers the suffix from
one and returns its size. It returns -1 on rejection. Opening `-` in
the selected view duplicates stdin. Use the inline form when the
application needs flag values as `wc` does.

For stream copies use the same four `--cli` inputs before any
`--against` or `--import` arguments. The [combined check](../../verifier/Verifier/CliCopy.lean)
restricts selector I/O to argument reads, stderr diagnostics and a
terminal literal help or usage branch on stdout. It rechecks every copy binding
in the linked program. The [driver check](../../verifier/Verifier/InputDriver.lean)
checks the displayed control flow and the resolved functions. Local names
can change. The stream proof and replay start at the selected function.

## Checking a selector

From the toolkit root, use the sibling Linux utilities checkout.
The first `--` ends workflow options. The second belongs to cat.

```sh
make linux-tools
wf=.lake/build/bin/gnosis-workflow
catdir=../gnosis-linux-utilities/cat
lib=libraries/cli/Cli
"$wf" --check-selector "$catdir/cat.impl" \
    --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" \
    -- -- -notes - '' dup dup
"$wf" --prove "$catdir/cat.impl" "$catdir/cat.spec" \
    "$catdir/cat.bind" "$catdir/cat.proof" \
    --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" \
    --import libraries/streams/History.spec -- -- -notes - '' dup dup
```

The first check expects a successful `Cli.command` invocation. It
checks the generated selector against the command's operand boundary.
Here the first operand has index 2 and five operands remain. No file
is opened. The command line supplies UTF-8 strings. The underlying
theorems accept arbitrary NUL-free byte strings.

The second check also verifies the copy bindings on the same linked
program, checks the selected count against all contract bounds and
connects the [modeled handoff](../../docs/statement-execution.md#selecting-a-suffix)
to copy execution. It derives one run of `gnosis_main` from the raw count,
including the selector reads, view change and every admitted copy session
with canonical write errors. This holds for SL, the source interpreter and
the two modeled targets. On this example the selector only reads the terminator.
The checker therefore proves the result for **every five-operand list**
after `--`, including repeated or empty names. An extra probe into a
filename prevents this generalization. Omitting the workflow separator
keeps the ordinary proof starting at the copy entry.

The check uses a budget of 10000 for execution and for the proposed
read script. Exhaustion is inconclusive. Inline CLI programs, option
tables without a command, help, usage and rejected invocations are
outside this check. A successful check says nothing about delivery
of output or native conformance.

## Implementation and proof boundary

Use the two imports shown above. The static command and the parse call
must be the first two bindings in the entry function's `let`. Only the
projections above may inspect the result. The prefix `cli_` is reserved.
The older `val opts = [flag "v" "verbose", value "o" "output"]` form
still supports manual error handling through `Cli.invalid args`. That
form has no generated help or operand checks.

The [specializer](../../language/Language/Cli.lean) generates group
dispatch, help and operand checks from a [command tree](../../language/Language/CliCommand.lean).
It specializes the client body once per leaf. [Cli.impl](Cli.impl)
supplies the ML option loop and the separately type-checked
`quoteArgument` body inlined in usage errors. Each `each options as opt ... done` block
expands once per option. The result uses ordinary typed local slots.
These declarations do not add general list or record types to ML.

[Cli.spec](Cli.spec) states the action for every event and lookahead.
[Cli.bind](Cli.bind) binds integer codes to `advance`. [Cli.proof](Cli.proof)
supplies branch paths. The [checker](../../verifier/Verifier/Cli.lean)
replays each path in the typed function. Every case must be covered
exactly once. The checked table must agree with the reference policy.

For each pair, `advance` has an SL execution and returns the specified
code with sufficient interpreter fuel. Every successful return at any
fuel preserves the runtime state. [Verified.emitted](../../verifier/Verifier/CliScan.lean)
also connects the controller and the selected scan to the same program
and IR text. The controller also has isolated execution proofs on the
structured target and the [finite-frame block machine](../../docs/stream-copy.md#numbered-blocks-and-finite-frames).

In the [byte-string reference model](../../verifier/Verifier/CliArguments.lean),
`Verified.invoke_iff` characterizes exactly which inputs reach an
application. `Invocation.accounting` proves that the command path is
the initial prefix, option occurrences have the declared kinds on that
leaf, their values occur in order, and the untouched operand suffix
meets the leaf's arity. The model excludes help, usage and errors from
application calls. It does not specify the text printed on those paths.

[Option lookup](../../docs/statement-execution.md#option-lookup)
agrees with this grammar on checked tables, including unknown options,
exact long names and short clusters. [The linked loop](../../verifier/Verifier/OptionEntry.lean)
connects the generated assignments to that lookup. For a successful
parse it returns the correct cursor, count and last option values.

[Command exit proofs](../../docs/cli-exits.md) check the generated
display and diagnostic paths through nested command trees. The
specification fixes statuses and descriptors. The command supplies
page wording. Each attempted byte can fail independently. The
[native tests](../../tests/integration/cli.sh) compare compiled examples.
[Successful dispatch](../../docs/cli-exits.md#successful-dispatch) reaches
the initialized operand slots at the selected leaf. For every allowed
offset the [adapter proof](../../verifier/Verifier/CommandArguments.lean)
checks the corresponding word and byte lookup. Clients must still
justify how they use the operands. The C translation, LLVM execution,
toolchain and platform still require separate justification.
