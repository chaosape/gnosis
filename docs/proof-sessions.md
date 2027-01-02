# Proof sessions and independent replay

A session produces a proof of one supplied claim. Its authority comes
from replay against the original claim. Review the formula, scope, mode
and assumptions before accepting a certificate. An open assumption is
still a premise. A proof does not establish that the selected claim
captures a particular program.

## Construct and check a proof

Run `make tools` at the root. In a fresh directory for scratch files,
use the binaries in `.lake/build/bin`. For example, from the root run

    bin=$PWD/.lake/build/bin
    work=$(mktemp -d)
    cd "$work"
    echo 'sl free [] [p q p] (q ** (p ** p))' > reorder.spec
    "$bin/gnosis-prove" --claim reorder.spec reorder.claim
    "$bin/gnosis-prove" reorder.spec

Enter these commands, one per line.

    split [1]
    id
    split [0]
    id
    id
    save reorder.proof
    export reorder.cert
    quit

Replay the exported tree in a fresh process.

    "$bin/logic-check" --quantified reorder.claim reorder.cert

To rebuild it from a script, run

    "$bin/gnosis-prove" reorder.spec reorder.proof rebuilt.cert
    cmp reorder.cert rebuilt.cert

The two copies of p start at different positions. The first split sends
only position 1 to the left. The remaining branch renumbers the two
copies from zero. Exchange is recorded in the certificate. Choosing the
same position twice fails. A tensor split can also specify reusable
positions in a second list. For example, `split [] [0]` shares the first
assumption by explicit contraction when the rule allows it. A bare
`split` at additive conjunction uses the full context in each premise.

## Commands and scope

- `goals`, `undo`, `save FILE`, `load FILE`, `export FILE` and `quit`
  manage a session. Loading replays the script from the original claim.
  Outputs require new paths. Holes prevent export. A script is editable
  tactic input. A certificate is a complete proof tree.
- `--open sl CLAIM` or `--open r CLAIM` opens a previously encoded
  expected claim. Pass `--lemma key FILE` before positional arguments
  to make a direct certificate available to `use key`. The certificate
  has to check at the current goal. Supply it again when reloading the
  script. An exported tree contains the evidence and needs no script
  or lemma files.
- Write one claim per file. Its fields are level, mode, declarations,
  assumptions and conclusion. Use `free` for cut-free proofs and `full`
  to allow cut. Bracketed lists are space separated. A line beginning
  with # in a proof is a comment.
- In SL, `intro` introduces implication, term or predicate universals.
  `witness X`, `instantiate I X` and `cases I` handle the corresponding
  quantifiers. Replacement formulas see their formal arguments before
  captured variables. Use `open [I ...]` to open a generic goal and all
  selected resources under one fresh name. Use `openLeft [I ...]` for
  generic resources alone. Declarations such as `(name 0)` permit a
  nominal type. `(var 0)` and `(fresh 0)` extend the shared history.
- `apply I [J ...]` selects a linear implication and the resources for
  its argument. `cut A [J ...]` proves A from selected occurrences,
  then adds A to the remaining context. Other commands include `id`,
  `one`, `top`, `left`, `right`, `first I`, `second I`, `exchange [I ...]`,
  `promote`, `derelict I`, `weaken I` and `contract I`.
- In R, use `intro NAME` for implication, `intro` for universal or
  generic quantification, `apply NAME`, `cases NAME`, `exact NAME`,
  `assumption`, `reflexivity`, `witness X` and `instantiate NAME X`.
  A hypothesis can be used repeatedly. R has typed terms of sorts
  name, obj, code and arrows. Its relations and positive block
  definitions have separate syntax from SL predicate variables.

For a quantified R example, put this claim on one line.

    r free [] [] (all obj (nabla (ex obj (eq obj v0 v2))))

Use the following proof and replay with `logic-check --reasoning`.

    intro
    intro
    witness v1
    reflexivity

After the first two introductions, v0 is fresh and v1 is the original
object. The existential binder in the displayed claim shifts both
indices again. See the [executable sessions](../prover/Tests/Interactive.sh)
for higher-order terms, mutual induction and shared generic blocks.
An induction claim elaborates to the consequent of the selected law.
Applying that law creates the family of invariant obligations. The
session cannot finish after checking just one slot.

## Generalize and analyze R goals

`generalize SORT TERM` asks for a universal proof. It replaces
matching occurrences in the goal with a new bound variable and leaves
all hypotheses unchanged. For this example the assumption is already
general enough.

    r free [obj] [(all obj (rel obj 7 v0))] (rel obj 7 v0)

    generalize obj v0
    exact h0

The exported tree specializes the universal proof to the original term.
A hypothesis about just one object cannot discharge the stronger goal.
The tactic rejects a term that does not occur in the goal.

`cases H` on a disjunction creates two branches. On a conjunction
it introduces both components in one branch, using the first available
names case0, case1 and so on. An existential introduces a scoped witness
and the body. A generic hypothesis introduces a fresh name and the body.
In either case the original goal and hypotheses shift under the binder.
For example, the second component below refers to the outside variable.

    r free [obj] [(ex obj ((rel obj 1 v0) and (rel obj 2 v1)))] (rel obj 2 v0)

    cases h0
    cases case0
    exact case2

## Rewrite using equality

In R, `rewrite H` replaces occurrences of the left side of H in the
goal with its right side. `rewriteBack H` goes the other way. For example,
put this claim on one line.

    r free [obj obj] [] ((eq obj v0 v1) -> ((rel obj 7 v1) -> (rel obj 7 v0)))

    intro equal
    intro known
    rewrite equal
    exact known

The [tactic](../prover/Prover/Rewrite.lean) matches typed syntax and
shifts the pattern under binders. Bound variables stay bound. It
builds a replacement proof, deriving symmetry when needed. To select
particular occurrences, give a formula as a third argument. In this
formula v0 marks the positions to replace. Each variable from the
goal is one index higher. The checker must recover the original goal
when it fills the positions with the old term. `beta` and `eta` also
close goals matching the corresponding R equality rules.

In SL, use a position and always give this formula explicitly.

    sl free [(var 0) (var 0)] [(p v1) (= v0 v1) q] ((p v0) ** q)

    rewrite 1 ((p v0) ** q)
    split [0]
    id
    id

[Linear rewriting](../prover/Prover/LinearRewrite.lean) moves the
equality at position 1 to the pure prefix by exchange. The new goal is
`((p v1) ** q)` with both remaining resources in their original order.
Use `rewriteBack` for the opposite direction. `convert` checks a
beta/eta equality. With resources left it asks for a proof of one
from exactly those resources. Neither tactic adds a kernel rule.

Arbitrary context predicates in program specifications and automatic
conversion between R and SL remain open. Some internal fixed point
forms display raw trees. Review the separately supplied claim in its
original notation.

## Replay a checked program

`gnosis-replay` reads the reviewed interface, implementation, proof
and emitted IR. It rechecks the supported source workflow and compares
the entire file with the checked compiler result. It does not invoke
the workflow executable or Clang. For example, from the repository root

    make tools copy
    bin=.lake/build/bin
    p=examples/copy/copy
    work=$(mktemp -d)
    "$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" > "$work/review.json"
    "$bin/gnosis-replay" "$work/review.json" "$p.impl" "$p.proof" build/copy.ll

Here the snapshot is generated for demonstration. For a release use
an independently reviewed snapshot. Review imported dependencies too.
[Both utilities](../tests/integration/utility-replay.sh) supply their
CLI implementation and evidence plus the Flow lemmas. This is source
replay with the existing verifier libraries. For execution sections,
[the receipt theorem](reasoning-programs.md#what-release-replay-proves-about-cleanup)
preserves the R claims with and without the modeled registry cleanup
condition. A release that supplies no execution claims gets no
additional coverage from this result.

[Protocol induction](protocol-loops.md#two-programs-under-one-contract)
also exports the R composition with `--loop-claim` and `--loop-proof`.
Loop premises still need the program verifier. Exporting
a complete application as a single logic-check tree remains open.

Use `--limits` to inspect the workflow or replay defaults.
`gnosis-replay --fuel N ...` lowers the entry evaluation budget.
The tools read at most 8 MiB per input file. The default entry fuel
is 10000. Finite service replay limits individual materialized buffers
and input payloads to 1 MiB. Exit status 3 reports recognized budget
errors. Unsupported input or usage can give 2. Other failures give 1.
Only zero means acceptance. Classification currently uses diagnostics.
These limits do not bound total memory, conversion time, or proof size
after elaboration. Separate wire depth and token limits apply to
encoded claims and proof files.

### Check a complete scan driver

For a reader with a leaf CLI, a stdin path, a nonempty operand fold
and CLI exits, use the reviewed source and its emitted file together.
From the Gnosis root with the utilities built, run

    make tools
    u=../gnosis-linux-utilities
    p=$u/wc/wc
    .lake/build/bin/gnosis-replay --driver \
      "$u/review/wc.json" "$p.impl" "$p.proof" "$u/build/wc.ll" \
      --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof \
      --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof

[Driver.guarantee](../verifier/Verifier/ReleaseDriver.lean) connects
the reviewed spec and binding, the ML program and the exact emitted
file. For **every** immutable vector of NUL-free byte strings in the
signed argument bounds, there is at least one modeled interaction on
both sides. With sufficient capacity it has a joint SL service path
ending without a live buffer. The argument count plus one must be
below 2^31 and each word length plus two below 2^63. This existence
claim rules out an uncovered invocation. It cannot establish safety
on other schedules by itself.

[The driver claims](../verifier/Verifier/DriverCoverage.lean) also
quantify over the schedules specified for each branch.

- For an admitted invocation with no operands, the stdin path runs
  the reader under every active flag set, declared output choice,
  legal partition of less than 2^63 bytes and terminal read outcome.
  The buffer and output model uses EOF or error -1. The trace includes
  the same argument replies as the parser. Other required path atoms
  retain their own domains, including allocation refusal for wc.
- For a nonempty admitted operand list, the [ordered fold](stream-fold.md)
  covers every matching list of visits and footer replies. Argv can
  contain repeated operands. The resource frame survives the attempted
  prefix even when an output error stops the fold.
- For a display request, a wrong operand count or a rejected option,
  the exit contract specifies the message and status under the
  supplied output replies. [Position tracking](../verifier/Verifier/OptionPosition.lean)
  counts words consumed by flags and values. Moving within a cluster
  keeps the same argument index.

The proof uses [required facts](../prover/Prover/RequiredFacts.lean)
from the actual R conclusions. A conjunction requires both sides.
A disjunction requires only facts shared by both alternatives. The
selector skips implications. This is a sufficient syntactic test.
A proof of refusal alone can pass ordinary replay even if a read was
also established as an unused premise. Driver replay requires a live
zero-operand reader in the conclusion, an operand policy and an exit
policy. It prints the selected names. For wc these are `counted`,
`records` and `early`.

Put `--compare OTHER_IMPL OTHER_PROOF OTHER_IR` immediately after
`--driver` to replay a second release against the same review and
libraries. Both implementations must declare the same command,
including the help text. [Replacement](../verifier/Verifier/DriverReplacement.lean)
establishes the claims with a common sequence of service calls and
status for the same inputs and replies. Each file can have its own
initial parser probes. The sets of permitted buffer and output
outcomes agree under the service assumptions. A rejected option
must have the same position and option key in both executions.

This check uses the source verification and compiler proofs. It
requires the existing supported driver layouts and finite service
schedules. It gives no guarantee of physical delivery, fairness,
native conformance or termination against a service that never replies.
For independent file replay with narrower argument coverage, see
[argument-dependent scans](#check-argument-dependent-scans).

## Export an application proof section

A proof section has two parts. The `establish` list selects premises
by name from the specification. The R proof trees derive the named
conclusions from those premises. Use the ordinary proof terms when
writing a proof. Use a generated section when another process needs
to check the trees without the original proof terms or local lemmas.

    make tools emit
    bin=.lake/build/bin
    p=examples/emit/emit
    work=$(mktemp -d)
    set -- --memory "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/emit.ll
    "$bin/gnosis-replay" --claim results "$@" >"$work/claim"
    "$bin/gnosis-replay" --proof results "$@" >"$work/tree"
    "$bin/logic-check" --reasoning "$work/claim" "$work/tree"
    "$bin/gnosis-replay" --section "$@" >"$work/section"
    { head -1 "$p.proof"; cat "$work/section"; } >"$work/export.proof"
    "$bin/gnosis-replay" --memory "$p.impl" "$p.spec" "$p.bind" "$work/export.proof" build/emit.ll

Here the first line of the original proof contains the namespace.
The generated section retains the three premises empty, sent and
refused, followed by the tree for results. A generated `show` line
uses `by replay` followed by a quoted direct R certificate. Its content
is the same space-separated token sequence as the standalone proof.
File, token, decimal and depth limits also apply to inline evidence.

The same flags before the review path select the `executions` section
of a supported stream release. Keep the other sections and the original
review inputs. See the [cat and wc regression](../tests/integration/utility-replay.sh)
for the complete commands with provider and library arguments.
A release without execution claims has no such export.

[Sections](../prover/Prover/Sections.lean) checks the list of claims
in order. Each exported item has a standalone R tree. The expected
claim is the goal under the ordered premises, with each premise made
an explicit antecedent. `Trees.transfer` proves the conclusions for
any interpretation that satisfies the premises. `logic-check` checks
this conditional theorem. The meaning of each slot comes from the
application specification and cannot be recovered from its number.
Check the expected claim against the intended specification.

For an application guarantee, run `gnosis-replay` on the exported
section in its enclosing proof. It reestablishes the listed facts for
the actual program, reconstructs each expected goal, checks every tree
and compares the emitted file. An old tree alone cannot certify a
changed operation, return value or environment. The package contains
premise references. Replaying the program facts still requires the
verifier and the appropriate provider inputs. The other sections,
including general loop invariants, need their existing evidence.

## Standalone file certificates

Use `gnosis-file-check` to check a specific question. Does this decoded
IR file satisfy the selected execution, memory, loop or scan claims?
Give the checker an independently reviewed specification, the actual
IR file and a certificate. Only the producer needs the application's
original proof, implementation, bindings, source compiler, providers
or tactic scripts. Optional device checks have separate inputs below.

    make tools copy emit
    bin=.lake/build/bin
    work=$(mktemp -d)
    p=examples/copy/copy
    "$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" >"$work/review"
    "$bin/gnosis-replay" --file-proof "$work/review" "$p.impl" "$p.proof" build/copy.ll >"$work/copy.file"
    "$bin/gnosis-file-check" --executions "$p.spec" build/copy.ll "$work/copy.file"

    p=examples/emit/emit
    "$bin/gnosis-replay" --file-proof --memory "$p.impl" "$p.spec" "$p.bind" "$p.proof" build/emit.ll >"$work/emit.file"
    "$bin/gnosis-file-check" --memory "$p.spec" build/emit.ll "$work/emit.file"

The finite [packet](../verifier/Verifier/FilePacket.lean) starts with
`file executions` or `file memory`. Each `premise` names a definition
and supplies a list of runs. Each run lists the external calls, argument
widths, values and answers in order. The `show` lines carry the direct
R trees in specification order. The checker reconstructs the expected
formulas and slot numbers from the specification. It rejects a missing
run, wrong reply or extra goal. A certificate can prove a disjunction
by establishing one side. Read the printed conclusions and their
definitions to see which guarantees follow.

[Ground.Receipt.sound](../prover/Prover/Premises.lean) discharges the
premises of every R claim. It also requires a positive claim and gives
a witness to at least one actual case. The two `Checked.guarantee`
theorems give the case meanings.

- [Executions](../verifier/Verifier/FileExecution.lean) selects the
  executions block after the header and optional CLI declaration.
  A premise needs one run per input pattern. Every matching argument
  vector gives the same replies to the recorded argument reads.
  A read of an unspecified suffix fails. With the declared service
  answers, every fuel budget follows a safe prefix and sufficiently
  large budgets finish. A completed run that answers the same requests
  identically after the same history has those calls and status.
- [Memory](../verifier/Verifier/FileHeap.lean) checks one run per
  selected input, starting with an empty heap. The heap model computes
  allocation identities, loads, stores and frees. Every result must
  agree with the supplied transcript. The result includes a joint
  linear heap and service path, the specified return value, consumption
  of all replies, and cleanup of allocations, buffers and acquired inputs.

Both require legal schedules and restoration of the modeled buffer
registry. The checker covers only the selected section. In particular,
a finite execution certificate skips loop, helper, scan and CLI proofs. It cannot tell
whether a compiler produced this file, whether other inputs succeed,
or whether a native runtime implements the model. Use release replay
for source checking and exact file comparison.

### Replay a buffered reader from IR

Use this mode to check the empty argument case of the scan specification's
`paths` section. The file must implement the counters at every read
boundary, the calls after the last read and the declared exit status.
For example, from the Gnosis root, with a built utilities checkout, run

    make tools
    bin=.lake/build/bin
    work=$(mktemp -d)
    u=../gnosis-linux-utilities
    p=$u/wc/wc
    "$bin/gnosis-replay" --file-proof --scan "$u/review/wc.json" \
      "$p.impl" "$p.proof" "$u/build/wc.ll" \
      --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof \
      --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof >"$work/wc.scan"
    "$bin/gnosis-file-check" --scan "$p.spec" "$u/build/wc.ll" "$work/wc.scan"

For wc the conclusion is `stdin = (refused and counted)`. With no
arguments and no flags this includes all three counts. Each permitted
chunking of any input shorter than 2^63 bytes must give the specified
result. The checker enumerates the declared Boolean output choices,
including simultaneous failures. It checks both EOF and negative read
results. The [service guarantee](byte-scans.md#checking-a-decoded-file)
covers EOF and the modeled error code -1 with enough buffer capacity.

The [producer](../verifier/Verifier/ReaderExport.lean) uses the reviewed
source to suggest locations. The [checker](../verifier/Verifier/FileReader.lean)
reads the `file scan` key, three labels (read, byte loop, exit), and
thirteen stack slot indices. The slots name the descriptor, handle,
capacity, running bit, failure bit, three counters, classifier bit,
current buffer, unread count, byte offset and current byte, in order.
They must be distinct and in bounds. The rest contains the R control
invariant, induction cases, selected premise names and direct R trees.
The invariant always uses `running` and `readError`. The name of the
source guard comes from the binding and may vary.
Replay checks the invariant at entry, on every positive transition
and at both exits for every allowed incoming error bit. Labels and slots are hints. A byte case has to agree with both
the specification and the instructions. No lookup of ML source,
review snapshot or compiler output is needed during standalone checking.

Use `--compare OTHER_IR --using OTHER_CERT` before `--scan` to compare
two layouts with the same specification and ordered premises. Omit
`--using` to reuse the first certificate. The [integration tests](../tests/integration/utility-replay.sh)
reverse all six reader declarations and also try a nested read dispatch.
A file that classifies byte 14 in place of byte 13 passes the example
runs and fails the induction. The [second scanner](../tests/integration/byte-scan.sh)
uses a two-byte buffer, counts overlapping matches and has no example runs.

### Check argument-dependent scans

Use the same certificate and reviewed spec. Both commands also check
the original empty argument case.

    "$bin/gnosis-file-check" --scan-cli "$p.spec" "$u/build/wc.ll" "$work/wc.scan"
    "$bin/gnosis-file-check" --scan-cli "$p.spec" "$u/build/wc.ll" "$work/wc.scan" \
      --argv -lwc --words -- -

The first checks each subset of the declared switches against each
operand domain of every selected premise. For wc this means eight
flag sets, including the default counts. The counted premise exercises
both implicit stdin and an explicit dash. The [vector generator](../verifier/Verifier/ReaderCoverage.lean)
uses long options followed by `--`, separate short options in reverse
order, and a cluster for two or more switches without required values.
Short forms use a terminator before an option-like operand. A required
value is the single byte `x`. The operand count is the declared count
or the grammar minimum. Each operand repeats the specified first word
or the empty word. Identical vectors are checked once per case. These
are concrete representatives. An unbounded domain still has only
these representatives in this mode.

The second checks one additional vector. Everything after `--argv`
belongs to the program. The reference grammar must accept the vector
and every selected premise must have at least one matching domain.
All matching domains must pass. For example, the wc counted path for
stdin cannot justify reading an arbitrary named input file.

Both commands check the behavior selected by the parse. They do not
require an implementation to compute or store the reference parser's
internal state. See the [file theorem](byte-scans.md#argument-dependent-paths)
for the quantifiers. Put `--compare OTHER_IR --using OTHER_CERT` before
`--scan-cli` to compare two implementations under the same query.
The checker allows up to ten independent reply choices per premise
and, in combination mode, at most fourteen switches and choices
together. Argument counts and local replay steps must fit the fuel.

Neither command proves the parser for all possible argument vectors,
the repeated operand fold, arbitrary user control invariants or native
behavior. Use source replay for the broader driver proofs. Neither
scan mode accepts `--api`.

### Check a replacement for a finite schedule

Put `--compare OTHER_IR` before the mode. Both files must pass the
same certificate. [Checked.replacement](../verifier/Verifier/FileReplacement.lean)
pairs the evidence for each selected premise before deriving the R
claims. This prevents two files from relying on different alternatives
of a disjunction. Stream runs share argument reads, calls and status.
Memory runs share the ABI transcript, effect log, final state and result.
The files may use different internal instructions and take different
numbers of steps. A correct implementation using a different transcript
can need fresh evidence. No equivalence on unlisted inputs follows.

The [file tests](../tests/integration/file-proof.sh) reverse a comparison
and its operands. The [utility tests](../tests/integration/utility-replay.sh)
reuse one wc certificate across a declaration reorder and a changed
branch structure. They also check cat and reject a false argument reply.

Optional `--fuel N` comes first. The default and maximum are 10000.
Each file has an 8 MiB limit. Each explicit tape has at most 10000 events.
Signed ABI magnitudes have at most 10 digits for i32 and 19 for i64,
and must fit their width. The existing R wire limits apply to each tree.
Only exit status zero means acceptance. These limits do not give a
bound on total checking time or memory use.

### Replay a loop from IR

A successful immediate write cannot tell you what happens when the
device refuses the first byte. For a proof covering any finite number
of retries, select the loops section. After `make tools retry` run

    bin=.lake/build/bin
    work=$(mktemp -d)
    p=examples/retry/retry
    "$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" >"$work/review"
    "$bin/gnosis-replay" --file-proof --loops "$work/review" "$p.impl" "$p.proof" build/retry.ll >"$work/retry.file"
    "$bin/gnosis-file-check" --loops "$p.spec" build/retry.ll "$work/retry.file"

The last command needs only those three files. It reads the loop
definitions and claims from the execution specification. The
[certificate](../verifier/Verifier/FileLoop.lean) contains a decoded
loop label, rows of local values, optional resource and rank evidence,
the R composition tree, named premises and one R tree for each goal.
The label and rows are proposals. The checker validates them against
the instructions. It also checks reply coverage, reachability, and the
ownership, counter, byte and progress obligations declared in the spec.

For each established loop atom, [the file theorem](../verifier/Verifier/LoopSimulation.lean)
covers every argument count encoded as i32 and every finite path
from the declared start to the exit. It includes the calls before and
after the loop. Every interpreter budget follows a safe prefix or
finishes. A sufficient budget exists for each path. Every completed
run with compatible replies has those exact requests and status.
A positive R claim guarantees at least one established atom with a
complete path. An implication or disjunction can establish less than
all the declared atoms. There is no assumption that retries eventually
succeed.

The checker uses `--fuel` for each local proof from entry to the label,
from one visit to the next, or from the label to return. It checks
each declared edge once. Induction composes these proofs for paths of
arbitrary finite length. See [frame and control restrictions](protocol-loops.md#file-invariants).
Failure to check a proposed invariant leaves the claim unproved.

For a closed buffer protocol such as [copy](../examples/copy/copy.spec)
there is a [converse theorem](../verifier/Verifier/LoopService.lean).
Start with a completed file interaction, the modeled registry attempts
and valid direct byte offers. The checker can recover a protocol path
with exactly that history and return word. The modeled registry is
empty on return. Successful copy requires EOF and every received byte
accepted in order. On error, accepted bytes form a prefix. From a
prefix between calls a legal continuation exists at the same registry.
At least one run exists for each in-range argument view and sufficient
capacity, even with arbitrary finite interruption counts. These claims
use the [modeled services](byte-windows.md#prefixes-between-calls).
They exclude native conformance, delivery to an external destination
and progress under permanent blocking.

The checker announces this extra result only if every declared atom
passes `Inclusion.eligible`. This requires a window capacity, a byte
conservation link, an empty initialization script, signed arguments
on the edges and only deterministic buffer releases after the loop.

### Compare different loop invariants

The retry and countdown files have different guards and local state.
Using the previous review, keep the original spec and supply a second
certificate for the second file.

    q=examples/retry/countdown
    "$bin/gnosis-workflow" --build "$q.impl" "$p.spec" "$p.bind" "$q.proof" "$work/count.ll"
    "$bin/gnosis-replay" --file-proof --loops "$work/review" "$q.impl" "$q.proof" "$work/count.ll" >"$work/count.file"
    "$bin/gnosis-file-check" --compare "$work/count.ll" --using "$work/count.file" \
      --loops "$p.spec" build/retry.ll "$work/retry.file"

Without `--using`, both files must pass the first certificate.
[Checked.replacement](../verifier/Verifier/LoopDevice.lean) requires the
same ordered loop premises. The files may use different R derivations.
Both must realize each established path with the same calls, replies
and status. For eligible buffer protocols, `Checked.sameService` also
proves that each completed modeled interaction of either file is one
of the other, with the same interruptions and final registry state.
No equality of running time or behavior outside the model follows.

### Check service paths against device theories

Supply one or more `--api SPEC BIND PROOF` groups after the optional
fuel and comparison flags. These are the devices' own specifications,
bindings and proofs. The application inputs remain its spec, IR and
file certificate. For example, after `make tools tallies` run

    bin=.lake/build/bin
    work=$(mktemp -d)
    p=examples/tallies/tallies
    b=libraries/devices/BufferSlot
    n=libraries/devices/Newline
    "$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" >"$work/review"
    "$bin/gnosis-replay" --file-proof "$work/review" "$p.impl" "$p.proof" build/tallies.ll >"$work/tallies.file"
    "$bin/gnosis-file-check" --api "$b.spec" "$b.bind" "$b.proof" \
      --api "$n.spec" "$n.bind" "$n.proof" \
      --executions "$p.spec" build/tallies.ll "$work/tallies.file"

The execution named immediate allocates a buffer, sends one newline,
then frees the buffer. Each device starts in its declared initial state.
A call advances its owner and preserves the other devices. The checker
requires distinct namespaces, disjoint operation bindings, exactly one
owner per service call and an established case using each device.
Argument probes and the heap ABI have their own checks. A memory
certificate uses the same device check for the service calls interleaved
with its heap operations.

[Linked.guarantee](../verifier/Verifier/FileDevice.lean) proves the R
claims with a [joint device path](../verifier/Verifier/DevicePath.lean)
for the service schedule inside each case. With `--compare` the same
path witnesses both implementations. A supplied device can be used in
one established case and absent in another. The check covers the calls
and answers of those cases. It gives no assurance about other answers,
termination of retries or the behavior of a native device.

For all finite paths, repeat the last two commands with
`--file-proof --loops` and `--loops` in place of `--file-proof` and
`--executions`. [Loop device replay](../verifier/Verifier/LoopDevice.lean)
checks every edge and both boundaries against the device models. Every
supplied device must be invoked on a complete path through an established
premise. Removing the refusal transition from the newline device now
fails even when the immediate execution case still passes.
