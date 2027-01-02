# System review of the utility guarantees

**What can a user rely on?** Given a checked scan release, enough
buffer capacity and an in-range invocation, at least one interaction
of the source and decoded file ends with no live logical buffer. For
every case required by the reviewed R claims, the file follows the
specified requests and returns the specified status when given those
replies. A comparison can establish the same cases for two releases.
Whether the cases cover every reply a service can give remains open.

This review used Gnosis `2b06fc7` and utilities `488abb6`.
Following Adam Chlipala's
[Prove Responsibly in 2027](https://stng.substack.com/p/prove-responsibly-in-2027),
it starts from the observable claim and asks which wrong behaviors
could still satisfy it. The resulting [work order](roadmap.md#next-priority-for-v08-and-c06)
takes priority over expanding replay to more inputs.

## Read the quantifiers first

[Driver.guarantee](../verifier/Verifier/ReleaseDriver.lean) takes a
release receipt and a checked driver. It connects the canonical review
snapshot, resolved specification and binding, reviewed command grammar,
typed source and exact emitted IR. Reviewers still have to approve the
snapshot and inspect what the resolved predicates mean.

- **All in-range invocations, at least one interaction each.**
  [Sized](../verifier/Verifier/OptionLoop.lean) uses an immutable
  argument view with no embedded NULs, a count plus one below 2^31
  and each word length plus two below 2^63. The limit must cover both
  declared buffer capacities. [Claims.total](../verifier/Verifier/DriverCoverage.lean)
  can use immediate EOF on implicit stdin. This rules out an empty set
  of runs. It cannot rule out an omitted failure case.
- **Every case in each required family.** Read the actual domains of `Claims.stdin`,
  `Claims.operands` and the CLI exits. For the reviewed wc, the stdin
  claim includes allocation refusal, finite read partitions below
  2^63 bytes, EOF or read failure and declared output failures. A read
  failure still counts the consumed prefix. The nonempty fold assumes
  successful allocation, follows the attempted operands in order and
  uses modular i64 totals. The separate refusal claim covers every
  successful leaf parse. An invalid option has its own exit claim.
- **One expected history at a time.** [File.Included](../verifier/Verifier/FileBehavior.lean)
  gives prefix safety at every evaluation budget, completion with enough
  fuel for the expected replies and agreement of completed compatible
  runs. Compatibility requires the same answer to the same request
  after the same history. An environment that gives a different answer
  at that point needs coverage of its own.
- **Shared observations.** [Driver.replacement](../verifier/Verifier/DriverReplacement.lean)
  requires equal reviewed inputs and commands. Both files realize
  the same required cases. Initial argument probes may differ. For
  a service-complete case, the possible final service states agree
  after those probes. No inclusion of arbitrary executions follows
  from pairing these cases alone.

Cat has a different proof. Its specification assumes an ordered copy
session, proves byte balance and requires all received bytes to be
accepted on success. [Emitted.session](../verifier/Verifier/ServiceInclusion.lean)
carries a `MainRun` including argument probes, selection of the new
argument view, copy calls and status to the file. The missing direction
starts with a file interacting with the services and derives the session.
[File inclusion](../verifier/Verifier/FileInclusion.lean) and
[prefix continuation](../verifier/Verifier/FilePrefix.lean) already
provide a precedent for eligible buffer and byte protocols.

## Replacement experiment

A refusal on `wc -l` should report an error and return 1. A temporary
implementation reported the error and returned 0 when only lines were
selected. The general refusal predicate remained defined. Only the
requirement to prove it in the stdin conclusion and the corresponding
proof were removed. The finite `noBuffer` claim still covered no flags,
`-w`, `-lc` and `--` followed by one operand. It missed `-l`.

| Check | Observed result |
| --- | --- |
| Compare both emitted files under the reduced contract | Accepted the shared cases |
| Prove the changed source against the original spec and proof | Rejected with `fact 'refused': path [lines]: expected status 1, got 0` |
| Keep a reader premise but require only refusal in the stdin conclusion | Standalone scan replay accepted the narrow claim. Driver replay rejected the missing required reader |

The first comparison used a new review snapshot. The original contract
and both repositories' utility inputs stayed unchanged. This shows why
a reviewer needs the scope of a guarantee alongside a successful check.
It gives no evidence of a wrong result from the original wc.

[Standalone replay](../verifier/Verifier/FileReader.lean) can establish
a live reader among the premises. [Driver selection](../verifier/Verifier/DriverCoverage.lean)
requires the [R conclusion to demand](../prover/Prover/RequiredFacts.lean)
a live reader, an operand fold and exits. Neither criterion establishes
that all environment choices are present. Keep narrow replay available.
Require a separate coverage proof for a whole-program guarantee.

## Different service domains

A tempting bridge between [ServiceTrace](../verifier/Verifier/ServiceTrace.lean)
and [Schedule](../verifier/Verifier/ServiceSchedule.lean) is false.
For each single body call below, I checked in Lean that
`ServiceTrace.Complete argv 32 [call] []` holds and
`Schedule.Legal argv.words.length [call]` fails.

| Call | Reason the two checks differ |
| --- | --- |
| `putByte 3 65` returns 0 | The output model accepts this byte and reply. The handle model limits destinations to 1 and 2. |
| `reportError 1` on an empty argument view | An output report can carry any index. The handle model requires an index from 0 through the current count. |
| A valid `Statement.Argv.read` inside the body | Scan traces allow argument probes there. The finite schedule checks probes separately before the body. |

These are counterexamples to the unrestricted bridge. Reachability in
either utility is a separate question. The operand fold adds its own
protocol. A real scan of a dash can inspect the argument after allocation.
Moving all probes to the front would lose that behavior. Track the
current view and distinguish borrowing stdin in wc from acquiring a
descriptor to close in cat. Preserve call order across projections.

[OutputTrace.request](../verifier/Verifier/OutputTrace.lean) also loses
the original operation. Writing byte 49 and printing integer 1 to stdout
with status 0 offer exactly the same byte. A proof about accepted bytes
can use this projection. A proof about the calls made to a provider
must keep the typed calls.

<details>
<summary>Recheck the service examples in Lean from the toolkit root</summary>

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
import Verifier.ServiceSchedule
open Gnosis.Verifier.Stream Gnosis.Language
open Gnosis.Libraries.Arguments (View)
open Symbolic.Resource

def offChannel : StreamCall := .mk .putByte [.i32 3, .i64 65] (.i32 0)
def outsideView : StreamCall := .mk .report [.i32 1] .unit

private theorem checkSingle (argv : View) (c : StreamCall)
    (arg : c.op = .argByte -> Statement.Argv.Valid argv c)
    (routed : ServiceTrace.probe c = true \/ (OutputTrace.request c).isSome = true)
    (output : OutputTrace.Good c) (noMem : memory c = false)
    (unsupported : Schedule.handle {count := argv.words.length} c = none) :
    ServiceTrace.Complete argv 32 [c] [] /\ Not (Schedule.Legal argv.words.length [c]) := by
  constructor
  . apply ServiceTrace.complete
    . intro e hit; cases hit with
      | head => exact .inr routed
      | tail _ no => cases no
    . intro e hit; cases hit with
      | head => exact arg
      | tail _ no => cases no
    . apply OutputTrace.Valid.guarantee
      intro e hit; cases hit with
      | head => exact output
      | tail _ no => cases no
    . have silent : [c].filter memory = [] := by simp [noMem]
      refine .intro (.intro {} (.intro ?_ rfl)) ?_
      . rw [transfer_iff, silent]; exact .nil _
      intro t h
      rw [transfer_iff,silent] at h
      cases h
      exact .intro (.inl rfl) rfl
  . intro h
    let .intro t (.intro yes _) := h.1
    simp [List.foldlM,unsupported] at yes

example (v : View) : ServiceTrace.Complete v 32 [offChannel] [] /\
    Not (Schedule.Legal v.words.length [offChannel]) :=
  checkSingle v offChannel (fun h => nomatch h) (.inr rfl)
    (by unfold offChannel; simp [OutputTrace.Good]) rfl rfl

def emptyView : View := .mk [] (by intro _ h; cases h)
example : ServiceTrace.Complete emptyView 32 [outsideView] [] /\
    Not (Schedule.Legal 0 [outsideView]) :=
  checkSingle emptyView outsideView (fun h => nomatch h)
    (.inr rfl) trivial rfl rfl

example (v : View) (i : Int32) (k : Int64) :
    ServiceTrace.Complete v 32 [Statement.Argv.read v i k] [] /\
    Not (Schedule.Legal v.words.length [Statement.Argv.read v i k]) :=
  checkSingle v _ (fun _ => .intro i (.intro k rfl)) (.inl rfl) trivial rfl rfl

def digit : StreamCall := .mk .putByte [.i32 1, .i64 49] (.i32 0)
def number : StreamCall := .mk .putInt [.i32 1, .i64 1] (.i32 0)

example : digit.op != number.op /\
    OutputTrace.request digit = OutputTrace.request number := by
  decide
LEAN
```

</details>

[Clear](../verifier/Verifier/SymbolicEffects.lean) means that the logical
buffer heap is empty or has a vacant slot. [Receipt.lifetime](../verifier/Verifier/Release.lean)
proves the stronger modeled registry result for the execution claims
selected by the receipt. Applying that result to arbitrary driver
histories requires a proof connecting those histories to the registry
steps. A buffer frame alone cannot supply this proof.

## What remains trusted

- The human review must cover the intended observable properties, bounds,
  errors, progress assumptions, initial resources and exact approved
  inputs. Check that the elaborated R and SL obligations express them.
  The logic checker proves submitted judgments. A valid proof of a
  weaker claim cannot strengthen the interface.
- The Lean theorems concern typed evidence. The release process still
  relies on running the intended tools on the intended files. Keep
  evidence replayable and link each client assumption to its provider's
  guarantee in the same checked model.
- The endpoint is the Gnosis interpreter for a subset of LLVM IR.
  Connecting it to LLVM, native linking, C pointer lifetimes, the
  launcher, POSIX services, OS and hardware remains open. A modeled
  report identifies an index. It does not fix the native diagnostic
  text. Accepted bytes can still fail to reach the destination.
  Blocking and indefinite retries require separate progress assumptions.

The local checks passed, including release replay and reproduction
of both native builds. The axiom audit for `Release.Driver.guarantee`,
`Release.Driver.replacement` and `FileProof.Reader.Commands.guarantee`
reported `propext`, `Classical.choice` and `Quot.sound`. Build
reproduction checks artifact identity. Native refinement remains open.

## Reproduce the comparison

Run this from the toolkit root after `make check-all`. It copies the
local wc sources into a temporary directory. The last check expects
the original contract to reject the edit.

```sh
(
set -eu
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
wcdir=$tmp/wc
mkdir "$wcdir"
cp ../gnosis-linux-utilities/wc/wc.* "$wcdir/"
bin=.lake/build/bin
wf=$bin/gnosis-workflow
client() {
  "$@" --cli libraries/cli/Cli.impl libraries/cli/Cli.spec \
    libraries/cli/Cli.bind libraries/cli/Cli.proof \
    --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof
}

sed 's/ensures stdin : (refused and counted)/ensures stdin : counted/' \
  "$wcdir/wc.spec" > "$tmp/partial.spec"
sed -e 's/establish \[refused, counted\]/establish [counted]/' \
    -e 's/show stdin by pair refused counted/show stdin by counted/' \
  "$wcdir/wc.proof" > "$tmp/partial.proof"
sed 's/if buffer < 0 then (reportError 0; 1)/if buffer < 0 then (reportError 0; if !wantLines then (if !wantWords then 1 else if !wantBytes then 1 else 0) else 1)/' \
  "$wcdir/wc.impl" > "$tmp/change.impl"

"$wf" --interface "$tmp/partial.spec" "$wcdir/wc.bind" > "$tmp/review.json"
for src in "$wcdir/wc" "$tmp/change"; do
  client "$wf" --build "$src.impl" "$tmp/partial.spec" "$wcdir/wc.bind" \
    "$tmp/partial.proof" "$src.ll"
done
client "$bin/gnosis-replay" --driver --compare "$tmp/change.impl" \
  "$tmp/partial.proof" "$tmp/change.ll" "$tmp/review.json" \
  "$wcdir/wc.impl" "$tmp/partial.proof" "$wcdir/wc.ll"
if client "$wf" --prove "$tmp/change.impl" "$wcdir/wc.spec" \
    "$wcdir/wc.bind" "$wcdir/wc.proof" > "$tmp/full.log" 2>&1; then
  echo "Unexpected success under the original contract"
  exit 1
fi
grep -F "fact 'refused': path [lines]: expected status 1, got 0" "$tmp/full.log"
)
```
