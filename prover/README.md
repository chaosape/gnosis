# Prover

Use `gnosis-prove` to prove a single goal interactively or replay a
script. It exports a tree that [Logic](../logic/README.md) can check
without the session, script or tactics. To prove a property of an ML
implementation, use the [Verifier](../verifier/README.md) instead.

## From goal to checked proof

Run from the repository root. This example swaps two linear assumptions.

```sh
make tools
bin=.lake/build/bin
work=$(mktemp -d)
echo 'sl free [] [p q] (q ** p)' > "$work/swap.spec"
printf '%s\n' 'split [1]' id id > "$work/swap.proof"
"$bin/gnosis-prove" --claim "$work/swap.spec" "$work/swap.claim"
"$bin/gnosis-prove" "$work/swap.spec" "$work/swap.proof" "$work/swap.cert"
"$bin/logic-check" --quantified "$work/swap.claim" "$work/swap.cert"
```

The claim comes from the goal alone. The split sends occurrence 1
to the left goal, q. Occurrence 0 remains for p. Each `id` closes a
branch. Using `split [0]` here leaves the wrong resource on both sides.

## Accepted languages

A session specification contains one ASCII goal. Write the level,
proof mode, declarations, assumptions and conclusion in that order.
Lists use spaces. Parentheses group formulas. Use `free` to exclude
cut or `full` to permit it. A proof file contains one command per
line. A line beginning with `#` is a comment.

| Level | Goal and proof language | Replay flag |
| --- | --- | --- |
| `sl` | [Linear syntax](Prover/LinearSyntax.lean), occurrences numbered from zero, connectives, term and predicate quantifiers, generic names and equality | `--quantified` |
| `r` | [Reasoning syntax](Prover/ReasoningSyntax.lean), reusable hypotheses, typed terms, relations, quantifiers and supported induction goals | `--reasoning` |

For example, introduce the quantified variable, open a fresh name and
choose the original variable as the witness in R.

```sh
bin=.lake/build/bin
work=$(mktemp -d)
echo 'r free [] [] (all obj (nabla (ex obj (eq obj v0 v2))))' > "$work/name.spec"
printf '%s\n' intro intro 'witness v1' reflexivity > "$work/name.proof"
"$bin/gnosis-prove" --claim "$work/name.spec" "$work/name.claim"
"$bin/gnosis-prove" "$work/name.spec" "$work/name.proof" "$work/name.cert"
"$bin/logic-check" --reasoning "$work/name.claim" "$work/name.cert"
```

The innermost binder has index zero. Opening the generic binder shifts
the original variable to `v1`. The additional existential binder in
the goal shifts it to `v2`.

## Interactive use

Run `gnosis-prove GOAL.spec` or `gnosis-prove --open sl CLAIM` with an
encoded claim. Use `r` in place of `sl` for R. Enter the same commands
as in a script. Use `goals` to inspect the state, `undo` to back up,
and `quit` to leave. An unfinished session exits with failure.

- `save FILE` writes the script even while goals remain. `load FILE`
  replays one from the original claim. `export FILE` requires a completed
  proof. Use fresh paths for all outputs.
- Put `--lemma NAME CERT` before the goal to make a checked tree
  available to `use NAME`. Supply it again when replaying the script.
- `gnosis-prove GOAL.spec SCRIPT.proof` checks without exporting.
  For an independently reviewable result, export as above and run
  `logic-check` against the expected claim.

See [commands and scope](../docs/proof-sessions.md#commands-and-scope)
for exchanges, application, binders and rewriting. The
[session implementation](Prover/Session.lean) shares replay between
the shell and batch mode. [R theory libraries](../docs/reasoning-programs.md#define-and-reuse-lemmas)
use a separate theorem and proof grammar under `gnosis-workflow --reason`.

## Acceptance tests

| Accept | Reject |
| --- | --- |
| Two uses of identity with two occurrences of `p` | The same split with one occurrence |
| Sharing `!p` with checked structural rules | Sharing `p` or promoting `one & p` to `!p` |
| A valid cut in full mode | The same cut node in free mode |
| A scoped predicate instance and a common nominal history | A captured variable, changed sort or inconsistent name across branches |
| A proved theorem applied at its declared level | A wrong level, missing premise, circular reference or unproved assumption |
| Fresh replay of complete evidence without tactics | A hole, altered goal, stale import or changed audited contract |

See the [roadmap](../docs/roadmap.md) for remaining work.
The [session tests](Tests/Interactive.sh) replay exported proofs in a
separate process. The reasoning kernel remains in Logic.
