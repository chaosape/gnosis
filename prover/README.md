# Prover

Use `gnosis-prove` to build a proof and `logic-check` to check it.
See [proof sessions and independent replay](../docs/proof-sessions.md)
for a complete example. An AI agent can produce evidence directly. A person or agent
can also build it interactively. Both workflows end with the same check
against an independently supplied claim.

## What works today

[Gnosis source proofs](../docs/reasoning-programs.md) can use local and
imported theorem schemas. [Apply](Prover/Apply.lean) matches lemmas at
arbitrary R term scopes. [Contracts](Prover/Contracts.lean) checks
required exports by formula. [Ground](Prover/Ground.lean) connects
closed R derivations to facts discharged by evidence-producing checks.

| Interface | Checked scope |
| --- | --- |
| [logic-check](../logic/CheckMain.lean) | External JSON claims and certificates for propositional and typed first-order logic |
| [Quantified checker](../docs/quantified-certificates.md) | Typed trees and [token replay](../docs/indexed-replay.md) for all 37 rules at a supplied signature |
| [Higher-order R](../docs/higher-reasoning.md) | `logic-check --reasoning` checks typed evidence, induction and coinduction, and references to earlier theorems |
| [Quantified files](../docs/indexed-replay.md#quantified-files) | `logic-check --quantified` replays claims with finite signature prefixes |
| [R theories](../libraries/reasoning/) | `gnosis-workflow --reason` checks definitions and proofs. `--r-claim` and `--r-proof` export independent checker inputs |
| [Interactive construction](ProveMain.lean) | R and SL goals, [equality rewriting](../docs/proof-sessions.md#rewrite-using-equality), undo, saved sessions and checked export |
| [Application sections](../docs/proof-sessions.md#export-an-application-proof-section) | Export ordered premise names and all direct R trees, then verify the selected program facts again on import |
| [File evidence](../docs/proof-sessions.md#standalone-file-certificates) | Check each selected premise and R tree against independently supplied specification and IR inputs. Compare two files on common evidence |
| Joint generated-data R replay | Planned |

The existing typed checkers and proofs live in [Logic](../logic/).
The quantified SL decoder checks the supplied indices and reconstructs
typed trees. The [implementation handoff](../docs/deepseek-plan.md)
lists remaining file audits, replay tests and interactive tasks.

## What counts as a proof

| Claim | Required evidence |
| --- | --- |
| A particular linear sequent, such as `[p,q] ; [] |- p ** q` | A checked linear derivation for exactly that sequent and mode |
| A property of arbitrary sequents, such as [tensor sharing](../docs/two-level-logic.md#what-a-theorem-author-sees) | A checked proof in the reasoning logic R |
| Use of a general theorem to close a linear goal | Replay an ordinary linear certificate, or check the R application and invoke a proved correspondence for its precise conclusion |

For the first implementation, use direct replay for linear goals. A proof
that some certificate exists gives no executable procedure to extract it.
Any later bridge accepting reasoning evidence directly needs its own
acceptance theorem. Never treat an arbitrary reasoning proposition as a
linear fact.

## Build order

### 5a. Check a submitted linear proof

1. Fix an expected claim independently of the proof. Include the logical
   level, signature, admitted definitions, shared history, proof mode,
   context occurrences and conclusion. Compare any claimed bounds too.
2. Define finite raw evidence and a decoder that validates scope, sorts,
   arities, references, binders, substitutions and each premise. Construct
   typed values only after checking their indices. Retain the current
   checks for promotion, cut mode and term conversion.
3. Prove that successful decoding and checking entail derivability of
   the expected claim. Establish representability and replay for all
   supported proofs. Cover both modes and every quantified constructor.
   Include the byte format in the proof boundary or identify exactly which
   parts of deserialization and claim interpretation remain trusted.
4. Run a standalone command with separate claim and evidence inputs.
   Report the first failed obligation. Invalid evidence, unsupported input
   and resource exhaustion must never report acceptance.

This low-level proof format can precede the Gnosis source parser.
Full-mode checking can accept cut directly. Eliminating cuts, searching
for proofs and choosing a preferred order of rules are optional.

### 5b. Check reasoning proofs and composed claims

Higher-order R has independent replay with soundness, coverage and
acyclic theorem references. The [closed tensor proofs](../docs/propositional-bridge.md)
have token coverage. Export the actual evidence and test it from disk.
Check the [two-level correspondence](../docs/two-level-logic.md#adequacy)
for each supported fragment. A reference to a general theorem must carry
checked instantiations and discharge all premises.

The first exercise uses the tensor theorem on two identity proofs.
Verify that the combined context contains both occurrences. Then use
one shared boxed assumption and verify that only this assumption can
be contracted. Test a shared nominal history when binders are supported.

### 5c. Build the interactive theorem prover

- Show the current level, goal, scoped declarations, proof mode and
  remaining holes. Distinguish reusable assumptions from individual
  linear occurrences, including equal ones.
- For linear goals, offer introduction, explicit splitting, exchange,
  instantiation, rewriting and use of saved lemmas. Expose the resulting
  subgoals and check fresh-name and promotion conditions.
- For reasoning goals, [generalize terms and analyze hypotheses](../docs/proof-sessions.md#generalize-and-analyze-r-goals).
  Apply induction over admitted blocks. The interactive generalized
  merge proof and automation for context relations remain open.
- Support saving incomplete sessions, undo and replay. Export complete
  evidence for batch checking. Tactics, search and AI suggestions have
  no authority to mark an obligation proved.

At [milestone 8](../docs/roadmap.md#8-deliver-the-audited-source-workflow),
connect `.spec` and `.proof` elaboration and the exact obligations from
Verifier. Revalidate dependencies when a theorem, definition, binding
or implementation changes.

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
