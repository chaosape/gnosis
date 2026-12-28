# Gnosis implementation handoff for DeepSeek

## Assignment

Work in this repository. Start with G0, then follow the session order below.
Keep producing checked results. A plan, generated syntax or passing example
does not close a theorem. At each checkpoint record the exact command,
result, proof boundary and first unfinished item in HANDOFF.md.

The user wants to write, execute and prove a program. The first target
is [a random list built from an empty heap](random-list.md). Compute
its sum, release all cells, print the signed decimal result and LF on
stdout, and build an executable through LLVM. The handwritten LLVM
target runs today. Use it to test the source implementation. The central logic
task is embedding all of linear logic in the reasoning logic. The first
demo and the complete embedding have separate acceptance tests below.
There is no verified time estimate for the remaining research.

### Session order

G1-G5 identify work areas. They need not finish in numerical order.
For a session aimed at writing and proving the first program, use this order.

1. **Reproduce the baseline.** Run G0 and the short G3 command. Record
   the three exit statuses. Fix a broken baseline before depending on it.
2. **Get one node working.** Start G4 with typed data. Execute an
   empty run and a one-node run, including open and close. For a draw
   of 7 require exactly one allocation, two stores, a read of that
   same node, one release and stdout bytes [55, 10]. Keep debug traces
   separate from program output. Require exit status 0.
3. **Check one execution independently.** Define the needed SL steps
   and construct evidence for the one-node trace. The expected claim
   must fix the program, input, events and outcome independently of the
   proof. Change the stored value without changing the draw. Require
   rejection. Start with direct SL replay. If replay is blocked, name
   the exact missing rule, encoding or export operation and implement it.
4. **Exercise the loop.** Run the three-node case and failures in
   [the test contract](random-list.md#required-tests). Check the second
   draw failure and a write that succeeds on one byte then fails.
   Follow G5 to build the same typed program through LLVM. Preserve a
   trace that can be inspected and replayed outside the interpreter.
5. **Generalize.** Prove the construction invariant for arbitrary valid n
   and compose it with sum, cleanup and stdout in R. G1 is the next open
   logic proof. Use G2 for the missing cases of correspondence. List
   any unproved bridge used in a proposed argument as a blocker. Keep
   the direct replay tests running as G3 adds interactive construction.

If working only on the logic, proceed from G0 to G1 and G2. If working
on the program, avoid spending the session on unrelated logic cases,
parser design or general tactic search. End with a command that runs
the smallest example actually implemented and a precise proof status.

## What the names mean

- Lean 4 checks the two deeply embedded logics and the bridges between them.
- SL is the existing linear specification logic. Its 37-rule quantified
  judgment is the independent reference. Keep it available to test the
  embedding and reuse its metatheorems.
- R is the intuitionistic reasoning logic. Use the higher-order judgment
  in `logic/Logic/Reasoning/Higher/`. It has generic names, positive mutual
  induction and coinduction, soundness, consistency, elimination of explicit
  cuts and certificate replay. See [R19](higher-reasoning.md).
- A formula of sort `o` describes linear resources. A proposition of sort
  `prop` can say that an SL sequent is derivable. In `{ G ; D |- A }`, G
  contains linear occurrences and D contains reusable assumptions.
- The ITP constructs evidence. Its state, tactics and display have no
  authority to accept a proof. The checker always takes an independent
  expected claim.

## G0. Use the right checkout

The base commit when this plan was written was `ce20995`.
There is additional local work. Use the working directory containing
this document. A fresh checkout of the base alone lacks the new files.
Check `git status --short --branch`. Preserve local changes, including
untracked source files. Keep private `opencode.json` out of any transfer.

Read AGENTS.md and the current section of HANDOFF.md. Use the root
Makefile and the pinned Lake version. Ignore obsolete completion
positions in old agent notes. Use ASCII in all project files. Keep the
project in Lean. Do not add Python runtime or proof dependencies.

```sh
lake build Logic.Reasoning.Adequacy.Quantified.Action \
  Logic.Reasoning.Specification.Indexed.Traversal \
  Logic.Reasoning.Adequacy.Quantified.File \
  Prover.Core Prover.LinearSyntax Prover.Exchange
make check
make test-random-sum
./build/random-sum-test 3
```

The last command should print exactly `14` and LF. For real draws use
`./build/random-sum 3`. See the [build instructions](random-list.md#build-and-run).

A successful root build alone misses some new modules. The current
working tree has the following starting points.

| File or directory | What to reuse | Missing |
| --- | --- | --- |
| [Indexed](../logic/Logic/Reasoning/Specification/Indexed/) | Horn definitions for lookup, signature fragments, terms, substitutions, raw formula traversal | Recover SL formula actions and the remaining rule indices |
| [Adequacy](../logic/Logic/Reasoning/Adequacy/Quantified/) | `Lookup`, `Terms`, `Action` and the earlier `Basics` bridge | Add `Traversal.lean` here. Keep the direction of imports from Adequacy to reference and encoding |
| [File.lean](../logic/Logic/Reasoning/Adequacy/Quantified/File.lean) | Versioned quantified claims, type schemes, exact evidence replay, soundness and coverage for typed expected claims | Extend regression and axiom audits, check combined input handling |
| [Prover](../prover/Prover/) | `Input`, `LinearSyntax`, `Core`, `Exchange` | No command loop, runnable ITP, tactic dispatcher or proof export yet |
| Language, Libraries, Verifier | Architectural plans | Implement typed source, operational definitions, evidence and proofs |
| [LLVM example](../examples/random-sum/random-sum.ll) and [runtime](../runtime/gnosis.h) | Handwritten IR, native and scripted services, output and failure tests | Generate IR from the same AST used for verification. Prove lowering and service conformance |

Add the new logic modules to the default import graph, targeted regression
cases to `logic/Tests/Regression.lean`, and explicit axiom bounds and
dependency audits to `logic/Tests/Axioms.lean`. The earlier audit count
does not cover the new theorems automatically. Do this as each group is
integrated. Do not spend a session reorganizing the repository.

## G1. Finish the formula action proof

Reference files live under
[Binding](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/).
Open `Syntax.lean`, `Arguments.lean`, `Replacement.lean` and the specific
certificate codec for the constructor in question.

The first new file is
`logic/Logic/Reasoning/Adequacy/Quantified/Traversal.lean`. Import
`Logic.Reasoning.Specification.Indexed.Traversal` and
`Logic.Reasoning.Adequacy.Quantified.Action`. The raw relation already
has `Traversal.eval_iff` and `Traversal.functional`. Do not reimplement it.

1. **First lemma.** Show that `Indexed.Action.many` maps a dependent finite vector
   of atom arguments to the quotation of its pointwise substitution.
   Induct on its length. Use `Indexed.Action.Eval.none` for the empty
   vector and `Indexed.Action.Eval.more` for the step. Apply the
   adequacy lemma `Action.runTerm` to the head. The variable table
   lemma `Action.transform` handles predicate argument substitutions.
2. **Legacy leaves.** For any realized environment e for sigma, show
   `Eval (legacy e (data a)) (data (substituteFormula sigma a))`.
   Use the positive formula recursion principle. Under a term binder use
   `Action.lift`. For mu retain the equation block, types and selected
   slot literally. Transform its arguments only.
3. **Formula and context substitution.** Show the following schematic
   target, with all signature, history and scope parameters explicit.

   ```text
   Action.Realizes e sigma ->
   Eval (act (terms e) (data a)) (data (a.substitute sigma))
   ```

   Apply the result pointwise to contexts. Use functionality to
   characterize every possible output, then `eval_iff` to prove actual
   R derivability exactly for that output. Do not infer existence from
   functionality alone.
4. **Predicate renaming.** Relate `slots` to a map on typed predicate
   positions. Preserve the term arguments. Under a predicate binder
   keep the new head and shift older positions. Under a term binder
   keep the predicate positions unchanged.
5. **Replacement.** Prove the `formal` query enumerates the formal
   positions in order. Relate `select` to a typed replacement family.
   Use `Action.appendEnv` for opening and `Action.manyBinders` for
   protecting formal arguments before moving captures. Prove agreement
   with `Formula.replace`, then specialize to `instantiatePredicate`.
6. **Tests.** Use an older variable under two binders of equal type,
   an arity-two predicate with a captured term, a nested predicate
   binder and a legacy fixed leaf. Reject swapped arguments, capture
   at the wrong position, an escaping index and a stale output.
   Run `lake build Logic.Reasoning.Adequacy.Quantified.Traversal`.

## G2. Close the full SL embedding

Use the [quantified inventory](roadmap-quantified.md#q08-check-the-rule-inventory).
Each row needs a positive case, a near miss, reconstruction of every
accepted raw witness and construction of R proofs for every included SL
witness. Both proof modes and arbitrary open histories matter.

| Order | Work | Decisive test |
| --- | --- | --- |
| 1 | Complete Q03 history formation. Derive the two scopes from the ordered declarations, check fresh-sort permission and keep one common history in splits. Justify beta/eta evidence separately | Same final scopes with different declaration order must remain distinguishable |
| 2 | Recognize well-formed formula codes, including predicate argument tables and all opaque legacy leaves. Use the validated arity and constant schemes | Reject malformed argument vectors, illegal nominal binders and out-of-scope slots |
| 3 | Extend P1-P4 with P5 cut. Independently type the hidden intermediate formula and recover both child contexts | Full proof with a cut type absent from the root succeeds. The identical free-mode node fails |
| 4 | U and V. Implement ordinary and predicate eigenvariables and witnesses using G1 on every affected assumption and conclusion | Check impredicative self-instantiation and reject a witness that mentions a premise-only variable |
| 5 | N. Extend the history once per shared block. Preserve the unselected suffix | Two bodies share one name. Reject two different fresh names or an unapproved sort |
| 6 | F1-F3. Check history facts, fact prefixes, conflict, conversions and every entry in a rewrite equality table | Reject a dropped linear occurrence, missing equality or nonreusable promoted assumption |
| 7 | Q09. Put the proof existential inside R. Establish both directions for the exact 37-rule judgment, then transport cut existence via the existing cut theorem | One R query for each quoted sequent. No externally prevalidated proof tree as input |
| 8 | Q09-Q10. Prove an internal binder theorem for arbitrary weakened contexts. Cover signed positivity, single and simultaneous induction, nesting and accepted and rejected elaborations | Export a replayable instance and keep semantic agreement distinct from derived proof rules |

The main target is `HoldsR(quote(S,N,m,h,g,c)) iff Derives m h g c`.
The R clauses can use checked declarations from the supplied signature.
The finite list of declarations in `Theory.Holds` lives in Lean. State
that parameter explicitly. Never use it to supply a verdict, a typed
proof, or unproved inference rules. `noUniformTable` rules out a single
finite summary of an arbitrary arity function for all type queries.
Document restrictions on supported signatures. A table selected only
from the root can miss symbols introduced by cut.

**Current boundary.** The full 21-rule propositional bridge is checked.
Twenty cut-free propositional tags on quantified syntax have internal
reconstruction. Direct replay handles all 37 rules. The typed residual
equivalence for all 37 does not discharge Q09.

## G3. Make a proof usable outside Lean

Use [the Prover plan](../prover/README.md). The direct checkers can
exercise a supported fragment while G2 progresses. Avoid accepting
arbitrary R claims as linear proofs. The following are distinct tasks.

1. Keep the existing JSON paths and the R path. Test the new quantified
   file interface in a fresh process.

   ```sh
   out=$(mktemp -d)
   lake build logic-check
   lake env lean --run logic/Tests/QuantifiedFiles.lean "$out"
   .lake/build/bin/logic-check --quantified "$out/self-claim.txt" "$out/self.txt"
   ```

   Expect status 0. Using the same command with the other pairs from
   that directory, require status 1 for `freecut-claim.txt` with
   `freecut.txt` and status 2 for `invalid.txt` with `unit.txt`.
   Check a changed signature, declaration order, nominal sort and mode.
2. Implement `prover/ProveMain.lean` and a Lake executable after its
   entry point exists. Reuse the immutable work stack in `Core.lean`.
   Display level, mode, goal, ordered scope, numbered assumptions and
   remaining holes. Make failed commands leave the state intact.
3. Start with identity, unit, implication introduction, tensor split,
   explicit exchange and conjunction. Reuse `Exchange.lean`. Split by
   position. Accept two equal occurrences and reject a duplicated
   position. Require explicit contraction evidence for shared boxes.
4. Add term and predicate instantiation, shared names and rewriting.
   Use the existing typed actions. For R add introductions, cases,
   induction and coinduction with every component obligation present.
5. Save and reopen incomplete sessions, undo and export ordinary complete
   evidence. Refuse holes. Load the claim independently. Test a changed
   claim, wrong level, circular dependency and missing induction branch.
   Replay in a process with no saved session. Export actual shared
   tensor evidence for M03. An existence theorem is insufficient.

## G4. Build the first program and its proof

**Resume at step 3.** Read the [API proof map](api-adequacy.md).
The initial typed AST, the SL API bundle and interpreter trace agreement
are checked. Implement labeled control over the typed AST. Start with
one call and its continuation. Reuse the existing SL step and trace
slots. Reject an event that is permitted by the API but inconsistent
with the current instruction. Keep program control out of Libraries.

Use the [startup and execution contract](random-list.md) as the
acceptance test. The following work can be exercised incrementally.
Only rely on a checked bridge for the particular rules in each claim.
Do not wait for a complete source language to test a typed example.

Keep the typed input under `language/`, API models under `libraries/`,
and the relation between fixed input, program and evidence under
`verifier/`. Keep example-specific code out of the logical kernel.
Add focused Lake targets for new Lean modules and a root test that
exercises the example. A typed example is a first step. The four-file
workflow is ready only when a user can change the implementation and
check fresh evidence against unchanged audited inputs.

| Order | Owner and implementation | Exit condition |
| --- | --- | --- |
| 1 | Language defines a typed AST for inputs, calls, branching, recursion or loops, arithmetic, heap operations and outcomes. Use explicit initialization code | The entry point takes n. No host list, preopened handle, or populated heap may be passed in |
| 2 | Libraries defines RNG, memory and stdout operations in SL. Distinguish raw, partially written and ready cells. Specify all errors | A successful allocation gives one fresh identity. An open failure produces no handle. A short write accepts exactly its prefix |
| 3 | Language defines labeled evaluation in SL. Relate represented configurations, linear contexts and the whole heap. Prove rule adequacy | Replay a zero-length run and a three-element run with explicit initialization before worker entry |
| 4 | Build a deterministic test interpreter with a scripted environment using the same AST. Link each observed step to the SL model | The trace in random-list.md is reproducible. Inject each declared failure |
| 5 | Verifier proves construction, read-only traversal, cleanup, decimal formatting, output, sequencing and framing | Cover every permitted draw, write partition and error, with explicit progress assumptions |
| 6 | Prover and Verifier connect the four files below to an independent claim and certificate | Fresh replay rejects a modified program, missing release and weakened binding |

Use separate outcome predicates for safety, successful return, failure,
termination and resource accounting. Keep the operational theory in SL
and general arguments about executions in R. A reference interpreter
must not become an independent authoritative semantics.

### Four files for the first end-to-end test

Use a common stem such as `randomSum`. The grammar is still proposed.
Start with typed declarations and print the exact generated obligations.

- `randomSum.spec` defines the mathematical sum, the heap representation,
  the RNG, allocation and stdout protocols or imports, and success and
  error requirements. State the empty initial heap, no open RNG and
  exactly one decimal line on success.
- `randomSum.bind` maps the function signature, argument and result
  representations, all errors and the entry procedure to those
  obligations. It cannot assume that initialization already ran.
- `randomSum.impl` contains open, the allocation and initialization
  loop, close, sum, cleanup, formatting and a write loop that advances
  by the accepted count. Produce one typed AST
  for verification and execution.
- `randomSum.proof` proves the exact obligations for that AST. A proof
  cannot select an easier claim. Check a changed return, reordered
  initialization, skipped cell, leaked handle and stale proof.

The first useful demonstration is an executable trace with independently
checked evidence for that trace. Report separately when the universal
program theorem has been proved.

## G5. Generate the executable from the checked input

1. Preserve the [handwritten target](../examples/random-sum/random-sum.ll)
   as a comparison. Feed the G4 typed AST to Compiler. Do not copy the
   target file into the output of a pretend compiler. Change a source
   operation in a test and check that its lowering changes too.
2. Define the LLVM subset needed for branches, loop variables, loads,
   stores, integer conversions, arithmetic and runtime calls. Check
   the target layout, alignment, lifetimes and allocation failure edges.
   Prove that each partial sum fits in signed i64 and the formatted
   line fits in 21 bytes. Prove the exact success and failure traces.
3. Lower to a fresh `.ll` artifact. Use the same Clang object build
   and C link steps as `make random-sum`. Link the generated object
   separately against each implementation of the [runtime ABI](../runtime/gnosis.h).
   Keep the handwritten binary out of the generated program's test path.
4. Run the [integration suite](../tests/integration/random-sum.sh)
   against both versions. Reject an omitted LF, a repeated prefix after
   a short write, a success status on output failure or an extra write.
   Test missing stdout and invalid arguments before reporting completion.
5. Check that the specification and evidence identify the actual program
   sent to Compiler. Prove the lowering relation and linked observable
   trace inclusion, including partial output. Record every remaining
   assumption about entry, runtime, libraries, Clang, LLVM and the OS.
   Report native execution, source proof, compiler preservation and
   runtime refinement separately. See [C01-C07](roadmap.md#9-connect-compiler-and-runtime).

## Work discipline and final report

- For a six-hour session, check progress after the first 20 minutes and
  every hour thereafter. Reserve the last 30 minutes for verification
  and a handoff. These are review points, not estimates of proof time.
- If a proof stalls, record its exact Lean goal. Test the smallest failing
  input. Correct the action or representation if the statement is false.
  Do not weaken a theorem or introduce an assumption to mark it closed.
- Run `lake build MODULE` after a small change. Run `make check` at a
  checkpoint. For build changes run a clean `lake build` as well. Use
  `#print axioms` and enforce per-theorem bounds. Keep the reference SL
  calculus independent of the new correspondence proofs.
- Report the exact theorem names, remaining open rows, commands, failures,
  exit codes, dependency sets and next proof. Distinguish a running demo,
  a checked single trace, a theorem about every run, and complete
  correspondence. Each requires its own evidence.
