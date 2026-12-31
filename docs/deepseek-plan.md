# Gnosis implementation handoff for DeepSeek

## Assignment

Work in this repository. Start with G0, then follow the session order below.
Keep producing checked results. A plan, generated syntax or passing example
does not close a theorem. At each checkpoint record the exact command,
result, proof boundary and first unfinished item in HANDOFF.md.

The reference program is [cat](stream-copy.md) in the sibling
`gnosis-linux-utilities` repository. Two different write algorithms
now satisfy its unchanged contract. The [imported writer](stream-copy.md#imported-writer)
and caller are also checked together. Follow the
[language-first order](roadmap.md#language-first) before G5.
The embedding covers all 37 SL rules. Use the existing
proof and source guarantee as regression tests.

### Session order

Read G0 and [G4](#g4-build-the-first-program-and-its-proof), then continue V02c.
G1 and G2 document the foundation. G3 tracks independently checkable
proof files and the prover. G5 connects the verified source to native
execution. The [roadmap](roadmap.md) specifies the dependency order.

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

Use the working tree containing this document. Check both repositories
with `git status --short --branch` and preserve untracked source.
Keep private `opencode.json` out of transfers. Use the pinned toolchain.

```sh
make check
make -C ../gnosis-linux-utilities check
```

Read [the system theorem](../verifier/Verifier/StreamGuarantee.lean)
and [the proof boundary](stream-copy.md#proof-boundary) first.
The toolkit builds independently of the downstream repository.
Add audits for new theorem dependencies with each increment.

## G1. Finish the formula action proof

Checked. Retain the tests and proof boundaries below.

Reference files live under
[Binding](../logic/Logic/HigherOrder/Nominal/PredicateWorld/Binding/).
Open `Syntax.lean`, `Arguments.lean`, `Replacement.lean` and the specific
certificate codec for the constructor in question.

The main proof file is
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

The core correspondence is checked. Use these criteria for regression.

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

**Current boundary.** [Sequents.correspondence](indexed-replay.md#full-correspondence)
checks both directions for all 37 rules. `Binders` proves three
schematic claims inside higher-order R. `Transfer` and `Derived` give
external corollaries. Keep the Lean positivity check explicit and
test exported proof artifacts separately. The general bridge does
not automatically connect a source-level contract to a program.

## G3. Make a proof usable outside Lean

Use [the Prover plan](../prover/README.md). The direct checkers can
exercise a supported fragment while source elaboration progresses. Avoid accepting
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

The checked [stream workflow](stream-copy.md) elaborates four roles
and imports, validates the buffered copy proof and compiles the
verified program. Read `Copied` to see what the source theorem covers.

1. **Preserve primitive agreement.** `Local.read_iff` and `write_iff`
   cover shadowing and missing bindings. `Word.exact` covers every width.
   `Primitive.receive_iff` checks operation, arguments, result type and
   residual history. The byte memory proof constrains the actual contents.
   Use [direct derivations](../verifier/Verifier/ExpressionRules.lean).
   Keep the dependency check for `Session.entryPath` independent of
   interpreter evaluation. Preserve the recursive `StreamOnly` restriction.
2. **Recursive evaluation checked for stream programs.** Preserve
   `Embedded.eval_iff`, `args_iff` and the [depth theorem](../verifier/Verifier/ExpressionDepth.lean).
   SL consumes the exact replies and joins statement endpoints.
   `Runs.bounded` and `Runs.exact` give both directions for the ML
   [fragment](../verifier/Verifier/StatementAgreement.lean).
   `Emitted.entryAgreement` applies to the actual bound program.
   Retain rejection tests for forged rows, swapped calls and disconnected
   states. The primitive evidence and table validity are checked in Lean.
   **V02a.** [Statement execution](statement-execution.md) now removes
   the old return and loop restrictions from the SL statement theory.
   Preserve `Statement.exact`, `Statement.eventual`, `Statement.coveredEntry`
   and the negative cases in [Statements](../verifier/Tests/Statements.lean).
   The full expression evaluator is imported into the statement family.
   Lexical reads and writes use internal structural inequality.
   **V02b.** SL derives all unary and binary results. Preserve the exact
   comparison for arbitrary operator rows.
   **V02c.** [Service composition](statement-execution.md#service-steps)
   covers buffer lifetimes, reads, byte access and partial writes.
   Keep the [copy](stream-copy.md) and [reader](byte-scans.md)
   guarantees. [Argument reads and selector replay](statement-execution.md#argument-access)
   are checked. Next connect the generated statements to [option
   lookup](../verifier/Verifier/OptionLookup.lean) and prove the
   loop invariant. Follow the [roadmap](roadmap.md#language-first).
3. **Joint instances, uniform resources and control checked.**
   - [SessionLogic](../verifier/Verifier/SessionLogic.lean) defines
     Drain, Reads, Input, Inputs and Session in one R block. Its closed
     induction theorem works for every unary R formula. The
     [ground correspondence](../verifier/Verifier/SessionDerivation.lean)
     covers every slot and tree. Preserve rejection of wrong slots,
     missing reports, zero as progress and joins after a stop.
   - [SessionElimination](../verifier/Verifier/SessionElimination.lean)
     supplies the induction rules for the path proofs. Keep the
     dependency audit on local facts and the R proof. The checker still
     interprets the five client obligations in Lean after checking the
     submitted first-order R proofs.
   - [Joint.copyGoal](../verifier/Verifier/JointCopy.lean) checks one
     session, request and both paths in R. The typed function lookup
     and finite local tables are supplied in Lean. Preserve the two-way
     theorems `VerifiedContract.joint_iff` and `Emitted.combinedAgreement`,
     including the original count before i32 conversion. Keep the
     [dependency audit](../verifier/Tests/Axioms.lean) on the tables.
   - [UniformAgreement](../verifier/Verifier/UniformAgreement.lean) and
     [UniformCopy](../verifier/Verifier/UniformCopy.lean) remove path
     tables from the new statement. Preserve row and whole-path
     equivalence, arbitrary term reflection, protocol conservativity
     and the comparisons with the original combined judgment.
   - [ResourcePlan.entryProof](../verifier/Verifier/ResourceInduction.lean)
     uses R induction to compose the five local plans. The same proof
     works for [memory and write windows](../verifier/Verifier/ResourceModel.lean)
     and [descriptors](../verifier/Verifier/DescriptorModel.lean). Each
     model discharges the plans on arbitrary edges without using
     session admission. Preserve the shared proof and dependency audit.
   - [WriteInduction](../verifier/Verifier/WriteInduction.lean)
     checks write-loop iteration. Its [model](../verifier/Verifier/WriteModel.lean)
     verifies individual passes for arbitrary frames. The checker
     stores the actual control match and derives the path from it.
   - [ReadComposition](../verifier/Verifier/ReadComposition.lean)
     proves the read-body composition. `composeProof` handles the
     nested write loop. `skipProof` covers EOF and read errors.
     `WriteInduction.grouping` and `separated` keep the staged
     control and label assignment aligned with the actual read body.
   - [ControlPlan](../verifier/Verifier/ControlPlan.lean) and
     [ControlInduction](../verifier/Verifier/ControlInduction.lean)
     now handle the whole body in R. Read `Control.plans` for the
     concrete routes and `Control.laws` for the checked local cases.
     `Protocol.Admitted.bodyByCases` retains the earlier proof for
     comparison. Keep it out of the universal derivation.
   - [SessionEntry.proof](../verifier/Verifier/SessionEntry.lean)
     binds the session once. [SessionEntry.buffered](../verifier/Verifier/BufferedEntry.lean)
     projects control, resource and descriptor paths and accounting
     in one model. Keep the dependency audit, interpreter comparison,
     `Copied.allReturns` and the success and failure witnesses.
4. **Generate obligations.** [Obligations](../verifier/Verifier/Obligations.lean)
   generates branch, join and loop goals from typed scripts. A loop
   invariant relates the entry to the proposed exit at a natural rank.
   `conditions.exact` covers supported stream entries and
   `conditions.copy_iff` covers the whole copy guarantee. These are
   Lean interfaces. [LoopPeeling](../verifier/Verifier/LoopPeeling.lean)
   is the first executable proof rule using the generated goals.
   - [LoopAnnotations](../verifier/Verifier/LoopAnnotations.lean)
     assigns each loop an address. `check` validates table coverage
     and uniqueness. `annotated.copy_iff` permits a finite table of
     arbitrary Lean predicates.
   - [Write certificates](stream-copy.md#write-loop-certificates)
     check an i64 invariant, call arguments and both write outcomes.
     Preserve `Proof.laws`, `Guards.certify`, `conditions.combine` and
     the rejected pairs where the implementation and proof contain
     the same mistake. The read, file and cleanup proofs are still
     fixed. Extend the syntax for other sites as needed.
5. **Environment checked for sequential streams.**
   [Environment.exact](../verifier/Verifier/EnvironmentCoverage.lean)
   covers both directions at terminal states. Preserve
   [Boundary](../verifier/Verifier/EnvironmentGuarantee.lean),
   `Run.memory`, `Run.balance`, `ReplyPrefix.truncate` and
   `Run.finishes`. Finite input and responsive calls are required for
   termination. Keep acceptance distinct from external delivery.
6. **One imported writer checked.** Start with
   [Units.dispatch](../verifier/Verifier/StreamUnits.lean) and the
   [writer example](stream-copy.md#imported-writer). Preserve the
   following results when changing the representation.
   - `Provider.correct` interprets the actual parsed contract. The
     domain is the R drain judgment and a readable slice at handle 1.
     Keep the byte suffix, unused calls and both SL derivations.
   - `Entry.copy` and `Entry.boundary` use the abstract writer service.
     `checkCaller` has no writer source or evidence. Preserve the
     dependency checks in `verifier/Tests/Axioms.lean`.
   - `Linked.replacement` and `Linked.replay` allow in-memory reuse.
     Recheck both implementations and reject stale evidence with
     `verifier/Tests/Imports.lean`. Keep the existing inline path.
   - `sh tests/integration/imported-writer.sh` builds the client before
     the provider source is available. It reuses one object, reruns both
     proofs and detects stale LLVM or changed reviewed inputs. Run it
     after `make linux-tools`. Persistent proof reuse remains open.

### Four files for the first end-to-end test

Human reviewers own `cat.spec`, `cat.bind` and their resolved imports.
Change `cat.impl` and `cat.proof` together. Use `make prove-cat` in the
client to check a proof and `make check` to run the binary and fault
tests too. Keep schedule replay separate from universal proofs.

## G5. Generate the executable from the checked input

1. Retain `Emitted.sourceGuarantee`. A successful build identifies the
   verified AST, its bound entry, the source contract and the emitted IR.
2. Start with [Dispatch.execution](../compiler/Compiler/Dispatch.lean).
   It preserves every interpreter outcome and runtime state at the first
   pass from embedded calls to symbol lookup. The actual emitter gives
   the same definition texts for either table. Continue in this order.
   - **Checked for finite sessions.** [MachineGuarantee](../verifier/Verifier/MachineGuarantee.lean)
     gives exact word requests and status. At any smaller budget, only
     truncation is possible. Byte effects still use the session model.
     No progress guarantee for an unresponsive environment follows.
   - **Checked for structured execution.** [MachineAgreement](../verifier/Verifier/MachineAgreement.lean)
     handles argument order, scalar operations, numeric locals, branches,
     loops and fresh frames. Keep the nested calls in [Imports](../verifier/Tests/Imports.lean)
     and the printer and evaluator dependency audit.
   - **Checked for [blocks and finite frames](stream-copy.md#numbered-blocks-and-finite-frames).**
     `Blocks.wellFormed` covers labels and temporary references.
     `Blocks.execution` preserves the interaction tree up to fuel.
     `Blocks.Frames.execution` checks finite private cells with the
     same fuel. Keep [block tests](../compiler/Tests/Blocks.lean)
     and both imported writers exercising the new evaluator.
   - **After the language milestones.** Follow [C02](roadmap.md#9-connect-compiler-and-runtime)
     from the block model to the actual LLVM emitter. First handle
     literal operands, fresh SSA results and straight-line scalar
     instructions. Preserve the current text comparison. It does not
     prove LLVM instruction semantics or absence of undefined behavior.
3. Prove simulation of the actual expression, control and call lowering.
   Preserve signed widths, wrapping arithmetic, errors and cleanup.
4. Prove refinement of each runtime service or list its conformance as
   a trust assumption. Keep OS, linker, LLVM and hardware explicit.
5. Compose the proofs for the linked program. Compare all observable
   behaviors with the audited contract. Keep safety distinct from
   termination and delivery. Follow the separate compilation and
   [build plan](roadmap.md#makefile-builds) for multiple modules.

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
