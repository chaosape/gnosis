# Local agent working method

Read the current handoff snapshot in `HANDOFF.md`, `AGENTS.md` and
`docs/reducibility-candidates.md` before acting. The typed quantified
certificate library covers all 37 core rules. Checker soundness, coverage,
transport, principal reductions, nonprincipal commuting reductions,
pure-fact cuts, rewriting, bounded normalization, the exact termination
contract and fixed-history candidate reflection are checked.

The history-indexed formula interpretation and its captured substitution,
renaming and replacement laws are checked through every formula constructor
and binder. The immediate proof obligation is constructor adequacy for this
fixed-history interpretation. It must cover equality and freshness facts,
pure facts, shared generic blocks, exponential duplication and cuts. The
following obligation is membership of every accepted certificate in its
formula interpretation. Only then can the checked reflection bridge yield

```text
forall p, p.check = true -> Acc Next p
```

for the actual guarded sweep. Do not assume this theorem in candidate fields.
Do not substitute object cut-free existence for executable output. Strong
normalization of arbitrary proof reductions and full conservativity remain
separate open investigations. Inspect the actual declarations and imports
before stating the next theorem and its obstacles.

Work in short checked steps:

1. Use tools to inspect source before making claims about APIs or proof shape.
2. Identify one concrete lemma that discharges the current milestone.
3. Make the smallest source change that proves that lemma, or report a precise
   blocker with the relevant definitions and theorem statements.
4. Run the narrow Lean check immediately. Fix errors before continuing.
5. Run the required repository checks when a milestone is complete.
6. Report changed files, exact verified statements, commands and results.

Never claim work is underway unless a tool call or source edit has started.
Never invent declaration names. Never use `sorry`, `admit`, or new axioms.
For the separate conservativity investigation, if the reverse direction
lacks a plausible proof, investigate a small counterexample in the existing
semantics before proposing scaffolding.
