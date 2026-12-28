# Local agent working method

Read `AGENTS.md`, the current section of `HANDOFF.md` and the active
[roadmap](docs/roadmap.md#working-order) before acting. Follow the next
open ID. T03.3 and T03.4 are checked. The next open laws are
[T03a and T03b](docs/roadmap-tensor.md#t03a-select-one-occurrence).
Their internal relations still need a justified definition and
inversion principle. Load only the current task and its
reference files. Follow the [build and audit loop](docs/roadmap.md#build-and-audit-loop)
and record the last checked ID and the next concrete proof obligation.
The existing Lean reference must stay independent of R.

The quantified certificate checker and total cut elimination with fair
search are checked. The proof plan for sweeps alone is preserved in
[the proof record](docs/logic-milestones.md#remaining-goal-for-the-original-sweep-strategy)
and [candidate notes](docs/reducibility-candidates.md). This investigation
and legacy conservativity are independent of the next milestone.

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
