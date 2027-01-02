import Verifier.Workflow.Common
import Verifier.ExecutionWorkflow
import Logic.Reasoning.Higher.Format

/-! Export a theorem statement from a specification independently of its
proof. The loop export certifies the composition rule over supplied premises. -/
namespace Gnosis.Verifier.Workflow

open Logic.Reasoning.Higher.Wire Gnosis.Prover.Reasoning in
def reason (spec : String) (proof key : Option String)
    (args : List String) : IO UInt32 := do
  match ReasoningProof.readTheory (<- Limits.read spec) with
  | .error msg => failWith s!"{spec}: {msg}"
  | .ok t =>
    withLemmas args fun lib rest => do
      if !rest.isEmpty then return <- failWith "expected --lemmas SPEC PROOF" 2
      let mut db := []
      if let some file := proof then
        match t.check (<- Limits.read file) lib with
        | .error msg => return <- failWith s!"{file}: {msg}"
        | .ok results => db := results
      if let some name := key then
        let some p := t.statements.lookup name | return <- failWith s!"unknown theorem '{name}'"
        let raw <- if proof.isNone then pure (claim [] p.body).encode else do
          let some l := db.lookup (t.ns ++ "." ++ name) | return <- failWith "missing proof"
          pure (direct (l.build slot))
        IO.println (render (emit raw []))
      else
        for (name,_) in db do IO.println s!"R checked {name}"
      return 0

-- This is only the R composition rule. Program verification supplies
-- the meanings of its premises and proves the program-specific facts.
open Logic.Reasoning.Higher.Wire Gnosis.Prover.Reasoning in
def loopEvidence (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.println (render (emit (claim LoopRule.obligation.rules LoopRule.obligation.goal).encode []))
    return 0
  | impl :: spec :: binding :: proof :: more =>
    withLemmas more fun lib rest => do
      if !rest.isEmpty then return <- failWith "expected --lemmas SPEC PROOF" 2
      match Stream.Executions.verify (<- Limits.read impl) (<- Limits.read spec)
          (<- Limits.read binding) (<- Limits.read proof) lib with
      | .error msg => failWith msg
      | .ok v =>
        let some tree := v.loops.composition | return <- failWith "no protocol induction"
        IO.println (render tree.val)
        return 0
  | _ => failWith "expected IMPL SPEC BIND PROOF" 2

end Gnosis.Verifier.Workflow
