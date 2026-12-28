import Lean.Elab.Command
import Verifier.Workflow
import Verifier.ApiTrace

#print axioms Gnosis.Verifier.checkEvidence_sound
#print axioms Gnosis.Verifier.VerifiedExecution.slTrace
#print axioms Gnosis.Verifier.CheckedExecution.slTrace_iff
#print axioms Gnosis.Verifier.CheckedExecution.framedTrace
#print axioms Gnosis.Verifier.WorkflowResult.program_typechecked
#print axioms Gnosis.Verifier.CheckedExecution.hasApiTrace
#print axioms Gnosis.Verifier.CheckedExecution.contractDeterminesClaim

open Lean in
#eval show Lean.CoreM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let dependencies <- Lean.collectAxioms ``Gnosis.Verifier.checkEvidence_sound
  for dependency in dependencies.toList do
    unless allowed.contains dependency do
      throwError "unexpected axiom {dependency} in checkEvidence_sound"
  logInfo "Checked execution evidence soundness axiom bound."

  for name in [``Gnosis.Verifier.WorkflowResult.program_typechecked,
      ``Gnosis.Verifier.VerifiedExecution.slTrace,
      ``Gnosis.Verifier.CheckedExecution.slTrace_iff,
      ``Gnosis.Verifier.CheckedExecution.framedTrace,
      ``Gnosis.Verifier.CheckedExecution.hasApiTrace,
      ``Gnosis.Verifier.CheckedExecution.contractDeterminesClaim] do
    let dependencies <- Lean.collectAxioms name
    for dependency in dependencies.toList do
      unless allowed.contains dependency do
        throwError "unexpected axiom {dependency} in {name}"
  logInfo "Checked workflow result axiom bounds."
