import Verifier.Workflow
import Language.ApiReplay
import Language.ApiResources

/-! Relate the submitted evidence itself to the internal SL theory.
This module adds proofs without changing the workflow executable. -/
namespace Gnosis.Verifier

open Gnosis.Language
open Gnosis.Language.ApiCorrespondence

theorem VerifiedExecution.slTrace {claim evidence}
    (verified : VerifiedExecution claim evidence) :
    TraceQuery .initial evidence.trace verified.execution.history.final := by
  rw [<- verified.traceMatches]
  exact (trace_iff _ _ _ initial).mpr verified.apiTrace

theorem CheckedExecution.slTrace_iff (checked : CheckedExecution) (t : ApiState) :
    TraceQuery .initial checked.evidence.trace t <->
      t = checked.verified.execution.history.final := by
  constructor
  . exact fun h => traceUnique initial h checked.verified.slTrace
  . intro eq
    rw [eq]
    exact checked.verified.slTrace

theorem CheckedExecution.framedTrace (checked : CheckedExecution)
    (f : ApiResources.Store) (fits : ApiResources.Fits .initial f) :
    Gnosis.Libraries.Api.Path (ApiResources.Permitted f) .initial checked.evidence.trace
      checked.verified.execution.history.final :=
  (ApiResources.frameTrace _ _ _ f initial fits).mpr checked.verified.slTrace

end Gnosis.Verifier
