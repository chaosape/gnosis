import Verifier.Execution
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

theorem VerifiedExecution.slTrace_iff {claim evidence} (checked : VerifiedExecution claim evidence) (t : ApiState) :
    TraceQuery .initial evidence.trace t <->
      t = checked.execution.history.final := by
  constructor
  . exact fun h => traceUnique initial h checked.slTrace
  . intro eq
    rw [eq]
    exact checked.slTrace

theorem VerifiedExecution.framedTrace {claim evidence} (checked : VerifiedExecution claim evidence)
    (f : ApiResources.Store) (fits : ApiResources.Fits .initial f) :
    Gnosis.Libraries.Api.Path (ApiResources.Permitted f) .initial evidence.trace
      checked.execution.history.final :=
  (ApiResources.frameTrace _ _ _ f initial fits).mpr checked.slTrace

end Gnosis.Verifier
