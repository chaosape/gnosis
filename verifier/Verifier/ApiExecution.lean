import Verifier.ApiSchedules
import Verifier.ServiceInclusion

/-! Replay the original R proof with additional evidence for each
established execution atom. Only the initial immutable argument probes
are outside the API. No other calls are filtered out. -/

namespace Gnosis.Verifier.ApiTheory
open Gnosis.Language (StreamCall)
open Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream

variable {api : Spec} {binding : String}

variable {impl spec mapping proof : String}

def Agreement (link : External api binding) (p : Language.Program) (ir : String)
    (f : EntryCase.Family) :=
  f.Holds p /\ File.Execution p ir f /\ link.Allows api.model.start f.calls

private def used (t : EntryCase.Theory) (e : Prod String Form) : Bool :=
  match e.2 with
  | .atom i => match t.atoms[i]? with
    | some (_,f) => !f.calls.isEmpty
    | none => false
  | _ => false

structure ProgramLink (v : Executions.Verified impl spec mapping proof)
    (link : External api binding) (ir : String) where
  emitted : v.emit = .ok ir
  premises : Ground.Supported (v.contract.theory.meaning (Agreement link v.source ir)) v.evidence.ctx
  active : v.evidence.ctx.any (used v.contract.theory) = true

variable {v : Executions.Verified impl spec mapping proof} {link : External api binding} {ir : String}

theorem ProgramLink.claims (ok : ProgramLink v link ir) :
    Ground.Supported (v.contract.theory.meaning (Agreement link v.source ir))
      v.contract.theory.claims := by
  let proof : Ground.Certified v.contract.theory (Agreement link v.source ir) v.outline :=
    .mk v.evidence.lib v.evidence.ctx ok.premises v.evidence.proofs
  exact proof.sound

/-- Some actual invocation is checked, even if a claim also has
alternatives that never call the device. -/
theorem ProgramLink.usedFamily (ok : ProgramLink v link ir) :
    exists e, List.Mem e v.contract.theory.atoms /\ e.2.calls.isEmpty = false /\
      Agreement link v.source ir e.2 := by
  let .intro e (.intro hit act) := List.any_eq_true.mp ok.active
  have h := ok.premises e hit
  unfold used at act
  split at act
  . rename_i i eq
    rw [eq] at h
    change Ground.Theory.meaning _ _ i at h
    unfold Ground.Theory.meaning at h
    split at act
    . rename_i k a ix
      rw [ix] at h
      exact .intro (k,a) (.intro (List.mem_of_getElem? ix) (.intro (by simpa using act) h))
    . contradiction
  . contradiction

/-- One nonempty device trace, with identical argument probes and
service events in the source derivation and the interpreted file. -/
theorem ProgramLink.invoked (ok : ProgramLink v link ir) :
    exists row : EntryCase, exists reads es last,
      Statement.Argv.Checks row.argv reads /\
      es.isEmpty = false /\ es.map link.call = row.calls.map some /\
      Trace api.model api.model.start es last /\
      EntryCase.Exact v.source row (reads ++ row.calls) /\
      File.Included ir v.source.entry row.argv.words.length
        (Compiler.Machine.events (reads ++ row.calls)) (.w32 row.status.toBitVec) := by
  let .intro e (.intro _ (.intro active (.intro holds (.intro _ allowed)))) := ok.usedFamily
  have nonempty := e.2.nonempty
  cases eq : e.2.inputs with
  | nil => simp [eq] at nonempty
  | cons x xs =>
    have hit : List.Mem x e.2.inputs := by rw [eq]; exact .head _
    let .intro pre (.intro valid run) := (holds x hit x.sample x.matches_sample).1
    let .intro es (.intro last (.intro calls trace)) := allowed
    have live : es.isEmpty = false := by
      simpa [active] using congrArg List.isEmpty calls
    let .intro _ (.intro _ entry) := v.entry
    let .intro bound enough := run.2
    exact .intro (e.2.atInput x.sample) (.intro pre (.intro es (.intro last (.intro valid
      (.intro live (.intro calls (.intro trace (.intro run
        (File.transfer ok.emitted entry _ _ _ (.intro bound (fun _ h => (enough _ h).2.1)))))))))))

def connect (v : Executions.Verified impl spec mapping proof) (link : External api binding)
    (ir : String) (out : v.emit = .ok ir) : Except String (PLift (ProgramLink v link ir)) := do
  have transfer : File.Transfers v.source ir := by
    let .intro _ (.intro _ entry) := v.entry
    exact File.transfer out entry
  let .up more <- extendFacts (P := EntryCase.Family.Holds v.source)
    (Q := fun f => File.Execution v.source ir f /\ link.Allows api.model.start f.calls)
    v.contract.theory (fun f h => do
      let n := api.model.edges.length
      if f.calls.length * (n+1) * (n+link.table.length+1) > Limits.payload then
        throw "API path budget exceeded"
      if yes : link.accepts api.model.start f.calls then
        return .up (.intro (transfer.family h) ((link.accepts_iff ..).mp yes))
      throw "no matching API path for the full service schedule")
    v.evidence.ctx v.evidence.known
  if active : v.evidence.ctx.any (used v.contract.theory) then
    return .up (.mk out more active)
  throw "no established execution invokes the API"

end Gnosis.Verifier.ApiTheory
