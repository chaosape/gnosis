import Verifier.ProtocolProof

/-! The reviewed scope of execution and protocol claims is shared by
source verification and independent decoded file replay. -/
namespace Gnosis.Verifier.Stream.Executions
open Gnosis.Language Gnosis.Language.Tokens Gnosis.Prover.Reasoning

structure Contract where
  ns : String
  theory : EntryCase.Theory
  helpers : List Helpers.Contract
  loops : Option ProtocolLoop.Contract

def recognizes (text : String) : Bool :=
  match splitHeader text with
  | .ok (h, "executions" :: _) => h.imports.isEmpty
  | _ => false

def ownNamespace : Parser String := do
  expect "namespace"
  return <- qualified

def parseSpec := parseAll (do
  let ns <- ownNamespace
  let t <- EntryCase.statements
  if t.claims.isEmpty then throw "expected an executions block"
  let helpers <- Helpers.parse
  let loops <- ProtocolLoop.parse helpers
  let goals := (t.claims ++ (loops.map Ground.Theory.claims).getD []).map Prod.fst
  if !decide (goals ++ helpers.map Helpers.Contract.name).Nodup then throw "duplicate entry claim"
  let specs := (loops.map Ground.Theory.atoms).getD []
  let uses := specs.flatMap fun r => r.2.uses.flatMap fun row => row.2.steps
  let checked <- helpers.mapM fun h => do
    let inputs := ((uses.filter h.used).map Helpers.Use.actuals).eraseDups
    if inputs.isEmpty then throw s!"unused helper {h.name}"
    return {h with instances := inputs}
  return Contract.mk ns t checked loops)

end Gnosis.Verifier.Stream.Executions
