import Language.MemorySource
import Verifier.EntryCase
import Verifier.Limits

/-! Closed input cases for memory functions. Every claimed result comes
with a successful evaluation, an SL allocator path and complete cleanup. -/
namespace Gnosis.Verifier.MemoryWorkflow
open Gnosis.Language.Tokens Gnosis.Language.Memory.Source Gnosis.Prover.Reasoning
open Gnosis.Libraries.Memory Stream.EntryCase

structure Case where
  input : Int64
  expected : Int64
  calls : Option (List Language.StreamCall) := none

structure Contract where
  ns : String
  name : String
  limit : Nat
  theory : Ground.Theory Case

def Result (eval : Int64 -> Option Outcome) (limit : Nat) (c : Case) :=
  exists out, eval c.input = some out /\ out.value = c.expected /\
    Allocator.TraceQuery limit [] out.events out.heap /\
    (forall g d, (Language.Memory.context []).Perm g ->
      (Language.Memory.context out.heap).Perm d ->
      Language.Memory.Path limit [] g out.events out.heap d) /\
    forall id, lookup out.heap id = none

def Holds (f : Function) (limit : Nat) := Result (f.eval limit) limit

def checkCase (f : Function) (limit : Nat) : Ground.Oracle (Holds f limit) := fun c => do
  match done : f.eval limit c.input with
  | none => throw s!"invalid memory operation, binding or result for {c.input}"
  | some out =>
    if right : out.value = c.expected then
      if clean : out.heap.all Option.isNone then
        return .up (.intro out (.intro done (.intro right (execution done clean))))
      throw "live allocation at return"
    throw s!"expected {c.expected} for {c.input}, got {out.value}"

def parseSpec := parseAll (do
  expect "namespace"
  let ns <- qualified
  expect "memory"
  let name <- identifier
  expect "limit"
  let some limit := (<- nextToken).toNat? | throw "expected allocation limit"
  let cases <- declarations "def" (do
    let k <- ReasoningProof.ident
    expectWords "= runs"
    let x <- number 64
    let cs <- if (<- peek) == "[" then some <$> requests else pure none
    expect "returns"
    let y <- number 64
    expect "clean"
    return (k,Case.mk (Int64.ofInt x) (Int64.ofInt y) cs))
  if cases.any (fun e => e.2.calls.isSome) && cases.any (fun e => e.2.calls.isNone) then
    throw "supply a service schedule for every memory case"
  let claims <- declarations "ensures" (do
    let k <- ReasoningProof.ident
    expect ":"
    return (k, <- ReasoningProof.formula (cases.map Prod.fst)))
  expect "end"
  return Contract.mk ns name limit (.mk cases claims))

def parseBinding (c : Contract) := parseAll (do
  expect "namespace"
  if (<- qualified) != c.ns then throw "wrong memory namespace"
  expect "bind"
  if (<- identifier) != c.name then throw "wrong memory contract"
  expect "="
  let name <- identifier
  expectWords ": i64 -> i64"
  return qualify c.ns name)

def parseProof (c : Contract) := parseAll (do
  expect "namespace"
  if (<- qualified) != c.ns then throw "wrong proof namespace"
  proofSection (c.theory.atoms.map Prod.fst) "memory")

structure Verified (impl spec binding proof : String) where
  source : Language.Memory.Source.Checked impl
  contract : Contract
  outline : Ground.Outline
  reviewed : parseSpec spec = .ok contract
  linked : parseBinding contract binding = .ok source.fn.name
  submitted : parseProof contract proof = .ok outline
  positive : contract.theory.positiveClaim = true
  certificate : Ground.Certified contract.theory (Holds source.fn contract.limit) outline

variable {impl spec binding proof : String}

theorem Verified.claims (v : Verified impl spec binding proof) :
    Ground.Supported (v.contract.theory.meaning (Holds v.source.fn v.contract.limit))
      v.contract.theory.claims := v.certificate.sound

theorem Verified.inhabited (v : Verified impl spec binding proof) :
    exists e, List.Mem e v.contract.theory.atoms /\ Holds v.source.fn v.contract.limit e.2 :=
  v.certificate.witness v.positive

/-- The submitted R conclusions hold for the common ML tree with the
memory interpreter. There is at least one realized case. -/
theorem Verified.program (v : Verified impl spec binding proof) :
    Language.ML.parseProgram impl = .ok v.source.program /\
    Language.checkProgram v.source.program = .ok () /\
    parseSpec spec = .ok v.contract /\
    parseBinding v.contract binding = .ok (qualify v.source.program.moduleName v.source.program.entry) /\
    exists body, v.source.program.functions =
      [.mk v.source.program.entry [(v.source.fn.param,.i64)] .i64 body] /\
      let runBody := fun input => interpret v.contract.limit body
        [(v.source.fn.param,.scalar (.i64 input))] []
      let holds := Result runBody v.contract.limit
      Ground.Supported (v.contract.theory.meaning holds) v.contract.theory.claims /\
      exists e, List.Mem e v.contract.theory.atoms /\ holds e.2 := by
  let .intro body (.intro entry (.intro _ same)) := v.source.agreement
  refine .intro v.source.parsed (.intro v.source.typed (.intro v.reviewed
    (.intro (v.linked.trans (congrArg Except.ok v.source.named))
      (.intro body (.intro entry ?_)))))
  have eq := funext (same v.contract.limit)
  dsimp only
  rw [eq]
  exact .intro v.claims v.inhabited

def verify (impl spec binding proof : String) :
    Except String (Verified impl spec binding proof) := do
  match Language.Memory.Source.check impl, k : parseSpec spec with
  | .error m,_ | _,.error m => throw m
  | .ok checked,.ok c =>
    if c.theory.atoms.any (fun e => e.2.calls.isSome) then throw "scheduled memory case requires effect replay"
    let f := checked.fn
    if f.body.length > Limits.depth || (f.body.map (fun x => x.2.cost)).sum > Limits.payload then
      throw "memory evaluation budget exceeded"
    match a : parseBinding c binding, b : parseProof c proof with
    | .error m,_ | _,.error m => throw m
    | .ok entry,.ok o =>
      if eq : entry = f.name then
        if pos : c.theory.positiveClaim then
          let cert <- Ground.check c.theory (checkCase f c.limit) o
          return .mk checked c o k (by rw [<- eq]; exact a) b pos cert
        throw "expected a positive memory claim"
      throw "wrong implementation entry"

end Gnosis.Verifier.MemoryWorkflow
