import Verifier.ExecutionSpec
import Verifier.LoopSimulation
import Verifier.FilePacket

/-! Standalone execution of protocol certificates. The theorem refers
to the decoded file, the supplied specification and actual R evidence.
Helper annotations describe footprints of calls, not extra IR axioms. -/
namespace Gnosis.Verifier.FileProof.Loops
open Gnosis.Compiler.Machine Gnosis.Prover.Reasoning Gnosis.Language.Tokens
open Gnosis.Verifier.Stream Gnosis.Verifier.Stream.ProtocolLoop

private def footprint (helpers : List Helpers.Contract) (u : Helpers.Use) :
    Except String (PLift (Helpers.Footprint u.pre (u.script.filter Symbolic.Resource.memory) u.post)) := do
  let some d := helpers.find? (fun h => h.used u) | throw s!"unknown helper {u.key}"
  let some b := d.branches.find? (fun b => d.key u.actuals b == u.key)
    | throw s!"unknown helper case {u.key}"
  if same : u.pre = Helpers.ids u.actuals d.pre /\ u.post = Helpers.ids u.actuals b.post /\
      u.script = Helpers.instantiate u.actuals b.script then
    if legal : (Helpers.ids u.actuals d.pre).Nodup /\
        (Helpers.ids u.actuals d.pre).all (fun i => 0 < i && i < 2^63) = true then
      let .up ok <- Helpers.checkEffects b.post d.pre b.script
      return .up (by rw [same.1,same.2.1,same.2.2]; exact ok u.actuals legal)
    throw "invalid helper handles"
  throw "helper footprint mismatch"

def chain (helpers : List Helpers.Contract) : Helpers.ChainCheck
  | _,[] => .ok (.up trivial)
  | h,u :: rest => do
    if owned : u.pre.all h.contains then
      let .up first <- footprint helpers u
      let .up tail <- chain helpers (Helpers.retain h u.pre u.post) rest
      return .up (.intro (fun _ hit => List.contains_iff_mem.mp (List.all_eq_true.mp owned _ hit))
        (.intro first tail))
    throw s!"missing ownership for {u.key}"

structure Fact (ir : String) (d : Spec) : Prop where
  live : Live d
  lifetime : Lifetime d
  pool : PoolSafety d
  balanced : Balanced d
  completeCopy : CompleteCopy d
  progress : Progress d
  file : Behavior ir d

structure Packet where
  label : Nat
  invariant : Invariant
  composition : List Nat
  claims : Ground.Packet Unit

def parse (d : Contract) := parseAll (do
  expectWords "file loops label"
  let label <- EntryCase.number 32
  if label < 0 then throw "negative loop label"
  let inv <- parseInvariant d true
  expectWords "compose by replay"
  let tree <- readTree
  let rows <- declarations "premise" (do return (<- identifier,()))
  let goals <- readGoals
  expect "end"
  return Packet.mk label.toNat inv tree (.mk rows goals))

def Proves (tokens : List Nat) :=
  exists raw, portable raw = tokens /\ Composition raw

open Logic.Reasoning.Higher.Wire in
def proof (tokens : List Nat) : Except String (PLift (Proves tokens)) := do
    match dec : decode tokens with
    | some (.pair (.num 0) (.pair (.num 0) raw)) =>
      if yes : replay (claim LoopRule.obligation.rules LoopRule.obligation.goal) raw then
        return .up (.intro raw (.intro (decode_iff.mp dec).symm yes))
      throw "R rejected loop composition"
    | _ => throw "expected direct R composition tree"

variable {ir spec cert : String} {m : IR.Module}

def checkFact (dec : IR.decode ir = some m) (helpers : List Helpers.Contract)
    (site : Site) (found : IR.lookup m entry = some site.fn) (gas : Nat)
    (pkt : Packet) (derivation : Proves pkt.composition) (d : Spec) :
    Except String (PLift (Fact ir d)) := do
  let inv := pkt.invariant
  checkInvariant d inv
  let .up ready <- live d
  let .up owned <- lifetime d inv
  let .up pool <- poolSafety d inv (chain helpers)
  let .up equations <- balance d inv
  let .up bytes <- flow d inv
  let .up progress <- checkProgress d inv
  let .up start <- startCheck m site gas d inv found
  let .up edges <- Symbolic.checkAll (edgeCheck m site gas d inv) d.edges
  let .up stop <- exitCheck m site gas d inv
  return .up (by
    let .intro _ (.intro _ valid) := derivation
    exact .mk ready owned pool equations bytes progress (sound valid dec start edges stop))

structure Checked (spec ir cert : String) where
  source : Executions.Contract
  theory : Contract
  packet : Packet
  module : IR.Module
  expected : Executions.parseSpec spec = .ok source
  selected : source.loops = some theory
  supplied : parse theory cert = .ok packet
  decoded : IR.decode ir = some module
  signature : Entry module entry .i32
  composition : Proves packet.composition
  evidence : Ground.Receipt theory (fun a _ => Fact ir a) packet.claims

theorem Checked.guarantee (c : Checked spec ir cert) :
    Executions.parseSpec spec = .ok c.source /\ c.source.loops = some c.theory /\
    IR.decode ir = some c.module /\ Entry c.module entry .i32 /\
    parse c.theory cert = .ok c.packet /\ Proves c.packet.composition /\
    Ground.Supported (c.theory.meaning (Fact ir)) c.theory.claims /\
    exists e, List.Mem e c.theory.atoms /\ Fact ir e.2 /\
      exists cs, Path e.2 e.2.start cs e.2.stop /\
        forall argc, File.Included ir entry argc (events (e.2.before ++ cs ++ e.2.after))
          (.w32 (e.2.status.code cs).toBitVec) := by
  let .intro claims (.intro e (.intro hit valid)) := c.evidence.sound (p := Fact ir) (fun _ _ h => h)
  let .intro cs walk := valid.live.1
  exact .intro c.expected (.intro c.selected (.intro c.decoded (.intro c.signature
    (.intro c.supplied (.intro c.composition (.intro claims (.intro e (.intro hit (.intro valid
      (.intro cs (.intro walk (fun argc => valid.file argc cs walk))))))))))))

def check (spec ir cert : String) (gas : Nat) : Except String (Checked spec ir cert) := do
  match expected : Executions.parseSpec spec with
  | .error msg => throw msg
  | .ok c =>
    match selected : c.loops with
    | none => throw "no loops section"
    | some d =>
      match supplied : parse d cert, dec : IR.decode ir with
      | .error msg,_ => throw msg
      | _,none => throw "invalid stream IR"
      | .ok pkt,some m =>
        let .up valid <- proof pkt.composition
        let .up sig <- checkEntry m entry .i32
        match found : IR.lookup m entry with
        | none => throw "no entry"
        | some fn =>
          match pos : IR.seek pkt.label fn.layout.code with
          | none => throw "missing loop label"
          | some code =>
            let site := Site.mk fn pkt.label code pos
            let receipt <- Ground.checkPacket d (rel := fun a (_ : Unit) => Fact ir a)
              (fun a _ => checkFact dec c.helpers site found gas pkt valid a) pkt.claims
            return .mk c d pkt m expected selected supplied dec sig valid receipt

end Gnosis.Verifier.FileProof.Loops
