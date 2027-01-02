import Verifier.ReaderPaths
import Verifier.ScanWorkflow
import Verifier.FilePacket

/-! The standalone reader proof consumes a specification, IR text and
a certificate. No implementation source or compiler receipt is required. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Prover.Reasoning Gnosis.Language.Tokens
open Gnosis.Verifier.Stream IR.Pattern

-- The source guard comes from the binding, which file replay does not read.
def controls := ["running","readError"]

structure Packet where
  read : Nat
  loop : Nat
  leave : Nat
  ports : Ports
  assertion : Form
  table : Scan.Table
  claims : Ground.Packet Unit

private def index : Parser Nat := do
  let word <- nextToken
  if word.utf8ByteSize > 10 then throw "reader index too long"
  let some n := word.toNat? | throw "expected nonnegative reader index"
  return n

def parse (c : Scan.Contract) := parseAll (do
  expectWords "file scan"
  if !decide c.spec.names.safe then throw "duplicate or reserved scan register"
  expect c.key
  expect "labels"
  let [a,b,e] <- EntryCase.items index | throw "expected read, byte loop and exit labels"
  if !decide [a,b,e].Nodup then throw "repeated reader label"
  expect "slots"
  let [fd,buf,cap,run,err,x,y,z,q,tmp,len,off,byte] <- EntryCase.items index
    | throw "expected thirteen reader slots"
  expect "invariant"
  let assertion <- ReasoningProof.formula controls
  let rows <- Scan.parseCases c.spec
  let facts <- declarations "premise" (do return (<- identifier,()))
  let goals <- readGoals
  expect "end"
  return Packet.mk a b e (.mk fd buf cap run err x y z q tmp len off byte) assertion rows (.mk facts goals))

/-- Require an established premise that runs the reader on both
terminal outcomes for every choice of output replies. -/
def scans (p : Scan.Paths.Plan) (name : String) : Bool :=
  match (p.theory.atoms.map Prod.fst).idxOf? name with
  | none => false
  | some i =>
    match p.theory.atoms[i]? with
    | none => false
    | some (_,f) => (jobs p f).all (fun j => j.trace.contains .block)

def Live (p : Scan.Paths.Plan) (f : Symbolic.Family) :=
  forall (choose : String -> Bool) err,
    (f.trace (Scan.Paths.conditions p [] (f.choices.filter choose) err)).contains .block = true

theorem selectedReader {p : Scan.Paths.Plan} {rel : Symbolic.Family -> Unit -> Prop} {xs ctx}
    (known : Ground.Established p.theory rel xs ctx) (hit : xs.any (fun e => scans p e.1)) :
    exists e, List.Mem e p.theory.atoms /\ List.Mem (e.1,()) xs /\ rel e.2 () /\ (jobs p e.2).all (fun j => j.trace.contains .block) := by
  induction known with
  | nil => contradiction
  | @cons i name f u rest ctx idx found ok _ ih =>
    simp only [List.any_cons,Bool.or_eq_true] at hit
    cases hit with
    | inr tail =>
      let .intro e (.intro h (.intro m facts)) := ih tail
      exact .intro e (.intro h (.intro (.tail _ m) facts))
    | inl head =>
      simp only [scans,idx,found] at head
      exact .intro (name,f) (.intro (List.mem_of_getElem? found) (.intro (.head _) (.intro ok head)))

theorem live {p : Scan.Paths.Plan} {rel : Symbolic.Family -> Unit -> Prop} {xs ctx}
    (known : Ground.Established p.theory rel xs ctx) (hit : xs.any (fun e => scans p e.1)) :
    exists e, List.Mem e p.theory.atoms /\ List.Mem (e.1,()) xs /\ rel e.2 () /\ Live p e.2 := by
  let .intro e (.intro h (.intro m (.intro ok all))) := selectedReader known hit
  exact .intro e (.intro h (.intro m (.intro ok (fun choose err =>
    List.all_eq_true.mp all _ (selectedJob p e.2 choose err)))))

structure Checked (spec ir cert : String) where
  contract : Scan.Contract
  plan : Scan.Paths.Plan
  packet : Packet
  site : Site
  saved : Slots
  expected : Scan.parseSpec spec = .ok contract
  selected : contract.paths = some plan
  supplied : parse contract cert = .ok packet
  decoded : IR.decode ir = some site.g.program
  signature : Entry site.g.program entry .i32
  located : site.ports = packet.ports /\ site.read.id = packet.read /\
    site.loop.id = packet.loop /\ site.leave.id = packet.leave
  invariant : site.assertion = packet.assertion
  steps : Steps site contract.spec packet.table
  start : Starts site contract.spec plan.channel.input saved
  active : packet.claims.premises.any (fun e => scans plan e.1)
  evidence : Ground.Receipt plan.theory (fun f _ => Fact ir contract.spec plan f) packet.claims

variable {spec ir cert other alt : String}

/-- Each input and terminal outcome has a concrete schedule reaching the
exit. The path claims additionally cover every partition and output choice. -/
theorem Checked.guarantee (c : Checked spec ir cert) :
    Scan.parseSpec spec = .ok c.contract /\ c.contract.paths = some c.plan /\
    parse c.contract cert = .ok c.packet /\ IR.decode ir = some c.site.g.program /\
    Ground.Supported (c.plan.theory.meaning (Fact ir c.contract.spec c.plan)) c.plan.theory.claims /\
    (exists e, List.Mem e c.plan.theory.atoms /\ List.Mem (e.1,()) c.packet.claims.premises /\
      Fact ir c.contract.spec c.plan e.2 /\ Live c.plan e.2) /\
    forall xs : List UInt8, xs.length < 2^63 -> forall err,
      exists cs, Scan.Reads c.plan.channel.input cs xs err /\ Scan.Canonical c.plan.channel.input cs /\
        Until c.site c.saved c.plan.channel.input cs (c.contract.spec.result xs) err := by
  let .intro claims _ := c.evidence.sound (p := Fact ir c.contract.spec c.plan) (fun _ _ h => h)
  refine .intro c.expected (.intro c.selected (.intro c.supplied (.intro c.decoded
    (.intro claims (.intro (live c.evidence.selected c.active) ?_)))))
  intro xs small err
  let .intro cs (.intro path canonical) := Scan.Reads.coverCanonical c.plan.channel.input xs err
  exact .intro cs (.intro path (.intro canonical (c.start.read c.steps.correct path small)))

def Checked.paired (l : Checked spec ir cert) (r : Checked spec other alt)
    (eq : l.packet.claims.premises = r.packet.claims.premises) :
    Ground.Receipt l.plan.theory (fun f _ => Fact ir l.contract.spec l.plan f /\
      Fact other l.contract.spec l.plan f) l.packet.claims := by
  have same : l.contract = r.contract := Except.ok.inj (l.expected.symm.trans r.expected)
  have plan : l.plan = r.plan := by
    have h := l.selected
    rw [same] at h
    exact Option.some.inj (h.symm.trans r.selected)
  have second : Ground.Established l.plan.theory (fun f (_ : Unit) => Fact other l.contract.spec l.plan f)
      l.packet.claims.premises r.evidence.ctx := by
    rw [eq,plan,same]; exact r.evidence.selected
  exact .mk l.evidence.ctx (l.evidence.selected.combine second) l.evidence.trees
    l.evidence.submitted l.evidence.positive

theorem Checked.replacement (l : Checked spec ir cert) (r : Checked spec other alt)
    (eq : l.packet.claims.premises = r.packet.claims.premises) :
    let shared := fun f => Fact ir l.contract.spec l.plan f /\ Fact other l.contract.spec l.plan f
    Ground.Supported (l.plan.theory.meaning shared) l.plan.theory.claims /\
      exists e, List.Mem e l.plan.theory.atoms /\ List.Mem (e.1,()) l.packet.claims.premises /\
        shared e.2 /\ Live l.plan e.2 :=
  .intro ((l.paired r eq).sound (p := fun f => Fact ir l.contract.spec l.plan f /\
    Fact other l.contract.spec l.plan f) (fun _ _ h => h)).1 (live (l.paired r eq).selected l.active)

def check (spec ir cert : String) (gas : Nat) : Except String (Checked spec ir cert) := do
  match expected : Scan.parseSpec spec with
  | .error msg => throw msg
  | .ok c =>
    match selected : c.paths with
    | none => throw "no scan paths section"
    | some plan =>
      match supplied : parse c cert, dec : IR.decode ir with
      | .error msg,_ => throw msg
      | _,none => throw "invalid stream IR"
      | .ok pkt,some m =>
        let .up sig <- checkEntry m entry .i32
        match found : IR.lookup m entry with
        | none => throw "no entry"
        | some fn =>
          let x := fn.layout
          let p := pkt.ports
          if distinct : p.indices.Nodup then
            if fits : p.indices.all (fun j => decide (j < x.slots.length)) then
              let .mk a ha <- label x pkt.read
              let .mk b hb <- label x pkt.loop
              let .mk e he <- label x pkt.leave
              let site := Site.mk (.mk m x p.mutable.contains) pkt.assertion p rfl distinct
                (fun j h => of_decide_eq_true (List.all_eq_true.mp fits j h)) a b e
              let .mk saved start <- startCheck site c.spec plan.channel.input gas found rfl
              let .up steps <- checkSteps site gas c.spec pkt.table
              let receipt <- Ground.checkPacket plan.theory (rel := fun f (_ : Unit) => Fact ir c.spec plan f)
                (fun f _ => checkFact (p := plan) gas dec start steps.correct f) pkt.claims
              if active : pkt.claims.premises.any (fun e => scans plan e.1) then
                return .mk c plan pkt site saved expected selected supplied dec sig
                  (.intro rfl (.intro ha (.intro hb he))) rfl steps start active receipt
              throw "no established premise reads input on every outcome"
            throw "reader slot out of range"
          throw "aliased reader slots"

end Gnosis.Verifier.FileProof.Reader
