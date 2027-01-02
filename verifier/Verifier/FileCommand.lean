import Verifier.ReaderCoverage

/-! Extend the established file premises before interpreting the R
claims. Comparison uses the same reviewed grammar and argument query.
The parser probes of the two implementations may differ. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Prover.Reasoning Gnosis.Verifier.Stream
open Gnosis.Verifier.Cli (Grammar)
open Gnosis.Verifier.Cli.OptionCode.Paths (keys)

def Claim (ir : String) (s : Scan.Spec) (p : Scan.Paths.Plan) (l : Leaf)
    (q : Query) (f : Symbolic.Family) :=
  Fact ir s p f /\ Coverage ir s p l f q

structure Commands (spec ir cert : String) (q : Query) where
  core : Checked spec ir cert
  leaf : Leaf
  declared : Grammar.policyOf spec = .ok (some leaf.grammar)
  switches : core.plan.switches = keys leaf.opts
  evidence : Ground.Receipt core.plan.theory
    (fun f _ => Claim ir core.contract.spec core.plan leaf q f) core.packet.claims

variable {spec ir cert other alt : String} {q : Query}

def checkCommands (spec ir cert : String) (gas : Nat) (q : Query) :
    Except String (Commands spec ir cert q) := do
  let c <- check spec ir cert gas
  match declared : Grammar.policyOf spec with
  | .ok (some (.leaf opts lo hi)) =>
    let l := Leaf.mk opts lo hi
    if same : c.plan.switches = keys opts then
      let receipt <- c.evidence.extend
        (q := fun f (_ : Unit) => Coverage ir c.contract.spec c.plan l f q)
        (fun f _ => checkCoverage gas c.decoded c.steps.correct c.plan l f q)
      return .mk c l declared same receipt
    throw "scan switches differ from the reference CLI grammar"
  | _ => throw "expected a leaf CLI grammar for the scan"

def Supported (c : Checked spec ir cert) (pred : Symbolic.Family -> Prop) :=
  Ground.Supported (c.plan.theory.meaning pred) c.plan.theory.claims /\
  exists e, List.Mem e c.plan.theory.atoms /\ List.Mem (e.1,()) c.packet.claims.premises /\
    pred e.2 /\ (jobs c.plan e.2).all (fun j => j.trace.contains .block)

theorem Commands.guarantee (x : Commands spec ir cert q) :
    Scan.parseSpec spec = .ok x.core.contract /\ x.core.contract.paths = some x.core.plan /\
    parse x.core.contract cert = .ok x.core.packet /\ IR.decode ir = some x.core.site.g.program /\
    Grammar.policyOf spec = .ok (some x.leaf.grammar) /\ x.core.plan.switches = keys x.leaf.opts /\
    Supported x.core (Claim ir x.core.contract.spec x.core.plan x.leaf q) :=
  .intro x.core.expected (.intro x.core.selected (.intro x.core.supplied (.intro x.core.decoded
    (.intro x.declared (.intro x.switches (.intro
      (x.evidence.sound (p := Claim ir x.core.contract.spec x.core.plan x.leaf q) (fun _ _ h => h)).1
      (selectedReader x.evidence.selected x.core.active)))))))

def Commands.paired (x : Commands spec ir cert q) (y : Commands spec other alt q)
    (eq : x.core.packet.claims.premises = y.core.packet.claims.premises) :
    Ground.Receipt x.core.plan.theory (fun f _ => Claim ir x.core.contract.spec x.core.plan x.leaf q f /\
      Claim other x.core.contract.spec x.core.plan x.leaf q f) x.core.packet.claims := by
  have same := Except.ok.inj (x.core.expected.symm.trans y.core.expected)
  have plan : x.core.plan = y.core.plan := by
    have h := x.core.selected
    rw [same] at h
    exact Option.some.inj (h.symm.trans y.core.selected)
  have leaf : x.leaf = y.leaf := by
    have h := Option.some.inj (Except.ok.inj (x.declared.symm.trans y.declared))
    exact (by
      generalize x.leaf = a at *
      generalize y.leaf = b at *
      cases a; cases b; cases h; rfl)
  let pred := fun f => Claim ir x.core.contract.spec x.core.plan x.leaf q f /\
    Claim other x.core.contract.spec x.core.plan x.leaf q f
  have second : Ground.Established x.core.plan.theory
      (fun f (_ : Unit) => Claim other x.core.contract.spec x.core.plan x.leaf q f)
      x.core.packet.claims.premises y.evidence.ctx := by
    rw [eq,plan,same,leaf]
    exact y.evidence.selected
  let r : Ground.Receipt x.core.plan.theory (fun f _ => pred f) x.core.packet.claims :=
    .mk x.evidence.ctx (x.evidence.selected.combine second) x.evidence.trees
      x.evidence.submitted x.evidence.positive
  exact r

theorem supportedOf {c : Checked spec ir cert} {rel : Symbolic.Family -> Unit -> Prop}
    (r : Ground.Receipt c.plan.theory rel c.packet.claims) {pred : Symbolic.Family -> Prop}
    (lift : forall f, rel f () -> pred f) : Supported c pred := by
  have h := (r.sound (p := pred) (fun f _ => lift f)).1
  let .intro e (.intro mem (.intro used (.intro ok live))) := selectedReader r.selected c.active
  exact .intro h (.intro e (.intro mem (.intro used (.intro (lift _ ok) live))))

end Gnosis.Verifier.FileProof.Reader
