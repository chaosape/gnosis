import Verifier.FileLoop
import Verifier.FileDevice
import Verifier.DeviceLoop

/-! Reuse the same protocol atoms across files and devices. The two
files may have different control points, frame layouts and R trees. -/
namespace Gnosis.Verifier.FileProof.Loops
open Gnosis.Compiler.Machine Gnosis.Prover.Reasoning
open Gnosis.Verifier.Stream Gnosis.Verifier.Stream.ProtocolLoop
open ApiTheory.Product (Device owns)

variable {spec ir other cert alt : String}

def Shared (ir other : String) (d : Spec) :=
  Fact ir d /\ Fact other d /\
    forall argc cs, Path d d.start cs d.stop ->
      let tape := events (d.before ++ cs ++ d.after)
      let answer := Word.w32 (d.status.code cs).toBitVec
      File.Included ir entry argc tape answer /\ File.Included other entry argc tape answer

theorem shared {d : Spec} (left : Fact ir d) (right : Fact other d) : Shared ir other d :=
  .intro left (.intro right (fun argc cs path => .intro (left.file argc cs path) (right.file argc cs path)))

def Checked.paired (l : Checked spec ir cert) (r : Checked spec other alt)
    (eq : l.packet.claims.premises = r.packet.claims.premises) :
    Ground.Receipt l.theory (fun a _ => Fact ir a /\ Fact other a) l.packet.claims := by
  have same : l.source = r.source := Except.ok.inj (l.expected.symm.trans r.expected)
  have plan : l.theory = r.theory := by
    have h := l.selected
    rw [same] at h
    exact Option.some.inj (h.symm.trans r.selected)
  have second : Ground.Established l.theory (fun a (_ : Unit) => Fact other a)
      l.packet.claims.premises r.evidence.ctx := by
    rw [eq,plan]; exact r.evidence.selected
  exact .mk l.evidence.ctx (l.evidence.selected.combine second) l.evidence.trees
    l.evidence.submitted l.evidence.positive

theorem Checked.replacement (l : Checked spec ir cert) (r : Checked spec other alt)
    (eq : l.packet.claims.premises = r.packet.claims.premises) :
    Ground.Supported (l.theory.meaning (Shared ir other)) l.theory.claims /\
      exists e, List.Mem e l.theory.atoms /\ Shared ir other e.2 :=
  (l.paired r eq).sound (fun _ _ h => shared h.1 h.2)

def calls (d : Spec) : Calls := d.before ++ d.edges.flatMap Edge.calls ++ d.after

/-- The activation test cannot be satisfied by a service on a dead edge. -/
theorem invoked {d : Spec} (live : Live d) {c : Gnosis.Language.StreamCall}
    (hit : List.Mem c (calls d)) :
    exists cs, Path d d.start cs d.stop /\ List.Mem c (d.before ++ cs ++ d.after) := by
  let .intro cs path := live.1
  rcases List.mem_append.mp hit with h | h
  . rcases List.mem_append.mp h with first | edge
    . exact .intro cs (.intro path (List.mem_append_left _ (List.mem_append_left _ first)))
    . let .intro e (.intro mem use) := List.mem_flatMap.mp edge
      let .intro (.intro pre before) (.intro post after) := live.2.1 e mem
      exact .intro _ (.intro (joinPath before (.more mem after))
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ use)))))
  . exact .intro cs (.intro path (List.mem_append_right _ h))

variable {t : Contract} {rel : Spec -> Unit -> Prop} {pkt : Ground.Packet Unit}
    {r : Ground.Receipt t rel pkt} {ds : List Device} {p : Spec -> Prop}

abbrev Linked (r : Ground.Receipt t rel pkt) (ds : List Device) (p : Spec -> Prop) :=
  Devices.Routed r ds calls p (ApiTheory.Product.Loops ds)

theorem Linked.guarantee (link : Linked r ds p) (active : forall a, p a -> Live a) :
    Ground.Supported (t.meaning (fun a => p a /\ ApiTheory.Product.Loops ds a)) t.claims /\
    forall d, List.Mem d ds ->
      exists e, List.Mem e t.atoms /\ p e.2 /\
        exists cs, Path e.2 e.2.start cs e.2.stop /\
          ApiTheory.Product.Together ds (e.2.before ++ cs ++ e.2.after) /\
          exists c, List.Mem c (e.2.before ++ cs ++ e.2.after) /\ owns d c = true := by
  refine .intro (r.trees.transfer link.selected) ?_
  intro d mem
  let .intro e (.intro hit (.intro ok (.intro c (.intro use own)))) :=
    ApiTheory.Product.invocation link.selected link.active mem
  let .intro cs (.intro path present) := invoked (active e.2 ok.1) use
  exact .intro e (.intro hit (.intro ok.1 (.intro cs (.intro path
    (.intro (ok.2 cs path) (.intro c (.intro present own)))))))

def link (r : Ground.Receipt t rel pkt) (ds : List Device)
    (p : Spec -> Prop) (lift : forall a d, rel a d -> p a) :
    Except String (PLift (Linked r ds p)) :=
  Devices.route r ds calls p (ApiTheory.Product.Loops ds) (ApiTheory.Product.checkLoop ds) lift

end Gnosis.Verifier.FileProof.Loops
