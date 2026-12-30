import Verifier.SessionEntry
import Verifier.ControlMachine
import Verifier.CursorSum

/-! Instantiate the universal R theorem in one model. Protocol edges
occupy 0 through 10, individual instructions 11, cursor facts 12 to 14,
and layer-specific control boundaries 20 to 24 and 30 to 34. -/
namespace Gnosis.Verifier.Stream.Copy.SessionEntry
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code encode read)
open Subst
open Flow.Uniform (v0 v1 v2 v3 v4)
open Protocol (Node)
open ResourcePlan (Machine)
open ApiEmbedding (bits)

variable {A K X Y : Type} {d : ControlPlan.Program A} {m : ControlPlan.Machine A K X}
  {P : ControlPlan.Plans d} {n : Machine Y} {obs : Node -> Prop}
  {a : Node} {x y u v : Y} {key : K} {now : X}

private def blank : LocalEvidence.Facts := fun _ _ => False

def facts (d : ControlPlan.Program A) (m : ControlPlan.Machine A K X) (n : Machine Y) :=
  ControlPlan.extras d m (Machine.extras n blank)

private theorem disjoint : facts d m n = Machine.extras n (ControlPlan.extras d m blank) := by
  funext i
  iterate 35 (cases i; rfl; rename_i i)
  rfl

theorem localValidity (control : ControlPlan.Laws P m) (resource : ResourcePlan.Laws n)
    (account : Protocol.Stable obs) :
    Forces (LocalEvidence.model (Protocol.extend obs (facts d m n))) () empty (premises P) := by
  refine .intro (ControlPlan.localValidity control) (.intro ?_ (Protocol.closedLaws account _))
  rw [disjoint]
  exact Machine.localValidity resource

private theorem reflectCursors {other : LocalEvidence.Facts}
    (first : Machine.Boundary n a x y) (second : Machine.Boundary n a u v)
    (ok : Forces (Machine.model n obs other) () (push (encode a.code) empty) cursors) :
    Flow.Run n.step Machine.script x y /\ Flow.Run n.step Machine.script u v := by
  let t : Code [] := encode a.code
  let l : Code [] := encode (Machine.code n x)
  let r : Code [] := encode (Machine.code n y)
  let i : Code [] := encode (Machine.code n u)
  let j : Code [] := encode (Machine.code n v)
  let e := push j (push i (push r (push l (push t empty))))
  have one : Forces (Machine.model n obs other) () e (ResourcePlan.boundary v4 v3 v2) :=
    Machine.boundaryValidity first (Horn.read_encode _) (Horn.read_encode _) (Horn.read_encode _)
  have two : Forces (Machine.model n obs other) () e (ResourcePlan.boundary v4 v1 v0) :=
    Machine.boundaryValidity second (Horn.read_encode _) (Horn.read_encode _) (Horn.read_encode _)
  let .intro left right := ok () trivial l () trivial r () trivial i () trivial j () trivial (.intro one two)
  have get {a b : Code _} {s z : Y}
      (h : Forces (Machine.model n obs other) () e (ResourcePlan.travel a b))
      (hs : read (image e a) = Machine.code n s) (hz : read (image e b) = Machine.code n z) :
      Flow.Run n.step Machine.script s z := by
    refine Flow.Uniform.reflectAt (f := Protocol.extend obs (Machine.extras n other)) (n := 12)
      (s := Machine.script) n.injective (label := Machine.label) (fun _ _ => rfl) (fun _ hit => hit)
      (e := e) (a := encode (bits (Machine.script.code Machine.label))) (b := a) (c := b)
      h ?_ hs hz
    rw [Horn.image_encode, Horn.read_encode]
  exact .intro (get (a := v3) (b := v2) left (Horn.read_encode _) (Horn.read_encode _))
    (get (a := v1) (b := v0) right (Horn.read_encode _) (Horn.read_encode _))

/-- The three paths and the invariant are projections of the same R
conclusion. None of the three paths is an input to this theorem. -/
theorem run (control : ControlPlan.Laws P m) (resource : ResourcePlan.Laws n)
    (account : Protocol.Stable obs)
    (sep : Gnosis.Libraries.Execution.Separates d.label (d.script .session))
    (ready : m.start .session a key now)
    (first : Machine.Boundary n a x y) (second : Machine.Boundary n a u v)
    (h : Protocol.Supported (Protocol.query .session (encode a.code))) :
    (exists z, Flow.Run m.step (d.script .session) now z /\ m.finish .session a key z) /\
    Flow.Run n.step Machine.script x y /\ Flow.Run n.step Machine.script u v /\ obs a := by
  let M := LocalEvidence.model (Protocol.extend obs (facts d m n))
  let t : Code [] := encode a.code
  have valid := (proof P).soundness M () empty (by intro _ mem; cases mem)
  have premise := Protocol.Supported.extendTo h (facts d m n)
  have session := premise.sound (fun _ _ fact => Protocol.withFacts.test fact obs)
  change (Body.solution M .least Protocol.block).holds ()
    (.atSlot (Protocol.slot .session) (value empty (encode a.code))) at session
  unfold value at session
  rw [Horn.image_encode] at session
  let .intro ctrl (.intro paths summary) :=
    valid () trivial (localValidity control resource account) () trivial t () trivial session
  have curs : Forces (LocalEvidence.model (Protocol.extend obs (facts d m n))) ()
      (push t empty) cursors := paths
  rw [disjoint] at curs
  have pair := reflectCursors first second curs
  refine .intro (ControlPlan.reflectEffect (obs := obs) (other := Machine.extras n blank)
    sep ready ctrl) (.intro pair.1 (.intro pair.2 ?_))
  change Protocol.Observes obs (read t) at summary
  let .intro b (.intro eq ok) := summary
  rw [Protocol.code_injective ((Horn.read_encode _).symm.trans eq)]
  exact ok

end Gnosis.Verifier.Stream.Copy.SessionEntry
