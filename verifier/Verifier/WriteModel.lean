import Verifier.ReadComposition
import Verifier.WriteStep
import Verifier.StreamRefinement
import Verifier.ControlPoint
import Verifier.SessionElimination

/-! Instantiate the drain induction theorem at the actual write block.
The frame, input descriptor and previous read result are parameters.
Start and finish points are computed from index data alone. -/
namespace Gnosis.Verifier.Stream.Copy.WriteInduction
open Gnosis.Language hiding Node
open Gnosis.Libraries.Control (Script)
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Horn (Code encode read)
open Subst
open Protocol (Node)
open Flow.Uniform (v0 v1)
open ApiEmbedding (bits)

def body : Script Instruction := .seq (.atom (.repeatWhile writeCond)) (script writeBody)
def readStart : Script Instruction :=
  .seq (.atom (.bind "n" (.stream .read [.var "input", .var "buffer", .var "capacity"])))
    (.seq (.atom (.slot "offset" .i64 (.i64Lit 0)))
      (.seq (.atom (.slot "pending" .i64 (.var "n")))
        (.seq (script (.ite (.unary .i64SltZero (.var "n")) failInput (.discard .unit)))
          (.atom (.assign "reading" (.unary .i64SgtZero (.var "n")))))))

def readEnd : Script Instruction :=
  .seq (.atom (.exit writeCond (.discard .unit)))
    (.seq (.atom .leave) (.seq (.atom .leave) (.atom .leave)))

def staged : Script Instruction := .seq readStart (.seq (.loop body) readEnd)

theorem grouping : Flow.associate staged = Flow.associate (script readBody) := rfl

def block : BodyCode Instruction := .mk (Flow.PathWitness.number staged) body

theorem separated : Gnosis.Libraries.Execution.Separates block.label body :=
  (Flow.PathWitness.separates staged).2.1

theorem blocks : Flow.Uniform.Straight readStart /\ Flow.Uniform.Straight readEnd := by
  simp [Flow.Uniform.Straight, readStart, readEnd, script, failInput]

theorem straight : Flow.Uniform.Straight body := by
  simp [Flow.Uniform.Straight, body, script, writeBody]

structure Params where
  frame : Frame
  fd : Int32
  n : Int64

def start (w : Params) (off : Nat) (bs : Data) (cs : Calls) : Point :=
  (.continued (w.frame.writing w.fd w.n off (Int64.ofNat bs.length)), cs)

def finish (w : Params) (off : Nat) (bs pending : Data) (tail : Calls) : Point :=
  (.continued (if pending = [] then w.frame.writing w.fd w.n (off + bs.length) 0
    else w.frame.abort.writing w.fd w.n (off + bs.length - pending.length) 0 false), tail)

def Pre (w : Params) : Node -> Bits -> Prop
  | .drain off bs cs _ _ _, x =>
    off + bs.length < 2^63 /\ x = bits (Joint.point (start w off bs cs))
  | _, _ => False

def Post (w : Params) : Node -> Bits -> Prop
  | .drain off bs _ tail _ pending, y => y = bits (Joint.point (finish w off bs pending tail))
  | _, _ => False

def test (p : Node -> Bits -> Prop) (d : Bits) :=
  exists a : Node, exists x, d = .pair a.code x /\ p a x

def extras (p : Program) (w : Params) : LocalEvidence.Facts
  | 11 => Flow.Uniform.Row (Step p) block.label Joint.point
  | 16 => test (Pre w)
  | 17 => test (Post w)
  | _ => fun _ => False

def model (p : Program) (w : Params) := LocalEvidence.model (Protocol.withFacts (extras p w))

private theorem recover {p : Node -> Bits -> Prop} {a : Node} {t x : Bits}
    (eq : t = a.code) (h : test p (.pair t x)) : p a x := by
  let .intro b (.intro y (.intro same ok)) := h
  let .intro l r := Bits.pair.inj same
  rwa [Protocol.code_injective (eq.symm.trans l), r]

private theorem give {p : Node -> Bits -> Prop} {a : Node} {t x : Bits}
    (eq : t = a.code) (h : p a x) : test p (.pair t x) :=
  .intro a (.intro x (.intro (by rw [eq]) h))

variable {V : List Logic.Reasoning.BinderTrial.Ty} {p : Program} {w : Params} {f : Subst V []}

private theorem singlePass {a b : Code V} {off : Nat} {bs : Data} {cs : Calls} {endPt : Point}
    (pos : 0 < bs.length) (bound : off + bs.length < 2^63)
    (h : Flow.Run (Step p) (script writeBody) (start w off bs cs) endPt)
    (l : read (image f a) = bits (Joint.point (start w off bs cs)))
    (r : read (image f b) = bits (Joint.point endPt)) :
    Forces (model p w) () f (pass block a b) := by
  have guard : Step p (.repeatWhile writeCond) (start w off bs cs) (start w off bs cs) :=
    .again (pendingTest (decide_eq_true (positive pos (by omega)))).quoted
  have head : Flow.Run (Step p) body (start w off bs cs) endPt :=
    Flow.seq.mpr (.intro _ (.intro (Flow.atom.mpr guard) h))
  exact Flow.Uniform.expandAt (label := block.label) (state := Joint.point) (n := 11)
    (fun _ hit => hit) straight head l r

theorem localValidity (p : Program) (w : Params) :
    Forces (model p w) () empty (laws block) := by
  intro _ _ t
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
  . intro _ _ e _ _ x _ _ h
    change Protocol.Allowed 0 (read t) at e
    let .intro a (.intro eq edge) := e
    have input := recover (p := Pre w) (x := read x) eq h
    apply give (p := Post w) (x := read x) eq
    cases edge with
    | done => exact input.2
    | eof | doneInputs => cases input
  . intro _ _ e _ _ x _ _ h
    change Protocol.Allowed 1 (read t) at e
    let .intro a (.intro eq edge) := e
    have input := recover (p := Pre w) (x := read x) eq h
    cases edge with
    | @stop off bs tail r pos bad =>
      let y := finish w off bs bs tail
      let u : Code [] := encode (bits (Joint.point y))
      have same : read u = bits (Joint.point y) :=
        Horn.read_encode _
      refine .intro u (.intro ?_ (give (p := Post w) eq (x := read u) same))
      refine singlePass (endPt := y) (w := w) (a := v1) (b := v0) (off := off)
          (cs := send off bs.length r :: report 0 :: tail)
        pos input.1 ?_ ?_ ?_
      case refine_2 => exact input.2
      case refine_3 => exact same
      have ne : Not (bs = []) := by intro e; subst bs; contradiction
      simp only [y, finish, ne, ite_false, Nat.add_sub_cancel]
      exact writeStop bad
  . intro _ _ l _ _ e _ _ x _ _ h
    change Protocol.Allowed 2 (.pair (read t) (read l)) at e
    let .intro a (.intro b (.intro eq edge)) := e
    let .intro parent child := Bits.pair.inj eq
    have input := recover (p := Pre w) (x := read x) parent h
    cases edge with
    | @step off k bs cs tail out pending pos le =>
      let y := start w (off+k) (bs.drop k) cs
      let u : Code [] := encode (bits (Joint.point y))
      have same : read u = bits (Joint.point y) := Horn.read_encode _
      have len : off+k+(bs.drop k).length = off+bs.length := by rw [List.length_drop]; omega
      have bound := input.1
      refine .intro u (.intro ?_ (.intro (give (p := Pre w) (x := read u) child
        (.intro (by omega) same)) ?_))
      . refine singlePass (endPt := y) (w := w) (a := v1) (b := v0) (off := off)
          (cs := send off bs.length (Int64.ofNat k) :: cs)
          (bs := bs) (by omega) bound ?_ ?_ ?_
        case refine_2 => exact input.2
        case refine_3 => exact same
        exact writeStep pos le (by omega)
      . intro _ _ z _ _ postcondition
        have final := recover (p := Post w) (x := read z) child postcondition
        apply give (p := Post w) (x := read z) parent
        simpa only [Post, finish, len] using final
    | _ => cases input
  . intro _ _ l _ _ e _ _ x _ _ h
    change Protocol.Allowed 3 (.pair (read t) (read l)) at e
    let .intro a (.intro b (.intro eq edge)) := e
    have bad := recover (p := Pre w) (x := read x) (Bits.pair.inj eq).1 h
    cases edge <;> cases bad
  . intro _ _ l _ _ r _ _ e _ _ x _ _ h
    change Protocol.Allowed 4 (.pair (read t) (.pair (read l) (read r))) at e
    let .intro a (.intro b (.intro c (.intro eq edge))) := e
    have bad := recover (p := Pre w) (x := read x) (Bits.pair.inj eq).1 h
    cases edge <;> cases bad

variable {off : Nat} {bs out pending : Data} {cs tail : Calls}

private theorem loopAt (d : BodyCode Instruction) (p : Program) (g : LocalEvidence.Facts)
    (localOk : Forces (LocalEvidence.model g) () empty (laws d))
    (rows : forall t, g 11 t -> Flow.Uniform.Row (Step p) d.label Joint.point t)
    (sep : Gnosis.Libraries.Execution.Separates d.label d.body)
    (t : Code []) (a b : Point)
    (session : Forces (LocalEvidence.model g) () (push t empty) (Protocol.query .drain v0))
    (ready : g 16 (.pair (read t) (bits (Joint.point a))))
    (finishAt : forall y, g 17 (.pair (read t) y) -> y = bits (Joint.point b)) :
    Flow.Run (Step p) (.loop d.body) a b := by
  let x : Code [] := encode (bits (Joint.point a))
  have proof := (inductionProof d).soundness (LocalEvidence.model g) () empty (by intro _ m; cases m)
  have obtainPath := proof () trivial localOk () trivial t () trivial session () trivial x
  have precondition : g 16 (.pair (read t) (read x)) := by
    unfold x
    rwa [Horn.read_encode]
  let .intro y (.intro final pathProof) := obtainPath () trivial precondition
  refine Flow.Uniform.reflectAt (f := g) (s := .loop d.body) (n := 11)
    Joint.point_injective (label := d.label) sep rows (e := push y (push x (push t empty)))
    (a := encode (bits ((Script.loop d.body).code d.label))) (b := v1) (c := v0)
    pathProof ?_ (Horn.read_encode _) (finishAt (read y) final)
  rw [Horn.image_encode, Horn.read_encode]

theorem loopFromDrain (p : Program) (w : Params) (h : Protocol.Drains off bs cs tail out pending)
    (bound : off + bs.length < 2^63) :
    Flow.Run (Step p) (.loop body) (start w off bs cs) (finish w off bs pending tail) := by
  let a := Node.drain off bs cs tail out pending
  let t : Code [] := encode a.code
  have premise := Protocol.Supported.extendTo h (extras p w)
  have session := premise.sound (fun _ _ fact => fact)
  change (Body.solution (model p w) .least Protocol.block).holds ()
    (.atSlot (Protocol.slot .drain) (value empty (encode a.code))) at session
  unfold value at session
  rw [Horn.image_encode] at session
  exact loopAt block p (Protocol.withFacts (extras p w)) (localValidity p w)
    (fun _ hit => hit) separated t _ _ session
    (give (p := Pre w) (a := a) (Horn.read_encode _) (.intro bound rfl))
    (fun y h => recover (p := Post w) (a := a) (x := y) (t := read t) (Horn.read_encode _) h)

/-- The staged code is the source read body up to reassociation.
One R proof binds the inner point and connects both surrounding blocks. -/
theorem composed {l r : Point} (h : Protocol.Drains off bs cs tail out pending)
    (bound : off + bs.length < 2^63)
    (first : Flow.Run (Step p) readStart l (start w off bs cs))
    (last : Flow.Run (Step p) readEnd (finish w off bs pending tail) r) :
    Flow.Run (Step p) (script readBody) l r := by
  let a := Node.drain off bs cs tail out pending
  have premise := Protocol.Supported.extendTo h (extras p w)
  have session := premise.sound (fun _ _ fact => fact)
  change (Body.solution (model p w) .least Protocol.block).holds ()
    (.atSlot (Protocol.slot .drain) (value empty (encode a.code))) at session
  unfold value at session
  rw [Horn.image_encode] at session
  rw [<- Flow.associated, <- grouping, Flow.associated]
  exact composeAt block readStart readEnd (g := Protocol.withFacts (extras p w))
    (localValidity p w) (fun _ => Iff.rfl) Joint.point_injective
    (Flow.PathWitness.separates staged) blocks.1 blocks.2 (encode a.code) session first
    (give (p := Pre w) (a := a) (Horn.read_encode _) (.intro bound rfl))
    (fun y ok => recover (p := Post w) (a := a) (x := y)
      (t := read (encode a.code : Code [])) (Horn.read_encode _) ok) last

end Gnosis.Verifier.Stream.Copy.WriteInduction
