import Verifier.UniformPath
import Verifier.LocalEvidence
import Verifier.PathWitness

/-! Interpret only ground, independently justified rows. Reflect an
arbitrary R derivation by induction on the least fixed point, even
when witnesses for script fragments are arbitrary lambda terms. -/
namespace Gnosis.Verifier.Flow.Uniform
open Gnosis.Libraries Gnosis.Libraries.Object Gnosis.Libraries.Control
open Logic.Reasoning.BinderTrial Logic.Reasoning.Higher
open Subst FixedPoints
open Horn (dataTy Code selfSlot encode read observe)
open ApiEmbedding (bits unpack)

open LocalEvidence

variable {f : Facts} {n : Nat} {d : Bits}
variable {A X : Type} {step : A -> X -> X -> Prop} {label : A -> Data} {state : X -> Data}

def Row (step : A -> X -> X -> Prop) (label : A -> Data) (state : X -> Data) (d : Bits) :=
  exists i x y, step i x y /\ d = bits (Execution.Evidence.atomCode (label i) (state x) (state y))

theorem row_iff :
    Row step label state d <-> exists t, Execution.Evidence.Valid step label state t /\
      exists a, List.Mem a t.atoms /\ d = bits a := by
  constructor
  . intro a
    let .intro i h := a
    let .intro x (.intro y (.intro ok eq)) := h
    refine .intro (.mk [Execution.Evidence.atomCode (label i) (state x) (state y)] [])
      (.intro (.mk ?_ (fun _ m => nomatch m)) (.intro _ (.intro (.head _) eq)))
    intro a mem
    cases mem with
    | head => exact .intro i (.intro x (.intro y (.intro ok rfl)))
    | tail _ m => cases m
  . intro h
    let .intro t (.intro valid (.intro a (.intro mem eq))) := h
    let .intro i (.intro x (.intro y (.intro ok same))) := valid.atom a mem
    exact .intro i (.intro x (.intro y (.intro ok (by rw [eq, same]))))

private def Good (step : A -> X -> X -> Prop) (label : A -> Data) (state : X -> Data) (d : Data) :=
  forall s : Script A, forall x : X, forall last : Data,
    d = .fork (s.code label) (.fork (state x) last) -> Execution.Separates label s ->
      exists y, last = state y /\ Run step s x y

private theorem leaf (inj : Function.Injective state) {i x y : Data}
    (h : exists op a b, step op a b /\ i = label op /\ x = state a /\ y = state b) :
    Good step label state (.fork (taggedCode 0 i) (.fork x y)) := by
  let .intro op (.intro a (.intro b (.intro ok (.intro e (.intro l r))))) := h
  subst i x y
  intro s start last eq sep
  cases s <;> simp [Script.code, taggedCode, tagCode] at eq
  rw [<- inj eq.2.1, <- sep op eq.1]
  exact .intro b (.intro eq.2.2.symm (Flow.atom.mpr ok))

private theorem join {l r x m y : Data}
    (p : Good step label state (.fork l (.fork x m)))
    (q : Good step label state (.fork r (.fork m y))) :
    Good step label state (.fork (taggedCode 1 (.fork l r)) (.fork x y)) := by
  intro s start last eq sep
  cases s <;> simp [Script.code, taggedCode, tagCode] at eq
  case seq left right =>
    let .intro mid (.intro e h) := p left start m (by rw [eq.1.1, eq.2.1]) sep.1
    let .intro endPt (.intro a k) := q right mid last (by rw [eq.1.2, e, eq.2.2]) sep.2
    exact .intro endPt (.intro a (Flow.seq.mpr (.intro mid (.intro h k))))

private theorem branch {l r x y : Data}
    (p : Good step label state (.fork l (.fork x y)) \/
         Good step label state (.fork r (.fork x y))) :
    Good step label state (.fork (taggedCode 2 (.fork l r)) (.fork x y)) := by
  intro s start last eq sep
  cases s <;> simp [Script.code, taggedCode, tagCode] at eq
  case alt left right =>
    rcases p with a | b
    . let .intro z (.intro e h) := a left start last (by rw [eq.1.1, eq.2.1, eq.2.2]) sep.1
      exact .intro z (.intro e (Flow.alt.mpr (.inl h)))
    . let .intro z (.intro e h) := b right start last (by rw [eq.1.2, eq.2.1, eq.2.2]) sep.2
      exact .intro z (.intro e (Flow.alt.mpr (.inr h)))

private theorem nil {s x : Data} :
    Good step label state (.fork (taggedCode 3 s) (.fork x x)) := by
  intro t start last eq _
  cases t <;> simp [Script.code, taggedCode, tagCode] at eq
  exact .intro start (.intro (eq.2.2.symm.trans eq.2.1) Flow.done)

private theorem cons {s x m y : Data}
    (p : Good step label state (.fork s (.fork x m)))
    (q : Good step label state (.fork (taggedCode 3 s) (.fork m y))) :
    Good step label state (.fork (taggedCode 3 s) (.fork x y)) := by
  intro t start last eq sep
  cases t <;> simp [Script.code, taggedCode, tagCode] at eq
  case loop body =>
    let .intro mid (.intro e h) := p body start m (by rw [eq.1, eq.2.1]) sep
    let .intro endPt (.intro a k) := q (.loop body) mid last (by rw [eq.1, e, eq.2.2]; rfl) sep
    exact .intro endPt (.intro a (Flow.more h k))

private def accepts (step : A -> X -> X -> Prop) (label : A -> Data) (state : X -> Data) :
    Input [] [dataTy] -> Prop
  | .atSlot (.head _) z => Good step label state (unpack (observe z))
  | .atSlot (.tail _ j) _ => nomatch j

private def invariant (f : Facts) (step : A -> X -> X -> Prop) (label : A -> Data)
    (state : X -> Data) : Relation (model f).frame (Input [] [dataTy]) where
  holds := fun _ => accepts step label state
  future := fun _ h => h

set_option maxHeartbeats 500000 in
private theorem closed (inj : Function.Injective state) (ok : forall d, f n d -> Row step label state d)
    (t : Code []) (h : Body.holds (model f) (invariant f step label state) ()
      (push t empty) (equation n)) : Good step label state (unpack (read t)) := by
  rcases h with a | b | c | e | z | m
  . let .intro i (.intro x (.intro y (.intro eq hit))) := a
    have same := congrArg (fun v => unpack (observe v)) eq
    change unpack (read t) = .fork (taggedCode 0 (unpack (read i)))
      (.fork (unpack (read x)) (unpack (read y))) at same
    rw [same]
    apply leaf inj
    let .intro op (.intro u (.intro v (.intro good code))) := ok _ hit
    have data := congrArg unpack code
    rw [ApiEmbedding.roundTrip] at data
    have fields := Data.fork.inj (Data.fork.inj data).2
    exact .intro op (.intro u (.intro v (.intro good (.intro fields.1 (Data.fork.inj fields.2)))))
  . let .intro l (.intro r (.intro x (.intro mid (.intro y (.intro eq (.intro p q)))))) := b
    have same := congrArg (fun v => unpack (observe v)) eq
    change unpack (read t) = .fork (taggedCode 1 (.fork (unpack (read l)) (unpack (read r))))
      (.fork (unpack (read x)) (unpack (read y))) at same
    rw [same]
    exact join (m := unpack (read mid)) p q
  . let .intro l (.intro r (.intro x (.intro y (.intro eq p)))) := c
    have same := congrArg (fun v => unpack (observe v)) eq
    change unpack (read t) = .fork (taggedCode 2 (.fork (unpack (read l)) (unpack (read r))))
      (.fork (unpack (read x)) (unpack (read y))) at same
    rw [same]
    exact branch (.inl p)
  . let .intro l (.intro r (.intro x (.intro y (.intro eq p)))) := e
    have same := congrArg (fun v => unpack (observe v)) eq
    change unpack (read t) = .fork (taggedCode 2 (.fork (unpack (read l)) (unpack (read r))))
      (.fork (unpack (read x)) (unpack (read y))) at same
    rw [same]
    exact branch (.inr p)
  . let .intro s (.intro x eq) := z
    have same := congrArg (fun v => unpack (observe v)) eq
    change unpack (read t) = .fork (taggedCode 3 (unpack (read s)))
      (.fork (unpack (read x)) (unpack (read x))) at same
    rw [same]
    exact nil
  . let .intro s (.intro x (.intro mid (.intro y (.intro eq (.intro p q))))) := m
    have same := congrArg (fun v => unpack (observe v)) eq
    change unpack (read t) = .fork (taggedCode 3 (unpack (read s)))
      (.fork (unpack (read x)) (unpack (read y))) at same
    rw [same]
    exact cons (m := unpack (read mid)) p q

def goal (n : Nat) (s x y : Data) : Formula [] :=
  run n (encode (bits s)) (encode (bits x)) (encode (bits y))

variable {s : Script A} {x y : X}

theorem reflectAt {V : List Ty} {e : Subst V []} {a b c : Code V}
    (inj : Function.Injective state) (sep : Execution.Separates label s)
    (ok : forall d, f n d -> Row step label state d)
    (h : Forces (model f) () e (run n a b c))
    (ha : read (image e a) = bits (s.code label))
    (hb : read (image e b) = bits (state x)) (hc : read (image e c) = bits (state y)) :
    Run step s x y := by
  have stable : Below ((Body.operator (model f) (block n)).step (invariant f step label state))
      (invariant f step label state) := by
    intro w k
    cases k with
    | atSlot j z =>
      cases j with
      | tail _ v => cases v
      | head =>
        induction z using Quotient.inductionOn with
        | _ t => exact closed inj ok t
  have good : Good step label state (unpack (read (image e (pack a b c)))) :=
    (Body.operator (model f) (block n)).inductionRule (invariant f step label state)
      stable () (.atSlot selfSlot (value e (pack a b c))) h
  change Good step label state (.fork (unpack (read (image e a)))
    (.fork (unpack (read (image e b))) (unpack (read (image e c))))) at good
  simp only [ha, hb, hc, ApiEmbedding.roundTrip] at good
  let .intro finish (.intro eq path) := good s x (state y) rfl sep
  rwa [inj eq]

theorem reflect (inj : Function.Injective state) (sep : Execution.Separates label s)
    (ok : forall d, f n d -> Row step label state d)
    (h : Forces (model f) () empty (goal n (s.code label) (state x) (state y))) :
    Run step s x y := by
  apply reflectAt inj sep ok h <;> rw [Horn.image_encode, Horn.read_encode]

end Gnosis.Verifier.Flow.Uniform
