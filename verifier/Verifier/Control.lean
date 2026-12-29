import Libraries.Execution
import Verifier.ProgramEmbedding

/-! Every primitive step is checked at its supplied endpoints. A quoted
SL derivation connects them in the control order required by the source.
The older split presentation is recovered by run_iff. -/
namespace Gnosis.Verifier.Flow
open Gnosis.Libraries.Control
open Gnosis.Libraries.Execution (Connects)
open Gnosis.Libraries

variable {A X : Type}

def Quoted (s : Script A) (p : Path A) : Prop :=
  forall label, ApiEmbedding.quoted theory pathSlot
    (.fork (s.code label) (p.code label))

theorem quoted_iff (s : Script A) (p : Path A) :
    Quoted s p <-> Fits s p :=
  (forall_congr' (fun _ => ApiEmbedding.quoted_iff ..)).trans (exactPath s p)

def Visit (step : A -> X -> X -> Prop) : Path A -> X -> X -> Prop
  | .atom a, x, y => step a x y
  | .pair a b, x, y => exists m, Visit step a x m /\ Visit step b m y
  | .left a, x, y | .right a, x, y => Visit step a x y
  | .stop, x, y => x = y

def Linked (s : Script A) {step : A -> X -> X -> Prop} (p : Execution.Proof step) (x y : X) :=
  forall label state, ApiEmbedding.quoted Execution.theory Execution.runSlot
    (Execution.query (s.code label) (p.code label state) (state x) (state y))

theorem linked_iff (s : Script A) {step : A -> X -> X -> Prop} (p : Execution.Proof step) (x y : X) :
    Linked s p x y <-> Execution.Connects s p x y :=
  (forall_congr' (fun _ => forall_congr' (fun _ => ApiEmbedding.quoted_iff ..))).trans
    (Execution.exact s p x y)

def Run (step : A -> X -> X -> Prop) (s : Script A) (x y : X) : Prop :=
  exists p : Execution.Proof step, Linked s p x y

variable {step : A -> X -> X -> Prop} {s t : Script A} {a : A} {x y z : X}

theorem atom : Run step (.atom a) x y <-> step a x y := by
  simp only [Run, linked_iff]
  constructor
  . intro h
    let .intro p ok := h
    cases p <;> simp [Connects] at ok
    let .intro h1 (.intro h2 h3) := ok
    subst_vars
    assumption
  . intro h
    exact .intro (.atom a x y h) (.intro rfl (.intro rfl rfl))

theorem seq : Run step (.seq s t) x y <-> exists m, Run step s x m /\ Run step t m y := by
  simp only [Run, linked_iff]
  constructor
  . intro h
    let .intro p ok := h
    cases p <;> simp [Connects] at ok
    exact .intro _ (.intro (.intro _ ok.1) (.intro _ ok.2))
  . intro h
    let .intro m (.intro (.intro p left) (.intro q right)) := h
    exact .intro (.pair m p q) (.intro left right)

theorem alt : Run step (.alt s t) x y <-> Run step s x y \/ Run step t x y := by
  simp only [Run, linked_iff]
  constructor
  . intro h
    let .intro p ok := h
    cases p <;> simp [Connects] at ok
    . exact .inl (.intro _ ok)
    . exact .inr (.intro _ ok)
  . intro h
    rcases h with left | right
    . let .intro p ok := left; exact .intro (.left p) ok
    . let .intro p ok := right; exact .intro (.right p) ok

theorem done : Run step (.loop s) x x :=
  .intro .stop ((linked_iff ..).mpr rfl)

theorem more (head : Run step s x y) (tail : Run step (.loop s) y z) :
    Run step (.loop s) x z := by
  simp only [Run, linked_iff] at *
  let .intro a left := head
  let .intro b right := tail
  exact .intro (.pair y a b) (.intro left right)

theorem loopInduction (P : X -> X -> Prop) (nil : forall u, P u u)
    (cons : forall u v w, Run step s u v -> P v w -> P u w)
    (run : Run step (.loop s) x y) : P x y := by
  let .intro p conn := run
  rw [linked_iff] at conn
  clear run
  induction p generalizing x with
  | stop => rw [Connects] at conn; subst x; exact nil _
  | pair m a b _ ih =>
    exact cons x m y (.intro a ((linked_iff ..).mpr conn.1)) (ih conn.2)
  | _ => cases conn

/-- No executions are lost or gained by checking state composition inside SL. -/
theorem run_iff : Run step s x y <-> exists p, Quoted s p /\ Visit step p x y := by
  simp only [Run, linked_iff, quoted_iff]
  constructor
  . intro h
    let .intro p ok := h
    clear h
    induction p generalizing s x y <;> cases s <;> simp [Connects] at ok
    case atom.atom i a b h j =>
      let .intro one (.intro two three) := ok
      subst_vars
      exact .intro (.atom j) (.intro rfl h)
    case pair.seq m a b ih jh l r =>
      let .intro p (.intro hp vp) := ih ok.1
      let .intro q (.intro hq vq) := jh ok.2
      exact .intro (.pair p q) (.intro (.intro hp hq) (.intro m (.intro vp vq)))
    case pair.loop m a b ih jh body =>
      let .intro p (.intro hp vp) := ih ok.1
      let .intro q (.intro hq vq) := jh ok.2
      exact .intro (.pair p q) (.intro (.intro hp hq) (.intro m (.intro vp vq)))
    case left.alt a ih l r =>
      let .intro p (.intro hp vp) := ih ok
      exact .intro (.left p) (.intro hp vp)
    case right.alt a ih l r =>
      let .intro p (.intro hp vp) := ih ok
      exact .intro (.right p) (.intro hp vp)
    case stop.loop => exact .intro .stop (.intro trivial ok)
  . intro h
    let .intro p (.intro ok visit) := h
    clear h
    induction p generalizing s x y <;> cases s <;> simp [Fits] at ok
    case atom.atom i j =>
      subst j; exact .intro (.atom i x y visit) (.intro rfl (.intro rfl rfl))
    case pair.seq a b ih jh l r =>
      let .intro m (.intro one two) := visit
      let .intro p hp := ih ok.1 one
      let .intro q hq := jh ok.2 two
      exact .intro (.pair m p q) (.intro hp hq)
    case pair.loop a b ih jh body =>
      let .intro m (.intro one two) := visit
      let .intro p hp := ih ok.1 one
      let .intro q hq := jh ok.2 two
      exact .intro (.pair m p q) (.intro hp hq)
    case left.alt a ih l r =>
      let .intro p hp := ih ok visit
      exact .intro (.left p) hp
    case right.alt a ih l r =>
      let .intro p hp := ih ok visit
      exact .intro (.right p) hp
    case stop.loop => exact .intro .stop visit

end Gnosis.Verifier.Flow
