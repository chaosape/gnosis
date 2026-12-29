import Verifier.StreamControl
import Language.Equality

/-! Reuse a statement proof across checked changes of sequence grouping.
Each primitive, including its expression and operands, must still match. -/
namespace Gnosis.Verifier.Flow
open Gnosis.Libraries.Control (Script)
variable {A X : Type} {step : A -> X -> X -> Prop}

def append : Script A -> Script A -> Script A
  | .seq a b, t => .seq a (append b t)
  | s, t => .seq s t

def associate : Script A -> Script A
  | .atom op => .atom op
  | .seq s t => append (associate s) (associate t)
  | .alt s t => .alt (associate s) (associate t)
  | .loop s => .loop (associate s)

private theorem appended (s t : Script A) (x y : X) :
    Run step (append s t) x y <-> Run step (.seq s t) x y := by
  induction s generalizing x with
  | seq s u _ ih =>
    rw [append, seq, seq]
    constructor
    . intro h
      let .intro m (.intro a rest) := h
      let .intro n (.intro b c) := seq.mp ((ih m).mp rest)
      exact .intro n (.intro (seq.mpr (.intro m (.intro a b))) c)
    . intro h
      let .intro n (.intro first c) := h
      let .intro m (.intro a b) := seq.mp first
      exact .intro m (.intro a ((ih m).mpr (seq.mpr (.intro n (.intro b c)))))
  | _ => rfl

private theorem loopMap {s t : Script A} {x y : X}
    (transform : forall u v, Run step s u v -> Run step t u v)
    (h : Run step (.loop s) x y) : Run step (.loop t) x y :=
  loopInduction (Run step (.loop t)) (fun _ => done)
    (fun u v _ first rest => more (transform u v first) rest) h

theorem associated (s : Script A) (x y : X) :
    Run step (associate s) x y <-> Run step s x y := by
  induction s generalizing x y with
  | atom => rfl
  | seq a b ih jh => simp only [associate, appended, seq, ih, jh]
  | alt a b ih jh => simp only [associate, alt, ih, jh]
  | loop a ih =>
    exact .intro (loopMap (fun u v => (ih u v).mp)) (loopMap (fun u v => (ih u v).mpr))

end Gnosis.Verifier.Flow

namespace Gnosis.Verifier.Stream
open Gnosis.Language

deriving instance DecidableEq for Instruction
deriving instance DecidableEq for Gnosis.Libraries.Control.Script

def SameControl (s t : Stmt) : Prop := Flow.associate (script s) = Flow.associate (script t)

instance (s t : Stmt) : Decidable (SameControl s t) := by unfold SameControl; infer_instance

theorem Runs.transport {p : Program} {s t : Stmt} {env cs r rest}
    (h : Runs p s env cs r rest) (eq : SameControl s t) : Runs p t env cs r rest := by
  unfold Runs at *
  rw [<- Flow.associated, <- eq, Flow.associated]
  exact h

end Gnosis.Verifier.Stream
