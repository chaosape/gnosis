import Verifier.StreamControl
import Verifier.Obligations

/-! A successful loop test can carry a local assertion. The test
itself, including any calls, still has to run in the quoted semantics. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language
open Gnosis.Libraries.Control (Script)

abbrev Assertion := Expr -> Point -> Prop

def marked (p : Program) (watch : Assertion) (i : Instruction) (x y : Point) :=
  match i with
  | .repeatWhile c => Step p i x y /\ watch c x
  | _ => Step p i x y

def unguarded : Script Instruction -> Bool
  | .atom (.repeatWhile _) | .loop _ => false
  | .atom _ => true
  | .seq l r | .alt l r => unguarded l && unguarded r

variable {p : Program} {watch : Assertion} {s : Script Instruction} {x y : Point}

theorem ordinary (plain : unguarded s = true) (h : Flow.Run (Step p) s x y) :
    Flow.Run (marked p watch) s x y := by
  induction s generalizing x y with
  | atom i =>
    rw [Flow.atom] at h
    apply Flow.atom.mpr
    cases i <;> first | exact h | contradiction
  | loop => contradiction
  | seq l r ih jh =>
    let .intro left right := Bool.and_eq_true_iff.mp plain
    let .intro z (.intro a b) := Flow.seq.mp h
    exact Flow.seq.mpr (.intro z (.intro (ih left a) (jh right b)))
  | alt l r ih jh =>
    let .intro left right := Bool.and_eq_true_iff.mp plain
    exact Flow.alt.mpr ((Flow.alt.mp h).imp (ih left) (jh right))

theorem marked.forget {i : Instruction} (h : marked p watch i x y) : Step p i x y := by
  cases i <;> first | exact h | exact h.1

theorem marked.erase (h : Flow.Run (marked p watch) s x y) : Flow.Run (Step p) s x y := by
  induction s generalizing x y with
  | atom => exact Flow.atom.mpr (forget (Flow.atom.mp h))
  | seq l r ih jh =>
    let .intro z (.intro a b) := Flow.seq.mp h
    exact Flow.seq.mpr (.intro z (.intro (ih a) (jh b)))
  | alt l r ih jh => exact Flow.alt.mpr ((Flow.alt.mp h).imp ih jh)
  | loop b ih =>
    exact Flow.loopInduction (Flow.Run (Step p) (.loop b)) (fun _ => Flow.done)
      (fun _ _ _ head tail => Flow.more (ih head) tail) h

end Gnosis.Verifier.Stream
