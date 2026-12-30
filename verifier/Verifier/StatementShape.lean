import Verifier.StatementAgreement
import Verifier.StreamRefinement

/-! Regrouping sequences preserves the hypotheses of the interpreter
converse. A tail return can cross scope exits but cannot bypass an
instruction or occur in a loop body. -/
namespace Gnosis.Verifier.Stream.Fragment
open Gnosis.Language
open Gnosis.Libraries.Control (Script)
open Flow (append associate)

private def exitsOnly : Script Instruction -> Bool
  | .atom .leave => true
  | .seq s t => exitsOnly s && exitsOnly t
  | _ => false

private def allowed (tail : Bool) : Instruction -> Prop
  | .leave | .inside _ | .resume _ => True
  | .missing => False
  | .enter _ a b f => StreamOnly a /\ StreamOnly b /\ Fragment true f
  | .ret e => StreamOnly e /\ tail = true
  | .exit c after => StreamOnly c /\ after = .discard .unit
  | .assign _ e | .discard e | .bind _ e | .slot _ _ e
  | .branch e _ | .repeatWhile e => StreamOnly e

private def permits (tail : Bool) : Script Instruction -> Prop
  | .atom i => allowed tail i
  | .seq s t => permits (exitsOnly t && tail) s /\ permits tail t
  | .alt s t => permits tail s /\ permits tail t
  | .loop s => permits false s

@[simp] private theorem permitsNested (s : Script Instruction) (tail : Bool) :
    permits tail (nested s) := by
  induction s generalizing tail <;> simp only [nested, permits, allowed, *, and_self]

private theorem starts (s : Stmt) : exitsOnly (script s) = false := by
  induction s <;> simp_all [script, exitsOnly]

private theorem shape (s : Stmt) (tail : Bool) : permits tail (script s) <-> Fragment tail s := by
  induction s generalizing tail <;>
    simp [Fragment, script, permits, exitsOnly, allowed, starts, *, and_assoc]
  all_goals grind

private theorem exitsAppend (s t : Script Instruction) :
    exitsOnly (append s t) = (exitsOnly s && exitsOnly t) := by
  induction s with
  | seq a b _ ih => simp only [append, exitsOnly, ih, Bool.and_assoc]
  | _ => rfl

private theorem exitsAssociate (s : Script Instruction) :
    exitsOnly (associate s) = exitsOnly s := by
  induction s with
  | seq a b ih jh => simp only [associate, exitsAppend, exitsOnly, ih, jh]
  | _ => rfl

private theorem permitsAppend (s t : Script Instruction) (tail : Bool) :
    permits tail (append s t) <-> permits tail (.seq s t) := by
  induction s with
  | seq a b _ ih => simp only [append, permits, exitsAppend, ih, Bool.and_assoc, and_assoc]
  | _ => rfl

private theorem permitsAssociate (s : Script Instruction) (tail : Bool) :
    permits tail (associate s) <-> permits tail s := by
  induction s generalizing tail with
  | atom => rfl
  | seq a b ih jh => simp only [associate, permitsAppend, permits, exitsAssociate, ih, jh]
  | alt a b ih jh => simp only [associate, permits, ih, jh]
  | loop a ih => exact ih false

theorem transport {s t : Stmt} {tail : Bool} (h : Fragment tail s) (same : SameControl s t) :
    Fragment tail t := by
  unfold SameControl at same
  rw [<- shape, <- permitsAssociate, <- same, permitsAssociate, shape]
  exact h

end Gnosis.Verifier.Stream.Fragment
