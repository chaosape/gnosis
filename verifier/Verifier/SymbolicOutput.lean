import Verifier.SymbolicEffects
import Verifier.OutputTrace

namespace Gnosis.Verifier.Stream.Symbolic.Resource
open Gnosis.Language

private theorem next {e : StreamCall} {cs : Calls} (one : OutputTrace.Good e)
    (tail : OutputTrace.Valid cs) : OutputTrace.Valid (e :: cs) := by
  intro a mem
  cases mem with
  | head => exact one
  | tail _ h => exact tail _ h

private theorem control {st : Stage} {e : Event} {t : Trace} (ok : other st e) (w : World)
    (ih : OutputTrace.Valid (calls w t)) : OutputTrace.Valid (calls w (e :: t)) := by
  unfold other at ok
  split at ok
  all_goals try contradiction
  all_goals apply next _ ih
  all_goals try trivial
  . have valid := of_decide_eq_true ok
    exact valid
  . have h := Bool.and_eq_true _ _ |>.mp ok
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    split at h <;> first | exact h.2 | exact False.elim (Bool.false_ne_true h.1)

theorem Safe.output {cap : Nat} {st : Stage} {t : Trace} (ok : Safe cap st t)
    (w : World) (block : w.segment.filter memory = w.segment) :
    OutputTrace.Guarantee (calls w t) := by
  apply OutputTrace.Valid.guarantee
  induction ok with
  | done => exact fun _ h => nomatch h
  | admitCall valid _ ih => exact control valid w ih
  | new _ ih | refuse _ ih | drop _ _ ih => exact next trivial ih
  | use _ ih =>
    intro e mem
    cases List.mem_append.mp mem with
    | inr h => exact ih _ h
    | inl h =>
      rw [<- block] at h
      have keep := (List.mem_filter.mp h).2
      cases e with
      | mk op args v => cases op <;> first | contradiction | trivial

end Gnosis.Verifier.Stream.Symbolic.Resource
