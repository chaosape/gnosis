import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CaptureSubstitution
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.RemainingCuts

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
open Skeleton
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

/-- A cut-free pair of any types can be tested using an open proof of one.
    The extra function consumes the original result. Disjunction forces the
    reducer to place the original cut in its left premise after one action. -/
theorem cutTerminates_of_unitIdentity
    (unit : GeneratorValid (Candidates.terminatingCandidate h)
      (.id : Tree .full h [.fixed .one] (.fixed .one))) {g d a c}
    (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (ap : p.check = true) (aq : q.check = true) (fp : p.hasCut = false) (fq : q.hasCut = false) :
    Terminates (.cut p q) := by
  let u : Formula S N P G := .fixed .one
  let v := Tree.plusR1 (B := a) p
  let branches := Tree.plusL q q
  let consumer := Tree.lolliL branches (.id : Tree .full h [u] u)
  let mark : Focus (.plus a a) (.lolli c u :: (.plus a a :: d) ++ []) (.lolli c u :: (d ++ [])) := .tail .head
  have accept : consumer.check = true := by simp [consumer, branches, Tree.check, aq]
  have free : consumer.hasCut = false := by simp [consumer, branches, Tree.hasCut, fq]
  have good : GeneratorValid (Candidates.terminatingCandidate h) consumer := by
    intro _ s ok gs
    exact (generatorValid_identity_iff _ u).mp unit consumer (.intro accept (terminatesOfCutFree _ free))
      (.linear _ rfl) s ok gs
  have vm : (Candidates.terminatingCandidate h (.plus a a)).predicate v := .intro ap (terminatesOfCutFree _ fp)
  let result := (v.consumerCut consumer mark).tree
  have member : (Candidates.terminatingCandidate h u).predicate result :=
    good.focused v mark vm (.linear _ rfl) fp free (by intro eq; cases eq) .empty trivial trivial
  let .intro z ez := result.evaluates_of_terminates member.1 member.2
  have positive : 0 < branches.shape.width := by rw [Tree.shape_width]; simp
  have form : result.shape = .exchange (.reverse (.front v.shape.width)) (.lolliL (.cut p.shape q.shape) .id) := by
    rw [show result.shape = v.shape.consume consumer.shape mark.index from
      Tree.shape_consumerCut v consumer mark ap accept fp free]
    change consume v.shape (.lolliL branches.shape .id) (0 + 1) = _
    rw [consume.eq_def]
    simp only [positive, ite_true]
    rfl
  rw [form] at ez
  let .intro _ (.intro inner _) := ez.1.exchange_inv
  have op : SweepPair Skeleton.lolliL := .mk (fun _ _ => rfl) (fun _ _ => rfl)
  let .intro _ (.intro _ (.intro run _)) := op.invert inner
  exact (Tree.cut p q).terminates_of_evaluates (Bool.and_eq_true_iff.mpr (.intro ap aq)) run

/-- At the candidate of accepted terminating proofs, contextual validity of
    identity at the single formula one in every history is already equivalent
    to accessibility of the entire evaluator. -/
theorem acceptedAccessible_iff_unitIdentity :
    (forall {P G} {h : History S N P G} {g a} (p : Tree .full h g a),
      p.check = true -> Acc Next p) <->
    forall {P G} (h : History S N P G), GeneratorValid (Candidates.terminatingCandidate h)
      (.id : Tree .full h [.fixed .one] (.fixed .one)) := by
  constructor
  . intro all _ _ h _ s good _
    have ok := s.accepts (good.accepted s) (.id : Tree .full h [.fixed .one] (.fixed .one)) rfl
    exact .intro ok (accessibleTerminates _ (all _ ok))
  . intro unit
    apply acceptedAccessible_iff_remainingCuts.mpr
    intro _ _ h _ _ _ _ p q ap aq fp fq _ _ _
    exact cutTerminates_of_unitIdentity (unit h) p q ap aq fp fq

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Contextual
