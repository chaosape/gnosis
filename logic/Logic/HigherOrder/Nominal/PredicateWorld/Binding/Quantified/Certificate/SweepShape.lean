import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.ConsumerShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CutEvaluation

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- No formulas, proof witnesses or histories are inspected by this
    projection of the runner. Only its agreement on accepted trees matters. -/
def Skeleton.sweep : Skeleton -> Skeleton
  | .id => .id
  | .exchange z p => .exchange z p.sweep
  | .oneR => .oneR
  | .oneL p => .oneL p.sweep
  | .tensorR p q => .tensorR p.sweep q.sweep
  | .tensorL p => .tensorL p.sweep
  | .lolliR p => .lolliR p.sweep
  | .lolliL p q => .lolliL p.sweep q.sweep
  | .withR p q => .withR p.sweep q.sweep
  | .withL1 p => .withL1 p.sweep
  | .withL2 p => .withL2 p.sweep
  | .plusR1 p => .plusR1 p.sweep
  | .plusR2 p => .plusR2 p.sweep
  | .plusL p q => .plusL p.sweep q.sweep
  | .topR z => .topR z
  | .zeroL z => .zeroL z
  | .promote z p => .promote z p.sweep
  | .derelict p => .derelict p.sweep
  | .weaken p => .weaken p.sweep
  | .contract p => .contract p.sweep
  | .allR p => .allR p.sweep
  | .allL p => .allL p.sweep
  | .exR p => .exR p.sweep
  | .exL p => .exL p.sweep
  | .allPredR p => .allPredR p.sweep
  | .allPredL p => .allPredL p.sweep
  | .exPredR p => .exPredR p.sweep
  | .exPredL p => .exPredL p.sweep
  | .blockR z p => .blockR z p.sweep
  | .blockL z p => .blockL z p.sweep
  | .cut p q =>
    if p.active then .cut p.sweep q
    else if q.active then .cut p q.sweep
    else match p with
      | .id => q
      | _ => consume p q 0
  | .factR p => .factR p.sweep
  | .factL p => .factL p.sweep
  | .contractFact p => .contractFact p.sweep
  | .facts z => .facts z
  | .absurdFacts z w => .absurdFacts z w
  | .rewrite z p => .rewrite z p.sweep

variable {P G} {h : History S N P G}

set_option maxHeartbeats 1000000 in
theorem Tree.shape_sweepCut {g d a c} (p : Tree .full h g a) (q : Tree .full h (a :: d) c)
    (hp : p.check = true) (hq : q.check = true)
    (left : p.sweep.val.shape = p.shape.sweep) (right : q.sweep.val.shape = q.shape.sweep) :
    (Tree.cut p q).sweep.val.shape = (p.shape.cut q.shape).sweep := by
  rw [Skeleton.sweep.eq_def]
  simp only [Tree.shape_active]
  cases fp : p.hasCut with
  | true =>
    rw [Tree.sweep, dite_eq_left fp, ite_eq_left rfl]
    exact congrArg (fun t => Skeleton.cut t q.shape) left
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases fq : q.hasCut with
    | true =>
      simp only [Tree.sweep, fp, fq, Bool.false_eq_true, dite_false, dite_true, ite_true]
      exact congrArg (Skeleton.cut p.shape) right
    | false =>
      simp only [Tree.sweep, fp, fq, Bool.false_eq_true, dite_false, ite_false]
      cases p
      case id => rfl
      all_goals exact Tree.shape_consumerCut _ q .head hp hq fp fq

theorem Tree.shape_sweep {g c} (p : Tree .full h g c) (ok : p.check = true) :
    p.sweep.val.shape = p.shape.sweep := by
  induction p with
  | id => rfl
  | exchange _ p ih => exact congrArg (Skeleton.exchange _) (ih ok)
  | oneR => rfl
  | oneL p ih => exact congrArg Skeleton.oneL (ih ok)
  | tensorR p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Skeleton.binary .tensorR (ih ok.1) (jh ok.2)
  | tensorL p ih => exact congrArg Skeleton.tensorL (ih ok)
  | lolliR p ih => exact congrArg Skeleton.lolliR (ih ok)
  | lolliL p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Skeleton.binary .lolliL (ih ok.1) (jh ok.2)
  | withR p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Skeleton.binary .withR (ih ok.1) (jh ok.2)
  | withL1 p ih => exact congrArg Skeleton.withL1 (ih ok)
  | withL2 p ih => exact congrArg Skeleton.withL2 (ih ok)
  | plusR1 p ih => exact congrArg Skeleton.plusR1 (ih ok)
  | plusR2 p ih => exact congrArg Skeleton.plusR2 (ih ok)
  | plusL p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact Skeleton.binary .plusL (ih ok.1) (jh ok.2)
  | topR => rfl
  | zeroL => rfl
  | promote p ih => exact congrArg (Skeleton.promote _) (ih (Bool.and_eq_true_iff.mp ok).2)
  | derelict p ih => exact congrArg Skeleton.derelict (ih ok)
  | weaken p ih => exact congrArg Skeleton.weaken (ih ok)
  | contract p ih => exact congrArg Skeleton.contract (ih ok)
  | allR p ih => exact congrArg Skeleton.allR (ih ok)
  | allL _ p ih => exact congrArg Skeleton.allL (ih ok)
  | exR _ p ih => exact congrArg Skeleton.exR (ih ok)
  | exL p ih => exact congrArg Skeleton.exL (ih ok)
  | allPredR p ih => exact congrArg Skeleton.allPredR (ih ok)
  | allPredL _ p ih => exact congrArg Skeleton.allPredL (ih ok)
  | exPredR _ p ih => exact congrArg Skeleton.exPredR (ih ok)
  | exPredL p ih => exact congrArg Skeleton.exPredL (ih ok)
  | blockR p ih => exact congrArg (Skeleton.blockR _) (ih ok)
  | blockL p ih => exact congrArg (Skeleton.blockL _) (ih ok)
  | cut p q ih jh =>
    simp only [Tree.check, Bool.and_eq_true, fullMode, Bool.true_and] at ok
    exact Tree.shape_sweepCut p q ok.1 ok.2 (ih ok.1) (jh ok.2)
  | factR _ p ih => exact congrArg Skeleton.factR (ih (Bool.and_eq_true_iff.mp ok).2)
  | factL _ p ih => exact congrArg Skeleton.factL (ih ok)
  | contractFact _ p ih => exact congrArg Skeleton.contractFact (ih ok)
  | facts _ => rfl
  | absurdFacts _ => rfl
  | rewrite _ p ih => exact congrArg (Skeleton.rewrite _) (ih (Bool.and_eq_true_iff.mp ok).2)

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
