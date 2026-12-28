import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.CostEnvironment

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
open Value
variable {S : Signature} {N : List (Ty S.arity)}

/-- Every typed certificate maps candidate environments to candidate
    results. Checking additional side conditions can only restrict this
    domain. The proof is independent of object derivability and the runner. -/
theorem fundamental {m P G} {h : History S N P G} {g c}
    (p : Tree m h g c) (w : Assignment P) {e} (z : Good g w e) :
    (interp c w).mem (eval p.shape e) := by
  induction p generalizing e with
  | id => exact z.1
  | exchange r _ ih => exact ih w (z.exchange r)
  | oneR => exact Candidate.base.neutral
  | @oneL _ _ _ _ c _ ih => exact (interp c w).extra z.1 (ih w z.2)
  | @tensorR _ _ _ _ _ a b p q ih jh =>
    rw [Tree.shape, eval, p.shape_width]
    exact Candidate.both (a := interp a w) (b := interp b w)
      (ih w z.split.1) (jh w z.split.2)
  | @tensorL _ _ _ _ _ _ c _ ih =>
    exact (interp c w).extra z.1.1 (ih w (.intro z.1.2.1 (.intro z.1.2.2 z.2)))
  | @lolliR _ _ _ _ a b p ih =>
    exact Candidate.abstractBody (a := interp a w) (b := interp b w) (continuous_body p.shape e)
      (fun x hx => ih w (.intro hx z))
  | @lolliL _ _ _ _ _ a _ c p q ih jh =>
    rw [Tree.shape, eval, p.shape_width]
    have v := ih w z.2.split.1
    exact (interp c w).extra z.1.1 ((interp c w).extra ((interp a w).finite v)
      (jh w (.intro (z.1.2 _ v) z.2.split.2)))
  | @withR _ _ _ _ a b _ _ ih jh =>
    exact Candidate.both (a := interp a w) (b := interp b w) (ih w z) (jh w z)
  | @withL1 _ _ _ _ _ _ c _ ih =>
    exact (interp c w).extra z.1.1 (ih w (.intro z.1.2.1 z.2))
  | @withL2 _ _ _ _ _ _ c _ ih =>
    exact (interp c w).extra z.1.1 (ih w (.intro z.1.2.2 z.2))
  | @plusR1 _ _ _ _ a b _ ih =>
    exact Candidate.both (a := interp a w) (b := interp b w) (ih w z) (interp b w).neutral
  | @plusR2 _ _ _ _ a b _ ih =>
    exact Candidate.both (a := interp a w) (b := interp b w) (interp a w).neutral (ih w z)
  | @plusL _ _ _ _ _ _ c _ _ ih jh =>
    exact (interp c w).extra z.1.1 ((interp c w).branch (ih w (.intro z.1.2.1 z.2))
      (jh w (.intro z.1.2.2 z.2)))
  | topR => exact z.sum
  | @zeroL _ _ _ _ c => exact total_mem (interp c w) _ _ z.sum
  | @promote _ _ _ _ a _ ih => exact (interp a w).extra (.intro _ unit_bound) (ih w z)
  | derelict _ ih => exact ih w z
  | @weaken _ _ _ _ a c _ ih => exact (interp c w).extra ((interp a w).finite z.1) (ih w z.2)
  | @contract _ _ _ _ a c _ ih =>
    exact (interp c w).extra ((interp a w).finite z.1) (ih w (.intro z.1 z))
  | allR _ ih => exact ih w (z.terms _)
  | allL _ _ ih =>
    apply ih
    rw [Good, Formula.instantiateTerm, subst]
    exact z
  | exR _ _ ih =>
    simpa only [Tree.shape, eval, interp, Formula.instantiateTerm, subst] using ih w z
  | exL _ ih =>
    have v := ih w (.intro z.1 (z.2.terms _))
    rw [subst] at v
    exact v
  | allPredR _ ih => exact fun d => ih _ (z.predicates _ d)
  | allPredL v _ ih =>
    apply ih
    rw [Good, instantiate]
    exact .intro (z.1 (interp v w)) z.2
  | @exPredR _ _ k _ _ a v _ ih =>
    have hv := ih w z
    rw [instantiate] at hv
    exact Candidate.package (f := fun x => interp a (extend k x w)) (interp v w) hv
  | @exPredL _ _ k _ _ a c p ih =>
    apply Candidate.openPackage (f := fun x => interp a (extend k x w)) (b := interp c w)
      z.1 (continuous_body p.shape (skip 1 e))
    intro d x hx
    have v := ih (e := push x (skip 1 e)) _ (.intro hx (z.2.predicates k d))
    rw [rename c (fun i => .there i) w (extend k d w) (fun _ => rfl)] at v
    exact v
  | blockR _ ih => exact ih w z.generic
  | blockL _ ih =>
    have v := ih w z.generic
    rw [subst] at v
    exact v
  | cut p _ ih jh =>
    rw [Tree.shape, eval, p.shape_width]
    exact jh w (.intro (ih w z.split.1) z.split.2)
  | @factR _ _ _ _ f _ _ ih => cases f <;> exact ih w z
  | @factL _ _ _ _ c f _ ih =>
    cases f <;> exact (interp c w).extra z.1 (ih w z.2)
  | @contractFact _ _ _ _ c f _ ih =>
    cases f <;> exact (interp c w).extra z.1 (ih w (.intro z.1 z))
  | @facts _ _ _ fs f _ =>
    have v := z.sum
    rw [List.length_map] at v
    cases f <;> exact v
  | @absurdFacts _ _ _ fs g c _ =>
    have v := z.sum
    rw [List.length_append, List.length_map] at v
    exact total_mem (interp c w) _ _ v
  | @rewrite _ _ _ fs g a b eq _ ih =>
    let .intro l r := z.split
    have v := l.sum
    rw [List.length_map] at r v
    rw [<- Cost.rewrite eq w]
    exact (interp a w).extra v (ih w r)

theorem finite {m P G} {h : History S N P G} {g c}
    (p : Tree m h g c) : FiniteCost (eval p.shape (fun _ => empty)) :=
  (interp c (fun _ => .base)).finite (fundamental p _ (.neutral _ _))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Cost
