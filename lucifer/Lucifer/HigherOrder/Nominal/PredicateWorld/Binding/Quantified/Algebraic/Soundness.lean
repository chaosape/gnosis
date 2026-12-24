import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.SemanticLaws

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
variable {S : Signature} {N : List (Ty S.arity)}

/-- Soundness uses only the independently stated algebraic laws. In particular,
    it imports neither the canonical model nor any cut-elimination theorem. -/
theorem soundness {mode P G} {h : History S N P G} {g c} (p : Derives mode h g c) : Valid h g c := by
  intro M
  unfold Base.Valid
  induction p with
  | id => rw [M.toBase.singleton]; exact (M.fiber _).refl _
  | exchange perm _ ih => rw [<- M.toBase.perm _ perm]; exact ih
  | @oneR P G h => rw [Base.context, Base.interp, M.one]; exact (M.fiber h).refl _
  | @oneL P G h g c _ ih => simpa only [Base.context, Base.interp, M.one, (M.fiber h).leftId] using ih
  | tensorR _ _ ih jh => rw [M.toBase.append]; exact (M.fiber _).mono ih jh
  | @tensorL P G h g a b c _ ih =>
    simpa only [Base.context, Base.interp, (M.fiber h).assoc] using ih
  | lolliR _ ih => exact ((M.fiber _).residual _ _ _).mp ih
  | @lolliL P G h v d a b c _ _ ih jh =>
    let L := M.fiber h
    change L.le (L.mul (M.toBase.interp h (.lolli a b)) (M.toBase.context h (v ++ d))) (M.toBase.interp h c)
    rw [M.toBase.append, <- L.assoc, L.comm (M.toBase.interp h (.lolli a b))]
    exact L.trans (L.monoLeft (L.trans (L.monoLeft ih _) (L.evalHom _ _)) _) jh
  | withR _ _ ih jh => exact ((M.fiber _).glb _ _ _).mpr (.intro ih jh)
  | @withL1 P G h g a b c _ ih =>
    let L := M.fiber h
    exact L.trans (L.monoLeft (((L.glb _ (M.toBase.interp h a) (M.toBase.interp h b)).mp (L.refl _)).1) _) ih
  | @withL2 P G h g a b c _ ih =>
    let L := M.fiber h
    exact L.trans (L.monoLeft (((L.glb _ (M.toBase.interp h a) (M.toBase.interp h b)).mp (L.refl _)).2) _) ih
  | @plusR1 P G h g a b _ ih =>
    let L := M.fiber h
    exact L.trans ih (((L.lub (M.toBase.interp h a) (M.toBase.interp h b) _).mp (L.refl _)).1)
  | @plusR2 P G h g a b _ ih =>
    let L := M.fiber h
    exact L.trans ih (((L.lub (M.toBase.interp h a) (M.toBase.interp h b) _).mp (L.refl _)).2)
  | @plusL P G h g a b c _ _ ih jh =>
    let L := M.fiber h
    rw [Base.context, L.comm, L.residual]
    apply (L.lub _ _ _).mpr
    rw [Base.context, L.comm, L.residual] at ih jh
    exact .intro ih jh
  | topR => rw [Base.interp, M.top]; exact (M.fiber _).leTop _
  | @zeroL P G h g c =>
    rw [Base.context, Base.interp, M.zero, (M.fiber h).comm, (M.fiber h).residual]
    exact (M.fiber h).botLe _
  | promote reuse _ ih => exact (M.fiber _).trans (M.reusable _ reuse) ((M.fiber _).boxMono ih)
  | derelict _ ih => exact (M.fiber _).trans ((M.fiber _).monoLeft ((M.fiber _).unbox _) _) ih
  | @weaken P G h g a c _ ih =>
    apply (M.fiber h).trans ((M.fiber h).monoLeft ((M.fiber h).drop _) _)
    rw [(M.fiber h).leftId]
    exact ih
  | @contract P G h g a c _ ih =>
    apply (M.fiber h).trans ((M.fiber h).monoLeft ((M.fiber h).copy _) _)
    rw [(M.fiber h).assoc]
    exact ih
  | allR _ ih => apply (M.allAdj _ _ _ _).mp; rwa [<- M.contextTermWeakening]
  | @allL P G s h g a c t _ ih =>
    apply (M.fiber h).trans ((M.fiber h).monoLeft (M.allInstance h t (M.toBase.interp (.ordinary s h) a)) _)
    simpa only [Base.context, M.interpTermInstance] using ih
  | @exR P G s h g a t _ ih =>
    apply (M.fiber h).trans _ (M.exInstance h t (M.toBase.interp (.ordinary s h) a))
    simpa only [M.interpTermInstance] using ih
  | @exL P G s h g a c _ ih =>
    let L := M.fiber h
    rw [Base.context, L.comm, L.residual]
    apply (M.exAdj h s _ _).mpr
    rw [(M.toBase.termWeakening h s).hom, <- M.contextTermWeakening]
    rw [Base.context, (M.fiber (.ordinary s h)).comm, (M.fiber (.ordinary s h)).residual] at ih
    simpa only [M.interpTermWeakening] using ih
  | allPredR _ ih => apply (M.allPredAdj _ _ _ _).mp; rwa [<- M.contextPredicateWeakening]
  | @allPredL P G K h g a c v _ ih =>
    apply (M.fiber h).trans ((M.fiber h).monoLeft (M.allPredicateInstance h v (M.toBase.interp (.predicate K h) a)) _)
    simpa only [Base.context, M.interpPredicateInstance] using ih
  | @exPredR P G K h g a v _ ih =>
    apply (M.fiber h).trans _ (M.exPredicateInstance h v (M.toBase.interp (.predicate K h) a))
    simpa only [M.interpPredicateInstance] using ih
  | @exPredL P G K h g a c _ ih =>
    let L := M.fiber h
    rw [Base.context, L.comm, L.residual]
    apply (M.exPredAdj h K _ _).mpr
    rw [(M.toBase.predicateWeakening h K).hom, <- M.contextPredicateWeakening]
    rw [Base.context, (M.fiber (.predicate K h)).comm, (M.fiber (.predicate K h)).residual] at ih
    simpa only [M.interpPredicateWeakening] using ih
  | blockR _ ih => exact (M.fiber _).trans (M.genericBlock _ _ _ _ _) (M.genericMono _ _ _ ih)
  | @blockL P G s allowed h bodies g c _ ih =>
    apply (M.fiber h).trans (M.genericBlock h s allowed bodies g)
    apply (M.fiber h).trans (M.genericMono h s allowed ih)
    rw [M.interpFreshWeakening]
    exact M.genericCounit h s allowed _
  | cut _ _ _ ih jh => rw [M.toBase.append]; exact (M.fiber _).trans ((M.fiber _).monoLeft ih _) jh
  | @factR P G h g f fact _ ih =>
    rw [Base.interp, M.one] at ih
    exact (M.fiber h).trans ih (M.facts h [] f fact)
  | @factL P G h g c f _ ih =>
    apply (M.fiber h).trans ((M.fiber h).monoLeft (M.factDrop h f) _)
    rw [(M.fiber h).leftId]
    exact ih
  | @contractFact P G h g c f _ ih =>
    apply (M.fiber h).trans ((M.fiber h).monoLeft (M.factCopy h f) _)
    rw [(M.fiber h).assoc]
    exact ih
  | facts fact => exact M.facts _ _ _ fact
  | @absurdFacts P G h fs g c bad =>
    rw [M.toBase.append, (M.fiber h).comm, (M.fiber h).residual]
    exact (M.fiber h).trans (M.inconsistent h fs bad) ((M.fiber h).botLe _)
  | @rewrite P G h fs g a b eq _ ih =>
    rw [M.toBase.append]
    cases eq with
    | substitute body sigma tau labels equal =>
      exact (M.fiber h).trans ((M.fiber h).monoRight _ ih) (M.formulaCongruence h fs body sigma tau labels equal)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
