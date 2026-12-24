import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Maps

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Model
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G}
variable (M : Model S N)

theorem contextTermWeakening (h : History S N P G) s (g : Context S N P G) :
    M.toBase.context (.ordinary s h) (weakenTerm s g) = (M.toBase.termWeakening h s).map (M.toBase.context h g) := by
  induction g with
  | nil => exact (M.toBase.termWeakening h s).unit.symm
  | cons a g ih =>
    change (M.fiber _).mul (M.toBase.interp _ (a.substitute _)) (M.toBase.context _ (weakenTerm s g)) = _
    rw [M.interpTermWeakening, ih]
    exact ((M.toBase.termWeakening h s).mul _ _).symm

theorem contextPredicateWeakening (h : History S N P G) K (g : Context S N P G) :
    M.toBase.context (.predicate K h) (weakenPredicate K g) = (M.toBase.predicateWeakening h K).map (M.toBase.context h g) := by
  induction g with
  | nil => exact (M.toBase.predicateWeakening h K).unit.symm
  | cons a g ih =>
    change (M.fiber _).mul (M.toBase.interp _ (a.rename _)) (M.toBase.context _ (weakenPredicate K g)) = _
    rw [M.interpPredicateWeakening, ih]
    exact ((M.toBase.predicateWeakening h K).mul _ _).symm

theorem contextFreshWeakening (h : History S N P G) s (allowed : List.Mem s N) (g : Context S N P G) :
    M.toBase.context (.fresh s allowed h) (weakenTerm s g) = (M.toBase.freshWeakening h s allowed).map (M.toBase.context h g) := by
  induction g with
  | nil => exact (M.toBase.freshWeakening h s allowed).unit.symm
  | cons a g ih =>
    change (M.fiber _).mul (M.toBase.interp _ (a.substitute _)) (M.toBase.context _ (weakenTerm s g)) = _
    rw [M.interpFreshWeakening, ih]
    exact ((M.toBase.freshWeakening h s allowed).mul _ _).symm

theorem reusable (h : History S N P G) {g : Context S N P G} (r : Reusable g) :
    (M.fiber h).le (M.toBase.context h g) ((M.fiber h).box (M.toBase.context h g)) := by
  induction g with
  | nil => exact (M.fiber h).boxUnit
  | cons a g ih =>
    have head : (M.fiber h).le (M.toBase.interp h a) ((M.fiber h).box (M.toBase.interp h a)) := by
      cases r a (.head _) with
      | inl boxed =>
        let .intro b eq := boxed
        rw [eq]
        exact (M.fiber h).dig _
      | inr pure =>
        let .intro f eq := pure
        rw [eq]
        exact M.factBox h f
    exact (M.fiber h).trans ((M.fiber h).mono head (ih (fun a ha => r a (.tail _ ha)))) ((M.fiber h).boxMul _ _)

theorem allInstance (h : History S N P G) {s} (t : Term S G s) (x : (M.fiber (.ordinary s h)).Carrier) :
    (M.fiber h).le (M.all h s x) ((M.toBase.termInstance h t).map x) := by
  have counit := (M.allAdj h s (M.all h s x) x).mpr ((M.fiber h).refl _)
  simpa only [M.termSection] using (M.toBase.termInstance h t).mono counit

theorem exInstance (h : History S N P G) {s} (t : Term S G s) (x : (M.fiber (.ordinary s h)).Carrier) :
    (M.fiber h).le ((M.toBase.termInstance h t).map x) (M.ex h s x) := by
  have unit := (M.exAdj h s x (M.ex h s x)).mp ((M.fiber h).refl _)
  simpa only [M.termSection] using (M.toBase.termInstance h t).mono unit

theorem allPredicateInstance (h : History S N P G) {K} (v : Formula S N P (K ++ G)) (x : (M.fiber (.predicate K h)).Carrier) :
    (M.fiber h).le (M.allPred h K x) ((M.toBase.predicateInstance h v).map x) := by
  have counit := (M.allPredAdj h K (M.allPred h K x) x).mpr ((M.fiber h).refl _)
  simpa only [M.predicateSection] using (M.toBase.predicateInstance h v).mono counit

theorem exPredicateInstance (h : History S N P G) {K} (v : Formula S N P (K ++ G)) (x : (M.fiber (.predicate K h)).Carrier) :
    (M.fiber h).le ((M.toBase.predicateInstance h v).map x) (M.exPred h K x) := by
  have unit := (M.exPredAdj h K x (M.exPred h K x)).mp ((M.fiber h).refl _)
  simpa only [M.predicateSection] using (M.toBase.predicateInstance h v).mono unit

theorem genericContext (h : History S N P G) s (allowed : List.Mem s N) (g : Context S N P (s :: G)) :
    (M.fiber h).le (M.toBase.context h (g.map (.nabla s allowed)))
      (M.generic h s allowed (M.toBase.context (.fresh s allowed h) g)) := by
  induction g with
  | nil => exact M.genericUnit h s allowed
  | cons a g ih => exact (M.fiber h).trans ((M.fiber h).monoRight _ ih) (M.genericMul h s allowed _ _)

theorem genericBlock (h : History S N P G) s (allowed : List.Mem s N)
    (bodies : Context S N P (s :: G)) (g : Context S N P G) :
    (M.fiber h).le (M.toBase.context h (bodies.map (.nabla s allowed) ++ g))
      (M.generic h s allowed (M.toBase.context (.fresh s allowed h) (bodies ++ weakenTerm s g))) := by
  rw [M.toBase.append, M.toBase.append, M.contextFreshWeakening]
  exact (M.fiber h).trans ((M.fiber h).monoLeft (M.genericContext h s allowed bodies) _) (M.genericOutside h s allowed _ _)

theorem factCopy (h : History S N P G) f :
    (M.fiber h).le (M.toBase.interp h (.fact f))
      ((M.fiber h).mul (M.toBase.interp h (.fact f)) (M.toBase.interp h (.fact f))) :=
  (M.fiber h).trans (M.factBox h f) ((M.fiber h).trans ((M.fiber h).copy _)
    ((M.fiber h).mono ((M.fiber h).unbox _) ((M.fiber h).unbox _)))

/-- Pure equational congruence on arbitrary algebra elements specializes to
    every syntactic formula instance through its freely assigned parameters. -/
theorem formulaCongruence {Q H} (h : History S N P G) fs (a : Formula S N Q H)
    (sigma tau : Substitution S H G) (labels : Replacement S N Q P G)
    (equal : forall {s} (v : Var H s), Equational.Entails h.terms fs (.equal (sigma v) (tau v))) :
    (M.fiber h).le ((M.fiber h).mul (M.toBase.context h (fs.map Formula.fact))
      (M.toBase.interp h ((a.substitute sigma).replace labels)))
      (M.toBase.interp h ((a.substitute tau).replace labels)) := by
  have p := M.congruence (parameterAction h sigma labels) (parameterAction h tau labels) fs rfl equal
    (M.toBase.interp (parameters H Q) a)
  rw [<- M.naturality, <- M.naturality] at p
  exact p

/-- Beta/eta-convertible term maps with identical predicate captures induce
    the same reindexing on every element, not only interpreted formulas. -/
theorem conversion {Q H} {h : History S N P G} {k : History S N Q H} (m n : Action h k)
    (same : @Eq (Replacement S N P Q H) m.predicates n.predicates)
    (eq : forall {s} (v : Var G s), Convert (m.terms v) (n.terms v)) (x : (M.fiber h).Carrier) :
    (M.reindex m).map x = (M.reindex n).map x := by
  have forward := M.congruence m n [] same (fun v => .convert (eq v)) x
  have backward := M.congruence n m [] same.symm (fun v => .convert (.symm (eq v))) x
  simp only [List.map_nil, Base.context, (M.fiber k).leftId] at forward backward
  exact (M.fiber k).antisymm forward backward

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Model
