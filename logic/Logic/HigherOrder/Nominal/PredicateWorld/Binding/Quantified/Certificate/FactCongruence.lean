import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Facts

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- Executable application congruence built from unary term contexts. -/
def FactTree.application {G A B} {hist : Scoped.History S N G} {fs}
    {f g : Term S G (.arrow A B)} {x y : Term S G A}
    (functions : FactTree hist fs (.equal f g)) (arguments : FactTree hist fs (.equal x y)) :
    {out : FactTree hist fs (.equal (.app f x) (.app g y)) //
      functions.check = true -> arguments.check = true -> out.check = true} := by
  have weakenInst {C D} (t : Term S G C) (v : Term S G D) :
      subst (Substitution.single v) (weaken D t) = t := instantiateWeaken t v
  have left : {out : FactTree hist fs (.equal
      (instantiate (.app (.var .here) (weaken (.arrow A B) x)) f)
      (instantiate (.app (.var .here) (weaken (.arrow A B) x)) g)) //
      functions.check = true -> out.check = true} :=
    .mk (.congr _ functions) (fun ok => ok)
  have right : {out : FactTree hist fs (.equal
      (instantiate (.app (weaken A g) (.var .here)) x)
      (instantiate (.app (weaken A g) (.var .here)) y)) //
      arguments.check = true -> out.check = true} :=
    .mk (.congr _ arguments) (fun ok => ok)
  have l : instantiate (.app (.var .here) (weaken (.arrow A B) x)) f = .app f x := by
    simp only [instantiate, subst, Substitution.single, weakenInst]
  have r : instantiate (.app (.var .here) (weaken (.arrow A B) x)) g = .app g x := by
    simp only [instantiate, subst, Substitution.single, weakenInst]
  have u : instantiate (.app (weaken A g) (.var .here)) x = .app g x := by
    simp only [instantiate, subst, Substitution.single, weakenInst]
  have v : instantiate (.app (weaken A g) (.var .here)) y = .app g y := by
    simp only [instantiate, subst, Substitution.single, weakenInst]
  rw [l, r] at left
  rw [u, v] at right
  exact .mk (.trans left.val right.val) (fun hp hq =>
    Bool.and_eq_true_iff.mpr (.intro (left.property hp) (right.property hq)))

/-- Finite substitution congruence computes certificates by abstracting the
    source variables. No entailment proof or choice of proof data is used. -/
def FactTree.termSubstitution {G H s} {hist : Scoped.History S N H} {fs} (ok : Bool)
    (sigma tau : Substitution S G H) (t : Term S G s)
    (related : {A : Ty S.arity} -> (v : Var G A) -> FactTree hist fs (.equal (sigma v) (tau v)))
    (valid : ok = true -> forall {A} (v : Var G A), (related v).check = true) :
    {out : FactTree hist fs (.equal (subst sigma t) (subst tau t)) // ok = true -> out.check = true} := by
  match G with
  | [] =>
    have same : @sigma = @tau := by funext A v; cases v
    cases same
    exact .mk (.convert _ _) (fun _ => (checkBetaEta_iff _ _).mpr (.refl _))
  | A :: G =>
    let functions := FactTree.termSubstitution ok (fun v => sigma (.there v))
      (fun v => tau (.there v)) (.lam t) (fun v => related (.there v))
      (fun accepted {_} v => valid accepted (.there v))
    let applications := functions.val.application (related .here)
    have left : Convert (.app (subst (fun v => sigma (.there v)) (.lam t)) (sigma .here)) (subst sigma t) := by
      have beta := Convert.beta (subst (Substitution.lift A (fun v => sigma (.there v))) t) (sigma .here)
      rw [Equational.instantiateTail] at beta
      exact beta
    have right : Convert (.app (subst (fun v => tau (.there v)) (.lam t)) (tau .here)) (subst tau t) := by
      have beta := Convert.beta (subst (Substitution.lift A (fun v => tau (.there v))) t) (tau .here)
      rw [Equational.instantiateTail] at beta
      exact beta
    refine .mk (.trans (.convert _ _) (.trans applications.val (.convert _ _))) ?_
    intro accepted
    exact Bool.and_eq_true_iff.mpr (.intro ((checkBetaEta_iff _ _).mpr left.symm)
      (Bool.and_eq_true_iff.mpr (.intro (applications.property (functions.property accepted) (valid accepted .here))
        ((checkBetaEta_iff _ _).mpr right))))
termination_by structural G

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
