import Lucifer.HigherOrder.Nominal.Equational.Theory

namespace Lucifer.HigherOrder.Nominal.Equational
variable {S : Signature} {N G H : List (Ty S.arity)}

theorem Entails.application {A B} {hist : Scoped.History S N G} {E : List (Fact S N G)}
    {f g : Term S G (.arrow A B)} {x y : Term S G A}
    (functions : Entails hist E (.equal f g)) (arguments : Entails hist E (.equal x y)) :
    Entails hist E (.equal (.app f x) (.app g y)) := by
  have left := Entails.congr (.app (.var .here) (HigherOrder.weaken (.arrow A B) x)) functions
  have right := Entails.congr (.app (HigherOrder.weaken A g) (.var .here)) arguments
  have weakenInst {C D} (t : Term S G C) (v : Term S G D) :
      subst (Substitution.single v) (HigherOrder.weaken D t) = t := HigherOrder.instantiateWeaken t v
  simp only [instantiate, subst, Substitution.single, weakenInst] at left right
  exact .trans left right

/-- Abstracting the first source variable and then supplying its substitution
    image recovers the simultaneous substitution, without a closed inhabitant. -/
theorem instantiateTail {A B} (sigma : Substitution S (A :: G) H) (t : Term S (A :: G) B) :
    instantiate (subst (Substitution.lift A (fun v => sigma (.there v))) t) (sigma .here) = subst sigma t := by
  rw [instantiate, substComposition]
  apply congrArg (fun sub : Substitution S (A :: G) H => subst sub t)
  funext C v
  cases v with
  | here => rfl
  | there v => exact HigherOrder.instantiateWeaken (sigma (.there v)) (sigma .here)

/-- Term-context congruence entails simultaneous substitution congruence,
    including under lambda binders. The induction abstracts the source
    context one variable at a time; side facts stay in the target world. -/
theorem Entails.termSubstitution {s} {hist : Scoped.History S N H} {E : List (Fact S N H)}
    (sigma tau : Substitution S G H) (t : Term S G s)
    (related : forall {A} (v : Var G A), Entails hist E (.equal (sigma v) (tau v))) :
    Entails hist E (.equal (subst sigma t) (subst tau t)) := by
  induction G generalizing s with
  | nil =>
    have same : @sigma = @tau := by funext A v; cases v
    rw [same]
    exact .refl _
  | cons A G ih =>
    have functions := ih (fun v => sigma (.there v)) (fun v => tau (.there v)) (.lam t)
      (fun v => related (.there v))
    have applications := functions.application (related .here)
    have left : Convert (.app (subst (fun v => sigma (.there v)) (.lam t)) (sigma .here)) (subst sigma t) := by
      have beta := Convert.beta (subst (Substitution.lift A (fun v => sigma (.there v))) t) (sigma .here)
      rw [instantiateTail] at beta
      exact beta
    have right : Convert (.app (subst (fun v => tau (.there v)) (.lam t)) (tau .here)) (subst tau t) := by
      have beta := Convert.beta (subst (Substitution.lift A (fun v => tau (.there v))) t) (tau .here)
      rw [instantiateTail] at beta
      exact beta
    exact .trans (.convert left.symm) (.trans applications (.convert right))

end Lucifer.HigherOrder.Nominal.Equational
