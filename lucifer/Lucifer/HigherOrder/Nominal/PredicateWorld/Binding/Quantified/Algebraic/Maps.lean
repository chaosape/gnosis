import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic.Model

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
open Lucifer.HigherOrder.Quantified (weakeningSubstitution liftSubstitution composeSubstitution identitySubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G s K}

theorem termWeakeningApply (h : History S N P G) (s : Ty S.arity) (a : Formula S N P G) :
    (Action.ofMap (.dropOrdinary h s)).apply a = a.substitute (weakeningSubstitution s) :=
  Formula.replaceIdentity _

theorem predicateWeakeningApply (h : History S N P G) (K : List (Ty S.arity)) (a : Formula S N P G) :
    (Action.ofMap (.dropPredicate h K)).apply a = a.rename (fun i => .there i) := by
  change (a.substitute (identitySubstitution G)).replace (Replacement.rename (fun i => .there i) (Replacement.identity P G)) = _
  rw [Formula.substituteIdentity, <- Formula.replaceRename, Formula.replaceIdentity]

theorem termInstanceApply (h : History S N P G) (a : Formula S N P (s :: G)) (t : Term S G s) :
    (Action.ofMap (.assignTerm t (.identity h))).apply a = a.instantiateTerm t :=
  Formula.replaceIdentity _

theorem predicateInstanceApply (h : History S N P G) (a : Formula S N (K :: P) G) (v : Formula S N P (K ++ G)) :
    (Action.ofMap (.assignPredicate v (.identity h))).apply a = a.instantiatePredicate v := by
  change (a.substitute (identitySubstitution G)).replace (Replacement.single v) = _
  rw [Formula.substituteIdentity]
  rfl

theorem termEigen (a : Formula S N P (s :: G)) :
    (a.substitute (liftSubstitution s (weakeningSubstitution s))).instantiateTerm (.var .here) = a := by
  rw [Formula.instantiateTerm, Formula.substituteComposition]
  have eq : @Eq (Substitution S (s :: G) (s :: G))
      (composeSubstitution (liftSubstitution s (weakeningSubstitution s)) (Substitution.single (.var .here)))
      (identitySubstitution (s :: G)) := by
    funext t v
    cases v <;> rfl
  rw [eq, Formula.substituteIdentity]

theorem predicateEigen (a : Formula S N (K :: P) G) :
    (a.rename (liftRenaming K (fun i => .there i))).instantiatePredicate (.pred .here (formalArguments K G)) = a := by
  rw [Formula.instantiatePredicate, Formula.renameReplace]
  have eq : @Eq (Replacement S N (K :: P) (K :: P) G)
      (Replacement.precompose (liftRenaming K (fun i => .there i)) (Replacement.single (.pred .here (formalArguments K G))))
      (Replacement.identity (K :: P) G) := by
    funext J i
    cases i <;> rfl
  rw [eq, Formula.replaceIdentity]

namespace Model
variable (M : Model S N)

theorem interpTermWeakening (h : History S N P G) (s : Ty S.arity) (a : Formula S N P G) :
    M.toBase.interp (.ordinary s h) (a.substitute (weakeningSubstitution s)) =
      (M.toBase.termWeakening h s).map (M.toBase.interp h a) := by
  rw [<- termWeakeningApply h s a]
  exact M.naturality _ _

theorem interpPredicateWeakening (h : History S N P G) (K : List (Ty S.arity)) (a : Formula S N P G) :
    M.toBase.interp (.predicate K h) (a.rename (fun i => .there i)) =
      (M.toBase.predicateWeakening h K).map (M.toBase.interp h a) := by
  rw [<- predicateWeakeningApply h K a]
  exact M.naturality _ _

theorem interpFreshWeakening (h : History S N P G) (s : Ty S.arity) (allowed : List.Mem s N) (a : Formula S N P G) :
    M.toBase.interp (.fresh s allowed h) (a.substitute (weakeningSubstitution s)) =
      (M.toBase.freshWeakening h s allowed).map (M.toBase.interp h a) := by
  rw [<- Action.freshApply h s allowed a]
  exact M.naturality _ _

theorem interpTermInstance (h : History S N P G) (a : Formula S N P (s :: G)) (t : Term S G s) :
    M.toBase.interp h (a.instantiateTerm t) = (M.toBase.termInstance h t).map (M.toBase.interp (.ordinary s h) a) := by
  rw [<- termInstanceApply h a t]
  exact M.naturality _ _

theorem interpPredicateInstance (h : History S N P G) (a : Formula S N (K :: P) G) (v : Formula S N P (K ++ G)) :
    M.toBase.interp h (a.instantiatePredicate v) = (M.toBase.predicateInstance h v).map (M.toBase.interp (.predicate K h) a) := by
  rw [<- predicateInstanceApply h a v]
  exact M.naturality _ _

end Model
end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Algebraic
