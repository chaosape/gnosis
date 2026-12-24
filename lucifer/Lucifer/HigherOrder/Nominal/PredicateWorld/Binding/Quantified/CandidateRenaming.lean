import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CandidateTermSubstitution

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
variable {S : Signature} {N : List (Ty S.arity)}
namespace Assignment
variable {P R G Q H T J} {k : History S N Q H} {l : History S N T J}

def restrictPredicates (rho : Renaming P R) (e : Assignment k R G) : Assignment k P G where
  terms := e.terms
  predicates := fun i => e.predicates (rho i)
  values := fun i => e.values (rho i)
  respectful := fun i => e.respectful (rho i)

theorem restrictPredicatesTransport (rho : Renaming P R) (e : Assignment k R G) (m : Action k l) :
    (e.transport m).restrictPredicates rho = (e.restrictPredicates rho).transport m := rfl

theorem restrictPredicatesTerm {s} (rho : Renaming P R) (e : Assignment k R G) (t : Term S H s) :
    (e.term t).restrictPredicates rho = (e.restrictPredicates rho).term t := rfl

theorem restrictPredicatesPredicate {K} (rho : Renaming P R) (e : Assignment k R G) (p : Parameter k K) :
    (e.predicate p).restrictPredicates (liftRenaming K rho) = (e.restrictPredicates rho).predicate p := by
  apply ext
  . rfl
  . funext J i; cases i <;> rfl
  . funext J i; cases i <;> rfl

theorem applyRestrictPredicates (rho : Renaming P R) (e : Assignment k R G) (a : Formula S N P G) :
    e.apply (a.rename rho) = (e.restrictPredicates rho).apply a := by
  unfold apply restrictPredicates
  rw [Formula.renameSubstitute, Formula.renameReplace]
  rfl
theorem restrictPredicatesFresh {s} (allowed : List.Mem s N) (rho : Renaming P R) (e : Assignment k R G) :
    (e.fresh s allowed).restrictPredicates rho = (e.restrictPredicates rho).fresh s allowed := rfl

end Assignment

theorem interpretationRename {P G} (a : Formula S N P G) {T} (rho : Renaming P T)
    {Q H} {k : History S N Q H} (e : Assignment k T G) :
    (interpretation (a.rename rho)).eval e = (interpretation a).eval (e.restrictPredicates rho) := by
  induction a generalizing T Q H with
  | fixed a => cases a <;> rfl
  | pred i args => rfl
  | tensor a b ha hb => exact congr (congrArg Saturated.tensor (ha rho e)) (hb rho e)
  | lolli a b ha hb => exact congr (congrArg Saturated.lolli (ha rho e)) (hb rho e)
  | conj a b ha hb => exact congr (congrArg Saturated.conj (ha rho e)) (hb rho e)
  | plus a b ha hb => exact congr (congrArg Saturated.plus (ha rho e)) (hb rho e)
  | bang a ha => exact congrArg Saturated.bang (ha rho e)
  | all s a ha =>
    apply Saturated.ext
    funext R J l m g
    simp only [Formula.rename, interpretation, Expression.all, Family.universal, every,
      Expression.termFamily, termIndices, ha, Assignment.restrictPredicatesTerm, Assignment.restrictPredicatesTransport]
  | ex s a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (some _)) (close (some _))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [some, Expression.termFamily, termIndices, ha, Assignment.restrictPredicatesTerm, Assignment.restrictPredicatesTransport]
  | nabla s allowed a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (block s allowed _ e)) (close (block s allowed _ (e.restrictPredicates rho)))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [block, ha, Assignment.restrictPredicatesFresh, Assignment.restrictPredicatesTransport]
  | allPred K a ha =>
    apply Saturated.ext
    funext R J l m g
    simp only [Formula.rename, interpretation, Expression.allPred, Family.universal, every,
      Expression.predicateFamily, predicateIndices, ha, Assignment.restrictPredicatesPredicate, Assignment.restrictPredicatesTransport]
  | exPred K a ha =>
    apply Saturated.ext
    change @Eq (Predicate k) (close (some _)) (close (some _))
    apply congrArg (fun x : Predicate k => @close S N Q H k x)
    funext R J l m g
    simp only [some, Expression.predicateFamily, predicateIndices, ha, Assignment.restrictPredicatesPredicate, Assignment.restrictPredicatesTransport]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Candidates
