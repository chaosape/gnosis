import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Syntax

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P Q : List (List (Ty S.arity))} {G H : List (Ty S.arity)}

mutual
  theorem embedRename {P Q G} (a : Inductive.Positive.Formula S N G) (rho : Renaming P Q) :
      (embed a).rename rho = embed a := by
    match a with
    | .atom _ _ | .equal _ _ | .fresh _ _ _ _ | .one | .top | .zero => rfl
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [embed, Formula.rename, embedRename a, embedRename b]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [embed, Formula.rename, embedRename a]
    | .mu b i args =>
      change (leastAt (bodies b) i args).rename rho = leastAt (bodies b) i args
      rw [leastAtRename]
      congr 1
      funext K j
      change ((pattern (b j)).substitute _).rename _ = (pattern (b j)).substitute _
      rw [<- Formula.renameSubstitute, patternRename]
  termination_by structural a
  theorem patternRename {R P Q G sign} (a : Inductive.Positive.Pattern S N R sign G) (rho : Renaming P Q) :
      (pattern a).rename (liftBlock R rho) = pattern a := by
    match a with
    | .recur i args => simp only [pattern, Formula.rename, liftBlockLeft]
    | .fixed a => exact embedRename a _
    | .tensor a b | .lolli a b | .conj a b | .plus a b =>
      simp only [pattern, Formula.rename, patternRename a, patternRename b]
    | .bang a | .all s a | .ex s a | .nabla s allowed a =>
      simp only [pattern, Formula.rename, patternRename a]
  termination_by structural a
end

/-- The deeply embedded source has no free target predicate slots. -/
theorem embedReplace (a : Inductive.Positive.Formula S N G) (r : Replacement S N P Q G) :
    (embed a).replace r = embed a := by
  let fromEmpty : Renaming [] P := fun {K} (i : Slot [] K) => nomatch i
  let toTarget : Renaming [] Q := fun {K} (i : Slot [] K) => nomatch i
  rw [<- embedRename a fromEmpty, Formula.renameReplace]
  have empty : @Eq (Replacement S N [] Q G) (Replacement.precompose fromEmpty r)
      (Replacement.rename toTarget (Replacement.identity [] G)) := by
    funext K i
    exact nomatch i
  rw [empty, <- Formula.replaceRename, Formula.replaceIdentity, embedRename]

theorem bodiesRename (b : Inductive.Positive.Family S N R) (rho : Renaming P Q) :
    @Eq (Bodies S N R Q G) (Family.rename (bodies b) rho) (bodies b) := by
  funext K i
  change ((pattern (b i)).substitute _).rename _ = (pattern (b i)).substitute _
  rw [<- Formula.renameSubstitute, patternRename]

theorem valuesSubstitute (v : Inductive.Positive.Assignment S N R) (sigma : Substitution S G H) :
    @Eq (Replacement S N R P H) (Replacement.mapTerms (values v) sigma) (values v) := raiseSubstitute _ sigma

theorem valuesRename (v : Inductive.Positive.Assignment S N R) (rho : Renaming P Q) :
    @Eq (Replacement S N R Q G) (Replacement.rename rho (values v)) (values v) := by
  funext K i
  change ((embed (v i)).substitute _).rename _ = (embed (v i)).substitute _
  rw [<- Formula.renameSubstitute, embedRename]

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
