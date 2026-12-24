import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Rules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
open Lucifer.HigherOrder.Quantified (composeSubstitution)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G H K : List (Ty S.arity)}

theorem leastSubstitute (b : Bodies S N R P G) (sigma : Substitution S G H) :
    @Eq (Replacement S N R P H) (Replacement.mapTerms (least b) sigma) (least (substitute b sigma)) := by
  funext K i
  change (leastAt (substitute b (captureArguments K G)) i (formalArguments K G)).substitute (underArguments K sigma) = _
  rw [leastAtSubstitute]
  change leastAt (substitute (substitute b (captureArguments K G)) (underArguments K sigma)) i _ =
    leastAt (substitute (substitute b sigma) (captureArguments K H)) i _
  rw [substituteComposition, substituteComposition, captureUnder]
  have formal : @Eq (Substitution S K (K ++ H))
      (composeSubstitution (formalArguments K G) (underArguments K sigma)) (formalArguments K H) := by
    funext s v
    exact underFormal sigma v
  rw [formal]

theorem filledLeastSubstitute (b : Bodies S N R P G) (sigma : Substitution S G H) (i : Slot R K) :
    (fill b (least b) i).substitute (underArguments K sigma) = fill (substitute b sigma) (least (substitute b sigma)) i := by
  have same : @Eq (Replacement S N R P H) (Replacement.mapTerms (fill b (least b)) sigma)
      (fill (substitute b sigma) (least (substitute b sigma))) := by
    rw [fillSubstitute, leastSubstitute]
  exact congrArg (fun f : Replacement S N R P H => f i) same

theorem Positive.constructorTemplate {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (i : Slot R K) :
    CutFree (Binding.History.arguments K h) [fill b (least b) i] (least b i) := by
  have result := Positive.constructor (Positive.substitute positive (captureArguments K G))
    (Binding.History.arguments K h) i (formalArguments K G)
  rw [<- filledLeastSubstitute, Formula.openRaised] at result
  exact result

/-- Simultaneous unfolding uses the whole vector of constructor conclusions
    as the invariant, not just the selected component. -/
theorem Positive.unfold {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [leastAt b i args] ((fill b (least b) i).openArguments args) := by
  have closed : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      [fill b (fill b (least b)) j] (fill b (least b) j) :=
    fun j => Positive.maps positive h (fill b (least b)) (least b) [] Reusable.nil
      (fun j => Positive.constructorTemplate positive h j) j
  exact induction b (fill b (least b)) closed i args

theorem Positive.unfoldTemplate {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (i : Slot R K) :
    CutFree (Binding.History.arguments K h) [least b i] (fill b (least b) i) := by
  have result := Positive.unfold (Positive.substitute positive (captureArguments K G))
    (Binding.History.arguments K h) i (formalArguments K G)
  rw [<- filledLeastSubstitute, Formula.openRaised] at result
  exact result

theorem Positive.fixedPoint {b : Bodies S N R P G} (positive : Positive b)
    (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [(fill b (least b) i).openArguments args] (leastAt b i args) /\
      CutFree h [leastAt b i args] ((fill b (least b) i).openArguments args) :=
  .intro (Positive.constructor positive h i args) (Positive.unfold positive h i args)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
