import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Check
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.FixedPoint

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)} {R P G K}

theorem compiledFold (b : Bodies S N R P G) (a : Replacement S N R P G) (compiled : compile b = some (@a))
    (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [(fill b a i).openArguments args] ((a i).openArguments args) := by
  let .intro positive output := (compileSome b a).mp compiled
  have atSlot := congrArg (fun f : Replacement S N R P G => f i) output
  have atBody := congrArg (fun f : Replacement S N R P G => fill b f i) output
  rw [<- atSlot, <- atBody, leastOpen]
  exact positive.constructor h i args

theorem compiledUnfold (b : Bodies S N R P G) (a : Replacement S N R P G) (compiled : compile b = some (@a))
    (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [(a i).openArguments args] ((fill b a i).openArguments args) := by
  let .intro positive output := (compileSome b a).mp compiled
  have atSlot := congrArg (fun f : Replacement S N R P G => f i) output
  have atBody := congrArg (fun f : Replacement S N R P G => fill b f i) output
  rw [<- atSlot, <- atBody, leastOpen]
  exact positive.unfold h i args

theorem compiledInduction (b : Bodies S N R P G) (a : Replacement S N R P G) (compiled : compile b = some (@a))
    (v : Replacement S N R P G) {h : History S N P G} {d : Context S N P G} (reuse : Reusable d)
    (steps : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      (d.map (Formula.substitute (captureArguments J G)) ++ [fill b v j]) (v j))
    (i : Slot R K) (args : Substitution S K G) : CutFree h (d ++ [(a i).openArguments args]) ((v i).openArguments args) := by
  have output := ((compileSome b a).mp compiled).2
  have atSlot := congrArg (fun f : Replacement S N R P G => f i) output
  rw [<- atSlot, leastOpen]
  exact inductionUnder b v reuse steps i args

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family
