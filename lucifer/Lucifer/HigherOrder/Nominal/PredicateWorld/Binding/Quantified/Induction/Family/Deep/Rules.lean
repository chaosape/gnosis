import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.World
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.Variance
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.FixedPoint
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep.SideRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
open Inductive.Kernel.Predicate (Slot)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

theorem fold (b : Inductive.Positive.Family S N R) (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [embed (Inductive.Positive.substituteFormula args ((b i).fill (Inductive.Positive.definition b)))]
      (embed (.mu b i args)) := by
  rw [constructorBody]
  exact Positive.constructor (bodiesPositive b) h i args

theorem unfold (b : Inductive.Positive.Family S N R) (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [embed (.mu b i args)]
      (embed (Inductive.Positive.substituteFormula args ((b i).fill (Inductive.Positive.definition b)))) := by
  rw [constructorBody]
  exact Positive.unfold (bodiesPositive b) h i args

/-- Simultaneous induction with source-shaped invariants and formal-parameter
    premises. The proof uses only the quantified core cut theorem. -/
theorem induction (b : Inductive.Positive.Family S N R) (v : Inductive.Positive.Assignment S N R)
    (closed : forall {J} (j : Slot R J), CutFree (history (Inductive.parameterHistory J))
      [embed (P := []) ((b j).fill v)] (embed (v j)))
    (h : History S N P G) (i : Slot R K) (args : Substitution S K G) :
    CutFree h [embed (.mu b i args)] (embed (Inductive.Positive.substituteFormula args (v i))) := by
  have steps : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      [fill (bodies b) (values v) j] (values v j) := by
    intro J j
    rw [familyFill]
    exact instantiateParameters (closed j) (Binding.History.arguments J h) (formalArguments J G)
  have result := Family.induction (bodies b) (values v) steps i args
  rw [values, raiseOpen, <- embedSubstitution] at result
  exact result

theorem foldRight {w : AssumedFacts.World S N P G} {g : Context S N P G}
    (b : Inductive.Positive.Family S N R) (i : Slot R K) (args : Substitution S K G)
    (p : AssumedFacts.CutFree w g (embed (Inductive.Positive.substituteFormula args ((b i).fill (Inductive.Positive.definition b))))) :
    AssumedFacts.CutFree w g (embed (.mu b i args)) := by
  have result := cutAdmissible p (fold b w.history i args)
  simpa only [List.append_nil] using result

theorem inductionLeft {w : AssumedFacts.World S N P G} {g : Context S N P G} {c}
    (b : Inductive.Positive.Family S N R) (v : Inductive.Positive.Assignment S N R)
    (closed : forall {J} (j : Slot R J), CutFree (history (Inductive.parameterHistory J))
      [embed (P := []) ((b j).fill v)] (embed (v j)))
    (i : Slot R K) (args other : Substitution S K G)
    (eq : forall {s} (x : Var K s), w.Proves (.equal (args x) (other x)))
    (p : AssumedFacts.CutFree w (embed (Inductive.Positive.substituteFormula other (v i)) :: g) c) :
    AssumedFacts.CutFree w (embed (.mu b i args) :: g) c := by
  have equality := InstanceEquality.substitute (h := w.history) (embed (P := P) (v i)) args other
    (Replacement.identity P G) eq
  rw [Formula.replaceIdentity, Formula.replaceIdentity, <- embedSubstitution, <- embedSubstitution] at equality
  have step : AssumedFacts.CutFree w [embed (.mu b i args)]
      (embed (Inductive.Positive.substituteFormula args (v i))) := (induction b v closed w.history i args).dropFacts w.facts
  exact AssumedFacts.cutAdmissible (AssumedFacts.Derives.rewrite equality step) p

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.Deep
