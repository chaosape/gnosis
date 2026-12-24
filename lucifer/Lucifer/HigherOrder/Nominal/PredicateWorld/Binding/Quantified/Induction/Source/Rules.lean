import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source.Family
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Family.FixedPoint

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
open Inductive.Kernel.Predicate (Slot Definition)
variable {S : Signature} {N : List (Ty S.arity)}
variable {R P : List (List (Ty S.arity))} {G K : List (Ty S.arity)}

/-- Folding retains precisely the linear occurrence of the original equation. -/
theorem fold (e : Equations S N R) (positive : check e = true) (h : History S N P G)
    (i : Slot R K) (args : Substitution S K G) :
    CutFree h [((template (e i)).substitute args).replace (result e)] (call e i args) := by
  rw [<- fillAt]
  exact Family.Positive.constructor (bodiesPositive e positive) h i args

theorem unfold (e : Equations S N R) (positive : check e = true) (h : History S N P G)
    (i : Slot R K) (args : Substitution S K G) :
    CutFree h [call e i args] (((template (e i)).substitute args).replace (result e)) := by
  rw [<- fillAt]
  exact Family.Positive.unfold (bodiesPositive e positive) h i args

/-- All components must be closed under the same invariant vector. The
    shared specification prefix is explicitly reusable; resources are not. -/
theorem inductionUnder (e : Equations S N R) (v : Replacement S N R P G) {h : History S N P G}
    {d : Context S N P G} (reuse : Reusable d)
    (steps : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      (d.map (Formula.substitute (captureArguments J G)) ++
        [((template (e j)).substitute (formalArguments J G)).replace (v.mapTerms (captureArguments J G))]) (v j))
    (i : Slot R K) (args : Substitution S K G) : CutFree h (d ++ [call e i args]) ((v i).openArguments args) := by
  apply Family.inductionUnder (bodies e) v reuse _ i args
  intro J j
  rw [fillTemplate]
  exact steps j

theorem induction (e : Equations S N R) (v : Replacement S N R P G) {h : History S N P G}
    (steps : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      [((template (e j)).substitute (formalArguments J G)).replace (v.mapTerms (captureArguments J G))] (v j))
    (i : Slot R K) (args : Substitution S K G) : CutFree h [call e i args] ((v i).openArguments args) :=
  inductionUnder e v (d := []) Reusable.nil steps i args

theorem introduce (e : Equations S N R) (positive : check e = true) {h : History S N P G} {mode : Mode}
    {g : Context S N P G} (i : Slot R K) (args : Substitution S K G)
    (p : Derives mode h g (((template (e i)).substitute args).replace (result e))) : CutFree h g (call e i args) := by
  have normalized := cutElimination (p.changeMode (fun _ => rfl))
  simpa only [List.append_nil] using cutAdmissible normalized (fold e positive h i args)

theorem eliminate (e : Equations S N R) (v : Replacement S N R P G) {h : History S N P G} {mode : Mode}
    {d g : Context S N P G} {c : Formula S N P G} (reuse : Reusable d)
    (steps : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      (d.map (Formula.substitute (captureArguments J G)) ++
        [((template (e j)).substitute (formalArguments J G)).replace (v.mapTerms (captureArguments J G))]) (v j))
    (i : Slot R K) (args : Substitution S K G)
    (client : Derives mode h ((v i).openArguments args :: g) c) : CutFree h (d ++ call e i args :: g) c := by
  have normalized := cutElimination (client.changeMode (fun _ => rfl))
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    cutAdmissible (inductionUnder e v reuse steps i args) normalized

/-- Applying a compiled specification may use full-mode proofs on both sides;
    the result is cut-free with both original contexts and the reusable
    specification prefix retained exactly once. -/
theorem applySpecification (e : Equations S N R) (v : Replacement S N R P G) {h : History S N P G}
    {mode other : Mode} {g d tail : Context S N P G} {c} (reuse : Reusable d)
    (steps : forall {J} (j : Slot R J), CutFree (Binding.History.arguments J h)
      (d.map (Formula.substitute (captureArguments J G)) ++
        [((template (e j)).substitute (formalArguments J G)).replace (v.mapTerms (captureArguments J G))]) (v j))
    (i : Slot R K) (args : Substitution S K G) (producer : Derives mode h g (call e i args))
    (client : Derives other h ((v i).openArguments args :: tail) c) : CutFree h (g ++ d ++ tail) c := by
  have opened := eliminate e v reuse steps i args client
  have first := cutElimination (producer.changeMode (fun _ => rfl))
  simpa only [List.append_assoc] using cutAdmissible first (Derives.exchange List.perm_middle opened)

theorem localFold (b : Definition S N P K K) (h : History S N P G) (args : Substitution S K G) :
    CutFree h [(fill (operator b) (least (operator b))).openArguments args] (template (.mu b args)) :=
  (operatorPositive b).constructor h args

theorem localUnfold (b : Definition S N P K K) (h : History S N P G) (args : Substitution S K G) :
    CutFree h [template (.mu b args)] ((fill (operator b) (least (operator b))).openArguments args) :=
  (operatorPositive b).unfold h args

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Induction.Source
