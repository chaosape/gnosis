import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutExamples
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericRules

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericExamples
open Lucifer.HigherOrder.Quantified (weakeningSubstitution)
variable {S : Signature} {N : List (Ty S.arity)} {P G} {s : Ty S.arity}
variable {h : History S N P G} {allowed : List.Mem s N}

theorem sharedApplication (a b : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed (.lolli a b), .nabla s allowed a] (.nabla s allowed b) :=
  Derives.generic (.lolliL .id .id)

theorem sharedTensor (a b : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed a, .nabla s allowed b] (.nabla s allowed (.tensor a b)) :=
  Derives.generic (.tensorR .id .id)

theorem genericIdentity (a : Formula S N P (s :: G)) :
    CutFree h [] (.nabla s allowed (.lolli a a)) := Derives.nablaR (.lolliR .id)

theorem sharedContraction (a : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed (.bang a)] (.nabla s allowed (.tensor a a)) :=
  Derives.generic (.contract (.tensorR (.derelict .id) (.derelict .id)))

/-- Normalize an actual cut between shared blocks. Both copies of the
    resource in the consumer remain distinct occurrences. -/
theorem sharedCut (a b : Formula S N P (s :: G)) :
    CutFree h [.nabla s allowed (.lolli a b), .nabla s allowed a, .nabla s allowed b]
      (.nabla s allowed (.tensor b b)) :=
  cutElimination (.cut rfl ((sharedApplication a b).ofCutFree .full)
    ((sharedTensor b b).ofCutFree .full))

theorem principalBlockCut {bodies : Context S N P (s :: G)} {g d : Context S N P G}
    {a : Formula S N P (s :: G)} {c : Formula S N P G}
    (p : CutFree (.fresh s allowed h) (bodies ++ weakenTerm s g) a)
    (q : CutFree (.fresh s allowed h) (a :: weakenTerm s d) (c.substitute (weakeningSubstitution s))) :
    CutFree h ((bodies.map (.nabla s allowed) ++ g) ++ d) c :=
  cutElimination (.cut rfl (.blockR (p.ofCutFree .full)) ((Derives.nablaL q).ofCutFree .full))

/-- Predicate substitution may install an entire generic formula, including
    predicate quantifiers. This exercises the candidate substitution theorem
    below nabla, rather than treating generic formulas as opaque leaves. -/
theorem impredicativeGenericInstance (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree (S := S) (N := N) .empty [Examples.polyIdentity S N]
      (.lolli
        (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))
        (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))) := by
  let value := Formula.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s))
  have p := Examples.universalElimination (.empty : History S N [] [])
    (.lolli (Binding.Examples.nullary .here) (Binding.Examples.nullary .here)) value
  change CutFree _ _ (.lolli ((Binding.Examples.nullary .here).instantiatePredicate value)
    ((Binding.Examples.nullary .here).instantiatePredicate value)) at p
  rw [Examples.nullaryInstantiation] at p
  exact p

theorem impredicativeGenericCut (s : Ty S.arity) (allowed : List.Mem s N) :
    CutFree (S := S) (N := N) .empty []
      (.lolli
        (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))
        (.nabla s allowed ((Examples.polyIdentity S N).substitute (weakeningSubstitution s)))) :=
  cutElimination (.cut rfl
    ((Examples.polymorphicIdentity .empty (Binding.Examples.nullary .here)).ofCutFree .full)
    ((impredicativeGenericInstance s allowed).ofCutFree .full))

theorem noGenericDuplication (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable (S := S) (N := N) (.predicate [] .empty)
      [.nabla s allowed ((Binding.Examples.nullary .here).substitute (weakeningSubstitution s))]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) := by
  intro p
  exact Examples.noDuplication (.cut rfl (Derives.genericVacuousRight _) p)

theorem noGenericDiscard (s : Ty S.arity) (allowed : List.Mem s N) :
    Not (Provable (S := S) (N := N) (.predicate [] .empty)
      [.nabla s allowed ((Binding.Examples.nullary .here).substitute (weakeningSubstitution s))] (.fixed .one)) := by
  intro p
  exact Examples.noDiscard (.cut rfl (Derives.genericVacuousRight _) p)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.GenericExamples
