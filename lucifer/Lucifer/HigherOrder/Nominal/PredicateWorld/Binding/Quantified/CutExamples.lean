import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutElimination
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Examples

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutExamples
variable {S : Signature} {N : List (Ty S.arity)} {P G K} {h : History S N P G}

/-- This uses the general theorem on the actual full-mode impredicative cut,
    rather than supplying the separately hand-built proof of its conclusion. -/
theorem impredicative : CutFree (S := S) (N := N) .empty []
    (.lolli (Examples.polyIdentity S N) (Examples.polyIdentity S N)) := cutElimination Examples.impredicativeCut

theorem universal {g d : Context S N P G} {a : Formula S N (K :: P) G} {c}
    (value : Formula S N P (K ++ G)) (producer : CutFree (.predicate K h) (weakenPredicate K g) a)
    (consumer : CutFree h (a.instantiatePredicate value :: d) c) : CutFree h (g ++ d) c :=
  cutElimination (.cut rfl (.allPredR (producer.ofCutFree .full)) (.allPredL value (consumer.ofCutFree .full)))

theorem existential {g d : Context S N P G} {a : Formula S N (K :: P) G} {c}
    (value : Formula S N P (K ++ G)) (producer : CutFree h g (a.instantiatePredicate value))
    (consumer : CutFree (.predicate K h) (a :: weakenPredicate K d) (c.rename (fun i => .there i))) :
    CutFree h (g ++ d) c :=
  cutElimination (.cut rfl (.exPredR value (producer.ofCutFree .full)) (.exPredL (consumer.ofCutFree .full)))

theorem termUniversal {s} {g d : Context S N P G} {a : Formula S N P (s :: G)} {c}
    (t : Term S G s) (producer : CutFree (.ordinary s h) (weakenTerm s g) a)
    (consumer : CutFree h (a.instantiateTerm t :: d) c) : CutFree h (g ++ d) c :=
  cutElimination (.cut rfl (.allR (producer.ofCutFree .full)) (.allL t (consumer.ofCutFree .full)))

theorem termExistential {s} {g d : Context S N P G} {a : Formula S N P (s :: G)} {c}
    (t : Term S G s) (producer : CutFree h g (a.instantiateTerm t))
    (consumer : CutFree (.ordinary s h) (a :: weakenTerm s d)
      (c.substitute (Lucifer.HigherOrder.Quantified.weakeningSubstitution s))) : CutFree h (g ++ d) c :=
  cutElimination (.cut rfl (.exR t (producer.ofCutFree .full)) (.exL (consumer.ofCutFree .full)))

theorem exponentialContraction {g d : Context S N P G} {a c}
    (producer : CutFree h g (.bang a)) (consumer : CutFree h (.bang a :: .bang a :: d) c) :
    CutFree h (g ++ d) c := cutAdmissible producer (.contract consumer)

theorem preserveSecondOccurrence {g : Context S N P G} {a} (producer : CutFree h g a) :
    CutFree h (g ++ [a]) (.tensor a a) := cutAdmissible producer (.tensorR .id .id)

theorem normalizeAfterAction {Q H} {k : History S N Q H} {g : Context S N P G} {c}
    (proof : Provable h g c) (m : Action h k) : CutFree k (m.context g) (m.apply c) := cutElimination (proof.action m)

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutExamples
