import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactExamples
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorldRules
import Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.FactWorldSoundness

namespace Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFactExamples
variable {S : Signature} {N : List (Ty S.arity)} {P G} {h : History S N P G}

theorem symmetry {s} (t u : Term S G s) :
    CutFree h [.fact (.equal t u)] (.fact (.equal u t)) := .facts (fs := [.equal t u]) (.symm (.hyp (.head _)))

theorem transitivity {s} (t u v : Term S G s) :
    CutFree h [.fact (.equal t u), .fact (.equal u v)] (.fact (.equal t v)) :=
  .facts (fs := [.equal t u, .equal u v]) (.trans (.hyp (.head _)) (.hyp (.tail _ (.head _))))

theorem termCongruence {s t} (body : Term S (s :: G) t) (a b : Term S G s) :
    CutFree h [.fact (.equal a b)] (.fact (.equal (instantiate body a) (instantiate body b))) :=
  .facts (fs := [.equal a b]) (.congr body (.hyp (.head _)))

theorem freshnessCongruence {s t} (allowed : List.Mem s N) (n : Term S G s) (a b : Term S G t) :
    CutFree h [.fact (.equal a b), .fact (.fresh allowed n a)] (.fact (.fresh allowed n b)) :=
  .facts (fs := [.equal a b, .fresh allowed n a]) (.freshCongr (.refl n) (.hyp (.head _)) (.hyp (.tail _ (.head _))))

theorem conflict {s} (allowed : List.Mem s N) (a b : Term S G s)
    (g : Context S N P G) (c : Formula S N P G) :
    CutFree h (.fact (.equal a b) :: .fact (.fresh allowed a b) :: g) c :=
  .absurdFacts (fs := [.equal a b, .fresh allowed a b])
    (Equational.equalityFreshnessConflict (.hyp (.head _)) (.hyp (.tail _ (.head _))))

theorem copyFact (f : Equational.Fact S N G) : CutFree h [.fact f] (.tensor (.fact f) (.fact f)) :=
  .contractFact f (.tensorR .id .id)

theorem promoteFact (f : Equational.Fact S N G) : CutFree h [.fact f] (.bang (.fact f)) :=
  .promote (Reusable.facts [f]) .id

theorem retainResource {s} (a b : Term S G s) (p : Formula S N P G) :
    CutFree h [.fact (.equal a b), p] (.tensor (.fact (.equal b a)) p) := .tensorR (symmetry a b) .id

/-- A genuine full-mode cut on a test that is copied and promoted by its
    consumer. The general theorem supplies its cut-free proof. -/
theorem normalizeFactCut {s} (a b c : Term S G s) :
    CutFree h [.fact (.equal a b), .fact (.equal b c)]
      (.bang (.tensor (.fact (.equal a c)) (.fact (.equal a c)))) :=
  cutElimination (.cut rfl ((transitivity a b c).ofCutFree .full)
    (.promote (Reusable.facts [.equal a c]) ((copyFact (.equal a c)).ofCutFree .full)))

theorem predicateWitness {s} (a b : Term S G s) :
    CutFree h [.fact (.equal a b)] (.exPred [] (Binding.Examples.nullary .here)) := by
  apply Derives.exPredR (.fact (.equal b a))
  rw [Examples.nullaryInstantiation]
  exact symmetry a b

theorem genericSymmetry {s t} (allowed : List.Mem s N) (a b : Term S (s :: G) t) :
    CutFree h [.nabla s allowed (.fact (.equal a b))] (.nabla s allowed (.fact (.equal b a))) :=
  Derives.generic (symmetry a b)

theorem noResourceCopy (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.tensor (Binding.Examples.nullary .here) (Binding.Examples.nullary .here))) :=
  FactExamples.noDuplicationFromEquality s

theorem noResourcePromotion (s : Ty S.arity) :
    Not (Provable (S := S) (N := N) (.ordinary s (.predicate [] .empty))
      [.fact (.equal (.var .here) (.var .here)), Binding.Examples.nullary .here]
      (.bang (Binding.Examples.nullary .here))) := by
  intro p
  apply noResourceCopy s
  exact .cut rfl p (.contract (.tensorR (.derelict .id) (.derelict .id)))

theorem sideFactTransport {s} (a b c : Term S G s) :
    AssumedFacts.CutFree (.mk h [.equal a b, .equal b c]) [] (.fact (.equal c a)) := by
  let w : AssumedFacts.World S N P G := .mk h [.equal a c]
  let v : AssumedFacts.World S N P G := .mk h [.equal a b, .equal b c]
  let m : AssumedFacts.World.Map w v := {
    scope := .identity h
    facts := by
      intro f member
      cases member with
      | head =>
        change v.Proves ((Equational.Fact.equal a c).substitute Term.var)
        rw [Equational.Fact.substituteIdentity]
        exact .trans (.hyp (.head _)) (.hyp (.tail _ (.head _)))
      | tail _ mem => cases mem }
  have p : AssumedFacts.CutFree w [] (.fact (.equal c a)) :=
    AssumedFacts.fact (.symm (.hyp (.head _)))
  have result := p.transport m
  change AssumedFacts.CutFree v [] ((Formula.fact (P := P) (.equal c a)).substitute
    (Lucifer.HigherOrder.Quantified.identitySubstitution G) |>.replace (Replacement.identity P G)) at result
  rw [Formula.substituteIdentity, Formula.replaceIdentity] at result
  exact result

theorem sideFactDischarge {s} (a b : Term S G s) :
    AssumedFacts.CutFree (AssumedFacts.World.base h) [.fact (.equal a b)] (.fact (.equal b a)) :=
  AssumedFacts.assumeLeft (.equal a b) (AssumedFacts.fact (.symm (.hyp (.head _))))

theorem sideFactCut (w : AssumedFacts.World S N P G) {g d : Context S N P G} {a c}
    (p : AssumedFacts.CutFree w g a) (q : AssumedFacts.CutFree w (a :: d) c) :
    AssumedFacts.CutFree w (g ++ d) c := AssumedFacts.cutAdmissible p q

theorem sideFactConsistency :
    Not (AssumedFacts.Provable (S := S) (N := N) (AssumedFacts.World.base .empty) [] (.fixed .zero)) :=
  Examples.consistency

end Lucifer.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.AssumedFactExamples
